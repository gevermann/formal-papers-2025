module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.TranslationFamily

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Papers.arxiv_2512_04479.HardyCutoffs

/-!
# Equilibrium, Fréchet Derivative, and Non-Isolation of the Translated Family `T(θ)`

Equilibrium preservation, Fréchet differentiability `T'(0) = -ξ_G`, continuity in `BarH2 lam`, and
non-isolation of broken equilibria for the one-parameter translated family `T(θ)` (Section 4,
Theorem 4.3 `\label{thfam}`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_04479.firstVariation_translationFamily_sub_eq`: five-piece variational
  identity `\eqref{famEL}`–`\eqref{famEL2}` for `T(θ)`.
* `Papers.arxiv_2512_04479.isEquilibrium_translationFamily`: equilibrium preservation
  `IsEquilibrium ε W_star hlam (T θ)` for `θ ∈ (q - r, t - s)` via monotone `C²` gluing.
* `Papers.arxiv_2512_04479.hasDerivAt_invDefVal_translationFamily`,
  `Papers.arxiv_2512_04479.hasDerivAt_invDefVal_translationFamily_zero`,
  `Papers.arxiv_2512_04479.hasDerivAt_translationFamily_zero`: pointwise and `BarH2 lam`
  Fréchet differentiability `T'(0) = -ξ_G`.
* `Papers.arxiv_2512_04479.tendsto_translationFamily_nhds_zero`,
  `Papers.arxiv_2512_04479.not_isolated_equilibrium_of_translationFamily`: continuity at `0`
  and non-isolation of broken equilibria with constant total energy.

## Source correspondence

* `1D_Dissipation.tex` (Section 4, lines 719–772):
  * Theorem 4.3 (`\label{thfam}`, `\eqref{famEL}`, `\eqref{famEL2}`, `\eqref{famEL3}`, and
    `T'(0) = -ξ`): `firstVariation_translationFamily_sub_eq`, `isEquilibrium_translationFamily`,
    `hasDerivAt_invDefVal_translationFamily`, `hasDerivAt_invDefVal_translationFamily_zero`,
    `hasDerivAt_translationFamily_zero`, `tendsto_translationFamily_nhds_zero`,
    `not_isolated_equilibrium_of_translationFamily`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section TranslationEquilibrium

variable {lam : ℝ}

/-! ### 1. Shared Interval, Sobolev, and Monotone `C²` Bridge Helpers -/

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, Measure.ae_ne volume b] with x hx hb hI
  rw [uIoc_of_le hab] at hI; exact hx ⟨hI.1, lt_of_le_of_ne hI.2 hb⟩

private lemma intervalIntegral_le_const_of_ae_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (h : ∀ᵐ x ∂volume.restrict (Ioo a b), f x ≤ c) :
    ∫ x in a..b, f x ≤ (b - a) * c := by
  have hle : ∫ x in a..b, f x ≤ ∫ _ in a..b, c := by
    refine intervalIntegral.integral_mono_ae_restrict hab hf intervalIntegrable_const ?_
    change ∀ᵐ x ∂volume.restrict (Icc a b), f x ≤ c
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, Measure.ae_ne volume a,
      Measure.ae_ne volume b] with x hx ha hb hI
    exact hx ⟨lt_of_le_of_ne hI.1 ha.symm, lt_of_le_of_ne hI.2 hb⟩
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hle

private lemma intervalIntegral_add_split {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∫ y in a..b, f y = (∫ y in a..c, f y) + ∫ y in c..b, f y :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (hac.trans hcb) ▸ ⟨hac, hcb⟩)))
    (hf.mono_set (uIcc_subset_uIcc (uIcc_of_le (hac.trans hcb) ▸ ⟨hac, hcb⟩)
      right_mem_uIcc))).symm

private lemma intervalIntegral_split5 (x₁ x₂ x₃ x₄ : ℝ) (h0 : 0 ≤ x₁) (h1 : x₁ ≤ x₂)
    (h2 : x₂ ≤ x₃) (h3 : x₃ ≤ x₄) (h4 : x₄ ≤ lam) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 lam) :
    ∫ y in (0 : ℝ)..lam, f y = (∫ y in (0 : ℝ)..x₁, f y) + (∫ y in x₁..x₂, f y) +
      (∫ y in x₂..x₃, f y) + (∫ y in x₃..x₄, f y) + ∫ y in x₄..lam, f y := by
  have hl : (0 : ℝ) ≤ lam := by linarith
  have s : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ lam → IntervalIntegrable f volume u v := fun hu huv hv ↦
    hf.mono_set (uIcc_subset_uIcc (uIcc_of_le hl ▸ ⟨hu, huv.trans hv⟩)
      (uIcc_of_le hl ▸ ⟨hu.trans huv, hv⟩))
  have h51 := intervalIntegral_add_split h0 (by linarith) hf
  have h52 := intervalIntegral_add_split h1 (by linarith) (s h0 (by linarith) le_rfl)
  have h53 := intervalIntegral_add_split h2 (by linarith) (s (h0.trans h1) (by linarith) le_rfl)
  have h54 := intervalIntegral_add_split h3 h4 (s (by linarith) (h3.trans h4) le_rfl)
  linarith

private lemma invDefCurv_sub_ae (g v : BarH2 lam) :
    invDefCurv (g - v) =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦ invDefCurv g y - invDefCurv v y := by
  have h1 := invDefCurv_smul_ae (-1 : ℝ) v
  rw [neg_one_smul] at h1
  filter_upwards [invDefCurv_add_ae g (-v), h1] with y ha hn
  rw [sub_eq_add_neg, ha, hn]; ring

private lemma brokenSet_Icc_of_Ioc {a b : ℝ} (hab : a < b) {h : BarH2 lam} (hlam : 0 < lam)
    (hB : Ioc a b ⊆ brokenSet hlam h) : Icc a b ⊆ brokenSet hlam h :=
  closure_Ioc hab.ne ▸ (closure_mono hB).trans (isClosed_brokenSet hlam h).closure_eq.subset

private lemma brokenSet_Icc_of_Ico {a b : ℝ} (hab : a < b) {h : BarH2 lam} (hlam : 0 < lam)
    (hB : Ico a b ⊆ brokenSet hlam h) : Icc a b ⊆ brokenSet hlam h :=
  closure_Ico hab.ne ▸ (closure_mono hB).trans (isClosed_brokenSet hlam h).closure_eq.subset

private lemma val_const_on_broken_Icc (hlam : 0 < lam) {h : BarH2 lam} {a b : ℝ} (hab : a ≤ b)
    (hB : Icc a b ⊆ brokenSet hlam h) {y : ℝ} (hy : y ∈ Icc a b) :
    invDefVal hlam h y = invDefVal hlam h a ∧ invDefVal hlam h y = invDefVal hlam h b := by
  have hi : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      invDefVal hlam h v - invDefVal hlam h u = 0 := fun hu hv huv ↦ by
    rw [← integral_invDefStrain_eq_sub hlam h
      ((mem_brokenSet_iff hlam h _).1 (hB hu)).1 ((mem_brokenSet_iff hlam h _).1 (hB hv)).1]
    exact (intervalIntegral.integral_congr fun z hz ↦ ((mem_brokenSet_iff hlam h z).1
      (hB ⟨hu.1.trans (uIcc_of_le huv ▸ hz).1, (uIcc_of_le huv ▸ hz).2.trans hv.2⟩)).2).trans
      intervalIntegral.integral_zero
  exact ⟨by linarith [hi (left_mem_Icc.2 hab) hy hy.1],
    by linarith [hi hy (right_mem_Icc.2 hab) hy.2]⟩

private lemma measurePreserving_sub_right_Ioo (a b c : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ y - c) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo (a - c) (b - c))) :=
  have hm : Measurable (fun y : ℝ ↦ y - c) := measurable_id.sub_const c
  ⟨hm, Measure.ext fun S hS ↦ by
    have hpre : (fun y : ℝ ↦ y - c) ⁻¹' S ∩ Ioo a b =
        (fun y : ℝ ↦ y - c) ⁻¹' (S ∩ Ioo (a - c) (b - c)) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [Measure.map_apply hm hS, Measure.restrict_apply hS, Measure.restrict_apply (hm hS), hpre,
      ← Measure.map_apply hm (hS.inter measurableSet_Ioo),
      (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) c).map_eq]⟩

private lemma quinticStepDeriv_nonneg (s : ℝ) : 0 ≤ quinticStepDeriv s := by
  rw [quinticStepDeriv_def]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · positivity

private lemma exists_monotone_poly_bridge {a b v₀ v₁ d₀ d₁ : ℝ} (hab : a < b) (hv : v₀ ≤ v₁)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hzero : v₀ = v₁ → d₀ = 0 ∧ d₁ = 0) :
    ∃ v p dp : ℝ → ℝ, ContinuousOn v (Icc a b) ∧ ContinuousOn p (Icc a b) ∧
      ContinuousOn dp (Icc a b) ∧ (∀ y ∈ Ioo a b, HasDerivAt v (p y) y) ∧
      (∀ y ∈ Ioo a b, HasDerivAt p (dp y) y) ∧
      v a = v₀ ∧ v b = v₁ ∧ p a = d₀ ∧ p b = d₁ ∧ ∀ y ∈ Icc a b, 0 ≤ p y := by
  by_cases heq : v₀ = v₁
  · obtain ⟨rfl, rfl⟩ := hzero heq
    exact ⟨fun _ ↦ v₀, fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, continuousOn_const,
      continuousOn_const, fun y _ ↦ hasDerivAt_const y v₀, fun y _ ↦ hasDerivAt_const y 0,
      rfl, heq, rfl, rfl, fun _ _ ↦ le_rfl⟩
  have hvlt : v₀ < v₁ := lt_of_le_of_ne hv heq
  let L : ℝ := b - a
  let Δ : ℝ := v₁ - v₀
  have hL : 0 < L := sub_pos.2 hab
  have hΔ : 0 < Δ := sub_pos.2 hvlt
  let m : ℕ := Nat.ceil (L * (d₀ + d₁) / Δ)
  let k : ℕ := m + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let c : ℝ := Δ / L - (d₀ + d₁) / ((k : ℝ) + 1)
  have hc_nn : 0 ≤ c := by
    have hceil : L * (d₀ + d₁) / Δ ≤ (m : ℝ) := Nat.le_ceil _
    have h1 : L * (d₀ + d₁) ≤ ((k : ℝ) + 1) * Δ := by
      have hmul := (div_le_iff₀ hΔ).1 hceil
      have hm_le : (m : ℝ) ≤ (k : ℝ) + 1 := by dsimp [k]; push_cast; linarith
      nlinarith
    have h2 : (d₀ + d₁) / ((k : ℝ) + 1) ≤ Δ / L := by
      rw [div_le_div_iff₀ hk_pos hL]; linarith
    linarith
  let u : ℝ → ℝ := fun y ↦ (y - a) / L
  let p : ℝ → ℝ := fun y ↦ d₀ * (1 - u y) ^ k + d₁ * u y ^ k + c * quinticStepDeriv (u y)
  let v : ℝ → ℝ := fun y ↦ v₀ + L * (d₀ * (1 - (1 - u y) ^ (k + 1)) / ((k : ℝ) + 1) +
    d₁ * u y ^ (k + 1) / ((k : ℝ) + 1) + c * quinticStep (u y))
  let dp : ℝ → ℝ := fun y ↦ L⁻¹ * (-(k : ℝ) * d₀ * (1 - u y) ^ m + (k : ℝ) * d₁ * u y ^ m +
    c * quinticStepDeriv2 (u y))
  have hu_cont : Continuous u := (continuous_id.sub continuous_const).div_const L
  have hq_cont : Continuous quinticStep :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_quinticStep s).continuousAt
  have hp_cont : Continuous p :=
    ((continuous_const.mul ((continuous_const.sub hu_cont).pow k)).add
      (continuous_const.mul (hu_cont.pow k))).add
      (continuous_const.mul (continuous_quinticStepDeriv.comp hu_cont))
  have hv_cont : Continuous v :=
    continuous_const.add (continuous_const.mul
      (((continuous_const.mul (continuous_const.sub ((continuous_const.sub hu_cont).pow
        (k + 1)))).div_const ((k : ℝ) + 1)).add
        ((continuous_const.mul (hu_cont.pow (k + 1))).div_const ((k : ℝ) + 1)) |>.add
        (continuous_const.mul (hq_cont.comp hu_cont))))
  have hdp_cont : Continuous dp :=
    continuous_const.mul
      (((continuous_const.mul ((continuous_const.sub hu_cont).pow m)).add
        (continuous_const.mul (hu_cont.pow m))).add
        (continuous_const.mul (continuous_quinticStepDeriv2.comp hu_cont)))
  have hu_d : ∀ y, HasDerivAt u L⁻¹ y := fun y ↦ by
    simpa [u, one_div] using ((hasDerivAt_id y).sub_const a).div_const L
  have h1u_d : ∀ y, HasDerivAt (fun x ↦ 1 - u x) (-L⁻¹) y := fun y ↦
    ((hu_d y).const_sub 1).congr_deriv (by ring)
  have hd_vp : ∀ y, HasDerivAt v (p y) y := fun y ↦ by
    have h1 := ((((hasDerivAt_pow (k + 1) (1 - u y)).comp y (h1u_d y)).const_sub 1).const_mul
      d₀).div_const ((k : ℝ) + 1)
    have h2 := (((hasDerivAt_pow (k + 1) (u y)).comp y (hu_d y)).const_mul d₁).div_const
      ((k : ℝ) + 1)
    have h3 := ((hasDerivAt_quinticStep (u y)).comp y (hu_d y)).const_mul c
    have hsum := (((h1.add h2).add h3).const_mul L).const_add v₀
    refine hsum.congr_deriv ?_
    dsimp [p]; push_cast; field_simp [hL.ne', hk_pos.ne']
  have hd_pdp : ∀ y, HasDerivAt p (dp y) y := fun y ↦ by
    have h1 := ((hasDerivAt_pow k (1 - u y)).comp y (h1u_d y)).const_mul d₀
    have h2 := ((hasDerivAt_pow k (u y)).comp y (hu_d y)).const_mul d₁
    have h3 := ((hasDerivAt_quinticStepDeriv (u y)).comp y (hu_d y)).const_mul c
    refine ((h1.add h2).add h3).congr_deriv ?_
    dsimp [dp, k]; push_cast; ring
  have hua : u a = 0 := by dsimp [u]; simp
  have hub : u b = 1 := by dsimp [u, L]; rw [div_self hL.ne']
  have hk_ne : k ≠ 0 := Nat.succ_ne_zero m
  have hkp_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  refine ⟨v, p, dp, hv_cont.continuousOn, hp_cont.continuousOn, hdp_cont.continuousOn,
    fun y _ ↦ hd_vp y, fun y _ ↦ hd_pdp y, ?_, ?_, ?_, ?_, fun y hy ↦ ?_⟩
  · dsimp [v]; rw [hua, sub_zero, one_pow, sub_self, zero_pow hkp_ne,
      quinticStep_eq_zero_of_le_zero le_rfl]; ring
  · dsimp [v]; rw [hub, sub_self, zero_pow hkp_ne, one_pow,
      quinticStep_eq_one_of_one_le le_rfl]
    dsimp [c]; field_simp [hL.ne', hk_pos.ne']; dsimp [Δ]; ring
  · dsimp [p]; rw [hua, sub_zero, one_pow, zero_pow hk_ne,
      quinticStepDeriv_eq_zero_of_le_zero le_rfl]; ring
  · dsimp [p]; rw [hub, sub_self, zero_pow hk_ne, one_pow,
      quinticStepDeriv_eq_zero_of_one_le le_rfl]; ring
  · have hu_nn : 0 ≤ u y := div_nonneg (sub_nonneg.2 hy.1) hL.le
    have hu_le : u y ≤ 1 := (div_le_one hL).2 (sub_le_sub_right hy.2 a)
    have h1u_nn : 0 ≤ 1 - u y := sub_nonneg.2 hu_le
    dsimp [p]
    exact add_nonneg (add_nonneg (mul_nonneg hd₀ (pow_nonneg h1u_nn k))
      (mul_nonneg hd₁ (pow_nonneg hu_nn k))) (mul_nonneg hc_nn (quinticStepDeriv_nonneg (u y)))

private lemma eq_strain_zero_of_val_eq (hlam : 0 < lam) {g : BarH2 lam}
    (hg : g ∈ admissibleSet hlam) {a b : ℝ} (hab : a < b) (ha : a ∈ Icc 0 lam)
    (hb : b ∈ Icc 0 lam) :
    invDefVal hlam g a ≤ invDefVal hlam g b ∧
      (invDefVal hlam g a = invDefVal hlam g b →
        invDefStrain hlam g a = 0 ∧ invDefStrain hlam g b = 0) := by
  obtain ⟨_, _, hg_str⟩ := (mem_admissibleSet_iff hlam g).1 hg
  have hftc := integral_invDefStrain_eq_sub hlam g ha hb
  have hnn : 0 ≤ ∫ y in a..b, invDefStrain hlam g y :=
    intervalIntegral.integral_nonneg hab.le fun y hy ↦
      hg_str y ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hz : ∫ y in a..b, invDefStrain hlam g y = 0 := by linarith
  have hpt : ∀ x ∈ Icc a b, invDefStrain hlam g x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos : 0 < invDefStrain hlam g x :=
      lt_of_le_of_ne (hg_str x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩) (Ne.symm hne)
    have hlt := intervalIntegral.integral_pos hab (continuous_invDefStrain hlam g).continuousOn
      (fun y hy ↦ hg_str y ⟨ha.1.trans hy.1.le, hy.2.trans hb.2⟩) ⟨x, hx, hpos⟩
    linarith
  exact ⟨hpt a (left_mem_Icc.2 hab.le), hpt b (right_mem_Icc.2 hab.le)⟩

/-! ### 2. Theorem 4.3: Variational Identity & Equilibrium of `T(θ)` -/

/-- **Five-piece first-variation identity `\eqref{famEL}` and `\eqref{famEL2}`**: for any
`g : BarH2 lam`, `firstVariation ε W_star hlam (T θ) (g - T θ)` decomposes over `[0, q]`,
`[r, s]` (after `z = y - θ`), and `[t, lam]` plus the boundary term
`S*(0) * ((g(t) - g(q)) - (g(s + θ) - g(r + θ)))`. -/
theorem firstVariation_translationFamily_sub_eq {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {q r s t : ℝ}
    (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h)
    {θ : ℝ} (hθ : θ ∈ Ioo (q - r) (t - s)) (g : BarH2 lam) :
    firstVariation ε W_star hlam
        (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ)
        (g - translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) =
      (∫ y in (0 : ℝ)..q,
        (ε ^ 2 * invDefCurv h y * (invDefCurv g y - invDefCurv h y) +
          invStress W_star (invDefStrain hlam h y) *
            (invDefStrain hlam g y - invDefStrain hlam h y))) +
      (∫ y in r..s,
        (ε ^ 2 * invDefCurv h y * (invDefCurv g (y + θ) - invDefCurv h y) +
          invStress W_star (invDefStrain hlam h y) *
            (invDefStrain hlam g (y + θ) - invDefStrain hlam h y))) +
      (∫ y in t..lam,
        (ε ^ 2 * invDefCurv h y * (invDefCurv g y - invDefCurv h y) +
          invStress W_star (invDefStrain hlam h y) *
            (invDefStrain hlam g y - invDefStrain hlam h y))) +
      invStress W_star 0 *
        ((invDefVal hlam g t - invDefVal hlam g q) -
          (invDefVal hlam g (s + θ) - invDefVal hlam g (r + θ))) := by
  let Tθ := translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ
  let I_ : ℝ → ℝ := fun y ↦
    ε ^ 2 * invDefCurv Tθ y * invDefCurv (g - Tθ) y +
      invStress W_star (invDefStrain hlam Tθ y) * invDefStrain hlam (g - Tθ) y
  have hI_int : IntervalIntegrable I_ volume 0 lam :=
    ((intervalIntegrable_invDefCurv_mul hlam Tθ (g - Tθ)).const_mul (ε ^ 2) |>.congr
      fun _ _ ↦ by ring).add
      ((((continuous_invStress hWs).comp (continuous_invDefStrain hlam Tθ)).mul
        (continuous_invDefStrain hlam (g - Tθ))).intervalIntegrable 0 lam)
  have hqrθ : q ≤ r + θ := by linarith [hθ.1]
  have hrsθ : r + θ ≤ s + θ := by linarith [hrs]
  have hstθ : s + θ ≤ t := by linarith [hθ.2]
  have hT_c := invDefCurv_translationFamily_ae hlam hq0 hqr hrs hst htl hB1 hB2 hθ
  have hT_s := fun {y : ℝ} hy ↦
    (invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy).trans
      (translationStrainFun_def hlam h q r s t θ y)
  have hsub_c := invDefCurv_sub_ae g Tθ
  have h0q : ∫ y in (0 : ℝ)..q, I_ y = ∫ y in (0 : ℝ)..q,
      (ε ^ 2 * invDefCurv h y * (invDefCurv g y - invDefCurv h y) +
        invStress W_star (invDefStrain hlam h y) *
          (invDefStrain hlam g y - invDefStrain hlam h y)) := by
    refine intervalIntegral_congr_Ioo hq0 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioo 0 q ⊆ Ioo 0 lam from fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) hT_c,
      ae_restrict_of_ae_restrict_of_subset
        (show Ioo 0 q ⊆ Ioo 0 lam from fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) hsub_c,
      ae_restrict_mem measurableSet_Ioo] with y hcy hsy hy
    have hyIcc : y ∈ Icc 0 lam := ⟨hy.1.le, by linarith [hy.2]⟩
    dsimp [I_]
    rw [hsy, hcy, ite_eq_left hy.2.le, invDefStrain_sub, hT_s hyIcc, ite_eq_left hy.2.le]
  have hqr_int : ∫ y in q..(r + θ), I_ y =
      invStress W_star 0 * (invDefVal hlam g (r + θ) - invDefVal hlam g q) := by
    have hc : ∫ y in q..(r + θ), I_ y =
        ∫ y in q..(r + θ), invStress W_star 0 * invDefStrain hlam g y := by
      refine intervalIntegral_congr_Ioo hqrθ ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo q (r + θ) ⊆ Ioo 0 lam from
            fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hT_c,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp [I_]
      rw [hcy, ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le,
        invDefStrain_sub, hT_s hyIcc, ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
      ring
    rw [hc, intervalIntegral.integral_const_mul,
      integral_invDefStrain_eq_sub hlam g ⟨hq0, by linarith⟩ ⟨by linarith, by linarith⟩]
  have hrs_int : ∫ y in (r + θ)..(s + θ), I_ y = ∫ z in r..s,
      (ε ^ 2 * invDefCurv h z * (invDefCurv g (z + θ) - invDefCurv h z) +
        invStress W_star (invDefStrain hlam h z) *
          (invDefStrain hlam g (z + θ) - invDefStrain hlam h z)) := by
    let F : ℝ → ℝ := fun z ↦
      ε ^ 2 * invDefCurv h z * (invDefCurv g (z + θ) - invDefCurv h z) +
        invStress W_star (invDefStrain hlam h z) *
          (invDefStrain hlam g (z + θ) - invDefStrain hlam h z)
    have hc : ∫ y in (r + θ)..(s + θ), I_ y = ∫ y in (r + θ)..(s + θ), F (y - θ) := by
      refine intervalIntegral_congr_Ioo hrsθ ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo (r + θ) (s + θ) ⊆ Ioo 0 lam from
            fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hT_c,
        ae_restrict_of_ae_restrict_of_subset
          (show Ioo (r + θ) (s + θ) ⊆ Ioo 0 lam from
            fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hsub_c,
        ae_restrict_mem measurableSet_Ioo] with y hcy hsy hy
      have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp [I_, F]
      rw [hsy, hcy, ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge,
        ite_eq_left hy.2.le, invDefStrain_sub, hT_s hyIcc,
        ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le,
        sub_add_cancel]
    rw [hc, intervalIntegral.integral_comp_sub_right F θ]
    simp only [add_sub_cancel_right]
    dsimp only [F]
  have hst_int : ∫ y in (s + θ)..t, I_ y =
      invStress W_star 0 * (invDefVal hlam g t - invDefVal hlam g (s + θ)) := by
    have hc : ∫ y in (s + θ)..t, I_ y =
        ∫ y in (s + θ)..t, invStress W_star 0 * invDefStrain hlam g y := by
      refine intervalIntegral_congr_Ioo hstθ ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo (s + θ) t ⊆ Ioo 0 lam from
            fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hT_c,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp [I_]
      rw [hcy, ite_eq_right (by linarith [hy.1]), ite_eq_right (by linarith [hy.1]),
        ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le,
        invDefStrain_sub, hT_s hyIcc, ite_eq_right (by linarith [hy.1]),
        ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
      ring
    rw [hc, intervalIntegral.integral_const_mul,
      integral_invDefStrain_eq_sub hlam g ⟨by linarith, by linarith⟩ ⟨by linarith, htl⟩]
  have htl_int : ∫ y in t..lam, I_ y = ∫ y in t..lam,
      (ε ^ 2 * invDefCurv h y * (invDefCurv g y - invDefCurv h y) +
        invStress W_star (invDefStrain hlam h y) *
          (invDefStrain hlam g y - invDefStrain hlam h y)) := by
    refine intervalIntegral_congr_Ioo htl ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioo t lam ⊆ Ioo 0 lam from fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩) hT_c,
      ae_restrict_of_ae_restrict_of_subset
        (show Ioo t lam ⊆ Ioo 0 lam from fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩) hsub_c,
      ae_restrict_mem measurableSet_Ioo] with y hcy hsy hy
    have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1], hy.2.le⟩
    dsimp [I_]
    rw [hsy, hcy, ite_eq_right (by linarith [hy.1]), ite_eq_right (by linarith [hy.1]),
      ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge, invDefStrain_sub, hT_s hyIcc,
      ite_eq_right (by linarith [hy.1]), ite_eq_right (by linarith [hy.1]),
      ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge]
  rw [firstVariation_def]
  change ∫ y in (0 : ℝ)..lam, I_ y = _
  rw [intervalIntegral_split5 q (r + θ) (s + θ) t hq0 hqrθ hrsθ hstθ htl hI_int,
    h0q, hqr_int, hrs_int, hst_int, htl_int]
  ring

/-- **Theorem 4.3 (`\label{thfam}` equilibrium preservation)**: every member `T(θ)` (`θ ∈ (q - r,
t - s)`) of the translated family is a variational equilibrium. -/
theorem isEquilibrium_translationFamily {ε : ℝ} {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} (heq : IsEquilibrium ε W_star hlam h)
    {q r s t : ℝ} (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h)
    {θ : ℝ} (hθ : θ ∈ Ioo (q - r) (t - s)) :
    IsEquilibrium ε W_star hlam
      (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) := by
  let Tθ := translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ
  obtain ⟨hh_adm, heq_fv⟩ := (isEquilibrium_def ε W_star hlam h).1 heq
  rw [isEquilibrium_def]
  refine ⟨translationFamily_mem_admissibleSet hlam hh_adm hq0 hqr hrs hst htl hB1 hB2 hθ,
    fun g hg ↦ ?_⟩
  obtain ⟨hg0, hgl, hg_str⟩ := (mem_admissibleSet_iff hlam g).1 hg
  have hB1' := brokenSet_Icc_of_Ioc hqr hlam hB1
  have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  have hqrθ : q < r + θ := by linarith [hθ.1]
  have hstθ : s + θ < t := by linarith [hθ.2]
  have hqIcc : q ∈ Icc 0 lam := ⟨hq0, by linarith⟩
  have hrθIcc : r + θ ∈ Icc 0 lam := ⟨by linarith, by linarith⟩
  have hsθIcc : s + θ ∈ Icc 0 lam := ⟨by linarith, by linarith⟩
  have htIcc : t ∈ Icc 0 lam := ⟨by linarith, htl⟩
  obtain ⟨hv2, hz2⟩ := eq_strain_zero_of_val_eq hlam hg hqrθ hqIcc hrθIcc
  obtain ⟨hv4, hz4⟩ := eq_strain_zero_of_val_eq hlam hg hstθ hsθIcc htIcc
  obtain ⟨v₂, p₂, dp₂, hv₂_c, hp₂_c, hdp₂_c, hdv₂, hdp₂, hv2a, hv2b, hp2a, hp2b, hp2_nn⟩ :=
    exists_monotone_poly_bridge hqr hv2 (hg_str q hqIcc) (hg_str (r + θ) hrθIcc) hz2
  obtain ⟨v₄, p₄, dp₄, hv₄_c, hp₄_c, hdp₄_c, hdv₄, hdp₄, hv4a, hv4b, hp4a, hp4b, hp4_nn⟩ :=
    exists_monotone_poly_bridge hst hv4 (hg_str (s + θ) hsθIcc) (hg_str t htIcc) hz4
  obtain ⟨ζ, hζ_val, hζ_str, hζ_curv⟩ :=
    exists_barH2_glue_five_with_shift hlam g (x₁ := q) (x₂ := r) (x₃ := s) (x₄ := t) (c := -θ)
      hq0 hqr hrs hst htl (by linarith) (by linarith) hv₂_c hp₂_c hdp₂_c hdv₂ hdp₂
      hv₄_c hp₄_c hdp₄_c hdv₄ hdp₄
      ⟨hv2a, by simpa only [sub_neg_eq_add] using hv2b⟩
      ⟨by simpa only [sub_neg_eq_add] using hv4a, hv4b⟩
      ⟨hp2a, by simpa only [sub_neg_eq_add] using hp2b⟩
      ⟨by simpa only [sub_neg_eq_add] using hp4a, hp4b⟩
  have hζ_adm : ζ ∈ admissibleSet hlam := by
    rw [mem_admissibleSet_iff]
    refine ⟨?_, ?_, fun y hy ↦ ?_⟩
    · rw [hζ_val 0 (left_mem_Icc.2 hlam.le), ite_eq_left hq0, hg0]
    · rw [hζ_val lam (right_mem_Icc.2 hlam.le)]
      split_ifs with h₁ h₂ h₃ h₄
      · linarith
      · linarith
      · linarith
      · rw [show lam = t by linarith, hv4b, show t = lam by linarith, hgl]
      · exact hgl
    · rw [hζ_str y hy]
      split_ifs with h₁ h₂ h₃ h₄
      · exact hg_str y hy
      · exact hp2_nn y ⟨(not_le.1 h₁).le, h₂⟩
      · simp only [sub_neg_eq_add]
        exact hg_str (y + θ) ⟨by linarith [not_le.1 h₂], by linarith⟩
      · exact hp4_nn y ⟨(not_le.1 h₃).le, h₄⟩
      · exact hg_str y hy
  have h_eq_ζ := heq_fv ζ hζ_adm
  let J : ℝ → ℝ := fun y ↦
    ε ^ 2 * invDefCurv h y * invDefCurv (ζ - h) y +
      invStress W_star (invDefStrain hlam h y) * invDefStrain hlam (ζ - h) y
  have hJ_int : IntervalIntegrable J volume 0 lam :=
    ((intervalIntegrable_invDefCurv_mul hlam h (ζ - h)).const_mul (ε ^ 2) |>.congr
      fun _ _ ↦ by ring).add
      ((((continuous_invStress hWs).comp (continuous_invDefStrain hlam h)).mul
        (continuous_invDefStrain hlam (ζ - h))).intervalIntegrable 0 lam)
  have hsub_c := invDefCurv_sub_ae ζ h
  have hc_hB1 := ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam h isClosed_Icc
    fun y hy ↦ ((mem_brokenSet_iff hlam h y).1 (hB1' hy)).2
  have hc_hB2 := ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam h isClosed_Icc
    fun y hy ↦ ((mem_brokenSet_iff hlam h y).1 (hB2' hy)).2
  have h_0q : ∫ y in (0 : ℝ)..q, J y = ∫ y in (0 : ℝ)..q,
      (ε ^ 2 * invDefCurv h y * (invDefCurv g y - invDefCurv h y) +
        invStress W_star (invDefStrain hlam h y) *
          (invDefStrain hlam g y - invDefStrain hlam h y)) := by
    refine intervalIntegral_congr_Ioo hq0 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioo 0 q ⊆ Ioo 0 lam from fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) hζ_curv,
      ae_restrict_of_ae_restrict_of_subset
        (show Ioo 0 q ⊆ Ioo 0 lam from fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) hsub_c,
      ae_restrict_mem measurableSet_Ioo] with y hcy hsy hy
    have hyIcc : y ∈ Icc 0 lam := ⟨hy.1.le, by linarith [hy.2]⟩
    dsimp [J]; rw [hsy, hcy, ite_eq_left hy.2.le, invDefStrain_sub, hζ_str y hyIcc,
      ite_eq_left hy.2.le]
  have h_qr : ∫ y in q..r, J y =
      invStress W_star 0 * (invDefVal hlam g (r + θ) - invDefVal hlam g q) := by
    have hc : ∫ y in q..r, J y = ∫ y in q..r, invStress W_star 0 * invDefStrain hlam (ζ - h) y := by
      refine intervalIntegral_congr_Ioo hqr.le ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo q r ⊆ Ioo 0 lam ∩ Icc q r from
            fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, Ioo_subset_Icc_self hy⟩) hc_hB1,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hyB := (mem_brokenSet_iff hlam h y).1 (hB1' (Ioo_subset_Icc_self hy))
      dsimp [J]; rw [hcy, Pi.zero_apply, hyB.2]; ring
    have hζq : invDefVal hlam ζ q = invDefVal hlam g q := by
      rw [hζ_val q hqIcc, ite_eq_left le_rfl]
    have hζr : invDefVal hlam ζ r = invDefVal hlam g (r + θ) := by
      rw [hζ_val r ⟨by linarith, by linarith⟩, ite_eq_right hqr.not_ge, ite_eq_left le_rfl, hv2b]
    have hhq : invDefVal hlam h q = invDefVal hlam h r :=
      (val_const_on_broken_Icc hlam hqr.le hB1' (left_mem_Icc.2 hqr.le)).2
    rw [hc, intervalIntegral.integral_const_mul,
      integral_invDefStrain_eq_sub hlam (ζ - h) hqIcc ⟨by linarith, by linarith⟩,
      invDefVal_sub, invDefVal_sub, hζq, hζr, hhq]; ring
  have h_rs : ∫ y in r..s, J y = ∫ y in r..s,
      (ε ^ 2 * invDefCurv h y * (invDefCurv g (y + θ) - invDefCurv h y) +
        invStress W_star (invDefStrain hlam h y) *
          (invDefStrain hlam g (y + θ) - invDefStrain hlam h y)) := by
    refine intervalIntegral_congr_Ioo hrs.le ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioo r s ⊆ Ioo 0 lam from fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hζ_curv,
      ae_restrict_of_ae_restrict_of_subset
        (show Ioo r s ⊆ Ioo 0 lam from fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hsub_c,
      ae_restrict_mem measurableSet_Ioo] with y hcy hsy hy
    have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    dsimp [J]
    rw [hsy, hcy, ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le,
      sub_neg_eq_add, invDefStrain_sub, hζ_str y hyIcc,
      ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le,
      sub_neg_eq_add]
  have h_st : ∫ y in s..t, J y =
      invStress W_star 0 * (invDefVal hlam g t - invDefVal hlam g (s + θ)) := by
    have hc : ∫ y in s..t, J y = ∫ y in s..t, invStress W_star 0 * invDefStrain hlam (ζ - h) y := by
      refine intervalIntegral_congr_Ioo hst.le ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo s t ⊆ Ioo 0 lam ∩ Icc s t from
            fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, Ioo_subset_Icc_self hy⟩) hc_hB2,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hyB := (mem_brokenSet_iff hlam h y).1 (hB2' (Ioo_subset_Icc_self hy))
      dsimp [J]; rw [hcy, Pi.zero_apply, hyB.2]; ring
    have hζs : invDefVal hlam ζ s = invDefVal hlam g (s + θ) := by
      rw [hζ_val s ⟨by linarith, by linarith⟩, ite_eq_right (by linarith),
        ite_eq_right hrs.not_ge, ite_eq_left le_rfl, sub_neg_eq_add]
    have hζt : invDefVal hlam ζ t = invDefVal hlam g t := by
      rw [hζ_val t htIcc, ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right hst.not_ge, ite_eq_left le_rfl, hv4b]
    have hhs : invDefVal hlam h s = invDefVal hlam h t :=
      (val_const_on_broken_Icc hlam hst.le hB2' (left_mem_Icc.2 hst.le)).2
    rw [hc, intervalIntegral.integral_const_mul,
      integral_invDefStrain_eq_sub hlam (ζ - h) ⟨by linarith, by linarith⟩ htIcc,
      invDefVal_sub, invDefVal_sub, hζs, hζt, hhs]; ring
  have h_tl : ∫ y in t..lam, J y = ∫ y in t..lam,
      (ε ^ 2 * invDefCurv h y * (invDefCurv g y - invDefCurv h y) +
        invStress W_star (invDefStrain hlam h y) *
          (invDefStrain hlam g y - invDefStrain hlam h y)) := by
    refine intervalIntegral_congr_Ioo htl ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioo t lam ⊆ Ioo 0 lam from fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩) hζ_curv,
      ae_restrict_of_ae_restrict_of_subset
        (show Ioo t lam ⊆ Ioo 0 lam from fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩) hsub_c,
      ae_restrict_mem measurableSet_Ioo] with y hcy hsy hy
    have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1], hy.2.le⟩
    dsimp [J]
    rw [hsy, hcy, ite_eq_right (by linarith [hy.1]), ite_eq_right (by linarith [hy.1]),
      ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge, invDefStrain_sub, hζ_str y hyIcc,
      ite_eq_right (by linarith [hy.1]), ite_eq_right (by linarith [hy.1]),
      ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge]
  have hJ_eq : firstVariation ε W_star hlam h (ζ - h) =
      firstVariation ε W_star hlam Tθ (g - Tθ) := by
    rw [firstVariation_def, firstVariation_translationFamily_sub_eq hWs hlam hq0 hqr hrs hst htl
      hB1 hB2 hθ g]
    change ∫ y in (0 : ℝ)..lam, J y = _
    rw [intervalIntegral_split5 q r s t hq0 hqr.le hrs.le hst.le htl hJ_int,
      h_0q, h_qr, h_rs, h_st, h_tl]
    ring
  linarith

/-! ### 3. Fréchet Derivative `T'(0) = -ξ_G` and Non-Isolation -/

/-- Pointwise derivative of `θ ↦ T(θ)(y)` at any `θ₀ ∈ (q - r, t - s)` and `y ∈ [0, lam]`. -/
theorem hasDerivAt_invDefVal_translationFamily (hlam : 0 < lam) {h : BarH2 lam} {q r s t : ℝ}
    (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (q - r) (t - s)) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    HasDerivAt
        (fun θ ↦ invDefVal hlam
          (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) y)
        (if y ∈ Ioo (r + θ₀) (s + θ₀) then -invDefStrain hlam h (y - θ₀) else 0) θ₀ := by
  let T := translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2
  have hrIoo : r ∈ Ioo 0 lam := ⟨by linarith, by linarith⟩
  have hsIoo : s ∈ Ioo 0 lam := ⟨by linarith, by linarith⟩
  have hr_str : invDefStrain hlam h r = 0 := ((mem_brokenSet_iff hlam h r).1 (hB1 ⟨hqr, le_rfl⟩)).2
  have hs_str : invDefStrain hlam h s = 0 := ((mem_brokenSet_iff hlam h s).1 (hB2 ⟨le_rfl, hst⟩)).2
  have hT_eval : ∀ θ ∈ Ioo (q - r) (t - s),
      invDefVal hlam (T θ) y = translationFun hlam h q r s t θ y := fun θ hθ ↦
    invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy
  have hIoo_mem : Ioo (q - r) (t - s) ∈ 𝓝 θ₀ := Ioo_mem_nhds hθ₀.1 hθ₀.2
  rcases lt_trichotomy y (r + θ₀) with hy_lt | rfl | hy_gt
  · rw [ite_eq_right (show y ∉ Ioo (r + θ₀) (s + θ₀) from fun hm ↦ hy_lt.not_ge hm.1.le)]
    let c₀ : ℝ := if y ≤ q then invDefVal hlam h y else invDefVal hlam h r
    refine (hasDerivAt_const θ₀ c₀).congr_of_eventuallyEq ?_
    filter_upwards [hIoo_mem, Ioi_mem_nhds (by linarith : y - r < θ₀)] with θ hθ (hθ_gt : y - r < θ)
    rw [hT_eval θ hθ, translationFun_def]
    by_cases hq : y ≤ q
    · simp [c₀, hq]
    · simp [c₀, hq, (by linarith : y ≤ r + θ)]
  · rw [ite_eq_right (show r + θ₀ ∉ Ioo (r + θ₀) (s + θ₀) from fun hm ↦ lt_irrefl _ hm.1)]
    let f₁ : ℝ → ℝ := fun θ ↦ invDefVal hlam h (r + θ₀ - θ)
    let f₂ : ℝ → ℝ := fun _ ↦ invDefVal hlam h r
    have hr' : r + θ₀ - θ₀ ∈ Ioo 0 lam := by simpa only [add_sub_cancel_right] using hrIoo
    have hdf₁ : HasDerivAt f₁ 0 θ₀ :=
      ((hasDerivAt_invDefVal hlam h hr').comp θ₀
        ((hasDerivAt_id θ₀).const_sub (r + θ₀))).congr_deriv (by
          simp [add_sub_cancel_right, hr_str])
    have hite : HasDerivAt (fun θ ↦ if θ ≤ θ₀ then f₁ θ else f₂ θ) 0 θ₀ := by
      have hsub := ((hasDerivAt_iff_tendsto_slope_left_right.1 hdf₁).1)
      have hadd := ((hasDerivAt_iff_tendsto_slope_left_right.1 (hasDerivAt_const θ₀
        (invDefVal hlam h r))).2)
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      refine ⟨(hsub.mono_left (nhdsWithin_mono θ₀ (fun _ _ ↦ by trivial))).congr' ?_,
        (hadd.mono_left (nhdsWithin_mono θ₀ (fun _ _ ↦ by trivial))).congr' ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < θ₀)
        simp [slope_def_field, hθ.le]
      · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ₀ < θ)
        simp [slope_def_field, not_le.2 hθ, f₁, f₂]
    refine hite.congr_of_eventuallyEq ?_
    filter_upwards [hIoo_mem, Ioi_mem_nhds (by linarith : θ₀ - (s - r) < θ₀)] with θ hθ
      (hθ_gt : θ₀ - (s - r) < θ)
    rw [hT_eval θ hθ, translationFun_def, ite_eq_right (by linarith [hθ₀.1])]
    by_cases hle : θ ≤ θ₀
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [ite_eq_left le_rfl, ite_eq_left le_rfl]; simp [f₁]
      · rw [ite_eq_left hlt.le, ite_eq_right (by linarith : ¬ (r + θ₀ ≤ r + θ)),
          ite_eq_left (by linarith : r + θ₀ ≤ s + θ)]
    · rw [ite_eq_right hle, ite_eq_left (by linarith : r + θ₀ ≤ r + θ)]
  · rcases lt_trichotomy y (s + θ₀) with hy_lt_s | rfl | hy_gt_s
    · rw [ite_eq_left (show y ∈ Ioo (r + θ₀) (s + θ₀) from ⟨hy_gt, hy_lt_s⟩)]
      have hyθ_Ioo : y - θ₀ ∈ Ioo 0 lam := ⟨by linarith, by linarith⟩
      have hd : HasDerivAt (fun θ ↦ invDefVal hlam h (y - θ))
          (-invDefStrain hlam h (y - θ₀)) θ₀ :=
        ((hasDerivAt_invDefVal hlam h hyθ_Ioo).comp θ₀
          ((hasDerivAt_id θ₀).const_sub y)).congr_deriv (by ring)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hIoo_mem, Ioo_mem_nhds (by linarith : y - s < θ₀) (by linarith : θ₀ < y - r)]
        with θ hθ (hθ1 : θ ∈ Ioo (y - s) (y - r))
      rw [hT_eval θ hθ, translationFun_def, ite_eq_right (by linarith [hθ.1, hθ1.2]),
        ite_eq_right (by linarith [hθ1.2]), ite_eq_left (by linarith [hθ1.1])]
    · rw [ite_eq_right (show s + θ₀ ∉ Ioo (r + θ₀) (s + θ₀) from fun hm ↦ lt_irrefl _ hm.2)]
      let f₁ : ℝ → ℝ := fun _ ↦ invDefVal hlam h s
      let f₂ : ℝ → ℝ := fun θ ↦ invDefVal hlam h (s + θ₀ - θ)
      have hs' : s + θ₀ - θ₀ ∈ Ioo 0 lam := by simpa only [add_sub_cancel_right] using hsIoo
      have hdf₂ : HasDerivAt f₂ 0 θ₀ :=
        ((hasDerivAt_invDefVal hlam h hs').comp θ₀
          ((hasDerivAt_id θ₀).const_sub (s + θ₀))).congr_deriv (by
            simp [add_sub_cancel_right, hs_str])
      have hite : HasDerivAt (fun θ ↦ if θ ≤ θ₀ then f₁ θ else f₂ θ) 0 θ₀ := by
        have hsub := ((hasDerivAt_iff_tendsto_slope_left_right.1 (hasDerivAt_const θ₀
          (invDefVal hlam h s))).1)
        have hadd := ((hasDerivAt_iff_tendsto_slope_left_right.1 hdf₂).2)
        rw [hasDerivAt_iff_tendsto_slope_left_right]
        refine ⟨(hsub.mono_left (nhdsWithin_mono θ₀ (fun _ _ ↦ by trivial))).congr' ?_,
          (hadd.mono_left (nhdsWithin_mono θ₀ (fun _ _ ↦ by trivial))).congr' ?_⟩
        · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < θ₀)
          simp [slope_def_field, hθ.le, f₁]
        · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ₀ < θ)
          simp [slope_def_field, not_le.2 hθ, f₁, f₂]
      refine hite.congr_of_eventuallyEq ?_
      filter_upwards [hIoo_mem, Iio_mem_nhds (by linarith : θ₀ < θ₀ + (s - r))] with θ hθ
        (hθ_lt : θ < θ₀ + (s - r))
      rw [hT_eval θ hθ, translationFun_def, ite_eq_right (by linarith [hθ.1, hθ_lt]),
        ite_eq_right (by linarith [hθ_lt])]
      by_cases hle : θ ≤ θ₀
      · rw [ite_eq_left hle]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [ite_eq_left le_rfl]; simp [f₁]
        · rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ₀.2])]
      · rw [ite_eq_right hle, ite_eq_left (by linarith)]
    · rw [ite_eq_right (show y ∉ Ioo (r + θ₀) (s + θ₀) from fun hm ↦ hy_gt_s.not_ge hm.2.le)]
      let c₀ : ℝ := if y ≤ t then invDefVal hlam h s else invDefVal hlam h y
      refine (hasDerivAt_const θ₀ c₀).congr_of_eventuallyEq ?_
      filter_upwards [hIoo_mem, Iio_mem_nhds (by linarith : θ₀ < y - s)] with θ hθ
        (hθ_lt : θ < y - s)
      rw [hT_eval θ hθ, translationFun_def, ite_eq_right (by linarith [hθ.1, hθ_lt]),
        ite_eq_right (by linarith [hθ_lt]), ite_eq_right (by linarith [hθ_lt])]

/-- Pointwise derivative at `θ₀ = 0`: `(d/dθ)|_{θ=0} T(θ)(y) = -ξ_G(y)` for `y ∈ [0, lam]`. -/
theorem hasDerivAt_invDefVal_translationFamily_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {q r s t : ℝ} (hq0 : 0 ≤ q) (hqr : q < r)
    (hrs : r < s) (hst : s < t) (htl : t ≤ lam) (hB1 : Ioc q r ⊆ brokenSet hlam h)
    (hB2 : Ico s t ⊆ brokenSet hlam h) (hG : Ioo r s ⊆ goodSet hlam h)
    (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    HasDerivAt
        (fun θ ↦ invDefVal hlam
          (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) y)
        (-invDefVal hlam (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) y) 0 := by
  have hd := hasDerivAt_invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2
    ⟨sub_neg.2 hqr, sub_pos.2 hst⟩ hy
  convert hd using 1
  by_cases hy_rs : y ∈ Ioo r s
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by simpa using hy_rs) hnot,
      (unbrokenTranslationMode_eq_on_Icc hε hWs hlam heq hrs hG hr hs
        (Ioo_subset_Icc_self hy_rs)).1, sub_zero]
  · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd (by simpa using hmem) hy_rs,
      (unbrokenTranslationMode_eq_zero_outside hε hWs hlam heq hrs hG hr hs).1 y hy hy_rs,
      neg_zero]

/-- **Fréchet derivative `T'(0) = -ξ_G` in `BarH2 lam`** (`1D_Dissipation.tex:771`). -/
theorem hasDerivAt_translationFamily_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {q r s t : ℝ} (hq0 : 0 ≤ q) (hqr : q < r)
    (hrs : r < s) (hst : s < t) (htl : t ≤ lam) (hB1 : Ioc q r ⊆ brokenSet hlam h)
    (hB2 : Ico s t ⊆ brokenSet hlam h) (hG : Ioo r s ⊆ goodSet hlam h)
    (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h) :
    HasDerivAt (fun θ ↦ translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ)
      (-(unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs)) 0 := by
  let T := translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2
  let ξ := unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs
  have hB1' := brokenSet_Icc_of_Ioc hqr hlam hB1
  have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  let K₂ : ℝ → ℝ := iteratedDeriv 2 (invDefVal hlam h)
  let K₃ : ℝ → ℝ := iteratedDeriv 3 (invDefVal hlam h)
  let F₃ : ℝ → ℝ := fun y ↦
    (ε ^ 2)⁻¹ * (invStress W_star (invDefStrain hlam h y) - duBoisReymondConst W_star hlam h μ)
  have hF3_cont : Continuous F₃ := continuous_const.mul
    (((continuous_invStress hWs).comp (continuous_invDefStrain hlam h)).sub continuous_const)
  have hF3_eq : ∀ y ∈ Ioo r s, K₃ y = F₃ y := fun y hy ↦ by
    dsimp [K₃, F₃]
    rw [← iteratedDeriv_three_eq_on_goodSet hε hWs hlam hm hG isOpen_Ioo isPreconnected_Ioo hy,
      inv_mul_cancel_left₀ (sq_pos_of_pos hε).ne']
  have hc2_Ioo : ContDiffOn ℝ 2 (invDefVal hlam h) (Ioo 0 lam) :=
    (contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm).mono Ioo_subset_Icc_self
  have hK2_cont_Ioo : ContinuousOn K₂ (Ioo 0 lam) := by
    have heq2 : deriv (deriv (invDefVal hlam h)) = K₂ := funext fun y ↦ by
      dsimp [K₂]; rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcd0 : ContDiffOn ℝ 0 (deriv (deriv (invDefVal hlam h))) (Ioo 0 lam) :=
      (hc2_Ioo.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).deriv_of_isOpen isOpen_Ioo (m := 0)
        le_rfl
    exact heq2 ▸ hcd0.continuousOn
  have hrs_Ioo : Icc r s ⊆ Ioo 0 lam := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hK2_cont : ContinuousOn K₂ (Icc r s) := hK2_cont_Ioo.mono hrs_Ioo
  have hK2_r : K₂ r = 0 := by
    dsimp [K₂]
    rw [iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h ⟨by linarith, by linarith⟩]
    exact iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq
      (crackFaces_subset_brokenSet hlam h hr)
  have hK2_s : K₂ s = 0 := by
    dsimp [K₂]
    rw [iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h ⟨by linarith, by linarith⟩]
    exact iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq
      (crackFaces_subset_brokenSet hlam h hs)
  have hc4 := contDiffOn_four_goodSet_of_isMeasureEquilibrium hε hWs hlam hm hG isOpen_Ioo
    isPreconnected_Ioo
  have hK2_deriv : ∀ y ∈ Ioo r s, HasDerivAt K₂ (F₃ y) y := fun y hy ↦ by
    have hcd2 : ContDiffOn ℝ 2 K₂ (Ioo r s) := by
      have heq2 : deriv (deriv (invDefVal hlam h)) = K₂ := funext fun z ↦ by
        dsimp [K₂]; rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact heq2 ▸ ((hc4.deriv_of_isOpen isOpen_Ioo (m := 3) le_rfl).deriv_of_isOpen isOpen_Ioo
        (m := 2) le_rfl)
    have hdiff := (hcd2.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).differentiableAt (by norm_num)
    rw [← hF3_eq y hy]
    have h3 : K₃ y = deriv K₂ y := by dsimp [K₃, K₂]; rw [iteratedDeriv_succ]
    rw [h3]; exact hdiff.hasDerivAt
  obtain ⟨M₃₀, hM₃₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF3_cont.continuousOn (s := Icc r s))
  let M₃ : ℝ := max M₃₀ 0
  have hM3_nn : 0 ≤ M₃ := le_max_right _ _
  have hF3_bd : ∀ y ∈ Icc r s, |F₃ y| ≤ M₃ := fun y hy ↦
    (Real.norm_eq_abs _ ▸ hM₃₀ y hy).trans (le_max_left _ _)
  have hK2_r_bd : ∀ y ∈ Icc r s, |K₂ y| ≤ M₃ * (y - r) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hlt
    · simp [hK2_r]
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope K₂ F₃ hlt
        (hK2_cont.mono (Icc_subset_Icc_right hy.2))
        (fun z hz ↦ hK2_deriv z ⟨hz.1, hz.2.trans_le hy.2⟩)
      rw [hK2_r, sub_zero] at hsl
      have hmul : K₂ y = F₃ c * (y - r) := by
        rw [hsl, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
      rw [hmul, abs_mul, abs_of_pos (sub_pos.2 hlt)]
      exact mul_le_mul_of_nonneg_right (hF3_bd c ⟨hc.1.le, hc.2.le.trans hy.2⟩)
        (sub_pos.2 hlt).le
  have hK2_s_bd : ∀ y ∈ Icc r s, |K₂ y| ≤ M₃ * (s - y) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · simp [hK2_s]
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope K₂ F₃ hlt
        (hK2_cont.mono (Icc_subset_Icc_left hy.1))
        (fun z hz ↦ hK2_deriv z ⟨hy.1.trans_lt hz.1, hz.2⟩)
      rw [hK2_s, zero_sub] at hsl
      have hmul : K₂ y = -(F₃ c * (s - y)) := by
        linarith [(div_eq_iff (sub_pos.2 hlt).ne').1 hsl.symm]
      rw [hmul, abs_neg, abs_mul, abs_of_pos (sub_pos.2 hlt)]
      exact mul_le_mul_of_nonneg_right (hF3_bd c ⟨hy.1.trans hc.1.le, hc.2.le⟩)
        (sub_pos.2 hlt).le
  have hF3_uc : UniformContinuousOn F₃ (Icc r s) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF3_cont.continuousOn
  have hw_test : ∀ θ ∈ Ioo (q - r) (t - s), θ⁻¹ • (T θ - h) + ξ ∈ testSubmodule hlam :=
    fun θ hθ ↦ by
    have hξm := ((mem_admissibleVariations_iff hlam h ξ).1
      ((mem_reducedVariations_iff hlam h ξ).1
        (unbrokenTranslationMode_mem_reducedVariations hε hWs hlam heq hrs hG hr hs)).1).1
    obtain ⟨hξ0, hξl⟩ := (mem_testSubmodule_iff hlam ξ).1 hξm
    have hT0 : invDefVal hlam (T θ) 0 = invDefVal hlam h 0 := by
      rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ
        (left_mem_Icc.2 hlam.le), translationFun_def, ite_eq_left hq0]
    have hTl : invDefVal hlam (T θ) lam = invDefVal hlam h lam := by
      rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ
        (right_mem_Icc.2 hlam.le), translationFun_def]
      split_ifs with h₁ h₂ h₃ h₄
      · linarith
      · linarith [hθ.2]
      · linarith [hθ.2]
      · rw [(val_const_on_broken_Icc hlam hst.le hB2' (left_mem_Icc.2 hst.le)).2,
          show t = lam by linarith]
      · rfl
    rw [mem_testSubmodule_iff]
    refine ⟨?_, ?_⟩
    · rw [invDefVal_add, invDefVal_smul, invDefVal_sub, hT0, hξ0]; ring
    · rw [invDefVal_add, invDefVal_smul, invDefVal_sub, hTl, hξl]; ring
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro r_tol hr_tol
  let C_p : ℝ := 2 * lam + 2 * lam ^ 2 + 1
  have hCp_pos : 0 < C_p := by dsimp [C_p]; positivity
  let ε_tol : ℝ := (r_tol / (2 * C_p)) ^ 2
  have hε_tol : 0 < ε_tol := by positivity
  let η : ℝ := Real.sqrt (ε_tol / (2 * lam))
  have hη_pos : 0 < η := Real.sqrt_pos.2 (div_pos hε_tol (by positivity))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.1 hF3_uc η hη_pos
  let δ₀ : ℝ := min (r - q) (min (t - s) ((s - r) / 3))
  have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.2 hqr) (lt_min (sub_pos.2 hst) (by linarith))
  let δ : ℝ := min δ₀ (min δ₁ (ε_tol / (16 * M₃ ^ 2 + 2)))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min hδ₁_pos (div_pos hε_tol (by positivity)))
  refine ⟨δ, hδ_pos, fun θ hθ_ne hθ_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hθ_dist
  have hθ_ne0 : θ ≠ 0 := hθ_ne
  have hθ_lt_δ₀ : |θ| < δ₀ := hθ_dist.trans_le (min_le_left _ _)
  have hθ_lt_δ₁ : |θ| < δ₁ := hθ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_lt_tail : |θ| < ε_tol / (16 * M₃ ^ 2 + 2) :=
    hθ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hθ_Ioo : θ ∈ Ioo (q - r) (t - s) := by
    have h1 := abs_lt.1 (hθ_lt_δ₀.trans_le (min_le_left _ _))
    have h2 := abs_lt.1 (hθ_lt_δ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨by linarith, by linarith⟩
  have hθ_sr : |θ| < (s - r) / 3 :=
    hθ_lt_δ₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let w := θ⁻¹ • (T θ - h) + ξ
  have hw_eq : θ⁻¹ • (T (0 + θ) - T 0) - (-ξ) = w := by
    have hT0 : T 0 = h := translationFamily_zero hlam h hq0 hqr hrs hst htl hB1 hB2
    rw [zero_add, hT0, sub_neg_eq_add]
  rw [dist_eq_norm, hw_eq]
  let a₁ := min r (r + θ); let a₂ := max r (r + θ)
  let a₃ := min s (s + θ); let a₄ := max s (s + θ)
  have h0a₁ : 0 ≤ a₁ := by
    rcases abs_lt.1 (hθ_lt_δ₀.trans_le (min_le_left _ _)) with ⟨h1, _⟩
    exact le_min (by linarith) (by linarith)
  have ha₁₂ : a₁ ≤ a₂ := min_le_max
  have ha₂₃ : a₂ ≤ a₃ := by
    have h_abs := abs_lt.1 hθ_sr
    exact max_le (le_min hrs.le (by linarith)) (le_min (by linarith) (by linarith))
  have ha₃₄ : a₃ ≤ a₄ := min_le_max
  have ha₄l : a₄ ≤ lam := by
    rcases abs_lt.1 (hθ_lt_δ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))) with ⟨_, h2⟩
    exact max_le (by linarith) (by linarith)
  have ha₁₂_len : a₂ - a₁ = |θ| := by
    rcases lt_or_gt_of_ne hθ_ne0 with hlt | hgt
    · simp only [a₁, a₂, min_eq_right (by linarith : r + θ ≤ r),
        max_eq_left (by linarith : r + θ ≤ r), abs_of_neg hlt]; ring
    · simp only [a₁, a₂, min_eq_left (by linarith : r ≤ r + θ),
        max_eq_right (by linarith : r ≤ r + θ), abs_of_pos hgt]; ring
  have ha₃₄_len : a₄ - a₃ = |θ| := by
    rcases lt_or_gt_of_ne hθ_ne0 with hlt | hgt
    · simp only [a₃, a₄, min_eq_right (by linarith : s + θ ≤ s),
        max_eq_left (by linarith : s + θ ≤ s), abs_of_neg hlt]; ring
    · simp only [a₃, a₄, min_eq_left (by linarith : s ≤ s + θ),
        max_eq_right (by linarith : s ≤ s + θ), abs_of_pos hgt]; ring
  have hw_curv_ae : invDefCurv w =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y ↦ θ⁻¹ * (invDefCurv (T θ) y - invDefCurv h y) + invDefCurv ξ y := by
    filter_upwards [invDefCurv_add_ae (θ⁻¹ • (T θ - h)) ξ, invDefCurv_smul_ae θ⁻¹ (T θ - h),
      invDefCurv_sub_ae (T θ) h] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3]
  have hT_c := invDefCurv_translationFamily_ae hlam hq0 hqr hrs hst htl hB1 hB2 hθ_Ioo
  have hξ_c := invDefCurv_unbrokenTranslationMode_ae hε hWs hlam heq hrs hG hr hs
  have hh_c := invDefCurv_ae_eq_iteratedDeriv_two hlam h
  have hh_shift_c : (fun y ↦ invDefCurv h (y - θ)) =ᵐ[volume.restrict (Ioo (r + θ) (s + θ))]
      fun y ↦ K₂ (y - θ) := by
    have hqmp := (measurePreserving_sub_right_Ioo (r + θ) (s + θ) θ).quasiMeasurePreserving
    have hrhs : Ioo ((r + θ) - θ) ((s + θ) - θ) ⊆ Ioo 0 lam := fun y hy ↦ by
      simp only [add_sub_cancel_right] at hy; exact hrs_Ioo (Ioo_subset_Icc_self hy)
    exact hqmp.ae_eq_comp (ae_restrict_of_ae_restrict_of_subset hrhs hh_c)
  have h_ae_all : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      invDefCurv w y = θ⁻¹ * (invDefCurv (T θ) y - invDefCurv h y) + invDefCurv ξ y ∧
      invDefCurv (T θ) y = (if y ≤ q then invDefCurv h y else if y ≤ r + θ then 0
        else if y ≤ s + θ then invDefCurv h (y - θ) else if y ≤ t then 0
        else invDefCurv h y) ∧
      invDefCurv h y = K₂ y ∧
      invDefCurv ξ y = (if y ∈ Ioo r s then K₃ y else 0) :=
    hw_curv_ae.and (hT_c.and (hh_c.and hξ_c))
  have h_shift_in : ∀ᵐ y ∂volume.restrict (Ioo (r + θ) (s + θ)),
      invDefCurv h (y - θ) = K₂ (y - θ) := hh_shift_c
  have hint_0a1 : ∫ y in (0 : ℝ)..a₁, invDefCurv w y ^ 2 = 0 := by
    have hcongr : ∫ y in (0 : ℝ)..a₁, invDefCurv w y ^ 2 = ∫ _ in (0 : ℝ)..a₁, (0 : ℝ) := by
      refine intervalIntegral_congr_Ioo h0a₁ ?_
      have hsub : Ioo 0 a₁ ⊆ Ioo 0 lam := fun y hy ↦ ⟨hy.1, hy.2.trans_le (by linarith)⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h_ae_all,
        ae_restrict_of_ae_restrict_of_subset hsub (ae_restrict_of_ae (Measure.ae_ne volume q)),
        ae_restrict_mem measurableSet_Ioo] with y ⟨hyw, hyT, hyh, hyξ⟩ hneq hy
      have hy_r : y < r := hy.2.trans_le (min_le_left _ _)
      have hy_rθ : y ≤ r + θ := (hy.2.trans_le (min_le_right _ _)).le
      rw [hyw, hyT, hyξ, ite_eq_right (show y ∉ Ioo r s from fun hm ↦ hy_r.not_gt hm.1)]
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · rw [ite_eq_left hlt.le, sub_self, mul_zero, add_zero]; norm_num
      · have hyK : K₂ y = 0 :=
          iteratedDeriv_two_eq_zero_of_subset_brokenSet hlam (Ioo_subset_Ioc_self.trans hB1)
            ⟨hgt, hy_r⟩
        rw [ite_eq_right hgt.not_ge, ite_eq_left hy_rθ, hyh, hyK]; norm_num
    rw [hcongr, intervalIntegral.integral_zero]
  have hint_a4l : ∫ y in a₄..lam, invDefCurv w y ^ 2 = 0 := by
    have hcongr : ∫ y in a₄..lam, invDefCurv w y ^ 2 = ∫ _ in a₄..lam, (0 : ℝ) := by
      refine intervalIntegral_congr_Ioo ha₄l ?_
      have hsub : Ioo a₄ lam ⊆ Ioo 0 lam := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h_ae_all,
        ae_restrict_of_ae_restrict_of_subset hsub (ae_restrict_of_ae (Measure.ae_ne volume t)),
        ae_restrict_mem measurableSet_Ioo] with y ⟨hyw, hyT, hyh, hyξ⟩ hnet hy
      have hy_s : s < y := (le_max_left s (s + θ)).trans_lt hy.1
      have hy_sθ : s + θ < y := (le_max_right s (s + θ)).trans_lt hy.1
      have hy_q : ¬ (y ≤ q) := by linarith
      have hy_rθ : ¬ (y ≤ r + θ) := by linarith
      rw [hyw, hyT, hyξ, ite_eq_right (show y ∉ Ioo r s from fun hm ↦ hy_s.not_gt hm.2),
        ite_eq_right hy_q, ite_eq_right hy_rθ, ite_eq_right hy_sθ.not_ge]
      rcases lt_or_gt_of_ne hnet with hlt | hgt
      · have hyK : K₂ y = 0 :=
          iteratedDeriv_two_eq_zero_of_subset_brokenSet hlam (Ioo_subset_Ico_self.trans hB2)
            ⟨hy_s, hlt⟩
        rw [ite_eq_left hlt.le, hyh, hyK]; norm_num
      · rw [ite_eq_right hgt.not_ge, sub_self, mul_zero, add_zero]; norm_num
    rw [hcongr, intervalIntegral.integral_zero]
  have h_sliver1 : ∫ y in a₁..a₂, invDefCurv w y ^ 2 ≤ |θ| * (4 * M₃ ^ 2) := by
    rw [← ha₁₂_len]
    refine intervalIntegral_le_const_of_ae_Ioo ha₁₂
      ((intervalIntegrable_invDefCurv_sq hlam w).mono_set
        (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ ⟨h0a₁, by linarith⟩)
          (uIcc_of_le hlam.le ▸ ⟨by linarith, by linarith⟩))) ?_
    rcases lt_or_gt_of_ne hθ_ne0 with hθ_neg | hθ_pos
    · have hsub : Ioo a₁ a₂ ⊆ Ioo 0 lam := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsub_rs : Ioo a₁ a₂ ⊆ Ioo (r + θ) (s + θ) := fun y hy ↦ by
        simp only [a₁, a₂, min_eq_right (by linarith : r + θ ≤ r),
          max_eq_left (by linarith : r + θ ≤ r)] at hy
        exact ⟨hy.1, by linarith [hy.2, abs_lt.1 hθ_sr, hrs]⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h_ae_all,
        ae_restrict_of_ae_restrict_of_subset hsub_rs h_shift_in,
        ae_restrict_mem measurableSet_Ioo] with y ⟨hyw, hyT, hyh, hyξ⟩ hsh hy
      simp only [a₁, a₂, min_eq_right (by linarith : r + θ ≤ r),
        max_eq_left (by linarith : r + θ ≤ r)] at hy
      have hyK : K₂ y = 0 :=
        iteratedDeriv_two_eq_zero_of_subset_brokenSet hlam (Ioo_subset_Ioc_self.trans hB1)
          ⟨by linarith [hy.1, abs_lt.1 (hθ_lt_δ₀.trans_le (min_le_left _ _))], hy.2⟩
      rw [hyw, hyT, hyξ, ite_eq_right (show ¬ y ≤ q from by
          linarith [hy.1, abs_lt.1 (hθ_lt_δ₀.trans_le (min_le_left _ _))]),
        ite_eq_right hy.1.not_ge, ite_eq_left (show y ≤ s + θ from by
          linarith [hy.2, abs_lt.1 hθ_sr, hrs]),
        ite_eq_right (show y ∉ Ioo r s from fun hm ↦ hy.2.not_gt hm.1), hyh, hyK, hsh]
      have hyθ_Icc : y - θ ∈ Icc r s := ⟨by linarith [hy.1], by linarith [hy.2, abs_lt.1 hθ_sr]⟩
      have hk_bd : |K₂ (y - θ)| ≤ M₃ * (-θ) :=
        (hK2_r_bd (y - θ) hyθ_Icc).trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hM3_nn)
      have hsq : (θ⁻¹ * (K₂ (y - θ) - 0) + 0) ^ 2 ≤ (2 * M₃) ^ 2 := by
        rw [sub_zero, add_zero, ← sq_abs, abs_mul, abs_inv, abs_of_neg hθ_neg]
        refine pow_le_pow_left₀
          (mul_nonneg (inv_nonneg.2 (neg_pos.2 hθ_neg).le) (abs_nonneg _)) ?_ 2
        calc (-θ)⁻¹ * |K₂ (y - θ)| ≤ (-θ)⁻¹ * (M₃ * (-θ)) :=
              mul_le_mul_of_nonneg_left hk_bd (inv_pos.2 (neg_pos.2 hθ_neg)).le
          _ = M₃ := by field_simp [hθ_neg.ne]
          _ ≤ 2 * M₃ := by linarith
      exact hsq.trans_eq (by ring)
    · have hsub : Ioo a₁ a₂ ⊆ Ioo 0 lam := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h_ae_all,
        ae_restrict_mem measurableSet_Ioo] with y ⟨hyw, hyT, hyh, hyξ⟩ hy
      simp only [a₁, a₂, min_eq_left (by linarith : r ≤ r + θ),
        max_eq_right (by linarith : r ≤ r + θ)] at hy
      have hy_rs : y ∈ Ioo r s := ⟨hy.1, by linarith [hy.2, abs_lt.1 hθ_sr]⟩
      rw [hyw, hyT, hyξ, ite_eq_right (by linarith [hy.1]), ite_eq_left hy.2.le,
        ite_eq_left hy_rs, hyh, hF3_eq y hy_rs]
      have hk_bd : |K₂ y| ≤ M₃ * θ :=
        (hK2_r_bd y (Ioo_subset_Icc_self hy_rs)).trans
          (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hM3_nn)
      have hinv_bd : |θ⁻¹ * (0 - K₂ y)| ≤ M₃ := by
        rw [zero_sub, mul_neg, abs_neg, abs_mul, abs_inv, abs_of_pos hθ_pos]
        calc θ⁻¹ * |K₂ y| ≤ θ⁻¹ * (M₃ * θ) := mul_le_mul_of_nonneg_left hk_bd (inv_pos.2 hθ_pos).le
          _ = M₃ := by field_simp [hθ_pos.ne']
      have htot : |θ⁻¹ * (0 - K₂ y) + F₃ y| ≤ 2 * M₃ :=
        (abs_add_le (θ⁻¹ * (0 - K₂ y)) (F₃ y)).trans
          ((add_le_add hinv_bd (hF3_bd y (Ioo_subset_Icc_self hy_rs))).trans_eq (by ring))
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg (θ⁻¹ * (0 - K₂ y) + F₃ y)) htot 2).trans_eq (by ring)
  have h_sliver2 : ∫ y in a₃..a₄, invDefCurv w y ^ 2 ≤ |θ| * (4 * M₃ ^ 2) := by
    rw [← ha₃₄_len]
    refine intervalIntegral_le_const_of_ae_Ioo ha₃₄
      ((intervalIntegrable_invDefCurv_sq hlam w).mono_set
        (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ ⟨by linarith, by linarith⟩)
          (uIcc_of_le hlam.le ▸ ⟨by linarith, ha₄l⟩))) ?_
    rcases lt_or_gt_of_ne hθ_ne0 with hθ_neg | hθ_pos
    · have hsub : Ioo a₃ a₄ ⊆ Ioo 0 lam := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h_ae_all,
        ae_restrict_mem measurableSet_Ioo] with y ⟨hyw, hyT, hyh, hyξ⟩ hy
      simp only [a₃, a₄, min_eq_right (by linarith : s + θ ≤ s),
        max_eq_left (by linarith : s + θ ≤ s)] at hy
      have hy_rs : y ∈ Ioo r s := ⟨by linarith [hy.1, abs_lt.1 hθ_sr], hy.2⟩
      rw [hyw, hyT, hyξ, ite_eq_right (by linarith [hy.1, abs_lt.1 hθ_sr]),
        ite_eq_right (by linarith [hy.1, abs_lt.1 hθ_sr]), ite_eq_right hy.1.not_ge,
        ite_eq_left (by linarith [hy.2]), ite_eq_left hy_rs, hyh, hF3_eq y hy_rs]
      have hk_bd : |K₂ y| ≤ M₃ * (-θ) :=
        (hK2_s_bd y (Ioo_subset_Icc_self hy_rs)).trans
          (mul_le_mul_of_nonneg_left (by linarith [hy.1]) hM3_nn)
      have hinv_bd : |θ⁻¹ * (0 - K₂ y)| ≤ M₃ := by
        rw [zero_sub, mul_neg, abs_neg, abs_mul, abs_inv, abs_of_neg hθ_neg]
        calc (-θ)⁻¹ * |K₂ y| ≤ (-θ)⁻¹ * (M₃ * (-θ)) :=
              mul_le_mul_of_nonneg_left hk_bd (inv_pos.2 (neg_pos.2 hθ_neg)).le
          _ = M₃ := by field_simp [hθ_neg.ne]
      have htot : |θ⁻¹ * (0 - K₂ y) + F₃ y| ≤ 2 * M₃ :=
        (abs_add_le (θ⁻¹ * (0 - K₂ y)) (F₃ y)).trans
          ((add_le_add hinv_bd (hF3_bd y (Ioo_subset_Icc_self hy_rs))).trans_eq (by ring))
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg (θ⁻¹ * (0 - K₂ y) + F₃ y)) htot 2).trans_eq (by ring)
    · have hsub : Ioo a₃ a₄ ⊆ Ioo 0 lam := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsub_rs : Ioo a₃ a₄ ⊆ Ioo (r + θ) (s + θ) := fun y hy ↦ by
        simp only [a₃, a₄, min_eq_left (by linarith : s ≤ s + θ),
          max_eq_right (by linarith : s ≤ s + θ)] at hy
        exact ⟨by linarith [hy.1, abs_lt.1 hθ_sr], hy.2⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h_ae_all,
        ae_restrict_of_ae_restrict_of_subset hsub_rs h_shift_in,
        ae_restrict_mem measurableSet_Ioo] with y ⟨hyw, hyT, hyh, hyξ⟩ hsh hy
      simp only [a₃, a₄, min_eq_left (by linarith : s ≤ s + θ),
        max_eq_right (by linarith : s ≤ s + θ)] at hy
      have hyK : K₂ y = 0 :=
        iteratedDeriv_two_eq_zero_of_subset_brokenSet hlam (Ioo_subset_Ico_self.trans hB2)
          ⟨hy.1, by linarith [hy.2, abs_lt.1 (hθ_lt_δ₀.trans_le ((min_le_right _ _).trans
            (min_le_left _ _)))]⟩
      rw [hyw, hyT, hyξ, ite_eq_right (by linarith [hy.1]),
        ite_eq_right (by linarith [hy.1, abs_lt.1 hθ_sr]), ite_eq_left hy.2.le,
        ite_eq_right (show y ∉ Ioo r s from fun hm ↦ hy.1.not_gt hm.2), hyh, hyK, hsh]
      have hyθ_Icc : y - θ ∈ Icc r s := ⟨by linarith [hy.1, abs_lt.1 hθ_sr], by linarith [hy.2]⟩
      have hk_bd : |K₂ (y - θ)| ≤ M₃ * θ :=
        (hK2_s_bd (y - θ) hyθ_Icc).trans (mul_le_mul_of_nonneg_left (by linarith [hy.1]) hM3_nn)
      have hsq : (θ⁻¹ * (K₂ (y - θ) - 0) + 0) ^ 2 ≤ (2 * M₃) ^ 2 := by
        rw [sub_zero, add_zero, ← sq_abs, abs_mul, abs_inv, abs_of_pos hθ_pos]
        refine pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 hθ_pos.le) (abs_nonneg _)) ?_ 2
        calc θ⁻¹ * |K₂ (y - θ)| ≤ θ⁻¹ * (M₃ * θ) :=
              mul_le_mul_of_nonneg_left hk_bd (inv_pos.2 hθ_pos).le
          _ = M₃ := by field_simp [hθ_pos.ne']
          _ ≤ 2 * M₃ := by linarith
      exact hsq.trans_eq (by ring)
  have h_mid : ∫ y in a₂..a₃, invDefCurv w y ^ 2 ≤ (a₃ - a₂) * η ^ 2 := by
    refine intervalIntegral_le_const_of_ae_Ioo ha₂₃
      ((intervalIntegrable_invDefCurv_sq hlam w).mono_set
        (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ ⟨by linarith, by linarith⟩)
          (uIcc_of_le hlam.le ▸ ⟨by linarith, by linarith⟩))) ?_
    have hsub : Ioo a₂ a₃ ⊆ Ioo 0 lam := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsub_rs : Ioo a₂ a₃ ⊆ Ioo (r + θ) (s + θ) := fun y hy ↦
      ⟨(le_max_right r (r + θ)).trans_lt hy.1, hy.2.trans_le (min_le_right s (s + θ))⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h_ae_all,
      ae_restrict_of_ae_restrict_of_subset hsub_rs h_shift_in,
      ae_restrict_mem measurableSet_Ioo] with y ⟨hyw, hyT, hyh, hyξ⟩ hsh hy
    have hy_rs : y ∈ Ioo r s :=
      ⟨(le_max_left r (r + θ)).trans_lt hy.1, hy.2.trans_le (min_le_left s (s + θ))⟩
    have hy_rθ : r + θ < y := (le_max_right r (r + θ)).trans_lt hy.1
    have hy_sθ : y ≤ s + θ := (hy.2.trans_le (min_le_right s (s + θ))).le
    have hyθ_rs : y - θ ∈ Icc r s := ⟨by linarith [hy_rθ], by linarith [hy_sθ]⟩
    rw [hyw, hyT, hyξ, ite_eq_right (by linarith [hy_rs.1]), ite_eq_right hy_rθ.not_ge,
      ite_eq_left hy_sθ, ite_eq_left hy_rs, hyh, hsh, hF3_eq y hy_rs]
    have hmvt : ∃ c ∈ Icc r s, |y - c| < |θ| ∧
        θ⁻¹ * (K₂ (y - θ) - K₂ y) + F₃ y = F₃ y - F₃ c := by
      rcases lt_or_gt_of_ne hθ_ne0 with hθ_neg | hθ_pos
      · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope K₂ F₃ (by linarith : y < y - θ)
          (hK2_cont.mono (Icc_subset_Icc (le_of_lt hy_rs.1) hyθ_rs.2))
          fun z hz ↦ hK2_deriv z ⟨lt_trans hy_rs.1 hz.1, hz.2.trans_le hyθ_rs.2⟩
        have hslope : K₂ (y - θ) - K₂ y = F₃ c * (-θ) := by
          have hsub_eq : (y - θ) - y = -θ := by ring
          rw [hsl, hsub_eq, div_mul_cancel₀ _ (neg_ne_zero.2 hθ_neg.ne)]
        refine ⟨c, ⟨(le_of_lt hy_rs.1).trans hc.1.le, hc.2.le.trans hyθ_rs.2⟩, ?_, ?_⟩
        · rw [abs_of_neg (sub_neg.2 hc.1), abs_of_neg hθ_neg]; linarith [hc.2]
        · rw [hslope]; field_simp [hθ_neg.ne]; ring
      · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope K₂ F₃ (by linarith : y - θ < y)
          (hK2_cont.mono (Icc_subset_Icc hyθ_rs.1 (le_of_lt hy_rs.2)))
          fun z hz ↦ hK2_deriv z ⟨hyθ_rs.1.trans_lt hz.1, hz.2.trans_le (le_of_lt hy_rs.2)⟩
        have hslope : K₂ y - K₂ (y - θ) = F₃ c * θ := by
          have hsub_eq : y - (y - θ) = θ := by ring
          rw [hsl, hsub_eq, div_mul_cancel₀ _ hθ_pos.ne']
        refine ⟨c, ⟨hyθ_rs.1.trans hc.1.le, hc.2.le.trans (le_of_lt hy_rs.2)⟩, ?_, ?_⟩
        · rw [abs_of_pos (sub_pos.2 hc.2), abs_of_pos hθ_pos]; linarith [hc.1]
        · have hsub' : K₂ (y - θ) - K₂ y = -(F₃ c * θ) := by linarith
          rw [hsub']; field_simp [hθ_pos.ne']; ring
    obtain ⟨c, hc, hdist_yc, h_eq⟩ := hmvt
    rw [h_eq, ← sq_abs]
    have hclose := hδ₁ y (Ioo_subset_Icc_self hy_rs) c hc (by
      rw [Real.dist_eq]; exact hdist_yc.trans hθ_lt_δ₁)
    rw [Real.dist_eq] at hclose
    exact pow_le_pow_left₀ (abs_nonneg (F₃ y - F₃ c)) hclose.le 2
  have hint_total : ∫ y in Ioo 0 lam, invDefCurv w y ^ 2 < ε_tol := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlam.le,
      intervalIntegral_split5 a₁ a₂ a₃ a₄ h0a₁ ha₁₂ ha₂₃ ha₃₄ ha₄l
        (intervalIntegrable_invDefCurv_sq hlam w),
      hint_0a1, hint_a4l]
    have h_len_mid : a₃ - a₂ ≤ lam := by
      have : a₃ ≤ s := min_le_left _ _
      have : r ≤ a₂ := le_max_left _ _
      linarith
    have h1 : 8 * M₃ ^ 2 * |θ| < ε_tol / 2 := by
      have hdiv : ε_tol / (16 * M₃ ^ 2 + 2) = (ε_tol / 2) / (8 * M₃ ^ 2 + 1) := by
        field_simp; ring
      have hlt' : |θ| < (ε_tol / 2) / (8 * M₃ ^ 2 + 1) := hdiv ▸ hθ_lt_tail
      have hmul := mul_lt_mul_of_pos_left hlt' (by positivity : (0 : ℝ) < 8 * M₃ ^ 2 + 1)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith [abs_nonneg θ]
    have h2 : (a₃ - a₂) * η ^ 2 ≤ ε_tol / 2 := by
      calc (a₃ - a₂) * η ^ 2 ≤ lam * η ^ 2 := mul_le_mul_of_nonneg_right h_len_mid (sq_nonneg η)
        _ = lam * (ε_tol / (2 * lam)) := by
            rw [Real.sq_sqrt (div_pos hε_tol (by positivity)).le]
        _ = ε_tol / 2 := by field_simp [hlam.ne']
    linarith
  have hpoinc := poincare_barH2_test hlam (hw_test θ hθ_Ioo)
  have hsqrt : Real.sqrt (∫ y in Ioo 0 lam, invDefCurv w y ^ 2) < r_tol / (2 * C_p) := by
    have h1 : Real.sqrt (∫ y in Ioo 0 lam, invDefCurv w y ^ 2) < Real.sqrt ε_tol :=
      Real.sqrt_lt_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) hint_total
    rwa [Real.sqrt_sq (div_pos hr_tol (by positivity)).le] at h1
  have hbound : ‖w‖ < C_p * (r_tol / (2 * C_p)) :=
    hpoinc.trans_lt (mul_lt_mul_of_pos_left hsqrt hCp_pos)
  have hhalf : C_p * (r_tol / (2 * C_p)) = r_tol / 2 := by field_simp [hCp_pos.ne']
  linarith

/-- Continuity of `θ ↦ T(θ)` at `θ = 0` in the `BarH2 lam` norm. -/
theorem tendsto_translationFamily_nhds_zero (hlam : 0 < lam) (h : BarH2 lam) {q r s t : ℝ}
    (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h) :
    Tendsto (fun θ ↦ translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ)
      (𝓝 0) (𝓝 h) := by
  let T := translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2
  have hB1' := brokenSet_Icc_of_Ioc hqr hlam hB1
  have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  let u₁ : ℝ → ℝ := (Ioo r s).indicator (invDefCurv h)
  have hrs_sub : Ioo r s ⊆ Ioo 0 lam := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hu₁_mem : MemLp u₁ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2
      ((memLp_invDefCurv h).mono_measure (Measure.restrict_mono hrs_sub le_rfl))
  have hIoo_mem : Ioo (q - r) (t - s) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (sub_neg.2 hqr) (sub_pos.2 hst)
  have hc_hB1 := ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam h isClosed_Icc
    fun y hy ↦ ((mem_brokenSet_iff hlam h y).1 (hB1' hy)).2
  have hc_hB2 := ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam h isClosed_Icc
    fun y hy ↦ ((mem_brokenSet_iff hlam h y).1 (hB2' hy)).2
  have h_norm_le : ∀ θ ∈ Ioo (q - r) (t - s),
      ‖T θ - h‖ ≤ (2 * lam + 2 * lam ^ 2 + 1) *
        (eLpNorm (fun y ↦ u₁ (y - θ) - u₁ y) 2 volume).toReal := fun θ hθ ↦ by
    have hT0 : invDefVal hlam (T θ) 0 = invDefVal hlam h 0 := by
      rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ
        (left_mem_Icc.2 hlam.le), translationFun_def, ite_eq_left hq0]
    have hTl : invDefVal hlam (T θ) lam = invDefVal hlam h lam := by
      rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ
        (right_mem_Icc.2 hlam.le), translationFun_def]
      split_ifs with h₁ h₂ h₃ h₄
      · linarith
      · linarith [hθ.2]
      · linarith [hθ.2]
      · rw [(val_const_on_broken_Icc hlam hst.le hB2' (left_mem_Icc.2 hst.le)).2,
          show t = lam by linarith]
      · rfl
    have htest : T θ - h ∈ testSubmodule hlam := (mem_testSubmodule_iff hlam _).2
      ⟨by rw [invDefVal_sub, hT0, sub_self], by rw [invDefVal_sub, hTl, sub_self]⟩
    have hae_T := invDefCurv_translationFamily_ae hlam hq0 hqr hrs hst htl hB1 hB2 hθ
    have hae_sub := invDefCurv_sub_ae (T θ) h
    let d : ℝ → ℝ := fun y ↦ u₁ (y - θ) - u₁ y
    have h_ae_ind : invDefCurv (T θ - h) =ᵐ[volume.restrict (Ioo 0 lam)] d := by
      have hae_pts : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), y ≠ q ∧ y ≠ r ∧ y ≠ s ∧ y ≠ t ∧
          y ≠ r + θ ∧ y ≠ s + θ :=
        ae_restrict_of_ae ((Measure.ae_ne volume q).and ((Measure.ae_ne volume r).and
          ((Measure.ae_ne volume s).and ((Measure.ae_ne volume t).and
            ((Measure.ae_ne volume (r + θ)).and (Measure.ae_ne volume (s + θ)))))))
      have hB1_sub : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), y ∈ Icc q r → invDefCurv h y = 0 := by
        filter_upwards [ae_restrict_of_ae ((ae_restrict_iff'
          (measurableSet_Ioo.inter measurableSet_Icc)).1 hc_hB1),
          ae_restrict_mem measurableSet_Ioo] with y hy hyIoo hyqr
        exact (hy ⟨hyIoo, hyqr⟩).trans (Pi.zero_apply y)
      have hB2_sub : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), y ∈ Icc s t → invDefCurv h y = 0 := by
        filter_upwards [ae_restrict_of_ae ((ae_restrict_iff'
          (measurableSet_Ioo.inter measurableSet_Icc)).1 hc_hB2),
          ae_restrict_mem measurableSet_Ioo] with y hy hyIoo hyst
        exact (hy ⟨hyIoo, hyst⟩).trans (Pi.zero_apply y)
      filter_upwards [hae_sub, hae_T, hB1_sub, hB2_sub, hae_pts,
        ae_restrict_mem measurableSet_Ioo] with y hsy hTy hy1 hy2 ⟨hqn, hrn, hsn, htn, _, hsθn⟩ _
      rw [hsy, hTy]
      have hy_T : (if y ≤ q then invDefCurv h y else if y ≤ r + θ then 0
          else if y ≤ s + θ then invDefCurv h (y - θ) else if y ≤ t then 0
          else invDefCurv h y) =
          u₁ (y - θ) + if y ∈ Ioo q t then 0 else invDefCurv h y := by
        dsimp [u₁]
        by_cases h₁ : y ≤ q
        · rw [ite_eq_left h₁,
            ite_eq_right (show y ∉ Ioo q t from fun hm ↦ h₁.not_gt hm.1),
            Set.indicator_of_notMem
              (show y - θ ∉ Ioo r s from fun hm ↦ by linarith [hm.1, hθ.1]),
            zero_add]
        · by_cases h₂ : y ≤ r + θ
          · rw [ite_eq_right h₁, ite_eq_left h₂,
              ite_eq_left (show y ∈ Ioo q t from ⟨not_le.1 h₁, by linarith [hθ.2, hrs]⟩),
              Set.indicator_of_notMem (show y - θ ∉ Ioo r s from fun hm ↦ by linarith [hm.1]),
              add_zero]
          · by_cases h₃ : y ≤ s + θ
            · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃,
                ite_eq_left (show y ∈ Ioo q t from ⟨not_le.1 h₁, by linarith [hθ.2]⟩),
                Set.indicator_of_mem (show y - θ ∈ Ioo r s from ⟨by linarith [not_le.1 h₂],
                  lt_of_le_of_ne (by linarith [h₃]) (fun heq ↦ hsθn (by linarith))⟩),
                add_zero]
            · by_cases h₄ : y ≤ t
              · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_left h₄,
                  ite_eq_left (show y ∈ Ioo q t from ⟨not_le.1 h₁, lt_of_le_of_ne h₄ htn⟩),
                  Set.indicator_of_notMem
                    (show y - θ ∉ Ioo r s from fun hm ↦ by linarith [hm.2, not_le.1 h₃]),
                  add_zero]
              · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄,
                  ite_eq_right (show y ∉ Ioo q t from fun hm ↦ h₄ hm.2.le),
                  Set.indicator_of_notMem
                    (show y - θ ∉ Ioo r s from fun hm ↦ by linarith [hm.2, hθ.2]),
                  zero_add]
      have hy_h : invDefCurv h y = u₁ y + if y ∈ Ioo q t then 0 else invDefCurv h y := by
        dsimp [u₁]
        by_cases hqt : y ∈ Ioo q t
        · rw [ite_eq_left hqt, add_zero]
          rcases lt_or_gt_of_ne hrn with hr1 | hr2
          · rw [Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ hr1.not_gt hm.1),
              hy1 ⟨hqt.1.le, hr1.le⟩]
          · rcases lt_or_gt_of_ne hsn with hs1 | hs2
            · rw [Set.indicator_of_mem (show y ∈ Ioo r s from ⟨hr2, hs1⟩)]
            · rw [Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ hs2.not_gt hm.2),
                hy2 ⟨hs2.le, hqt.2.le⟩]
        · rw [ite_eq_right hqt, Set.indicator_of_notMem
            (show y ∉ Ioo r s from fun hm ↦ hqt ⟨hqr.trans hm.1, hm.2.trans hst⟩), zero_add]
      dsimp [d]; linarith [hy_T, hy_h]
    have hd_mem : MemLp d 2 volume :=
      (hu₁_mem.comp_measurePreserving (measurePreserving_sub_right volume θ)).sub hu₁_mem
    have hd_res : MemLp d 2 (volume.restrict (Ioo 0 lam)) :=
      hd_mem.mono_measure Measure.restrict_le_self
    have hint_eq : ∫ y in Ioo 0 lam, invDefCurv (T θ - h) y ^ 2 = ∫ y in Ioo 0 lam, d y ^ 2 :=
      integral_congr_ae (h_ae_ind.mono fun y hy ↦ by dsimp only; rw [hy])
    have heLp_eq : Real.sqrt (∫ y in Ioo 0 lam, d y ^ 2) =
        (eLpNorm d 2 (volume.restrict (Ioo 0 lam))).toReal := by
      have h1 := hd_res.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      have h2 : (∫ y in Ioo 0 lam, ‖d y‖ ^ (2 : ℝ≥0∞).toReal) ^ (2 : ℝ≥0∞).toReal⁻¹ =
          Real.sqrt (∫ y in Ioo 0 lam, d y ^ 2) := by
        rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      rw [h1, h2, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    have hsqrt_le : Real.sqrt (∫ y in Ioo 0 lam, invDefCurv (T θ - h) y ^ 2) ≤
        (eLpNorm d 2 volume).toReal := by
      rw [hint_eq, heLp_eq]
      exact ENNReal.toReal_mono hd_mem.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure d Measure.restrict_le_self)
    exact (poincare_barH2_test hlam htest).trans
      (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
  have h_lim_eLp : Tendsto (fun θ : ℝ ↦ eLpNorm (fun y ↦ u₁ (y - θ) - u₁ y) 2 volume)
      (𝓝 0) (𝓝 0) := by
    have h0 := (hu₁_mem.tendsto_eLpNorm_comp_add_sub (by norm_num) (by norm_num)).comp
      (show Tendsto (fun θ : ℝ ↦ -θ) (𝓝 0) (𝓝 0) from by
        simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ))
    simpa only [Function.comp_def, ← sub_eq_add_neg] using h0
  have h_lim_real : Tendsto (fun θ : ℝ ↦ (2 * lam + 2 * lam ^ 2 + 1) *
      (eLpNorm (fun y ↦ u₁ (y - θ) - u₁ y) 2 volume).toReal) (𝓝 0) (𝓝 0) := by
    have h_toReal : Tendsto
        (fun θ : ℝ ↦ (eLpNorm (fun y ↦ u₁ (y - θ) - u₁ y) 2 volume).toReal) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h_lim_eLp
    simpa only [mul_zero] using h_toReal.const_mul (2 * lam + 2 * lam ^ 2 + 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_of_mem hIoo_mem h_norm_le) h_lim_real

/-- **Non-isolation of broken equilibria** (`Theorem 4.3`): arbitrarily close to `h` in
`BarH2 lam`, there exist distinct equilibria `T(θ) ≠ h` having the exact same total energy. -/
theorem not_isolated_equilibrium_of_translationFamily {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {q r s t : ℝ} (hq0 : 0 ≤ q) (hqr : q < r)
    (hrs : r < s) (hst : s < t) (htl : t ≤ lam) (hB1 : Ioc q r ⊆ brokenSet hlam h)
    (hB2 : Ico s t ⊆ brokenSet hlam h) (hG : Ioo r s ⊆ goodSet hlam h) :
    ∀ δ > 0, ∃ θ ∈ Ioo (q - r) (t - s), θ ≠ 0 ∧
      translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ ≠ h ∧
      ‖translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ - h‖ < δ ∧
      IsEquilibrium ε W_star hlam
        (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) ∧
      invEnergy ε W_star hlam
        (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) =
        invEnergy ε W_star hlam h := by
  intro δ hδ
  have hlim := tendsto_translationFamily_nhds_zero hlam h hq0 hqr hrs hst htl hB1 hB2
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.tendsto_nhds_nhds.1 hlim δ hδ
  let θ : ℝ := (1 / 2) * min δ₁ (min (r - q) (t - s))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_δ₁ : dist θ 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    have hmin : min δ₁ (min (r - q) (t - s)) ≤ δ₁ := min_le_left _ _
    dsimp [θ]; linarith [hmin, hδ₁]
  have hθ_Ioo : θ ∈ Ioo (q - r) (t - s) := by
    have h1 := min_le_right δ₁ (min (r - q) (t - s))
    have h2 : θ ≤ (1 / 2) * (t - s) := by
      dsimp [θ]; linarith [h1.trans (min_le_right (r - q) (t - s))]
    exact ⟨by linarith [hθ_pos, sub_neg.2 hqr], by linarith [h2, sub_pos.2 hst]⟩
  refine ⟨θ, hθ_Ioo, hθ_pos.ne', fun hsame ↦ ?_,
    by simpa [dist_eq_norm] using hclose hθ_lt_δ₁,
    isEquilibrium_translationFamily hWs hlam heq hq0 hqr hrs hst htl hB1 hB2 hθ_Ioo,
    invEnergy_translationFamily_eq ε hWs.continuous hlam hq0 hqr hrs hst htl hB1 hB2 hθ_Ioo⟩
  have h0_Ioo : (0 : ℝ) ∈ Ioo (q - r) (t - s) := ⟨sub_neg.2 hqr, sub_pos.2 hst⟩
  have hT0 := translationFamily_zero hlam h hq0 hqr hrs hst htl hB1 hB2
  exact hθ_pos.ne' (translationFamily_injective hlam hq0 hqr hrs hst htl hB1 hB2 hG
    hθ_Ioo h0_Ioo (hsame.trans hT0.symm))

end TranslationEquilibrium

end Papers.arxiv_2512_04479

end
