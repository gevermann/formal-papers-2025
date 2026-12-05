module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misir J. Mardanov, Telman K. Melikov, Samin
   T. Malik, "On sufficient conditions in the classical problem of the calculus of variations",
   arXiv:2512.21918, https://arxiv.org/abs/2512.21918. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_21918.NecessaryConditions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weierstrass, Legendre, and Strong Corner Necessary Conditions

This module completes the formalization of the Section 1 necessary conditions of Mardanov,
Melikov, and Malik, *"On sufficient conditions in the classical problem of the calculus of
variations"*, `arXiv:2512.21918v1`:

- Equation `(1.6)`: the weak Weierstrass necessary condition at non-corner points, in left/right
  corner limits (`weierstrassAlong_nonneg_of_isWeakLocalMin`), and at endpoints `t₀⁺` and `t₁⁻`
  (`weierstrassAlong_endpoint_limits_of_isWeakLocalMin`);
- Equation `(1.8)`: the strong Weierstrass necessary condition at non-corner points, in left/right
  corner limits (`weierstrassAlong_nonneg_of_isStrongLocalMin`), and at endpoints `t₀⁺` and `t₁⁻`
  (`weierstrassAlong_endpoint_limits_of_isStrongLocalMin`);
- Equation `(1.9)`: the Legendre second-order necessary condition at non-corner points, in
  left/right corner limits (`legendre_nonneg_of_isWeakLocalMin`), and at endpoints `t₀⁺` and `t₁⁻`
  (`legendre_endpoint_limits_of_isWeakLocalMin`);
- Equation `(1.5)` (second Weierstrass--Erdmann corner condition): continuity of the Hamiltonian
  `L - ⟪deriv xbar, gradY L⟫_ℝ` across corner points for strong local minima
  (`weierstrassErdmann_hamiltonian_of_isStrongLocalMin`).

## Main declarations

* `Papers.arxiv_2512_21918.weierstrassAlong_nonneg_of_isWeakLocalMin`: weak Weierstrass `(1.6)`.
* `Papers.arxiv_2512_21918.weierstrassAlong_endpoint_limits_of_isWeakLocalMin`: endpoint limits
  for weak Weierstrass `(1.6)`.
* `Papers.arxiv_2512_21918.weierstrassAlong_nonneg_of_isStrongLocalMin`: strong Weierstrass
  `(1.8)`.
* `Papers.arxiv_2512_21918.weierstrassAlong_endpoint_limits_of_isStrongLocalMin`: endpoint limits
  for strong Weierstrass `(1.8)`.
* `Papers.arxiv_2512_21918.legendre_nonneg_of_isWeakLocalMin`: Legendre condition `(1.9)`.
* `Papers.arxiv_2512_21918.legendre_endpoint_limits_of_isWeakLocalMin`: endpoint limits for
  Legendre condition `(1.9)`.
* `Papers.arxiv_2512_21918.weierstrassErdmann_hamiltonian_of_isStrongLocalMin`: second
  Weierstrass--Erdmann corner condition `(1.5)` for strong local minima.

## Source correspondence

Formalizes Section 1 necessary conditions `(1.5)` (second equality), `(1.6)`, `(1.8)`, and
`(1.9)` of `elsarticle-template_09.tex` (`arXiv:2512.21918v1`).

## Formalization notes

See `README.md#formalization-notes` for why the second Weierstrass--Erdmann equality in `(1.5)`
requires a strong local minimum rather than a weak local minimum.
-/

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2512_21918

section WeierstrassAndLegendre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unified local-minimum bundle parameterized by `useVel : Bool` (`true` = weak local minimum,
`false` = strong local minimum). -/
private def IsLocalMinWithVelBound (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : E)
    (xbar : ℝ → E) (useVel : Bool) (δ : ℝ) : Prop :=
  IsAdmissible t₀ t₁ x₀ x₁ xbar ∧
    0 < δ ∧
    ∀ x : ℝ → E, IsAdmissible t₀ t₁ x₀ x₁ x →
      supNormOn t₀ t₁ (fun t ↦ x t - xbar t) ≤ δ →
      (useVel = true → essSupNormOn t₀ t₁ (fun t ↦ deriv x t - deriv xbar t) ≤ δ) →
      action L t₀ t₁ x ≥ action L t₀ t₁ xbar

/-- Helper: every nonempty open interval `(a, b)` contains a point outside any finite set `S`. -/
private theorem exists_mem_Ioo_notMem (S : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, x ∉ S := by
  induction S using Finset.induction_on generalizing a b with
  | empty => exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by simp⟩
  | insert y S _ ih =>
    rcases lt_or_ge a y with hay | hya
    · obtain ⟨x, hx, hxS⟩ := ih (a := a) (b := min y b) (lt_min hay hab)
      refine ⟨x, ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩, ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨(hx.2.trans_le (min_le_left _ _)).ne, hxS⟩
    · obtain ⟨x, hx, hxS⟩ := ih (a := a) (b := b) hab
      refine ⟨x, hx, ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨by linarith [hx.1], hxS⟩

/-- Helper: limit of `(1 / ε) * ∫ s in (t + c₁ * ε)..(t + c₂ * ε), g ε s` as `ε → 0⁺` when
`g ε s → L₀` uniformly on `[t + c₁ * ε, t + c₂ * ε]`. -/
private theorem tendsto_one_div_mul_integral_linear_window (t c₁ c₂ L₀ : ℝ) (hc : c₁ ≤ c₂)
    (g : ℝ → ℝ → ℝ)
    (hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (g ε) volume (t + c₁ * ε) (t + c₂ * ε))
    (hunif : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ s ∈ Icc (t + c₁ * ε) (t + c₂ * ε), ‖g ε s - L₀‖ ≤ η) :
    Tendsto (fun ε ↦ (1 / ε) * ∫ s in (t + c₁ * ε)..(t + c₂ * ε), g ε s)
      (𝓝[>] 0) (𝓝 ((c₂ - c₁) * L₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let η' : ℝ := η / (c₂ - c₁ + 1)
  have hη' : 0 < η' := div_pos hη (by linarith)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (g ε) volume (t + c₁ * ε) (t + c₂ * ε) ∧
      ∀ s ∈ Icc (t + c₁ * ε) (t + c₂ * ε), ‖g ε s - L₀‖ ≤ η' :=
    hint.and (hunif η' hη')
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hrpos, fun ε hεpos hεdist ↦ ?_⟩
  have hε0 : 0 < ε := hεpos
  obtain ⟨hint_ε, hbound_ε⟩ := hr hεdist hεpos
  have hab : t + c₁ * ε ≤ t + c₂ * ε := by nlinarith
  have hsub_int :
      (∫ s in (t + c₁ * ε)..(t + c₂ * ε), g ε s) - (c₂ - c₁) * ε * L₀ =
      ∫ s in (t + c₁ * ε)..(t + c₂ * ε), (g ε s - L₀) := by
    rw [intervalIntegral.integral_sub hint_ε intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hnorm_int :
      ‖∫ s in (t + c₁ * ε)..(t + c₂ * ε), (g ε s - L₀)‖ ≤ η' * (c₂ - c₁) * ε := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := η') (a := t + c₁ * ε)
      (b := t + c₂ * ε) (f := fun s ↦ g ε s - L₀) fun s hs ↦ by
      rw [uIoc_of_le hab] at hs
      exact hbound_ε s (Ioc_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h1
    calc
      ‖∫ s in (t + c₁ * ε)..(t + c₂ * ε), (g ε s - L₀)‖ ≤ η' * ((t + c₂ * ε) - (t + c₁ * ε)) := h1
      _ = η' * (c₂ - c₁) * ε := by ring
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  have hrew : (1 / ε) * (∫ s in (t + c₁ * ε)..(t + c₂ * ε), g ε s) - (c₂ - c₁) * L₀ =
      (1 / ε) * ((∫ s in (t + c₁ * ε)..(t + c₂ * ε), g ε s) - (c₂ - c₁) * ε * L₀) := by
    field_simp
  rw [hrew, hsub_int, norm_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hε0)]
  calc
    (1 / ε) * ‖∫ s in (t + c₁ * ε)..(t + c₂ * ε), (g ε s - L₀)‖
      ≤ (1 / ε) * (η' * (c₂ - c₁) * ε) :=
        mul_le_mul_of_nonneg_left hnorm_int (one_div_pos.2 hε0).le
    _ = η' * (c₂ - c₁) := by field_simp
    _ < η := by
      have hc0 : 0 ≤ c₂ - c₁ := sub_nonneg.2 hc
      calc
        η' * (c₂ - c₁) = η * ((c₂ - c₁) / (c₂ - c₁ + 1)) := by
          dsimp [η']
          ring
        _ < η * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (by linarith)) hη
        _ = η := mul_one η

/-- Unified Weierstrass necessary condition at non-corner points for weak (`useVel = true`) and
strong (`useVel = false`) local minima. -/
private theorem weierstrassAlong_nonneg_of_isLocalMinWithVelBound {L : ℝ → E → E → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} {useVel : Bool} {δ : ℝ}
    (hmin : IsLocalMinWithVelBound L t₀ t₁ x₀ x₁ xbar useVel δ)
    {τ : Finset ℝ} (hdiff : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ xbar t)
    (hcont : ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ)))
    {t : ℝ} (htmem : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ)) {ξ : E}
    (hξ : useVel = true → ‖ξ‖ ≤ δ) :
    0 ≤ weierstrassAlong L xbar t ξ := by
  obtain ⟨hxbar_adm, hδpos, hmin_prop⟩ := hmin
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
  have hopen_sdiff : IsOpen (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    isOpen_Ioo.sdiff τ.finite_toSet.isClosed
  obtain ⟨r₀, hr₀pos, hr₀ball⟩ := Metric.isOpen_iff.1 hopen_sdiff t htmem
  let b := t + r₀ / 2
  have htb : t < b := lt_add_of_pos_right t (half_pos hr₀pos)
  have hsub_tb : Icc t b ⊆ Ioo t₀ t₁ \ (τ : Set ℝ) := by
    intro s hs
    refine hr₀ball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
    have h2 : s ≤ t + r₀ / 2 := hs.2
    linarith
  have hstep_r : ∀ r : ℝ, 0 < r → r ≤ 1 →
      0 ≤ (L t (xbar t) (deriv xbar t + ξ) - L t (xbar t) (deriv xbar t)) +
        (1 / r) * (L t (xbar t) (deriv xbar t + (-r) • ξ) - L t (xbar t) (deriv xbar t)) := by
    intro r hrpos hrle1
    let c₂ : ℝ := 1 + 1 / r
    have hc₂_gt1 : 1 < c₂ := by
      have : 0 < 1 / r := one_div_pos.2 hrpos
      linarith
    have hc₂_pos : 0 < c₂ := by linarith
    let w : ℝ → ℝ → E := fun ε s ↦ ε • tentPeak t (t + ε) (t + c₂ * ε) s • ξ
    have hε_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < ε ∧ t + c₂ * ε ≤ b ∧ ε * ‖ξ‖ ≤ δ := by
      let ε_top := min ((b - t) / (2 * c₂)) (δ / (‖ξ‖ + 1))
      have hε_top : 0 < ε_top :=
        lt_min (div_pos (sub_pos.2 htb) (by positivity)) (div_pos hδpos (by positivity))
      have hmem : Ioo (0 : ℝ) ε_top ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin.2 ⟨Iio ε_top, isOpen_Iio, hε_top, fun ε h ↦ ⟨h.2, h.1⟩⟩
      filter_upwards [hmem] with ε hε
      refine ⟨hε.1, ?_, ?_⟩
      · have h1 : ε ≤ (b - t) / (2 * c₂) := hε.2.le.trans (min_le_left _ _)
        have h2 : c₂ * ε ≤ (b - t) / 2 := by
          calc
            c₂ * ε ≤ c₂ * ((b - t) / (2 * c₂)) := mul_le_mul_of_nonneg_left h1 hc₂_pos.le
            _ = (b - t) / 2 := by field_simp
        linarith
      · have h1 : ε ≤ δ / (‖ξ‖ + 1) := hε.2.le.trans (min_le_right _ _)
        calc
          ε * ‖ξ‖ ≤ (δ / (‖ξ‖ + 1)) * ‖ξ‖ := mul_le_mul_of_nonneg_right h1 hξpos.le
          _ ≤ (δ / (‖ξ‖ + 1)) * (‖ξ‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hδpos (by positivity)).le
          _ = δ := by field_simp
    have hnonneg_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 ≤ (1 / ε) * (action L t₀ t₁ (fun s ↦ xbar s + w ε s) - action L t₀ t₁ xbar) := by
      filter_upwards [hε_small] with ε ⟨hεpos, hεb, hεξ⟩
      have hm_gt : t < t + ε := by linarith
      have hb_gt : t + ε < t + c₂ * ε := by nlinarith [hc₂_gt1, hεpos]
      have ht₀t : t₀ ≤ t := (hsub_tb (left_mem_Icc.2 htb.le)).1.1.le
      have hbt₁ : t + c₂ * ε ≤ t₁ := hεb.trans (hsub_tb (right_mem_Icc.2 htb.le)).1.2.le
      have htent_adm := isAdmissible_tentPeak_smul ht₀t hm_gt hb_gt hbt₁ ξ
      have hw_adm : IsAdmissible t₀ t₁ 0 0 (w ε) :=
        ⟨htent_adm.1.smul ε, by simp [w, htent_adm.left_eq], by simp [w, htent_adm.right_eq]⟩
      have hx_adm : IsAdmissible t₀ t₁ x₀ x₁ (fun s ↦ xbar s + w ε s) :=
        hxbar_adm.add_zero_boundary hw_adm
      have hcont_w : ContinuousOn (w ε) (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hw_adm.1.continuousOn
      have hsup_le : supNormOn t₀ t₁ (fun s ↦ (xbar s + w ε s) - xbar s) ≤ δ := by
        have hsub_eq : (fun s ↦ (xbar s + w ε s) - xbar s) = w ε := by
          funext s
          abel
        rw [hsub_eq, supNormOn_le_iff ht.le hcont_w]
        intro s _
        dsimp [w]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hεpos,
          abs_of_nonneg (tentPeak_nonneg hm_gt hb_gt s)]
        calc
          ε * (tentPeak t (t + ε) (t + c₂ * ε) s * ‖ξ‖) ≤ ε * (1 * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (tentPeak_le_one hm_gt hb_gt s) hξpos.le) hεpos.le
          _ = ε * ‖ξ‖ := by ring
          _ ≤ δ := hεξ
      have hess_le : useVel = true →
          essSupNormOn t₀ t₁ (fun s ↦ deriv (fun u ↦ xbar u + w ε u) s - deriv xbar s) ≤ δ := by
        intro hvel
        have hξδ : ‖ξ‖ ≤ δ := hξ hvel
        let diffD : ℝ → E := fun s ↦ deriv (fun u ↦ xbar u + w ε u) s - deriv xbar s
        change essSupNormOn t₀ t₁ diffD ≤ δ
        obtain ⟨τw, -, _, hdiff_w, _⟩ := hw_adm.1.exists_corners ht
        obtain ⟨τxw, -, _, _, hcont_xw⟩ := hx_adm.1.exists_corners ht
        let τall : Finset ℝ := τ ∪ τw ∪ τxw ∪ {t, t + ε, t + c₂ * ε}
        have hcont_d : ContinuousOn diffD (Ioo t₀ t₁ \ (τall : Set ℝ)) := by
          have h1 : ContinuousOn (fun s ↦ deriv (fun u ↦ xbar u + w ε u) s)
              (Ioo t₀ t₁ \ (τall : Set ℝ)) :=
            hcont_xw.mono fun s hs ↦ ⟨hs.1, fun hmem ↦ hs.2 (by simp [τall, hmem])⟩
          have h2 : ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τall : Set ℝ)) :=
            hcont.mono fun s hs ↦ ⟨hs.1, fun hmem ↦ hs.2 (by simp [τall, hmem])⟩
          exact h1.sub h2
        have hbdd_d : Bornology.IsBounded (diffD '' Icc t₀ t₁) := by
          obtain ⟨A, _, hA⟩ :=
            (uIcc_of_le ht.le ▸ hx_adm.1.isBounded_image_deriv).exists_pos_norm_le
          obtain ⟨B, _, hB⟩ :=
            (uIcc_of_le ht.le ▸ hxbar_adm.1.isBounded_image_deriv).exists_pos_norm_le
          refine isBounded_iff_forall_norm_le.2 ⟨A + B, ?_⟩
          rintro _ ⟨s, hsIcc, rfl⟩
          exact (norm_sub_le _ _).trans
            (add_le_add (hA _ (mem_image_of_mem _ hsIcc)) (hB _ (mem_image_of_mem _ hsIcc)))
        rw [essSupNormOn_le_iff_of_piecewiseContinuous hδpos.le τall hbdd_d hcont_d]
        intro s hs
        have hsτ : s ∈ Ioo t₀ t₁ \ (τ : Set ℝ) := ⟨hs.1, fun hmem ↦ hs.2 (by simp [τall, hmem])⟩
        have hsτw : s ∈ Ioo t₀ t₁ \ (τw : Set ℝ) := ⟨hs.1, fun hmem ↦ hs.2 (by simp [τall, hmem])⟩
        have hst1 : s ≠ t := fun heq ↦ hs.2 (by simp [τall, heq])
        have hst2 : s ≠ t + ε := fun heq ↦ hs.2 (by simp [τall, heq])
        have hst3 : s ≠ t + c₂ * ε := fun heq ↦ hs.2 (by simp [τall, heq])
        have hd_eq : diffD s = deriv (w ε) s := by
          dsimp [diffD]
          rw [deriv_fun_add (hdiff s hsτ) (hdiff_w s hsτw)]
          abel
        rw [hd_eq]
        rcases lt_or_gt_of_ne hst1 with hlt1 | hgt1
        · have hd0 : deriv (w ε) s = 0 := by
            simpa [w, smul_smul] using
              (((hasDerivAt_tentPeak_below hlt1).const_mul ε).smul_const ξ).deriv
          rw [hd0, norm_zero]
          exact hδpos.le
        · rcases lt_or_gt_of_ne hst2 with hlt2 | hgt2
          · have hd1 : deriv (w ε) s = ξ := by
              have hd : HasDerivAt (fun y ↦ (ε * tentPeak t (t + ε) (t + c₂ * ε) y) • ξ)
                  ((ε * (1 / ((t + ε) - t))) • ξ) s :=
                ((hasDerivAt_tentPeak_left ⟨hgt1, hlt2⟩).const_mul ε).smul_const ξ
              have hεne : ε ≠ 0 := hεpos.ne'
              have hval : ε * (1 / ((t + ε) - t)) = 1 := by
                field_simp
                ring
              rw [hval, one_smul] at hd
              have hdw : HasDerivAt (w ε) ξ s :=
                hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
                  smul_smul ε (tentPeak t (t + ε) (t + c₂ * ε) y) ξ)
              exact hdw.deriv
            rw [hd1]
            exact hξδ
          · rcases lt_or_gt_of_ne hst3 with hlt3 | hgt3
            · have hd2 : deriv (w ε) s = (-r) • ξ := by
                have hd : HasDerivAt (fun y ↦ (ε * tentPeak t (t + ε) (t + c₂ * ε) y) • ξ)
                    ((ε * (-1 / ((t + c₂ * ε) - (t + ε)))) • ξ) s :=
                  ((hasDerivAt_tentPeak_right hm_gt ⟨hgt2, hlt3⟩).const_mul ε).smul_const ξ
                have hεne : ε ≠ 0 := hεpos.ne'
                have hrne : r ≠ 0 := hrpos.ne'
                have hval : ε * (-1 / ((t + c₂ * ε) - (t + ε))) = -r := by
                  dsimp [c₂]
                  field_simp
                  ring_nf
                  rw [mul_inv_cancel₀ hεne]
                rw [hval] at hd
                have hdw : HasDerivAt (w ε) ((-r) • ξ) s :=
                  hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
                    smul_smul ε (tentPeak t (t + ε) (t + c₂ * ε) y) ξ)
                exact hdw.deriv
              rw [hd2, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hrpos]
              calc
                r * ‖ξ‖ ≤ 1 * δ := mul_le_mul hrle1 hξδ (norm_nonneg _) zero_le_one
                _ = δ := one_mul δ
            · have hd3 : deriv (w ε) s = 0 := by
                have hd : HasDerivAt (fun y ↦ (ε * tentPeak t (t + ε) (t + c₂ * ε) y) • ξ)
                    ((ε * 0) • ξ) s :=
                  ((hasDerivAt_tentPeak_above hb_gt hgt3).const_mul ε).smul_const ξ
                have hdw : HasDerivAt (w ε) 0 s :=
                  (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
                    smul_smul ε (tentPeak t (t + ε) (t + c₂ * ε) y) ξ)).congr_deriv
                    (by simp)
                exact hdw.deriv
              rw [hd3, norm_zero]
              exact hδpos.le
      have hdiff_act := hmin_prop (fun s ↦ xbar s + w ε s) hx_adm hsup_le hess_le
      exact mul_nonneg (one_div_pos.2 hεpos).le (sub_nonneg.2 hdiff_act)
    let g₁ : ℝ → ℝ → ℝ := fun ε s ↦
      L s (xbar s + w ε s) (deriv xbar s + ξ) - L s (xbar s) (deriv xbar s)
    let g₂ : ℝ → ℝ → ℝ := fun ε s ↦
      L s (xbar s + w ε s) (deriv xbar s + (-r) • ξ) - L s (xbar s) (deriv xbar s)
    have hact_split : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (1 / ε) * (action L t₀ t₁ (fun s ↦ xbar s + w ε s) - action L t₀ t₁ xbar) =
        (1 / ε) * (∫ s in t..(t + ε), g₁ ε s) +
          (1 / ε) * (∫ s in (t + ε)..(t + c₂ * ε), g₂ ε s) := by
      filter_upwards [hε_small] with ε ⟨hεpos, hεb, _⟩
      have hm_gt : t < t + ε := by linarith
      have hb_gt : t + ε < t + c₂ * ε := by nlinarith [hc₂_gt1, hεpos]
      have ht₀t : t₀ ≤ t := (hsub_tb (left_mem_Icc.2 htb.le)).1.1.le
      have hbt₁ : t + c₂ * ε ≤ t₁ := hεb.trans (hsub_tb (right_mem_Icc.2 htb.le)).1.2.le
      have htent_adm := isAdmissible_tentPeak_smul ht₀t hm_gt hb_gt hbt₁ ξ
      have hw_adm : IsAdmissible t₀ t₁ 0 0 (w ε) :=
        ⟨htent_adm.1.smul ε, by simp [w, htent_adm.left_eq], by simp [w, htent_adm.right_eq]⟩
      have hx_adm : IsAdmissible t₀ t₁ x₀ x₁ (fun s ↦ xbar s + w ε s) :=
        hxbar_adm.add_zero_boundary hw_adm
      have hint_x : IntervalIntegrable
          (fun s ↦ L s (xbar s + w ε s) (deriv (fun u ↦ xbar u + w ε u) s)) volume t₀ t₁ :=
        intervalIntegrable_along_piecewiseSmooth ht hL.1 hx_adm.1
      have hint_xbar : IntervalIntegrable
          (fun s ↦ L s (xbar s) (deriv xbar s)) volume t₀ t₁ :=
        intervalIntegrable_along_piecewiseSmooth ht hL.1 hxbar_adm.1
      have hint_diff := hint_x.sub hint_xbar
      let diffL : ℝ → ℝ := fun s ↦
        L s (xbar s + w ε s) (deriv (fun u ↦ xbar u + w ε u) s) - L s (xbar s) (deriv xbar s)
      have hs1 := hint_diff.mono_set (by
        rw [uIcc_of_le ht₀t, uIcc_of_le ht.le]
        exact Icc_subset_Icc_right (hm_gt.le.trans (hb_gt.le.trans hbt₁)))
      have hs2 := hint_diff.mono_set (by
        rw [uIcc_of_le hm_gt.le, uIcc_of_le ht.le]
        exact Icc_subset_Icc ht₀t (hb_gt.le.trans hbt₁))
      have hs3 := hint_diff.mono_set (by
        rw [uIcc_of_le hb_gt.le, uIcc_of_le ht.le]
        exact Icc_subset_Icc (ht₀t.trans hm_gt.le) hbt₁)
      have hs4 := hint_diff.mono_set (by
        rw [uIcc_of_le hbt₁, uIcc_of_le ht.le]
        exact Icc_subset_Icc_left (ht₀t.trans (hm_gt.le.trans hb_gt.le)))
      have ha1 : ∫ s in t₀..t, diffL s = 0 := by
        rw [← intervalIntegral.integral_zero (a := t₀) (b := t) (μ := volume)]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le ht₀t]
        filter_upwards [(τ ∪ {t} : Finset ℝ).finite_toSet.countable.ae_notMem volume]
          with s hs hsIoc
        simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff, not_or]
          at hs
        have hs_lt : s < t := lt_of_le_of_ne hsIoc.2 hs.2
        have hw0 : w ε s = 0 := by simp [w, tentPeak_eq_zero_of_le hs_lt.le]
        have hd : HasDerivAt (fun y ↦ (ε * tentPeak t (t + ε) (t + c₂ * ε) y) • ξ)
            ((ε * 0) • ξ) s :=
          ((hasDerivAt_tentPeak_below hs_lt).const_mul ε).smul_const ξ
        have hdw_at : HasDerivAt (w ε) 0 s :=
          (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
            smul_smul ε (tentPeak t (t + ε) (t + c₂ * ε) y) ξ)).congr_deriv (by simp)
        have hdw0 : deriv (fun u ↦ xbar u + w ε u) s = deriv xbar s := by
          rw [deriv_fun_add (hdiff s ⟨⟨hsIoc.1,
            hs_lt.trans_le (hm_gt.le.trans (hb_gt.le.trans hbt₁))⟩,
            hs.1⟩) hdw_at.differentiableAt, hdw_at.deriv, add_zero]
        simp [diffL, hw0, hdw0]
      have ha4 : ∫ s in (t + c₂ * ε)..t₁, diffL s = 0 := by
        rw [← intervalIntegral.integral_zero (a := t + c₂ * ε) (b := t₁) (μ := volume)]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hbt₁]
        filter_upwards [(τ ∪ {t₁} : Finset ℝ).finite_toSet.countable.ae_notMem volume]
          with s hs hsIoc
        simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff, not_or]
          at hs
        have hs_gt : t + c₂ * ε < s := hsIoc.1
        have hw0 : w ε s = 0 := by simp [w, tentPeak_eq_zero_of_ge hb_gt hs_gt.le]
        have hd : HasDerivAt (fun y ↦ (ε * tentPeak t (t + ε) (t + c₂ * ε) y) • ξ)
            ((ε * 0) • ξ) s :=
          ((hasDerivAt_tentPeak_above hb_gt hs_gt).const_mul ε).smul_const ξ
        have hdw_at : HasDerivAt (w ε) 0 s :=
          (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
            smul_smul ε (tentPeak t (t + ε) (t + c₂ * ε) y) ξ)).congr_deriv (by simp)
        have hdw0 : deriv (fun u ↦ xbar u + w ε u) s = deriv xbar s := by
          rw [deriv_fun_add (hdiff s ⟨⟨(ht₀t.trans (hm_gt.le.trans hb_gt.le)).trans_lt hs_gt,
            lt_of_le_of_ne hsIoc.2 hs.2⟩, hs.1⟩) hdw_at.differentiableAt, hdw_at.deriv, add_zero]
        simp [diffL, hw0, hdw0]
      have ha2 : ∫ s in t..(t + ε), diffL s = ∫ s in t..(t + ε), g₁ ε s := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hm_gt.le]
        filter_upwards [(countable_singleton (t + ε)).ae_notMem volume] with s hsm hsIoc
        have hsIoo : s ∈ Ioo t (t + ε) := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsm⟩
        have hs_sub : s ∈ Icc t b := ⟨hsIoo.1.le, hsIoo.2.le.trans (hb_gt.le.trans hεb)⟩
        have hdw : deriv (fun u ↦ xbar u + w ε u) s = deriv xbar s + ξ := by
          have hdw0 : HasDerivAt (fun y ↦ (ε * tentPeak t (t + ε) (t + c₂ * ε) y) • ξ)
              ((ε * (1 / ((t + ε) - t))) • ξ) s :=
            ((hasDerivAt_tentPeak_left hsIoo).const_mul ε).smul_const ξ
          have hεne : ε ≠ 0 := hεpos.ne'
          have hval : ε * (1 / ((t + ε) - t)) = 1 := by
            field_simp
            ring
          rw [hval, one_smul] at hdw0
          have hdw_at : HasDerivAt (w ε) ξ s :=
            hdw0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
              smul_smul ε (tentPeak t (t + ε) (t + c₂ * ε) y) ξ)
          rw [deriv_fun_add (hdiff s (hsub_tb hs_sub)) hdw_at.differentiableAt, hdw_at.deriv]
        simp [diffL, g₁, hdw]
      have ha3 : ∫ s in (t + ε)..(t + c₂ * ε), diffL s =
          ∫ s in (t + ε)..(t + c₂ * ε), g₂ ε s := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hb_gt.le]
        filter_upwards [(countable_singleton (t + c₂ * ε)).ae_notMem volume] with s hsb hsIoc
        have hsIoo : s ∈ Ioo (t + ε) (t + c₂ * ε) := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsb⟩
        have hs_sub : s ∈ Icc t b := ⟨hm_gt.le.trans hsIoo.1.le, hsIoo.2.le.trans hεb⟩
        have hdw : deriv (fun u ↦ xbar u + w ε u) s = deriv xbar s + (-r) • ξ := by
          have hdw0 : HasDerivAt (fun y ↦ (ε * tentPeak t (t + ε) (t + c₂ * ε) y) • ξ)
              ((ε * (-1 / ((t + c₂ * ε) - (t + ε)))) • ξ) s :=
            ((hasDerivAt_tentPeak_right hm_gt hsIoo).const_mul ε).smul_const ξ
          have hεne : ε ≠ 0 := hεpos.ne'
          have hrne : r ≠ 0 := hrpos.ne'
          have hval : ε * (-1 / ((t + c₂ * ε) - (t + ε))) = -r := by
            dsimp [c₂]
            field_simp
            ring_nf
            rw [mul_inv_cancel₀ hεne]
          rw [hval] at hdw0
          have hdw_at : HasDerivAt (w ε) ((-r) • ξ) s :=
            hdw0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
              smul_smul ε (tentPeak t (t + ε) (t + c₂ * ε) y) ξ)
          rw [deriv_fun_add (hdiff s (hsub_tb hs_sub)) hdw_at.differentiableAt, hdw_at.deriv]
        simp [diffL, g₂, hdw]
      rw [action_def, action_def, ← intervalIntegral.integral_sub hint_x hint_xbar]
      change (1 / ε) * ∫ s in t₀..t₁, diffL s = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hs1.trans hs2) (hs3.trans hs4),
        ← intervalIntegral.integral_add_adjacent_intervals hs1 hs2,
        ← intervalIntegral.integral_add_adjacent_intervals hs3 hs4,
        ha1, ha2, ha3, ha4, zero_add, add_zero, mul_add]
    have hg1_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable (g₁ ε) volume t (t + ε) := by
      filter_upwards [hε_small] with ε ⟨hεpos, hεb, _⟩
      have hm_gt : t < t + ε := by linarith
      have hb_gt : t + ε < t + c₂ * ε := by nlinarith [hc₂_gt1, hεpos]
      have hsub_ε : Icc t (t + ε) ⊆ Icc t b := Icc_subset_Icc_right (hb_gt.le.trans hεb)
      have hsub_icc : Icc t b ⊆ Icc t₀ t₁ := hsub_tb.trans (sdiff_subset.trans Ioo_subset_Icc_self)
      have hcont_w : ContinuousOn (w ε) (Icc t b) := by
        have ht₀t : t₀ ≤ t := (hsub_tb (left_mem_Icc.2 htb.le)).1.1.le
        have hbt₁ : t + c₂ * ε ≤ t₁ := hεb.trans (hsub_tb (right_mem_Icc.2 htb.le)).1.2.le
        have htent_adm := isAdmissible_tentPeak_smul ht₀t hm_gt hb_gt hbt₁ ξ
        have hw_adm : IsAdmissible t₀ t₁ 0 0 (w ε) :=
          ⟨htent_adm.1.smul ε, by simp [w, htent_adm.left_eq], by simp [w, htent_adm.right_eq]⟩
        exact (uIcc_of_le ht.le ▸ hw_adm.1.continuousOn).mono hsub_icc
      have hcont_g1 : ContinuousOn (g₁ ε) (Icc t (t + ε)) := by
        have hcont_xb : ContinuousOn xbar (Icc t (t + ε)) :=
          (uIcc_of_le ht.le ▸ hxbar_adm.1.continuousOn).mono (hsub_ε.trans hsub_icc)
        have hcont_dxb : ContinuousOn (deriv xbar) (Icc t (t + ε)) :=
          hcont.mono (hsub_ε.trans hsub_tb)
        have h1 : ContinuousOn (fun s ↦ L s (xbar s + w ε s) (deriv xbar s + ξ))
            (Icc t (t + ε)) :=
          hL.1.comp (continuousOn_id.prodMk ((hcont_xb.add (hcont_w.mono hsub_ε)).prodMk
            (hcont_dxb.add continuousOn_const)))
            fun s hs ↦ ⟨hsub_icc (hsub_ε hs), mem_univ _⟩
        have h2 : ContinuousOn (fun s ↦ L s (xbar s) (deriv xbar s)) (Icc t (t + ε)) :=
          hL.1.comp (continuousOn_id.prodMk (hcont_xb.prodMk hcont_dxb))
            fun s hs ↦ ⟨hsub_icc (hsub_ε hs), mem_univ _⟩
        exact h1.sub h2
      exact hcont_g1.intervalIntegrable_of_Icc hm_gt.le
    have hg2_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntervalIntegrable (g₂ ε) volume (t + ε) (t + c₂ * ε) := by
      filter_upwards [hε_small] with ε ⟨hεpos, hεb, _⟩
      have hm_gt : t < t + ε := by linarith
      have hb_gt : t + ε < t + c₂ * ε := by nlinarith [hc₂_gt1, hεpos]
      have hsub_ε : Icc (t + ε) (t + c₂ * ε) ⊆ Icc t b := Icc_subset_Icc hm_gt.le hεb
      have hsub_icc : Icc t b ⊆ Icc t₀ t₁ := hsub_tb.trans (sdiff_subset.trans Ioo_subset_Icc_self)
      have hcont_w : ContinuousOn (w ε) (Icc t b) := by
        have ht₀t : t₀ ≤ t := (hsub_tb (left_mem_Icc.2 htb.le)).1.1.le
        have hbt₁ : t + c₂ * ε ≤ t₁ := hεb.trans (hsub_tb (right_mem_Icc.2 htb.le)).1.2.le
        have htent_adm := isAdmissible_tentPeak_smul ht₀t hm_gt hb_gt hbt₁ ξ
        have hw_adm : IsAdmissible t₀ t₁ 0 0 (w ε) :=
          ⟨htent_adm.1.smul ε, by simp [w, htent_adm.left_eq], by simp [w, htent_adm.right_eq]⟩
        exact (uIcc_of_le ht.le ▸ hw_adm.1.continuousOn).mono hsub_icc
      have hcont_g2 : ContinuousOn (g₂ ε) (Icc (t + ε) (t + c₂ * ε)) := by
        have hcont_xb : ContinuousOn xbar (Icc (t + ε) (t + c₂ * ε)) :=
          (uIcc_of_le ht.le ▸ hxbar_adm.1.continuousOn).mono (hsub_ε.trans hsub_icc)
        have hcont_dxb : ContinuousOn (deriv xbar) (Icc (t + ε) (t + c₂ * ε)) :=
          hcont.mono (hsub_ε.trans hsub_tb)
        have h1 : ContinuousOn (fun s ↦ L s (xbar s + w ε s) (deriv xbar s + (-r) • ξ))
            (Icc (t + ε) (t + c₂ * ε)) :=
          hL.1.comp (continuousOn_id.prodMk ((hcont_xb.add (hcont_w.mono hsub_ε)).prodMk
            (hcont_dxb.add continuousOn_const)))
            fun s hs ↦ ⟨hsub_icc (hsub_ε hs), mem_univ _⟩
        have h2 : ContinuousOn (fun s ↦ L s (xbar s) (deriv xbar s))
            (Icc (t + ε) (t + c₂ * ε)) :=
          hL.1.comp (continuousOn_id.prodMk (hcont_xb.prodMk hcont_dxb))
            fun s hs ↦ ⟨hsub_icc (hsub_ε hs), mem_univ _⟩
        exact h1.sub h2
      exact hcont_g2.intervalIntegrable_of_Icc hb_gt.le
    have hg1_unif : ∀ v_shift : E, ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ s ∈ Icc t (t + c₂ * ε),
          ‖(L s (xbar s + w ε s) (deriv xbar s + v_shift) - L s (xbar s) (deriv xbar s)) -
            (L t (xbar t) (deriv xbar t + v_shift) - L t (xbar t) (deriv xbar t))‖ ≤ η := by
      intro v_shift η hη
      have hcont_xb : ContinuousAt xbar t :=
        ((uIcc_of_le ht.le ▸ hxbar_adm.1.continuousOn).continuousWithinAt
          (Ioo_subset_Icc_self htmem.1)).continuousAt (Icc_mem_nhds htmem.1.1 htmem.1.2)
      have hcont_dxb : ContinuousAt (deriv xbar) t :=
        hcont.continuousAt (hopen_sdiff.mem_nhds htmem)
      have hcont_L1 : ContinuousAt (fun p : ℝ × E × E ↦ L p.1 p.2.1 p.2.2)
          (t, xbar t, deriv xbar t + v_shift) :=
        (hL.1.continuousWithinAt ⟨Ioo_subset_Icc_self htmem.1, mem_univ _⟩).continuousAt
          (prod_mem_nhds (Icc_mem_nhds htmem.1.1 htmem.1.2) univ_mem)
      have hcont_L2 : ContinuousAt (fun p : ℝ × E × E ↦ L p.1 p.2.1 p.2.2)
          (t, xbar t, deriv xbar t) :=
        (hL.1.continuousWithinAt ⟨Ioo_subset_Icc_self htmem.1, mem_univ _⟩).continuousAt
          (prod_mem_nhds (Icc_mem_nhds htmem.1.1 htmem.1.2) univ_mem)
      obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousAt_iff.1 hcont_L1 (η / 2) (half_pos hη)
      obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.continuousAt_iff.1 hcont_L2 (η / 2) (half_pos hη)
      let δ_min := min δ₁ δ₂
      have hδmin_pos : 0 < δ_min := lt_min hδ₁pos hδ₂pos
      obtain ⟨ρ₁, hρ₁pos, hρ₁⟩ :=
        Metric.continuousAt_iff.1 hcont_xb (δ_min / 2) (half_pos hδmin_pos)
      obtain ⟨ρ₂, hρ₂pos, hρ₂⟩ :=
        Metric.continuousAt_iff.1 hcont_dxb (δ_min / 2) (half_pos hδmin_pos)
      let ε_max := min ((min (δ_min / 2) (min ρ₁ ρ₂)) / c₂) (δ_min / (2 * (‖ξ‖ + 1)))
      have hεmax_pos : 0 < ε_max := lt_min
        (div_pos (lt_min (half_pos hδmin_pos) (lt_min hρ₁pos hρ₂pos)) hc₂_pos)
        (div_pos hδmin_pos (by positivity))
      have hε_bound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε_max :=
        mem_nhdsWithin.2 ⟨Iio ε_max, isOpen_Iio, hεmax_pos, fun _ h ↦ ⟨h.2, h.1⟩⟩
      filter_upwards [hε_small, hε_bound] with ε ⟨hεpos, _⟩ ⟨_, hεlt⟩ s hs
      have hm_gt : t < t + ε := by linarith
      have hb_gt : t + ε < t + c₂ * ε := by nlinarith [hc₂_gt1, hεpos]
      have hst_abs : |s - t| < min (δ_min / 2) (min ρ₁ ρ₂) := by
        rw [abs_of_nonneg (sub_nonneg.2 hs.1)]
        have hε1 : ε < (min (δ_min / 2) (min ρ₁ ρ₂)) / c₂ :=
          lt_of_lt_of_le hεlt (min_le_left _ _)
        calc
          s - t ≤ c₂ * ε := by linarith [hs.2]
          _ < c₂ * ((min (δ_min / 2) (min ρ₁ ρ₂)) / c₂) :=
            mul_lt_mul_of_pos_left hε1 hc₂_pos
          _ = min (δ_min / 2) (min ρ₁ ρ₂) := by field_simp
      have hw_norm : ‖w ε s‖ < δ_min / 2 := by
        have hε2 : ε < δ_min / (2 * (‖ξ‖ + 1)) := lt_of_lt_of_le hεlt (min_le_right _ _)
        dsimp [w]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hεpos,
          abs_of_nonneg (tentPeak_nonneg hm_gt hb_gt s)]
        calc
          ε * (tentPeak t (t + ε) (t + c₂ * ε) s * ‖ξ‖) ≤ ε * (1 * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (tentPeak_le_one hm_gt hb_gt s) hξpos.le) hεpos.le
          _ = ε * ‖ξ‖ := by ring
          _ < (δ_min / (2 * (‖ξ‖ + 1))) * ‖ξ‖ :=
            mul_lt_mul_of_pos_right hε2 hξpos
          _ ≤ (δ_min / (2 * (‖ξ‖ + 1))) * (‖ξ‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hδmin_pos (by positivity)).le
          _ = δ_min / 2 := by field_simp
      have hs_t : dist s t < δ_min :=
        hst_abs.trans_le ((min_le_left _ _).trans (half_lt_self hδmin_pos).le)
      have hxb_dist : dist (xbar s) (xbar t) < δ_min / 2 :=
        hρ₁ (hst_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hdxb_dist : dist (deriv xbar s) (deriv xbar t) < δ_min / 2 :=
        hρ₂ (hst_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hxbw_dist : dist (xbar s + w ε s) (xbar t) < δ_min := by
        calc
          dist (xbar s + w ε s) (xbar t)
            ≤ dist (xbar s + w ε s) (xbar s) + dist (xbar s) (xbar t) := dist_triangle _ _ _
          _ = ‖w ε s‖ + dist (xbar s) (xbar t) := by simp [dist_eq_norm]
          _ < δ_min / 2 + δ_min / 2 := add_lt_add hw_norm hxb_dist
          _ = δ_min := add_halves δ_min
      have hdxb_v_dist : dist (deriv xbar s + v_shift) (deriv xbar t + v_shift) < δ_min := by
        simpa using hdxb_dist.trans (half_lt_self hδmin_pos)
      have hp1 : dist (s, xbar s + w ε s, deriv xbar s + v_shift)
          (t, xbar t, deriv xbar t + v_shift) < δ₁ := by
        rw [Prod.dist_eq, Prod.dist_eq]
        exact max_lt (hs_t.trans_le (min_le_left _ _))
          (max_lt (hxbw_dist.trans_le (min_le_left _ _))
            (hdxb_v_dist.trans_le (min_le_left _ _)))
      have hp2 : dist (s, xbar s, deriv xbar s) (t, xbar t, deriv xbar t) < δ₂ := by
        rw [Prod.dist_eq, Prod.dist_eq]
        exact max_lt (hs_t.trans_le (min_le_right _ _))
          (max_lt ((hxb_dist.trans (half_lt_self hδmin_pos)).trans_le (min_le_right _ _))
            ((hdxb_dist.trans (half_lt_self hδmin_pos)).trans_le (min_le_right _ _)))
      have hd1 : ‖L s (xbar s + w ε s) (deriv xbar s + v_shift) -
          L t (xbar t) (deriv xbar t + v_shift)‖ < η / 2 := by
        simpa [Real.dist_eq] using hδ₁ hp1
      have hd2 : ‖L s (xbar s) (deriv xbar s) - L t (xbar t) (deriv xbar t)‖ < η / 2 := by
        simpa [Real.dist_eq] using hδ₂ hp2
      have htri : (L s (xbar s + w ε s) (deriv xbar s + v_shift) - L s (xbar s) (deriv xbar s)) -
          (L t (xbar t) (deriv xbar t + v_shift) - L t (xbar t) (deriv xbar t)) =
          (L s (xbar s + w ε s) (deriv xbar s + v_shift) - L t (xbar t) (deriv xbar t + v_shift)) -
            (L s (xbar s) (deriv xbar s) - L t (xbar t) (deriv xbar t)) := by
        ring
      rw [htri]
      exact ((norm_sub_le _ _).trans (add_lt_add hd1 hd2).le).trans_eq (add_halves η)
    have hlim1 := tendsto_one_div_mul_integral_linear_window t 0 1
      (L t (xbar t) (deriv xbar t + ξ) - L t (xbar t) (deriv xbar t)) zero_le_one g₁
      (by simpa using hg1_int)
      (fun η hη ↦ by
        filter_upwards [hε_small, hg1_unif ξ η hη] with ε ⟨hεpos, _⟩ hunif_ε s hs
        have hs1' : t ≤ s := by simpa using hs.1
        have hs2' : s ≤ t + ε := by simpa using hs.2
        exact hunif_ε s ⟨hs1', by nlinarith [hc₂_gt1, hεpos, hs2']⟩)
    have hlim2 := tendsto_one_div_mul_integral_linear_window t 1 c₂
      (L t (xbar t) (deriv xbar t + (-r) • ξ) - L t (xbar t) (deriv xbar t)) hc₂_gt1.le g₂
      (by simpa using hg2_int)
      (fun η hη ↦ by
        filter_upwards [hε_small, hg1_unif ((-r) • ξ) η hη] with ε ⟨hεpos, _⟩ hunif_ε s hs
        exact hunif_ε s ⟨by linarith [hs.1, hεpos], by simpa using hs.2⟩)
    have hlim1' : Tendsto (fun ε ↦ (1 / ε) * ∫ s in t..(t + ε), g₁ ε s) (𝓝[>] 0)
        (𝓝 (L t (xbar t) (deriv xbar t + ξ) - L t (xbar t) (deriv xbar t))) := by
      simpa using hlim1
    have hlim2' : Tendsto (fun ε ↦ (1 / ε) * ∫ s in (t + ε)..(t + c₂ * ε), g₂ ε s) (𝓝[>] 0)
        (𝓝 ((1 / r) * (L t (xbar t) (deriv xbar t + (-r) • ξ) - L t (xbar t) (deriv xbar t)))) := by
      have hc2_sub : c₂ - 1 = 1 / r := by
        dsimp [c₂]
        ring
      simpa [hc2_sub] using hlim2
    have hlim_sum := (hlim1'.add hlim2').congr' (EventuallyEq.symm hact_split)
    exact ge_of_tendsto hlim_sum hnonneg_eps
  have htend_r : Tendsto
      (fun r : ℝ ↦ (L t (xbar t) (deriv xbar t + ξ) - L t (xbar t) (deriv xbar t)) +
        (1 / r) * (L t (xbar t) (deriv xbar t + (-r) • ξ) - L t (xbar t) (deriv xbar t)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((L t (xbar t) (deriv xbar t + ξ) - L t (xbar t) (deriv xbar t)) +
        (-⟪gradY L t (xbar t) (deriv xbar t), ξ⟫_ℝ))) := by
    have hLy : HasDerivAt (fun r : ℝ ↦ L t (xbar t) (deriv xbar t + r • (-ξ)))
        ⟪gradY L t (xbar t) (deriv xbar t), -ξ⟫_ℝ 0 := by
      have hline : HasDerivAt (fun r : ℝ ↦ deriv xbar t + r • (-ξ)) (-ξ) 0 := by
        simpa using (((hasFDerivAt_id (0 : ℝ)).smul_const (-ξ)).const_add
          (deriv xbar t)).hasDerivAt
      have hd := (hL.2.2.2.2.1 t (Ioo_subset_Icc_self htmem.1) (xbar t)
        (deriv xbar t + (0 : ℝ) • (-ξ))).hasFDerivAt.comp_hasDerivAt 0 hline
      change HasDerivAt (fun r : ℝ ↦ L t (xbar t) (deriv xbar t + r • (-ξ))) _ 0 at hd
      rw [inner_gradY_eq_fderiv]
      simpa using hd
    have hslope : Tendsto
        (fun r : ℝ ↦ r⁻¹ • (L t (xbar t) (deriv xbar t + r • (-ξ)) - L t (xbar t) (deriv xbar t)))
        (𝓝[≠] (0 : ℝ)) (𝓝 ⟪gradY L t (xbar t) (deriv xbar t), -ξ⟫_ℝ) :=
      (hasDerivAt_iff_tendsto_slope.1 hLy).congr (fun r ↦ by simp [slope, sub_zero])
    have hslope' : Tendsto
        (fun r : ℝ ↦ (1 / r) * (L t (xbar t) (deriv xbar t + (-r) • ξ) -
          L t (xbar t) (deriv xbar t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-⟪gradY L t (xbar t) (deriv xbar t), ξ⟫_ℝ)) := by
      have heq : (fun r : ℝ ↦ (1 / r) * (L t (xbar t) (deriv xbar t + (-r) • ξ) -
          L t (xbar t) (deriv xbar t))) =
          fun r : ℝ ↦ r⁻¹ • (L t (xbar t) (deriv xbar t + r • (-ξ)) -
          L t (xbar t) (deriv xbar t)) := by
        funext r
        rw [smul_neg, neg_smul, smul_eq_mul, one_div]
      rw [heq, ← inner_neg_right]
      exact hslope.mono_left (nhdsWithin_mono (0 : ℝ) (fun _ h ↦ ne_of_gt h))
    exact tendsto_const_nhds.add hslope'
  have hnonneg_r : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (L t (xbar t) (deriv xbar t + ξ) - L t (xbar t) (deriv xbar t)) +
        (1 / r) * (L t (xbar t) (deriv xbar t + (-r) • ξ) - L t (xbar t) (deriv xbar t)) := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin.2 ⟨Iio 1, isOpen_Iio, zero_lt_one, fun r hr ↦ ⟨hr.2, hr.1⟩⟩
    filter_upwards [hmem] with r hr
    exact hstep_r r hr.1 hr.2.le
  rw [weierstrassAlong_def, sub_eq_add_neg]
  exact ge_of_tendsto htend_r hnonneg_r

omit [CompleteSpace E] in
/-- Helper: if `x` is `C¹` on `[a, b]` (`a < b`), then `deriv x` approaches `derivWithin x [a, b]`
from the left at `b` and from the right at `a`. -/
private theorem tendsto_deriv_Iio {a b : ℝ} (hab : a < b) {x : ℝ → E}
    (hC1 : ContDiffOn ℝ 1 x (Icc a b)) :
    Tendsto (deriv x) (𝓝[<] b) (𝓝 (derivWithin x (Icc a b) b)) := by
  have hcw : ContinuousOn (derivWithin x (Icc a b)) (Icc a b) :=
    hC1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hmem : Ioo a b ∈ 𝓝[<] b :=
    mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, hab, fun _ hs ↦ ⟨hs.1, hs.2⟩⟩
  have hnhds : 𝓝[<] b = 𝓝[Ioo a b] b := by
    rw [← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab)), Ioi_inter_Iio]
  have htd : Tendsto (derivWithin x (Icc a b)) (𝓝[<] b) (𝓝 (derivWithin x (Icc a b) b)) :=
    hnhds ▸ ((hcw.continuousWithinAt (right_mem_Icc.2 hab.le)).tendsto.mono_left
      (nhdsWithin_mono b Ioo_subset_Icc_self))
  exact htd.congr' (Filter.eventuallyEq_of_mem hmem fun s hs ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))

omit [CompleteSpace E] in
private theorem tendsto_deriv_Ioi {a b : ℝ} (hab : a < b) {x : ℝ → E}
    (hC1 : ContDiffOn ℝ 1 x (Icc a b)) :
    Tendsto (deriv x) (𝓝[>] a) (𝓝 (derivWithin x (Icc a b) a)) := by
  have hcw : ContinuousOn (derivWithin x (Icc a b)) (Icc a b) :=
    hC1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hmem : Ioo a b ∈ 𝓝[>] a :=
    mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hab, fun _ hs ↦ ⟨hs.2, hs.1⟩⟩
  have hnhds : 𝓝[>] a = 𝓝[Ioo a b] a := by
    rw [← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab)),
      inter_comm (Iio b) (Ioi a), Ioi_inter_Iio]
  have htd : Tendsto (derivWithin x (Icc a b)) (𝓝[>] a) (𝓝 (derivWithin x (Icc a b) a)) :=
    hnhds ▸ ((hcw.continuousWithinAt (left_mem_Icc.2 hab.le)).tendsto.mono_left
      (nhdsWithin_mono a Ioo_subset_Icc_self))
  exact htd.congr' (Filter.eventuallyEq_of_mem hmem fun s hs ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))

omit [CompleteSpace E] in
/-- Helper: around any interior point `τ₀ ∈ Ioo t₀ t₁` of a piecewise-smooth trajectory `xbar`
with corner set `τ`, there exist `a < τ₀ < b` in `[t₀, t₁]` avoiding `τ \ {τ₀}`, together with
finite left and right velocity limits `vm` and `vp` at `τ₀`. -/
private theorem exists_left_right_vel_limits {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {xbar : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar)
    {τ : Finset ℝ}
    (hC1 : ∀ c d : ℝ, Icc c d ⊆ Icc t₀ t₁ → Disjoint (τ : Set ℝ) (Ioo c d) →
      ContDiffOn ℝ 1 xbar (Icc c d))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo t₀ t₁) :
    ∃ a b : ℝ, ∃ vm vp : E,
      a < τ₀ ∧ τ₀ < b ∧ Icc a τ₀ ⊆ Icc t₀ t₁ ∧ Icc τ₀ b ⊆ Icc t₀ t₁ ∧
      Disjoint (τ : Set ℝ) (Ioo a τ₀) ∧ Disjoint (τ : Set ℝ) (Ioo τ₀ b) ∧
      ContinuousAt xbar τ₀ ∧
      Tendsto (deriv xbar) (𝓝[<] τ₀) (𝓝 vm) ∧
      Tendsto (deriv xbar) (𝓝[>] τ₀) (𝓝 vp) := by
  have hopen_u : IsOpen (Ioo t₀ t₁ \ ((τ.erase τ₀ : Finset ℝ) : Set ℝ)) :=
    isOpen_Ioo.sdiff (τ.erase τ₀).finite_toSet.isClosed
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.1 hopen_u τ₀ ⟨hτ₀, by simp⟩
  let a := τ₀ - r / 2
  let b := τ₀ + r / 2
  have ha_def : a = τ₀ - r / 2 := rfl
  have hb_def : b = τ₀ + r / 2 := rfl
  have haτ₀ : a < τ₀ := sub_lt_self τ₀ (half_pos hrpos)
  have hτ₀b : τ₀ < b := lt_add_of_pos_right τ₀ (half_pos hrpos)
  have hsub_l : Icc a τ₀ ⊆ Icc t₀ t₁ := fun s hs ↦
    Ioo_subset_Icc_self (hrball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, ha_def], by linarith [hs.2]⟩)).1
  have hsub_r : Icc τ₀ b ⊆ Icc t₀ t₁ := fun s hs ↦
    Ioo_subset_Icc_self (hrball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2, hb_def]⟩)).1
  have hdisj_l : Disjoint (τ : Set ℝ) (Ioo a τ₀) := Set.disjoint_left.2 fun s hs hsIoo ↦
    (hrball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hsIoo.2)]
      linarith [hsIoo.1, ha_def])).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hsIoo.2.ne, hs⟩))
  have hdisj_r : Disjoint (τ : Set ℝ) (Ioo τ₀ b) := Set.disjoint_left.2 fun s hs hsIoo ↦
    (hrball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hsIoo.1)]
      linarith [hsIoo.2, hb_def])).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hsIoo.1.ne', hs⟩))
  have hcont_xb : ContinuousAt xbar τ₀ :=
    ((uIcc_of_le ht.le ▸ hxbar.continuousOn).continuousWithinAt
      (Ioo_subset_Icc_self hτ₀)).continuousAt (Icc_mem_nhds hτ₀.1 hτ₀.2)
  exact ⟨a, b, _, _, haτ₀, hτ₀b, hsub_l, hsub_r, hdisj_l, hdisj_r, hcont_xb,
    tendsto_deriv_Iio haτ₀ (hC1 a τ₀ hsub_l hdisj_l),
    tendsto_deriv_Ioi hτ₀b (hC1 τ₀ b hsub_r hdisj_r)⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Helper: left-hand limit of `f (t, xbar t, vcurve t)` along `𝓝[<] τ₀`. -/
private theorem tendsto_jet_Iio {V : Type*} [TopologicalSpace V] {τ₀ : ℝ}
    {xbar vcurve : ℝ → E} (hcont : ContinuousAt xbar τ₀)
    {v : E} (htend : Tendsto vcurve (𝓝[<] τ₀) (𝓝 v))
    {f : ℝ × E × E → V} (hf : ContinuousAt f (τ₀, xbar τ₀, v)) :
    Tendsto (fun t ↦ f (t, xbar t, vcurve t)) (𝓝[<] τ₀) (𝓝 (f (τ₀, xbar τ₀, v))) := by
  have h1 : Tendsto (fun t ↦ (t, xbar t, vcurve t)) (𝓝[<] τ₀) (𝓝 (τ₀, xbar τ₀, v)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact continuousWithinAt_id.tendsto.prodMk (hcont.continuousWithinAt.tendsto.prodMk htend)
  exact hf.tendsto.comp h1

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Helper: right-hand limit of `f (t, xbar t, vcurve t)` along `𝓝[>] τ₀`. -/
private theorem tendsto_jet_Ioi {V : Type*} [TopologicalSpace V] {τ₀ : ℝ}
    {xbar vcurve : ℝ → E} (hcont : ContinuousAt xbar τ₀)
    {v : E} (htend : Tendsto vcurve (𝓝[>] τ₀) (𝓝 v))
    {f : ℝ × E × E → V} (hf : ContinuousAt f (τ₀, xbar τ₀, v)) :
    Tendsto (fun t ↦ f (t, xbar t, vcurve t)) (𝓝[>] τ₀) (𝓝 (f (τ₀, xbar τ₀, v))) := by
  have h1 : Tendsto (fun t ↦ (t, xbar t, vcurve t)) (𝓝[>] τ₀) (𝓝 (τ₀, xbar τ₀, v)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact continuousWithinAt_id.tendsto.prodMk (hcont.continuousWithinAt.tendsto.prodMk htend)
  exact hf.tendsto.comp h1

/-- Helper: continuity of the shifted Weierstrass function
`(t, x, y) ↦ weierstrassE L t x y (y + ξ)` on `[t₀, t₁] × E × E`. -/
private theorem continuousOn_weierstrassE_shift {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (hL : IsIntegrandC1On L t₀ t₁) (ξ : E) :
    ContinuousOn (fun p : ℝ × E × E ↦ weierstrassE L p.1 p.2.1 p.2.2 (p.2.2 + ξ))
      (Icc t₀ t₁ ×ˢ univ) := by
  have heq : (fun p : ℝ × E × E ↦ weierstrassE L p.1 p.2.1 p.2.2 (p.2.2 + ξ)) =
      fun p : ℝ × E × E ↦
        L p.1 p.2.1 (p.2.2 + ξ) - L p.1 p.2.1 p.2.2 - ⟪gradY L p.1 p.2.1 p.2.2, ξ⟫_ℝ := by
    funext p
    simp [weierstrassE_def]
  rw [heq]
  have hg : Continuous (fun p : ℝ × E × E ↦ (p.1, p.2.1, p.2.2 + ξ)) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).add continuous_const))
  have h1 : ContinuousOn (fun p : ℝ × E × E ↦ L p.1 p.2.1 (p.2.2 + ξ)) (Icc t₀ t₁ ×ˢ univ) :=
    hL.1.comp hg.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
  exact (h1.sub hL.1).sub (hL.2.2.1.inner continuousOn_const)

/-- Left and right corner limits of the Weierstrass excess function `weierstrassAlong L xbar t ξ`
at a corner point `τ₀ ∈ (τ : Set ℝ)` are nonnegative whenever `weierstrassAlong L xbar t ξ ≥ 0` on
smooth pieces. -/
private theorem weierstrassAlong_corner_limits_of_interior {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar)
    {τ : Finset ℝ} (hτsub : (τ : Set ℝ) ⊆ Ioo t₀ t₁)
    (hC1 : ∀ c d : ℝ, Icc c d ⊆ Icc t₀ t₁ → Disjoint (τ : Set ℝ) (Ioo c d) →
      ContDiffOn ℝ 1 xbar (Icc c d))
    {ξ : E} (hint : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), 0 ≤ weierstrassAlong L xbar t ξ) :
    ∀ τ₀ ∈ (τ : Set ℝ), ∃ wm wp : ℝ,
      Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[<] τ₀) (𝓝 wm) ∧ 0 ≤ wm ∧
      Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[>] τ₀) (𝓝 wp) ∧ 0 ≤ wp := by
  intro τ₀ hτ₀
  have hτ₀_ioo : τ₀ ∈ Ioo t₀ t₁ := hτsub hτ₀
  obtain ⟨a, b, vm, vp, haτ₀, hτ₀b, hsub_l, hsub_r, hdisj_l, hdisj_r, hcont_xb,
      htend_l_v, htend_r_v⟩ :=
    exists_left_right_vel_limits ht hxbar.1 hC1 hτ₀_ioo
  have hw_cont := continuousOn_weierstrassE_shift hL ξ
  have hcont_wE : ∀ y : E,
      ContinuousAt (fun p : ℝ × E × E ↦ weierstrassE L p.1 p.2.1 p.2.2 (p.2.2 + ξ))
        (τ₀, xbar τ₀, y) := fun y ↦
    (hw_cont.continuousWithinAt ⟨Ioo_subset_Icc_self hτ₀_ioo, mem_univ _⟩).continuousAt
      (prod_mem_nhds (Icc_mem_nhds hτ₀_ioo.1 hτ₀_ioo.2) univ_mem)
  let wm := weierstrassE L τ₀ (xbar τ₀) vm (vm + ξ)
  let wp := weierstrassE L τ₀ (xbar τ₀) vp (vp + ξ)
  have htend_l : Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[<] τ₀) (𝓝 wm) :=
    tendsto_jet_Iio hcont_xb htend_l_v (hcont_wE vm)
  have htend_r : Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[>] τ₀) (𝓝 wp) :=
    tendsto_jet_Ioi hcont_xb htend_r_v (hcont_wE vp)
  have hnonneg_l : 0 ≤ wm := by
    refine ge_of_tendsto htend_l ?_
    have hmem : Ioo a τ₀ ∈ 𝓝[<] τ₀ :=
      mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, haτ₀, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
    filter_upwards [hmem] with s hs
    exact hint s ⟨⟨(hsub_l (left_mem_Icc.2 haτ₀.le)).1.trans_lt hs.1, hs.2.trans hτ₀_ioo.2⟩,
      fun hmem' ↦ Set.disjoint_left.1 hdisj_l hmem' hs⟩
  have hnonneg_r : 0 ≤ wp := by
    refine ge_of_tendsto htend_r ?_
    have hmem : Ioo τ₀ b ∈ 𝓝[>] τ₀ :=
      mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hτ₀b, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
    filter_upwards [hmem] with s hs
    exact hint s ⟨⟨hτ₀_ioo.1.trans hs.1, hs.2.trans_le (hsub_r (right_mem_Icc.2 hτ₀b.le)).2⟩,
      fun hmem' ↦ Set.disjoint_left.1 hdisj_r hmem' hs⟩
  exact ⟨wm, wp, htend_l, hnonneg_l, htend_r, hnonneg_r⟩

/-- Weak Weierstrass necessary condition: if `xbar` is a weak local minimum of a `C¹` variational
problem on `[t₀, t₁]`, then there exist a finite interior corner set `τ ⊂ (t₀, t₁)` (outside which
`xbar` is differentiable with continuous derivative) and `δ > 0` such that for every
`ξ ∈ closedBall 0 δ`, `weierstrassAlong L xbar t ξ ≥ 0` on `(t₀, t₁) \ τ`, with nonnegative left
and right limits at every corner point `τ₀ ∈ τ`. -/
theorem weierstrassAlong_nonneg_of_isWeakLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar) :
    ∃ τ : Finset ℝ, (τ : Set ℝ) ⊆ Ioo t₀ t₁ ∧
      (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ xbar t) ∧
      ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ)) ∧
      ∃ δ > 0,
        (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ ∈ closedBall (0 : E) δ,
          0 ≤ weierstrassAlong L xbar t ξ) ∧
        (∀ τ₀ ∈ (τ : Set ℝ), ∀ ξ ∈ closedBall (0 : E) δ, ∃ wm wp : ℝ,
          Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[<] τ₀) (𝓝 wm) ∧ 0 ≤ wm ∧
          Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[>] τ₀) (𝓝 wp) ∧ 0 ≤ wp) := by
  obtain ⟨hxbar_adm, δ, hδpos, hmin⟩ := hxbar
  obtain ⟨τ, hτsub, hC1, hdiff, hcont⟩ := hxbar_adm.1.exists_corners ht
  have hmin_v : IsLocalMinWithVelBound L t₀ t₁ x₀ x₁ xbar true δ :=
    ⟨hxbar_adm, hδpos, fun x hx hsup hess ↦ hmin x hx (max_le hsup (hess rfl))⟩
  have hint : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ ∈ closedBall (0 : E) δ,
      0 ≤ weierstrassAlong L xbar t ξ := fun t htmem ξ hξ ↦
    weierstrassAlong_nonneg_of_isLocalMinWithVelBound ht hL hmin_v hdiff hcont htmem
      (fun _ ↦ by simpa [mem_closedBall, dist_zero_right] using hξ)
  refine ⟨τ, hτsub, hdiff, hcont, δ, hδpos, hint, fun τ₀ hτ₀ ξ hξ ↦
    weierstrassAlong_corner_limits_of_interior ht hL hxbar_adm hτsub hC1
      (fun t htmem ↦ hint t htmem ξ hξ) τ₀ hτ₀⟩

/-- Strong Weierstrass necessary condition: if `xbar` is a strong local minimum of a `C¹`
variational problem on `[t₀, t₁]`, then there exists a finite interior corner set `τ ⊂ (t₀, t₁)`
(outside which `xbar` is differentiable with continuous derivative) such that for all `ξ : E`,
`weierstrassAlong L xbar t ξ ≥ 0` on `(t₀, t₁) \ τ`, with nonnegative left and right limits at
every corner point `τ₀ ∈ τ`. -/
theorem weierstrassAlong_nonneg_of_isStrongLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsStrongLocalMin L t₀ t₁ x₀ x₁ xbar) :
    ∃ τ : Finset ℝ, (τ : Set ℝ) ⊆ Ioo t₀ t₁ ∧
      (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ xbar t) ∧
      ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ)) ∧
      (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ : E, 0 ≤ weierstrassAlong L xbar t ξ) ∧
      (∀ τ₀ ∈ (τ : Set ℝ), ∀ ξ : E, ∃ wm wp : ℝ,
        Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[<] τ₀) (𝓝 wm) ∧ 0 ≤ wm ∧
        Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[>] τ₀) (𝓝 wp) ∧ 0 ≤ wp) := by
  obtain ⟨hxbar_adm, δ, hδpos, hmin⟩ := hxbar
  obtain ⟨τ, hτsub, hC1, hdiff, hcont⟩ := hxbar_adm.1.exists_corners ht
  have hmin_v : IsLocalMinWithVelBound L t₀ t₁ x₀ x₁ xbar false δ :=
    ⟨hxbar_adm, hδpos, fun x hx hsup _ ↦ hmin x hx hsup⟩
  have hint : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ : E, 0 ≤ weierstrassAlong L xbar t ξ :=
    fun t htmem ξ ↦ weierstrassAlong_nonneg_of_isLocalMinWithVelBound ht hL hmin_v hdiff hcont htmem
      (fun h ↦ absurd h (by decide))
  refine ⟨τ, hτsub, hdiff, hcont, hint, fun τ₀ hτ₀ ξ ↦
    weierstrassAlong_corner_limits_of_interior ht hL hxbar_adm hτsub hC1
      (fun t htmem ↦ hint t htmem ξ) τ₀ hτ₀⟩

/-- Legendre second-order necessary condition: if `xbar` is a weak local minimum of a `C¹`
variational problem on `[t₀, t₁]` and `L` has continuous second partial derivative `hessY L` in the
velocity variable, then there exists a finite interior corner set `τ ⊂ (t₀, t₁)` (outside which
`xbar` is differentiable with continuous derivative) such that for all `ξ : E`,
`⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ ≥ 0` on `(t₀, t₁) \ τ`, with nonnegative left and right
limits at every corner point `τ₀ ∈ τ`. -/
theorem legendre_nonneg_of_isWeakLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    (hLyy_cont : ContinuousOn (fun p : ℝ × E × E ↦ hessY L p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ))
    (hLyy_diff : ∀ t ∈ Icc t₀ t₁, ∀ x y : E, DifferentiableAt ℝ (fun y' ↦ gradY L t x y') y)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar) :
    ∃ τ : Finset ℝ, (τ : Set ℝ) ⊆ Ioo t₀ t₁ ∧
      (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ xbar t) ∧
      ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ)) ∧
      (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ : E,
        0 ≤ ⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ) ∧
      (∀ τ₀ ∈ (τ : Set ℝ), ∀ ξ : E, ∃ lm lp : ℝ,
        Tendsto (fun t ↦ ⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ)
          (𝓝[<] τ₀) (𝓝 lm) ∧ 0 ≤ lm ∧
        Tendsto (fun t ↦ ⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ)
          (𝓝[>] τ₀) (𝓝 lp) ∧ 0 ≤ lp) := by
  have hxbar_adm := hxbar.1
  obtain ⟨τ, hτsub, hC1, hdiff, hcont⟩ := hxbar_adm.1.exists_corners ht
  obtain ⟨τw, _, _, _, δ, hδpos, hw, _⟩ := weierstrassAlong_nonneg_of_isWeakLocalMin ht hL hxbar
  have hint_leg : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ : E,
      0 ≤ ⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ := by
    intro t htmem ξ
    by_cases hξ0 : ξ = 0
    · subst hξ0
      simp
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
    have h_at_good : ∀ s ∈ Ioo t₀ t₁ \ ((τ ∪ τw : Finset ℝ) : Set ℝ),
        0 ≤ ⟪ξ, hessY L s (xbar s) (deriv xbar s) ξ⟫_ℝ := by
      intro s hsmem
      have hsmem_w : s ∈ Ioo t₀ t₁ \ (τw : Set ℝ) :=
        ⟨hsmem.1, fun h ↦ hsmem.2 (Finset.mem_union_right _ h)⟩
      let h : ℝ → ℝ := fun u ↦ L s (xbar s) (deriv xbar s + u • ξ)
      let h' : ℝ → ℝ := fun u ↦ ⟪gradY L s (xbar s) (deriv xbar s + u • ξ), ξ⟫_ℝ
      let h'' : ℝ → ℝ := fun u ↦ ⟪hessY L s (xbar s) (deriv xbar s + u • ξ) ξ, ξ⟫_ℝ
      have hh1 : ∀ u : ℝ, HasDerivAt h (h' u) u := fun u ↦ by
        have hline : HasDerivAt (fun r : ℝ ↦ deriv xbar s + r • ξ) ξ u := by
          simpa using (((hasFDerivAt_id u).smul_const ξ).const_add (deriv xbar s)).hasDerivAt
        have hF := (hL.2.2.2.2.1 s (Ioo_subset_Icc_self hsmem.1) (xbar s)
          (deriv xbar s + u • ξ)).hasFDerivAt.comp_hasDerivAt u hline
        dsimp [h']
        rw [inner_gradY_eq_fderiv]
        exact hF
      have hh2 : ∀ u : ℝ, HasDerivAt h' (h'' u) u := fun u ↦ by
        have hline : HasDerivAt (fun r : ℝ ↦ deriv xbar s + r • ξ) ξ u := by
          simpa using (((hasFDerivAt_id u).smul_const ξ).const_add (deriv xbar s)).hasDerivAt
        have hG : HasDerivAt (fun r : ℝ ↦ gradY L s (xbar s) (deriv xbar s + r • ξ))
            (hessY L s (xbar s) (deriv xbar s + u • ξ) ξ) u := by
          rw [hessY_eq_of_hasFDerivAt (hLyy_diff s (Ioo_subset_Icc_self hsmem.1) (xbar s)
            (deriv xbar s + u • ξ)).hasFDerivAt]
          exact (hLyy_diff s (Ioo_subset_Icc_self hsmem.1) (xbar s)
            (deriv xbar s + u • ξ)).hasFDerivAt.comp_hasDerivAt u hline
        refine (hG.inner ℝ (hasDerivAt_const u ξ)).congr_deriv ?_
        simp [h'']
      have htend_taylor : Tendsto (fun r : ℝ ↦ (h r - h 0 - r * h' 0) / r ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * h'' 0)) := by
        have hcont_h'' : ContinuousAt h'' 0 := by
          have hsIcc : s ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hsmem.1
          have hmem_s : (s, xbar s, deriv xbar s) ∈ Icc t₀ t₁ ×ˢ (univ : Set (E × E)) :=
            ⟨hsIcc, mem_univ _⟩
          have hnhds_s : Icc t₀ t₁ ×ˢ (univ : Set (E × E)) ∈ 𝓝 (s, xbar s, deriv xbar s) :=
            prod_mem_nhds (Icc_mem_nhds hsmem.1.1 hsmem.1.2) univ_mem
          have hcat_H : ContinuousAt (fun p : ℝ × E × E ↦ hessY L p.1 p.2.1 p.2.2)
              (s, xbar s, deriv xbar s) :=
            (hLyy_cont.continuousWithinAt hmem_s).continuousAt hnhds_s
          have hcat_H' : ContinuousAt (fun p : ℝ × E × E ↦ hessY L p.1 p.2.1 p.2.2)
              (s, xbar s, deriv xbar s + (0 : ℝ) • ξ) := by
            simpa using hcat_H
          have hline_c : ContinuousAt (fun u : ℝ ↦ (s, xbar s, deriv xbar s + u • ξ)) 0 :=
            continuousAt_const.prodMk (continuousAt_const.prodMk
              (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))
          have hcomp : ContinuousAt
              (fun u : ℝ ↦ hessY L s (xbar s) (deriv xbar s + u • ξ)) 0 :=
            hcat_H'.tendsto.comp hline_c.tendsto
          exact (hcomp.clm_apply continuousAt_const).inner continuousAt_const
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro η hη
        obtain ⟨ρ, hρpos, hρ⟩ := Metric.continuousAt_iff.1 hcont_h'' (2 * η) (by positivity)
        refine ⟨ρ, hρpos, fun r hrpos hrdist ↦ ?_⟩
        have hr0 : 0 < r := hrpos
        have hrρ : r < ρ := by simpa [Real.dist_eq, abs_of_pos hr0] using hrdist
        let g₁ : ℝ → ℝ := fun u ↦ h r - h u - (r - u) * h' u
        let g₂ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (r - u) ^ 2
        have hg₁ : ∀ u : ℝ, HasDerivAt g₁ (-(r - u) * h'' u) u := fun u ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ r - x) (-1 : ℝ) u := by
            simpa using (hasDerivAt_id u).const_sub r
          have hprod : HasDerivAt (fun x : ℝ ↦ (r - x) * h' x)
              ((-1 : ℝ) * h' u + (r - u) * h'' u) u := hlin.mul (hh2 u)
          have hsub : HasDerivAt (fun x : ℝ ↦ h r - h x) (-h' u) u := by
            simpa using (hh1 u).const_sub (h r)
          convert hsub.sub hprod using 1
          ring
        have hg₂ : ∀ u : ℝ, HasDerivAt g₂ (-(r - u)) u := fun u ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ r - x) (-1 : ℝ) u := by
            simpa using (hasDerivAt_id u).const_sub r
          have hsq : HasDerivAt (fun x : ℝ ↦ (r - x) ^ 2) (2 * (r - u) ^ (2 - 1) * (-1)) u :=
            hlin.pow 2
          convert hsq.const_mul (1 / 2 : ℝ) using 1
          ring
        obtain ⟨θ, hθmem, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g₁
          (fun u ↦ -(r - u) * h'' u) hr0
          (fun u _ ↦ (hg₁ u).continuousAt.continuousWithinAt) (fun u _ ↦ hg₁ u)
          g₂ (fun u ↦ -(r - u))
          (fun u _ ↦ (hg₂ u).continuousAt.continuousWithinAt) (fun u _ ↦ hg₂ u)
        have hrmθ : 0 < r - θ := sub_pos.2 hθmem.2
        have hratio_eq : (h r - h 0 - r * h' 0) / r ^ 2 = (1 / 2 : ℝ) * h'' θ := by
          have hg10 : g₁ r - g₁ 0 = -(h r - h 0 - r * h' 0) := by simp [g₁]
          have hg20 : g₂ r - g₂ 0 = -(1 / 2 : ℝ) * r ^ 2 := by
            simp [g₂]
          rw [hg10, hg20] at hratio
          have hrmθ_ne : r - θ ≠ 0 := hrmθ.ne'
          have hr_ne : r ≠ 0 := hr0.ne'
          field_simp at hratio ⊢
          exact hratio.symm
        have hθ_dist : dist θ 0 < ρ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hθmem.1]
          exact hθmem.2.trans hrρ
        have hclose : ‖h'' θ - h'' 0‖ < 2 * η := by
          simpa [Real.dist_eq] using hρ hθ_dist
        rw [Real.norm_eq_abs] at hclose
        rw [hratio_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num)]
        linarith
      have hnonneg_r : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
          0 ≤ (h r - h 0 - r * h' 0) / r ^ 2 := by
        have hmem : Ioo (0 : ℝ) (δ / ‖ξ‖) ∈ 𝓝[>] (0 : ℝ) :=
          mem_nhdsWithin.2 ⟨Iio (δ / ‖ξ‖), isOpen_Iio, div_pos hδpos hξpos,
            fun r hr ↦ ⟨hr.2, hr.1⟩⟩
        filter_upwards [hmem] with r hr
        have hr_ball : r • ξ ∈ closedBall (0 : E) δ := by
          rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
          exact (le_div_iff₀ hξpos).1 hr.2.le
        have hw_pos := hw s hsmem_w (r • ξ) hr_ball
        have hnum_eq : h r - h 0 - r * h' 0 = weierstrassAlong L xbar s (r • ξ) := by
          dsimp [h, h']
          rw [weierstrassAlong_def, inner_smul_right, zero_smul, add_zero]
        rw [hnum_eq]
        exact div_nonneg hw_pos (sq_nonneg r)
      have hh0_nonneg : 0 ≤ (1 / 2 : ℝ) * h'' 0 := ge_of_tendsto htend_taylor hnonneg_r
      have hsym : ⟪ξ, hessY L s (xbar s) (deriv xbar s) ξ⟫_ℝ = h'' 0 := by
        dsimp [h'']
        rw [zero_smul, add_zero, real_inner_comm]
      rw [hsym]
      linarith
    have hcont_leg : ContinuousOn (fun s ↦ ⟪ξ, hessY L s (xbar s) (deriv xbar s) ξ⟫_ℝ)
        (Ioo t₀ t₁ \ (τ : Set ℝ)) := by
      have hsub : Ioo t₀ t₁ \ (τ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
      have hcont_xb : ContinuousOn xbar (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
        (uIcc_of_le ht.le ▸ hxbar_adm.1.continuousOn).mono hsub
      have hH : ContinuousOn (fun s ↦ hessY L s (xbar s) (deriv xbar s))
          (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
        hLyy_cont.comp (continuousOn_id.prodMk (hcont_xb.prodMk hcont))
          fun s hs ↦ ⟨hsub hs, mem_univ _⟩
      exact continuousOn_const.inner (hH.clm_apply continuousOn_const)
    have hopen_sdiff : IsOpen (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      isOpen_Ioo.sdiff τ.finite_toSet.isClosed
    have hcat : ContinuousAt (fun s ↦ ⟪ξ, hessY L s (xbar s) (deriv xbar s) ξ⟫_ℝ) t :=
      hcont_leg.continuousAt (hopen_sdiff.mem_nhds htmem)
    have hseq_ex : ∀ k : ℕ, ∃ s : ℝ,
        s ∈ Ioo t (min t₁ (t + 1 / ((k : ℝ) + 1))) ∧ s ∉ (τ ∪ τw : Finset ℝ) := by
      intro k
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact exists_mem_Ioo_notMem (τ ∪ τw) (lt_min htmem.1.2 (lt_add_of_pos_right t hkpos))
    choose sseq hsseq_ioo hsseq_not using hseq_ex
    have htend_ub : Tendsto (fun k : ℕ ↦ t + 1 / ((k : ℝ) + 1)) atTop (𝓝 t) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have htend_s : Tendsto sseq atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_ub
        (fun k ↦ (hsseq_ioo k).1.le)
        (fun k ↦ (hsseq_ioo k).2.le.trans (min_le_right _ _))
    exact ge_of_tendsto (hcat.tendsto.comp htend_s) (Filter.Eventually.of_forall fun k ↦
      h_at_good (sseq k) ⟨⟨htmem.1.1.trans (hsseq_ioo k).1,
        (hsseq_ioo k).2.trans_le (min_le_left _ _)⟩, by simpa using hsseq_not k⟩)
  refine ⟨τ, hτsub, hdiff, hcont, hint_leg, fun τ₀ hτ₀ ξ ↦ ?_⟩
  have hτ₀_ioo : τ₀ ∈ Ioo t₀ t₁ := hτsub hτ₀
  obtain ⟨a, b, vm, vp, haτ₀, hτ₀b, hsub_l, hsub_r, hdisj_l, hdisj_r, hcont_xb,
      htend_l_v, htend_r_v⟩ :=
    exists_left_right_vel_limits ht hxbar_adm.1 hC1 hτ₀_ioo
  have hcont_H : ∀ y : E, ContinuousAt (fun p : ℝ × E × E ↦ ⟪ξ, hessY L p.1 p.2.1 p.2.2 ξ⟫_ℝ)
      (τ₀, xbar τ₀, y) := fun y ↦ by
    have hmem_p : (τ₀, xbar τ₀, y) ∈ Icc t₀ t₁ ×ˢ (univ : Set (E × E)) :=
      ⟨Ioo_subset_Icc_self hτ₀_ioo, mem_univ _⟩
    have hnhds_p : Icc t₀ t₁ ×ˢ (univ : Set (E × E)) ∈ 𝓝 (τ₀, xbar τ₀, y) :=
      prod_mem_nhds (Icc_mem_nhds hτ₀_ioo.1 hτ₀_ioo.2) univ_mem
    have hcat_H := (hLyy_cont.continuousWithinAt hmem_p).continuousAt hnhds_p
    exact continuousAt_const.inner (hcat_H.clm_apply continuousAt_const)
  let lm := ⟪ξ, hessY L τ₀ (xbar τ₀) vm ξ⟫_ℝ
  let lp := ⟪ξ, hessY L τ₀ (xbar τ₀) vp ξ⟫_ℝ
  have htend_l : Tendsto (fun t ↦ ⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ)
      (𝓝[<] τ₀) (𝓝 lm) :=
    tendsto_jet_Iio hcont_xb htend_l_v (hcont_H vm)
  have htend_r : Tendsto (fun t ↦ ⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ)
      (𝓝[>] τ₀) (𝓝 lp) :=
    tendsto_jet_Ioi hcont_xb htend_r_v (hcont_H vp)
  have hnonneg_l : 0 ≤ lm := by
    refine ge_of_tendsto htend_l ?_
    have hmem : Ioo a τ₀ ∈ 𝓝[<] τ₀ :=
      mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, haτ₀, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
    filter_upwards [hmem] with s hs
    exact hint_leg s ⟨⟨(hsub_l (left_mem_Icc.2 haτ₀.le)).1.trans_lt hs.1, hs.2.trans hτ₀_ioo.2⟩,
      fun hmem' ↦ Set.disjoint_left.1 hdisj_l hmem' hs⟩ ξ
  have hnonneg_r : 0 ≤ lp := by
    refine ge_of_tendsto htend_r ?_
    have hmem : Ioo τ₀ b ∈ 𝓝[>] τ₀ :=
      mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hτ₀b, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
    filter_upwards [hmem] with s hs
    exact hint_leg s ⟨⟨hτ₀_ioo.1.trans hs.1, hs.2.trans_le (hsub_r (right_mem_Icc.2 hτ₀b.le)).2⟩,
      fun hmem' ↦ Set.disjoint_left.1 hdisj_r hmem' hs⟩ ξ
  exact ⟨lm, lp, htend_l, hnonneg_l, htend_r, hnonneg_r⟩

omit [CompleteSpace E] in
/-- Helper: if `f` is continuous on `[t₀, t₁] × E × E` and `0 ≤ f (t, xbar t, deriv xbar t)`
on `(t₀, t₁) \ τ`, then `f (t, xbar t, deriv xbar t)` has nonnegative one-sided limits at `t₀⁺`
and `t₁⁻`. -/
private theorem jet_endpoint_limits_nonneg {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {xbar : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar)
    {τ : Finset ℝ}
    (hC1 : ∀ c d : ℝ, Icc c d ⊆ Icc t₀ t₁ → Disjoint (τ : Set ℝ) (Ioo c d) →
      ContDiffOn ℝ 1 xbar (Icc c d))
    {f : ℝ × E × E → ℝ} (hf : ContinuousOn f (Icc t₀ t₁ ×ˢ univ))
    (hnonneg : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), 0 ≤ f (t, xbar t, deriv xbar t)) :
    (∃ l₀ : ℝ, Tendsto (fun t ↦ f (t, xbar t, deriv xbar t)) (𝓝[>] t₀) (𝓝 l₀) ∧ 0 ≤ l₀) ∧
    (∃ l₁ : ℝ, Tendsto (fun t ↦ f (t, xbar t, deriv xbar t)) (𝓝[<] t₁) (𝓝 l₁) ∧ 0 ≤ l₁) := by
  have hcont_xb : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar.continuousOn
  constructor
  · let S₀ : Finset ℝ := τ.filter (t₀ < ·)
    let b : ℝ := if h : S₀.Nonempty then min t₁ (S₀.min' h) else t₁
    have hb_gt : t₀ < b := by
      dsimp [b]; split_ifs with h
      exacts [lt_min ht (Finset.mem_filter.1 (S₀.min'_mem h)).2, ht]
    have hb_le : b ≤ t₁ := by
      dsimp [b]; split_ifs; exacts [min_le_left _ _, le_rfl]
    have hdisj₀ : Disjoint (τ : Set ℝ) (Ioo t₀ b) := Set.disjoint_left.2 fun s hsτ hsIoo ↦ by
      have hsS₀ : s ∈ S₀ := Finset.mem_filter.2 ⟨hsτ, hsIoo.1⟩
      have hne : S₀.Nonempty := ⟨s, hsS₀⟩
      have hle : b ≤ s := by
        simp only [b, hne, dite_true]
        exact (min_le_right _ _).trans (S₀.min'_le s hsS₀)
      linarith [hsIoo.2]
    let v₀ : E := derivWithin xbar (Icc t₀ b) t₀
    have hmem₀ : Ioo t₀ b ∈ 𝓝[>] t₀ :=
      mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hb_gt, fun _ hs ↦ ⟨hs.2, hs.1⟩⟩
    have hnhds_eq₀ : 𝓝[>] t₀ = 𝓝[Ioo t₀ b] t₀ := by
      rw [← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb_gt)),
        inter_comm (Iio b) (Ioi t₀), Ioi_inter_Iio]
    have htend_v₀ : Tendsto (deriv xbar) (𝓝[>] t₀) (𝓝 v₀) :=
      tendsto_deriv_Ioi hb_gt (hC1 t₀ b (Icc_subset_Icc_right hb_le) hdisj₀)
    have htend_x₀ : Tendsto xbar (𝓝[>] t₀) (𝓝 (xbar t₀)) :=
      hnhds_eq₀ ▸ ((hcont_xb.continuousWithinAt (left_mem_Icc.2 ht.le)).tendsto.mono_left
        (nhdsWithin_mono t₀ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hb_le))))
    have htend_jet₀ : Tendsto (fun t ↦ (t, xbar t, deriv xbar t)) (𝓝[>] t₀)
        (𝓝[Icc t₀ t₁ ×ˢ univ] (t₀, xbar t₀, v₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by rw [nhds_prod_eq, nhds_prod_eq]
            exact continuousWithinAt_id.tendsto.prodMk (htend_x₀.prodMk htend_v₀))
        (Filter.eventually_of_mem hmem₀ fun _ hs ↦ ⟨⟨hs.1.le, hs.2.le.trans hb_le⟩, mem_univ _⟩)
    have htend_f₀ : Tendsto (fun t ↦ f (t, xbar t, deriv xbar t)) (𝓝[>] t₀)
        (𝓝 (f (t₀, xbar t₀, v₀))) :=
      (hf.continuousWithinAt ⟨left_mem_Icc.2 ht.le, mem_univ _⟩).tendsto.comp htend_jet₀
    exact ⟨_, htend_f₀, ge_of_tendsto htend_f₀ <| Filter.eventually_of_mem hmem₀ fun s hs ↦
      hnonneg s ⟨⟨hs.1, hs.2.trans_le hb_le⟩, fun hmem ↦ Set.disjoint_left.1 hdisj₀ hmem hs⟩⟩
  · let S₁ : Finset ℝ := τ.filter (· < t₁)
    let a : ℝ := if h : S₁.Nonempty then max t₀ (S₁.max' h) else t₀
    have ha_lt : a < t₁ := by
      dsimp [a]; split_ifs with h
      exacts [max_lt ht (Finset.mem_filter.1 (S₁.max'_mem h)).2, ht]
    have ha_ge : t₀ ≤ a := by
      dsimp [a]; split_ifs; exacts [le_max_left _ _, le_rfl]
    have hdisj₁ : Disjoint (τ : Set ℝ) (Ioo a t₁) := Set.disjoint_left.2 fun s hsτ hsIoo ↦ by
      have hsS₁ : s ∈ S₁ := Finset.mem_filter.2 ⟨hsτ, hsIoo.2⟩
      have hne : S₁.Nonempty := ⟨s, hsS₁⟩
      have hle : s ≤ a := by
        simp only [a, hne, dite_true]
        exact (S₁.le_max' s hsS₁).trans (le_max_right _ _)
      linarith [hsIoo.1]
    let v₁ : E := derivWithin xbar (Icc a t₁) t₁
    have hmem₁ : Ioo a t₁ ∈ 𝓝[<] t₁ :=
      mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, ha_lt, fun _ hs ↦ ⟨hs.1, hs.2⟩⟩
    have hnhds_eq₁ : 𝓝[<] t₁ = 𝓝[Ioo a t₁] t₁ := by
      rw [← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha_lt)),
        Ioi_inter_Iio]
    have htend_v₁ : Tendsto (deriv xbar) (𝓝[<] t₁) (𝓝 v₁) :=
      tendsto_deriv_Iio ha_lt (hC1 a t₁ (Icc_subset_Icc_left ha_ge) hdisj₁)
    have htend_x₁ : Tendsto xbar (𝓝[<] t₁) (𝓝 (xbar t₁)) :=
      hnhds_eq₁ ▸ ((hcont_xb.continuousWithinAt (right_mem_Icc.2 ht.le)).tendsto.mono_left
        (nhdsWithin_mono t₁ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ha_ge))))
    have htend_jet₁ : Tendsto (fun t ↦ (t, xbar t, deriv xbar t)) (𝓝[<] t₁)
        (𝓝[Icc t₀ t₁ ×ˢ univ] (t₁, xbar t₁, v₁)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by rw [nhds_prod_eq, nhds_prod_eq]
            exact continuousWithinAt_id.tendsto.prodMk (htend_x₁.prodMk htend_v₁))
        (Filter.eventually_of_mem hmem₁ fun _ hs ↦ ⟨⟨ha_ge.trans hs.1.le, hs.2.le⟩, mem_univ _⟩)
    have htend_f₁ : Tendsto (fun t ↦ f (t, xbar t, deriv xbar t)) (𝓝[<] t₁)
        (𝓝 (f (t₁, xbar t₁, v₁))) :=
      (hf.continuousWithinAt ⟨right_mem_Icc.2 ht.le, mem_univ _⟩).tendsto.comp htend_jet₁
    exact ⟨_, htend_f₁, ge_of_tendsto htend_f₁ <| Filter.eventually_of_mem hmem₁ fun s hs ↦
      hnonneg s ⟨⟨ha_ge.trans_lt hs.1, hs.2⟩, fun hmem ↦ Set.disjoint_left.1 hdisj₁ hmem hs⟩⟩

/-- Helper: endpoint limits of `weierstrassAlong L xbar t ξ` at `t₀⁺` and `t₁⁻` from interior
nonnegativity. -/
private theorem weierstrassAlong_endpoint_limits_of_nonneg {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {xbar : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar)
    {τ : Finset ℝ}
    (hC1 : ∀ c d : ℝ, Icc c d ⊆ Icc t₀ t₁ → Disjoint (τ : Set ℝ) (Ioo c d) →
      ContDiffOn ℝ 1 xbar (Icc c d))
    {ξ : E} (hint : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), 0 ≤ weierstrassAlong L xbar t ξ) :
    (∃ w₀ : ℝ, Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[>] t₀) (𝓝 w₀) ∧ 0 ≤ w₀) ∧
    (∃ w₁ : ℝ, Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[<] t₁) (𝓝 w₁) ∧ 0 ≤ w₁) := by
  let f : ℝ × E × E → ℝ := fun p ↦ weierstrassE L p.1 p.2.1 p.2.2 (p.2.2 + ξ)
  have hjet : (fun t ↦ f (t, xbar t, deriv xbar t)) = fun t ↦ weierstrassAlong L xbar t ξ :=
    funext fun t ↦ (weierstrassAlong_eq_weierstrassE L xbar t ξ).symm
  rw [← hjet]
  exact jet_endpoint_limits_nonneg ht hxbar hC1 (continuousOn_weierstrassE_shift hL ξ)
    fun t htmem ↦ (congrFun hjet t).symm ▸ hint t htmem

/-- Weak Weierstrass endpoint limits: if `xbar` is a weak local minimum of a `C¹` variational
problem on `[t₀, t₁]`, then there exists `δ > 0` such that for every `ξ ∈ closedBall 0 δ`,
`weierstrassAlong L xbar t ξ` has nonnegative right limit at `t₀⁺` and nonnegative left limit at
`t₁⁻`. -/
theorem weierstrassAlong_endpoint_limits_of_isWeakLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar) :
    ∃ δ > 0, ∀ ξ ∈ closedBall (0 : E) δ,
      (∃ w₀ : ℝ, Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[>] t₀) (𝓝 w₀) ∧ 0 ≤ w₀) ∧
      (∃ w₁ : ℝ, Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[<] t₁) (𝓝 w₁) ∧ 0 ≤ w₁) := by
  obtain ⟨τ, _, _, _, δ, hδpos, hw, _⟩ := weierstrassAlong_nonneg_of_isWeakLocalMin ht hL hxbar
  obtain ⟨τc, -, hC1, -⟩ := hxbar.1.1.exists_corners ht
  refine ⟨δ, hδpos, fun ξ hξ ↦ weierstrassAlong_endpoint_limits_of_nonneg ht hL hxbar.1.1
    (τ := τ ∪ τc)
    (fun c d hcd hdisj ↦ hC1 c d hcd
      (hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_right)))
    fun t htmem ↦ hw t ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_left _ h)⟩ ξ hξ⟩

/-- Strong Weierstrass endpoint limits: if `xbar` is a strong local minimum of a `C¹` variational
problem on `[t₀, t₁]`, then for every `ξ : E`, `weierstrassAlong L xbar t ξ` has nonnegative right
limit at `t₀⁺` and nonnegative left limit at `t₁⁻`. -/
theorem weierstrassAlong_endpoint_limits_of_isStrongLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsStrongLocalMin L t₀ t₁ x₀ x₁ xbar) :
    ∀ ξ : E,
      (∃ w₀ : ℝ, Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[>] t₀) (𝓝 w₀) ∧ 0 ≤ w₀) ∧
      (∃ w₁ : ℝ, Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[<] t₁) (𝓝 w₁) ∧ 0 ≤ w₁) := by
  obtain ⟨τ, _, _, _, hw, _⟩ := weierstrassAlong_nonneg_of_isStrongLocalMin ht hL hxbar
  obtain ⟨τc, -, hC1, -⟩ := hxbar.1.1.exists_corners ht
  exact fun ξ ↦ weierstrassAlong_endpoint_limits_of_nonneg ht hL hxbar.1.1 (τ := τ ∪ τc)
    (fun c d hcd hdisj ↦ hC1 c d hcd
      (hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_right)))
    fun t htmem ↦ hw t ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_left _ h)⟩ ξ

/-- Legendre endpoint limits: if `xbar` is a weak local minimum of a `C¹` variational problem on
`[t₀, t₁]` and `L` has continuous second partial derivative `hessY L` in the velocity variable,
then for every `ξ : E`, `⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ` has nonnegative right limit
at `t₀⁺` and nonnegative left limit at `t₁⁻`. -/
theorem legendre_endpoint_limits_of_isWeakLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    (hLyy_cont : ContinuousOn (fun p : ℝ × E × E ↦ hessY L p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ))
    (hLyy_diff : ∀ t ∈ Icc t₀ t₁, ∀ x y : E, DifferentiableAt ℝ (fun y' ↦ gradY L t x y') y)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar) :
    ∀ ξ : E,
      (∃ l₀ : ℝ, Tendsto (fun t ↦ ⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ)
        (𝓝[>] t₀) (𝓝 l₀) ∧ 0 ≤ l₀) ∧
      (∃ l₁ : ℝ, Tendsto (fun t ↦ ⟪ξ, hessY L t (xbar t) (deriv xbar t) ξ⟫_ℝ)
        (𝓝[<] t₁) (𝓝 l₁) ∧ 0 ≤ l₁) := by
  obtain ⟨τ, _, _, _, hleg, _⟩ := legendre_nonneg_of_isWeakLocalMin ht hL hLyy_cont hLyy_diff hxbar
  obtain ⟨τc, -, hC1, -⟩ := hxbar.1.1.exists_corners ht
  intro ξ
  have hf_cont : ContinuousOn (fun p : ℝ × E × E ↦ ⟪ξ, hessY L p.1 p.2.1 p.2.2 ξ⟫_ℝ)
      (Icc t₀ t₁ ×ˢ univ) :=
    continuousOn_const.inner (hLyy_cont.clm_apply continuousOn_const)
  exact jet_endpoint_limits_nonneg ht hxbar.1.1 (τ := τ ∪ τc)
    (fun c d hcd hdisj ↦ hC1 c d hcd
      (hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_right)))
    hf_cont fun t htmem ↦ hleg t ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_left _ h)⟩ ξ

/-- For any finite set `S` and `τ₀ ∈ (t₀, t₁)`, `(t₀, t₁) \ S` belongs to `𝓝[<] τ₀`. -/
private theorem Ioo_sdiff_mem_nhdsWithin_Iio {t₀ t₁ : ℝ} (S : Finset ℝ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo t₀ t₁) :
    (Ioo t₀ t₁ \ (S : Set ℝ)) ∈ 𝓝[<] τ₀ := by
  have hopen : IsOpen (Ioo t₀ t₁ \ ((S.erase τ₀ : Finset ℝ) : Set ℝ)) :=
    isOpen_Ioo.sdiff (S.erase τ₀).finite_toSet.isClosed
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.1 hopen τ₀ ⟨hτ₀, by simp⟩
  have hmem : Ioo (τ₀ - r) τ₀ ∈ 𝓝[<] τ₀ :=
    mem_nhdsWithin.2 ⟨Ioi (τ₀ - r), isOpen_Ioi, sub_lt_self τ₀ hrpos, fun _ hs ↦ ⟨hs.1, hs.2⟩⟩
  refine mem_of_superset hmem fun s hs ↦ ?_
  have hball : s ∈ Metric.ball τ₀ r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hs.2)]
    linarith [hs.1]
  have hu := hrball hball
  exact ⟨hu.1, fun hmem' ↦ hu.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hs.2.ne, hmem'⟩))⟩

/-- For any finite set `S` and `τ₀ ∈ (t₀, t₁)`, `(t₀, t₁) \ S` belongs to `𝓝[>] τ₀`. -/
private theorem Ioo_sdiff_mem_nhdsWithin_Ioi {t₀ t₁ : ℝ} (S : Finset ℝ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo t₀ t₁) :
    (Ioo t₀ t₁ \ (S : Set ℝ)) ∈ 𝓝[>] τ₀ := by
  have hopen : IsOpen (Ioo t₀ t₁ \ ((S.erase τ₀ : Finset ℝ) : Set ℝ)) :=
    isOpen_Ioo.sdiff (S.erase τ₀).finite_toSet.isClosed
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.1 hopen τ₀ ⟨hτ₀, by simp⟩
  have hmem : Ioo τ₀ (τ₀ + r) ∈ 𝓝[>] τ₀ :=
    mem_nhdsWithin.2 ⟨Iio (τ₀ + r), isOpen_Iio, lt_add_of_pos_right τ₀ hrpos,
      fun s hs ↦ ⟨hs.2, hs.1⟩⟩
  refine mem_of_superset hmem fun s hs ↦ ?_
  have hball : s ∈ Metric.ball τ₀ r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
    linarith [hs.2]
  have hu := hrball hball
  exact ⟨hu.1, fun hmem' ↦ hu.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hs.1.ne', hmem'⟩))⟩

/-- Second Weierstrass--Erdmann corner condition: at every corner point `τ₀ ∈ (τ : Set ℝ)` of a
strong local minimum `xbar` of a `C¹` variational problem, the Hamiltonian
`t ↦ L t (xbar t) (deriv xbar t) - ⟪deriv xbar t, gradY L t (xbar t) (deriv xbar t)⟫_ℝ`
has equal finite left and right limits at `τ₀`. -/
theorem weierstrassErdmann_hamiltonian_of_isStrongLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsStrongLocalMin L t₀ t₁ x₀ x₁ xbar)
    {τ : Finset ℝ} (hτsub : (τ : Set ℝ) ⊆ Ioo t₀ t₁)
    (hcont : ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ))) :
    ∀ τ₀ ∈ (τ : Set ℝ), ∃ h : ℝ,
      Tendsto
        (fun t ↦ L t (xbar t) (deriv xbar t) -
          ⟪deriv xbar t, gradY L t (xbar t) (deriv xbar t)⟫_ℝ)
        (𝓝[<] τ₀) (𝓝 h) ∧
      Tendsto
        (fun t ↦ L t (xbar t) (deriv xbar t) -
          ⟪deriv xbar t, gradY L t (xbar t) (deriv xbar t)⟫_ℝ)
        (𝓝[>] τ₀) (𝓝 h) := by
  obtain ⟨τc, -, hC1, -⟩ := hxbar.1.1.exists_corners ht
  obtain ⟨τw, _, _, _, hw, _⟩ := weierstrassAlong_nonneg_of_isStrongLocalMin ht hL hxbar
  have hmom :=
    weierstrassErdmann_momentum_of_isWeakLocalMin ht hL hxbar.isWeakLocalMin hτsub hcont
  intro τ₀ hτ₀
  have hτ₀_ioo : τ₀ ∈ Ioo t₀ t₁ := hτsub hτ₀
  obtain ⟨p, hp_l, hp_r⟩ := hmom τ₀ hτ₀
  obtain ⟨_, _, vm, vp, _, _, _, _, _, _, hcont_xb, htend_l_v, htend_r_v⟩ :=
    exists_left_right_vel_limits ht hxbar.1.1 hC1 hτ₀_ioo
  have hnhds_p : ∀ y : E, (τ₀, xbar τ₀, y) ∈ Icc t₀ t₁ ×ˢ (univ : Set (E × E)) := fun y ↦
    ⟨Ioo_subset_Icc_self hτ₀_ioo, mem_univ _⟩
  have hcat_L : ∀ y : E, ContinuousAt (fun q : ℝ × E × E ↦ L q.1 q.2.1 q.2.2) (τ₀, xbar τ₀, y) :=
    fun y ↦ (hL.1.continuousWithinAt (hnhds_p y)).continuousAt
      (prod_mem_nhds (Icc_mem_nhds hτ₀_ioo.1 hτ₀_ioo.2) univ_mem)
  have hcat_gy : ∀ y : E,
      ContinuousAt (fun q : ℝ × E × E ↦ gradY L q.1 q.2.1 q.2.2) (τ₀, xbar τ₀, y) :=
    fun y ↦ (hL.2.2.1.continuousWithinAt (hnhds_p y)).continuousAt
      (prod_mem_nhds (Icc_mem_nhds hτ₀_ioo.1 hτ₀_ioo.2) univ_mem)
  have hp_l_eq : p = gradY L τ₀ (xbar τ₀) vm :=
    tendsto_nhds_unique hp_l (tendsto_jet_Iio hcont_xb htend_l_v (hcat_gy vm))
  have hp_r_eq : p = gradY L τ₀ (xbar τ₀) vp :=
    tendsto_nhds_unique hp_r (tendsto_jet_Ioi hcont_xb htend_r_v (hcat_gy vp))
  let hm : ℝ := L τ₀ (xbar τ₀) vm - ⟪vm, gradY L τ₀ (xbar τ₀) vm⟫_ℝ
  let hp : ℝ := L τ₀ (xbar τ₀) vp - ⟪vp, gradY L τ₀ (xbar τ₀) vp⟫_ℝ
  have h_le_lr : hm ≤ hp := by
    let ξ : E := vp - vm
    have htend_L_shift :
        Tendsto (fun t ↦ L t (xbar t) (deriv xbar t + ξ)) (𝓝[<] τ₀)
          (𝓝 (L τ₀ (xbar τ₀) (vm + ξ))) :=
      tendsto_jet_Iio hcont_xb (htend_l_v.add tendsto_const_nhds) (hcat_L (vm + ξ))
    have htend_L0 :
        Tendsto (fun t ↦ L t (xbar t) (deriv xbar t)) (𝓝[<] τ₀) (𝓝 (L τ₀ (xbar τ₀) vm)) :=
      tendsto_jet_Iio hcont_xb htend_l_v (hcat_L vm)
    have htend_w :
        Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[<] τ₀)
          (𝓝 (L τ₀ (xbar τ₀) (vm + ξ) - L τ₀ (xbar τ₀) vm - ⟪p, ξ⟫_ℝ)) := by
      have heq : (fun t ↦ weierstrassAlong L xbar t ξ) = fun t ↦
          L t (xbar t) (deriv xbar t + ξ) - L t (xbar t) (deriv xbar t) -
            ⟪gradY L t (xbar t) (deriv xbar t), ξ⟫_ℝ := by
        funext t
        rw [weierstrassAlong_def]
      rw [heq]
      exact (htend_L_shift.sub htend_L0).sub (hp_l.inner tendsto_const_nhds)
    have hw_nonneg : 0 ≤ L τ₀ (xbar τ₀) (vm + ξ) - L τ₀ (xbar τ₀) vm - ⟪p, ξ⟫_ℝ := by
      refine ge_of_tendsto htend_w ?_
      filter_upwards [Ioo_sdiff_mem_nhdsWithin_Iio τw hτ₀_ioo] with s hs
      exact hw s hs ξ
    have hv_eq : vm + ξ = vp := by
      dsimp [ξ]
      abel
    rw [hv_eq] at hw_nonneg
    have hp_inner : ⟪p, ξ⟫_ℝ =
        ⟪vp, gradY L τ₀ (xbar τ₀) vp⟫_ℝ - ⟪vm, gradY L τ₀ (xbar τ₀) vm⟫_ℝ := by
      dsimp [ξ]
      rw [inner_sub_right]
      conv_lhs =>
        arg 1
        rw [hp_r_eq]
      conv_lhs =>
        arg 2
        rw [hp_l_eq]
      rw [real_inner_comm _ vp, real_inner_comm _ vm]
    dsimp [hm, hp]
    linarith [hw_nonneg, hp_inner]
  have h_le_rl : hp ≤ hm := by
    let ξ : E := vm - vp
    have htend_L_shift :
        Tendsto (fun t ↦ L t (xbar t) (deriv xbar t + ξ)) (𝓝[>] τ₀)
          (𝓝 (L τ₀ (xbar τ₀) (vp + ξ))) :=
      tendsto_jet_Ioi hcont_xb (htend_r_v.add tendsto_const_nhds) (hcat_L (vp + ξ))
    have htend_L0 :
        Tendsto (fun t ↦ L t (xbar t) (deriv xbar t)) (𝓝[>] τ₀) (𝓝 (L τ₀ (xbar τ₀) vp)) :=
      tendsto_jet_Ioi hcont_xb htend_r_v (hcat_L vp)
    have htend_w :
        Tendsto (fun t ↦ weierstrassAlong L xbar t ξ) (𝓝[>] τ₀)
          (𝓝 (L τ₀ (xbar τ₀) (vp + ξ) - L τ₀ (xbar τ₀) vp - ⟪p, ξ⟫_ℝ)) := by
      have heq : (fun t ↦ weierstrassAlong L xbar t ξ) = fun t ↦
          L t (xbar t) (deriv xbar t + ξ) - L t (xbar t) (deriv xbar t) -
            ⟪gradY L t (xbar t) (deriv xbar t), ξ⟫_ℝ := by
        funext t
        rw [weierstrassAlong_def]
      rw [heq]
      exact (htend_L_shift.sub htend_L0).sub (hp_r.inner tendsto_const_nhds)
    have hw_nonneg : 0 ≤ L τ₀ (xbar τ₀) (vp + ξ) - L τ₀ (xbar τ₀) vp - ⟪p, ξ⟫_ℝ := by
      refine ge_of_tendsto htend_w ?_
      filter_upwards [Ioo_sdiff_mem_nhdsWithin_Ioi τw hτ₀_ioo] with s hs
      exact hw s hs ξ
    have hv_eq : vp + ξ = vm := by
      dsimp [ξ]
      abel
    rw [hv_eq] at hw_nonneg
    have hp_inner : ⟪p, ξ⟫_ℝ =
        ⟪vm, gradY L τ₀ (xbar τ₀) vm⟫_ℝ - ⟪vp, gradY L τ₀ (xbar τ₀) vp⟫_ℝ := by
      dsimp [ξ]
      rw [inner_sub_right]
      conv_lhs =>
        arg 1
        rw [hp_l_eq]
      conv_lhs =>
        arg 2
        rw [hp_r_eq]
      rw [real_inner_comm _ vm, real_inner_comm _ vp]
    dsimp [hm, hp]
    linarith [hw_nonneg, hp_inner]
  have hh_eq : hm = hp := le_antisymm h_le_lr h_le_rl
  refine ⟨hm, ?_, ?_⟩
  · have htend_L0 := tendsto_jet_Iio hcont_xb htend_l_v (hcat_L vm)
    exact htend_L0.sub (htend_l_v.inner (hp_l_eq ▸ hp_l))
  · have htend_L0 := tendsto_jet_Ioi hcont_xb htend_r_v (hcat_L vp)
    rw [hh_eq]
    exact htend_L0.sub (htend_r_v.inner (hp_r_eq ▸ hp_r))

end WeierstrassAndLegendre

end Papers.arxiv_2512_21918
