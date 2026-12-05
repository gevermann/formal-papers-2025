module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.RadonLyapunov

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# 4-Quadrant Crossing Contradiction Engine (`arXiv:2510.16613`)

Auxiliary contradiction lemmas and the unified 4-quadrant non-crossing theorem
`no_crossing_Icc_pi_mul_add` on `[0, n π + δ]` for Section 3.3 of Rozanova & Chizhonkov
(`arXiv:2510.16613v1`).
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology intervalIntegral

private lemma sparse_contra_aux {n : ℕ} {KMin m p₀ e₀ rθ' γ : ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1) (hm : 0 < m)
    (h1e_pos : 0 < 1 - e₀)
    (hrθ'_pos : 0 < rθ') (hcross : 1 - e₀ ≤ rθ' * Real.sin γ)
    (hcond_split : e₀ ^ 2 / KMin + p₀ ^ 2 ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - m)
    (hbd : rθ' ^ 2 ≤ KMin⁻¹ ^ (n - 1) * (e₀ ^ 2 / KMin + p₀ ^ 2)) : False := by
  have h1 : rθ' ^ 2 < (1 - e₀) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcond_split
      (pow_nonneg (inv_nonneg.2 hKMin_pos.le) (n - 1))
    have hcancel : KMin⁻¹ ^ (n - 1) * KMin ^ (n - 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hKMin_pos.ne', one_pow]
    have hinv_ge : 1 ≤ KMin⁻¹ ^ (n - 1) := one_le_pow₀ ((one_le_inv₀ hKMin_pos).2 hKMin_le)
    calc rθ' ^ 2 ≤ KMin⁻¹ ^ (n - 1) * (KMin ^ (n - 1) * (1 - e₀) ^ 2 - m) := hbd.trans hmul
      _ = (1 - e₀) ^ 2 - KMin⁻¹ ^ (n - 1) * m := by
          rw [mul_sub, ← mul_assoc, hcancel, one_mul]
      _ < (1 - e₀) ^ 2 := by nlinarith
  have hle_r : 1 - e₀ ≤ rθ' := hcross.trans (mul_le_of_le_one_right hrθ'_pos.le (Real.sin_le_one γ))
  exact absurd (pow_le_pow_left₀ h1e_pos.le hle_r 2) h1.not_ge

private lemma delay_split_aux {n : ℕ} {KMin δ φ₀ θ' : ℝ} {P u v r φ : ℝ → ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1)
    (hθ'_0 : 0 ≤ θ') (hθ'_end : θ' ≤ n * Real.pi + δ) (hδ_lt1 : δ < 1 / 5)
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ)
    (hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ)
    (hrecon : ∀ θ ≥ 0, 0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ))
    (hprufer : ODE.IsPruferSolOn (fun θ ↦ (plasmaK (P θ))⁻¹) (fun _ ↦ 1) r φ (Ici 0))
    (hφ_deriv : ∀ θ ≥ 0,
      HasDerivAt φ (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) θ)
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_mono : StrictMonoOn φ (Ici 0))
    (hsub_mono : MonotoneOn (fun θ ↦ θ - φ θ) (Ici 0)) (hφ₀ : φ 0 = φ₀)
    (hphase_gt : n * Real.pi < φ θ' - φ₀)
    (hge25 : 1 / 25 ≤ KMin → False)
    (hno4 : (∀ (m : ℕ) (a b : ℝ), a ∈ Icc 0 θ' → b ∈ Icc 0 θ' → a ≤ b →
        φ a ∈ Ico (m * Real.pi + Real.pi / 2) ((m + 1) * Real.pi) →
        φ b = (m + 1) * Real.pi → r b < 4 * r a) → False) : False := by
  rcases le_or_gt (1 / 25) KMin with hK25 | _
  · exact hge25 hK25
  · by_cases h4 : ∀ (m : ℕ) (a b : ℝ), a ∈ Icc 0 θ' → b ∈ Icc 0 θ' → a ≤ b →
        φ a ∈ Ico (m * Real.pi + Real.pi / 2) ((m + 1) * Real.pi) →
        φ b = (m + 1) * Real.pi → r b < 4 * r a
    · exact hno4 h4
    · push Not at h4
      obtain ⟨m', a, b, ha_in, hb_in, hab, hφa_in, hφb_eq, h4_ge⟩ := h4
      have hdel := qii_qiv_time_delay hKMin_pos hKMin_le ha_in.1 hab hK hu hv hrecon
        hprufer hφ_deriv hφ_cont hφ_mono hφa_in hφb_eq h4_ge
      have hac : 0 - φ 0 ≤ a - φ a := hsub_mono le_rfl ha_in.1 ha_in.1
      have hcb : b - φ b ≤ θ' - φ θ' := hsub_mono hb_in.1 hθ'_0 hb_in.2
      rw [hφ₀] at hac
      linarith

private lemma small_gamma_contra_aux {n : ℕ} (hn : 1 ≤ n) {KMin m p₀ e₀ δ φ₀ θ' γ : ℝ}
    {P u v r φ : ℝ → ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1)
    (hθ'_0 : 0 ≤ θ') (hθ'_end : θ' ≤ n * Real.pi + δ)
    (hδ_lt1 : δ < 1 / 5) (hδ_4n1 : 4 ^ (n + 1) * δ < 1)
    (h1e_pos : 0 < 1 - e₀) (hr0_le : r 0 ≤ 1 - e₀)
    (hcond_split : e₀ ^ 2 / KMin + p₀ ^ 2 ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - m) (hm : 0 < m)
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ)
    (hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ)
    (hrecon : ∀ θ ≥ 0, 0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ))
    (hprufer : ODE.IsPruferSolOn (fun θ ↦ (plasmaK (P θ))⁻¹) (fun _ ↦ 1) r φ (Ici 0))
    (hφ_deriv : ∀ θ ≥ 0,
      HasDerivAt φ (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) θ)
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_mono : StrictMonoOn φ (Ici 0))
    (hsub_mono : MonotoneOn (fun θ ↦ θ - φ θ) (Ici 0)) (hφ₀ : φ 0 = φ₀)
    (hγ_mem : γ ∈ Ioc (0 : ℝ) (Real.pi / 2)) (hcross : 1 - e₀ ≤ r θ' * Real.sin γ)
    (hγ_δ : γ ≤ δ)
    (hK_n : r θ' ^ 2 ≤ KMin⁻¹ ^ n * (e₀ ^ 2 / KMin + p₀ ^ 2))
    (h4_n : (∀ (m : ℕ) (a b : ℝ), a ∈ Icc 0 θ' → b ∈ Icc 0 θ' → a ≤ b →
        φ a ∈ Ico (m * Real.pi + Real.pi / 2) ((m + 1) * Real.pi) →
        φ b = (m + 1) * Real.pi → r b < 4 * r a) →
      r θ' ≤ 4 ^ (n + 1) * r 0)
    (hphase_gt : n * Real.pi < φ θ' - φ₀) : False := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_le : Real.sin γ ≤ δ := (Real.sin_le hγ_mem.1.le).trans hγ_δ
  have hsin_nn : 0 ≤ Real.sin γ :=
    (Real.sin_pos_of_pos_of_lt_pi hγ_mem.1 (hγ_mem.2.trans_lt (half_lt_self hpi_pos))).le
  refine delay_split_aux hKMin_pos hKMin_le hθ'_0 hθ'_end hδ_lt1 hK hu hv hrecon hprufer
    hφ_deriv hφ_cont hφ_mono hsub_mono hφ₀ hphase_gt (fun hK25 ↦ ?_) (fun h4 ↦ ?_)
  · have hbd : r θ' ^ 2 ≤ 25 * (1 - e₀) ^ 2 := by
      have hpow_le : KMin⁻¹ ^ n * KMin ^ (n - 1) = KMin⁻¹ := by
        calc KMin⁻¹ ^ n * KMin ^ (n - 1)
            = KMin⁻¹ ^ (n - 1 + 1) * KMin ^ (n - 1) := by rw [Nat.sub_add_cancel hn]
          _ = (KMin⁻¹ ^ (n - 1) * KMin⁻¹) * KMin ^ (n - 1) := by rw [pow_succ]
          _ = KMin⁻¹ * (KMin⁻¹ * KMin) ^ (n - 1) := by rw [mul_pow]; ring
          _ = KMin⁻¹ := by rw [inv_mul_cancel₀ hKMin_pos.ne', one_pow, mul_one]
      have hinv_le25 : KMin⁻¹ ≤ 25 := by
        rw [inv_le_comm₀ hKMin_pos (by norm_num), ← one_div]; exact hK25
      have h1 : KMin⁻¹ ^ n * (e₀ ^ 2 / KMin + p₀ ^ 2) ≤
          KMin⁻¹ ^ n * (KMin ^ (n - 1) * (1 - e₀) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hcond_split, hm])
          (pow_nonneg (inv_nonneg.2 hKMin_pos.le) n)
      rw [← mul_assoc, hpow_le] at h1
      calc r θ' ^ 2 ≤ KMin⁻¹ * (1 - e₀) ^ 2 := hK_n.trans h1
        _ ≤ 25 * (1 - e₀) ^ 2 := mul_le_mul_of_nonneg_right hinv_le25 (sq_nonneg _)
    have hr_le : r θ' ≤ 5 * (1 - e₀) :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        (by calc r θ' ^ 2 ≤ 25 * (1 - e₀) ^ 2 := hbd
          _ = (5 * (1 - e₀)) ^ 2 := by ring)
    have hlt_cross : r θ' * Real.sin γ < 1 - e₀ := by
      calc r θ' * Real.sin γ ≤ 5 * (1 - e₀) * δ := mul_le_mul hr_le hsin_le hsin_nn (by positivity)
        _ < 5 * (1 - e₀) * (1 / 5) := mul_lt_mul_of_pos_left hδ_lt1 (by positivity)
        _ = 1 - e₀ := by ring
    exact absurd (hcross.trans_lt hlt_cross) (lt_irrefl _)
  · have hr_le : r θ' ≤ 4 ^ (n + 1) * r 0 := h4_n h4
    have hδ_nn : 0 ≤ δ := hγ_mem.1.le.trans hγ_δ
    have hr0_nn : 0 ≤ r 0 := (hrecon 0 le_rfl).1.le
    have hlt_cross : r θ' * Real.sin γ < 1 - e₀ := by
      calc r θ' * Real.sin γ ≤ (4 ^ (n + 1) * r 0) * δ :=
            mul_le_mul hr_le hsin_le hsin_nn (mul_nonneg (by positivity) hr0_nn)
        _ ≤ (4 ^ (n + 1) * (1 - e₀)) * δ := by gcongr
        _ = (4 ^ (n + 1) * δ) * (1 - e₀) := by ring
        _ < 1 * (1 - e₀) := mul_lt_mul_of_pos_right hδ_4n1 h1e_pos
        _ = 1 - e₀ := one_mul _
    exact absurd (hcross.trans_lt hlt_cross) (lt_irrefl _)

private lemma angle_gap_contra_aux {n : ℕ} (hn : 1 ≤ n) {KMin m p₀ e₀ δ φ₀ θ' γ α : ℝ}
    {P u v r φ : ℝ → ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1)
    (hθ'_0 : 0 ≤ θ') (hθ'_end : θ' ≤ n * Real.pi + δ)
    (hδ_nn : 0 ≤ δ) (hδ_lt1 : δ < 1 / 5) (hδ_4n : 4 ^ n * δ < 1 / 5)
    (hδ_5n : 5 ^ n * (1 - e₀) ^ 2 * δ < m / 2)
    (h1e_pos : 0 < 1 - e₀) (hr0_le : r 0 ≤ 1 - e₀)
    (hcond_split : e₀ ^ 2 / KMin + p₀ ^ 2 ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - m) (hm : 0 < m)
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ)
    (hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ)
    (hrecon : ∀ θ ≥ 0, 0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ))
    (hprufer : ODE.IsPruferSolOn (fun θ ↦ (plasmaK (P θ))⁻¹) (fun _ ↦ 1) r φ (Ici 0))
    (hφ_deriv : ∀ θ ≥ 0,
      HasDerivAt φ (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) θ)
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_mono : StrictMonoOn φ (Ici 0))
    (hsub_mono : MonotoneOn (fun θ ↦ θ - φ θ) (Ici 0)) (hφ₀ : φ 0 = φ₀)
    (hγ_mem : γ ∈ Ioc (0 : ℝ) (Real.pi / 2)) (hcross : 1 - e₀ ≤ r θ' * Real.sin γ)
    (hα_mem : α ∈ Ioc (0 : ℝ) (Real.pi / 2)) (habs_eq : |e₀| = r 0 * Real.sin α)
    (hK_n : r θ' ^ 2 ≤ KMin⁻¹ ^ n * r 0 ^ 2)
    (h4_n : (∀ (m : ℕ) (a b : ℝ), a ∈ Icc 0 θ' → b ∈ Icc 0 θ' → a ≤ b →
        φ a ∈ Ico (m * Real.pi + Real.pi / 2) ((m + 1) * Real.pi) →
        φ b = (m + 1) * Real.pi → r b < 4 * r a) →
      r θ' ≤ 4 ^ n * r 0)
    (hγ_le : γ ≤ α + δ) (hα_lt_imp : α < γ → n * Real.pi < φ θ' - φ₀) : False := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hr0_pos : 0 < r 0 := (hrecon 0 le_rfl).1
  have hrθ'_pos : 0 < r θ' := (hrecon θ' hθ'_0).1
  have hsinγ_pos : 0 < Real.sin γ :=
    Real.sin_pos_of_pos_of_lt_pi hγ_mem.1 (hγ_mem.2.trans_lt (half_lt_self hpi_pos))
  rcases le_or_gt γ α with hγ_α | hα_γ
  · have hsin_le : Real.sin γ ≤ Real.sin α :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith only [hγ_mem.1, hpi_pos], hγ_mem.2⟩
        ⟨by linarith only [hα_mem.1, hpi_pos], hα_mem.2⟩ hγ_α
    have hr_le : r θ' ≤ Real.sqrt (KMin⁻¹ ^ n) * r 0 := by
      have hsq : r θ' ^ 2 ≤ (Real.sqrt (KMin⁻¹ ^ n) * r 0) ^ 2 := by
        rwa [mul_pow, Real.sq_sqrt (pow_nonneg (inv_nonneg.2 hKMin_pos.le) n)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hprod_sq : (r θ' * Real.sin γ) ^ 2 ≤ KMin⁻¹ ^ n * e₀ ^ 2 := by
      calc (r θ' * Real.sin γ) ^ 2 ≤ (Real.sqrt (KMin⁻¹ ^ n) * r 0 * Real.sin α) ^ 2 := by
            have h1 : r θ' * Real.sin γ ≤ Real.sqrt (KMin⁻¹ ^ n) * r 0 * Real.sin α :=
              mul_le_mul hr_le hsin_le hsinγ_pos.le (by positivity)
            exact pow_le_pow_left₀ (mul_nonneg hrθ'_pos.le hsinγ_pos.le) h1 2
        _ = KMin⁻¹ ^ n * (r 0 * Real.sin α) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (pow_nonneg (inv_nonneg.2 hKMin_pos.le) n)]; ring
        _ = KMin⁻¹ ^ n * e₀ ^ 2 := by rw [← habs_eq, sq_abs]
    have hpow_split : KMin⁻¹ ^ n = KMin⁻¹ ^ (n - 1) * KMin⁻¹ := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hmul := mul_le_mul_of_nonneg_left
      (show e₀ ^ 2 / KMin ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - m by
        linarith only [hcond_split, sq_nonneg p₀])
      (pow_nonneg (inv_nonneg.2 hKMin_pos.le) (n - 1))
    have hcancel : KMin⁻¹ ^ (n - 1) * KMin ^ (n - 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hKMin_pos.ne', one_pow]
    have hlt_sq : (r θ' * Real.sin γ) ^ 2 < (1 - e₀) ^ 2 := by
      calc (r θ' * Real.sin γ) ^ 2 ≤ KMin⁻¹ ^ (n - 1) * KMin⁻¹ * e₀ ^ 2 := by
            rwa [← hpow_split]
        _ = KMin⁻¹ ^ (n - 1) * (e₀ ^ 2 / KMin) := by rw [div_eq_inv_mul]; ring
        _ ≤ KMin⁻¹ ^ (n - 1) * (KMin ^ (n - 1) * (1 - e₀) ^ 2 - m) := hmul
        _ = (1 - e₀) ^ 2 - KMin⁻¹ ^ (n - 1) * m := by
            rw [mul_sub, ← mul_assoc, hcancel, one_mul]
        _ < (1 - e₀) ^ 2 := sub_lt_self _ (mul_pos (pow_pos (inv_pos.2 hKMin_pos) _) hm)
    exact absurd (pow_le_pow_left₀ h1e_pos.le hcross 2) hlt_sq.not_ge
  · have hsin_le : Real.sin γ ≤ Real.sin α + δ := by
      have h1 := (le_abs_self _).trans (Real.abs_sin_sub_sin_le γ α)
      rw [abs_of_pos (sub_pos.2 hα_γ)] at h1
      linarith only [h1, hγ_le]
    refine delay_split_aux hKMin_pos hKMin_le hθ'_0 hθ'_end hδ_lt1 hK hu hv hrecon hprufer
      hφ_deriv hφ_cont hφ_mono hsub_mono hφ₀ (hα_lt_imp hα_γ) (fun hK25 ↦ ?_) (fun h4 ↦ ?_)
    · have hr_le : r θ' ≤ Real.sqrt (KMin⁻¹ ^ n) * r 0 := by
        have hsq : r θ' ^ 2 ≤ (Real.sqrt (KMin⁻¹ ^ n) * r 0) ^ 2 := by
          rwa [mul_pow, Real.sq_sqrt (pow_nonneg (inv_nonneg.2 hKMin_pos.le) n)]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      have hsur := surplus_KMin_bound hn hKMin_pos hKMin_le hK25 h1e_pos hr0_le hr0_pos.le
        (by linarith only [hcond_split, sq_nonneg p₀]) hδ_nn hδ_5n
      have hle_sur : r θ' * Real.sin γ ≤
          Real.sqrt (KMin⁻¹ ^ n) * |e₀| + Real.sqrt (KMin⁻¹ ^ n) * r 0 * δ := by
        calc r θ' * Real.sin γ ≤ (Real.sqrt (KMin⁻¹ ^ n) * r 0) * (Real.sin α + δ) :=
              mul_le_mul hr_le hsin_le hsinγ_pos.le (by positivity)
          _ = Real.sqrt (KMin⁻¹ ^ n) * (r 0 * Real.sin α) +
                Real.sqrt (KMin⁻¹ ^ n) * r 0 * δ := by ring
          _ = Real.sqrt (KMin⁻¹ ^ n) * |e₀| + Real.sqrt (KMin⁻¹ ^ n) * r 0 * δ := by rw [habs_eq]
      exact absurd (hcross.trans_lt (hle_sur.trans_lt hsur)) (lt_irrefl _)
    · have hr_le : r θ' ≤ 4 ^ n * r 0 := h4_n h4
      have hKlt25 : KMin < 1 / 25 := by
        by_contra hge; push Not at hge
        have hsur := surplus_KMin_bound hn hKMin_pos hKMin_le hge h1e_pos hr0_le hr0_pos.le
          (by linarith only [hcond_split, sq_nonneg p₀]) hδ_nn hδ_5n
        have hr_le2 : r θ' ≤ Real.sqrt (KMin⁻¹ ^ n) * r 0 := by
          have hsq : r θ' ^ 2 ≤ (Real.sqrt (KMin⁻¹ ^ n) * r 0) ^ 2 := by
            rwa [mul_pow, Real.sq_sqrt (pow_nonneg (inv_nonneg.2 hKMin_pos.le) n)]
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
        have hle_sur : r θ' * Real.sin γ ≤
            Real.sqrt (KMin⁻¹ ^ n) * |e₀| + Real.sqrt (KMin⁻¹ ^ n) * r 0 * δ := by
          calc r θ' * Real.sin γ ≤ (Real.sqrt (KMin⁻¹ ^ n) * r 0) * (Real.sin α + δ) :=
                mul_le_mul hr_le2 hsin_le hsinγ_pos.le (by positivity)
            _ = Real.sqrt (KMin⁻¹ ^ n) * |e₀| + Real.sqrt (KMin⁻¹ ^ n) * r 0 * δ := by
                rw [habs_eq]; ring
        exact absurd (hcross.trans_lt (hle_sur.trans_lt hsur)) (lt_irrefl _)
      have he_lt : |e₀| < (1 / 5) ^ n * (1 - e₀) := by
        have h1 : e₀ ^ 2 < KMin ^ n * (1 - e₀) ^ 2 := by
          have he_lt2 : e₀ ^ 2 / KMin < KMin ^ (n - 1) * (1 - e₀) ^ 2 := by
            linarith only [hcond_split, hm, sq_nonneg p₀]
          have hmul := mul_lt_mul_of_pos_right he_lt2 hKMin_pos
          rw [div_mul_cancel₀ _ hKMin_pos.ne'] at hmul
          have hEq : KMin ^ (n - 1) * (1 - e₀) ^ 2 * KMin = KMin ^ n * (1 - e₀) ^ 2 := by
            calc KMin ^ (n - 1) * (1 - e₀) ^ 2 * KMin
                = (KMin ^ (n - 1) * KMin) * (1 - e₀) ^ 2 := by ring
              _ = KMin ^ n * (1 - e₀) ^ 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
          rwa [hEq] at hmul
        have h2 : KMin ^ n < ((1 / 5 : ℝ) ^ n) ^ 2 := by
          have hk2 : KMin ^ n < (1 / 25 : ℝ) ^ n := pow_lt_pow_left₀ hKlt25 hKMin_pos.le (by omega)
          calc KMin ^ n < (1 / 25 : ℝ) ^ n := hk2
            _ = ((1 / 5 : ℝ) ^ 2) ^ n := by norm_num
            _ = ((1 / 5 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        have hsq : |e₀| ^ 2 < ((1 / 5 : ℝ) ^ n * (1 - e₀)) ^ 2 := by
          rw [sq_abs, mul_pow]
          exact h1.trans (mul_lt_mul_of_pos_right h2 (sq_pos_of_pos h1e_pos))
        nlinarith only [hsq, abs_nonneg e₀,
          mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) n) h1e_pos.le]
      have h4e : 4 ^ n * |e₀| < (4 / 5) * (1 - e₀) := by
        have h1 : 4 ^ n * |e₀| < (4 / 5 : ℝ) ^ n * (1 - e₀) := by
          calc 4 ^ n * |e₀| < 4 ^ n * ((1 / 5 : ℝ) ^ n * (1 - e₀)) :=
                mul_lt_mul_of_pos_left he_lt (by positivity)
            _ = (4 / 5 : ℝ) ^ n * (1 - e₀) := by rw [← mul_assoc, ← mul_pow]; norm_num
        have hpow_le : (4 / 5 : ℝ) ^ n ≤ 4 / 5 := by
          calc (4 / 5 : ℝ) ^ n ≤ (4 / 5 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) hn
            _ = 4 / 5 := pow_one _
        nlinarith only [h1, hpow_le, h1e_pos]
      have hprod : r θ' * Real.sin γ < 1 - e₀ := by
        calc r θ' * Real.sin γ ≤ (4 ^ n * r 0) * (Real.sin α + δ) :=
              mul_le_mul hr_le hsin_le hsinγ_pos.le (by positivity)
          _ = 4 ^ n * |e₀| + (4 ^ n * δ) * r 0 := by rw [habs_eq]; ring
          _ ≤ 4 ^ n * |e₀| + (4 ^ n * δ) * (1 - e₀) := by gcongr
          _ < (4 / 5) * (1 - e₀) + (1 / 5) * (1 - e₀) := by
              nlinarith only [h4e, hδ_4n, h1e_pos]
          _ = 1 - e₀ := by ring
      exact absurd (hcross.trans_lt hprod) (lt_irrefl _)

/-- Unified 4-quadrant non-crossing engine on `[0, n π + δ]`. -/
theorem no_crossing_Icc_pi_mul_add {n : ℕ} (hn : 1 ≤ n) {KMin m p₀ e₀ δ : ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1) (hm : 0 < m)
    {P pBar eBar q : ℝ → ℝ}
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hcond : m ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2)
    (hδ_nn : 0 ≤ δ) (hδ_lt1 : δ < 1 / 5)
    (hδ_4n : 4 ^ n * δ < 1 / 5) (hδ_4n1 : 4 ^ (n + 1) * δ < 1)
    (hδ_5n : 5 ^ n * (1 - e₀) ^ 2 * δ < m / 2) :
    e₀ < 1 ∧ ∀ θ ∈ Icc (0 : ℝ) (n * Real.pi + δ), 0 < q θ := by
  obtain ⟨_, he1, h1e_pos, habs, _, hr0_lt, hcond_split⟩ :=
    initial_cond_bounds (n := n) hKMin_pos hKMin_le hm hcond
  refine ⟨he1, ?_⟩
  by_cases hzero : e₀ = 0 ∧ p₀ = 0
  · obtain ⟨rfl, rfl⟩ := hzero
    intro θ hθ
    rw [(eq_const_of_isExtLinCharSolOn_zero_init h hq₀ hp₀ he₀ θ hθ.1).1]
    exact zero_lt_one
  · have hpos0 : 0 < e₀ ^ 2 + p₀ ^ 2 := by
      by_contra hle; push Not at hle
      exact hzero ⟨sq_eq_zero_iff.1 (by nlinarith only [hle, sq_nonneg p₀, sq_nonneg e₀]),
        sq_eq_zero_iff.1 (by nlinarith only [hle, sq_nonneg p₀, sq_nonneg e₀])⟩
    by_contra hnot; push Not at hnot
    obtain ⟨θStar, hθStar_mem, hq_le⟩ := hnot
    set u : ℝ → ℝ := fun θ ↦ q θ - (1 - e₀)
    set v : ℝ → ℝ := pBar
    set r : ℝ → ℝ := pruferRadius u v
    have hSL := isSturmLiouvilleSolOn_shifted_of_isExtLinCharSolOn (convex_Ici 0)
      (le_rfl : (0 : ℝ) ∈ Ici 0) h hq₀ he₀
    rw [ODE.isSturmLiouvilleSolOn_iff] at hSL
    have hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ :=
      fun θ hθ ↦ by simpa only [div_inv_eq_mul, mul_comm] using (hSL θ hθ).2.1
    have hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ :=
      fun θ hθ ↦ by simpa only [one_mul] using (hSL θ hθ).2.2
    obtain ⟨φ₀, hφ₀_mem, φ, hφ₀, hrecon, hprufer, hφ_deriv⟩ :=
      exists_prufer_lift_of_isExtLinCharSolOn h hq₀ hp₀ he₀ hpos0
    obtain ⟨hφ_mono, hsub_mono⟩ :=
      prufer_phase_strictMono_and_theta_sub_phase_mono hKMin_pos hK hφ_deriv
    have hφ_cont : ContinuousOn φ (Ici 0) :=
      fun θ hθ ↦ (hφ_deriv θ hθ).continuousAt.continuousWithinAt
    have hu0 : u 0 = e₀ := by simp [u, hq₀]
    have hv0 : v 0 = p₀ := hp₀
    have hr0_eq : r 0 ^ 2 = e₀ ^ 2 + p₀ ^ 2 := by
      have h0 : u 0 = r 0 * Real.sin (φ 0) ∧ v 0 = r 0 * Real.cos (φ 0) := (hrecon 0 le_rfl).2
      rw [← prufer_radius_sq_eq_u_sq_add_v_sq h0, hu0, hv0]
    have hre0 : u 0 = r 0 * Real.sin (φ 0) := (hrecon 0 le_rfl).2.1
    have hr0_pos : 0 < r 0 := (hrecon 0 le_rfl).1
    have hr0_le : r 0 ≤ 1 - e₀ := le_of_pow_le_pow_left₀ two_ne_zero h1e_pos.le
      (by rw [hr0_eq]; exact hr0_lt.le)
    have he_div : e₀ ^ 2 ≤ e₀ ^ 2 / KMin := (le_div_iff₀ hKMin_pos).2 (by nlinarith [sq_nonneg e₀])
    obtain ⟨θ', hθ'_mem, j, γ, hγ_mem, hφθ', hcross⟩ :=
      qiii_crossing_reduction habs hθStar_mem.1 hu hrecon (hφ₀ ▸ hφ₀_mem) hφ_cont hφ_mono hu0
        (by dsimp [u]; linarith only [hq_le])
    have hcross' : 1 - e₀ ≤ r θ' * Real.sin γ := hcross
    have hθ'_end : θ' ≤ n * Real.pi + δ := hθ'_mem.2.trans hθStar_mem.2
    have hθ'_0 : 0 ≤ θ' := hθ'_mem.1
    have hφθ'_le : φ θ' - φ₀ ≤ θ' := by
      have := hsub_mono le_rfl hθ'_0 hθ'_0
      dsimp only at this
      rw [hφ₀] at this; linarith only [this]
    have hφθ'_end : φ θ' ≤ φ₀ + n * Real.pi + δ := by linarith only [hφθ'_le, hθ'_end]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rcases eq_or_lt_of_le hφ₀_mem.1 with hφ0_eq | hφ0_pos
    · -- Case 1: `φ₀ = 0`
      have hj_le : 2 * j + 1 ≤ n := by
        have h1 : ((2 * j + 1 : ℕ) : ℝ) * Real.pi < ((n + 1 : ℕ) : ℝ) * Real.pi := by
          conv_rhs => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith only [hφθ', hφθ'_end, hφ0_eq, hγ_mem.1, hδ_lt1, Real.two_le_pi]
        have hlt : 2 * j + 1 < n + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hpi_pos.le
        omega
      have hφ_ge : ((0 + (2 * j + 1) : ℕ) : ℝ) * Real.pi ≤ φ θ' := by
        rw [hφθ']; push_cast; linarith only [hγ_mem.1]
      have hφ0_cast : φ 0 = (0 : ℕ) * Real.pi := by rw [hφ₀, ← hφ0_eq, Nat.cast_zero, zero_mul]
      obtain ⟨tEnd, htEnd_mem, hφtEnd, hK_end, h4_end⟩ :=
        half_turn_grid_bound hKMin_pos hKMin_le le_rfl hθ'_0 hK hu hv hrecon hφ_cont hφ_mono
          hφ0_cast (2 * j + 1) hφ_ge
      have hq3 := radius_antitone_even_quarter htEnd_mem.1 htEnd_mem.2
        (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono (le_of_eq hφtEnd.symm)
        (by rw [hφθ']; push_cast; linarith only [hγ_mem.2])
      rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
      · have hj_le1 : 2 * j + 1 ≤ n - 1 := by omega
        have hpow_le : KMin⁻¹ ^ (2 * j + 1) ≤ KMin⁻¹ ^ (n - 1) :=
          pow_le_pow_right₀ ((one_le_inv₀ hKMin_pos).2 hKMin_le) hj_le1
        refine sparse_contra_aux hKMin_pos hKMin_le hm h1e_pos (hrecon θ' hθ'_0).1 hcross'
          hcond_split (by
            calc r θ' ^ 2 ≤ r tEnd ^ 2 := hq3.1
              _ ≤ KMin⁻¹ ^ (2 * j + 1) * r 0 ^ 2 := hK_end
              _ ≤ KMin⁻¹ ^ (n - 1) * (e₀ ^ 2 / KMin + p₀ ^ 2) := by
                  rw [hr0_eq]
                  exact mul_le_mul hpow_le (add_le_add he_div le_rfl) (by positivity)
                    (by positivity))
      · have hγ_δ : γ ≤ δ := by
          rw [hφθ', hj_eq, ← hφ0_eq] at hφθ'_end
          linarith only [hφθ'_end]
        refine small_gamma_contra_aux hn hKMin_pos hKMin_le hθ'_0 hθ'_end hδ_lt1 hδ_4n1 h1e_pos
          hr0_le hcond_split hm hK hu hv hrecon hprufer hφ_deriv hφ_cont hφ_mono hsub_mono hφ₀
          hγ_mem hcross' hγ_δ ?_ (fun h4 ↦ ?_) ?_
        · calc r θ' ^ 2 ≤ r tEnd ^ 2 := hq3.1
            _ ≤ KMin⁻¹ ^ (2 * j + 1) * r 0 ^ 2 := hK_end
            _ = KMin⁻¹ ^ n * r 0 ^ 2 := by rw [hj_eq]
            _ ≤ KMin⁻¹ ^ n * (e₀ ^ 2 / KMin + p₀ ^ 2) := by
                rw [hr0_eq]
                exact mul_le_mul_of_nonneg_left (add_le_add he_div le_rfl) (by positivity)
        · calc r θ' ≤ r tEnd := hq3.2
            _ ≤ 4 ^ (2 * j + 1) * r 0 := h4_end (fun m' a b ha hb hab ↦ h4 m' a b ha hb hab)
            _ = 4 ^ n * r 0 := by rw [hj_eq]
            _ ≤ 4 ^ (n + 1) * r 0 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr0_pos.le
        · rw [hφθ', ← hφ0_eq, hj_eq]; linarith only [hγ_mem.1]
    · rcases le_or_gt φ₀ (Real.pi / 2) with hφ0_q1 | hφ0_gt1
      · -- Case 2: `0 < φ₀ ≤ π/2`
        have hj_le : 2 * j + 1 ≤ n := by
          have h1 : ((2 * j + 1 : ℕ) : ℝ) * Real.pi < ((n + 1 : ℕ) : ℝ) * Real.pi := by
            conv_rhs => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            linarith only [hφθ', hφθ'_end, hφ0_q1, hγ_mem.1, hδ_lt1, Real.two_le_pi]
          have hlt : 2 * j + 1 < n + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hpi_pos.le
          omega
        have hmid_mem : Real.pi / 2 ∈ Icc (φ 0) (φ θ') := by
          rw [hφ₀]
          refine ⟨hφ0_q1, ?_⟩
          have : (1 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
          rw [hφθ']; nlinarith only [this, hγ_mem.1, hpi_pos]
        obtain ⟨tMid, htMid_mem, hφtMid⟩ := intermediate_value_Icc hθ'_0
          (hφ_cont.mono Icc_subset_Ici_self) hmid_mem
        have hpi_mem : Real.pi ∈ Icc (φ tMid) (φ θ') := by
          rw [hφtMid, hφθ']
          have : (1 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
          exact ⟨by linarith only [hpi_pos], by nlinarith only [this, hγ_mem.1, hpi_pos]⟩
        obtain ⟨t₁, ht₁_mem, hφt₁⟩ := intermediate_value_Icc htMid_mem.2
          (hφ_cont.mono (fun _ hx ↦ htMid_mem.1.trans hx.1)) hpi_mem
        have ht₁0 : 0 ≤ t₁ := htMid_mem.1.trans ht₁_mem.1
        have hq1 := radius_antitone_even_quarter (m := 0) le_rfl htMid_mem.1
          (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono
          (by rw [hφ₀, Nat.cast_zero, zero_mul]; exact hφ0_pos.le) (by simpa using hφtMid.le)
        have hq2 := radius_bound_odd_quarter (m := 0) hKMin_pos hKMin_le htMid_mem.1 ht₁_mem.1
          (fun θ hθ ↦ (hK θ hθ).1) hu hv hrecon hφ_mono (by simpa using hφtMid.symm.le)
          (by simpa using hφt₁.le)
        have hφt₁_cast : φ t₁ = (1 : ℕ) * Real.pi := by simpa using hφt₁
        have hφ_ge : ((1 + 2 * j : ℕ) : ℝ) * Real.pi ≤ φ θ' := by
          rw [hφθ']; push_cast; linarith only [hγ_mem.1]
        obtain ⟨tEnd, htEnd_mem, hφtEnd, hK_end, h4_end⟩ :=
          half_turn_grid_bound hKMin_pos hKMin_le ht₁0 ht₁_mem.2 hK hu hv hrecon hφ_cont hφ_mono
            hφt₁_cast (2 * j) hφ_ge
        have hq3 := radius_antitone_even_quarter (ht₁0.trans htEnd_mem.1) htEnd_mem.2
          (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono (le_of_eq hφtEnd.symm)
          (by rw [hφθ']; push_cast; linarith only [hγ_mem.2])
        have hK_bd : r θ' ^ 2 ≤ KMin⁻¹ ^ (2 * j + 1) * r 0 ^ 2 := by
          calc r θ' ^ 2 ≤ r tEnd ^ 2 := hq3.1
            _ ≤ KMin⁻¹ ^ (2 * j) * r t₁ ^ 2 := hK_end
            _ ≤ KMin⁻¹ ^ (2 * j) * (KMin⁻¹ * r tMid ^ 2) :=
                mul_le_mul_of_nonneg_left hq2.2 (by positivity)
            _ ≤ KMin⁻¹ ^ (2 * j) * (KMin⁻¹ * r 0 ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq1.1 (by positivity))
                  (by positivity)
            _ = KMin⁻¹ ^ (2 * j + 1) * r 0 ^ 2 := by rw [pow_succ]; ring
        rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
        · have hj_le1 : 2 * j + 1 ≤ n - 1 := by omega
          have hpow_le : KMin⁻¹ ^ (2 * j + 1) ≤ KMin⁻¹ ^ (n - 1) :=
            pow_le_pow_right₀ ((one_le_inv₀ hKMin_pos).2 hKMin_le) hj_le1
          refine sparse_contra_aux hKMin_pos hKMin_le hm h1e_pos (hrecon θ' hθ'_0).1 hcross'
            hcond_split (by
              calc r θ' ^ 2 ≤ KMin⁻¹ ^ (2 * j + 1) * r 0 ^ 2 := hK_bd
                _ ≤ KMin⁻¹ ^ (n - 1) * (e₀ ^ 2 / KMin + p₀ ^ 2) := by
                    rw [hr0_eq]
                    exact mul_le_mul hpow_le (add_le_add he_div le_rfl) (by positivity)
                      (by positivity))
        · have he0_nn : 0 ≤ e₀ := by
            rw [← hu0, hre0, hφ₀]
            exact mul_nonneg hr0_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hφ0_pos.le
              (hφ0_q1.trans (half_le_self hpi_pos.le)))
          have habs_eq : |e₀| = r 0 * Real.sin φ₀ := by
            rw [abs_of_nonneg he0_nn, ← hu0, hre0, hφ₀]
          refine angle_gap_contra_aux hn hKMin_pos hKMin_le hθ'_0 hθ'_end hδ_nn hδ_lt1 hδ_4n hδ_5n
            h1e_pos hr0_le hcond_split hm hK hu hv hrecon hprufer hφ_deriv hφ_cont hφ_mono
            hsub_mono hφ₀ hγ_mem hcross' ⟨hφ0_pos, hφ0_q1⟩ habs_eq
            (by simpa only [hj_eq] using hK_bd) (fun h4 ↦ ?_)
            (by rw [hφθ', hj_eq] at hφθ'_end; linarith only [hφθ'_end])
            (fun hlt ↦ by rw [hφθ', hj_eq]; linarith only [hlt])
          have h4_t1 : r t₁ < 4 * r tMid := h4 0 tMid t₁ htMid_mem
            ⟨ht₁0, ht₁_mem.2⟩ ht₁_mem.1
            ⟨by rw [hφtMid]; push_cast; linarith only,
             by rw [hφtMid]; push_cast; linarith only [hpi_pos]⟩
            (by rw [hφt₁]; push_cast; ring)
          have h4_end' : r tEnd ≤ 4 ^ (2 * j) * r t₁ :=
            h4_end (fun m' a b ha hb hab ↦ h4 m' a b
              ⟨ht₁0.trans ha.1, ha.2⟩ ⟨ht₁0.trans hb.1, hb.2⟩ hab)
          calc r θ' ≤ r tEnd := hq3.2
            _ ≤ 4 ^ (2 * j) * r t₁ := h4_end'
            _ ≤ 4 ^ (2 * j) * (4 * r tMid) := mul_le_mul_of_nonneg_left h4_t1.le (by positivity)
            _ ≤ 4 ^ (2 * j) * (4 * r 0) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq1.2 (by norm_num))
                  (by positivity)
            _ = 4 ^ n * r 0 := by rw [← hj_eq, pow_succ]; ring
      · rcases le_or_gt φ₀ Real.pi with hφ0_q2 | hφ0_gt2
        · -- Case 3: `π/2 < φ₀ ≤ π`
          have hj_le : 2 * j + 1 ≤ n + 1 := by
            have h1 : ((2 * j + 1 : ℕ) : ℝ) * Real.pi < ((n + 2 : ℕ) : ℝ) * Real.pi := by
              conv_rhs => rw [Nat.cast_add, Nat.cast_ofNat, add_mul]
              linarith only [hφθ', hφθ'_end, hφ0_q2, hγ_mem.1, hδ_lt1, Real.two_le_pi]
            have hlt : 2 * j + 1 < n + 2 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hpi_pos.le
            omega
          have hpi_mem : Real.pi ∈ Icc (φ 0) (φ θ') := by
            rw [hφ₀, hφθ']
            have : (1 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
            exact ⟨hφ0_q2, by nlinarith only [this, hγ_mem.1, hpi_pos]⟩
          obtain ⟨t₁, ht₁_mem, hφt₁⟩ := intermediate_value_Icc hθ'_0
            (hφ_cont.mono Icc_subset_Ici_self) hpi_mem
          have hq2 := radius_bound_odd_quarter (m := 0) hKMin_pos hKMin_le le_rfl ht₁_mem.1
            (fun θ hθ ↦ (hK θ hθ).1) hu hv hrecon hφ_mono
            (by rw [hφ₀, Nat.cast_zero, zero_mul, zero_add]; exact hφ0_gt1.le)
            (by simpa using hφt₁.le)
          have ht₁_bd : r t₁ ^ 2 ≤ e₀ ^ 2 / KMin + p₀ ^ 2 := by
            have h1 := hq2.1
            rw [hu0, hv0] at h1
            calc r t₁ ^ 2 ≤ KMin⁻¹ * (e₀ ^ 2 + KMin * p₀ ^ 2) := h1
              _ = e₀ ^ 2 / KMin + p₀ ^ 2 := by field_simp [hKMin_pos.ne']
          have hφt₁_cast : φ t₁ = (1 : ℕ) * Real.pi := by simpa using hφt₁
          have hφ_ge : ((1 + 2 * j : ℕ) : ℝ) * Real.pi ≤ φ θ' := by
            rw [hφθ']; push_cast; linarith only [hγ_mem.1]
          obtain ⟨tEnd, htEnd_mem, hφtEnd, hK_end, h4_end⟩ :=
            half_turn_grid_bound hKMin_pos hKMin_le ht₁_mem.1 ht₁_mem.2 hK hu hv hrecon hφ_cont
              hφ_mono hφt₁_cast (2 * j) hφ_ge
          have hq3 := radius_antitone_even_quarter (ht₁_mem.1.trans htEnd_mem.1) htEnd_mem.2
            (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono (le_of_eq hφtEnd.symm)
            (by rw [hφθ']; push_cast; linarith only [hγ_mem.2])
          have hK_bd : r θ' ^ 2 ≤ KMin⁻¹ ^ (2 * j) * (e₀ ^ 2 / KMin + p₀ ^ 2) := by
            calc r θ' ^ 2 ≤ r tEnd ^ 2 := hq3.1
              _ ≤ KMin⁻¹ ^ (2 * j) * r t₁ ^ 2 := hK_end
              _ ≤ KMin⁻¹ ^ (2 * j) * (e₀ ^ 2 / KMin + p₀ ^ 2) :=
                  mul_le_mul_of_nonneg_left ht₁_bd (by positivity)
          rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
          · have hj_le1 : 2 * j ≤ n - 1 := by omega
            have hpow_le : KMin⁻¹ ^ (2 * j) ≤ KMin⁻¹ ^ (n - 1) :=
              pow_le_pow_right₀ ((one_le_inv₀ hKMin_pos).2 hKMin_le) hj_le1
            refine sparse_contra_aux hKMin_pos hKMin_le hm h1e_pos (hrecon θ' hθ'_0).1
              hcross' hcond_split (hK_bd.trans (mul_le_mul_of_nonneg_right hpow_le
                (add_nonneg (div_nonneg (sq_nonneg _) hKMin_pos.le) (sq_nonneg _))))
          · have hj_n : 2 * j = n := by omega
            have hγ_δ : γ ≤ δ := by
              rw [hφθ', hj_eq] at hφθ'_end; push_cast at hφθ'_end
              linarith only [hφθ'_end, hφ0_q2]
            refine small_gamma_contra_aux hn hKMin_pos hKMin_le hθ'_0 hθ'_end hδ_lt1 hδ_4n1 h1e_pos
              hr0_le hcond_split hm hK hu hv hrecon hprufer hφ_deriv hφ_cont hφ_mono hsub_mono hφ₀
              hγ_mem hcross' hγ_δ (by simpa only [hj_n] using hK_bd) (fun h4 ↦ ?_) ?_
            · have h4_t1 : r t₁ ≤ 4 * r 0 := by
                rcases eq_or_lt_of_le hφ0_q2 with hpi_eq | hlt_pi
                · have ht10 : t₁ = 0 := hφ_mono.injOn ht₁_mem.1 le_rfl (by rw [hφt₁, hφ₀, hpi_eq])
                  rw [ht10]; linarith only [hr0_pos]
                · exact (h4 0 0 t₁ (left_mem_Icc.2 hθ'_0) ht₁_mem ht₁_mem.1
                    ⟨by rw [hφ₀, Nat.cast_zero, zero_mul, zero_add]; exact hφ0_gt1.le,
                     by rw [hφ₀]; simpa using hlt_pi⟩
                    (by rw [hφt₁]; ring)).le
              have h4_end' : r tEnd ≤ 4 ^ (2 * j) * r t₁ :=
                h4_end (fun m' a b ha hb hab ↦ h4 m' a b
                  ⟨ht₁_mem.1.trans ha.1, ha.2⟩ ⟨ht₁_mem.1.trans hb.1, hb.2⟩ hab)
              calc r θ' ≤ r tEnd := hq3.2
                _ ≤ 4 ^ (2 * j) * r t₁ := h4_end'
                _ ≤ 4 ^ n * (4 * r 0) := by
                    rw [hj_n]; exact mul_le_mul_of_nonneg_left h4_t1 (by positivity)
                _ = 4 ^ (n + 1) * r 0 := by rw [pow_succ]; ring
            · rw [hφθ', hj_eq]; push_cast; linarith only [hγ_mem.1, hφ0_q2]
        · rcases le_or_gt φ₀ (3 * Real.pi / 2) with hφ0_q3 | hφ0_gt3
          · -- Case 4: `π < φ₀ ≤ 3π/2`
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · have hq3 := radius_antitone_even_quarter (m := 1) le_rfl hθ'_0
                (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono
                (by rw [hφ₀, Nat.cast_one, one_mul]; exact hφ0_gt2.le)
                (by rw [hφθ']; push_cast; linarith only [hγ_mem.2])
              have hr0_strict : r 0 < 1 - e₀ :=
                lt_of_pow_lt_pow_left₀ 2 h1e_pos.le (hr0_eq ▸ hr0_lt)
              have hle_r0 : 1 - e₀ ≤ r 0 :=
                (hcross'.trans (mul_le_of_le_one_right (hrecon θ' hθ'_0).1.le
                  (Real.sin_le_one γ))).trans hq3.2
              exact absurd (hle_r0.trans_lt hr0_strict) (lt_irrefl _)
            · have hj_le : 2 * j ≤ n := by
                have h1 : ((2 * j + 1 : ℕ) : ℝ) * Real.pi < ((n + 2 : ℕ) : ℝ) * Real.pi := by
                  conv_rhs => rw [Nat.cast_add, Nat.cast_ofNat, add_mul]
                  linarith only [hφθ', hφθ'_end, hφ0_q3, hγ_mem.1, hδ_lt1, Real.two_le_pi]
                have hlt : 2 * j + 1 < n + 2 := by
                  exact_mod_cast lt_of_mul_lt_mul_right h1 hpi_pos.le
                omega
              have hmid_mem : 3 * Real.pi / 2 ∈ Icc (φ 0) (φ θ') := by
                rw [hφ₀, hφθ']
                have : (3 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * j + 1)
                exact ⟨hφ0_q3, by nlinarith only [this, hγ_mem.1, hpi_pos]⟩
              obtain ⟨tMid, htMid_mem, hφtMid⟩ := intermediate_value_Icc hθ'_0
                (hφ_cont.mono Icc_subset_Ici_self) hmid_mem
              have h2pi_mem : 2 * Real.pi ∈ Icc (φ tMid) (φ θ') := by
                rw [hφtMid, hφθ']
                have : (3 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * j + 1)
                exact ⟨by linarith only [hpi_pos], by nlinarith only [this, hγ_mem.1, hpi_pos]⟩
              obtain ⟨t₂, ht₂_mem, hφt₂⟩ := intermediate_value_Icc htMid_mem.2
                (hφ_cont.mono (fun _ hx ↦ htMid_mem.1.trans hx.1)) h2pi_mem
              have ht₂0 : 0 ≤ t₂ := htMid_mem.1.trans ht₂_mem.1
              have hq3_0 := radius_antitone_even_quarter (m := 1) le_rfl htMid_mem.1
                (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono
                (by rw [hφ₀, Nat.cast_one, one_mul]; exact hφ0_gt2.le)
                (by rw [hφtMid, Nat.cast_one, one_mul]; linarith only [hpi_pos])
              have hq4 := radius_bound_odd_quarter (m := 1) hKMin_pos hKMin_le htMid_mem.1 ht₂_mem.1
                (fun θ hθ ↦ (hK θ hθ).1) hu hv hrecon hφ_mono
                (by rw [hφtMid, Nat.cast_one, one_mul]; linarith only [hpi_pos])
                (by rw [hφt₂]; push_cast; linarith only [hpi_pos])
              have hφt₂_cast : φ t₂ = (2 : ℕ) * Real.pi := by simpa using hφt₂
              have hφ_ge : ((2 + (2 * j - 1) : ℕ) : ℝ) * Real.pi ≤ φ θ' := by
                rw [hφθ', show 2 + (2 * j - 1) = 2 * j + 1 by omega]
                push_cast; linarith only [hγ_mem.1]
              obtain ⟨tEnd, htEnd_mem, hφtEnd, hK_end, h4_end⟩ :=
                half_turn_grid_bound hKMin_pos hKMin_le ht₂0 ht₂_mem.2 hK hu hv hrecon hφ_cont
                  hφ_mono hφt₂_cast (2 * j - 1) hφ_ge
              have hq3 := radius_antitone_even_quarter (ht₂0.trans htEnd_mem.1) htEnd_mem.2
                (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono
                (by rw [hφtEnd, show 2 + (2 * j - 1) = 2 * j + 1 by omega])
                (by rw [hφθ']; push_cast; linarith only [hγ_mem.2])
              have hK_bd : r θ' ^ 2 ≤ KMin⁻¹ ^ (2 * j) * r 0 ^ 2 := by
                have hexp : KMin⁻¹ ^ (2 * j - 1) * KMin⁻¹ = KMin⁻¹ ^ (2 * j) := by
                  conv_rhs => rw [show 2 * j = (2 * j - 1) + 1 by omega, pow_succ]
                calc r θ' ^ 2 ≤ r tEnd ^ 2 := hq3.1
                  _ ≤ KMin⁻¹ ^ (2 * j - 1) * r t₂ ^ 2 := hK_end
                  _ ≤ KMin⁻¹ ^ (2 * j - 1) * (KMin⁻¹ * r tMid ^ 2) :=
                      mul_le_mul_of_nonneg_left hq4.2 (by positivity)
                  _ ≤ KMin⁻¹ ^ (2 * j - 1) * (KMin⁻¹ * r 0 ^ 2) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq3_0.1 (by positivity))
                        (by positivity)
                  _ = KMin⁻¹ ^ (2 * j) * r 0 ^ 2 := by rw [← mul_assoc, hexp]
              rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
              · have hj_le1 : 2 * j ≤ n - 1 := by omega
                have hpow_le : KMin⁻¹ ^ (2 * j) ≤ KMin⁻¹ ^ (n - 1) :=
                  pow_le_pow_right₀ ((one_le_inv₀ hKMin_pos).2 hKMin_le) hj_le1
                refine sparse_contra_aux hKMin_pos hKMin_le hm h1e_pos (hrecon θ' hθ'_0).1
                  hcross' hcond_split (by
                    calc r θ' ^ 2 ≤ KMin⁻¹ ^ (2 * j) * r 0 ^ 2 := hK_bd
                      _ ≤ KMin⁻¹ ^ (n - 1) * (e₀ ^ 2 / KMin + p₀ ^ 2) := by
                          rw [hr0_eq]
                          exact mul_le_mul hpow_le (add_le_add he_div le_rfl) (by positivity)
                            (by positivity))
              · set α := φ₀ - Real.pi
                have hα_mem : α ∈ Ioc (0 : ℝ) (Real.pi / 2) :=
                  ⟨by linarith only [hφ0_gt2], by linarith only [hφ0_q3]⟩
                have hsin_eq : Real.sin φ₀ = -Real.sin α := by
                  rw [show φ₀ = α + (1 : ℤ) * Real.pi by dsimp [α]; ring, Real.sin_add_int_mul_pi]
                  simp
                have he0_neg : e₀ ≤ 0 := by
                  rw [← hu0, hre0, hφ₀, hsin_eq]
                  exact mul_nonpos_of_nonneg_of_nonpos hr0_pos.le (neg_nonpos.2
                    (Real.sin_nonneg_of_nonneg_of_le_pi hα_mem.1.le
                      (by linarith only [hα_mem.2, hpi_pos])))
                have habs_eq : |e₀| = r 0 * Real.sin α := by
                  rw [abs_of_nonpos he0_neg, ← hu0, hre0, hφ₀, hsin_eq]; ring
                refine angle_gap_contra_aux hn hKMin_pos hKMin_le hθ'_0 hθ'_end hδ_nn hδ_lt1 hδ_4n
                  hδ_5n h1e_pos hr0_le hcond_split hm hK hu hv hrecon hprufer hφ_deriv hφ_cont
                  hφ_mono hsub_mono hφ₀ hγ_mem hcross' hα_mem habs_eq
                  (by simpa only [hj_eq] using hK_bd) (fun h4 ↦ ?_)
                  (by rw [hφθ', hj_eq] at hφθ'_end; push_cast at hφθ'_end
                      linarith only [hφθ'_end])
                  (fun hlt ↦ by rw [hφθ', hj_eq]; push_cast; linarith only [hlt])
                have h4_t2 : r t₂ < 4 * r tMid := h4 1 tMid t₂ htMid_mem ⟨ht₂0, ht₂_mem.2⟩ ht₂_mem.1
                  ⟨by rw [hφtMid]; push_cast; linarith only [hpi_pos],
                   by rw [hφtMid]; push_cast; linarith only [hpi_pos]⟩
                  (by rw [hφt₂]; push_cast; ring)
                have h4_end' : r tEnd ≤ 4 ^ (2 * j - 1) * r t₂ :=
                  h4_end (fun m' a b ha hb hab ↦ h4 m' a b
                    ⟨ht₂0.trans ha.1, ha.2⟩ ⟨ht₂0.trans hb.1, hb.2⟩ hab)
                have hpow4 : (4 : ℝ) ^ (2 * j - 1) * 4 = 4 ^ n := by
                  rw [← hj_eq]; conv_rhs => rw [show 2 * j = (2 * j - 1) + 1 by omega, pow_succ]
                calc r θ' ≤ r tEnd := hq3.2
                  _ ≤ 4 ^ (2 * j - 1) * r t₂ := h4_end'
                  _ ≤ 4 ^ (2 * j - 1) * (4 * r tMid) :=
                      mul_le_mul_of_nonneg_left h4_t2.le (by positivity)
                  _ ≤ 4 ^ (2 * j - 1) * (4 * r 0) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq3_0.2 (by norm_num))
                        (by positivity)
                  _ = 4 ^ n * r 0 := by rw [← mul_assoc, hpow4]
          · -- Case 5: `3π/2 < φ₀ < 2π`
            have hj_pos : 1 ≤ j := by
              by_contra h0
              have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
              have hle : φ 0 ≤ φ θ' := hφ_mono.monotoneOn le_rfl hθ'_0 hθ'_0
              rw [hφ₀, hφθ', hj0] at hle; push_cast at hle
              linarith only [hle, hφ0_gt3, hγ_mem.2, hpi_pos]
            have hj_le : 2 * j + 1 ≤ n + 2 := by
              have h1 : ((2 * j + 1 : ℕ) : ℝ) * Real.pi < ((n + 3 : ℕ) : ℝ) * Real.pi := by
                conv_rhs => rw [Nat.cast_add, Nat.cast_ofNat, add_mul]
                linarith only [hφθ', hφθ'_end, hφ₀_mem.2, hγ_mem.1, hδ_lt1, Real.two_le_pi]
              have hlt : 2 * j + 1 < n + 3 := by
                exact_mod_cast lt_of_mul_lt_mul_right h1 hpi_pos.le
              omega
            have h2pi_mem : 2 * Real.pi ∈ Icc (φ 0) (φ θ') := by
              rw [hφ₀, hφθ']
              have : (3 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * j + 1)
              exact ⟨hφ₀_mem.2.le, by nlinarith only [this, hγ_mem.1, hpi_pos]⟩
            obtain ⟨t₂, ht₂_mem, hφt₂⟩ := intermediate_value_Icc hθ'_0
              (hφ_cont.mono Icc_subset_Ici_self) h2pi_mem
            have hq4 := radius_bound_odd_quarter (m := 1) hKMin_pos hKMin_le le_rfl ht₂_mem.1
              (fun θ hθ ↦ (hK θ hθ).1) hu hv hrecon hφ_mono
              (by rw [hφ₀]; push_cast; linarith only [hφ0_gt3])
              (by rw [hφt₂]; push_cast; linarith only [hpi_pos])
            have ht₂_bd : r t₂ ^ 2 ≤ e₀ ^ 2 / KMin + p₀ ^ 2 := by
              have h1 := hq4.1
              rw [hu0, hv0] at h1
              calc r t₂ ^ 2 ≤ KMin⁻¹ * (e₀ ^ 2 + KMin * p₀ ^ 2) := h1
                _ = e₀ ^ 2 / KMin + p₀ ^ 2 := by field_simp [hKMin_pos.ne']
            have hφt₂_cast : φ t₂ = (2 : ℕ) * Real.pi := by simpa using hφt₂
            have hφ_ge : ((2 + (2 * j - 1) : ℕ) : ℝ) * Real.pi ≤ φ θ' := by
              rw [hφθ', show 2 + (2 * j - 1) = 2 * j + 1 by omega]
              push_cast; linarith only [hγ_mem.1]
            obtain ⟨tEnd, htEnd_mem, hφtEnd, hK_end, h4_end⟩ :=
              half_turn_grid_bound hKMin_pos hKMin_le ht₂_mem.1 ht₂_mem.2 hK hu hv hrecon hφ_cont
                hφ_mono hφt₂_cast (2 * j - 1) hφ_ge
            have hq3 := radius_antitone_even_quarter (ht₂_mem.1.trans htEnd_mem.1) htEnd_mem.2
              (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono
              (by rw [hφtEnd, show 2 + (2 * j - 1) = 2 * j + 1 by omega])
              (by rw [hφθ']; push_cast; linarith only [hγ_mem.2])
            have hK_bd : r θ' ^ 2 ≤ KMin⁻¹ ^ (2 * j - 1) * (e₀ ^ 2 / KMin + p₀ ^ 2) := by
              calc r θ' ^ 2 ≤ r tEnd ^ 2 := hq3.1
                _ ≤ KMin⁻¹ ^ (2 * j - 1) * r t₂ ^ 2 := hK_end
                _ ≤ KMin⁻¹ ^ (2 * j - 1) * (e₀ ^ 2 / KMin + p₀ ^ 2) :=
                    mul_le_mul_of_nonneg_left ht₂_bd (by positivity)
            rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
            · have hj_le1 : 2 * j - 1 ≤ n - 1 := by omega
              have hpow_le : KMin⁻¹ ^ (2 * j - 1) ≤ KMin⁻¹ ^ (n - 1) :=
                pow_le_pow_right₀ ((one_le_inv₀ hKMin_pos).2 hKMin_le) hj_le1
              refine sparse_contra_aux hKMin_pos hKMin_le hm h1e_pos (hrecon θ' hθ'_0).1
                hcross' hcond_split (hK_bd.trans (mul_le_mul_of_nonneg_right hpow_le
                  (add_nonneg (div_nonneg (sq_nonneg _) hKMin_pos.le) (sq_nonneg _))))
            · have hj_n : 2 * j - 1 = n := by omega
              have hγ_δ : γ ≤ δ := by
                rw [hφθ', hj_eq] at hφθ'_end; push_cast at hφθ'_end
                linarith only [hφθ'_end, hφ₀_mem.2]
              refine small_gamma_contra_aux hn hKMin_pos hKMin_le hθ'_0 hθ'_end hδ_lt1 hδ_4n1
                h1e_pos hr0_le hcond_split hm hK hu hv hrecon hprufer hφ_deriv hφ_cont hφ_mono
                hsub_mono hφ₀ hγ_mem hcross' hγ_δ (by simpa only [hj_n] using hK_bd)
                (fun h4 ↦ ?_) ?_
              · have h4_t2 : r t₂ < 4 * r 0 := h4 1 0 t₂ (left_mem_Icc.2 hθ'_0) ht₂_mem ht₂_mem.1
                  ⟨by rw [hφ₀]; push_cast; linarith only [hφ0_gt3],
                   by rw [hφ₀]; push_cast; linarith only [hφ₀_mem.2]⟩
                  (by rw [hφt₂]; push_cast; ring)
                have h4_end' : r tEnd ≤ 4 ^ (2 * j - 1) * r t₂ :=
                  h4_end (fun m' a b ha hb hab ↦ h4 m' a b
                    ⟨ht₂_mem.1.trans ha.1, ha.2⟩ ⟨ht₂_mem.1.trans hb.1, hb.2⟩ hab)
                calc r θ' ≤ r tEnd := hq3.2
                  _ ≤ 4 ^ (2 * j - 1) * r t₂ := h4_end'
                  _ ≤ 4 ^ n * (4 * r 0) := by
                      rw [hj_n]; exact mul_le_mul_of_nonneg_left h4_t2.le (by positivity)
                  _ = 4 ^ (n + 1) * r 0 := by rw [pow_succ]; ring
              · rw [hφθ', hj_eq]; push_cast; linarith only [hγ_mem.1, hφ₀_mem.2]

end

end

end Papers.arxiv_2510_16613
