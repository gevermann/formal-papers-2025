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

public import Papers.arxiv_2510_16613.Defs
public import Papers.arxiv_2510_16613.Characteristics
public import Papers.arxiv_2510_16613.RadonGluing
public import Papers.arxiv_2510_16613.UniformTimeBoundNeg
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Global Uniform Time Bound Beyond `n π` (`arXiv:2510.16613`)

Formalization of the global uniform time bound `∃ tStar > n π, ∀ ρ₀ θ, θ ∈ [0, tStar] → 0 < q`
under `0 < inf_ρ (sufficientConditionExpr n P₀ E₀ ρ)` from Section 3.3 / Theorem 1 of Rozanova &
Chizhonkov (`arXiv:2510.16613v1`), combining the bounded-`|e₀|` estimate from `RadonGluing` with
plasma oscillation averaging in the large negative `e₀` regime from `UniformTimeBoundNeg`.
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology intervalIntegral

/-! ### Uniform Time Bonus in the Large Negative `e₀` Regime -/

private lemma large_neg_e0_noncrossing_n_one {P₀_pt E₀_pt p₀ e₀ m : ℝ}
    (hm : 0 < m) (hM : 10 ^ 6 < -e₀) {pBar eBar q : ℝ → ℝ}
    (h : IsExtLinCharSolOn (Ici 0) (charPPt P₀_pt E₀_pt) pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hcond : let KMin := 8 / (2 * Real.sqrt (1 + P₀_pt ^ 2) + E₀_pt ^ 2) ^ 3
      m ≤ KMin ^ (1 - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2) :
    ∀ θ ∈ Icc (0 : ℝ) (Real.pi + 1 / 20), 0 < q θ := by
  dsimp only at hcond
  set M := -e₀
  have h1e : 1 - e₀ = 1 + M := by dsimp [M]; ring
  have hcond' : let KMin := 8 / (2 * Real.sqrt (1 + P₀_pt ^ 2) + E₀_pt ^ 2) ^ 3
      m ≤ KMin ^ (1 - 1) * (1 + M) ^ 2 - M ^ 2 / KMin - p₀ ^ 2 := by
    dsimp only; rw [← h1e]; simpa [M] using hcond
  obtain ⟨⟨hK_pos, _⟩, -, -, -, -, hp0_bd, -, -, ⟨hr0_pos, hr0_lt⟩⟩ :=
    large_neg_algebraic_bounds (n := 1) le_rfl hM hm hcond'
  set P : ℝ → ℝ := charPPt P₀_pt E₀_pt
  set KMin := 8 / (2 * Real.sqrt (1 + P₀_pt ^ 2) + E₀_pt ^ 2) ^ 3
  have hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1 := fun θ _ ↦
    ⟨plasmaKMin_pt_le_plasmaK_charPPt P₀_pt E₀_pt θ, plasmaK_le_one (P θ)⟩
  by_contra! hnot
  obtain ⟨θStar, hθStar_mem, hq_le⟩ := hnot
  set u : ℝ → ℝ := fun θ ↦ q θ - (1 - e₀)
  set r : ℝ → ℝ := pruferRadius u pBar
  have hSL := isSturmLiouvilleSolOn_shifted_of_isExtLinCharSolOn (convex_Ici 0)
    (le_rfl : (0 : ℝ) ∈ Ici 0) h hq₀ he₀
  rw [ODE.isSturmLiouvilleSolOn_iff] at hSL
  have hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * pBar θ) (Ici 0) θ :=
    fun θ hθ ↦ by simpa only [u, div_inv_eq_mul, mul_comm] using (hSL θ hθ).2.1
  have hpos0 : 0 < e₀ ^ 2 + p₀ ^ 2 := by
    have : 0 < M ^ 2 + p₀ ^ 2 := hr0_pos
    nlinarith only [this, show e₀ ^ 2 = M ^ 2 by dsimp [M]; ring]
  obtain ⟨φ₀, hφ₀_mem, φ, hφ₀, hrecon, -, hφ_deriv⟩ :=
    exists_prufer_lift_of_isExtLinCharSolOn h hq₀ hp₀ he₀ hpos0
  have hrecon' : ∀ θ ≥ 0,
      0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ pBar θ = r θ * Real.cos (φ θ) := hrecon
  obtain ⟨hφ_mono, hsub_mono⟩ :=
    prufer_phase_strictMono_and_theta_sub_phase_mono hK_pos hK hφ_deriv
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    fun θ hθ ↦ (hφ_deriv θ hθ).continuousAt.continuousWithinAt
  have hu0 : u 0 = e₀ := by simp [u, hq₀]
  have habs_lt : |e₀| < 1 - e₀ := by
    rw [abs_of_neg (by linarith only [hM])]; linarith only [hM]
  obtain ⟨θ', hθ'_mem, j, γ, hγ_mem, hφθ', hcross⟩ :=
    qiii_crossing_reduction habs_lt hθStar_mem.1 hu hrecon' (hφ₀ ▸ hφ₀_mem)
      hφ_cont hφ_mono hu0 (by dsimp [u]; linarith only [hq_le])
  have hr0_eq : r 0 ^ 2 = M ^ 2 + p₀ ^ 2 := by
    have h0 := (hrecon' 0 le_rfl).2
    have hsq := prufer_radius_sq_eq_u_sq_add_v_sq h0
    rw [← hsq, hu0, hp₀]
    dsimp [M]; ring
  have hφ₀_diff : |φ₀ - 3 * Real.pi / 2| ≤ 2 / Real.sqrt M := by
    have h0 := (hrecon' 0 le_rfl).2
    have hu_eq : -M = r 0 * Real.sin φ₀ := by
      have h1 := h0.1
      rw [hφ₀, hu0] at h1
      dsimp [M]
      linarith only [h1]
    have hv_eq : p₀ = r 0 * Real.cos φ₀ := by
      have h1 := h0.2
      rw [hφ₀, hp₀] at h1
      exact h1
    exact abs_prufer_phase_init_sub_three_pi_div_two_le hφ₀_mem (hrecon' 0 le_rfl).1
      (by linarith only [hM]) hu_eq hv_eq hp0_bd
  have hrt_gt : (1000 : ℝ) < Real.sqrt M :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith only [hM])
  have hφ₀_bd : Real.pi < φ₀ ∧ φ₀ < 3 * Real.pi / 2 + 1 / 500 := by
    have h2div : 2 / Real.sqrt M < 1 / 500 := by
      rw [div_lt_div_iff₀ (by linarith only [hrt_gt]) (by norm_num)]; linarith only [hrt_gt]
    have habs := abs_lt.1 (hφ₀_diff.trans_lt h2div)
    constructor <;> linarith only [habs.1, habs.2, Real.two_le_pi]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt pBar (-u θ) (Ici 0) θ := fun θ hθ ↦ by
      simpa only [u, one_mul] using (hSL θ hθ).2.2
    have hq3 := radius_antitone_even_quarter (m := 1) le_rfl hθ'_mem.1
      (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon' hφ_mono
      (by rw [hφ₀, Nat.cast_one, one_mul]; exact hφ₀_bd.1.le)
      (by rw [hφθ']; push_cast; linarith only [hγ_mem.2])
    have hrθ'_ge : 1 + M ≤ r θ' :=
      (by linarith only [hcross, h1e] : 1 + M ≤ r θ' * Real.sin γ).trans
        (mul_le_of_le_one_right (hrecon' θ' hθ'_mem.1).1.le (Real.sin_le_one γ))
    have hsq_le : (1 + M) ^ 2 ≤ r 0 ^ 2 :=
      (pow_le_pow_left₀ (by linarith only [hM]) hrθ'_ge 2).trans hq3.1
    linarith only [hsq_le, hr0_eq, hr0_lt]
  · have hφ_gt : 3 * Real.pi < φ θ' := by
      have hj3 : (3 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * j + 1)
      rw [hφθ']
      nlinarith only [hj3, hγ_mem.1, Real.pi_pos]
    have hsub := hsub_mono le_rfl hθ'_mem.1 hθ'_mem.1
    dsimp only at hsub
    rw [hφ₀] at hsub
    have hθ_le : θ' ≤ Real.pi + 1 / 20 := hθ'_mem.2.trans hθStar_mem.2
    linarith only [hφ_gt, hsub, hθ_le, hφ₀_bd.2, Real.two_le_pi]

private lemma large_neg_e0_noncrossing_n_ge_two {n : ℕ} (hn : 2 ≤ n)
    {P₀_pt E₀_pt p₀ e₀ m : ℝ} (hm : 0 < m) (hM : 10 ^ 6 < -e₀) {pBar eBar q : ℝ → ℝ}
    (h : IsExtLinCharSolOn (Ici 0) (charPPt P₀_pt E₀_pt) pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hcond : let KMin := 8 / (2 * Real.sqrt (1 + P₀_pt ^ 2) + E₀_pt ^ 2) ^ 3
      m ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2) :
    ∀ θ ∈ Icc (0 : ℝ) (n * Real.pi + 1 / 20), 0 < q θ := by
  dsimp only at hcond
  set M := -e₀
  have h1e : 1 - e₀ = 1 + M := by dsimp [M]; ring
  have hcond' : let KMin := 8 / (2 * Real.sqrt (1 + P₀_pt ^ 2) + E₀_pt ^ 2) ^ 3
      m ≤ KMin ^ (n - 1) * (1 + M) ^ 2 - M ^ 2 / KMin - p₀ ^ 2 := by
    dsimp only; rw [← h1e]; simpa [M] using hcond
  obtain ⟨⟨hK_pos, hK_le⟩, -, ⟨hε_nn, hε_lt⟩, ⟨h3ε_mul, hε_le_half⟩, hn1K,
      hp0_bd, hPE_sq, hr0_gap, ⟨hr0_pos, -⟩⟩ :=
    large_neg_algebraic_bounds (by omega : 1 ≤ n) hM hm hcond'
  set P : ℝ → ℝ := charPPt P₀_pt E₀_pt
  set KMin := 8 / (2 * Real.sqrt (1 + P₀_pt ^ 2) + E₀_pt ^ 2) ^ 3
  set ε := (2 * Real.sqrt (1 + P₀_pt ^ 2) + E₀_pt ^ 2) / 2 - 1
  have hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1 := fun θ _ ↦
    ⟨plasmaKMin_pt_le_plasmaK_charPPt P₀_pt E₀_pt θ, plasmaK_le_one (P θ)⟩
  by_contra! hnot
  obtain ⟨θStar, hθStar_mem, hq_le⟩ := hnot
  have hpos_npi := (pos_of_sufficientCondition_ge (by omega : 1 ≤ n) hK_pos hK_le hm hK h
    hq₀ hp₀ he₀ hcond).2
  have hnpi_lt : (n : ℝ) * Real.pi < θStar := by
    by_contra! hle
    exact (hpos_npi θStar ⟨hθStar_mem.1, hle⟩).not_ge hq_le
  have hnpi_nn : 0 ≤ (n : ℝ) * Real.pi := by positivity
  set u : ℝ → ℝ := fun θ ↦ q θ - (1 - e₀)
  set r : ℝ → ℝ := pruferRadius u pBar
  have hSL := isSturmLiouvilleSolOn_shifted_of_isExtLinCharSolOn (convex_Ici 0)
    (le_rfl : (0 : ℝ) ∈ Ici 0) h hq₀ he₀
  rw [ODE.isSturmLiouvilleSolOn_iff] at hSL
  have hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * pBar θ) (Ici 0) θ :=
    fun θ hθ ↦ by simpa only [u, div_inv_eq_mul, mul_comm] using (hSL θ hθ).2.1
  have hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt pBar (-u θ) (Ici 0) θ := fun θ hθ ↦ by
    simpa only [u, one_mul] using (hSL θ hθ).2.2
  have hpos0 : 0 < e₀ ^ 2 + p₀ ^ 2 := by
    have : 0 < M ^ 2 + p₀ ^ 2 := hr0_pos
    nlinarith only [this, show e₀ ^ 2 = M ^ 2 by dsimp [M]; ring]
  obtain ⟨φ₀, hφ₀_mem, φ, hφ₀, hrecon, -, hφ_deriv⟩ :=
    exists_prufer_lift_of_isExtLinCharSolOn h hq₀ hp₀ he₀ hpos0
  have hrecon' : ∀ θ ≥ 0,
      0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ pBar θ = r θ * Real.cos (φ θ) := hrecon
  have h1M_pos : 0 < 1 + M := by linarith only [hM]
  have hu0 : u 0 = e₀ := by simp [u, hq₀]
  have hr0_eq : r 0 ^ 2 = M ^ 2 + p₀ ^ 2 := by
    rw [← prufer_radius_sq_eq_u_sq_add_v_sq (hrecon' 0 le_rfl).2, hu0, hp₀]
    dsimp [M]; ring
  have hr_star_ge : (1 + M) ^ 2 ≤ r θStar ^ 2 := by
    have hu_le : u θStar ≤ -(1 + M) := by dsimp [u]; linarith only [hq_le, h1e]
    have hu_sq : (1 + M) ^ 2 ≤ u θStar ^ 2 := by nlinarith only [hu_le, h1M_pos]
    have hsq := prufer_radius_sq_eq_u_sq_add_v_sq (hrecon' θStar hθStar_mem.1).2
    linarith only [hsq, hu_sq, sq_nonneg (pBar θStar)]
  have hlog_lo : (99 / 100 : ℝ) * n * (1 - KMin) + m / (1 + M) ^ 2 ≤
      Real.log (r θStar ^ 2) - Real.log (r 0 ^ 2) := by
    have hM_ratio : (99 / 100 : ℝ) * (1 + M) ^ 2 ≤ M ^ 2 := by nlinarith only [hM]
    have hgap_1 :
        r 0 ^ 2 ≤ (1 + M) ^ 2 - (99 / 100 : ℝ) * n * (1 - KMin) * (1 + M) ^ 2 - m := by
      have hmul := mul_le_mul_of_nonneg_left hM_ratio
        (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hK_le))
      linarith only [hr0_eq, hr0_gap, hmul]
    have hdiv : r 0 ^ 2 / (1 + M) ^ 2 ≤
        1 - (99 / 100 : ℝ) * n * (1 - KMin) - m / (1 + M) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos h1M_pos)]
      have hcancel : (1 - (99 / 100 : ℝ) * n * (1 - KMin) - m / (1 + M) ^ 2) * (1 + M) ^ 2 =
          (1 + M) ^ 2 - (99 / 100 : ℝ) * n * (1 - KMin) * (1 + M) ^ 2 - m := by
        field_simp [h1M_pos.ne']
      linarith only [hgap_1, hcancel]
    have hr0_sq_pos : 0 < r 0 ^ 2 := by rw [hr0_eq]; exact hr0_pos
    have hlog_r0 := Real.log_le_sub_one_of_pos (div_pos hr0_sq_pos (sq_pos_of_pos h1M_pos))
    rw [Real.log_div hr0_sq_pos.ne' (sq_pos_of_pos h1M_pos).ne'] at hlog_r0
    have hlog_star : Real.log ((1 + M) ^ 2) ≤ Real.log (r θStar ^ 2) :=
      Real.log_le_log (sq_pos_of_pos h1M_pos) hr_star_ge
    linarith only [hlog_r0, hdiv, hlog_star]
  let F : ℝ → ℝ := fun θ ↦ (plasmaK (P θ) - 1) * Real.sin (2 * φ θ)
  have hF_cont : ContinuousOn F (Icc 0 θStar) := by
    have hP_cont : Continuous P :=
      continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_charPPt P₀_pt E₀_pt θ).continuousAt
    have hK_cont : Continuous (fun θ ↦ plasmaK (P θ)) := by
      have hden : Continuous (fun θ ↦ (1 + P θ ^ 2) * Real.sqrt (1 + P θ ^ 2)) :=
        (continuous_const.add (hP_cont.pow 2)).mul
          ((continuous_const.add (hP_cont.pow 2)).sqrt)
      have hnz : ∀ θ, (1 + P θ ^ 2) * Real.sqrt (1 + P θ ^ 2) ≠ 0 := fun θ ↦
        (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))).ne'
      simp_rw [plasmaK_apply]
      exact hden.inv₀ hnz
    have hφ_cont : ContinuousOn φ (Icc 0 θStar) := fun θ hθ ↦
      (hφ_deriv θ hθ.1).continuousAt.continuousWithinAt
    exact (hK_cont.continuousOn.sub continuousOn_const).mul
      (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hφ_cont))
  have hr_sq_eq : ∀ s : ℝ, r s ^ 2 = u s ^ 2 + pBar s ^ 2 := fun s ↦ by
    dsimp only [r]; rw [pruferRadius_apply, Real.sq_sqrt (by positivity)]
  have hr2_eq_fn : (fun s ↦ r s ^ 2) = fun s ↦ u s ^ 2 + pBar s ^ 2 := funext hr_sq_eq
  have hlog_int :
      Real.log (r θStar ^ 2) - Real.log (r 0 ^ 2) = ∫ θ in (0 : ℝ)..θStar, F θ := by
    have hSL' := isSturmLiouvilleSolOn_shifted_of_isExtLinCharSolOn (convex_Ici 0)
      (le_rfl : (0 : ℝ) ∈ Ici 0) h hq₀ he₀
    have hu_c : ContinuousOn u (Icc 0 θStar) := by
      have hc := hSL'.continuousOn_left
      dsimp only [u]
      exact hc.mono Icc_subset_Ici_self
    have hv_c : ContinuousOn pBar (Icc 0 θStar) :=
      hSL'.continuousOn_right.mono Icc_subset_Ici_self
    have hcont_r2 : ContinuousOn (fun s ↦ r s ^ 2) (Icc 0 θStar) := by
      rw [hr2_eq_fn]
      exact (hu_c.pow 2).add (hv_c.pow 2)
    have hlog_c : ContinuousOn (fun s ↦ Real.log (r s ^ 2)) (Icc 0 θStar) :=
      Real.continuousOn_log.comp hcont_r2 fun s hs ↦ (sq_pos_of_pos (hrecon' s hs.1).1).ne'
    have hlog_d : ∀ θ ∈ Ioo 0 θStar, HasDerivAt (fun s ↦ Real.log (r s ^ 2)) (F θ) θ := by
      intro θ hθ
      have hr2_w : HasDerivWithinAt (fun s ↦ r s ^ 2)
          (2 * (plasmaK (P θ) - 1) * u θ * pBar θ) (Ici 0) θ := by
        rw [hr2_eq_fn]
        exact hasDerivWithinAt_u_sq_add_v_sq (K := fun s ↦ plasmaK (P s))
          (hu θ hθ.1.le) (hv θ hθ.1.le)
      have hr2_d := hr2_w.hasDerivAt (Ici_mem_nhds hθ.1)
      have hlog_d0 := (Real.hasDerivAt_log (sq_pos_of_pos (hrecon' θ hθ.1.le).1).ne').comp θ hr2_d
      refine hlog_d0.congr_deriv ?_
      have hrec := (hrecon' θ hθ.1.le).2
      have hr_ne : r θ ≠ 0 := (hrecon' θ hθ.1.le).1.ne'
      dsimp only [F]
      rw [hrec.1, hrec.2, Real.sin_two_mul]
      field_simp [hr_ne]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθStar_mem.1 hlog_c hlog_d
      (hF_cont.intervalIntegrable_of_Icc hθStar_mem.1)).symm
  have hF_split : ∫ θ in (0 : ℝ)..θStar, F θ =
      (∫ θ in (0 : ℝ)..(n * Real.pi), F θ) + (∫ θ in (n * Real.pi)..θStar, F θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hF_cont.mono (Icc_subset_Icc_right hnpi_lt.le)).intervalIntegrable_of_Icc hnpi_nn)
      ((hF_cont.mono (Icc_subset_Icc_left hnpi_nn)).intervalIntegrable_of_Icc hnpi_lt.le)).symm
  have htail_le : ∫ θ in (n * Real.pi)..θStar, F θ ≤ (1 / 40 : ℝ) * n * (1 - KMin) := by
    have hpt : ∀ θ ∈ Icc (n * Real.pi) θStar, F θ ≤ 1 - KMin := fun θ hθ ↦ by
      have hθ0 : 0 ≤ θ := hnpi_nn.trans hθ.1
      have hK_bd := hK θ hθ0
      have hF_abs : |F θ| ≤ 1 - KMin := by
        dsimp only [F]
        rw [abs_mul, abs_of_nonpos (sub_nonpos.2 hK_bd.2), neg_sub]
        calc (1 - plasmaK (P θ)) * |Real.sin (2 * φ θ)| ≤ (1 - KMin) * 1 :=
              mul_le_mul (by linarith only [hK_bd.1]) (Real.abs_sin_le_one _)
                (abs_nonneg _) (sub_nonneg.2 hK_le)
          _ = 1 - KMin := mul_one _
      exact (le_abs_self _).trans hF_abs
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hnpi_lt.le
      ((hF_cont.mono (Icc_subset_Icc_left hnpi_nn)).intervalIntegrable_of_Icc hnpi_lt.le)
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : θStar - n * Real.pi ≤ 1 / 20 := by linarith only [hθStar_mem.2]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hmul : (θStar - n * Real.pi) * (1 - KMin) ≤ (1 / 20) * (1 - KMin) :=
      mul_le_mul_of_nonneg_right hlen (sub_nonneg.2 hK_le)
    nlinarith only [hmono, hmul, hn2, sub_nonneg.2 hK_le]
  let Plin : ℝ → ℝ := fun θ ↦ P₀_pt * Real.cos θ - E₀_pt * Real.sin θ
  have hε_le1 : ε ≤ 1 :=
    hε_lt.le.trans (by rw [div_le_one (by linarith only [hM])]; linarith only [hM])
  have hPlin_abs : ∀ θ : ℝ, |Plin θ| ≤ Real.sqrt (3 * ε) := fun θ ↦ by
    have hcs : Plin θ ^ 2 ≤ (P₀_pt ^ 2 + E₀_pt ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      dsimp only [Plin]
      nlinarith only [sq_nonneg (P₀_pt * Real.sin θ + E₀_pt * Real.cos θ)]
    rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
    have h3 : P₀_pt ^ 2 + E₀_pt ^ 2 ≤ 3 * ε := by
      have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε_nn, hε_le1]
      linarith only [hPE_sq, hε2]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (hcs.trans h3)
  have hφ₀_diff : |φ₀ - 3 * Real.pi / 2| ≤ 2 / Real.sqrt M := by
    have h0 := (hrecon' 0 le_rfl).2
    have hu_eq : -M = r 0 * Real.sin φ₀ := by
      have h1 := h0.1; rw [hφ₀, hu0] at h1; dsimp [M]; linarith only [h1]
    have hv_eq : p₀ = r 0 * Real.cos φ₀ := by
      have h1 := h0.2; rw [hφ₀, hp₀] at h1; exact h1
    exact abs_prufer_phase_init_sub_three_pi_div_two_le hφ₀_mem (hrecon' 0 le_rfl).1
      (by linarith only [hM]) hu_eq hv_eq hp0_bd
  have hmain_pt : ∀ θ ∈ Icc (0 : ℝ) (n * Real.pi),
      F θ ≤ (3 / 2) * Plin θ ^ 2 * Real.sin (2 * θ) + (7 / 1000 : ℝ) * (1 - KMin) := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := hθ.1
    have hε_char := char_energy_bounds (P₀ := P₀_pt) (E₀ := E₀_pt) (θ := θ) hε_le1
    have hK_bd := hK θ hθ0
    have hid : F θ - (3 / 2) * Plin θ ^ 2 * Real.sin (2 * θ) =
        (1 - plasmaK (P θ)) * (-Real.sin (2 * φ θ) - Real.sin (2 * θ)) +
        ((1 - plasmaK (P θ)) - (3 / 2) * P θ ^ 2) * Real.sin (2 * θ) +
        ((3 / 2) * P θ ^ 2 - (3 / 2) * Plin θ ^ 2) * Real.sin (2 * θ) := by
      dsimp only [F]; ring
    have ht2 : |(1 - plasmaK (P θ)) * (-Real.sin (2 * φ θ) - Real.sin (2 * θ))| ≤
        (5 / 1000 : ℝ) * (1 - KMin) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hK_bd.2)]
      have hang := abs_neg_sin_two_prufer_sub_sin_two_le hK_pos hK hφ₀ hφ_deriv θ hθ0
      have hrt_gt : (1000 : ℝ) < Real.sqrt M :=
        (Real.lt_sqrt (by norm_num)).2 (by linarith only [hM])
      have h4rt : 2 * (2 / Real.sqrt M) < 4 / 1000 := by
        rw [show 2 * (2 / Real.sqrt M) = 4 / Real.sqrt M by ring]
        exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hrt_gt
      have h2θ : 2 * θ * (1 - KMin) ≤ 24 / M := by
        have h1 : 2 * θ * (1 - KMin) ≤ 2 * (n * Real.pi) * (1 - KMin) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.2 zero_le_two)
            (sub_nonneg.2 hK_le)
        have h2 : 2 * ((n : ℝ) * Real.pi) * (1 - KMin) ≤ 8 * ((n : ℝ) * (1 - KMin)) := by
          have hpi4 := Real.pi_le_four
          have hnn : 0 ≤ (n : ℝ) * (1 - KMin) :=
            mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hK_le)
          nlinarith only [hpi4, hnn]
        have h3 : 8 * ((n : ℝ) * (1 - KMin)) ≤ 8 * (3 / M) := by linarith only [hn1K]
        rw [show (24 : ℝ) / M = 8 * (3 / M) by ring]
        linarith only [h1, h2, h3]
      have h24M : 24 / M ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by linarith only [hM]) (by norm_num)]; linarith only [hM]
      have hang_bd : |-Real.sin (2 * φ θ) - Real.sin (2 * θ)| ≤ 5 / 1000 := by
        linarith only [hang, hφ₀_diff, h4rt, h2θ, h24M]
      calc (1 - plasmaK (P θ)) * |-Real.sin (2 * φ θ) - Real.sin (2 * θ)|
          ≤ (1 - KMin) * (5 / 1000) :=
            mul_le_mul (by linarith only [hK_bd.1]) hang_bd (abs_nonneg _) (sub_nonneg.2 hK_le)
        _ = (5 / 1000) * (1 - KMin) := by ring
    have hε_sq_bd : ε ^ 2 ≤ (1 / (2 * 10 ^ 6 : ℝ)) * (1 - KMin) := by
      have hε_M : ε ≤ 1 / 10 ^ 6 := hε_lt.le.trans (div_le_div_of_nonneg_left zero_le_one
        (by norm_num) hM.le)
      calc ε ^ 2 = ε * ε := sq ε
        _ ≤ (1 / 10 ^ 6) * ((1 / 2) * (1 - KMin)) :=
            mul_le_mul hε_M hε_le_half hε_nn (by norm_num)
        _ = (1 / (2 * 10 ^ 6 : ℝ)) * (1 - KMin) := by ring
    have ht3 : |((1 - plasmaK (P θ)) - (3 / 2) * P θ ^ 2) * Real.sin (2 * θ)| ≤
        (1 / 1000 : ℝ) * (1 - KMin) := by
      rw [abs_mul]
      have h1 := abs_one_sub_plasmaK_sub_three_halves_sq_le hε_char.2.1 hε_le1
      have h2 : |(1 - plasmaK (P θ)) - (3 / 2) * P θ ^ 2| * |Real.sin (2 * θ)| ≤
          29 * ε ^ 2 * 1 :=
        mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      linarith only [h2, hε_sq_bd, sub_nonneg.2 hK_le]
    have ht4 : |((3 / 2) * P θ ^ 2 - (3 / 2) * Plin θ ^ 2) * Real.sin (2 * θ)| ≤
        (1 / 1000 : ℝ) * (1 - KMin) := by
      have hdiff_eq : (3 / 2) * P θ ^ 2 - (3 / 2) * Plin θ ^ 2 =
          (3 / 2) * (P θ - Plin θ) * (P θ + Plin θ) := by ring
      have hw := abs_sub_linearized_charPPt_le (P₀ := P₀_pt) (E₀ := E₀_pt) hε_le1 θ hθ0
      have hsum : |P θ + Plin θ| ≤ 2 * Real.sqrt (3 * ε) :=
        (abs_add_le _ _).trans (by linarith only [hε_char.2.2.1, hPlin_abs θ])
      have hprod : |(3 / 2) * P θ ^ 2 - (3 / 2) * Plin θ ^ 2| ≤ 9 * θ * ε ^ 2 := by
        rw [hdiff_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        have h1 : (3 / 2 : ℝ) * |P θ - Plin θ| * |P θ + Plin θ| ≤
            (3 / 2) * (θ * (Real.sqrt 3 * ε * Real.sqrt ε)) * (2 * Real.sqrt (3 * ε)) := by
          gcongr
        have hid_sq : (3 / 2 : ℝ) * (θ * (Real.sqrt 3 * ε * Real.sqrt ε)) *
            (2 * Real.sqrt (3 * ε)) = 9 * θ * ε ^ 2 := by
          rw [Real.sqrt_mul (by norm_num)]
          calc (3 / 2 : ℝ) * (θ * (Real.sqrt 3 * ε * Real.sqrt ε)) *
                (2 * (Real.sqrt 3 * Real.sqrt ε))
              = 3 * θ * ε * Real.sqrt 3 ^ 2 * Real.sqrt ε ^ 2 := by ring
            _ = 3 * θ * ε * 3 * ε := by
                rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hε_nn]
            _ = 9 * θ * ε ^ 2 := by ring
        linarith only [h1, hid_sq]
      have hθ_bd : θ ≤ 4 * n := hθ.2.trans (by nlinarith only [Real.pi_le_four])
      have h9 : 9 * θ * ε ^ 2 ≤ 36 * ((n : ℝ) * ε) * ε := by
        have h1 : 9 * θ ≤ 36 * n := by linarith only [hθ_bd]
        calc 9 * θ * ε ^ 2 ≤ 36 * n * ε ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = 36 * ((n : ℝ) * ε) * ε := by ring
      have hnε : (n : ℝ) * ε ≤ 3 / (2 * M) := by
        have h1 : (n : ℝ) * ε ≤ (n : ℝ) * ((1 / 2) * (1 - KMin)) :=
          mul_le_mul_of_nonneg_left hε_le_half (Nat.cast_nonneg _)
        have h2 : (n : ℝ) * ((1 / 2) * (1 - KMin)) = 1 / 2 * ((n : ℝ) * (1 - KMin)) := by ring
        have h3 : (1 / 2 : ℝ) * (3 / M) = 3 / (2 * M) := by ring
        linarith only [h1, h2, h3, hn1K]
      have hnε_bd : (n : ℝ) * ε ≤ 3 / (2 * 10 ^ 6 : ℝ) :=
        hnε.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hM]))
      have h36 : 36 * ((n : ℝ) * ε) * ε ≤
          36 * (3 / (2 * 10 ^ 6 : ℝ)) * ((1 / 2) * (1 - KMin)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnε_bd (by norm_num)) hε_le_half hε_nn
          (by positivity)
      have habs_sin : |((3 / 2) * P θ ^ 2 - (3 / 2) * Plin θ ^ 2) * Real.sin (2 * θ)| ≤
          |(3 / 2) * P θ ^ 2 - (3 / 2) * Plin θ ^ 2| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      linarith only [habs_sin, hprod, h9, h36, sub_nonneg.2 hK_le]
    have hsum_err : F θ - (3 / 2) * Plin θ ^ 2 * Real.sin (2 * θ) ≤
        (7 / 1000 : ℝ) * (1 - KMin) := by
      rw [hid]
      linarith only [le_abs_self ((1 - plasmaK (P θ)) * (-Real.sin (2 * φ θ) - Real.sin (2 * θ))),
        le_abs_self (((1 - plasmaK (P θ)) - (3 / 2) * P θ ^ 2) * Real.sin (2 * θ)),
        le_abs_self (((3 / 2) * P θ ^ 2 - (3 / 2) * Plin θ ^ 2) * Real.sin (2 * θ)),
        ht2, ht3, ht4]
    linarith only [hsum_err]
  have hmain_int : ∫ θ in (0 : ℝ)..(n * Real.pi), F θ ≤
      (Real.pi / 4 + 29 / 1000 : ℝ) * n * (1 - KMin) := by
    let G : ℝ → ℝ :=
      fun θ ↦ (3 / 2) * Plin θ ^ 2 * Real.sin (2 * θ) + (7 / 1000 : ℝ) * (1 - KMin)
    have hG_cont : Continuous G := by
      have hPl_c : Continuous Plin :=
        (continuous_const.mul Real.continuous_cos).sub (continuous_const.mul Real.continuous_sin)
      exact ((continuous_const.mul (hPl_c.pow 2)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add continuous_const
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hnpi_nn
      ((hF_cont.mono (Icc_subset_Icc_right hnpi_lt.le)).intervalIntegrable_of_Icc hnpi_nn)
      (hG_cont.intervalIntegrable (μ := volume) _ _) hmain_pt
    have hG_eq : ∫ θ in (0 : ℝ)..(n * Real.pi), G θ =
        (3 / 2 : ℝ) * (-(1 / 2) * P₀_pt * E₀_pt * (n * Real.pi)) +
          (7 / 1000 : ℝ) * (1 - KMin) * (n * Real.pi) := by
      have hi1 : IntervalIntegrable (fun θ ↦ (3 / 2 : ℝ) * (Plin θ ^ 2 * Real.sin (2 * θ)))
          volume 0 (n * Real.pi) := by
        have hPl_c : Continuous Plin :=
          (continuous_const.mul Real.continuous_cos).sub (continuous_const.mul Real.continuous_sin)
        exact (continuous_const.mul ((hPl_c.pow 2).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      have heq_fn : G = fun θ ↦ (3 / 2 : ℝ) * (Plin θ ^ 2 * Real.sin (2 * θ)) +
          (7 / 1000 : ℝ) * (1 - KMin) := by ext θ; dsimp only [G]; ring
      rw [heq_fn, intervalIntegral.integral_add hi1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_P_lin_sq_mul_sin_two,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    have hterm1_bd : (3 / 2 : ℝ) * (-(1 / 2) * P₀_pt * E₀_pt * (n * Real.pi)) ≤
        (Real.pi / 4 + 1 / 1000 : ℝ) * n * (1 - KMin) := by
      have hPE_prod : -(1 / 2 : ℝ) * P₀_pt * E₀_pt ≤ (1 / 4) * (P₀_pt ^ 2 + E₀_pt ^ 2) := by
        nlinarith only [sq_nonneg (P₀_pt + E₀_pt)]
      have h1 : (3 / 2 : ℝ) * (-(1 / 2) * P₀_pt * E₀_pt * (n * Real.pi)) ≤
          ((1 / 4) * (3 * ε) + (3 / 8) * ε ^ 2) * (n * Real.pi) := by
        have hmul := mul_le_mul_of_nonneg_right hPE_prod hnpi_nn
        have h2 : (3 / 2 : ℝ) * ((1 / 4) * (P₀_pt ^ 2 + E₀_pt ^ 2) * (n * Real.pi)) ≤
            (3 / 2 : ℝ) * ((1 / 4) * (2 * ε + ε ^ 2) * (n * Real.pi)) := by
          gcongr
        have h3 : (3 / 2 : ℝ) * ((1 / 4) * (2 * ε + ε ^ 2) * (n * Real.pi)) =
            ((1 / 4) * (3 * ε) + (3 / 8) * ε ^ 2) * (n * Real.pi) := by ring
        linarith only [hmul, h2, h3]
      have h4M : 4 / M ≤ 4 / (10 ^ 6 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM.le
      have h3ε_bd : (1 / 4 : ℝ) * (3 * ε) ≤ (1 / 4 + 1 / 10 ^ 6) * (1 - KMin) := by
        have h1 : (1 + 4 / M) * (1 - KMin) ≤ (1 + 4 / (10 ^ 6 : ℝ)) * (1 - KMin) :=
          mul_le_mul_of_nonneg_right (by linarith only [h4M]) (sub_nonneg.2 hK_le)
        linarith only [h3ε_mul, h1]
      have hε_sq_bd : (3 / 8 : ℝ) * ε ^ 2 ≤ (1 / 10 ^ 6 : ℝ) * (1 - KMin) := by
        have hε_M : ε ≤ 1 / 10 ^ 6 := hε_lt.le.trans (div_le_div_of_nonneg_left zero_le_one
          (by norm_num) hM.le)
        calc (3 / 8 : ℝ) * ε ^ 2 = (3 / 8) * ε * ε := by ring
          _ ≤ (3 / 8) * (1 / 10 ^ 6) * ((1 / 2) * (1 - KMin)) := by gcongr
          _ ≤ (1 / 10 ^ 6 : ℝ) * (1 - KMin) := by
              nlinarith only [sub_nonneg.2 hK_le]
      have hcomb : ((1 / 4) * (3 * ε) + (3 / 8) * ε ^ 2) * (n * Real.pi) ≤
          (1 / 4 + 2 / 10 ^ 6 : ℝ) * (1 - KMin) * (n * Real.pi) :=
        mul_le_mul_of_nonneg_right (by linarith only [h3ε_bd, hε_sq_bd]) hnpi_nn
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hnn : 0 ≤ (n : ℝ) * (1 - KMin) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hK_le)
      nlinarith only [h1, hcomb, hpi4, hnn]
    have h7_bd :
        (7 / 1000 : ℝ) * (1 - KMin) * (n * Real.pi) ≤ (28 / 1000 : ℝ) * n * (1 - KMin) := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hnn : 0 ≤ (n : ℝ) * (1 - KMin) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hK_le)
      nlinarith only [hpi4, hnn]
    linarith only [hmono, hG_eq, hterm1_bd, h7_bd]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hnn : 0 ≤ (n : ℝ) * (1 - KMin) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hK_le)
  have hm_pos : 0 < m / (1 + M) ^ 2 := by positivity
  nlinarith only [hlog_lo, hlog_int, hF_split, htail_le, hmain_int, hpi_lt, hnn, hm_pos]

/-- In the large negative `e₀` regime (`-e₀ > 10^6`), `q θ > 0` holds uniformly on
`[0, n π + 1 / 20]` under the sufficient condition with margin `m > 0`. -/
theorem large_neg_e0_noncrossing {n : ℕ} (hn : 1 ≤ n)
    {P₀_pt E₀_pt p₀ e₀ m : ℝ} (hm : 0 < m) (hM : 10 ^ 6 < -e₀) {pBar eBar q : ℝ → ℝ}
    (h : IsExtLinCharSolOn (Ici 0) (charPPt P₀_pt E₀_pt) pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hcond : let KMin := 8 / (2 * Real.sqrt (1 + P₀_pt ^ 2) + E₀_pt ^ 2) ^ 3
      m ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2) :
    ∀ θ ∈ Icc (0 : ℝ) (n * Real.pi + 1 / 20), 0 < q θ := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa only [Nat.cast_one, one_mul] using
      large_neg_e0_noncrossing_n_one hm hM h hq₀ hp₀ he₀ hcond
  · exact large_neg_e0_noncrossing_n_ge_two hn2 hm hM h hq₀ hp₀ he₀ hcond

/-! ### Global Uniform Time Bound Beyond `n π` -/

/-- **Global Uniform Time Bound (Uniform Margin Form)**: if `1 ≤ n`, `P₀, E₀ ∈ C¹(ℝ)`, and
`sufficientConditionExpr n P₀ E₀ ρ ≥ m > 0` for all `ρ : ℝ`, then there exists `tStar > n π`
such that `charQ P₀ E₀ θ ρ₀ > 0` for all `ρ₀ : ℝ` and `θ ∈ [0, tStar]`. -/
theorem exists_uniform_time_charQ_pos_of_ge {n : ℕ} (hn : 1 ≤ n) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {m : ℝ} (hm : 0 < m)
    (hcond : ∀ ρ : ℝ, m ≤ sufficientConditionExpr n P₀ E₀ ρ) :
    ∃ tStar > (n : ℝ) * Real.pi, ∀ ρ₀ θ : ℝ, θ ∈ Icc 0 tStar → 0 < charQ P₀ E₀ θ ρ₀ := by
  set M₀ : ℝ := 10 ^ 6
  have hM₀ : 0 < M₀ := by norm_num
  have hbd := pos_uniform_time_bonus_of_sufficientCondition_ge hn hm hM₀
  set δ₁ : ℝ := m / (12 * 5 ^ n * (1 + M₀) ^ 2)
  have hδ₁ : 0 < δ₁ := hbd.1
  set δ : ℝ := min δ₁ (1 / 20)
  have hδ_pos : 0 < δ := lt_min hδ₁ (by norm_num)
  refine ⟨n * Real.pi + δ, by linarith only [hδ_pos], fun ρ₀ θ hθ ↦ ?_⟩
  have hlin0 := isExtLinCharSolOn_charDeriv hP₀ hE₀ ρ₀
  rw [isExtLinCharSolOn_iff] at hlin0
  have hlin : IsExtLinCharSolOn (Ici 0) (charPPt (P₀ ρ₀) (E₀ ρ₀))
      (fun s ↦ charPBar P₀ E₀ s ρ₀) (fun s ↦ charEBar P₀ E₀ s ρ₀)
      (fun s ↦ charQ P₀ E₀ s ρ₀) := by
    rw [isExtLinCharSolOn_iff]
    intro s _
    obtain ⟨dP, dE, dQ⟩ := hlin0 s (mem_univ s)
    rw [charP_apply] at dE dQ
    exact ⟨dP.mono (subset_univ _), dE.mono (subset_univ _), dQ.mono (subset_univ _)⟩
  have hK : ∀ s ≥ 0, plasmaKMin P₀ E₀ ρ₀ ≤ plasmaK (charPPt (P₀ ρ₀) (E₀ ρ₀) s) ∧
      plasmaK (charPPt (P₀ ρ₀) (E₀ ρ₀) s) ≤ 1 := fun s _ ↦
    ⟨by simpa only [charP_apply] using plasmaKMin_le_plasmaK_charP P₀ E₀ s ρ₀, plasmaK_le_one _⟩
  have hcondρ := hcond ρ₀
  rw [sufficientConditionExpr_apply] at hcondρ
  by_cases he_bd : |deriv E₀ ρ₀| ≤ M₀
  · have hpos := (hbd.2 (plasmaKMin_pos P₀ E₀ ρ₀) (plasmaKMin_le_one P₀ E₀ ρ₀) he_bd hK hlin
      (charQ_zero P₀ E₀ ρ₀) (charPBar_zero P₀ E₀ ρ₀) (charEBar_zero P₀ E₀ ρ₀) hcondρ).2
    exact hpos θ ⟨hθ.1, hθ.2.trans (add_le_add_right (min_le_left _ _) _)⟩
  · have he_gt : M₀ < |deriv E₀ ρ₀| := not_le.1 he_bd
    have he1 : deriv E₀ ρ₀ < 1 :=
      (initial_cond_bounds (n := n) (plasmaKMin_pos P₀ E₀ ρ₀) (plasmaKMin_le_one P₀ E₀ ρ₀)
        hm hcondρ).2.1
    have hneg : M₀ < -deriv E₀ ρ₀ := by
      rcases le_or_gt (deriv E₀ ρ₀) 0 with hle | hgt
      · rwa [abs_of_nonpos hle] at he_gt
      · rw [abs_of_pos hgt] at he_gt
        exfalso; linarith only [he_gt, he1]
    have hcond' : let KMin := 8 / (2 * Real.sqrt (1 + P₀ ρ₀ ^ 2) + E₀ ρ₀ ^ 2) ^ 3
        m ≤ KMin ^ (n - 1) * (1 - deriv E₀ ρ₀) ^ 2 - (deriv E₀ ρ₀) ^ 2 / KMin -
          (deriv P₀ ρ₀) ^ 2 := by
      simpa only [plasmaKMin_apply, plasmaC_apply] using hcondρ
    exact large_neg_e0_noncrossing hn hm hneg hlin (charQ_zero P₀ E₀ ρ₀)
      (charPBar_zero P₀ E₀ ρ₀) (charEBar_zero P₀ E₀ ρ₀) hcond'
      θ ⟨hθ.1, hθ.2.trans (add_le_add_right (min_le_right _ _) _)⟩

/-- **Global Uniform Time Bound (Theorem 1 Uniform Infimum Form)**: if `1 ≤ n`, `P₀, E₀ ∈ C¹(ℝ)`,
and `0 < sInf (Set.range (sufficientConditionExpr n P₀ E₀))`, then there exists `tStar > n π`
such that `charQ P₀ E₀ θ ρ₀ > 0` for all `ρ₀ : ℝ` and `θ ∈ [0, tStar]`. -/
theorem exists_uniform_time_charQ_pos {n : ℕ} (hn : 1 ≤ n) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    (hinf : 0 < sInf (Set.range (sufficientConditionExpr n P₀ E₀))) :
    ∃ tStar > (n : ℝ) * Real.pi, ∀ ρ₀ θ : ℝ, θ ∈ Icc 0 tStar → 0 < charQ P₀ E₀ θ ρ₀ := by
  have hbdd : BddBelow (Set.range (sufficientConditionExpr n P₀ E₀)) := by
    by_contra hnb
    rw [Real.sInf_of_not_bddBelow hnb] at hinf
    exact lt_irrefl 0 hinf
  exact exists_uniform_time_charQ_pos_of_ge hn hP₀ hE₀ hinf
    (fun ρ ↦ csInf_le hbdd (Set.mem_range_self ρ))

end

end

end Papers.arxiv_2510_16613
