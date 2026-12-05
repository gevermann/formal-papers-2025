module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.ExcisedDomains

/-!
# Excised Boundary Integrability, Continuity, and Uniform Norm Bounds

This module proves circle integrability, continuity on `sphere 0 1 \ cornerSet X`, and uniform
supremum bounds on `excisedContourCompact X (δ / 2)` for `cauchyBoundaryPV Ω` when `Ω` is
dominated by a unit kernel `Ω_unit`, together with Dini modulus integral helpers used in the
equicontinuity estimate supporting **Remark 2** (`main.tex:1799`) of `arXiv:2504.17351v1`.

## Main declarations

* `integral_modulus_div_sq_mono_left_excised`, `integral_modulus_div_split_excised`,
  `diff_div_sub_of_denom_excised`: modulus integral and corner-region denominator helpers.
* `cauchyBoundaryPV_excised_integrable_and_continuous`: circle integrability and boundary continuity
  of `cauchyBoundaryPV Ω` on `sphere 0 1 \ cornerSet X`.
* `cauchyBoundaryPV_excised_norm_bound`: uniform bound `‖cauchyBoundaryPV Ω T‖ ≤ M * K` on
  `excisedContourCompact X (δ / 2)`.

## Source correspondence

Supports Remark 2 (`main.tex:1799`) of `main.tex`
(`arXiv:2504.17351v1`), applying Lemma 2 (`BoDiffBikhIntCorPs`) and circle comparison bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real BoundedContinuousFunction

/-! ### Section 1: Modulus Integral Helpers and Boundary Continuity -/

section NormBounds

private lemma intervalIntegrable_modulus_div_sq_excised {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    {M a b : ℝ} (hω_bdd : ∀ η > 0, ω η ≤ M) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun η ↦ ω η / η ^ 2) volume a b := by
  have hmono : Monotone fun η ↦ if 0 < η then ω η else 0 := fun x y hxy ↦ by
    by_cases hx : 0 < x <;> by_cases hy : 0 < y
    · simp [hx, hy, hω_mono hx hy hxy]
    · exact absurd (hx.trans_le hxy) hy
    · simp [hx, hy, (hω_pos y hy).le]
    · simp [hx, hy]
  have hcont : IntervalIntegrable (fun η : ℝ ↦ M / η ^ 2) volume a b :=
    (continuousOn_const.div (continuousOn_id.pow 2) fun η hη ↦ by
      rw [uIcc_of_le hab] at hη; exact pow_ne_zero 2 (ha.trans_le hη.1).ne').intervalIntegrable
  have hae : ∀ᵐ η ∂volume.restrict (Ι a b),
      ‖(if 0 < η then ω η else 0) / η ^ 2‖ ≤ M / η ^ 2 := by
    rw [uIoc_of_le hab, ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun η hη ↦ ?_
    have hη0 : 0 < η := ha.trans hη.1
    rw [Real.norm_of_nonneg (div_nonneg (by simp [hη0, (hω_pos η hη0).le]) (sq_nonneg η))]
    simpa [hη0] using div_le_div_of_nonneg_right (hω_bdd η hη0) (sq_nonneg η)
  refine (hcont.mono_fun' (hmono.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
    hae).congr fun η hη ↦ by rw [uIoc_of_le hab] at hη; simp [ha.trans hη.1]

lemma integral_modulus_div_sq_mono_left_excised {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    {M a b c : ℝ} (hω_bdd : ∀ η > 0, ω η ≤ M) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ η in b..c, ω η / η ^ 2 ≤ ∫ η in a..c, ω η / η ^ 2 := by
  have h1 := intervalIntegrable_modulus_div_sq_excised hω_pos hω_mono hω_bdd ha hab
  have h2 := intervalIntegrable_modulus_div_sq_excised hω_pos hω_mono hω_bdd (ha.trans_le hab) hbc
  have hnn : 0 ≤ ∫ η in a..b, ω η / η ^ 2 := intervalIntegral.integral_nonneg hab fun η hη ↦
    div_nonneg (hω_pos η (ha.trans_le hη.1)).le (sq_nonneg η)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; linarith

lemma integral_modulus_div_split_excised {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    {M ε : ℝ} (hω_bdd : ∀ η > 0, ω η ≤ M)
    (hω_int : IntervalIntegrable (fun η ↦ ω η / η) volume 0 2)
    (hε_pos : 0 < ε) (h3ε_le : 3 * ε ≤ 2) :
    ∫ η in (0 : ℝ)..(3 * ε), ω η / η ≤
      3 * ((∫ η in (0 : ℝ)..ε, ω η / η) + ε * ∫ η in ε..2, ω η / η ^ 2) := by
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 2 →
      IntervalIntegrable (fun η ↦ ω η / η) volume a b := fun ha hab hb ↦ hω_int.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]; exact Icc_subset_Icc ha hb)
  have hsq1 := intervalIntegrable_modulus_div_sq_excised hω_pos hω_mono hω_bdd hε_pos
    (by linarith : ε ≤ 3 * ε)
  have hsq2 :=
    intervalIntegrable_modulus_div_sq_excised hω_pos hω_mono hω_bdd (by positivity) h3ε_le
  have hle1 : ∫ η in ε..(3 * ε), ω η / η ≤ (3 * ε) * ∫ η in ε..(3 * ε), ω η / η ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) (hsub hε_pos.le (by linarith) h3ε_le)
      (hsq1.const_mul (3 * ε)) fun η hη ↦ ?_
    have hη_pos : 0 < η := hε_pos.trans_le hη.1
    calc ω η / η = η * (ω η / η ^ 2) := by field_simp [hη_pos.ne']
      _ ≤ (3 * ε) * (ω η / η ^ 2) :=
          mul_le_mul_of_nonneg_right hη.2 (div_nonneg (hω_pos η hη_pos).le (sq_nonneg η))
  have hle2 : ∫ η in ε..(3 * ε), ω η / η ^ 2 ≤ ∫ η in ε..2, ω η / η ^ 2 := by
    have hnn : 0 ≤ ∫ η in (3 * ε)..2, ω η / η ^ 2 := intervalIntegral.integral_nonneg h3ε_le
      fun η hη ↦ div_nonneg (hω_pos η (by linarith [hη.1])).le (sq_nonneg η)
    rw [← intervalIntegral.integral_add_adjacent_intervals hsq1 hsq2]; linarith
  have hnn0 : 0 ≤ ∫ η in (0 : ℝ)..ε, ω η / η :=
    intervalIntegral.integral_nonneg hε_pos.le fun η hη ↦ by
      by_cases h0 : η = 0
      · simp [h0]
      · exact div_nonneg (hω_pos η (lt_of_le_of_ne hη.1 (Ne.symm h0))).le hη.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hε_pos.le (by linarith))
    (hsub hε_pos.le (by linarith) h3ε_le)]; nlinarith

lemma diff_div_sub_of_denom_excised {c β β₀ rZ₀ D RS RZ₀ ω₂S ω₂Z₀ ω₁S ω₁Z₀ : ℝ}
    {ΩSZ ΩSZ₀ S Z Z₀ : ℂ}
    (hc : 0 ≤ c) (hβ₀ : 0 ≤ β₀) (hrZ₀ : 0 < rZ₀) (hrZ₀_le : rZ₀ ≤ RZ₀)
    (hRS : 0 < RS) (hD : 0 < D) (hD_le : D ≤ ‖S - Z‖ * ‖S - Z₀‖)
    (hS_ne_Z : S ≠ Z) (hS_ne_Z₀ : S ≠ Z₀)
    (hd_diff : ‖ΩSZ - ΩSZ₀‖ ≤ (c / (RS ^ β * RZ₀ ^ β₀)) * min (ω₂S / ω₂Z₀) 1 *
      (‖Z - Z₀‖ / ‖S - Z₀‖))
    (hb_bdry : ‖ΩSZ₀‖ ≤ (c / RS ^ β) * min (ω₁S / ω₁Z₀) 1) :
    ‖ΩSZ / (S - Z) - ΩSZ₀ / (S - Z₀)‖ ≤
      (c / (rZ₀ ^ β₀ * D) + c / D) * ‖Z - Z₀‖ * RS ^ (-β) := by
  have hd1 := hd_diff.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (div_nonneg hc (mul_nonneg (Real.rpow_nonneg hRS.le _) (Real.rpow_nonneg (hrZ₀.trans_le
      hrZ₀_le).le _))) (min_le_right _ _)) (div_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hj1 : ‖(ΩSZ - ΩSZ₀) / (S - Z)‖ ≤ (c / (rZ₀ ^ β₀ * D)) * ‖Z - Z₀‖ * RS ^ (-β) := by
    rw [norm_div]
    calc ‖ΩSZ - ΩSZ₀‖ / ‖S - Z‖
        ≤ ((c / (RS ^ β * RZ₀ ^ β₀)) * (‖Z - Z₀‖ / ‖S - Z₀‖)) / ‖S - Z‖ :=
          div_le_div_of_nonneg_right hd1 (norm_nonneg _)
      _ = (c * ‖Z - Z₀‖ * RS ^ (-β)) / (RZ₀ ^ β₀ * (‖S - Z‖ * ‖S - Z₀‖)) := by
          rw [Real.rpow_neg hRS.le]; ring
      _ ≤ (c * ‖Z - Z₀‖ * RS ^ (-β)) / (rZ₀ ^ β₀ * D) := div_le_div_of_nonneg_left (by positivity)
          (mul_pos (Real.rpow_pos_of_pos hrZ₀ β₀) hD) (mul_le_mul (Real.rpow_le_rpow hrZ₀.le
          hrZ₀_le hβ₀) hD_le hD.le (Real.rpow_nonneg (hrZ₀.trans_le hrZ₀_le).le _))
      _ = _ := by ring
  have hb1 : ‖ΩSZ₀‖ ≤ c * RS ^ (-β) := by
    simpa [Real.rpow_neg hRS.le, div_eq_mul_inv] using hb_bdry.trans
      (mul_le_of_le_one_right (div_nonneg hc (Real.rpow_nonneg hRS.le _)) (min_le_right _ _))
  have hj2 : ‖ΩSZ₀ * ((Z - Z₀) / ((S - Z) * (S - Z₀)))‖ ≤ (c / D) * ‖Z - Z₀‖ * RS ^ (-β) := by
    rw [norm_mul, norm_div, norm_mul]
    exact (mul_le_mul hb1 (div_le_div_of_nonneg_left (norm_nonneg _) hD hD_le)
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [show ΩSZ / (S - Z) - ΩSZ₀ / (S - Z₀) =
    (ΩSZ - ΩSZ₀) / (S - Z) + ΩSZ₀ * ((Z - Z₀) / ((S - Z) * (S - Z₀))) by
      field_simp [sub_ne_zero.2 hS_ne_Z, sub_ne_zero.2 hS_ne_Z₀]; ring]
  exact ((norm_add_le _ _).trans (add_le_add hj1 hj2)).trans_eq (by ring)

theorem cauchyBoundaryPV_excised_integrable_and_continuous {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {r₀ β₀ C_unit K : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hr₀_pos : 0 < r₀) (hβ₀_nn : 0 ≤ β₀) (hβ₀_lt : β₀ < 1) (hK_nn : 0 ≤ K)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (Ω_unit Ω : ℂ → ℂ → ℂ)
    (hΩ_meas : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) T) volume)
    (hΩ_pt : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
      ‖Ω S T‖ ≤ K * ‖Ω_unit S T‖)
    (hΩ_diff : ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖T - T₀‖ ≤ ‖S - T₀‖ → S ≠ T₀ →
      ‖Ω S T - Ω S T₀‖ ≤ K * ‖Ω_unit S T - Ω_unit S T₀‖)
    (h_unit_pt : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      S ≠ T → ‖Ω_unit S T‖ ≤ (C_unit / (mathcalR X S) ^ β₀) *
        min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
          cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1)
    (h_unit_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
      ‖Ω_unit S T - Ω_unit S Z₀‖ ≤
        (C_unit / ((mathcalR X S) ^ β₀ * (mathcalR X Z₀) ^ β₀)) *
          min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
            cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
          (‖T - Z₀‖ / ‖S - Z₀‖)) :
    (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ Ω S T / (S - T)) 0 1) ∧
    ContinuousOn (cauchyBoundaryPV Ω) (sphere (0 : ℂ) 1 \ cornerSet X) := by
  let ω₁₀ : ℝ → ℝ := fun η ↦ if 0 < η then ω₁ η else 0
  let ω₁'₀ : ℝ → ℝ := fun η ↦ if 0 < η then ω₁' η else 0
  have hω₁₀_pos : ∀ η > 0, 0 < ω₁₀ η := fun η hη ↦ by simp [ω₁₀, hη, hω₁_pos η hη]
  have hω₁₀_mono : MonotoneOn ω₁₀ (Ioi 0) := fun x hx y hy hxy ↦ by
    simp [ω₁₀, hx.out, hy.out, hω₁_mono hx hy hxy]
  have hω₁₀_bdd : BddAbove (ω₁₀ '' Ioi 0) := by
    obtain ⟨M₁, hM₁⟩ := hω₁_bdd
    exact ⟨M₁, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ by simp [ω₁₀, hη.out, hM₁ ⟨η, hη, rfl⟩]⟩
  have hω₁₀_int : IntervalIntegrable (fun η ↦ ω₁₀ η / η) volume 0 2 :=
    hω₁_int.congr fun η hη ↦ by rw [uIoc_of_le zero_le_two] at hη; simp [ω₁₀, hη.1]
  have hω₁'₀_pos : ∀ η > 0, 0 < ω₁'₀ η := fun η hη ↦ by simp [ω₁'₀, hη, hω₁'_pos η hη]
  have hω₁'₀_mono : MonotoneOn ω₁'₀ (Ioi 0) := fun x hx y hy hxy ↦ by
    simp [ω₁'₀, hx.out, hy.out, hω₁'_mono hx hy hxy]
  have hω₁'₀_bdd : BddAbove (ω₁'₀ '' Ioi 0) := by
    obtain ⟨M₂, hM₂⟩ := hω₁'_bdd
    exact ⟨M₂, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ by simp [ω₁'₀, hη.out, hM₂ ⟨η, hη, rfl⟩]⟩
  have hω₁'₀_int : IntervalIntegrable (fun η ↦ ω₁'₀ η / η) volume 0 2 :=
    hω₁'_int.congr fun η hη ↦ by rw [uIoc_of_le zero_le_two] at hη; simp [ω₁'₀, hη.1]
  have h_cm_ub_trunc : ∀ (Z : ℂ) {η : ℝ}, 0 < η →
      cornerModulus X r₀ ω₁₀ ω₁'₀ Z η = cornerModulus X r₀ ω₁ ω₁' Z η := fun Z {η} hη ↦ by
    simp [cornerModulus_apply, ω₁₀, ω₁'₀, hη]
  have h_cm₀_pos : ∀ (Z : ℂ) {η : ℝ}, 0 < η →
      0 < cornerModulus X r₀ ω₁₀ ω₁'₀ Z η := fun Z {η} hη ↦ by
    rw [cornerModulus_apply]
    split_ifs
    · exact hω₁'₀_pos η hη
    · exact add_pos (hω₁₀_pos η hη) (hω₁'₀_pos η hη)
  have h_cm₀_mono : ∀ (Z : ℂ), MonotoneOn (cornerModulus X r₀ ω₁₀ ω₁'₀ Z) (Ioi 0) :=
    fun Z a ha b hb hab ↦ by
      rw [cornerModulus_apply, cornerModulus_apply]
      split_ifs
      · exact hω₁'₀_mono ha hb hab
      · exact add_le_add (hω₁₀_mono ha hb hab) (hω₁'₀_mono ha hb hab)
  have h_cm₀_int : ∀ (Z : ℂ),
      IntervalIntegrable (fun η ↦ cornerModulus X r₀ ω₁₀ ω₁'₀ Z η / η) volume 0 2 := fun Z ↦ by
    by_cases hZ : mathcalR X Z ≤ r₀ / 2
    · exact hω₁'₀_int.congr fun η _ ↦ by rw [cornerModulus_of_le X r₀ ω₁₀ ω₁'₀ hZ η]
    · exact (hω₁₀_int.add hω₁'₀_int).congr fun η _ ↦ by
        rw [cornerModulus_of_gt X r₀ ω₁₀ ω₁'₀ (lt_of_not_ge hZ) η, add_div]
  have hzd_ci : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ zeroDiag Ω S T / (S - T)) 0 1 := fun T hT ↦ by
    have hbd : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ‖zeroDiag Ω S T‖ ≤ (K * C_unit / (mathcalR X S) ^ β₀) *
          min (cornerModulus X r₀ ω₁₀ ω₁'₀ T ‖S - T‖ /
            cornerModulus X r₀ ω₁₀ ω₁'₀ T (mathcalR X T / 2)) 1 := by
      intro S hS
      by_cases hST : S = T
      · subst hST
        have h0 : cornerModulus X r₀ ω₁₀ ω₁'₀ S ‖S - S‖ = 0 := by
          rw [sub_self, norm_zero, cornerModulus_apply]; simp [ω₁₀, ω₁'₀]
        rw [zeroDiag_self, norm_zero, h0, zero_div, min_eq_left zero_le_one, mul_zero]
      · have hST_pos : 0 < ‖S - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hST)
        have hRT2_pos : 0 < mathcalR X T / 2 := half_pos ((mathcalR_pos_iff hm T).mpr hT.2)
        rw [zeroDiag_of_ne Ω hST, h_cm_ub_trunc T hST_pos, h_cm_ub_trunc T hRT2_pos]
        exact (hΩ_pt S hS T hT hST).trans
          ((mul_le_mul_of_nonneg_left (h_unit_pt S hS T hT hST) hK_nn).trans_eq (by ring))
    exact (circleIntegrable_div_sub_of_mem_sphere hm hX hT
      (aestronglyMeasurable_zeroDiag_circleMap (hΩ_meas T hT)) hβ₀_nn hβ₀_lt
      (fun η hη ↦ h_cm₀_pos T hη) (fun a ha b hb hab ↦ h_cm₀_mono T ha hb hab)
      (h_cm₀_int T) hbd).1
  have h_ci_all : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ Ω S T / (S - T)) 0 1 := fun T hT ↦
    (hzd_ci T hT).congr fun θ _ ↦ zeroDiag_div_sub Ω (circleMap 0 1 θ) T
  have hcont : ContinuousOn (cauchyBoundaryPV Ω) (sphere (0 : ℂ) 1 \ cornerSet X) := by
    have hcont_raw : ContinuousOn
        (fun T ↦ ∮ S in C(0, 1), zeroDiag Ω S T / (S - T)) (sphere (0 : ℂ) 1 \ cornerSet X) := by
      refine continuousOn_circleIntegral_sdiff_cornerSet_piecewise (c := K * C_unit) hm hX hX_inj
        (fun T hT ↦ aestronglyMeasurable_zeroDiag_circleMap (hΩ_meas T hT)) hr₀_pos
        hβ₀_nn hβ₀_lt hβ₀_nn hω₁₀_pos hω₁₀_mono hω₁₀_bdd hω₁₀_int hω₁'₀_pos hω₁'₀_mono
        hω₁'₀_bdd hω₁'₀_int
        (fun Z hZ ↦ funext fun η ↦ cornerModulus_of_le X r₀ ω₁₀ ω₁'₀ hZ η)
        (fun Z hZ ↦ funext fun η ↦ cornerModulus_of_gt X r₀ ω₁₀ ω₁'₀ hZ η) ?_ ?_
      · intro S hS T hT
        by_cases hST : S = T
        · subst hST
          have h0 : cornerModulus X r₀ ω₁₀ ω₁'₀ S ‖S - S‖ = 0 := by
            rw [sub_self, norm_zero, cornerModulus_apply]; simp [ω₁₀, ω₁'₀]
          rw [zeroDiag_self, norm_zero, h0, zero_div, min_eq_left zero_le_one, mul_zero]
        · have hST_pos : 0 < ‖S - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hST)
          have hRT2_pos : 0 < mathcalR X T / 2 := half_pos ((mathcalR_pos_iff hm T).mpr hT.2)
          rw [zeroDiag_of_ne Ω hST, h_cm_ub_trunc T hST_pos, h_cm_ub_trunc T hRT2_pos]
          exact (hΩ_pt S hS T hT hST).trans
            ((mul_le_mul_of_nonneg_left (h_unit_pt S hS T hT hST) hK_nn).trans_eq (by ring))
      · intro T₀ hT₀ T hT S hS h2
        by_cases hST₀ : S = T₀
        · have hTT₀ : T = T₀ := by
            rw [hST₀, sub_self, norm_zero] at h2
            exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (T - T₀)]))
          subst hST₀; subst hTT₀; simp
        · have hST : S ≠ T := sub_ne_zero.mp (norm_pos_iff.mp (by
            have htri := norm_add_le (S - T) (T - T₀)
            rw [show (S - T) + (T - T₀) = S - T₀ by ring] at htri
            have hpos : 0 < ‖S - T₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hST₀)
            linarith))
          have hST₀_pos : 0 < ‖S - T₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hST₀)
          have hRT₀2_pos : 0 < mathcalR X T₀ / 2 := half_pos ((mathcalR_pos_iff hm T₀).mpr hT₀.2)
          rw [zeroDiag_of_ne Ω hST, zeroDiag_of_ne Ω hST₀,
            h_cm_ub_trunc T₀ hST₀_pos, h_cm_ub_trunc T₀ hRT₀2_pos]
          exact (hΩ_diff T₀ hT₀ T ⟨hT.1.1, hT.2⟩ S hS h2 hST₀).trans
            ((mul_le_mul_of_nonneg_left (h_unit_diff T₀ hT₀ T ⟨hT.1.1, hT.2⟩ S hS h2 hST₀)
              hK_nn).trans_eq (by ring))
    have hcont_plain : ContinuousOn (fun T ↦ ∮ S in C(0, 1), Ω S T / (S - T))
        (sphere (0 : ℂ) 1 \ cornerSet X) :=
      hcont_raw.congr fun T _ ↦ (circleIntegral.integral_congr zero_le_one fun S _ ↦
        zeroDiag_div_sub Ω S T).symm
    have hsm : ContinuousOn
        (fun T ↦ (2 * π * Complex.I)⁻¹ • ∮ S in C(0, 1), Ω S T / (S - T))
        (sphere (0 : ℂ) 1 \ cornerSet X) :=
      (continuousOn_const (c := (2 * π * Complex.I)⁻¹)).smul hcont_plain
    refine hsm.congr fun T hT ↦ ?_
    rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h_ci_all T hT),
      cauchyCircleIntegral_apply]
  exact ⟨h_ci_all, hcont⟩

theorem cauchyBoundaryPV_excised_norm_bound {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    {r₀ δ β₀ C_unit : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hr₀_pos : 0 < r₀) (hδ_pos : 0 < δ) (hδ_lt : δ < mathcalR0 X / 4)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_lt : β₀ < 1) (hC_nn : 0 ≤ C_unit)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (Ω_unit : ℂ → ℂ → ℂ)
    (h_unit_pt : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      S ≠ T → ‖Ω_unit S T‖ ≤ (C_unit / (mathcalR X S) ^ β₀) *
        min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
          cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1) :
    let ω_sum : ℝ → ℝ := fun η ↦ if 0 < η then ω₁ η + ω₁' η else 0
    let r₁ : ℝ := min (δ / 4) (r₀ / 4)
    let I_sum : ℝ := ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π), ‖circleMap 0 1 θ - X j‖ ^ (-β₀)
    let I_dini : ℝ := 4 * ∫ η in (0 : ℝ)..r₁, ω_sum η / η
    let A_unif : ℝ := C_unit / ((δ / 4) ^ β₀ * ω₁' r₁)
    let M : ℝ := (2 * π)⁻¹ * (A_unif * I_dini + (C_unit / r₁) * I_sum)
    0 ≤ M ∧ ∀ (Ω : ℂ → ℂ → ℂ) (K : ℝ), 0 ≤ K →
      (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        CircleIntegrable (fun S ↦ Ω S T / (S - T)) 0 1) →
      (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
        ‖Ω S T‖ ≤ K * ‖Ω_unit S T‖) →
      ∀ T ∈ excisedContourCompact X (δ / 2), ‖cauchyBoundaryPV Ω T‖ ≤ M * K := by
  intro ω_sum r₁ I_sum I_dini A_unif M
  have hω_sum_pos : ∀ η > 0, 0 < ω_sum η := fun η hη ↦ by
    simp only [ω_sum, hη, ↓reduceIte]; exact add_pos (hω₁_pos η hη) (hω₁'_pos η hη)
  have hω_sum_mono : MonotoneOn ω_sum (Ioi 0) := fun x hx y hy hxy ↦ by
    simp only [ω_sum, hx.out, hy.out, ↓reduceIte]
    exact add_le_add (hω₁_mono hx hy hxy) (hω₁'_mono hx hy hxy)
  have hω_sum_int : IntervalIntegrable (fun η ↦ ω_sum η / η) volume 0 2 :=
    (hω₁_int.add hω₁'_int).congr fun η hη ↦ by
      rw [uIoc_of_le zero_le_two] at hη
      simp only [ω_sum, hη.1, ↓reduceIte]; ring
  have h_sum_ci := circleIntegrable_sum_rpow_neg hX hβ₀_nn hβ₀_lt
  have hI_sum_nn : 0 ≤ I_sum := by
    have heq : I_sum = ∫ θ in (0 : ℝ)..(2 * π), ∑ j : Fin m, ‖circleMap 0 1 θ - X j‖ ^ (-β₀) :=
      h_sum_ci.2.symm
    rw [heq]
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hδ4_lt_half : δ / 4 < 1 / 2 := by linarith [mathcalR0_le_two hX, hδ_lt]
  have hr₁_le1 : r₁ ≤ 1 := ((min_le_left _ _).trans hδ4_lt_half.le).trans (by norm_num)
  have hω₁'_r1_pos : 0 < ω₁' r₁ := hω₁'_pos r₁ hr₁_pos
  have h_int_sum_0_r1 : IntervalIntegrable (fun η ↦ ω_sum η / η) volume 0 r₁ :=
    hω_sum_int.mono_set (by
      rw [uIcc_of_le hr₁_pos.le, uIcc_of_le zero_le_two]
      exact Icc_subset_Icc le_rfl (by linarith))
  have hI_dini_nn : 0 ≤ I_dini := mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg hr₁_pos.le fun η hη ↦ by
      by_cases h0 : η = 0
      · simp [h0]
      · exact div_nonneg (hω_sum_pos η (lt_of_le_of_ne hη.1 (Ne.symm h0))).le hη.1)
  have hM_nn : 0 ≤ M := by have := Real.pi_pos; positivity
  refine ⟨hM_nn, fun Ω K hK_nn h_ci_all hΩ_pt T hT ↦ ?_⟩
  have hT_mem : T ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
    excisedContourCompact_subset_sdiff_cornerSet (half_pos hδ_pos) hT
  have hRT_ge : δ / 2 ≤ mathcalR X T := excised_le_mathcalR_of_mem hm hT
  have hcmT := excised_cm_lb (r₀ := r₀) hr₁_pos hω₁_pos hω₁'_mono (min_le_left _ _) hRT_ge
  have hciT := h_ci_all T hT_mem
  have hb1 := mul_circleInt_le (by positivity : 0 ≤ K * A_unif)
    (integral_indicator_closedDiskAt_modulus_div_norm_le_exact hω_sum_pos hω_sum_mono
      hT_mem.1 (R := r₁) hr₁_pos hr₁_le1 h_int_sum_0_r1)
  have hb2 := mul_circleInt_le (by positivity : 0 ≤ K * (C_unit / r₁)) ⟨h_sum_ci.1, h_sum_ci.2.le⟩
  have hG := circleInt_pair hb1 hb2
  have hfin : (insert T (cornerSet X)).Finite := by
    rw [cornerSet_def]; exact (Set.finite_range X).insert T
  have hint_ae : ∀ᵐ θ ∂volume,
      ‖Ω (circleMap 0 1 θ) T / (circleMap 0 1 θ - T)‖ ≤
        (K * A_unif * (if ‖circleMap 0 1 θ - T‖ ≤ r₁ then
          ω_sum ‖circleMap 0 1 θ - T‖ / ‖circleMap 0 1 θ - T‖ else 0) +
        K * (C_unit / r₁) * ∑ j : Fin m, ‖circleMap 0 1 θ - X j‖ ^ (-β₀)) := by
    filter_upwards [ae_circleMap_notMem_finite hfin] with θ hθ
    set S := circleMap 0 1 θ
    have hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
      ⟨circleMap_mem_sphere 0 zero_le_one θ, fun h ↦ hθ (Or.inr h)⟩
    have hST : S ≠ T := fun h ↦ hθ (Or.inl h)
    have hST_pos : 0 < ‖S - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hST)
    have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).mpr hS_mem.2
    have hpt : ‖Ω S T‖ ≤ (K * C_unit / (mathcalR X S) ^ β₀) *
        min (ω_sum ‖S - T‖ / ω₁' r₁) 1 := by
      have h1 := (hΩ_pt S hS_mem T hT_mem hST).trans
        (mul_le_mul_of_nonneg_left (h_unit_pt S hS_mem T hT_mem hST) hK_nn)
      have hmin_le : min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
          cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1 ≤ min (ω_sum ‖S - T‖ / ω₁' r₁) 1 :=
        min_le_min (div_le_div₀ (hω_sum_pos _ hST_pos).le (excised_cm_ub hω₁_pos T hST_pos)
          hω₁'_r1_pos hcmT) le_rfl
      have h2 := h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmin_le
          (div_nonneg hC_nn (Real.rpow_nonneg (mathcalR_nonneg X S) _))) hK_nn)
      exact h2.trans_eq (by ring)
    have hsum_nn : 0 ≤ ∑ j : Fin m, ‖S - X j‖ ^ (-β₀) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [norm_div]
    by_cases hle : ‖S - T‖ ≤ r₁
    · have hRS_lb : δ / 4 ≤ mathcalR X S := by
        have := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X S T)).2
        have : r₁ ≤ δ / 4 := min_le_left _ _
        linarith
      have hmin_bd : ‖Ω S T‖ ≤ K * C_unit / (δ / 4) ^ β₀ * (ω_sum ‖S - T‖ / ω₁' r₁) := by
        have hmin1 := min_le_left (ω_sum ‖S - T‖ / ω₁' r₁) 1
        have hden : (δ / 4) ^ β₀ ≤ (mathcalR X S) ^ β₀ :=
          Real.rpow_le_rpow (by positivity) hRS_lb hβ₀_nn
        have hcoef : K * C_unit / (mathcalR X S) ^ β₀ ≤ K * C_unit / (δ / 4) ^ β₀ :=
          div_le_div_of_nonneg_left (mul_nonneg hK_nn hC_nn)
            (Real.rpow_pos_of_pos (by positivity) _) hden
        exact (hpt.trans (mul_le_mul hcoef hmin1
          (le_min (div_nonneg (hω_sum_pos _ hST_pos).le hω₁'_r1_pos.le) zero_le_one)
          (div_nonneg (mul_nonneg hK_nn hC_nn) (Real.rpow_nonneg (by positivity) _)))).trans_eq
          (by ring)
      have hb' : ‖Ω S T‖ / ‖S - T‖ ≤ K * A_unif * (ω_sum ‖S - T‖ / ‖S - T‖) :=
        (div_le_div_of_nonneg_right hmin_bd hST_pos.le).trans_eq (by dsimp [A_unif]; ring)
      rw [ite_eq_left hle]
      exact hb'.trans (le_add_of_le_of_nonneg le_rfl (mul_nonneg (by positivity) hsum_nn))
    · have hgt : r₁ < ‖S - T‖ := lt_of_not_ge hle
      have h1 : ‖Ω S T‖ ≤ K * C_unit * (mathcalR X S) ^ (-β₀) := by
        simpa [Real.rpow_neg hRS_pos.le, div_eq_mul_inv] using
          hpt.trans (mul_le_of_le_one_right (by positivity) (min_le_right _ _))
      have h2 : ‖Ω S T‖ / ‖S - T‖ ≤ K * (C_unit / r₁) * (mathcalR X S) ^ (-β₀) :=
        (div_le_div₀ (mul_nonneg (mul_nonneg hK_nn hC_nn)
          (Real.rpow_nonneg hRS_pos.le _)) h1 hr₁_pos hgt.le).trans_eq (by ring)
      rw [ite_eq_right hle, mul_zero, zero_add]
      exact h2.trans (mul_le_mul_of_nonneg_left (mathcalR_rpow_neg_le_sum hm S) (by positivity))
  have hint : ‖∮ S in C(0, 1), Ω S T / (S - T)‖ ≤
      K * A_unif * (4 * ∫ η in (0 : ℝ)..r₁, ω_sum η / η) +
        K * (C_unit / r₁) *
          ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π), ‖circleMap 0 1 θ - X j‖ ^ (-β₀) :=
    (norm_circleIntegral_le_of_ae_bound hciT hG.1 hint_ae).trans hG.2
  rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable hciT, cauchyCircleIntegral_apply,
    norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
    (by dsimp [M, I_dini, I_sum]; ring)

end NormBounds

end Papers.arxiv_2504_17351
