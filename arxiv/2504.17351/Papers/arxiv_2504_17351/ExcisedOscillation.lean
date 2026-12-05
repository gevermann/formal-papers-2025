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

public import Papers.arxiv_2504_17351.ExcisedNormBounds

/-!
# Uniform Equicontinuity Estimate on Compact Excised Contours

This module proves the `‖f‖`-homogeneous equicontinuity estimate
`cauchyBoundaryPV_excised_osc_bound` on `excisedContourCompact X (δ / 2)` for singular integrals
`cauchyBoundaryPV Ω` dominated by a unit kernel `Ω_unit`, supporting **Remark 2** (`main.tex:1799`)
of S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method for solving piecewise continuous
biharmonic problem in domains with corner points" (`arXiv:2504.17351v1`).

## Main declarations

* `cauchyBoundaryPV_excised_osc_bound`: uniform modulus-of-continuity bound for
  `‖cauchyBoundaryPV Ω T - cauchyBoundaryPV Ω T₀‖` on `excisedContourCompact X (δ / 2)` when
  `‖T - T₀‖ ≤ min (δ / 2) (mathcalR0 X / 8) / 8`.

## Source correspondence

Supports Remark 2 (`main.tex:1799`) of `main.tex`
(`arXiv:2504.17351v1`), adapting Lemma 2 (`BoDiffBikhIntCorPs`) uniformly over families of
excised densities.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real BoundedContinuousFunction

/-! ### Section 1: Uniform Oscillation Estimate on `excisedContourCompact X (δ / 2)` -/

section ExcisedOscillation

theorem cauchyBoundaryPV_excised_osc_bound {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (_hX_inj : Function.Injective X)
    {r₀ δ β₀ C_unit : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hr₀_pos : 0 < r₀) (hδ_pos : 0 < δ)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_lt : β₀ < 1) (hC_nn : 0 ≤ C_unit)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (Ω_unit : ℂ → ℂ → ℂ)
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
    let ω_sum : ℝ → ℝ := fun η ↦ if 0 < η then ω₁ η + ω₁' η else 0
    ∃ C_osc ≥ 0, ∀ (Ω : ℂ → ℂ → ℂ) (K : ℝ), 0 ≤ K →
      (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        CircleIntegrable (fun S ↦ Ω S T / (S - T)) 0 1) →
      (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
        ‖Ω S T‖ ≤ K * ‖Ω_unit S T‖) →
      (∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        2 * ‖T - T₀‖ ≤ ‖S - T₀‖ → S ≠ T₀ →
        ‖Ω S T - Ω S T₀‖ ≤ K * ‖Ω_unit S T - Ω_unit S T₀‖) →
      ∀ T ∈ excisedContourCompact X (δ / 2), ∀ T₀ ∈ excisedContourCompact X (δ / 2),
        ‖T - T₀‖ ≤ min (δ / 2) (mathcalR0 X / 8) / 8 →
        ‖cauchyBoundaryPV Ω T - cauchyBoundaryPV Ω T₀‖ ≤
          K * C_osc * (‖T - T₀‖ +
            (∫ η in (0 : ℝ)..‖T - T₀‖, ω_sum η / η) +
            ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω_sum η / η ^ 2)) := by
  intro ω_sum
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
  let I_sum : ℝ := ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π), ‖circleMap 0 1 θ - X j‖ ^ (-β₀)
  let r₁ : ℝ := min (δ / 4) (r₀ / 4)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hω₁'_r1_pos : 0 < ω₁' r₁ := hω₁'_pos r₁ hr₁_pos
  let A_unif : ℝ := C_unit / ((δ / 4) ^ β₀ * ω₁' r₁)
  let B_unif : ℝ := C_unit / ((δ / 4) ^ β₀ * (δ / 2) ^ β₀ * ω₁' r₁)
  obtain ⟨M₁, hM₁⟩ := hω₁_bdd; obtain ⟨M₂, hM₂⟩ := hω₁'_bdd
  let M_sum : ℝ := max (M₁ + M₂) 0 + 1
  have hM_sum_pos : 0 < M_sum := by positivity
  have hω_sum_le_M : ∀ η > 0, ω_sum η ≤ M_sum := fun η hη ↦ by
    simp only [ω_sum, hη, ↓reduceIte]
    exact (add_le_add (hM₁ ⟨η, hη, rfl⟩) (hM₂ ⟨η, hη, rfl⟩)).trans
      ((le_max_left _ _).trans (by linarith))
  have hω_sum_1 : 0 < ω_sum 1 := hω_sum_pos 1 one_pos
  let C_wsum : ℝ := π ^ 2 / 2 + (π - 2) * π ^ 2 * M_sum / (4 * ω_sum 1)
  have hC_wsum : 0 ≤ C_wsum := by have := Real.two_le_pi; positivity
  let D_unif : ℝ := C_unit / ((δ / 2) ^ β₀ * (δ / 4 * (δ / 8))) + C_unit / (δ / 4 * (δ / 8))
  let C_osc : ℝ := (2 * π)⁻¹ * max (D_unif * I_sum)
    (max (24 * A_unif + 2 * B_unif * C_wsum + 2 * A_unif * C_wsum)
      (2 * B_unif * C_wsum + 2 * A_unif * C_wsum))
  have hD_nn : 0 ≤ D_unif := by positivity
  have hA_nn : 0 ≤ A_unif := by positivity
  have hB_nn : 0 ≤ B_unif := by positivity
  have hI_sum_nn : 0 ≤ I_sum := by
    have heq : I_sum = ∫ θ in (0 : ℝ)..(2 * π), ∑ j : Fin m, ‖circleMap 0 1 θ - X j‖ ^ (-β₀) :=
      h_sum_ci.2.symm
    rw [heq]
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hC_osc_nn : 0 ≤ C_osc := by have := Real.pi_pos; positivity
  refine ⟨C_osc, hC_osc_nn, fun Ω K hK_nn h_ci_all hΩ_pt hΩ_diff T hT T₀ hT₀ hε_le ↦ ?_⟩
  by_cases hTT₀ : T = T₀
  · subst hTT₀; simp [intervalIntegral.integral_same]
  have hε_pos : 0 < ‖T - T₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hTT₀)
  let ε : ℝ := ‖T - T₀‖
  have hε_δ16 : ε ≤ δ / 16 :=
    hε_le.trans ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq
      (by ring))
  have hε_R0 : ε ≤ mathcalR0 X / 64 :=
    hε_le.trans ((div_le_div_of_nonneg_right (min_le_right _ _)
      (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring))
  have hε_le_1_32 : ε ≤ 1 / 32 := by linarith [mathcalR0_le_two hX]
  have h3ε_le1 : 3 * ε ≤ 1 := by linarith
  have h3ε_le2 : 3 * ε ≤ 2 := by linarith
  have h2ε_le1 : 2 * ε ≤ 1 := by linarith
  have hT_mem : T ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
    excisedContourCompact_subset_sdiff_cornerSet (half_pos hδ_pos) hT
  have hT₀_mem : T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
    excisedContourCompact_subset_sdiff_cornerSet (half_pos hδ_pos) hT₀
  have hRT_ge : δ / 2 ≤ mathcalR X T := excised_le_mathcalR_of_mem hm hT
  have hRT₀_ge : δ / 2 ≤ mathcalR X T₀ := excised_le_mathcalR_of_mem hm hT₀
  have hcmT₀ := excised_cm_lb (r₀ := r₀) hr₁_pos hω₁_pos hω₁'_mono (min_le_left _ _) hRT₀_ge
  have hcT := h_ci_all T hT_mem
  have hcT₀ := h_ci_all T₀ hT₀_mem
  have h3ε_int : IntervalIntegrable (fun η ↦ ω_sum η / η) volume 0 (3 * ε) :=
    hω_sum_int.mono_set (by
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 3 * ε), uIcc_of_le zero_le_two]
      exact Icc_subset_Icc le_rfl h3ε_le2)
  have h_sum_nn : ∀ S : ℂ, 0 ≤ ∑ j : Fin m, ‖S - X j‖ ^ (-β₀) := fun S ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hb1 := mul_circleInt_le (by positivity : 0 ≤ K * D_unif * ε) ⟨h_sum_ci.1, h_sum_ci.2.le⟩
  have hb2 := mul_circleInt_le (by positivity : 0 ≤ K * A_unif)
    (circleInt_pair
      (integral_indicator_closedDiskAt_modulus_div_norm_le_exact hω_sum_pos hω_sum_mono
        hT_mem.1 (R := 3 * ε) (by positivity) h3ε_le1 h3ε_int)
      (integral_indicator_closedDiskAt_modulus_div_norm_le_exact hω_sum_pos hω_sum_mono
        hT₀_mem.1 (R := 3 * ε) (by positivity) h3ε_le1 h3ε_int))
  have hb3 := mul_circleInt_le (by positivity : 0 ≤ K * 2 * B_unif * ε)
    (integral_indicator_compl_closedDiskAt_modulus_div_norm_sq_le hω_sum_pos hω_sum_mono
      hω_sum_le_M hT₀_mem.1 (r := 2 * ε) (by positivity) h2ε_le1)
  have hb4 := mul_circleInt_le (by positivity : 0 ≤ K * 2 * A_unif * ε)
    (integral_indicator_compl_closedDiskAt_modulus_div_norm_sq_le hω_sum_pos hω_sum_mono
      hω_sum_le_M hT₀_mem.1 (r := 2 * ε) (by positivity) h2ε_le1)
  have hG := circleInt_pair (circleInt_pair (circleInt_pair hb1 hb2) hb3) hb4
  have hfin_bad : ({T, T₀} ∪ cornerSet X).Finite := by
    rw [cornerSet_def]; exact (Set.toFinite {T, T₀}).union (Set.finite_range X)
  have hint_diff := (norm_circleIntegral_le_of_ae_bound (hcT.sub hcT₀) hG.1 (by
    filter_upwards [ae_circleMap_notMem_finite hfin_bad] with θ hθ
    simp only [Pi.sub_apply]
    set S := circleMap 0 1 θ
    have hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
      ⟨circleMap_mem_sphere 0 zero_le_one θ, fun h ↦ hθ (Or.inr h)⟩
    have hST : S ≠ T := fun h ↦ hθ (Or.inl (by simp [h]))
    have hST₀ : S ≠ T₀ := fun h ↦ hθ (Or.inl (by simp [h]))
    have hST_pos : 0 < ‖S - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hST)
    have hST₀_pos : 0 < ‖S - T₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hST₀)
    have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).mpr hS_mem.2
    have h_pt_Z : ∀ {Z : ℂ}, Z ∈ sphere (0 : ℂ) 1 \ cornerSet X →
        δ / 2 ≤ mathcalR X Z → S ≠ Z →
        ‖Ω S Z‖ ≤ (K * C_unit / (mathcalR X S) ^ β₀) * min (ω_sum ‖S - Z‖ / ω₁' r₁) 1 := by
      intro Z hZ hRZ hSZ
      have hSZ_pos : 0 < ‖S - Z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ)
      have h1 := (hΩ_pt S hS_mem Z hZ hSZ).trans
        (mul_le_mul_of_nonneg_left (h_unit_pt S hS_mem Z hZ hSZ) hK_nn)
      have hcmZ := excised_cm_lb (r₀ := r₀) hr₁_pos hω₁_pos hω₁'_mono (min_le_left _ _) hRZ
      have hmin : min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
          cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1 ≤ min (ω_sum ‖S - Z‖ / ω₁' r₁) 1 :=
        min_le_min (div_le_div₀ (hω_sum_pos _ hSZ_pos).le (excised_cm_ub hω₁_pos Z hSZ_pos)
          hω₁'_r1_pos hcmZ) le_rfl
      exact (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin
        (div_nonneg hC_nn (Real.rpow_nonneg (mathcalR_nonneg X S) _))) hK_nn)).trans_eq (by ring)
    have h_diff_Z : 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ →
        ‖Ω S T - Ω S T₀‖ ≤ (K * C_unit / ((mathcalR X S) ^ β₀ * (mathcalR X T₀) ^ β₀)) *
          min (ω_sum ‖S - T₀‖ / ω₁' r₁) 1 * (‖T - T₀‖ / ‖S - T₀‖) := fun h2 ↦ by
      have h1 := (hΩ_diff T₀ hT₀_mem T hT_mem S hS_mem h2 hST₀).trans
        (mul_le_mul_of_nonneg_left (h_unit_diff T₀ hT₀_mem T hT_mem S hS_mem h2 hST₀) hK_nn)
      have hmin : min (cornerModulus X r₀ ω₁ ω₁' T₀ ‖S - T₀‖ /
          cornerModulus X r₀ ω₁ ω₁' T₀ (mathcalR X T₀ / 2)) 1 ≤
          min (ω_sum ‖S - T₀‖ / ω₁' r₁) 1 :=
        min_le_min (div_le_div₀ (hω_sum_pos _ hST₀_pos).le (excised_cm_ub hω₁_pos T₀ hST₀_pos)
          hω₁'_r1_pos hcmT₀) le_rfl
      exact (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin (div_nonneg hC_nn (mul_nonneg
          (Real.rpow_nonneg (mathcalR_nonneg X S) _)
          (Real.rpow_nonneg (mathcalR_nonneg X T₀) _)))) (by positivity)) hK_nn)).trans_eq
        (by ring)
    have hT1_nn : 0 ≤ K * D_unif * ε * ∑ j : Fin m, ‖S - X j‖ ^ (-β₀) :=
      mul_nonneg (by positivity) (h_sum_nn S)
    have hT2_nn : 0 ≤ K * A_unif *
        ((if ‖S - T‖ ≤ 3 * ε then ω_sum ‖S - T‖ / ‖S - T‖ else 0) +
          (if ‖S - T₀‖ ≤ 3 * ε then ω_sum ‖S - T₀‖ / ‖S - T₀‖ else 0)) :=
      mul_nonneg (by positivity) (add_nonneg
        (by split_ifs <;> [exact div_nonneg (hω_sum_pos _ hST_pos).le hST_pos.le; exact le_rfl])
        (by split_ifs <;> [exact div_nonneg (hω_sum_pos _ hST₀_pos).le hST₀_pos.le; exact le_rfl]))
    have hT3_nn : 0 ≤ K * 2 * B_unif * ε *
        (if 2 * ε < ‖S - T₀‖ then ω_sum ‖S - T₀‖ / ‖S - T₀‖ ^ 2 else 0) :=
      mul_nonneg (by positivity) (by
        split_ifs <;> [exact div_nonneg (hω_sum_pos _ hST₀_pos).le (sq_nonneg _); exact le_rfl])
    have hT4_nn : 0 ≤ K * 2 * A_unif * ε *
        (if 2 * ε < ‖S - T₀‖ then ω_sum ‖S - T₀‖ / ‖S - T₀‖ ^ 2 else 0) :=
      mul_nonneg (by positivity) (by
        split_ifs <;> [exact div_nonneg (hω_sum_pos _ hST₀_pos).le (sq_nonneg _); exact le_rfl])
    by_cases hnear : mathcalR X S ≤ δ / 4
    · have hST₀_lb : δ / 4 ≤ ‖S - T₀‖ := by
        have hlip := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X T₀ S)).1
        rw [norm_sub_rev T₀ S] at hlip
        linarith
      have hST_lb : δ / 8 ≤ ‖S - T‖ := by
        have htri := norm_sub_le (S - T) (T₀ - T)
        have heq : (S - T) - (T₀ - T) = S - T₀ := by ring
        have hrev : ‖T₀ - T‖ = ε := by rw [norm_sub_rev]
        rw [heq, hrev] at htri
        linarith
      have h2 : 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ := by
        have hε_eq : ‖T - T₀‖ = ε := rfl
        linarith
      have hD_pos : 0 < (δ / 4) * (δ / 8) := mul_pos (by positivity) (by positivity)
      have hD_le : (δ / 4) * (δ / 8) ≤ ‖S - T‖ * ‖S - T₀‖ :=
        (mul_le_mul hST₀_lb hST_lb (by positivity) (norm_nonneg _)).trans_eq (mul_comm _ _)
      have hbd := diff_div_sub_of_denom_excised (c := K * C_unit) (β := β₀) (β₀ := β₀)
        (rZ₀ := δ / 2) (D := (δ / 4) * (δ / 8)) (by positivity) hβ₀_nn (half_pos hδ_pos) hRT₀_ge
        hRS_pos hD_pos hD_le hST hST₀ (h_diff_Z h2) (h_pt_Z hT₀_mem hRT₀_ge hST₀)
      have hbd' : ‖Ω S T / (S - T) - Ω S T₀ / (S - T₀)‖ ≤
          K * D_unif * ε * ∑ j : Fin m, ‖S - X j‖ ^ (-β₀) := by
        refine hbd.trans ?_
        have hcoef_eq : (K * C_unit / ((δ / 2) ^ β₀ * (δ / 4 * (δ / 8))) +
            K * C_unit / (δ / 4 * (δ / 8))) * ‖T - T₀‖ = K * D_unif * ε := by
          dsimp [D_unif, ε]; ring
        rw [hcoef_eq]
        exact mul_le_mul_of_nonneg_left (mathcalR_rpow_neg_le_sum hm S)
          (mul_nonneg (mul_nonneg hK_nn (by positivity)) hε_pos.le)
      linarith
    · have hRS_gt : δ / 4 < mathcalR X S := lt_of_not_ge hnear
      by_cases hE₂ : ‖S - T₀‖ ≤ 2 * ε
      · have h_term : ∀ {Z : ℂ}, Z ∈ sphere (0 : ℂ) 1 \ cornerSet X →
            δ / 2 ≤ mathcalR X Z → 0 < ‖S - Z‖ → S ≠ Z →
            ‖Ω S Z / (S - Z)‖ ≤ K * A_unif * (ω_sum ‖S - Z‖ / ‖S - Z‖) := by
          intro Z hZ hRZ hSZ_pos hSZ
          rw [norm_div]
          have hmin1 := min_le_left (ω_sum ‖S - Z‖ / ω₁' r₁) 1
          have hden : (δ / 4) ^ β₀ ≤ (mathcalR X S) ^ β₀ :=
            Real.rpow_le_rpow (by positivity) hRS_gt.le hβ₀_nn
          have hcoef : K * C_unit / (mathcalR X S) ^ β₀ ≤ K * C_unit / (δ / 4) ^ β₀ :=
            div_le_div_of_nonneg_left (mul_nonneg hK_nn hC_nn)
              (Real.rpow_pos_of_pos (by positivity) _) hden
          have hpt1 := (h_pt_Z hZ hRZ hSZ).trans (mul_le_mul hcoef hmin1
            (le_min (div_nonneg (hω_sum_pos _ hSZ_pos).le hω₁'_r1_pos.le) zero_le_one)
            (div_nonneg (mul_nonneg hK_nn hC_nn) (Real.rpow_nonneg (by positivity) _)))
          exact (div_le_div_of_nonneg_right hpt1 hSZ_pos.le).trans_eq (by dsimp [A_unif]; ring)
        have hST_3ε : ‖S - T‖ ≤ 3 * ε := by
          have htri := norm_sub_le (S - T₀) (T - T₀)
          rw [show (S - T₀) - (T - T₀) = S - T by ring] at htri
          have hε_eq : ‖T - T₀‖ = ε := rfl
          linarith
        simp only [ite_eq_left hST_3ε, ite_eq_left (hE₂.trans (by linarith : 2 * ε ≤ 3 * ε)),
          ite_eq_right (not_lt.mpr hE₂), mul_zero, add_zero]
        linarith [norm_sub_le (Ω S T / (S - T)) (Ω S T₀ / (S - T₀)),
          h_term hT_mem hRT_ge hST_pos hST, h_term hT₀_mem hRT₀_ge hST₀_pos hST₀]
      · have hgt : 2 * ε < ‖S - T₀‖ := lt_of_not_ge hE₂
        have hST_lb : (1 / 2) * ‖S - T₀‖ ≤ ‖S - T‖ := by
          have htri := norm_sub_le (S - T) (T₀ - T)
          have heq : (S - T) - (T₀ - T) = S - T₀ := by ring
          have hrev : ‖T₀ - T‖ = ε := by rw [norm_sub_rev]
          rw [heq, hrev] at htri
          linarith
        have hd : ‖Ω S T - Ω S T₀‖ ≤
            (K * C_unit / ((δ / 4) ^ β₀ * (δ / 2) ^ β₀ * ω₁' r₁)) * ε *
              (ω_sum ‖S - T₀‖ / ‖S - T₀‖) := by
          have hmin1 := min_le_left (ω_sum ‖S - T₀‖ / ω₁' r₁) 1
          have hden : (δ / 4) ^ β₀ * (δ / 2) ^ β₀ ≤ (mathcalR X S) ^ β₀ * (mathcalR X T₀) ^ β₀ :=
            mul_le_mul (Real.rpow_le_rpow (by positivity) hRS_gt.le hβ₀_nn)
              (Real.rpow_le_rpow (by positivity) hRT₀_ge hβ₀_nn)
              (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hRS_pos.le _)
          have hcoef : K * C_unit / ((mathcalR X S) ^ β₀ * (mathcalR X T₀) ^ β₀) ≤
              K * C_unit / ((δ / 4) ^ β₀ * (δ / 2) ^ β₀) :=
            div_le_div_of_nonneg_left (mul_nonneg hK_nn hC_nn)
              (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_pos_of_pos (by positivity) _)) hden
          have h2 : 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ := by
            have hε_eq : ‖T - T₀‖ = ε := rfl
            linarith
          exact ((h_diff_Z h2).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul hcoef hmin1
              (le_min (div_nonneg (hω_sum_pos _ hST₀_pos).le hω₁'_r1_pos.le) zero_le_one)
              (div_nonneg (mul_nonneg hK_nn hC_nn) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (Real.rpow_nonneg (by positivity) _))))
              (div_nonneg (norm_nonneg _) hST₀_pos.le))).trans_eq (by dsimp [ε]; ring)
        have hi3 : ‖(Ω S T - Ω S T₀) / (S - T)‖ ≤
            K * 2 * B_unif * ε * (ω_sum ‖S - T₀‖ / ‖S - T₀‖ ^ 2) := by
          rw [norm_div]
          have hd' : ‖Ω S T - Ω S T₀‖ ≤ K * B_unif * ε * (ω_sum ‖S - T₀‖ / ‖S - T₀‖) :=
            hd.trans_eq (by dsimp [B_unif]; ring)
          have hnn_num : 0 ≤ K * B_unif * ε * (ω_sum ‖S - T₀‖ / ‖S - T₀‖) :=
            mul_nonneg (mul_nonneg (mul_nonneg hK_nn hB_nn) hε_pos.le)
              (div_nonneg (hω_sum_pos _ hST₀_pos).le hST₀_pos.le)
          exact (div_le_div₀ hnn_num hd' (mul_pos (by norm_num) hST₀_pos) hST_lb).trans_eq
            (by ring)
        have hb : ‖Ω S T₀‖ ≤ (K * C_unit / ((δ / 4) ^ β₀ * ω₁' r₁)) * ω_sum ‖S - T₀‖ := by
          have hmin1 := min_le_left (ω_sum ‖S - T₀‖ / ω₁' r₁) 1
          have hden : (δ / 4) ^ β₀ ≤ (mathcalR X S) ^ β₀ :=
            Real.rpow_le_rpow (by positivity) hRS_gt.le hβ₀_nn
          have hcoef : K * C_unit / (mathcalR X S) ^ β₀ ≤ K * C_unit / (δ / 4) ^ β₀ :=
            div_le_div_of_nonneg_left (mul_nonneg hK_nn hC_nn)
              (Real.rpow_pos_of_pos (by positivity) _) hden
          exact ((h_pt_Z hT₀_mem hRT₀_ge hST₀).trans (mul_le_mul hcoef hmin1
            (le_min (div_nonneg (hω_sum_pos _ hST₀_pos).le hω₁'_r1_pos.le) zero_le_one)
            (div_nonneg (mul_nonneg hK_nn hC_nn) (Real.rpow_nonneg (by positivity) _)))).trans_eq
            (by ring)
        have hi4 : ‖Ω S T₀ * ((T - T₀) / ((S - T) * (S - T₀)))‖ ≤
            K * 2 * A_unif * ε * (ω_sum ‖S - T₀‖ / ‖S - T₀‖ ^ 2) := by
          rw [norm_mul, norm_div, norm_mul]
          have hb' : ‖Ω S T₀‖ ≤ K * A_unif * ω_sum ‖S - T₀‖ :=
            hb.trans_eq (by dsimp [A_unif]; ring)
          have hden_pos : 0 < (1 / 2 * ‖S - T₀‖) * ‖S - T₀‖ :=
            mul_pos (mul_pos (by norm_num) hST₀_pos) hST₀_pos
          have hfrac : ‖T - T₀‖ / (‖S - T‖ * ‖S - T₀‖) ≤ ε / ((1 / 2 * ‖S - T₀‖) * ‖S - T₀‖) :=
            div_le_div₀ hε_pos.le le_rfl hden_pos
              (mul_le_mul_of_nonneg_right hST_lb hST₀_pos.le)
          have hhb_nn : 0 ≤ K * A_unif * ω_sum ‖S - T₀‖ :=
            mul_nonneg (mul_nonneg hK_nn hA_nn) (hω_sum_pos _ hST₀_pos).le
          have hfr_nn : 0 ≤ ‖T - T₀‖ / (‖S - T‖ * ‖S - T₀‖) :=
            div_nonneg hε_pos.le (mul_nonneg (norm_nonneg _) hST₀_pos.le)
          exact (mul_le_mul hb' hfrac hfr_nn hhb_nn).trans_eq (by ring)
        have hid : Ω S T / (S - T) - Ω S T₀ / (S - T₀) =
            (Ω S T - Ω S T₀) / (S - T) + Ω S T₀ * ((T - T₀) / ((S - T) * (S - T₀))) := by
          field_simp [sub_ne_zero.mpr hST, sub_ne_zero.mpr hST₀]; ring
        rw [hid, ite_eq_left hgt]
        linarith [norm_add_le ((Ω S T - Ω S T₀) / (S - T))
          (Ω S T₀ * ((T - T₀) / ((S - T) * (S - T₀))))])).trans hG.2
  simp only [Pi.sub_apply] at hint_diff
  rw [circleIntegral.integral_sub hcT hcT₀] at hint_diff
  have h_cauchy_eq : cauchyBoundaryPV Ω T - cauchyBoundaryPV Ω T₀ =
      (2 * π * Complex.I)⁻¹ •
        ((∮ S in C(0, 1), Ω S T / (S - T)) - ∮ S in C(0, 1), Ω S T₀ / (S - T₀)) := by
    rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable hcT,
      cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable hcT₀,
      cauchyCircleIntegral_apply, cauchyCircleIntegral_apply, ← smul_sub]
  rw [h_cauchy_eq, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hsplit := integral_modulus_div_split_excised hω_sum_pos hω_sum_mono
    hω_sum_le_M hω_sum_int hε_pos h3ε_le2
  have hmono := integral_modulus_div_sq_mono_left_excised hω_sum_pos hω_sum_mono
    hω_sum_le_M hε_pos (by linarith : ε ≤ 2 * ε) (by linarith : 2 * ε ≤ 2)
  have h_j1 : K * D_unif * ε * I_sum ≤ K * ((2 * π) * C_osc) * ε := by
    have hle : D_unif * I_sum ≤ (2 * π) * C_osc := by
      dsimp [C_osc]
      rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
      exact le_max_left _ _
    calc K * D_unif * ε * I_sum = K * (D_unif * I_sum) * ε := by ring
      _ ≤ K * ((2 * π) * C_osc) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hK_nn) hε_pos.le
  have h_j2 : K * A_unif * ((4 * ∫ η in (0 : ℝ)..(3 * ε), ω_sum η / η) +
        4 * ∫ η in (0 : ℝ)..(3 * ε), ω_sum η / η) ≤
      K * (24 * A_unif) * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) +
        ε * ∫ η in ε..2, ω_sum η / η ^ 2) := by
    have h8 : (4 * ∫ η in (0 : ℝ)..(3 * ε), ω_sum η / η) +
          4 * ∫ η in (0 : ℝ)..(3 * ε), ω_sum η / η ≤
        24 * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) + ε * ∫ η in ε..2, ω_sum η / η ^ 2) := by
      linarith
    exact (mul_le_mul_of_nonneg_left h8 (by positivity)).trans_eq (by ring)
  have h_j34 : K * 2 * B_unif * ε * (C_wsum * ∫ η in (2 * ε)..2, ω_sum η / η ^ 2) +
        K * 2 * A_unif * ε * (C_wsum * ∫ η in (2 * ε)..2, ω_sum η / η ^ 2) ≤
      K * (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) *
        (ε * ∫ η in ε..2, ω_sum η / η ^ 2) := by
    have h1 : ε * ∫ η in (2 * ε)..2, ω_sum η / η ^ 2 ≤ ε * ∫ η in ε..2, ω_sum η / η ^ 2 :=
      mul_le_mul_of_nonneg_left hmono hε_pos.le
    have hnn : 0 ≤ K * (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) := by positivity
    calc K * 2 * B_unif * ε * (C_wsum * ∫ η in (2 * ε)..2, ω_sum η / η ^ 2) +
          K * 2 * A_unif * ε * (C_wsum * ∫ η in (2 * ε)..2, ω_sum η / η ^ 2)
        = K * (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) *
            (ε * ∫ η in (2 * ε)..2, ω_sum η / η ^ 2) := by ring
      _ ≤ K * (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) *
            (ε * ∫ η in ε..2, ω_sum η / η ^ 2) := mul_le_mul_of_nonneg_left h1 hnn
  have h_24_tot : K * (24 * A_unif) * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) +
        ε * ∫ η in ε..2, ω_sum η / η ^ 2) +
        K * (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) *
        (ε * ∫ η in ε..2, ω_sum η / η ^ 2) ≤
      K * ((2 * π) * C_osc) * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) +
        ε * ∫ η in ε..2, ω_sum η / η ^ 2) := by
    have h_int_nn : 0 ≤ ∫ η in (0 : ℝ)..ε, ω_sum η / η :=
      intervalIntegral.integral_nonneg hε_pos.le fun η hη ↦ by
        by_cases h0 : η = 0
        · simp [h0]
        · exact div_nonneg (hω_sum_pos η (lt_of_le_of_ne hη.1 (Ne.symm h0))).le hη.1
    have h_sq_nn : 0 ≤ ε * ∫ η in ε..2, ω_sum η / η ^ 2 :=
      mul_nonneg hε_pos.le (intervalIntegral.integral_nonneg (by linarith) fun η hη ↦
        div_nonneg (hω_sum_pos η (hε_pos.trans_le hη.1)).le (sq_nonneg η))
    have hcoef : 24 * A_unif + (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) ≤ (2 * π) * C_osc := by
      dsimp [C_osc]; rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
      exact ((by linarith :
        24 * A_unif + (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) ≤
          24 * A_unif + 2 * B_unif * C_wsum + 2 * A_unif * C_wsum)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    calc K * (24 * A_unif) * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) +
            ε * ∫ η in ε..2, ω_sum η / η ^ 2) +
          K * (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) *
            (ε * ∫ η in ε..2, ω_sum η / η ^ 2)
        ≤ K * (24 * A_unif) * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) +
            ε * ∫ η in ε..2, ω_sum η / η ^ 2) +
          K * (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) *
            ((∫ η in (0 : ℝ)..ε, ω_sum η / η) + ε * ∫ η in ε..2, ω_sum η / η ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h_int_nn)
            (by positivity))
      _ = K * (24 * A_unif + (2 * B_unif * C_wsum + 2 * A_unif * C_wsum)) *
            ((∫ η in (0 : ℝ)..ε, ω_sum η / η) + ε * ∫ η in ε..2, ω_sum η / η ^ 2) := by ring
      _ ≤ K * ((2 * π) * C_osc) *
            ((∫ η in (0 : ℝ)..ε, ω_sum η / η) + ε * ∫ η in ε..2, ω_sum η / η ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hK_nn)
            (add_nonneg h_int_nn h_sq_nn)
  have h_tot_2pi : ‖(∮ S in C(0, 1), Ω S T / (S - T)) - ∮ S in C(0, 1), Ω S T₀ / (S - T₀)‖ ≤
      (2 * π) * (K * C_osc * (ε + (∫ η in (0 : ℝ)..ε, ω_sum η / η) +
        ε * ∫ η in ε..2, ω_sum η / η ^ 2)) := by
    have h_j1' : K * D_unif * ε * ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π),
          ‖circleMap 0 1 θ - X j‖ ^ (-β₀) ≤ K * ((2 * π) * C_osc) * ε := h_j1
    have h_j34' : K * 2 * B_unif * ε *
          ((π ^ 2 / 2 + (π - 2) * π ^ 2 * M_sum / (4 * ω_sum 1)) *
            ∫ η in (2 * ε)..2, ω_sum η / η ^ 2) +
        K * 2 * A_unif * ε *
          ((π ^ 2 / 2 + (π - 2) * π ^ 2 * M_sum / (4 * ω_sum 1)) *
            ∫ η in (2 * ε)..2, ω_sum η / η ^ 2) ≤
        K * (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) *
          (ε * ∫ η in ε..2, ω_sum η / η ^ 2) := h_j34
    have h_step := add_le_add (add_le_add h_j1' h_j2) h_j34'
    have h_step2 :
        (K * D_unif * ε * ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π),
            ‖circleMap 0 1 θ - X j‖ ^ (-β₀)) +
          K * A_unif * ((4 * ∫ η in (0 : ℝ)..(3 * ε), ω_sum η / η) +
            4 * ∫ η in (0 : ℝ)..(3 * ε), ω_sum η / η) +
          K * 2 * B_unif * ε *
            ((π ^ 2 / 2 + (π - 2) * π ^ 2 * M_sum / (4 * ω_sum 1)) *
              ∫ η in (2 * ε)..2, ω_sum η / η ^ 2) +
          K * 2 * A_unif * ε *
            ((π ^ 2 / 2 + (π - 2) * π ^ 2 * M_sum / (4 * ω_sum 1)) *
              ∫ η in (2 * ε)..2, ω_sum η / η ^ 2) ≤
        K * ((2 * π) * C_osc) * ε +
          K * ((2 * π) * C_osc) * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) +
            ε * ∫ η in ε..2, ω_sum η / η ^ 2) := by
      calc _ ≤ K * ((2 * π) * C_osc) * ε +
              (K * (24 * A_unif) * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) +
                ε * ∫ η in ε..2, ω_sum η / η ^ 2) +
              K * (2 * B_unif * C_wsum + 2 * A_unif * C_wsum) *
                (ε * ∫ η in ε..2, ω_sum η / η ^ 2)) := by
              simpa only [add_assoc] using h_step
        _ ≤ K * ((2 * π) * C_osc) * ε +
              K * ((2 * π) * C_osc) * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) +
                ε * ∫ η in ε..2, ω_sum η / η ^ 2) := add_le_add le_rfl h_24_tot
    have h_eq : K * ((2 * π) * C_osc) * ε +
          K * ((2 * π) * C_osc) * ((∫ η in (0 : ℝ)..ε, ω_sum η / η) +
            ε * ∫ η in ε..2, ω_sum η / η ^ 2) =
        (2 * π) * (K * C_osc * (ε + (∫ η in (0 : ℝ)..ε, ω_sum η / η) +
          ε * ∫ η in ε..2, ω_sum η / η ^ 2)) := by
      simp only [← mul_add, add_assoc]; ac_rfl
    exact (hint_diff.trans h_step2).trans_eq h_eq
  have h_rhs_nn : 0 ≤ (‖T - T₀‖ + (∫ η in (0 : ℝ)..‖T - T₀‖, ω_sum η / η)) +
      ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω_sum η / η ^ 2) := by
    have h_int_nn : 0 ≤ ∫ η in (0 : ℝ)..ε, ω_sum η / η :=
      intervalIntegral.integral_nonneg hε_pos.le fun η hη ↦ by
        by_cases h0 : η = 0
        · simp [h0]
        · exact div_nonneg (hω_sum_pos η (lt_of_le_of_ne hη.1 (Ne.symm h0))).le hη.1
    have h_sq_nn : 0 ≤ ε * ∫ η in ε..2, ω_sum η / η ^ 2 :=
      mul_nonneg hε_pos.le (intervalIntegral.integral_nonneg (by linarith) fun η hη ↦
        div_nonneg (hω_sum_pos η (hε_pos.trans_le hη.1)).le (sq_nonneg η))
    exact add_nonneg (add_nonneg hε_pos.le h_int_nn) h_sq_nn
  exact (mul_le_mul_of_nonneg_left h_tot_2pi (by positivity)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul])

end ExcisedOscillation

end Papers.arxiv_2504_17351
