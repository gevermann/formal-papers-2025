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

public import Papers.arxiv_2504_17351.ConformalQuotientModuli

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Conformal Quotient Two-Point Difference Bounds

This module formalizes the complex and boundary-component two-point difference bounds for the
conformal mapping quotient `conformalQuot` (`\label{DiffDkNearZ0}`, `\eqref{IneqdifDZ0}`) in
Section 3.2 of S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method for solving piecewise
continuous biharmonic problem in domains with corner points" (`arXiv:2504.17351v1`), proved under
standard Lean axioms.

## Main declarations

* `exists_upper_bound_diff_conformalQuot`: complex repair of `\label{DiffDkNearZ0}`
  (`\eqref{IneqdifDZ0}`) bounding `‖conformalQuot σ S Z - conformalQuot σ S Z₀‖` uniformly across
  `Z ∈ closedBall 0 1 \ cornerSet X` and `Z₀, S ∈ sphere 0 1 \ cornerSet X` with
  `2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖`.
* `exists_upper_bound_diff_conformalQuot_components_boundary`: boundary component repair of
  `\label{DiffDkNearZ0}` bounding
  `‖conformalQuotRe σ S T - conformalQuotRe σ S Z₀‖ +
    ‖conformalQuotIm σ S T - conformalQuotIm σ S Z₀‖`
  for boundary triples `Z₀, T, S ∈ sphere 0 1 \ cornerSet X` with `2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖`.

## Source correspondence & errata

Formalizes the sharp complex and boundary-component repairs of `\label{DiffDkNearZ0}`
(`\eqref{IneqdifDZ0}`) in `main.tex` (`Erratum 2`; see
`not_lemma9_literal_component_quotient` in `ConformalQuotientModuli.lean` for the unit-disk
counterexample when `Z` lies in the interior).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Metric Set
open scoped ComplexConjugate Real

private lemma conformalQuot_symm (σ : ℂ → ℂ) (U V : ℂ) :
    conformalQuot σ U V = conformalQuot σ V U := by
  rw [conformalQuot_apply, conformalQuot_apply,
    show σ U - σ V = -(σ V - σ U) by ring, show U - V = -(V - U) by ring, neg_div_neg_eq]

private lemma conformalQuot_sub_conformalQuot_eq (σ : ℂ → ℂ) {S W U : ℂ}
    (hSW : S ≠ W) (hSU : S ≠ U) (hWU : W ≠ U) :
    conformalQuot σ S W - conformalQuot σ S U =
      ((W - U) / (S - W)) * (conformalQuot σ S U - conformalQuot σ U W) := by
  have hUW : U - W ≠ 0 := sub_ne_zero.mpr hWU.symm
  rw [conformalQuot_apply, conformalQuot_apply, conformalQuot_apply]
  field_simp [sub_ne_zero.mpr hSW, sub_ne_zero.mpr hSU, hUW]; ring

private lemma near_prod_le_sum_prod {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1) {Z₀ U V : ℂ} (hZ₀ : Z₀ ∉ cornerSet X)
    (hU : ‖U - Z₀‖ ≤ mathcalR X Z₀ / 2) (hV : ‖V - Z₀‖ ≤ mathcalR X Z₀ / 2) :
    ∏ j, ‖U - X j‖ ^ (β j) ≤ (5 : ℝ) ^ m * ∏ j, (‖V - X j‖ + ‖Z₀ - X j‖) ^ (β j) := by
  have hpt : ∀ W : ℂ, ‖W - Z₀‖ ≤ mathcalR X Z₀ / 2 → ∀ k : Fin m,
      (1 / 2) * ‖Z₀ - X k‖ ≤ ‖W - X k‖ ∧ ‖W - X k‖ ≤ (3 / 2) * ‖Z₀ - X k‖ := fun W hW k ↦ by
    have hRk := mathcalR_le_norm_sub X Z₀ k
    have h1 := norm_sub_le (W - X k) (W - Z₀); have h2 := norm_add_le (W - Z₀) (Z₀ - X k)
    rw [show (W - X k) - (W - Z₀) = Z₀ - X k by ring] at h1
    rw [show (W - Z₀) + (Z₀ - X k) = W - X k by ring] at h2; exact ⟨by linarith, by linarith⟩
  have hcomp : ∀ k : Fin m,
      ‖U - X k‖ ^ (β k) ≤ 5 * (‖V - X k‖ + ‖Z₀ - X k‖) ^ (β k) := fun k ↦ by
    have hZk : 0 < ‖Z₀ - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ₀ ⟨k, h.symm⟩)
    obtain ⟨hUl, hUu⟩ := hpt U hU k; obtain ⟨hVl, hVu⟩ := hpt V hV k
    exact rpow_le_const_mul_rpow (by linarith) (by linarith) (by norm_num) (hβ k)
      (by linarith) (by linarith)
  exact (prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    fun k _ ↦ hcomp k).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])

private lemma near_arc_quot_le {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {r₀ c : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hr₀_pos : 0 < r₀) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁')
    (h_near : NearModBound X σ σ'Γ β r₀ c ω₁') (h_far : FarModBound X σ σ'Γ β r₀ c ω₁)
    {Z₀ S W T : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hSZ₀_pos : 0 < ‖S - Z₀‖) (hS_near : ‖S - Z₀‖ ≤ mathcalR X Z₀ / 8)
    (hW : W ∈ sphere (0 : ℂ) 1 \ cornerSet X) (hT : T ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hWT : W ≠ T) (hW_near : ‖W - Z₀‖ ≤ mathcalR X Z₀ / 8)
    (hT_near : ‖T - Z₀‖ ≤ mathcalR X Z₀ / 8) (hWT_le : ‖W - T‖ ≤ 2 * ‖S - Z₀‖) :
    let C_mod := max (14 / 3)
      (2 * (ω₁ 1 + ω₁' 1) / min (ω₁ ((3 / 16) * r₀)) (ω₁' ((3 / 16) * r₀)))
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
      cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
    ‖σ'Γ T - conformalQuot σ W T‖ ≤ (Real.pi / 2) * max c 0 * (15 : ℝ) ^ m * (C_mod * K_min) *
      ∏ j, (‖S - X j‖ + ‖Z₀ - X j‖) ^ (β j) := by
  intro C_mod K_min
  have hRZ₀_pos := (mathcalR_pos_iff hm Z₀).mpr hZ₀.2
  have hcm := cornerModulus_props X r₀ hω₁ hω₁' Z₀
  have hK_nn : 0 ≤ K_min :=
    le_min (div_nonneg (hcm.1 _ hSZ₀_pos).le (hcm.1 _ (half_pos hRZ₀_pos)).le) zero_le_one
  have hC_nn : 0 ≤ C_mod := (by norm_num : (0 : ℝ) ≤ 14 / 3).trans (le_max_left _ _)
  have hR_abs := abs_sub_le_iff.mp (norm_sub_le_mathcalR X Z₀ T)
  rw [norm_sub_rev Z₀ T] at hR_abs
  have hWT_tri : ‖W - T‖ ≤ ‖W - Z₀‖ + ‖T - Z₀‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_le (W - Z₀) (T - Z₀)
  have ⟨_, hba⟩ := boundary_arc_and_deriv_le_CM hm hX hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ hω₁ hω₁'
    h_near h_far hW hT (sphere_subset_closedBall hZ₀.1) hZ₀.2 hWT hSZ₀_pos
    (by linarith [hR_abs.1]) hWT_le (by linarith [hR_abs.1]) (fun h ↦ by linarith [hR_abs.2])
  have hprod := near_prod_le_sum_prod hβ hZ₀.2 (hW_near.trans (by linarith))
    (hS_near.trans (by linarith))
  have hpow : (3 : ℝ) ^ m * (5 : ℝ) ^ m = (15 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  exact (hba.trans (mul_le_mul_of_nonneg_left hprod (by positivity))).trans_eq
    (by rw [← hpow]; ring)

/-- **Repaired Lemma 9 (`\label{DiffDkNearZ0}` / `\eqref{IneqdifDZ0}`)**: under the hypotheses of
`exists_upper_bound_deriv_sub_conformalQuot`, the two-point difference of `conformalQuot` satisfies
the uniform modulus-of-continuity bound across `Z ∈ closedBall 0 1 \ cornerSet X` and boundary
pairs `Z₀, S ∈ sphere 0 1 \ cornerSet X` with `2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖`. -/
theorem exists_upper_bound_diff_conformalQuot
    {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ} {β : Fin m → ℝ} {r₀ c : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hr₀_pos : 0 < r₀) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c * ∏ j, ‖Z - X j‖ ^ (β j))
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) (hω₁'_sub : IsSubadditiveOnPos ω₁')
    (h_mod_near : ∀ Z₀ ∈ cornerNbhd (sphere (0 : ℂ) 1) r₀ X \ cornerSet X,
      ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ 0 Z₀) (mathcalR X Z₀ / 2) Z₀,
        ‖Complex.derivExt σ σ'Γ Z - Complex.derivExt σ σ'Γ Z₀‖ ≤
          c * (ω₁' ‖Z - Z₀‖ / ω₁' (mathcalR X Z₀ / 2)) * ∏ j, ‖Z - X j‖ ^ (β j))
    (h_mod_far : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r₀ X,
      ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ 0 Z₀) (mathcalR X Z₀ / 2) Z₀,
        ‖Complex.derivExt σ σ'Γ Z - Complex.derivExt σ σ'Γ Z₀‖ ≤
          c * (ω₁ ‖Z - Z₀‖ / ω₁ (mathcalR X Z₀ / 2)) * ∏ j, ‖Z - X j‖ ^ (β j)) :
    ∃ C > 0, ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
        ‖conformalQuot σ S Z - conformalQuot σ S Z₀‖ ≤
          C * (‖Z - Z₀‖ / ‖S - Z₀‖) *
            min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
                cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
            (∏ j, (‖S - X j‖ + ‖Z₀ - X j‖) ^ (β j) +
              ∏ j, (‖Z - X j‖ + ‖Z₀ - X j‖) ^ (β j)) := by
  have hω₁ : OmegaProps ω₁ := ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
  have hω₁' : OmegaProps ω₁' := ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_upper_bound_conformalQuot hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hβ h_deriv_bound
  let C_mod := max (14 / 3) (2 * (ω₁ 1 + ω₁' 1) / min (ω₁ ((3 / 16) * r₀)) (ω₁' ((3 / 16) * r₀)))
  let C_arc := (Real.pi / 2) * max c 0 * (15 : ℝ) ^ m * C_mod
  let C_rad := max c 0 * (15 : ℝ) ^ m * C_mod
  have hC_mod_nn : 0 ≤ C_mod := (by norm_num : (0 : ℝ) ≤ 14 / 3).trans (le_max_left _ _)
  have hC_arc_nn : 0 ≤ C_arc := by positivity
  have hC_rad_nn : 0 ≤ C_rad := by positivity
  refine ⟨8 * C₆ + 2 * (3 * C_arc + C_rad), by positivity, fun Z₀ hZ₀ Z hZ S hS h2 hSZ₀ ↦ ?_⟩
  rcases eq_or_ne Z Z₀ with rfl | hZZ₀
  · simp
  · have hRZ₀_pos := (mathcalR_pos_iff hm Z₀).mpr hZ₀.2
    have hcm := cornerModulus_props X r₀ hω₁ hω₁' Z₀
    have hZZ₀_pos : 0 < ‖Z - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hZZ₀)
    have hSZ₀_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀)
    have hSZ_low : ‖S - Z₀‖ / 2 ≤ ‖S - Z‖ := by
      have htri := norm_add_le (S - Z) (Z - Z₀)
      rw [show (S - Z) + (Z - Z₀) = S - Z₀ by ring] at htri; linarith
    have hSZ_pos : 0 < ‖S - Z‖ := by linarith
    have hSZ : S ≠ Z := sub_ne_zero.mp (norm_pos_iff.mp hSZ_pos)
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
      cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
    let P_SZ₀ := ∏ j, (‖S - X j‖ + ‖Z₀ - X j‖) ^ (β j)
    let P_ZZ₀ := ∏ j, (‖Z - X j‖ + ‖Z₀ - X j‖) ^ (β j)
    have hK_nn : 0 ≤ K_min :=
      le_min (div_nonneg (hcm.1 _ hSZ₀_pos).le (hcm.1 _ (half_pos hRZ₀_pos)).le) zero_le_one
    have hPSZ₀_nn : 0 ≤ P_SZ₀ := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    have hPZZ₀_nn : 0 ≤ P_ZZ₀ := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    have hrat_le : ‖(Z - Z₀) / (S - Z)‖ ≤ 2 * (‖Z - Z₀‖ / ‖S - Z₀‖) := by
      rw [norm_div, show 2 * (‖Z - Z₀‖ / ‖S - Z₀‖) = ‖Z - Z₀‖ / (‖S - Z₀‖ / 2) by ring]
      exact div_le_div_of_nonneg_left hZZ₀_pos.le (half_pos hSZ₀_pos) hSZ_low
    suffices hmid : ‖conformalQuot σ S Z₀ - conformalQuot σ Z₀ Z‖ ≤
        (4 * C₆ + (3 * C_arc + C_rad)) * K_min * (P_SZ₀ + P_ZZ₀) by
      rw [conformalQuot_sub_conformalQuot_eq σ hSZ hSZ₀ hZZ₀, norm_mul]
      exact (mul_le_mul hrat_le hmid (norm_nonneg _) (by positivity)).trans_eq (by ring)
    by_cases hfar : mathcalR X Z₀ / 8 ≤ ‖S - Z₀‖
    · have hq : (1 / 4 : ℝ) ≤ K_min := cornerModulus_min_ge_quarter r₀ hm hω₁ hω₁' hZ₀.2 hfar
      have h1_4K : 1 ≤ 4 * K_min := by linarith
      have hd1 : ‖conformalQuot σ S Z₀‖ ≤ C₆ * P_SZ₀ :=
        hC₆ Z₀ ⟨sphere_subset_closedBall hZ₀.1, hZ₀.2⟩ S hS hSZ₀
      have hd2 : ‖conformalQuot σ Z₀ Z‖ ≤ C₆ * P_ZZ₀ := by
        simpa only [P_ZZ₀, add_comm ‖Z₀ - X _‖] using hC₆ Z hZ Z₀ hZ₀ hZZ₀.symm
      calc ‖conformalQuot σ S Z₀ - conformalQuot σ Z₀ Z‖
          ≤ C₆ * 1 * (P_SZ₀ + P_ZZ₀) := (norm_sub_le _ _).trans (by linarith)
        _ ≤ C₆ * (4 * K_min) * (P_SZ₀ + P_ZZ₀) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1_4K hC₆_pos.le) (add_nonneg hPSZ₀_nn hPZZ₀_nn)
        _ ≤ (4 * C₆ + (3 * C_arc + C_rad)) * K_min * (P_SZ₀ + P_ZZ₀) := by
            rw [show C₆ * (4 * K_min) * (P_SZ₀ + P_ZZ₀) = 4 * C₆ * K_min * (P_SZ₀ + P_ZZ₀) by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hK_nn) (add_nonneg hPSZ₀_nn hPZZ₀_nn)
    · have hnear : ‖S - Z₀‖ < mathcalR X Z₀ / 8 := lt_of_not_ge hfar
      suffices h_ps : ‖conformalQuot σ S Z₀ - conformalQuot σ Z₀ Z‖ ≤
          (3 * C_arc + C_rad) * K_min * P_SZ₀ by
        exact h_ps.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPZZ₀_nn)
          (by positivity)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [hC₆_pos]) hK_nn)
            (add_nonneg hPSZ₀_nn hPZZ₀_nn)))
      have hA : ‖σ'Γ Z₀ - conformalQuot σ S Z₀‖ ≤ C_arc * K_min * P_SZ₀ := by
        have h := near_arc_quot_le hm hX hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ hω₁ hω₁'
          h_mod_near h_mod_far hZ₀ hSZ₀_pos hnear.le hS hZ₀ hSZ₀ hnear.le
          (by rw [sub_self, norm_zero]; linarith) (by linarith)
        dsimp only at h; exact h.trans_eq (by dsimp only [C_arc]; ring)
      have hB : ‖σ'Γ Z₀ - conformalQuot σ Z₀ Z‖ ≤ (2 * C_arc + C_rad) * K_min * P_SZ₀ := by
        by_cases hZ_sph : Z ∈ sphere (0 : ℂ) 1
        · rw [conformalQuot_symm σ Z₀ Z]
          have h := near_arc_quot_le hm hX hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ hω₁ hω₁'
            h_mod_near h_mod_far hZ₀ hSZ₀_pos hnear.le ⟨hZ_sph, hZ.2⟩ hZ₀ hZZ₀ (by linarith)
            (by rw [sub_self, norm_zero]; linarith) (by linarith)
          dsimp only at h
          have h' : ‖σ'Γ Z₀ - conformalQuot σ Z Z₀‖ ≤ C_arc * K_min * P_SZ₀ :=
            h.trans_eq (by dsimp only [C_arc]; ring)
          exact h'.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hK_nn) hPSZ₀_nn)
        · have hZ_ball : Z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_ne
            (mem_closedBall_zero_iff.mp hZ.1) (fun h ↦ hZ_sph (mem_sphere_zero_iff_norm.mpr h)))
          let Z' := nearestCirclePt Z
          have hZZ'_le : ‖Z - Z'‖ ≤ ‖Z - Z₀‖ := by
            have h1 : ‖Z₀‖ ≤ ‖Z - Z₀‖ + ‖Z‖ := by
              rw [norm_sub_rev Z Z₀]; simpa [sub_add_cancel] using norm_add_le (Z₀ - Z) Z
            rw [norm_sub_nearestCirclePt hZ.1]; rw [mem_sphere_zero_iff_norm.mp hZ₀.1] at h1
            linarith
          have hRZ_abs := abs_sub_le_iff.mp (norm_sub_le_mathcalR X Z₀ Z)
          rw [norm_sub_rev Z₀ Z] at hRZ_abs
          obtain ⟨hZ'_mem, hRZ'_low, hrad⟩ := radial_segment_deriv_sub_conformalQuot_le_omega
            hm hX hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont hβ hω₁ hω₁' h_mod_near h_mod_far
            ⟨hZ_ball, hZ.2⟩ (by linarith [hRZ_abs.1])
          have hZ'Z₀_le : ‖Z' - Z₀‖ ≤ 2 * ‖Z - Z₀‖ := by
            have htri := norm_sub_le (Z - Z₀) (Z - Z')
            rw [show (Z - Z₀) - (Z - Z') = Z' - Z₀ by ring] at htri; linarith
          have hRZ'_abs := abs_sub_le_iff.mp (norm_sub_le_mathcalR X Z₀ Z')
          rw [norm_sub_rev Z₀ Z'] at hRZ'_abs
          have hZZ'_ne : Z ≠ Z' := fun h ↦ by
            have h1 := mem_sphere_zero_iff_norm.mp hZ'_mem.1
            rw [show nearestCirclePt Z = Z from h.symm] at h1
            linarith [mem_ball_zero_iff.mp hZ_ball]
          have hZZ'_pos : 0 < ‖Z - Z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hZZ'_ne)
          have hω_rad := omega_ratio_le_cornerModulus_min hm hX hr₀_pos hω₁ hω₁' hZ'_mem.2
            (sphere_subset_closedBall hZ₀.1) hZ₀.2 (by linarith [hRZ'_abs.1])
            (fun h ↦ by linarith [hRZ'_abs.2]) hZZ'_pos hSZ₀_pos (by linarith)
            (by linarith [hRZ'_abs.1])
          dsimp only at hrad hω_rad
          have hprod_Z' := near_prod_le_sum_prod hβ hZ₀.2 (U := Z') (V := S)
            (by linarith) (by linarith)
          have hrad_bd : ‖σ'Γ Z' - conformalQuot σ Z' Z‖ ≤ C_rad * K_min * P_SZ₀ := by
            have hpow : (3 : ℝ) ^ m * (5 : ℝ) ^ m = (15 : ℝ) ^ m := by rw [← mul_pow]; norm_num
            exact (hrad.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω_rad
              (by positivity)) (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
              ).trans ((mul_le_mul_of_nonneg_left hprod_Z' (by positivity)).trans_eq
                (by dsimp only [C_rad]; rw [← hpow]; ring))
          rcases eq_or_ne Z' Z₀ with hZ'Z₀ | hZ'Z₀
          · rw [← hZ'Z₀]
            exact hrad_bd.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hK_nn) hPSZ₀_nn)
          · have harc1 : ‖σ'Γ Z₀ - conformalQuot σ Z' Z₀‖ ≤ C_arc * K_min * P_SZ₀ := by
              have h := near_arc_quot_le hm hX hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ hω₁ hω₁'
                h_mod_near h_mod_far hZ₀ hSZ₀_pos hnear.le hZ'_mem hZ₀ hZ'Z₀ (by linarith)
                (by rw [sub_self, norm_zero]; linarith) (by linarith)
              dsimp only at h; exact h.trans_eq (by dsimp only [C_arc]; ring)
            have harc2 : ‖σ'Γ Z' - conformalQuot σ Z₀ Z'‖ ≤ C_arc * K_min * P_SZ₀ := by
              have h := near_arc_quot_le hm hX hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ hω₁ hω₁'
                h_mod_near h_mod_far hZ₀ hSZ₀_pos hnear.le hZ₀ hZ'_mem hZ'Z₀.symm
                (by rw [sub_self, norm_zero]; linarith) (by linarith)
                (by rw [norm_sub_rev Z₀ Z']; linarith)
              dsimp only at h; exact h.trans_eq (by dsimp only [C_arc]; ring)
            have hq_id := conformalQuot_sub_conformalQuot_eq σ hZZ₀.symm hZ'Z₀.symm hZZ'_ne
            have hdiv1 : ‖(Z - Z') / (Z₀ - Z)‖ ≤ 1 := by
              rw [norm_div, norm_sub_rev Z₀ Z]; exact (div_le_one hZZ₀_pos).mpr hZZ'_le
            have hq_le : ‖conformalQuot σ Z₀ Z - conformalQuot σ Z₀ Z'‖ ≤
                ‖σ'Γ Z' - conformalQuot σ Z₀ Z'‖ + ‖σ'Γ Z' - conformalQuot σ Z' Z‖ := by
              rw [hq_id, norm_mul]
              refine ((mul_le_mul_of_nonneg_right hdiv1 (norm_nonneg _)).trans_eq
                (by rw [one_mul]; congr 1; ring)).trans
                ((norm_sub_le (σ'Γ Z' - conformalQuot σ Z' Z) _).trans_eq (add_comm _ _))
            have htri : ‖σ'Γ Z₀ - conformalQuot σ Z₀ Z‖ ≤
                ‖σ'Γ Z₀ - conformalQuot σ Z' Z₀‖ + ‖conformalQuot σ Z₀ Z - conformalQuot σ Z₀ Z'‖ :=
              by rw [conformalQuot_symm σ Z' Z₀, show σ'Γ Z₀ - conformalQuot σ Z₀ Z =
                  (σ'Γ Z₀ - conformalQuot σ Z₀ Z') - (conformalQuot σ Z₀ Z - conformalQuot σ Z₀ Z')
                  by ring]; exact norm_sub_le _ _
            linarith
      have htri : ‖conformalQuot σ S Z₀ - conformalQuot σ Z₀ Z‖ ≤
          ‖σ'Γ Z₀ - conformalQuot σ S Z₀‖ + ‖σ'Γ Z₀ - conformalQuot σ Z₀ Z‖ := by
        rw [show conformalQuot σ S Z₀ - conformalQuot σ Z₀ Z =
          (σ'Γ Z₀ - conformalQuot σ Z₀ Z) - (σ'Γ Z₀ - conformalQuot σ S Z₀) by ring]
        exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      linarith

/-- **Repaired Lemma 9, boundary component form (`\label{DiffDkNearZ0}` / `\eqref{IneqdifDZ0}`)**:
for boundary triples `Z₀, T, S ∈ sphere 0 1 \ cornerSet X` with `2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖` and
`S ≠ Z₀`, the component difference quotients `conformalQuotRe` and `conformalQuotIm` satisfy the
two-point modulus-of-continuity bound. -/
theorem exists_upper_bound_diff_conformalQuot_components_boundary
    {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ} {β : Fin m → ℝ} {r₀ c : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hr₀_pos : 0 < r₀) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c * ∏ j, ‖Z - X j‖ ^ (β j))
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) (hω₁'_sub : IsSubadditiveOnPos ω₁')
    (h_mod_near : ∀ Z₀ ∈ cornerNbhd (sphere (0 : ℂ) 1) r₀ X \ cornerSet X,
      ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ 0 Z₀) (mathcalR X Z₀ / 2) Z₀,
        ‖Complex.derivExt σ σ'Γ Z - Complex.derivExt σ σ'Γ Z₀‖ ≤
          c * (ω₁' ‖Z - Z₀‖ / ω₁' (mathcalR X Z₀ / 2)) * ∏ j, ‖Z - X j‖ ^ (β j))
    (h_mod_far : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r₀ X,
      ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ 0 Z₀) (mathcalR X Z₀ / 2) Z₀,
        ‖Complex.derivExt σ σ'Γ Z - Complex.derivExt σ σ'Γ Z₀‖ ≤
          c * (ω₁ ‖Z - Z₀‖ / ω₁ (mathcalR X Z₀ / 2)) * ∏ j, ‖Z - X j‖ ^ (β j)) :
    ∃ C > 0, ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
        ‖conformalQuotRe σ S T - conformalQuotRe σ S Z₀‖ +
            ‖conformalQuotIm σ S T - conformalQuotIm σ S Z₀‖ ≤
          C * (‖T - Z₀‖ / ‖S - Z₀‖) *
            min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
                cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
            (∏ j, (‖S - X j‖ + ‖Z₀ - X j‖) ^ (β j) +
              ∏ j, (‖T - X j‖ + ‖Z₀ - X j‖) ^ (β j)) := by
  obtain ⟨C₉, hC₉_pos, hC₉⟩ := exists_upper_bound_diff_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_upper_bound_conformalQuot hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hβ h_deriv_bound
  refine ⟨2 * C₉ + 2 * C₆, by positivity, fun Z₀ hZ₀ T hT S hS h2 hSZ₀ ↦ ?_⟩
  have hSZ₀_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀)
  let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
    cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
  let P_SZ₀ := ∏ j, (‖S - X j‖ + ‖Z₀ - X j‖) ^ (β j)
  let P_TZ₀ := ∏ j, (‖T - X j‖ + ‖Z₀ - X j‖) ^ (β j)
  have hPTZ₀_nn : 0 ≤ P_TZ₀ := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hB₂ : ‖(S * T)⁻¹‖ = 1 := by
    rw [norm_inv, norm_mul, mem_sphere_zero_iff_norm.mp hS.1, mem_sphere_zero_iff_norm.mp hT.1,
      mul_one, inv_one]
  have halg : ‖conformalQuotRe σ S T - conformalQuotRe σ S Z₀‖ +
      ‖conformalQuotIm σ S T - conformalQuotIm σ S Z₀‖ ≤
      2 * ‖conformalQuot σ S T - conformalQuot σ S Z₀‖ +
        ‖conformalQuot σ S Z₀‖ * ‖T - Z₀‖ := by
    rw [norm_sub_rev (conformalQuotRe σ S T), norm_sub_rev (conformalQuotIm σ S T),
      conformalQuotRe_eq_of_mem_sphere σ hS.1 hZ₀.1, conformalQuotRe_eq_of_mem_sphere σ hS.1 hT.1,
      conformalQuotIm_eq_of_mem_sphere σ hS.1 hZ₀.1, conformalQuotIm_eq_of_mem_sphere σ hS.1 hT.1]
    refine (norm_unit_conj_pair_sub_le hB₂).trans_eq ?_
    rw [norm_sub_rev (conformalQuot σ S Z₀),
      norm_mul_inv_sub_mul_inv_of_mem_sphere hS.1 hZ₀.1 hT.1, norm_sub_rev Z₀ T]
  have hd_diff := hC₉ Z₀ hZ₀ T ⟨sphere_subset_closedBall hT.1, hT.2⟩ S hS h2 hSZ₀
  have hd_Z₀ : ‖conformalQuot σ S Z₀‖ ≤ C₆ * (P_SZ₀ + P_TZ₀) :=
    (hC₆ Z₀ ⟨sphere_subset_closedBall hZ₀.1, hZ₀.2⟩ S hS hSZ₀).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPTZ₀_nn) hC₆_pos.le)
  have hSZ₀_bd : ‖S - Z₀‖ ≤ 2 * K_min := norm_sub_le_two_mul_cornerModulus_min r₀ hm hX
    ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩ ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ hS.1 hZ₀ hSZ₀
  have hTZ₀_bd : ‖T - Z₀‖ ≤ (‖T - Z₀‖ / ‖S - Z₀‖) * (2 * K_min) := by
    nth_rw 1 [← div_mul_cancel₀ ‖T - Z₀‖ hSZ₀_pos.ne']
    exact mul_le_mul_of_nonneg_left hSZ₀_bd (div_nonneg (norm_nonneg (T - Z₀)) hSZ₀_pos.le)
  calc ‖conformalQuotRe σ S T - conformalQuotRe σ S Z₀‖ +
        ‖conformalQuotIm σ S T - conformalQuotIm σ S Z₀‖
      ≤ 2 * (C₉ * (‖T - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_TZ₀)) +
          (C₆ * (P_SZ₀ + P_TZ₀)) * ((‖T - Z₀‖ / ‖S - Z₀‖) * (2 * K_min)) :=
        halg.trans (add_le_add (mul_le_mul_of_nonneg_left hd_diff zero_le_two)
          (mul_le_mul hd_Z₀ hTZ₀_bd (norm_nonneg (T - Z₀)) (by positivity)))
    _ = (2 * C₉ + 2 * C₆) * (‖T - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_TZ₀) := by ring

end Papers.arxiv_2504_17351
