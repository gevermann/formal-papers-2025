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

public import Papers.arxiv_2504_17351.ConformalQuotients

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conformal Quotient Modulus Bounds and Component Counterexamples

This module formalizes the corner-distance bounds, literal component-quotient counterexamples, and
modulus-of-continuity estimates for `σ'Γ(S) - d(S, Z)` in Section 3.2 of S. V. Gryshchuk and
S. A. Plaksa, "A hypercomplex method for solving piecewise continuous biharmonic problem in domains
with corner points" (`arXiv:2504.17351v1`), proved under standard Lean axioms.

## Main declarations

* `exists_lower_bound_sub_corner`, `exists_upper_bound_sub_corner`: lower and upper corner-distance
  bounds `C₁ * ‖Z - X j‖ ^ (β j + 1) ≤ ‖σ Z - σ (X j)‖ ≤ C₂ * ‖Z - X j‖ ^ (β j + 1)`.
* `witness_id_satisfies_hypotheses`, `not_lemma8_literal_component_quotient`,
  `not_lemma9_literal_component_quotient`: explicit unit-disk counterexamples (`σ = id`, `X₀ = -1`,
  `β₀ = 0`, `r₀ = 1/8`, `ω₁ = ω₁' = η ↦ √(min η 1)`) refuting the literal component-quotient
  statements (`Errata 1` and `2`).
* `exists_upper_bound_deriv_sub_conformalQuot`,
  `exists_upper_bound_circleDeriv_sub_conformalQuot_components`: complex and boundary-component
  repairs of `\label{relatSigCoTLow2}` (`\eqref{Lemm8MainOts}`).

## Source correspondence & errata

Formalizes `\label{relatSigCoTLow2}` (`\eqref{Lemm8MainOts}`), the counterexamples for
`\label{relatSigCoTLow2}`–`\label{DiffDkNearZ0}` (`Errata 1` and `2`, since harmonic components
`σ_k` have distinct radial and tangential boundary limits), and the corner growth bounds used in
Section 4 (`\eqref{varphiNearXj}`) of `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

/-! ### Section 1: Lower and Upper Bounds near Corner Points and Shared Geometry Helpers -/
section CornerBounds

lemma prod_le_prod_nn' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma tendsto_finset_prod' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma exists_norm_sub_eq_mathcalR {m : ℕ} (hm : 0 < m) (X : Fin m → ℂ) (Z : ℂ) :
    ∃ j : Fin m, mathcalR X Z = ‖Z - X j‖ := by
  by_contra h; push Not at h
  have hnot : Z ∉ cornerNbhd {Z} (mathcalR X Z) X := fun hmem ↦ by
    obtain ⟨j, _, hj⟩ := mem_cornerNbhd_iff.mp hmem
    exact h j (le_antisymm (mathcalR_le_norm_sub X Z j) hj)
  exact lt_irrefl _ (lt_mathcalR_of_mem_sdiff_cornerNbhd hm ⟨Set.mem_singleton Z, hnot⟩)

private lemma norm_circleMap_sub_one_eq (t : ℝ) :
    ‖circleMap 0 1 t - 1‖ = 2 * |Real.sin (t / 2)| := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.norm_eq_sqrt_sq_add_sq, sub_re,
    Complex.exp_ofReal_mul_I_re, one_re, sub_im, Complex.exp_ofReal_mul_I_im, one_im, sub_zero]
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at h2
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    simpa [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2)
  rw [show (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 by
    rw [hcos, hsin]; simp only [mul_pow, sq_abs]; nlinarith [Real.cos_sq_add_sin_sq (t / 2)],
    Real.sqrt_sq (by positivity)]

private lemma norm_circleMap_sub_eq {φ θ : ℝ} :
    ‖circleMap 0 1 θ - circleMap 0 1 φ‖ = 2 * |Real.sin ((θ - φ) / 2)| := by
  rw [show circleMap 0 1 θ - circleMap 0 1 φ = circleMap 0 1 φ * (circleMap 0 1 (θ - φ) - 1) by
    simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_sub, sub_mul, mul_sub,
      mul_one, ← Complex.exp_add]; ring_nf,
    norm_mul, norm_circleMap_zero, abs_one, one_mul, norm_circleMap_sub_one_eq]

private lemma norm_circleMap_sub_le' (θ φ : ℝ) : ‖circleMap 0 1 θ - circleMap 0 1 φ‖ ≤ |θ - φ| := by
  simpa [dist_eq_norm, Real.dist_eq] using (lipschitzWith_circleMap 0 1).dist_le_mul θ φ

private lemma two_div_pi_mul_abs_le_norm_circleMap_sub' {θ φ : ℝ} (h : |θ - φ| ≤ Real.pi) :
    (2 / Real.pi) * |θ - φ| ≤ ‖circleMap 0 1 θ - circleMap 0 1 φ‖ := by
  rw [norm_circleMap_sub_eq]
  have hhalf : |(θ - φ) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsin : (2 / Real.pi) * |(θ - φ) / 2| ≤ |Real.sin ((θ - φ) / 2)| := by
    rcases le_total 0 ((θ - φ) / 2) with hnn | hnp
    · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn
        (by rw [abs_of_nonneg hnn] at hhalf; linarith [Real.pi_pos]))]
      exact Real.mul_le_sin hnn (by rwa [abs_of_nonneg hnn] at hhalf)
    · have hn : 0 ≤ -((θ - φ) / 2) := neg_nonneg.mpr hnp
      rw [abs_of_nonpos hnp, ← abs_neg, ← Real.sin_neg, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hn
          (by rw [abs_of_nonpos hnp] at hhalf; linarith [Real.pi_pos]))]
      exact Real.mul_le_sin hn (by rwa [abs_of_nonpos hnp] at hhalf)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin; linarith

private lemma circleMap_arg_eq {Z : ℂ} (hZ : Z ∈ sphere (0 : ℂ) 1) : circleMap 0 1 Z.arg = Z := by
  simpa [circleMap_zero, mem_sphere_zero_iff_norm.mp hZ] using Complex.norm_mul_exp_arg_mul_I Z

private lemma exists_corner_approach_tendsto {m : ℕ} {X : Fin m → ℂ} {σ : ℂ → ℂ}
    {β : Fin m → ℝ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1)) (hR₀_pos : 0 < mathcalR0 X)
    (j : Fin m) {Z : ℂ} (hZ : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X) :
    let L_exc := ∏ k : Fin m, min (min ((mathcalR0 X) ^ (β k)) (4 ^ (β k))) 1
    let U_exc := ∏ k : Fin m, max (max ((mathcalR0 X) ^ (β k)) (4 ^ (β k))) 1
    (L_exc ≤ ∏ k ∈ Finset.univ.erase j, (‖X j - X k‖ + ‖Z - X k‖) ^ (β k) ∧
      ∏ k ∈ Finset.univ.erase j, (‖X j - X k‖ + ‖Z - X k‖) ^ (β k) ≤ U_exc) ∧
    ∃ S : ℝ → ℂ, (∀ᶠ t in 𝓝[>] (0 : ℝ), S t ∈ sphere (0 : ℂ) 1 \ cornerSet X ∧ S t ≠ Z) ∧
      Tendsto (fun t : ℝ ↦ ∏ k, (‖S t - X k‖ + ‖Z - X k‖) ^ (β k))
        (𝓝[>] 0) (𝓝 (∏ k, (‖X j - X k‖ + ‖Z - X k‖) ^ (β k))) ∧
      Tendsto (fun t : ℝ ↦ ‖conformalQuot σ (S t) Z‖)
        (𝓝[>] 0) (𝓝 (‖σ (X j) - σ Z‖ / ‖X j - Z‖)) := by
  intro L_exc U_exc
  have hbd : ∀ k ∈ Finset.univ.erase j,
      min (min ((mathcalR0 X) ^ (β k)) (4 ^ (β k))) 1 ≤ (‖X j - X k‖ + ‖Z - X k‖) ^ (β k) ∧
      (‖X j - X k‖ + ‖Z - X k‖) ^ (β k) ≤ max (max ((mathcalR0 X) ^ (β k)) (4 ^ (β k))) 1 :=
    fun k hk ↦ by
      have hlow : mathcalR0 X ≤ ‖X j - X k‖ + ‖Z - X k‖ := by
        linarith [mathcalR0_le_dist X (Finset.mem_erase.mp hk).1.symm, norm_nonneg (Z - X k)]
      have hup : ‖X j - X k‖ + ‖Z - X k‖ ≤ 4 := by
        linarith [mem_sphere_zero_iff_norm.mp (hX j), mem_sphere_zero_iff_norm.mp (hX k),
          mem_closedBall_zero_iff.mp hZ.1, norm_sub_le (X j) (X k), norm_sub_le Z (X k)]
      rcases le_total 0 (β k) with hβ0 | hβ0
      · exact ⟨(min_le_left _ _).trans ((min_le_left _ _).trans (Real.rpow_le_rpow hR₀_pos.le
            hlow hβ0)), ((Real.rpow_le_rpow (by positivity) hup hβ0).trans
            (le_max_right _ _)).trans (le_max_left _ _)⟩
      · exact ⟨(min_le_left _ _).trans ((min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos
            (by linarith) hup hβ0)), ((Real.rpow_le_rpow_of_nonpos hR₀_pos hlow hβ0).trans
            (le_max_left _ _)).trans (le_max_left _ _)⟩
  have hL_le : L_exc ≤ ∏ k ∈ Finset.univ.erase j, (‖X j - X k‖ + ‖Z - X k‖) ^ (β k) := by
    dsimp only [L_exc]; rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    have hnn : ∀ k, 0 ≤ min (min ((mathcalR0 X) ^ (β k)) (4 ^ (β k))) 1 := fun k ↦ (lt_min
      (lt_min (Real.rpow_pos_of_pos hR₀_pos _) (Real.rpow_pos_of_pos (by norm_num) _))
      zero_lt_one).le
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun k _ ↦ hnn k) (min_le_right _ _)).trans
      (prod_le_prod_nn' _ (fun k _ ↦ hnn k) fun k hk ↦ (hbd k hk).1)
  have hU_ge : ∏ k ∈ Finset.univ.erase j, (‖X j - X k‖ + ‖Z - X k‖) ^ (β k) ≤ U_exc := by
    refine (prod_le_prod_nn' _ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      fun k hk ↦ (hbd k hk).2).trans ?_
    dsimp only [U_exc]; rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)) (le_max_right _ _)
  have hZX_pos : 0 < ‖Z - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ.2 ⟨j, h.symm⟩)
  let θ₀ : ℝ := (X j).arg; have hθ₀ : circleMap 0 1 θ₀ = X j := circleMap_arg_eq (hX j)
  let S : ℝ → ℂ := fun t ↦ circleMap 0 1 (θ₀ + t)
  have hS_lim : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 (X j)) := by
    have hc : Continuous S := (continuous_circleMap 0 1).comp (continuous_const.add continuous_id)
    rw [← hθ₀]; simpa [S] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  let δ : ℝ := min (min 1 (mathcalR0 X / 2)) (‖Z - X j‖ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min one_pos (half_pos hR₀_pos)) (half_pos hZX_pos)
  refine ⟨⟨hL_le, hU_ge⟩, S, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    have ht_pos := ht.1; have ht_lt_1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have ht_lt_R := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have ht_lt_Z := ht.2.trans_le (min_le_right _ _)
    have hSX_up : ‖S t - X j‖ ≤ t := by
      rw [← hθ₀]; simpa [S, add_sub_cancel_left, abs_of_pos ht_pos] using
        norm_circleMap_sub_le' (θ₀ + t) θ₀
    have hSX_low : (2 / Real.pi) * t ≤ ‖S t - X j‖ := by
      rw [← hθ₀]; simpa [S, add_sub_cancel_left, abs_of_pos ht_pos] using
        two_div_pi_mul_abs_le_norm_circleMap_sub' (θ := θ₀ + t) (φ := θ₀)
          (by rw [add_sub_cancel_left, abs_of_pos ht_pos]; linarith [Real.pi_gt_three])
    have hSX_pos : 0 < ‖S t - X j‖ := lt_of_lt_of_le (by positivity) hSX_low
    have hS_not : S t ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
      rcases eq_or_ne k j with rfl | hkj
      · rw [hk, sub_self, norm_zero] at hSX_pos; exact lt_irrefl 0 hSX_pos
      · have hdist := mathcalR0_le_dist X hkj.symm; rw [hk, norm_sub_rev] at hdist; linarith
    exact ⟨⟨circleMap_mem_sphere 0 zero_le_one _, hS_not⟩, fun h ↦ by rw [h] at hSX_up; linarith⟩
  · refine tendsto_finset_prod' Finset.univ fun k _ ↦ (((hS_lim.sub tendsto_const_nhds).norm).add
      tendsto_const_nhds).rpow tendsto_const_nhds (Or.inl ?_)
    rcases eq_or_ne k j with rfl | hkj
    · linarith [norm_nonneg (X k - X k)]
    · linarith [mathcalR0_le_dist X hkj.symm, norm_nonneg (Z - X k)]
  · have hS_in := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hS_lim
      (Filter.Eventually.of_forall fun _ ↦ circleMap_mem_closedBall 0 zero_le_one _)
    have hσ_lim := (hσ_cont (X j) (sphere_subset_closedBall (hX j))).tendsto.comp hS_in
    have hdiv : Tendsto (fun t ↦ ‖σ (S t) - σ Z‖ / ‖S t - Z‖) (𝓝[>] 0)
        (𝓝 (‖σ (X j) - σ Z‖ / ‖X j - Z‖)) :=
      (((hσ_lim.sub tendsto_const_nhds).norm).div ((hS_lim.sub tendsto_const_nhds).norm)
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ.2 ⟨j, h⟩))).congr fun _ ↦ rfl
    simpa only [conformalQuot_apply, norm_div] using hdiv

/-- **Corner-distance lower bound**: taking `S → X j` along `sphere 0 1 \ cornerSet X` in
`exists_lower_bound_conformalQuot` yields `C * ‖Z - X j‖ ^ (β j + 1) ≤ ‖σ Z - σ (X j)‖`. -/
theorem exists_lower_bound_sub_corner {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {r₀ c : ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1)) (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hc : 0 < c)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall 0 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere 0 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖) :
    ∃ C > 0, ∀ j : Fin m, ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      C * ‖Z - X j‖ ^ (β j + 1) ≤ ‖σ Z - σ (X j)‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_lower_bound_conformalQuot hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc h_loc_low
  have hR₀_pos : 0 < mathcalR0 X := by linarith
  let L_exc : ℝ := ∏ k : Fin m, min (min ((mathcalR0 X) ^ (β k)) (4 ^ (β k))) 1
  have hL_pos : 0 < L_exc := Finset.prod_pos fun k _ ↦ lt_min
    (lt_min (Real.rpow_pos_of_pos hR₀_pos _) (Real.rpow_pos_of_pos (by norm_num) _)) zero_lt_one
  refine ⟨C₀ * L_exc, mul_pos hC₀_pos hL_pos, fun j Z hZ ↦ ?_⟩
  have hZX_pos : 0 < ‖Z - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ.2 ⟨j, h.symm⟩)
  obtain ⟨⟨hL_le, _⟩, S, hS_ev, hlim_prod, hlim_rhs⟩ :=
    exists_corner_approach_tendsto hX hσ_cont hR₀_pos j hZ
  have hle_lim := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hlim_prod) hlim_rhs
    (hS_ev.mono fun t ht ↦ hC₀ Z hZ (S t) ht.1 ht.2)
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (‖X j - X k‖ + ‖Z - X k‖) ^ (β k))
    (Finset.mem_univ j), sub_self, norm_zero, zero_add] at hle_lim
  have hprod_ge : L_exc * ‖Z - X j‖ ^ (β j) ≤
      ‖Z - X j‖ ^ (β j) * ∏ k ∈ Finset.univ.erase j, (‖X j - X k‖ + ‖Z - X k‖) ^ (β k) := by
    rw [mul_comm L_exc]; exact mul_le_mul_of_nonneg_left hL_le (Real.rpow_nonneg hZX_pos.le _)
  have hmul := (mul_le_mul_of_nonneg_left hprod_ge hC₀_pos.le).trans hle_lim
  calc (C₀ * L_exc) * ‖Z - X j‖ ^ (β j + 1) = (C₀ * (L_exc * ‖Z - X j‖ ^ (β j))) * ‖Z - X j‖ := by
          rw [Real.rpow_add_one hZX_pos.ne']; ring
    _ ≤ (‖σ (X j) - σ Z‖ / ‖X j - Z‖) * ‖Z - X j‖ := mul_le_mul_of_nonneg_right hmul hZX_pos.le
    _ = ‖σ Z - σ (X j)‖ := by
        rw [norm_sub_rev (σ (X j)), norm_sub_rev (X j), div_mul_cancel₀ _ hZX_pos.ne']

/-- **Corner-distance upper bound**: taking `S → X j` along `sphere 0 1 \ cornerSet X` in
`exists_upper_bound_conformalQuot` yields `‖σ Z - σ (X j)‖ ≤ C * ‖Z - X j‖ ^ (β j + 1)` across
`closedBall 0 1`. -/
theorem exists_upper_bound_sub_corner {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {c : ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (hσ'_bd : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c * ∏ j, ‖Z - X j‖ ^ (β j)) :
    ∃ C > 0, ∀ j : Fin m, ∀ Z ∈ closedBall (0 : ℂ) 1,
      ‖σ Z - σ (X j)‖ ≤ C * ‖Z - X j‖ ^ (β j + 1) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_upper_bound_conformalQuot hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hβ hσ'_bd
  let U_exc : ℝ := ∏ k : Fin m, max (max ((mathcalR0 X) ^ (β k)) (4 ^ (β k))) 1
  have hU_pos : 0 < U_exc := Finset.prod_pos fun _ _ ↦ zero_lt_one.trans_le (le_max_right _ _)
  have h_sdiff : ∀ j : Fin m, ∀ W ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖σ W - σ (X j)‖ ≤ (C₀ * U_exc) * ‖W - X j‖ ^ (β j + 1) := fun j W hW ↦ by
    have hWX_pos : 0 < ‖W - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hW.2 ⟨j, h.symm⟩)
    obtain ⟨⟨_, hU_ge⟩, S, hS_ev, hlim_prod, hlim_lhs⟩ :=
      exists_corner_approach_tendsto hX hσ_cont (mathcalR0_pos hX_inj) j hW
    have hle_lim := le_of_tendsto_of_tendsto hlim_lhs (tendsto_const_nhds.mul hlim_prod)
      (hS_ev.mono fun t ht ↦ hC₀ W hW (S t) ht.1 ht.2)
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (‖X j - X k‖ + ‖W - X k‖) ^ (β k))
      (Finset.mem_univ j), sub_self, norm_zero, zero_add] at hle_lim
    have hprod_le : ‖W - X j‖ ^ (β j) *
        ∏ k ∈ Finset.univ.erase j, (‖X j - X k‖ + ‖W - X k‖) ^ (β k) ≤
        U_exc * ‖W - X j‖ ^ (β j) := by
      rw [mul_comm U_exc]; exact mul_le_mul_of_nonneg_left hU_ge (Real.rpow_nonneg hWX_pos.le _)
    have hmul := hle_lim.trans (mul_le_mul_of_nonneg_left hprod_le hC₀_pos.le)
    calc ‖σ W - σ (X j)‖ = (‖σ (X j) - σ W‖ / ‖X j - W‖) * ‖W - X j‖ := by
          rw [norm_sub_rev (σ W), norm_sub_rev W,
            div_mul_cancel₀ _ (by rw [norm_sub_rev]; exact hWX_pos.ne')]
      _ ≤ (C₀ * (U_exc * ‖W - X j‖ ^ (β j))) * ‖W - X j‖ :=
          mul_le_mul_of_nonneg_right hmul hWX_pos.le
      _ = (C₀ * U_exc) * ‖W - X j‖ ^ (β j + 1) := by rw [Real.rpow_add_one hWX_pos.ne']; ring
  refine ⟨C₀ * U_exc, mul_pos hC₀_pos hU_pos, fun j Z hZ ↦ ?_⟩
  let W : ℝ → ℂ := fun r ↦ (r : ℂ) * Z
  have hW_mem : ∀ r ∈ Ioo (0 : ℝ) 1, W r ∈ closedBall (0 : ℂ) 1 \ cornerSet X := fun r hr ↦ by
    have hlt : ‖W r‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      nlinarith [mem_closedBall_zero_iff.mp hZ, hr.1, hr.2]
    exact ⟨mem_closedBall_zero_iff.mpr hlt.le, fun ⟨k, hk⟩ ↦ by
      have h1 := mem_sphere_zero_iff_norm.mp (hX k); rw [hk] at h1; linarith⟩
  have hc : Continuous W := Complex.continuous_ofReal.mul continuous_const
  have hW_lim : Tendsto W (𝓝[<] 1) (𝓝 Z) := by
    simpa [W] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hW_in := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hW_lim
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact (hW_mem r hr).1)
  exact le_of_tendsto_of_tendsto ((((hσ_cont Z hZ).tendsto.comp hW_in).sub tendsto_const_nhds).norm)
    (tendsto_const_nhds.mul (((hW_lim.sub tendsto_const_nhds).norm).rpow tendsto_const_nhds
      (Or.inr (by linarith [(hβ j).1]))))
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact h_sdiff j (W r) (hW_mem r hr))

end CornerBounds

/-! ### Section 2: Counterexamples to Literal Component-Quotient Statements (Errata 1–2) -/

section Counterexamples

private abbrev idModulus (η : ℝ) : ℝ := Real.sqrt (min η 1)

private lemma idModulus_pos {η : ℝ} (hη : 0 < η) : 0 < idModulus η :=
  Real.sqrt_pos.mpr (lt_min hη one_pos)

private lemma idModulus_mono : MonotoneOn idModulus (Ioi 0) := fun _ _ _ _ h ↦
  Real.sqrt_le_sqrt (min_le_min_right 1 h)

private lemma idModulus_sub : IsSubadditiveOnPos idModulus := fun η₁ hη₁ η₂ hη₂ ↦ by
  have hmin : min (η₁ + η₂) 1 ≤ min η₁ 1 + min η₂ 1 := by
    rcases le_total η₁ 1 with h1 | h1 <;> rcases le_total η₂ 1 with h2 | h2
    · exact (min_le_left _ _).trans (by rw [min_eq_left h1, min_eq_left h2])
    · exact (min_le_right _ _).trans (by rw [min_eq_right h2]; linarith [le_min hη₁.le zero_le_one])
    · exact (min_le_right _ _).trans (by rw [min_eq_right h1]; linarith [le_min hη₂.le zero_le_one])
    · exact (min_le_right _ _).trans (by rw [min_eq_right h1, min_eq_right h2]; norm_num)
  refine (Real.sqrt_le_sqrt hmin).trans ?_
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (min η₁ 1) + Real.sqrt (min η₂ 1)),
    add_sq, Real.sq_sqrt (le_min hη₁.le zero_le_one), Real.sq_sqrt (le_min hη₂.le zero_le_one)]
  exact Real.sqrt_le_sqrt
    (by linarith [mul_nonneg (Real.sqrt_nonneg (min η₁ 1)) (Real.sqrt_nonneg (min η₂ 1))])

private lemma mathcalR_neg_one_eq (Z : ℂ) : mathcalR (fun _ : Fin 1 ↦ (-1 : ℂ)) Z = ‖Z + 1‖ := by
  obtain ⟨j, hj⟩ := exists_norm_sub_eq_mathcalR zero_lt_one (fun _ : Fin 1 ↦ (-1 : ℂ)) Z
  fin_cases j; simpa [sub_neg_eq_add] using hj

/-- **Positive witness verification for Errata 1 and 2**: on `closedBall 0 1` with `X₀ = -1`,
`σ = id`, `σ'Γ = 1`, `β₀ = 0`, `r₀ = 1/8`, and `ω₁ = ω₁' = η ↦ √(min η 1)`, every standing and
local hypothesis of `\label{relatSigCoTLow2}` and `\label{DiffDkNearZ0}` is satisfied. -/
theorem witness_id_satisfies_hypotheses :
    let X : Fin 1 → ℂ := fun _ ↦ (-1 : ℂ)
    let σ : ℂ → ℂ := id; let σ'Γ : ℂ → ℂ := fun _ ↦ (1 : ℂ)
    let β : Fin 1 → ℝ := fun _ ↦ (0 : ℝ); let r₀ : ℝ := 1 / 8
    let ω : ℝ → ℝ := fun η ↦ Real.sqrt (min η 1)
    (∀ j, X j ∈ sphere (0 : ℂ) 1) ∧ Function.Injective X ∧
    ContinuousOn σ (closedBall (0 : ℂ) 1) ∧ DifferentiableOn ℂ σ (ball (0 : ℂ) 1) ∧
    Set.InjOn σ (closedBall (0 : ℂ) 1) ∧
    (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T) ∧
    ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X) ∧
    (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0) ∧
    (0 < r₀ ∧ r₀ < mathcalR0 X / 4) ∧ (∀ j, β j ∈ Ioc (-1 : ℝ) 1) ∧
    (∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ 1 * ∏ j, ‖Z - X j‖ ^ (β j)) ∧
    (∀ η > 0, 0 < ω η) ∧ MonotoneOn ω (Ioi 0) ∧ IsSubadditiveOnPos ω ∧
    (∀ η > 0, ω η ≤ 1) ∧ IntegrableOn (fun η ↦ ω η / η) (Ioc 0 1) ∧
    (∀ Z₀ ∈ cornerNbhd (sphere (0 : ℂ) 1) r₀ X \ cornerSet X,
      ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ 0 Z₀) (mathcalR X Z₀ / 2) Z₀,
        ‖Complex.derivExt σ σ'Γ Z - Complex.derivExt σ σ'Γ Z₀‖ ≤
          1 * (ω ‖Z - Z₀‖ / ω (mathcalR X Z₀ / 2)) * ∏ j, ‖Z - X j‖ ^ (β j)) ∧
    (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r₀ X,
      ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ 0 Z₀) (mathcalR X Z₀ / 2) Z₀,
        ‖Complex.derivExt σ σ'Γ Z - Complex.derivExt σ σ'Γ Z₀‖ ≤
          1 * (ω ‖Z - Z₀‖ / ω (mathcalR X Z₀ / 2)) * ∏ j, ‖Z - X j‖ ^ (β j)) := by
  dsimp only
  have hderivExt : ∀ z : ℂ, Complex.derivExt id (fun _ ↦ (1 : ℂ)) z = 1 := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [Complex.derivExt_of_mem_ball hz]; simp
    · exact Complex.derivExt_of_notMem_ball hz
  have hdini : IntegrableOn (fun η ↦ Real.sqrt (min η 1) / η) (Ioc 0 1) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))).congr_fun
      (fun η hη ↦ ?_) measurableSet_Ioc
    rw [min_eq_left hη.2, Real.sqrt_eq_rpow]
    simpa [Real.rpow_one] using (show η ^ (-1 / 2 : ℝ) = η ^ (1 / 2 : ℝ) / η ^ (1 : ℝ) by
      rw [← Real.rpow_sub hη.1]; norm_num)
  refine ⟨fun _ ↦ by simp, fun a b _ ↦ Subsingleton.elim a b, continuousOn_id,
    differentiableOn_id, Set.injOn_id _, fun T _ ↦ hasDerivWithinAt_id T _, continuousOn_const,
    fun _ _ ↦ one_ne_zero, ⟨by norm_num, by rw [mathcalR0_of_le_one _ le_rfl]; norm_num⟩,
    fun _ ↦ by norm_num, fun Z _ ↦ by simp [hderivExt Z], fun η hη ↦ idModulus_pos hη,
    idModulus_mono, idModulus_sub, fun η _ ↦ Real.sqrt_le_one.mpr (min_le_right _ _), hdini,
    fun Z₀ _ Z _ ↦ ?_, fun Z₀ _ Z _ ↦ ?_⟩ <;>
  · rw [hderivExt Z, hderivExt Z₀, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))) (by simp)

private lemma witness_id_one_and_arc (θ : ℝ) (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 4) :
    let X : Fin 1 → ℂ := fun _ ↦ (-1 : ℂ)
    let S : ℂ := circleMap 0 1 θ; let s : ℝ := Real.sin (θ / 2)
    ((1 : ℂ) ∈ sphere (0 : ℂ) 1 \ cornerSet X) ∧ (mathcalR X 1 = 2) ∧
    (∀ η : ℝ, cornerModulus X (1 / 8) idModulus idModulus 1 η = 2 * idModulus η) ∧
    (S ∈ sphere (0 : ℂ) 1 \ cornerSet X) ∧
    (0 < s ∧ s ≤ θ / 2 ∧ ‖S - 1‖ = 2 * s ∧ ‖S - 1‖ ≤ θ ∧ S ≠ 1 ∧
      ‖conformalQuotRe id S 1‖ ≤ s) := by
  intro X S s
  have h1_mem : (1 : ℂ) ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
    ⟨mem_sphere_zero_iff_norm.mpr (by norm_num), fun ⟨_, h⟩ ↦ by
      have := congrArg Complex.re h; norm_num at this⟩
  have hR1 : mathcalR X 1 = 2 := by
    rw [mathcalR_neg_one_eq]; norm_num [show (1 : ℂ) + 1 = 2 by ring]
  have hmod1 : ∀ η : ℝ, cornerModulus X (1 / 8) idModulus idModulus 1 η = 2 * idModulus η :=
    fun η ↦ by
      rw [cornerModulus_of_gt (X := X) (r₀ := 1 / 8) idModulus idModulus (by rw [hR1]; norm_num)]
      ring
  have hs_pos : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hs_le : s ≤ θ / 2 := by simpa [s, abs_of_pos hs_pos] using Real.sin_le (by positivity)
  have hS_norm : ‖S - 1‖ = 2 * s := by rw [norm_circleMap_sub_one_eq, abs_of_pos hs_pos]
  have hS_le : ‖S - 1‖ ≤ θ := by
    simpa [S, circleMap_zero, abs_of_pos hθ] using norm_circleMap_sub_le' θ 0
  have hS_ne : S ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (by rw [hS_norm]; positivity))
  have hS_not : S ∉ cornerSet X := fun ⟨_, h⟩ ↦ by
    have : ‖S - 1‖ = 2 := by rw [← h]; norm_num [show (-1 : ℂ) - 1 = -2 by ring]
    linarith
  have hqRe : ‖conformalQuotRe id S 1‖ ≤ s := by
    rw [conformalQuotRe_apply, conformalRe_apply, conformalRe_apply, id_eq, id_eq, norm_div,
      Complex.norm_real, Real.norm_eq_abs, hS_norm]
    have hre : S.re - (1 : ℂ).re = -2 * s ^ 2 := by
      have hcos := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hcos
      simp only [S, circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re,
        Complex.one_re]; linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    rw [hre, abs_of_nonpos (by nlinarith [sq_nonneg s])]
    linarith [show -(-2 * s ^ 2) / (2 * s) = s from (by field_simp [hs_pos.ne'])]
  exact ⟨h1_mem, hR1, hmod1, ⟨circleMap_mem_sphere 0 zero_le_one θ, hS_not⟩,
    hs_pos, hs_le, hS_norm, hS_le, hS_ne, hqRe⟩

private lemma min_sqrt_le_inv (C k : ℝ) (hk : 0 < k) (hC : 0 < C) :
    Real.sqrt (min (1 / 4) (1 / (k * C + 1) ^ 2)) ≤ 1 / (k * C + 1) := by
  have := Real.sqrt_le_sqrt (min_le_right (1 / 4) (1 / (k * C + 1) ^ 2))
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)] at this

/-- **Erratum 1 (`\label{relatSigCoTLow2}` / `\eqref{Lemm8MainOts}`)**: the literal
component-quotient bound fails on the unit disk (`σ = id`, `X₀ = -1`, `β₀ = 0`, `r₀ = 1/8`,
`ω₁ = ω₁' = η ↦ √(min η 1)`) under both `(σ'Γ S).re / (σ'Γ S).im` and `circleDerivRe / Im`. -/
theorem not_lemma8_literal_component_quotient :
    let X : Fin 1 → ℂ := fun _ ↦ (-1 : ℂ)
    let σ : ℂ → ℂ := id; let σ'Γ : ℂ → ℂ := fun _ ↦ (1 : ℂ)
    let β : Fin 1 → ℝ := fun _ ↦ (0 : ℝ); let r₀ : ℝ := 1 / 8
    let ω : ℝ → ℝ := fun η ↦ Real.sqrt (min η 1)
    (¬ ∃ C > 0, ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ Z →
        ‖((σ'Γ S).re : ℂ) - conformalQuotRe σ S Z‖ +
            ‖((σ'Γ S).im : ℂ) - conformalQuotIm σ S Z‖ ≤
          C * min (cornerModulus X r₀ ω ω Z ‖S - Z‖ /
              cornerModulus X r₀ ω ω Z (mathcalR X Z / 2)) 1 *
            (∏ j, ‖S - X j‖ ^ (β j) + ∏ j, (‖S - X j‖ + ‖Z - X j‖) ^ (β j))) ∧
    (¬ ∃ C > 0, ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ Z →
        ‖circleDerivRe σ'Γ S - conformalQuotRe σ S Z‖ +
            ‖circleDerivIm σ'Γ S - conformalQuotIm σ S Z‖ ≤
          C * min (cornerModulus X r₀ ω ω Z ‖S - Z‖ /
              cornerModulus X r₀ ω ω Z (mathcalR X Z / 2)) 1 *
            (∏ j, ‖S - X j‖ ^ (β j) + ∏ j, (‖S - X j‖ + ‖Z - X j‖) ^ (β j))) := by
  dsimp only; constructor
  · rintro ⟨C, hC_pos, hC⟩
    let θ := min (1 / 4) (1 / (8 * C + 1) ^ 2)
    obtain ⟨h1_mem, hR1, hmod1, hS_mem, _, _, _, hS_le, hS_ne, hqRe⟩ :=
      witness_id_one_and_arc θ (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
    have hbound := hC 1 ⟨sphere_subset_closedBall h1_mem.1, h1_mem.2⟩ _ hS_mem hS_ne
    have hquot_half : ‖conformalQuotRe id (circleMap 0 1 θ) 1‖ ≤ 1 / 2 := by
      have : θ ≤ 1 / 4 := min_le_left _ _; linarith
    have hlhs : 1 / 2 ≤ ‖(((1 : ℂ).re : ℂ) : ℂ) - conformalQuotRe id (circleMap 0 1 θ) 1‖ +
        ‖(((1 : ℂ).im : ℂ) : ℂ) - conformalQuotIm id (circleMap 0 1 θ) 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (conformalQuotRe id (circleMap 0 1 θ) 1)
      have := norm_nonneg ((0 : ℂ) - conformalQuotIm id (circleMap 0 1 θ) 1)
      simp only [norm_one, Complex.one_re, Complex.ofReal_one, Complex.one_im, Complex.ofReal_zero]
        at *; linarith
    have hprod_eq : (∏ _ : Fin 1, ‖circleMap 0 1 θ - (-1 : ℂ)‖ ^ (0 : ℝ)) +
        ∏ _ : Fin 1, (‖circleMap 0 1 θ - (-1 : ℂ)‖ + ‖(1 : ℂ) - (-1 : ℂ)‖) ^ (0 : ℝ) = 2 := by
      simp; norm_num
    rw [hmod1, hmod1, hR1, hprod_eq, (by simp [idModulus] : (2 : ℝ) * idModulus (2 / 2) = 2)]
      at hbound
    have hmin_le : min (2 * idModulus ‖circleMap 0 1 θ - 1‖ / 2) 1 ≤ 1 / (8 * C + 1) :=
      ((min_le_left _ _).trans (by
        rw [show 2 * idModulus ‖circleMap 0 1 θ - 1‖ / 2 =
          Real.sqrt (min ‖circleMap 0 1 θ - 1‖ 1) from (by simp [idModulus])]
        exact Real.sqrt_le_sqrt ((min_le_left _ _).trans hS_le))).trans
        (min_sqrt_le_inv C 8 (by norm_num) hC_pos)
    have hlt : 2 * C * (1 / (8 * C + 1)) < 1 / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact lt_irrefl (1 / 2 : ℝ) ((hlhs.trans hbound).trans_lt ((show C *
      min (2 * idModulus ‖circleMap 0 1 θ - 1‖ / 2) 1 * 2 ≤ 2 * C * (1 / (8 * C + 1)) by
        nlinarith [hmin_le]).trans_lt hlt))
  · rintro ⟨C, hC_pos, hC⟩
    let r := min (1 / 4) (1 / (2 * C + 1) ^ 2)
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_le_q : r ≤ 1 / 4 := min_le_left _ _
    obtain ⟨h1_mem, _, _, _, _, _, _, _, _, _⟩ :=
      witness_id_one_and_arc (1 / 4) (by norm_num) le_rfl
    let Z : ℂ := ((1 - r : ℝ) : ℂ)
    have hZ_norm : ‖Z‖ = 1 - r := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hZ_not : Z ∉ cornerSet (fun _ : Fin 1 ↦ (-1 : ℂ)) := fun ⟨_, h⟩ ↦ by
      have := congrArg Complex.re h; simp [Z] at this; linarith
    have h1Z_ne : (1 : ℂ) ≠ Z := fun h ↦ by
      have := congrArg Complex.re h; simp [Z] at this; linarith
    have hbound :=
      hC Z ⟨mem_closedBall_zero_iff.mpr (by linarith [hZ_norm]), hZ_not⟩ 1 h1_mem h1Z_ne
    have hdiff_Z : (1 : ℂ) - Z = (r : ℂ) := by simp [Z]
    have hnorm_1Z : ‖(1 : ℂ) - Z‖ = r := by
      rw [hdiff_Z, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hlhs : ‖circleDerivRe (fun _ ↦ (1 : ℂ)) 1 - conformalQuotRe id 1 Z‖ +
        ‖circleDerivIm (fun _ ↦ (1 : ℂ)) 1 - conformalQuotIm id 1 Z‖ = 2 := by
      have hcIm : circleDerivIm (fun _ ↦ (1 : ℂ)) 1 = -Complex.I := by
        rw [circleDerivIm_apply]; simp only [map_one]; field_simp [Complex.I_ne_zero]
        rw [Complex.I_sq]; ring
      have hqRe : conformalQuotRe id 1 Z = 1 := by
        rw [conformalQuotRe_apply, conformalRe_apply, conformalRe_apply, id_eq, id_eq, hdiff_Z]
        simp [Z, div_self (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      have hqIm : conformalQuotIm id 1 Z = 0 := by
        rw [conformalQuotIm_apply, conformalIm_apply, conformalIm_apply, id_eq, id_eq]; simp [Z]
      rw [show circleDerivRe (fun _ ↦ (1 : ℂ)) 1 = 0 by simp [circleDerivRe_apply],
        hcIm, hqRe, hqIm]; simp [norm_neg, norm_one, Complex.norm_I]; norm_num
    have hRZ : mathcalR (fun _ : Fin 1 ↦ (-1 : ℂ)) Z = 2 - r := by
      rw [mathcalR_neg_one_eq, show Z + 1 = ((2 - r : ℝ) : ℂ) by simp [Z]; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hmod_Z : ∀ η : ℝ, cornerModulus (fun _ : Fin 1 ↦ (-1 : ℂ)) (1 / 8) idModulus
        idModulus Z η = 2 * idModulus η := fun η ↦ by
      rw [cornerModulus_of_gt (X := fun _ : Fin 1 ↦ (-1 : ℂ)) (r₀ := 1 / 8)
        idModulus idModulus (by rw [hRZ]; linarith)]; ring
    have hprod_eq : (∏ _ : Fin 1, ‖(1 : ℂ) - (-1 : ℂ)‖ ^ (0 : ℝ)) +
        ∏ _ : Fin 1, (‖(1 : ℂ) - (-1 : ℂ)‖ + ‖Z - (-1 : ℂ)‖) ^ (0 : ℝ) = 2 := by simp; norm_num
    rw [hmod_Z, hmod_Z, hRZ, hnorm_1Z, hprod_eq] at hbound
    have hmin_le : min (2 * idModulus r / (2 * idModulus ((2 - r) / 2))) 1 ≤
        2 * (1 / (2 * C + 1)) := by
      refine ((min_le_left _ _).trans ?_).trans
        (mul_le_mul_of_nonneg_left (min_sqrt_le_inv C 2 (by norm_num) hC_pos) zero_le_two)
      simp only [idModulus, min_eq_left (by linarith : r ≤ 1),
        min_eq_left (by linarith : (2 - r) / 2 ≤ 1)]
      have hden : 1 / 2 ≤ Real.sqrt ((2 - r) / 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        ).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      calc 2 * Real.sqrt r / (2 * Real.sqrt ((2 - r) / 2))
          = Real.sqrt r / Real.sqrt ((2 - r) / 2) := by ring
        _ ≤ Real.sqrt r / (1 / 2) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hden
        _ = 2 * Real.sqrt r := by ring
    have hlt : 4 * C * (1 / (2 * C + 1)) < 2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    exact lt_irrefl (2 : ℝ) ((hlhs.symm.trans_le hbound).trans_lt ((show C *
      min (2 * idModulus r / (2 * idModulus ((2 - r) / 2))) 1 * 2 ≤ 4 * C * (1 / (2 * C + 1)) by
        nlinarith [hmin_le]).trans_lt hlt))

/-- **Erratum 2 (`\label{DiffDkNearZ0}` / `\eqref{IneqdifDZ0}`)**: the literal component-difference
quotient estimate fails on the unit disk (`σ = id`, `X₀ = -1`, `β₀ = 0`, `r₀ = 1/8`,
`ω₁ = ω₁' = η ↦ √(min η 1)`) along pairs `Z₀ = 1`, `S = e^{i θ}`, `Z = 1 - sin(θ / 2)`. -/
theorem not_lemma9_literal_component_quotient :
    let X : Fin 1 → ℂ := fun _ ↦ (-1 : ℂ); let σ : ℂ → ℂ := id
    let β : Fin 1 → ℝ := fun _ ↦ (0 : ℝ); let r₀ : ℝ := 1 / 8
    let ω : ℝ → ℝ := fun η ↦ Real.sqrt (min η 1)
    ¬ ∃ C > 0, ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
        ‖conformalQuotRe σ S Z - conformalQuotRe σ S Z₀‖ +
            ‖conformalQuotIm σ S Z - conformalQuotIm σ S Z₀‖ ≤
          C * (‖Z - Z₀‖ / ‖S - Z₀‖) *
            min (cornerModulus X r₀ ω ω Z₀ ‖S - Z₀‖ /
                cornerModulus X r₀ ω ω Z₀ (mathcalR X Z₀ / 2)) 1 *
            (∏ j, (‖S - X j‖ + ‖Z₀ - X j‖) ^ (β j) +
              ∏ j, (‖Z - X j‖ + ‖Z₀ - X j‖) ^ (β j)) := by
  dsimp only; rintro ⟨C, hC_pos, hC⟩
  let θ := min (1 / 4) (1 / (8 * C + 1) ^ 2)
  obtain ⟨hZ₀_mem, hR1, hmod1, hS_mem, hs_pos, hs_le, hS_norm1, _, hS_ne, hqS1_le⟩ :=
    witness_id_one_and_arc θ (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
  let S : ℂ := circleMap 0 1 θ; let s : ℝ := Real.sin (θ / 2)
  have hs_le_eighth : s ≤ 1 / 8 := by have : θ ≤ 1 / 4 := min_le_left _ _; linarith
  let Z : ℂ := ((1 - s : ℝ) : ℂ)
  have hZ_cb : Z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by
    simp only [Z, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - s)]; linarith)
  have hZ_not : Z ∉ cornerSet (fun _ : Fin 1 ↦ (-1 : ℂ)) := fun ⟨_, h⟩ ↦ by
    have := congrArg Complex.re h; simp [Z] at this; linarith
  have hZ_norm1 : ‖Z - 1‖ = s := by
    rw [show Z - 1 = ((-s : ℝ) : ℂ) by simp [Z], Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos hs_pos]
  have hbound := hC 1 hZ₀_mem Z ⟨hZ_cb, hZ_not⟩ S hS_mem (by rw [hZ_norm1, hS_norm1]) hS_ne
  have hSZ_tri : ‖S - Z‖ ≤ 3 * s := by
    have := norm_sub_le (S - 1) (Z - 1)
    rw [show (S - 1) - (Z - 1) = S - Z by ring] at this; linarith [hS_norm1, hZ_norm1]
  have hSZ_pos : 0 < ‖S - Z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have : ‖S - 1‖ = ‖Z - 1‖ := by rw [h]
    linarith [hZ_norm1, hS_norm1])
  have hqSZ_ge : 1 / 4 ≤ ‖conformalQuotRe id S Z‖ := by
    rw [conformalQuotRe_apply, conformalRe_apply, conformalRe_apply, id_eq, id_eq, norm_div,
      Complex.norm_real, Real.norm_eq_abs]
    have hre : (S : ℂ).re - (Z : ℂ).re = s * (1 - 2 * s) := by
      have hcos := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hcos
      simp only [S, Z, circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re,
        Complex.ofReal_re]; nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    rw [hre, abs_of_nonneg (mul_nonneg hs_pos.le (by linarith)),
      show (1 / 4 : ℝ) = (s * (3 / 4)) / (3 * s) from (by field_simp [hs_ne])]
    exact div_le_div₀ (mul_nonneg hs_pos.le (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith [hs_le_eighth]) hs_pos.le) hSZ_pos hSZ_tri
  have hlhs : 1 / 8 ≤ ‖conformalQuotRe id S Z - conformalQuotRe id S 1‖ +
      ‖conformalQuotIm id S Z - conformalQuotIm id S 1‖ := by
    linarith [norm_sub_norm_le (conformalQuotRe id S Z) (conformalQuotRe id S 1),
      norm_nonneg (conformalQuotIm id S Z - conformalQuotIm id S 1)]
  have hprod_eq : (∏ _ : Fin 1, (‖S - (-1 : ℂ)‖ + ‖(1 : ℂ) - (-1 : ℂ)‖) ^ (0 : ℝ)) +
      ∏ _ : Fin 1, (‖Z - (-1 : ℂ)‖ + ‖(1 : ℂ) - (-1 : ℂ)‖) ^ (0 : ℝ) = 2 := by simp; norm_num
  have hrat_eq : s / (2 * Real.sin (θ / 2)) = 1 / 2 := by
    have hs_ne : s ≠ 0 := hs_pos.ne'; dsimp only [s] at hs_ne ⊢; field_simp [hs_ne]
  rw [hmod1, hmod1, hR1, hZ_norm1, hS_norm1, hprod_eq, hrat_eq,
    (by simp [idModulus] : (2 : ℝ) * idModulus (2 / 2) = 2)] at hbound
  have hmin_le : min (2 * idModulus (2 * Real.sin (θ / 2)) / 2) 1 ≤ 1 / (8 * C + 1) :=
    ((min_le_left _ _).trans (by
      rw [show 2 * idModulus (2 * Real.sin (θ / 2)) / 2 = Real.sqrt (min (2 * s) 1) from
        (by simp [s, idModulus])]
      exact Real.sqrt_le_sqrt ((min_le_left _ _).trans (by dsimp only [s]; linarith [hs_le])))
      ).trans (min_sqrt_le_inv C 8 (by norm_num) hC_pos)
  have hlt : C * (1 / (8 * C + 1)) < 1 / 8 := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact lt_irrefl (1 / 8 : ℝ) ((hlhs.trans hbound).trans_lt ((show C * (1 / 2) *
    min (2 * idModulus (2 * Real.sin (θ / 2)) / 2) 1 * 2 ≤ C * (1 / (8 * C + 1)) by
      nlinarith [hmin_le]).trans_lt hlt))

end Counterexamples

/-! ### Section 3: Repaired Modulus Bounds for `σ'Γ S - conformalQuot` and Differences -/
section RepairedModuli

private lemma abs_sin_eq_sin_abs_of_le_pi {t : ℝ} (ht : |t| ≤ Real.pi) :
    |Real.sin t| = Real.sin |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (by rwa [abs_of_nonneg h] at ht))]
  · rw [abs_of_nonpos h, ← abs_neg, ← Real.sin_neg, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) (by rwa [abs_of_nonpos h] at ht))]

private lemma exists_arc_params {S Z₀ : ℂ} (hS : S ∈ sphere (0 : ℂ) 1)
    (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1) :
    ∃ φ θ : ℝ, circleMap 0 1 φ = Z₀ ∧ circleMap 0 1 θ = S ∧
      |θ - φ| ≤ Real.pi ∧ |θ - φ| ≤ (Real.pi / 2) * ‖S - Z₀‖ ∧
      (∀ u ∈ uIcc φ θ, ‖circleMap 0 1 u - Z₀‖ ≤ ‖S - Z₀‖ ∧
        ‖circleMap 0 1 u - S‖ ≤ ‖S - Z₀‖) := by
  let φ := Z₀.arg; let α := (S * Z₀⁻¹).arg; let θ := φ + α; have hφ := circleMap_arg_eq hZ₀
  have hZ₀_ne : Z₀ ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hZ₀).symm ▸ one_ne_zero)
  have hSZ_sph : S * Z₀⁻¹ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp hS,
      mem_sphere_zero_iff_norm.mp hZ₀, inv_one, mul_one]
  have hθ : circleMap 0 1 θ = S := by
    simp only [θ, circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    rw [show Complex.exp (↑φ * Complex.I) = Z₀ from by simpa [circleMap_zero] using hφ,
      show Complex.exp (↑α * Complex.I) = S * Z₀⁻¹ from
        by simpa [circleMap_zero] using circleMap_arg_eq hSZ_sph]; field_simp [hZ₀_ne]
  have hα := Complex.arg_mem_Ioc (S * Z₀⁻¹)
  have hθφ_pi : |θ - φ| ≤ Real.pi := by simpa [θ] using abs_le.mpr ⟨hα.1.le, hα.2⟩
  have hθφ_bd : |θ - φ| ≤ (Real.pi / 2) * ‖S - Z₀‖ := by
    have hlow := two_div_pi_mul_abs_le_norm_circleMap_sub' hθφ_pi; rw [hθ, hφ] at hlow
    calc |θ - φ| = (Real.pi / 2) * ((2 / Real.pi) * |θ - φ|) := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) * ‖S - Z₀‖ := by gcongr
  refine ⟨φ, θ, hφ, hθ, hθφ_pi, hθφ_bd, fun u hu ↦ ?_⟩
  rw [← hφ, ← hθ]
  have hu_le : |u - φ| ≤ |θ - φ| ∧ |u - θ| ≤ |θ - φ| := by
    rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ θ - φ)]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_nonpos (by linarith : θ - φ ≤ 0)]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hsin_le_of : ∀ x : ℝ, |x| ≤ |θ - φ| →
      ‖circleMap 0 1 (φ + x) - circleMap 0 1 φ‖ ≤ ‖circleMap 0 1 θ - circleMap 0 1 φ‖ :=
    fun x hx ↦ by
      rw [norm_circleMap_sub_eq, norm_circleMap_sub_eq, add_sub_cancel_left]
      have hhalf_α : |(θ - φ) / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos (zero_lt_two (α := ℝ))]; linarith
      have hhalf_x : |x / 2| ≤ |(θ - φ) / 2| := by
        rw [abs_div, abs_div, abs_of_pos (zero_lt_two (α := ℝ))]; linarith
      rw [abs_sin_eq_sin_abs_of_le_pi (by linarith [Real.pi_pos]),
        abs_sin_eq_sin_abs_of_le_pi (by linarith [Real.pi_pos])]
      exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, abs_nonneg (x / 2)]) hhalf_α hhalf_x) zero_le_two
  refine ⟨by simpa [add_sub_cancel] using hsin_le_of (u - φ) hu_le.1, ?_⟩
  have h2 := hsin_le_of (u - θ) hu_le.2
  rw [norm_circleMap_sub_eq, norm_circleMap_sub_eq] at h2 ⊢; simpa [add_sub_cancel_left] using h2

private lemma circle_arc_sub_eq_integral {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    {φ θ : ℝ} (havoid : ∀ u ∈ uIcc φ θ, circleMap 0 1 u ∉ cornerSet X) :
    σ (circleMap 0 1 θ) - σ (circleMap 0 1 φ) =
      ∫ u in φ..θ, circleMap 0 1 u * Complex.I * σ'Γ (circleMap 0 1 u) := by
  have hopen : IsOpen (circleMap 0 1 ⁻¹' (cornerSet X)ᶜ) :=
    (Set.Finite.isClosed (Set.finite_range X)).isOpen_compl.preimage (continuous_circleMap 0 1)
  have hderiv : ∀ u ∈ uIcc φ θ, HasDerivAt (fun x : ℝ ↦ σ (circleMap 0 1 x))
      (circleMap 0 1 u * Complex.I * σ'Γ (circleMap 0 1 u)) u := fun u hu ↦ by
    have h2 := (hσ'Γ_deriv _ ⟨circleMap_mem_sphere 0 zero_le_one u, havoid u hu⟩).scomp
      (s := circleMap 0 1 ⁻¹' (cornerSet X)ᶜ) u (hasDerivAt_circleMap 0 1 u).hasDerivWithinAt
      (fun x hx ↦ ⟨circleMap_mem_sphere 0 zero_le_one x, hx⟩)
    exact (show HasDerivWithinAt (fun x : ℝ ↦ σ (circleMap 0 1 x))
      (circleMap 0 1 u * Complex.I * σ'Γ (circleMap 0 1 u)) (circleMap 0 1 ⁻¹' (cornerSet X)ᶜ) u by
        simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_assoc] using h2).hasDerivAt
      (hopen.mem_nhds (havoid u hu))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((((continuous_circleMap 0 1).continuousOn.mul continuousOn_const).mul
      (hσ'Γ_cont.comp (continuous_circleMap 0 1).continuousOn
        fun u hu ↦ ⟨circleMap_mem_sphere 0 zero_le_one u, havoid u hu⟩)).intervalIntegrable)).symm

private lemma circle_arc_diff_eq_integral (φ θ : ℝ) :
    circleMap 0 1 θ - circleMap 0 1 φ = ∫ u in φ..θ, circleMap 0 1 u * Complex.I := by
  simpa using circle_arc_sub_eq_integral (X := (Fin.elim0 : Fin 0 → ℂ)) (σ := id)
    (σ'Γ := fun _ ↦ 1) (fun T _ ↦ hasDerivWithinAt_id T _) continuousOn_const
    (φ := φ) (θ := θ) (fun _ _ ⟨j, _⟩ ↦ Fin.elim0 j)

lemma rpow_le_const_mul_rpow {a b C x : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 1 ≤ C)
    (hx : x ∈ Ioc (-1 : ℝ) 1) (hab1 : a ≤ C * b) (hab2 : b ≤ C * a) : a ^ x ≤ C * b ^ x := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  rcases le_total 0 x with hx0 | hx0
  · exact (Real.rpow_le_rpow ha.le hab1 hx0).trans ((Real.mul_rpow hCpos.le hb.le).trans_le
      (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hC hx.2).trans_eq
        (Real.rpow_one C)) (Real.rpow_nonneg hb.le _)))
  · calc a ^ x ≤ ((1 / C) * b) ^ x := Real.rpow_le_rpow_of_nonpos (by positivity)
          (by rw [one_div]; exact (inv_mul_le_iff₀ hCpos).mpr (by linarith)) hx0
      _ = C ^ (-x) * b ^ x := by
          rw [Real.mul_rpow (by positivity) hb.le, one_div, Real.inv_rpow hCpos.le,
            ← Real.rpow_neg hCpos.le]
      _ ≤ C * b ^ x := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hC
          (by linarith [hx.1])).trans_eq (Real.rpow_one C)) (Real.rpow_nonneg hb.le _)

lemma cornerProd_le_of_near_center {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1) {Z₀ W S : ℂ} (hZ₀ : Z₀ ∉ cornerSet X)
    (hW : ‖W - Z₀‖ ≤ mathcalR X Z₀ / 2) (hS : ‖S - Z₀‖ ≤ mathcalR X Z₀ / 2) :
    (∏ j, ‖W - X j‖ ^ (β j) ≤ (3 : ℝ) ^ m * ∏ j, ‖S - X j‖ ^ (β j)) ∧
    (∏ j, ‖S - X j‖ ^ (β j) ≤ (3 : ℝ) ^ m * ∏ j, (‖S - X j‖ + ‖Z₀ - X j‖) ^ (β j)) := by
  have hpt : ∀ U : ℂ, ‖U - Z₀‖ ≤ mathcalR X Z₀ / 2 → ∀ k : Fin m,
      (1 / 2) * ‖Z₀ - X k‖ ≤ ‖U - X k‖ ∧ ‖U - X k‖ ≤ (3 / 2) * ‖Z₀ - X k‖ := fun U hU k ↦ by
    have hRk := mathcalR_le_norm_sub X Z₀ k
    have h1 := norm_sub_le (U - X k) (U - Z₀); have h2 := norm_add_le (U - Z₀) (Z₀ - X k)
    rw [show (U - X k) - (U - Z₀) = Z₀ - X k by ring] at h1
    rw [show (U - Z₀) + (Z₀ - X k) = U - X k by ring] at h2; exact ⟨by linarith, by linarith⟩
  have hcomp : ∀ k : Fin m, ‖W - X k‖ ^ (β k) ≤ 3 * ‖S - X k‖ ^ (β k) ∧
      ‖S - X k‖ ^ (β k) ≤ 3 * (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) := fun k ↦ by
    have hZk : 0 < ‖Z₀ - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ₀ ⟨k, h.symm⟩)
    obtain ⟨hWl, hWu⟩ := hpt W hW k; obtain ⟨hSl, hSu⟩ := hpt S hS k
    exact ⟨rpow_le_const_mul_rpow (by linarith) (by linarith) (by norm_num) (hβ k)
        (by linarith) (by linarith), rpow_le_const_mul_rpow (by linarith) (by linarith)
        (by norm_num) (hβ k) (by linarith) (by linarith)⟩
  exact ⟨(prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      fun k _ ↦ (hcomp k).1).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]),
    (prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      fun k _ ↦ (hcomp k).2).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])⟩

section ModulusHelpers
/-- Bundled positivity, monotonicity on `(0, ∞)`, and subadditivity for a modulus function. -/
abbrev OmegaProps (ω : ℝ → ℝ) : Prop :=
  (∀ η > 0, 0 < ω η) ∧ MonotoneOn ω (Ioi 0) ∧ IsSubadditiveOnPos ω

private lemma ite_omegaProps (p : Prop) [Decidable p] {ω₁ ω₁' : ℝ → ℝ}
    (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁') : OmegaProps (if p then ω₁' else ω₁) := by
  split_ifs; exacts [hω₁', hω₁]

/-- Local modulus-of-continuity bound for `Complex.derivExt σ σ'Γ` near corner points. -/
abbrev NearModBound {m : ℕ} (X : Fin m → ℂ) (σ σ'Γ : ℂ → ℂ) (β : Fin m → ℝ)
    (r₀ c : ℝ) (ω₁' : ℝ → ℝ) : Prop :=
  ∀ Z₀ ∈ cornerNbhd (sphere (0 : ℂ) 1) r₀ X \ cornerSet X,
    ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ 0 Z₀) (mathcalR X Z₀ / 2) Z₀,
      ‖Complex.derivExt σ σ'Γ Z - Complex.derivExt σ σ'Γ Z₀‖ ≤
        c * (ω₁' ‖Z - Z₀‖ / ω₁' (mathcalR X Z₀ / 2)) * ∏ j, ‖Z - X j‖ ^ (β j)

/-- Modulus-of-continuity bound for `Complex.derivExt σ σ'Γ` away from corner neighborhoods. -/
abbrev FarModBound {m : ℕ} (X : Fin m → ℂ) (σ σ'Γ : ℂ → ℂ) (β : Fin m → ℝ)
    (r₀ c : ℝ) (ω₁ : ℝ → ℝ) : Prop :=
  ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r₀ X,
    ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ 0 Z₀) (mathcalR X Z₀ / 2) Z₀,
      ‖Complex.derivExt σ σ'Γ Z - Complex.derivExt σ σ'Γ Z₀‖ ≤
        c * (ω₁ ‖Z - Z₀‖ / ω₁ (mathcalR X Z₀ / 2)) * ∏ j, ‖Z - X j‖ ^ (β j)

lemma cornerModulus_props {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) {ω₁ ω₁' : ℝ → ℝ}
    (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁') (Z : ℂ) :
    OmegaProps (cornerModulus X r₀ ω₁ ω₁' Z) := by
  by_cases hle : mathcalR X Z ≤ r₀ / 2
  · refine ⟨fun η hη ↦ ?_, fun a ha b hb hab ↦ ?_, fun a ha b hb ↦ ?_⟩ <;>
      simp only [cornerModulus_of_le X r₀ ω₁ ω₁' hle]
    exacts [hω₁'.1 η hη, hω₁'.2.1 ha hb hab, hω₁'.2.2 a ha b hb]
  · have hgt : r₀ / 2 < mathcalR X Z := lt_of_not_ge hle
    refine ⟨fun η hη ↦ ?_, fun a ha b hb hab ↦ ?_, fun a ha b hb ↦ ?_⟩ <;>
      simp only [cornerModulus_of_gt X r₀ ω₁ ω₁' hgt]
    exacts [add_pos (hω₁.1 η hη) (hω₁'.1 η hη),
      add_le_add (hω₁.2.1 ha hb hab) (hω₁'.2.1 ha hb hab),
      by linarith [hω₁.2.2 a ha b hb, hω₁'.2.2 a ha b hb] ]

lemma cornerModulus_min_ge_quarter {m : ℕ} {X : Fin m → ℂ} (r₀ : ℝ) {ω₁ ω₁' : ℝ → ℝ}
    (hm : 0 < m) (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁')
    {B : ℂ} (hB : B ∉ cornerSet X) {η : ℝ} (hη : mathcalR X B / 8 ≤ η) :
    (1 / 4 : ℝ) ≤ min (cornerModulus X r₀ ω₁ ω₁' B η /
      cornerModulus X r₀ ω₁ ω₁' B (mathcalR X B / 2)) 1 := by
  have hcm := cornerModulus_props X r₀ hω₁ hω₁' B
  have hRB_pos := (mathcalR_pos_iff hm B).mpr hB; have hη_pos : 0 < η := by linarith
  have h1 := hcm.2.1 (half_pos hRB_pos) (mul_pos (by norm_num : (0 : ℝ) < 4) hη_pos) (by linarith)
  have h2 := hcm.2.2.mul_nat 4 (by norm_num) η hη_pos; push_cast at h2
  exact le_min ((div_le_div_iff₀ (by norm_num) (hcm.1 _ (half_pos hRB_pos))).mpr
    (by linarith [h1.trans h2])) (by norm_num)

lemma omega_ratio_le_cornerModulus_min {m : ℕ} {X : Fin m → ℂ} {r₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hr₀_pos : 0 < r₀)
    (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁')
    {A B : ℂ} (hA_not : A ∉ cornerSet X) (hB_cb : B ∈ closedBall (0 : ℂ) 1)
    (hB_not : B ∉ cornerSet X) (hR_low : (3 / 4) * mathcalR X B ≤ mathcalR X A)
    (h_near_trans : mathcalR X B ≤ r₀ / 2 → mathcalR X A ≤ r₀)
    {η_num η_den : ℝ} (hη_num_pos : 0 < η_num) (hη_den_pos : 0 < η_den)
    (hη_le : η_num ≤ 2 * η_den) (hη_A : η_num ≤ mathcalR X A) :
    let ω_A := if mathcalR X A ≤ r₀ then ω₁' else ω₁
    let C_mod := max (14 / 3)
      (2 * (ω₁ 1 + ω₁' 1) / min (ω₁ ((3 / 16) * r₀)) (ω₁' ((3 / 16) * r₀)))
    ω_A η_num / ω_A (mathcalR X A / 2) ≤ C_mod * min (cornerModulus X r₀ ω₁ ω₁' B η_den /
      cornerModulus X r₀ ω₁ ω₁' B (mathcalR X B / 2)) 1 := by
  intro ω_A C_mod
  have hRA_pos := (mathcalR_pos_iff hm A).mpr hA_not
  have hRB_pos := (mathcalR_pos_iff hm B).mpr hB_not
  have hω_A : OmegaProps ω_A := ite_omegaProps _ hω₁ hω₁'
  have hle_two : ω_A η_num / ω_A (mathcalR X A / 2) ≤ 2 := by
    have hm1 := hω_A.2.1 hη_num_pos (mul_pos two_pos (half_pos hRA_pos)) (by linarith)
    have hm2 := hω_A.2.2.mul_nat 2 (by norm_num) (mathcalR X A / 2) (half_pos hRA_pos)
    push_cast at hm2; exact (div_le_iff₀ (hω_A.1 _ (half_pos hRA_pos))).mpr (hm1.trans hm2)
  have hC_ge_14 : 14 / 3 ≤ C_mod := le_max_left _ _
  have hC_nn : 0 ≤ C_mod := (by norm_num : (0 : ℝ) ≤ 14 / 3).trans hC_ge_14
  have h_rat : ω_A η_num / ω_A (mathcalR X A / 2) ≤ C_mod *
      (cornerModulus X r₀ ω₁ ω₁' B η_den / cornerModulus X r₀ ω₁ ω₁' B (mathcalR X B / 2)) := by
    by_cases hB_le : mathcalR X B ≤ r₀ / 2
    · rw [show ω_A = ω₁' from ite_eq_left (h_near_trans hB_le),
        cornerModulus_of_le X r₀ ω₁ ω₁' hB_le, cornerModulus_of_le X r₀ ω₁ ω₁' hB_le]
      have hnum : ω₁' η_num ≤ 2 * ω₁' η_den :=
        (hω₁'.2.1 hη_num_pos (mul_pos two_pos hη_den_pos) hη_le).trans
          (by simpa using hω₁'.2.2.mul_nat 2 (by norm_num) η_den hη_den_pos)
      have hden : ω₁' (mathcalR X B / 2) ≤ (7 / 3) * ω₁' (mathcalR X A / 2) := by
        have h1 := hω₁'.2.1 (half_pos hRB_pos)
          (mul_pos (by norm_num : (0 : ℝ) < 4 / 3) (half_pos hRA_pos)) (by linarith)
        linarith [hω₁'.2.2.mul_le hω₁'.2.1 (by norm_num : (0 : ℝ) < 4 / 3) (half_pos hRA_pos)]
      have hdenA := hω₁'.1 _ (half_pos hRA_pos); have hdenB := hω₁'.1 _ (half_pos hRB_pos)
      have hinv : 1 / ω₁' (mathcalR X A / 2) ≤ (7 / 3) / ω₁' (mathcalR X B / 2) := by
        rw [div_le_div_iff₀ hdenA hdenB]; linarith
      calc ω₁' η_num / ω₁' (mathcalR X A / 2)
          ≤ (2 * ω₁' η_den) * (1 / ω₁' (mathcalR X A / 2)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hnum hdenA.le
        _ ≤ (2 * ω₁' η_den) * ((7 / 3) / ω₁' (mathcalR X B / 2)) :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg zero_le_two (hω₁'.1 _ hη_den_pos).le)
        _ = (14 / 3) * (ω₁' η_den / ω₁' (mathcalR X B / 2)) := by ring
        _ ≤ C_mod * (ω₁' η_den / ω₁' (mathcalR X B / 2)) :=
            mul_le_mul_of_nonneg_right hC_ge_14 (div_nonneg (hω₁'.1 _ hη_den_pos).le hdenB.le)
    · have hB_gt : r₀ / 2 < mathcalR X B := lt_of_not_ge hB_le
      rw [cornerModulus_of_gt X r₀ ω₁ ω₁' hB_gt, cornerModulus_of_gt X r₀ ω₁ ω₁' hB_gt]
      have hRB_le_2 : mathcalR X B ≤ 2 := by
        linarith [mathcalR_le_norm_sub X B ⟨0, hm⟩, mem_closedBall_zero_iff.mp hB_cb,
          mem_sphere_zero_iff_norm.mp (hX ⟨0, hm⟩), norm_sub_le B (X ⟨0, hm⟩)]
      have hdenB_up : ω₁ (mathcalR X B / 2) + ω₁' (mathcalR X B / 2) ≤ ω₁ 1 + ω₁' 1 :=
        add_le_add (hω₁.2.1 (half_pos hRB_pos) one_pos (by linarith))
          (hω₁'.2.1 (half_pos hRB_pos) one_pos (by linarith))
      let m_low := min (ω₁ ((3 / 16) * r₀)) (ω₁' ((3 / 16) * r₀))
      have h16_pos : 0 < (3 / 16 : ℝ) * r₀ := mul_pos (by norm_num) hr₀_pos
      have hm_low_pos := lt_min (hω₁.1 _ h16_pos) (hω₁'.1 _ h16_pos)
      have hdenA_low : m_low ≤ ω_A (mathcalR X A / 2) := by
        have h16 : (3 / 16) * r₀ ≤ mathcalR X A / 2 := by linarith
        dsimp only [ω_A]; split_ifs
        · exact (min_le_right _ _).trans (hω₁'.2.1 h16_pos (half_pos hRA_pos) h16)
        · exact (min_le_left _ _).trans (hω₁.2.1 h16_pos (half_pos hRA_pos) h16)
      have hnumA_up : ω_A η_num ≤ 2 * (ω₁ η_den + ω₁' η_den) := by
        have h1 := (hω₁.2.1 hη_num_pos (mul_pos two_pos hη_den_pos) hη_le).trans
          (by simpa using hω₁.2.2.mul_nat 2 (by norm_num) η_den hη_den_pos)
        have h2 := (hω₁'.2.1 hη_num_pos (mul_pos two_pos hη_den_pos) hη_le).trans
          (by simpa using hω₁'.2.2.mul_nat 2 (by norm_num) η_den hη_den_pos)
        have := (hω₁.1 _ hη_den_pos).le; have := (hω₁'.1 _ hη_den_pos).le
        dsimp only [ω_A]; split_ifs <;> linarith
      have hdenB_pos := add_pos (hω₁.1 _ (half_pos hRB_pos)) (hω₁'.1 _ (half_pos hRB_pos))
      have hnumB_nn := div_nonneg
        (add_nonneg (hω₁.1 _ hη_den_pos).le (hω₁'.1 _ hη_den_pos).le) hdenB_pos.le
      calc ω_A η_num / ω_A (mathcalR X A / 2)
          ≤ (2 * (ω₁ η_den + ω₁' η_den)) / m_low :=
            div_le_div₀ (by linarith [(hω₁.1 _ hη_den_pos).le, (hω₁'.1 _ hη_den_pos).le])
              hnumA_up hm_low_pos hdenA_low
        _ = (2 * (ω₁ (mathcalR X B / 2) + ω₁' (mathcalR X B / 2)) / m_low) *
              ((ω₁ η_den + ω₁' η_den) / (ω₁ (mathcalR X B / 2) + ω₁' (mathcalR X B / 2))) := by
              field_simp [hm_low_pos.ne', hdenB_pos.ne']
        _ ≤ C_mod * ((ω₁ η_den + ω₁' η_den) /
              (ω₁ (mathcalR X B / 2) + ω₁' (mathcalR X B / 2))) :=
              mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdenB_up zero_le_two) hm_low_pos.le).trans
                (le_max_right _ _)) hnumB_nn
  rw [mul_min_of_nonneg _ _ hC_nn]; exact le_min h_rat (by linarith)

private lemma derivExt_sub_bound_at {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ} {β : Fin m → ℝ}
    {r₀ c : ℝ} {ω₁ ω₁' : ℝ → ℝ} (hm : 0 < m)
    (h_near : NearModBound X σ σ'Γ β r₀ c ω₁') (h_far : FarModBound X σ σ'Γ β r₀ c ω₁)
    {Z₀ Z : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hZ : Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ 0 Z₀) (mathcalR X Z₀ / 2) Z₀) :
    let ω_Z₀ := if mathcalR X Z₀ ≤ r₀ then ω₁' else ω₁
    ‖Complex.derivExt σ σ'Γ Z - Complex.derivExt σ σ'Γ Z₀‖ ≤
      c * (ω_Z₀ ‖Z - Z₀‖ / ω_Z₀ (mathcalR X Z₀ / 2)) * ∏ j, ‖Z - X j‖ ^ (β j) := by
  intro ω_Z₀
  by_cases hle : mathcalR X Z₀ ≤ r₀
  · obtain ⟨j, hj⟩ := exists_norm_sub_eq_mathcalR hm X Z₀
    dsimp only [ω_Z₀]; rw [ite_eq_left hle]
    exact h_near Z₀ ⟨mem_cornerNbhd_iff.mpr ⟨j, hZ₀.1, by linarith⟩, hZ₀.2⟩ Z hZ
  · have hnot : Z₀ ∉ cornerNbhd (sphere (0 : ℂ) 1) r₀ X := fun hmem ↦ by
      obtain ⟨j, hj⟩ := mem_cornerNbhd_iff.mp hmem
      exact hle ((mathcalR_le_norm_sub X Z₀ j).trans hj.2)
    dsimp only [ω_Z₀]; rw [ite_eq_right hle]; exact h_far Z₀ ⟨hZ₀.1, hnot⟩ Z hZ

private lemma boundary_arc_deriv_sub_conformalQuot_le_omega {m : ℕ} {X : Fin m → ℂ}
    {σ σ'Γ : ℂ → ℂ} {β : Fin m → ℝ} {r₀ c : ℝ} {ω₁ ω₁' : ℝ → ℝ} (hm : 0 < m)
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1) (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁')
    (h_near : NearModBound X σ σ'Γ β r₀ c ω₁') (h_far : FarModBound X σ σ'Γ β r₀ c ω₁)
    {S T : ℂ} (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X) (hT : T ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hST : S ≠ T) (hST_le : ‖S - T‖ ≤ mathcalR X T / 2) :
    let ω_T := if mathcalR X T ≤ r₀ then ω₁' else ω₁
    ‖σ'Γ T - conformalQuot σ S T‖ ≤ (Real.pi / 2) * max c 0 * (3 : ℝ) ^ m *
      (ω_T ‖S - T‖ / ω_T (mathcalR X T / 2)) * ∏ j, ‖S - X j‖ ^ (β j) := by
  intro ω_T
  obtain ⟨φ, θ, hφ, hθ, _, hθφ_bd, hu_bd⟩ := exists_arc_params hS.1 hT.1
  have havoid : ∀ u ∈ uIcc φ θ, circleMap 0 1 u ∉ cornerSet X := fun u hu ⟨j, hj⟩ ↦ by
    have hu_T := (hu_bd u hu).1; have hRT := mathcalR_le_norm_sub X T j
    have := (mathcalR_pos_iff hm T).mpr hT.2; rw [← hj, norm_sub_rev] at hu_T; linarith
  have hσ_int := circle_arc_sub_eq_integral hσ'Γ_deriv hσ'Γ_cont havoid
  have hdiff_int := circle_arc_diff_eq_integral φ θ; rw [hθ, hφ] at hσ_int hdiff_int
  have hST_ne : S - T ≠ 0 := sub_ne_zero.mpr hST; have hST_pos := norm_pos_iff.mpr hST_ne
  have hsub_eq : σ'Γ T - conformalQuot σ S T =
      (∫ u in φ..θ, circleMap 0 1 u * Complex.I * (σ'Γ T - σ'Γ (circleMap 0 1 u))) / (S - T) := by
    rw [conformalQuot_apply, eq_div_iff hST_ne, sub_mul, div_mul_cancel₀ _ hST_ne]
    have h1 : IntervalIntegrable (fun u ↦ circleMap 0 1 u * Complex.I * σ'Γ T) volume φ θ :=
      (((continuous_circleMap 0 1).continuousOn.mul continuousOn_const).mul
        continuousOn_const).intervalIntegrable
    have h2 : IntervalIntegrable
        (fun u ↦ circleMap 0 1 u * Complex.I * σ'Γ (circleMap 0 1 u)) volume φ θ :=
      (((continuous_circleMap 0 1).continuousOn.mul continuousOn_const).mul
        (hσ'Γ_cont.comp (continuous_circleMap 0 1).continuousOn
          fun u hu ↦ ⟨circleMap_mem_sphere 0 zero_le_one u, havoid u hu⟩)).intervalIntegrable
    rw [mul_comm (σ'Γ T), hdiff_int, ← intervalIntegral.integral_mul_const, hσ_int,
      ← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  have hω_T : OmegaProps ω_T := ite_omegaProps _ hω₁ hω₁'
  have hRT_pos := (mathcalR_pos_iff hm T).mpr hT.2
  let M_arc := max c 0 * (3 : ℝ) ^ m * (ω_T ‖S - T‖ / ω_T (mathcalR X T / 2)) *
    ∏ j, ‖S - X j‖ ^ (β j)
  have hM_nn : 0 ≤ M_arc := mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
    (div_nonneg (hω_T.1 _ hST_pos).le (hω_T.1 _ (half_pos hRT_pos)).le))
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hM_int : ‖∫ u in φ..θ, circleMap 0 1 u * Complex.I *
      (σ'Γ T - σ'Γ (circleMap 0 1 u))‖ ≤ M_arc * |θ - φ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    have hu_cc : u ∈ uIcc φ θ := by
      rcases le_total φ θ with h | h
      · rw [uIoc_of_le h] at hu; exact (uIcc_of_le h).symm ▸ Ioc_subset_Icc_self hu
      · rw [uIoc_of_ge h] at hu; exact (uIcc_of_ge h).symm ▸ Ioc_subset_Icc_self hu
    have hW_sph := circleMap_mem_sphere 0 zero_le_one u; have hW_T := (hu_bd u hu_cc).1
    rw [norm_mul, show ‖circleMap 0 1 u * Complex.I‖ = 1 by
      rw [norm_mul, norm_circleMap_zero, abs_one, Complex.norm_I, mul_one], one_mul, norm_sub_rev]
    rcases eq_or_ne (circleMap 0 1 u) T with hWT | hWT
    · rw [hWT, sub_self, norm_zero]; exact hM_nn
    · have hderiv_bd := derivExt_sub_bound_at hm h_near h_far hT ⟨Or.inl hW_sph, hW_T.trans hST_le⟩
      rw [Complex.derivExt_of_mem_sphere hW_sph, Complex.derivExt_of_mem_sphere hT.1] at hderiv_bd
      have hprod_bd := (cornerProd_le_of_near_center hβ hT.2 (hW_T.trans hST_le) hST_le).1
      have hω_le := hω_T.2.1 (norm_pos_iff.mpr (sub_ne_zero.mpr hWT)) hST_pos hW_T
      have hω_den := hω_T.1 _ (half_pos hRT_pos)
      exact (hderiv_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
        (div_le_div_of_nonneg_right hω_le hω_den.le)
        (div_nonneg (hω_T.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hWT))).le hω_den.le)
        (le_max_right _ _)) (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        )).trans ((mul_le_mul_of_nonneg_left hprod_bd (mul_nonneg (le_max_right _ _)
          (div_nonneg (hω_T.1 _ hST_pos).le hω_den.le))).trans_eq (by dsimp only [M_arc]; ring))
  rw [hsub_eq, norm_div]
  calc ‖∫ u in φ..θ, circleMap 0 1 u * Complex.I * (σ'Γ T - σ'Γ (circleMap 0 1 u))‖ / ‖S - T‖
      ≤ (M_arc * |θ - φ|) / ‖S - T‖ := div_le_div_of_nonneg_right hM_int hST_pos.le
    _ ≤ (M_arc * ((Real.pi / 2) * ‖S - T‖)) / ‖S - T‖ := by gcongr
    _ = (Real.pi / 2) * max c 0 * (3 : ℝ) ^ m * (ω_T ‖S - T‖ / ω_T (mathcalR X T / 2)) *
          ∏ j, ‖S - X j‖ ^ (β j) := by dsimp only [M_arc]; field_simp [hST_pos.ne']

lemma boundary_arc_and_deriv_le_CM {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {r₀ c : ℝ} {ω₁ ω₁' : ℝ → ℝ} (hm : 0 < m)
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hr₀_pos : 0 < r₀) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁')
    (h_near : NearModBound X σ σ'Γ β r₀ c ω₁') (h_far : FarModBound X σ σ'Γ β r₀ c ω₁)
    {W T B : ℂ} (hW : W ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hT : T ∈ sphere (0 : ℂ) 1 \ cornerSet X) (hB_cb : B ∈ closedBall (0 : ℂ) 1)
    (hB_not : B ∉ cornerSet X) (hWT : W ≠ T) {η_den : ℝ} (hη_den_pos : 0 < η_den)
    (hWT_half : ‖W - T‖ ≤ mathcalR X T / 2) (hWT_2 : ‖W - T‖ ≤ 2 * η_den)
    (hRT_low : (3 / 4) * mathcalR X B ≤ mathcalR X T)
    (h_near_trans : mathcalR X B ≤ r₀ / 2 → mathcalR X T ≤ r₀) :
    let C_mod := max (14 / 3)
      (2 * (ω₁ 1 + ω₁' 1) / min (ω₁ ((3 / 16) * r₀)) (ω₁' ((3 / 16) * r₀)))
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' B η_den /
      cornerModulus X r₀ ω₁ ω₁' B (mathcalR X B / 2)) 1
    ‖σ'Γ W - σ'Γ T‖ ≤ max c 0 * (C_mod * K_min) * ∏ j, ‖W - X j‖ ^ (β j) ∧
    ‖σ'Γ T - conformalQuot σ W T‖ ≤
      (Real.pi / 2) * max c 0 * (3 : ℝ) ^ m * (C_mod * K_min) * ∏ j, ‖W - X j‖ ^ (β j) := by
  intro C_mod K_min
  have hWT_pos := norm_pos_iff.mpr (sub_ne_zero.mpr hWT)
  have hRT_pos := (mathcalR_pos_iff hm T).mpr hT.2
  have hPW_nn : 0 ≤ ∏ j, ‖W - X j‖ ^ (β j) :=
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hmod := omega_ratio_le_cornerModulus_min hm hX hr₀_pos hω₁ hω₁' hT.2 hB_cb hB_not
    hRT_low h_near_trans hWT_pos hη_den_pos hWT_2 (hWT_half.trans (by linarith))
  have hba := boundary_arc_deriv_sub_conformalQuot_le_omega hm hσ'Γ_deriv hσ'Γ_cont hβ hω₁ hω₁'
    h_near h_far hW hT hWT hWT_half
  have hdiff := derivExt_sub_bound_at hm h_near h_far hT ⟨Or.inl hW.1, hWT_half⟩
  rw [Complex.derivExt_of_mem_sphere hW.1, Complex.derivExt_of_mem_sphere hT.1] at hdiff
  dsimp only at hmod hba hdiff
  have hω_T := ite_omegaProps (mathcalR X T ≤ r₀) hω₁ hω₁'
  have hω_nn := div_nonneg (hω_T.1 _ hWT_pos).le (hω_T.1 _ (half_pos hRT_pos)).le
  exact ⟨(hdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      hω_nn) hPW_nn)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmod (le_max_right _ _)) hPW_nn),
    hba.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod (by positivity)) hPW_nn)⟩

private lemma ball_union_sdiff_eq {m : ℕ} {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) :
    ball (0 : ℂ) 1 ∪ ((cornerSet X)ᶜ ∩ sphere (0 : ℂ) 1) = closedBall (0 : ℂ) 1 \ cornerSet X := by
  ext z; simp only [mem_union, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_cornerSet_iff]
  refine ⟨?_, fun ⟨hz_cb, hz_not⟩ ↦ ?_⟩
  · rintro (hz | ⟨hz_not, hz_sph⟩)
    · exact ⟨ball_subset_closedBall hz, fun ⟨j, hj⟩ ↦ by
        have h1 := mem_sphere_zero_iff_norm.mp (hX j)
        rw [hj] at h1; linarith [mem_ball_zero_iff.mp hz]⟩
    · exact ⟨sphere_subset_closedBall hz_sph, hz_not⟩
  · rw [← ball_union_sphere (x := (0 : ℂ)) (ε := 1)] at hz_cb
    rcases hz_cb with hz_ball | hz_sph; exacts [Or.inl hz_ball, Or.inr ⟨hz_not, hz_sph⟩]

lemma radial_segment_deriv_sub_conformalQuot_le_omega {m : ℕ} {X : Fin m → ℂ}
    {σ σ'Γ : ℂ → ℂ} {β : Fin m → ℝ} {r₀ c : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1) (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁')
    (h_near : NearModBound X σ σ'Γ β r₀ c ω₁') (h_far : FarModBound X σ σ'Γ β r₀ c ω₁)
    {Z : ℂ} (hZ : Z ∈ ball (0 : ℂ) 1 \ cornerSet X)
    (hZ_near : ‖Z - nearestCirclePt Z‖ ≤ mathcalR X Z / 8) :
    let Z' := nearestCirclePt Z
    let ω_Z' := if mathcalR X Z' ≤ r₀ then ω₁' else ω₁
    Z' ∈ sphere (0 : ℂ) 1 \ cornerSet X ∧ (7 / 8) * mathcalR X Z ≤ mathcalR X Z' ∧
    ‖σ'Γ Z' - conformalQuot σ Z' Z‖ ≤
      max c 0 * (3 : ℝ) ^ m * (ω_Z' ‖Z - Z'‖ / ω_Z' (mathcalR X Z' / 2)) *
        ∏ j, ‖Z' - X j‖ ^ (β j) := by
  intro Z' ω_Z'
  have hZ_cb := ball_subset_closedBall hZ.1; have hZ'_sph := nearestCirclePt_mem_sphere Z
  have hRZ_pos := (mathcalR_pos_iff hm Z).mpr hZ.2
  have hZ_norm_ge : 3 / 4 ≤ ‖Z‖ := by
    have j₀ : Fin m := ⟨0, hm⟩
    have hnorm := norm_sub_nearestCirclePt hZ_cb; change ‖Z - Z'‖ = 1 - ‖Z‖ at hnorm
    linarith [mathcalR_le_norm_sub X Z j₀, norm_sub_le Z (X j₀),
      mem_sphere_zero_iff_norm.mp (hX j₀), mem_closedBall_zero_iff.mp hZ_cb]
  have hZ_ne0 : Z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hRZ'_low : (7 / 8) * mathcalR X Z ≤ mathcalR X Z' := by
    linarith [(abs_sub_le_iff.mp (norm_sub_le_mathcalR X Z Z')).1]
  have hRZ'_pos : 0 < mathcalR X Z' := by linarith
  have hZ'_not : Z' ∉ cornerSet X := fun ⟨j, hj⟩ ↦ by
    have := mathcalR_le_norm_sub X Z' j; rw [hj, sub_self, norm_zero] at this; linarith
  have hZ'_mem : Z' ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨hZ'_sph, hZ'_not⟩
  refine ⟨hZ'_mem, hRZ'_low, ?_⟩
  have hZZ'_ne : Z' ≠ Z := fun h ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp hZ'_sph; rw [show nearestCirclePt Z = Z from h] at h1
    linarith [mem_ball_zero_iff.mp hZ.1]
  have hZZ'_pos : 0 < ‖Z - Z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hZZ'_ne.symm)
  let U : Set ℂ := (cornerSet X)ᶜ ∩ sphere (0 : ℂ) 1; have hball_eq := ball_union_sdiff_eq hX
  have hcont_d : ContinuousOn (Complex.derivExt σ σ'Γ) (ball (0 : ℂ) 1 ∪ U) :=
    hball_eq.symm ▸ continuousOn_derivExt_closedBall_sdiff hX hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont
  have hftc := Complex.sub_eq_mul_integral_derivExt_of_continuousOn inter_subset_right hσ_cont
    hσ_diff hcont_d (by rw [hball_eq]; exact ⟨hZ_cb, hZ.2⟩)
    (by rw [hball_eq]; exact ⟨sphere_subset_closedBall hZ'_sph, hZ'_not⟩)
  have hsub_eq : σ'Γ Z' - conformalQuot σ Z' Z =
      ∫ t in (0 : ℝ)..1, (σ'Γ Z' - Complex.derivExt σ σ'Γ ((1 - t) • Z' + t • Z)) := by
    have h1 : σ Z' - σ Z =
        (Z' - Z) * ∫ t in (0 : ℝ)..1, Complex.derivExt σ σ'Γ ((1 - t) • Z' + t • Z) := by
      rw [← neg_sub (σ Z), hftc]; ring
    have h_eq : conformalQuot σ Z' Z =
        ∫ t in (0 : ℝ)..1, Complex.derivExt σ σ'Γ ((1 - t) • Z' + t • Z) := by
      rw [conformalQuot_apply, h1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hZZ'_ne)]
    have hseg_bu : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • Z' + t • Z ∈ ball (0 : ℂ) 1 ∪ U := fun t ht ↦ by
      rw [hball_eq]; refine ⟨mem_closedBall_zero_iff.mpr ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · have := mem_sphere_zero_iff_norm.mp hZ'_sph; have := mem_closedBall_zero_iff.mp hZ_cb
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]; nlinarith [ht.1, ht.2]
      · have hdist : ‖((1 - t) • Z' + t • Z) - Z'‖ ≤ ‖Z - Z'‖ := by
          rw [show ((1 - t) • Z' + t • Z) - Z' = t • (Z - Z') by
              simp only [Complex.real_smul]; push_cast; ring, norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left hZZ'_pos.le ht.2
        have hR := mathcalR_le_norm_sub X Z' j; rw [hj, norm_sub_rev] at hR; linarith
    have hint2 := (hcont_d.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn hseg_bu).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    rw [h_eq]; nth_rw 1 [← (by simp : ∫ _ in (0 : ℝ)..1, σ'Γ Z' = σ'Γ Z')]
    exact (intervalIntegral.integral_sub intervalIntegrable_const hint2).symm
  have hω_Z' : OmegaProps ω_Z' := ite_omegaProps _ hω₁ hω₁'
  let M_rad := max c 0 * (3 : ℝ) ^ m * (ω_Z' ‖Z - Z'‖ / ω_Z' (mathcalR X Z' / 2)) *
    ∏ j, ‖Z' - X j‖ ^ (β j)
  have hM_int : ‖∫ t in (0 : ℝ)..1,
      (σ'Γ Z' - Complex.derivExt σ σ'Γ ((1 - t) • Z' + t • Z))‖ ≤ M_rad * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht; let W : ℂ := (1 - t) • Z' + t • Z
    have hW_seg : W ∈ segment ℝ 0 Z' := by
      have hZ_eq : Z = ‖Z‖ • Z' := by
        dsimp only [Z']; rw [nearestCirclePt_def, ite_eq_right hZ_ne0, Complex.real_smul]
        field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZ_ne0)]
      refine ⟨t * (1 - ‖Z‖), 1 - t + t * ‖Z‖,
        mul_nonneg ht.1.le (by linarith [mem_closedBall_zero_iff.mp hZ_cb]),
        by nlinarith [ht.1, ht.2, norm_nonneg Z], by ring, ?_⟩
      dsimp only [W]; rw [smul_zero, zero_add]; nth_rw 2 [hZ_eq]; rw [smul_smul, ← add_smul]
    have hW_norm : ‖W - Z'‖ = t * ‖Z - Z'‖ := by
      rw [show W - Z' = t • (Z - Z') by simp only [W, Complex.real_smul]; push_cast; ring,
        norm_smul, Real.norm_of_nonneg ht.1.le]
    have hW_le : ‖W - Z'‖ ≤ ‖Z - Z'‖ := hW_norm ▸ mul_le_of_le_one_left hZZ'_pos.le ht.2
    have hderiv_bd := derivExt_sub_bound_at hm h_near h_far hZ'_mem
      ⟨Or.inr hW_seg, hW_le.trans (by linarith)⟩
    rw [Complex.derivExt_of_mem_sphere hZ'_sph] at hderiv_bd
    have hprod_bd := (cornerProd_le_of_near_center hβ hZ'_not (hW_le.trans (by linarith))
      (by rw [sub_self, norm_zero]; exact (half_pos hRZ'_pos).le)).1
    have hW_pos : 0 < ‖W - Z'‖ := hW_norm ▸ mul_pos ht.1 hZZ'_pos
    have hω_le := hω_Z'.2.1 hW_pos hZZ'_pos hW_le; have hω_den := hω_Z'.1 _ (half_pos hRZ'_pos)
    rw [norm_sub_rev]
    exact (hderiv_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (div_le_div_of_nonneg_right hω_le hω_den.le)
      (div_nonneg (hω_Z'.1 _ hW_pos).le hω_den.le) (le_max_right _ _))
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))).trans
      ((mul_le_mul_of_nonneg_left hprod_bd (mul_nonneg (le_max_right _ _)
        (div_nonneg (hω_Z'.1 _ hZZ'_pos).le hω_den.le))).trans_eq (by dsimp only [M_rad]; ring))
  rw [hsub_eq]; simpa only [sub_zero, abs_one, mul_one] using hM_int
end ModulusHelpers

/-- **Repaired Lemma 8 (`\label{relatSigCoTLow2}` / `\eqref{Lemm8MainOts}`)**: under the piecewise
Dini modulus hypothesis along `sphere 0 1 ∪ segment ℝ 0 Z₀`, `Complex.derivExt σ σ'Γ S - d(S, Z)`
satisfies the universal modulus bound across `Z ∈ closedBall 0 1 \ cornerSet X`. -/
theorem exists_upper_bound_deriv_sub_conformalQuot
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
    ∃ C > 0, ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ Z →
        ‖Complex.derivExt σ σ'Γ S - conformalQuot σ S Z‖ ≤
          C * min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
              cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1 *
            (∏ j, ‖S - X j‖ ^ (β j) + ∏ j, (‖S - X j‖ + ‖Z - X j‖) ^ (β j)) := by
  have hω₁ : OmegaProps ω₁ := ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
  have hω₁' : OmegaProps ω₁' := ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_upper_bound_conformalQuot hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hβ h_deriv_bound
  let C_mod := max (14 / 3) (2 * (ω₁ 1 + ω₁' 1) / min (ω₁ ((3 / 16) * r₀)) (ω₁' ((3 / 16) * r₀)))
  let C_near := (Real.pi + 2) * max c 0 * (3 : ℝ) ^ (2 * m) * C_mod
  refine ⟨4 * (max c 0 + C₆) + C_near, by positivity, fun Z hZ S hS hSZ ↦ ?_⟩
  have hRZ_pos := (mathcalR_pos_iff hm Z).mpr hZ.2; have hcm := cornerModulus_props X r₀ hω₁ hω₁' Z
  have hSZ_pos := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ)
  let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
    cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1
  let P_S := ∏ j, ‖S - X j‖ ^ (β j); let P_SZ := ∏ j, (‖S - X j‖ + ‖Z - X j‖) ^ (β j)
  have hK_nn : 0 ≤ K_min :=
    le_min (div_nonneg (hcm.1 _ hSZ_pos).le (hcm.1 _ (half_pos hRZ_pos)).le) zero_le_one
  have hPS_nn : 0 ≤ P_S := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hPSZ_nn : 0 ≤ P_SZ := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hC_mod_nn : 0 ≤ C_mod := (by norm_num : (0 : ℝ) ≤ 14 / 3).trans (le_max_left _ _)
  have hC_near_nn : 0 ≤ C_near := by positivity
  by_cases hfar : mathcalR X Z / 8 ≤ ‖S - Z‖
  · have hq : (1 / 4 : ℝ) ≤ K_min := cornerModulus_min_ge_quarter r₀ hm hω₁ hω₁' hZ.2 hfar
    have h1_4K : 1 ≤ 4 * K_min := by linarith
    have hdS : ‖Complex.derivExt σ σ'Γ S‖ ≤ max c 0 * P_S :=
      (h_deriv_bound S ⟨sphere_subset_closedBall hS.1, hS.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hPS_nn)
    have hqS := hC₆ Z hZ S hS hSZ
    calc ‖Complex.derivExt σ σ'Γ S - conformalQuot σ S Z‖
        ≤ (max c 0 + C₆) * 1 * (P_S + P_SZ) := (norm_sub_le _ _).trans
          (by linarith [mul_nonneg (le_max_right c 0) hPSZ_nn, mul_nonneg hC₆_pos.le hPS_nn])
      _ ≤ (max c 0 + C₆) * (4 * K_min) * (P_S + P_SZ) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1_4K (by linarith [le_max_right c 0, hC₆_pos]))
          (add_nonneg hPS_nn hPSZ_nn)
      _ ≤ (4 * (max c 0 + C₆) + C_near) * K_min * (P_S + P_SZ) := by
          rw [show (max c 0 + C₆) * (4 * K_min) * (P_S + P_SZ) =
            (4 * (max c 0 + C₆)) * K_min * (P_S + P_SZ) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hK_nn)
            (add_nonneg hPS_nn hPSZ_nn)
  · have hnear : ‖S - Z‖ < mathcalR X Z / 8 := lt_of_not_ge hfar
    have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
    have hpowm : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hckp : 0 ≤ max c 0 * C_mod * K_min * P_S :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hC_mod_nn) hK_nn) hPS_nn
    suffices h_ps : ‖σ'Γ S - conformalQuot σ S Z‖ ≤ C_near * K_min * P_S by
      rw [Complex.derivExt_of_mem_sphere hS.1]
      exact h_ps.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPSZ_nn)
        (mul_nonneg hC_near_nn hK_nn)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith [le_max_right c 0, hC₆_pos]) hK_nn) (add_nonneg hPS_nn hPSZ_nn)))
    by_cases hZ_sph : Z ∈ sphere (0 : ℂ) 1
    · have ⟨h1, h2⟩ := boundary_arc_and_deriv_le_CM hm hX hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ hω₁ hω₁'
        h_mod_near h_mod_far hS ⟨hZ_sph, hZ.2⟩ hZ.1 hZ.2 hSZ hSZ_pos (by linarith) (by linarith)
        (by linarith) (fun h ↦ h.trans (by linarith))
      have htri : ‖σ'Γ S - conformalQuot σ S Z‖ ≤
          ‖σ'Γ S - σ'Γ Z‖ + ‖σ'Γ Z - conformalQuot σ S Z‖ := by
        rw [show σ'Γ S - conformalQuot σ S Z = (σ'Γ S - σ'Γ Z) + (σ'Γ Z - conformalQuot σ S Z)
          by ring]; exact norm_add_le _ _
      exact htri.trans ((add_le_add h1 h2).trans (calc
        max c 0 * (C_mod * K_min) * P_S +
            (Real.pi / 2) * max c 0 * (3 : ℝ) ^ m * (C_mod * K_min) * P_S
          = (1 + (Real.pi / 2) * (3 : ℝ) ^ m) * (max c 0 * C_mod * K_min * P_S) := by ring
        _ ≤ ((Real.pi + 2) * (3 : ℝ) ^ (2 * m)) * (max c 0 * C_mod * K_min * P_S) :=
            mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos, hpow1, hpowm]) hckp
        _ = C_near * K_min * P_S := by dsimp only [C_near]; ring))
    · have hZ_ball : Z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_ne
        (mem_closedBall_zero_iff.mp hZ.1) (fun h ↦ hZ_sph (mem_sphere_zero_iff_norm.mpr h)))
      let Z' := nearestCirclePt Z
      have hZZ'_le : ‖Z - Z'‖ ≤ ‖S - Z‖ := by
        have h1 : ‖S‖ ≤ ‖S - Z‖ + ‖Z‖ := by simpa [sub_add_cancel] using norm_add_le (S - Z) Z
        rw [norm_sub_nearestCirclePt hZ.1]; rw [mem_sphere_zero_iff_norm.mp hS.1] at h1; linarith
      obtain ⟨hZ'_mem, hRZ'_low, hrad⟩ := radial_segment_deriv_sub_conformalQuot_le_omega hm hX
        hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont hβ hω₁ hω₁' h_mod_near h_mod_far ⟨hZ_ball, hZ.2⟩
        (hZZ'_le.trans hnear.le)
      have hRZ'_up : mathcalR X Z' ≤ mathcalR X Z + ‖Z - Z'‖ := by
        linarith [(abs_sub_le_iff.mp (norm_sub_le_mathcalR X Z Z')).2]
      have hZZ'_pos : 0 < ‖Z - Z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
        have h1 := mem_sphere_zero_iff_norm.mp hZ'_mem.1
        rw [show nearestCirclePt Z = Z from h.symm] at h1; linarith [mem_ball_zero_iff.mp hZ_ball])
      have hSZ'_le : ‖S - Z'‖ ≤ 2 * ‖S - Z‖ := by
        have := norm_add_le (S - Z) (Z - Z')
        rw [show (S - Z) + (Z - Z') = S - Z' by ring] at this; linarith
      have hSZ'_half : ‖S - Z'‖ ≤ mathcalR X Z' / 2 := by linarith
      have hω_rad := omega_ratio_le_cornerModulus_min hm hX hr₀_pos hω₁ hω₁' hZ'_mem.2 hZ.1 hZ.2
        (by linarith) (fun h ↦ by linarith) hZZ'_pos hSZ_pos (by linarith) (by linarith)
      dsimp only at hrad hω_rad
      have hprod_Z' := (cornerProd_le_of_near_center hβ hZ'_mem.2
        (by rw [sub_self, norm_zero]; linarith) hSZ'_half).1
      have hrad_bd : ‖σ'Γ Z' - conformalQuot σ Z' Z‖ ≤
          max c 0 * (3 : ℝ) ^ (2 * m) * (C_mod * K_min) * P_S := by
        have hpow : (3 : ℝ) ^ m * (3 : ℝ) ^ m = (3 : ℝ) ^ (2 * m) := by rw [← pow_add, two_mul]
        exact (hrad.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω_rad
          (by positivity)) (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
          ).trans ((mul_le_mul_of_nonneg_left hprod_Z' (by positivity)).trans_eq
            (by rw [← hpow]; ring))
      rcases eq_or_ne S Z' with rfl | hSZ'
      · exact hrad_bd.trans (calc max c 0 * (3 : ℝ) ^ (2 * m) * (C_mod * K_min) * P_S
            = 1 * (max c 0 * (3 : ℝ) ^ (2 * m) * C_mod * K_min * P_S) := by ring
          _ ≤ (Real.pi + 2) * (max c 0 * (3 : ℝ) ^ (2 * m) * C_mod * K_min * P_S) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
          _ = C_near * K_min * P_S := by dsimp only [C_near]; ring)
      · have ⟨h1, h2⟩ := boundary_arc_and_deriv_le_CM hm hX hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ hω₁ hω₁'
          h_mod_near h_mod_far hS hZ'_mem hZ.1 hZ.2 hSZ' hSZ_pos hSZ'_half hSZ'_le (by linarith)
          (fun h ↦ by linarith)
        have hq_id : conformalQuot σ S Z - conformalQuot σ S Z' =
            ((Z - Z') / (S - Z)) * (conformalQuot σ S Z' - conformalQuot σ Z' Z) := by
          have hZZ'_sub : Z' - Z ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hZZ'_pos
          rw [conformalQuot_apply, conformalQuot_apply, conformalQuot_apply]
          field_simp [sub_ne_zero.mpr hSZ, sub_ne_zero.mpr hSZ', hZZ'_sub]; ring
        have hq_le : ‖conformalQuot σ S Z - conformalQuot σ S Z'‖ ≤
            ‖σ'Γ Z' - conformalQuot σ S Z'‖ + ‖σ'Γ Z' - conformalQuot σ Z' Z‖ := by
          rw [hq_id, norm_mul, norm_div]
          refine ((mul_le_mul_of_nonneg_right ((div_le_one hSZ_pos).mpr hZZ'_le) (norm_nonneg _)
            ).trans_eq (by rw [one_mul]; congr 1; ring)).trans
            ((norm_sub_le (σ'Γ Z' - conformalQuot σ Z' Z) _).trans_eq (add_comm _ _))
        have htri : ‖σ'Γ S - conformalQuot σ S Z‖ ≤ ‖σ'Γ S - σ'Γ Z'‖ +
            2 * ‖σ'Γ Z' - conformalQuot σ S Z'‖ + ‖σ'Γ Z' - conformalQuot σ Z' Z‖ := by
          have := norm_sub_le (σ'Γ S - σ'Γ Z') (conformalQuot σ S Z - σ'Γ Z')
          have := norm_sub_le (conformalQuot σ S Z - conformalQuot σ S Z')
            (σ'Γ Z' - conformalQuot σ S Z')
          rw [show (σ'Γ S - σ'Γ Z') - (conformalQuot σ S Z - σ'Γ Z') =
              σ'Γ S - conformalQuot σ S Z by ring,
            show (conformalQuot σ S Z - conformalQuot σ S Z') -
              (σ'Γ Z' - conformalQuot σ S Z') = conformalQuot σ S Z - σ'Γ Z' by ring] at *
          linarith [norm_sub_rev (conformalQuot σ S Z) (σ'Γ Z')]
        calc ‖σ'Γ S - conformalQuot σ S Z‖
            ≤ max c 0 * (C_mod * K_min) * P_S +
                2 * ((Real.pi / 2) * max c 0 * (3 : ℝ) ^ m * (C_mod * K_min) * P_S) +
                max c 0 * (3 : ℝ) ^ (2 * m) * (C_mod * K_min) * P_S := by linarith
          _ = (1 + Real.pi * (3 : ℝ) ^ m + (3 : ℝ) ^ (2 * m)) *
                (max c 0 * C_mod * K_min * P_S) := by ring
          _ ≤ ((Real.pi + 2) * (3 : ℝ) ^ (2 * m)) * (max c 0 * C_mod * K_min * P_S) :=
              mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos, hpow1, hpowm]) hckp
          _ = C_near * K_min * P_S := by dsimp only [C_near]; ring

private lemma starRingEnd_conformalQuot_mul_inv_of_mem_sphere (σ : ℂ → ℂ) {S T : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1) (hT : T ∈ sphere (0 : ℂ) 1) :
    starRingEnd ℂ (conformalQuot σ S T) * (S * T)⁻¹ = -starRingEnd ℂ (σ S - σ T) / (S - T) := by
  rcases eq_or_ne S T with rfl | hST
  · simp [conformalQuot_apply]
  · have hS0 : S ≠ 0 := fun h ↦ by simpa [h] using mem_sphere_zero_iff_norm.mp hS
    have hT0 : T ≠ 0 := fun h ↦ by simpa [h] using mem_sphere_zero_iff_norm.mp hT
    have hconjS : starRingEnd ℂ S = S⁻¹ := eq_inv_of_mul_eq_one_right
      (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hS]; simp)
    have hconjT : starRingEnd ℂ T = T⁻¹ := eq_inv_of_mul_eq_one_right
      (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hT]; simp)
    rw [conformalQuot_apply, map_div₀, map_sub (starRingEnd ℂ) S T, hconjS, hconjT,
      show S⁻¹ - T⁻¹ = -(S - T) / (S * T) by field_simp [hS0, hT0]; ring]
    field_simp [sub_ne_zero.mpr hST, hS0, hT0]

lemma conformalQuotRe_eq_of_mem_sphere (σ : ℂ → ℂ) {S T : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1) (hT : T ∈ sphere (0 : ℂ) 1) :
    conformalQuotRe σ S T =
      (conformalQuot σ S T - starRingEnd ℂ (conformalQuot σ S T) * (S * T)⁻¹) / 2 := by
  rw [starRingEnd_conformalQuot_mul_inv_of_mem_sphere σ hS hT, conformalQuotRe_apply,
    conformalRe_apply, conformalRe_apply, conformalQuot_apply, ← Complex.sub_re,
    show (((σ S - σ T).re : ℝ) : ℂ) = ((σ S - σ T) + starRingEnd ℂ (σ S - σ T)) / 2 by
      rw [Complex.add_conj]; push_cast; ring]; ring

lemma conformalQuotIm_eq_of_mem_sphere (σ : ℂ → ℂ) {S T : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1) (hT : T ∈ sphere (0 : ℂ) 1) :
    conformalQuotIm σ S T = (conformalQuot σ S T +
      starRingEnd ℂ (conformalQuot σ S T) * (S * T)⁻¹) / (2 * Complex.I) := by
  rw [starRingEnd_conformalQuot_mul_inv_of_mem_sphere σ hS hT, conformalQuotIm_apply,
    conformalIm_apply, conformalIm_apply, conformalQuot_apply, ← Complex.sub_im,
    show (((σ S - σ T).im : ℝ) : ℂ) = ((σ S - σ T) - starRingEnd ℂ (σ S - σ T)) / (2 * Complex.I)
      by rw [Complex.sub_conj]; push_cast; field_simp [Complex.I_ne_zero] ]; ring

lemma norm_unit_conj_pair_sub_le {A₁ A₂ B₁ B₂ : ℂ} (hB₂ : ‖B₂‖ = 1) :
    ‖(A₁ - starRingEnd ℂ A₁ * B₁) / 2 - (A₂ - starRingEnd ℂ A₂ * B₂) / 2‖ +
      ‖(A₁ + starRingEnd ℂ A₁ * B₁) / (2 * Complex.I) -
        (A₂ + starRingEnd ℂ A₂ * B₂) / (2 * Complex.I)‖ ≤ 2 * ‖A₁ - A₂‖ + ‖A₁‖ * ‖B₁ - B₂‖ := by
  let D : ℂ := starRingEnd ℂ (A₁ - A₂) * B₂ + starRingEnd ℂ A₁ * (B₁ - B₂)
  have hD : starRingEnd ℂ A₁ * B₁ - starRingEnd ℂ A₂ * B₂ = D := by
    dsimp only [D]; rw [map_sub]; ring
  have hD_le : ‖D‖ ≤ ‖A₁ - A₂‖ + ‖A₁‖ * ‖B₁ - B₂‖ := (norm_add_le _ _).trans_eq
    (by rw [norm_mul, Complex.norm_conj, hB₂, mul_one, norm_mul, Complex.norm_conj])
  have h1 : ‖(A₁ - starRingEnd ℂ A₁ * B₁) / 2 - (A₂ - starRingEnd ℂ A₂ * B₂) / 2‖ ≤
      (‖A₁ - A₂‖ + ‖D‖) / 2 := by
    rw [show (A₁ - starRingEnd ℂ A₁ * B₁) / 2 - (A₂ - starRingEnd ℂ A₂ * B₂) / 2 =
      ((A₁ - A₂) - D) / 2 by rw [← hD]; ring, norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
  have h2 : ‖(A₁ + starRingEnd ℂ A₁ * B₁) / (2 * Complex.I) -
      (A₂ + starRingEnd ℂ A₂ * B₂) / (2 * Complex.I)‖ ≤ (‖A₁ - A₂‖ + ‖D‖) / 2 := by
    rw [show (A₁ + starRingEnd ℂ A₁ * B₁) / (2 * Complex.I) -
      (A₂ + starRingEnd ℂ A₂ * B₂) / (2 * Complex.I) = ((A₁ - A₂) + D) / (2 * Complex.I) by
        rw [← hD]; ring, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
  linarith

lemma norm_mul_inv_sub_mul_inv_of_mem_sphere {S U V : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1) (hU : U ∈ sphere (0 : ℂ) 1) (hV : V ∈ sphere (0 : ℂ) 1) :
    ‖(S * U)⁻¹ - (S * V)⁻¹‖ = ‖U - V‖ := by
  have hS1 := mem_sphere_zero_iff_norm.mp hS; have hU1 := mem_sphere_zero_iff_norm.mp hU
  have hV1 := mem_sphere_zero_iff_norm.mp hV
  have hS0 := norm_ne_zero_iff.mp (hS1 ▸ one_ne_zero)
  have hU0 := norm_ne_zero_iff.mp (hU1 ▸ one_ne_zero)
  have hV0 := norm_ne_zero_iff.mp (hV1 ▸ one_ne_zero)
  rw [show (S * U)⁻¹ - (S * V)⁻¹ = -(U - V) / (S * U * V) by field_simp [hS0, hU0, hV0]; ring,
    norm_div, norm_neg, norm_mul, norm_mul, hS1, hU1, hV1, mul_one, mul_one, div_one]

lemma norm_sub_le_two_mul_cornerModulus_min {m : ℕ} {X : Fin m → ℂ} (r₀ : ℝ)
    {ω₁ ω₁' : ℝ → ℝ} (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁')
    {S T : ℂ} (hS : S ∈ sphere (0 : ℂ) 1) (hT : T ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hST : S ≠ T) : ‖S - T‖ ≤ 2 * min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
      cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1 := by
  have hcm := cornerModulus_props X r₀ hω₁ hω₁' T; have hRT_pos := (mathcalR_pos_iff hm T).mpr hT.2
  have hRT_le : mathcalR X T ≤ 2 := (mathcalR_le_norm_sub X T ⟨0, hm⟩).trans ((norm_sub_le _ _
    ).trans (by
      rw [mem_sphere_zero_iff_norm.mp hT.1, mem_sphere_zero_iff_norm.mp (hX ⟨0, hm⟩)]; norm_num))
  have hST_le : ‖S - T‖ ≤ 2 := (norm_sub_le _ _).trans
    (by rw [mem_sphere_zero_iff_norm.mp hS, mem_sphere_zero_iff_norm.mp hT.1]; norm_num)
  rw [mul_min_of_nonneg _ _ zero_le_two, mul_one]
  exact le_min (hcm.2.2.id_le_const_mul_of_le_one hcm.1 hcm.2.1
    ⟨half_pos hRT_pos, by linarith⟩ ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hST), hST_le⟩) hST_le

/-- **Repaired Lemma 8, boundary component form**: on boundary pairs
`T, S ∈ sphere 0 1 \ cornerSet X` with `S ≠ T`, `circleDerivRe σ'Γ S` and `circleDerivIm σ'Γ S`
satisfy the modulus-of-continuity estimate against `conformalQuotRe` and `conformalQuotIm`. -/
theorem exists_upper_bound_circleDeriv_sub_conformalQuot_components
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
    ∃ C > 0, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
        ‖circleDerivRe σ'Γ S - conformalQuotRe σ S T‖ +
            ‖circleDerivIm σ'Γ S - conformalQuotIm σ S T‖ ≤
          C * min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
              cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1 *
            (∏ j, ‖S - X j‖ ^ (β j) + ∏ j, (‖S - X j‖ + ‖T - X j‖) ^ (β j)) := by
  obtain ⟨C₈, hC₈_pos, hC₈⟩ := exists_upper_bound_deriv_sub_conformalQuot hm hX hX_inj hσ_cont
    hσ_diff hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos
    hω₁'_mono hω₁'_sub h_mod_near h_mod_far
  refine ⟨2 * C₈ + 2 * max c 0, by positivity, fun T hT S hS hST ↦ ?_⟩
  let K_min := min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
    cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1
  let P_S := ∏ j, ‖S - X j‖ ^ (β j); let P_ST := ∏ j, (‖S - X j‖ + ‖T - X j‖) ^ (β j)
  have hPS_nn : 0 ≤ P_S := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hPST_nn : 0 ≤ P_ST := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hB₂ : ‖(S * T)⁻¹‖ = 1 := by
    rw [norm_inv, norm_mul, mem_sphere_zero_iff_norm.mp hS.1, mem_sphere_zero_iff_norm.mp hT.1,
      mul_one, inv_one]
  have halg : ‖circleDerivRe σ'Γ S - conformalQuotRe σ S T‖ +
      ‖circleDerivIm σ'Γ S - conformalQuotIm σ S T‖ ≤
      2 * ‖σ'Γ S - conformalQuot σ S T‖ + ‖σ'Γ S‖ * ‖S - T‖ := by
    rw [circleDerivRe_apply, circleDerivIm_apply, conformalQuotRe_eq_of_mem_sphere σ hS.1 hT.1,
      conformalQuotIm_eq_of_mem_sphere σ hS.1 hT.1]
    refine (norm_unit_conj_pair_sub_le hB₂).trans_eq ?_
    rw [show S ^ (-2 : ℤ) = (S * S)⁻¹ by rw [zpow_neg, zpow_two],
      norm_mul_inv_sub_mul_inv_of_mem_sphere hS.1 hS.1 hT.1]
  have hd_bd := hC₈ T ⟨sphere_subset_closedBall hT.1, hT.2⟩ S hS hST
  rw [Complex.derivExt_of_mem_sphere hS.1] at hd_bd
  have hσS_bd : ‖σ'Γ S‖ ≤ max c 0 * (P_S + P_ST) := by
    have h1 := h_deriv_bound S ⟨sphere_subset_closedBall hS.1, hS.2⟩
    rw [Complex.derivExt_of_mem_sphere hS.1] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hPS_nn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPST_nn) (le_max_right _ _)))
  have hST_bd : ‖S - T‖ ≤ 2 * K_min := norm_sub_le_two_mul_cornerModulus_min r₀ hm hX
    ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩ ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ hS.1 hT hST
  calc ‖circleDerivRe σ'Γ S - conformalQuotRe σ S T‖ +
        ‖circleDerivIm σ'Γ S - conformalQuotIm σ S T‖
      ≤ 2 * (C₈ * K_min * (P_S + P_ST)) + (max c 0 * (P_S + P_ST)) * (2 * K_min) :=
        halg.trans (add_le_add (mul_le_mul_of_nonneg_left hd_bd zero_le_two)
          (mul_le_mul hσS_bd hST_bd (norm_nonneg _) (by positivity)))
    _ = (2 * C₈ + 2 * max c 0) * K_min * (P_S + P_ST) := by ring

end RepairedModuli
end Papers.arxiv_2504_17351
