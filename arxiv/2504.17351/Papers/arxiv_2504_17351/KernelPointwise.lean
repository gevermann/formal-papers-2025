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

public import Papers.arxiv_2504_17351.HypercomplexKernels
public import Papers.arxiv_2504_17351.ConformalQuotientDiff

import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Pointwise Kernel Bounds, Frontier Reduction, and Product-Ratio Estimates

This module formalizes the boundary-frontier reduction (`\varphi_l(\widetilde{σ}(S))` in class
`\mathcal{K}\{γ_j\}`), two-point geometric comparability, product-ratio estimates
(`\eqref{Drib-oz}`, `\eqref{Drib-oz-2}`, `\eqref{Dob-drob-oz-2}`), circle measurability, and
pointwise modulus and difference estimates needed for Lemma 10 of
S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method for solving piecewise continuous biharmonic
problem in domains with corner points" (`arXiv:2504.17351v1`), proved under standard Lean axioms.

## Main declarations

* `frontier_image_ball_eq_image_sphere`, `mem_frontier_sdiff_range_iff_mem_sphere`,
  `pullbackDensity_isInClassK_of_satisfiesCornerProductBound`: topological frontier identification
  and reduction of `SatisfiesCornerProductBound` to `IsInClassK` on `sphere 0 1 \ cornerSet X`.
* `norm_sub_add_norm_sub_comparable`, `prod_rpow_quot_global_le`, `prod_rpow_quot_local_le`,
  `prod_rpow_diff_global_le`, `prod_rpow_diff_local_le`: global and local corner product-ratio
  bounds.
* `aestronglyMeasurable_kernelOmega1`, `aestronglyMeasurable_kernelOmega2Reg`,
  `aestronglyMeasurable_kernelOmega2`: circle `AEStronglyMeasurable` criteria.

## Source correspondence

Formalizes `\eqref{sumAjBj}`–`\eqref{Dob-drob-oz-2}` and the pointwise geometric/measurability
results supporting Lemma 10 of
`main.tex` (`arXiv:2504.17351v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Frontier Identification and Pullback Class `K{γ_j}` Reduction -/

section FrontierAndPullback

/-- The conformal image `σ '' ball 0 1` is open, and its topological frontier equals
`σ '' sphere 0 1`. -/
theorem frontier_image_ball_eq_image_sphere {σ : ℂ → ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1)) :
    IsOpen (σ '' ball (0 : ℂ) 1) ∧
      frontier (σ '' ball (0 : ℂ) 1) = σ '' sphere (0 : ℂ) 1 := by
  have hopen : IsOpen (σ '' ball (0 : ℂ) 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hσ_diff
      (hσ_inj.mono ball_subset_closedBall)
  refine ⟨hopen, ?_⟩
  have hclos : closure (σ '' ball (0 : ℂ) 1) = σ '' closedBall (0 : ℂ) 1 := by
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hσ_cont).isClosed) ?_
    rintro _ ⟨Z, hZ, rfl⟩
    exact ((hσ_cont Z hZ).mono ball_subset_closedBall).mem_closure_image
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  change closure (σ '' ball (0 : ℂ) 1) \ interior (σ '' ball (0 : ℂ) 1) = _
  rw [hopen.interior_eq, hclos, ← ball_union_sphere (x := (0 : ℂ)) (ε := 1), image_union]
  ext w; simp only [Set.mem_sdiff, mem_union, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨hw | ⟨z, hz_sph, rfl⟩, hnot⟩
    · exact False.elim (hnot hw)
    · exact ⟨z, hz_sph, rfl⟩
  · rintro ⟨z, hz_sph, rfl⟩
    refine ⟨Or.inr ⟨z, hz_sph, rfl⟩, fun ⟨u, hu_ball, heq⟩ ↦ ?_⟩
    rw [hσ_inj (ball_subset_closedBall hu_ball) (sphere_subset_closedBall hz_sph) heq] at hu_ball
    linarith [mem_ball_zero_iff.mp hu_ball, mem_sphere_zero_iff_norm.mp hz_sph]

/-- Equivalence between `σ S ∈ frontier (σ '' ball 0 1) \ Set.range (fun j ↦ σ (X j))` and
`S ∈ sphere 0 1 \ cornerSet X`, plus unique boundary preimages. -/
theorem mem_frontier_sdiff_range_iff_mem_sphere {m : ℕ} {X : Fin m → ℂ} {σ : ℂ → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1)) :
    (∀ S ∈ sphere (0 : ℂ) 1,
      σ S ∈ frontier (σ '' ball (0 : ℂ) 1) \ Set.range (fun j ↦ σ (X j)) ↔
        S ∈ sphere (0 : ℂ) 1 \ cornerSet X) ∧
    (∀ z ∈ frontier (σ '' ball (0 : ℂ) 1) \ Set.range (fun j ↦ σ (X j)),
      ∃! S ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ S = z) := by
  have hfront := (frontier_image_ball_eq_image_sphere hσ_cont hσ_diff hσ_inj).2
  have hmem : ∀ S ∈ sphere (0 : ℂ) 1,
      σ S ∈ frontier (σ '' ball (0 : ℂ) 1) \ Set.range (fun j ↦ σ (X j)) ↔
        S ∈ sphere (0 : ℂ) 1 \ cornerSet X := fun S hS ↦ by
    rw [hfront]
    refine ⟨fun ⟨_, hnot⟩ ↦ ⟨hS, fun ⟨j, hj⟩ ↦ hnot ⟨j, congrArg σ hj⟩⟩,
      fun ⟨_, hnot⟩ ↦ ⟨⟨S, hS, rfl⟩, fun ⟨j, hj⟩ ↦ hnot ⟨j,
        hσ_inj (sphere_subset_closedBall (hX j)) (sphere_subset_closedBall hS) hj⟩⟩⟩
  refine ⟨hmem, fun z hz ↦ ?_⟩
  have hz_im : z ∈ σ '' sphere (0 : ℂ) 1 := hfront ▸ hz.1
  obtain ⟨S, hS_sph, rfl⟩ := hz_im
  refine ⟨S, ⟨(hmem S hS_sph).mp hz, rfl⟩, fun S' ⟨hS', hσS'⟩ ↦
    hσ_inj (sphere_subset_closedBall hS'.1) (sphere_subset_closedBall hS_sph) hσS'⟩

/-- Reduction of `SatisfiesCornerProductBound` on the image domain `σ '' ball 0 1` to
`IsInClassK X γ (pullbackDensity φ σ)` with `γ j = (β j + 1) * α j`. -/
theorem pullbackDensity_isInClassK_of_satisfiesCornerProductBound
    {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ} {β α : Fin m → ℝ} {r₀ c₂ : ℝ} {φ : ℂ → ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall 0 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere 0 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (hα_pos : ∀ j, 0 < α j)
    (hα_lt : ∀ j, α j < if β j < 0 then 1 else 1 / (β j + 1))
    (hφ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ) :
    let γ : Fin m → ℝ := fun j ↦ (β j + 1) * α j
    let γ' : Fin m → ℝ := fun j ↦ if β j < 0 then -(β j) else 0
    (∀ j, 0 < γ j) ∧ (∀ j, 0 ≤ γ' j) ∧ (∀ j, γ j + γ' j < 1) ∧
      IsInClassK X γ (pullbackDensity φ σ) := by
  intro γ γ'
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ mul_pos (by linarith [(hβ j).1]) (hα_pos j)
  have hγ'_nn : ∀ j, 0 ≤ γ' j := fun j ↦ by
    dsimp only [γ']; split_ifs with h <;> linarith
  have hγγ'_lt : ∀ j, γ j + γ' j < 1 := fun j ↦ by
    have hβ1 : 0 < β j + 1 := by linarith [(hβ j).1]
    have hlt := hα_lt j
    dsimp only [γ, γ']
    split_ifs with h
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')] at hlt
      nlinarith
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)] at hlt
      have hmul : (β j + 1) * α j < (β j + 1) * (1 / (β j + 1)) :=
        mul_lt_mul_of_pos_left hlt hβ1
      rw [mul_one_div_cancel hβ1.ne'] at hmul
      linarith
  have hγ_lt : ∀ j, γ j < 1 := fun j ↦ by linarith [hγ'_nn j, hγγ'_lt j]
  obtain ⟨hφ_cont, c_φ, hc_φ_nn, hφ_bd⟩ := (satisfiesCornerProductBound_iff _ _ _ _).mp hφ
  have hfront_map := (mem_frontier_sdiff_range_iff_mem_sphere hX hσ_cont hσ_diff hσ_inj).1
  have hψ_cont : ContinuousOn (pullbackDensity φ σ) (sphere (0 : ℂ) 1 \ cornerSet X) := by
    rw [show pullbackDensity φ σ = φ ∘ σ from funext fun _ ↦ pullbackDensity_apply _ _ _]
    exact hφ_cont.comp (hσ_cont.mono (sdiff_subset.trans sphere_subset_closedBall))
      fun S hS ↦ (hfront_map S hS.1).mpr hS
  obtain ⟨C_low, hC_low_pos, hC_low⟩ := exists_lower_bound_sub_corner hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low
  let C_prod : ℝ := c_φ * ∏ j : Fin m, C_low ^ (-(α j))
  have hC_prod_nn : 0 ≤ C_prod :=
    mul_nonneg hc_φ_nn (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg hC_low_pos.le _)
  refine ⟨hγ_pos, hγ'_nn, hγγ'_lt, ?_⟩
  rw [isInClassK_iff]
  refine ⟨hγ_lt, hψ_cont, C_prod, hC_prod_nn, fun S hS ↦ ?_⟩
  have hS_cb : S ∈ closedBall (0 : ℂ) 1 \ cornerSet X := ⟨sphere_subset_closedBall hS.1, hS.2⟩
  have h_fac : ∀ j : Fin m,
      ‖σ S - σ (X j)‖ ^ (-(α j)) ≤ C_low ^ (-(α j)) * ‖S - X j‖ ^ (-(γ j)) := fun j ↦ by
    have hSX_pos : 0 < ‖S - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨j, h.symm⟩)
    have hlow_j := hC_low j S hS_cb
    have hpos_j : 0 < C_low * ‖S - X j‖ ^ (β j + 1) :=
      mul_pos hC_low_pos (Real.rpow_pos_of_pos hSX_pos _)
    have hrp := Real.rpow_le_rpow_of_nonpos hpos_j hlow_j (neg_nonpos.mpr (hα_pos j).le)
    refine hrp.trans_eq ?_
    rw [Real.mul_rpow hC_low_pos.le (Real.rpow_nonneg hSX_pos.le _),
      ← Real.rpow_mul hSX_pos.le]
    congr 2; dsimp only [γ]; ring
  have hprod_le : ∏ j : Fin m, ‖σ S - σ (X j)‖ ^ (-(α j)) ≤
      (∏ j : Fin m, C_low ^ (-(α j))) * ∏ j : Fin m, ‖S - X j‖ ^ (-(γ j)) :=
    (prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      fun j _ ↦ h_fac j).trans_eq Finset.prod_mul_distrib
  rw [pullbackDensity_apply]
  exact (hφ_bd (σ S) ((hfront_map S hS.1).mpr hS)).trans
    ((mul_le_mul_of_nonneg_left hprod_le hc_φ_nn).trans_eq (by dsimp only [C_prod]; ring))

end FrontierAndPullback

/-! ### Section 2: Geometric Comparability and Product-Ratio Bounds -/

section ProductRatioBounds

/-- Two-point corner-distance comparability under `2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖`. -/
theorem norm_sub_add_norm_sub_comparable {S Z Z₀ Xk : ℂ}
    (h2 : 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖) :
    ‖Z₀ - Xk‖ ≤ 2 * (‖S - Xk‖ + ‖Z - Xk‖) ∧
      ‖S - Xk‖ + ‖Z₀ - Xk‖ ≤ 3 * (‖S - Xk‖ + ‖Z - Xk‖) ∧
      ‖S - Xk‖ + ‖Z - Xk‖ ≤ (3 / 2) * (‖S - Xk‖ + ‖Z₀ - Xk‖) ∧
      ‖Z - Xk‖ + ‖Z₀ - Xk‖ ≤ (5 / 2) * (‖S - Xk‖ + ‖Z₀ - Xk‖) := by
  have hSZ₀ : ‖S - Z₀‖ ≤ ‖S - Xk‖ + ‖Z₀ - Xk‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_le (S - Xk) (Z₀ - Xk)
  have hZ₀Z : ‖Z₀ - Xk‖ ≤ ‖Z - Z₀‖ + ‖Z - Xk‖ := by
    simpa [sub_sub_sub_cancel_left, add_comm] using norm_sub_le (Z - Xk) (Z - Z₀)
  have hZZ₀ : ‖Z - Xk‖ ≤ ‖Z - Z₀‖ + ‖Z₀ - Xk‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (Z - Z₀) (Z₀ - Xk)
  have h1 : ‖Z₀ - Xk‖ ≤ 2 * (‖S - Xk‖ + ‖Z - Xk‖) := by
    linarith [norm_nonneg (S - Xk), norm_nonneg (Z - Xk)]
  refine ⟨h1, by linarith [norm_nonneg (S - Xk), norm_nonneg (Z - Xk)],
    by linarith [norm_nonneg (S - Xk)], by linarith [norm_nonneg (S - Xk)]⟩

private lemma one_le_prod_nn' {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_nn' s (fun _ _ ↦ zero_le_one) hf

private lemma prod_rpow_neg_le_div_mathcalR {m : ℕ} {X : Fin m → ℂ} (hm : 0 < m)
    (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {p : Fin m → ℝ} {p_top : ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_top : ∀ k, p k ≤ p_top) :
    ∃ C > 0, ∀ W ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ∏ k, ‖W - X k‖ ^ (-(p k)) ≤ C / (mathcalR X W) ^ p_top := by
  have hR₀_pos : 0 < mathcalR0 X := mathcalR0_pos hX_inj
  let K : ℝ := ∏ k : Fin m, max ((mathcalR0 X / 2) ^ (-(p k))) 1
  have hK_pos : 0 < K := Finset.prod_pos fun _ _ ↦ zero_lt_one.trans_le (le_max_right _ _)
  let k₀ : Fin m := ⟨0, hm⟩
  have hp_top_nn : 0 ≤ p_top := (hp_nn k₀).trans (hp_top k₀)
  let C : ℝ := 2 ^ p_top * K
  refine ⟨C, by positivity, fun W hW ↦ ?_⟩
  have hRW_pos : 0 < mathcalR X W := (mathcalR_pos_iff hm W).mpr hW.2
  have hRW_le2 : mathcalR X W ≤ 2 := by
    linarith [mathcalR_le_norm_sub X W k₀, mem_closedBall_zero_iff.mp hW.1,
      mem_sphere_zero_iff_norm.mp (hX k₀), norm_sub_le W (X k₀)]
  obtain ⟨j, hj⟩ : ∃ j : Fin m, mathcalR X W = ‖W - X j‖ := by
    by_contra hnot; push Not at hnot
    exact lt_irrefl _ (lt_mathcalR_of_mem_sdiff_cornerNbhd hm ⟨Set.mem_singleton W, fun hmem ↦ by
      obtain ⟨k, hk⟩ := mem_cornerNbhd_iff.mp hmem
      exact hnot k (le_antisymm (mathcalR_le_norm_sub X W k) (mem_closedDiskAt_iff.mp hk).2)⟩)
  have hother : ∀ k ∈ Finset.univ.erase j,
      ‖W - X k‖ ^ (-(p k)) ≤ max ((mathcalR0 X / 2) ^ (-(p k))) 1 := fun k hk ↦ by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hdist := mathcalR0_le_dist X hkj.symm
    have htri : ‖X j - X k‖ ≤ ‖W - X j‖ + ‖W - X k‖ := by
      rw [show X j - X k = (W - X k) - (W - X j) by ring, add_comm]; exact norm_sub_le _ _
    have hle : mathcalR X W ≤ ‖W - X k‖ := mathcalR_le_norm_sub X W k
    have hWk : mathcalR0 X / 2 ≤ ‖W - X k‖ := by linarith
    exact (Real.rpow_le_rpow_of_nonpos (half_pos hR₀_pos) hWk (neg_nonpos.mpr (hp_nn k))).trans
      (le_max_left _ _)
  have hprod_other : ∏ k ∈ Finset.univ.erase j, ‖W - X k‖ ^ (-(p k)) ≤ K := by
    refine (prod_le_prod_nn' _ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hother).trans ?_
    dsimp only [K]
    rw [← Finset.prod_erase_mul Finset.univ (fun k ↦ max ((mathcalR0 X / 2) ^ (-(p k))) 1)
      (Finset.mem_univ j)]
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)) (le_max_right _ _)
  have hWj_rpow : ‖W - X j‖ ^ (-(p j)) ≤ 2 ^ p_top / (mathcalR X W) ^ p_top := by
    rw [← hj]
    have h1 : (mathcalR X W) ^ (p_top - p j) ≤ (2 : ℝ) ^ (p_top - p j) :=
      Real.rpow_le_rpow hRW_pos.le hRW_le2 (sub_nonneg.mpr (hp_top j))
    have h2 : (2 : ℝ) ^ (p_top - p j) ≤ (2 : ℝ) ^ p_top :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hp_nn j])
    have heq : (mathcalR X W) ^ (-(p j)) =
        (mathcalR X W) ^ (p_top - p j) / (mathcalR X W) ^ p_top := by
      rw [Real.rpow_sub hRW_pos, Real.rpow_neg hRW_pos.le]
      field_simp [(Real.rpow_pos_of_pos hRW_pos p_top).ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hRW_pos.le _)
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖W - X k‖ ^ (-(p k))) (Finset.mem_univ j)]
  calc ‖W - X j‖ ^ (-(p j)) * ∏ k ∈ Finset.univ.erase j, ‖W - X k‖ ^ (-(p k))
      ≤ (2 ^ p_top / (mathcalR X W) ^ p_top) * K :=
        mul_le_mul hWj_rpow hprod_other (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg
          (norm_nonneg _) _) (by positivity)
    _ = C / (mathcalR X W) ^ p_top := by dsimp only [C]; ring

/-- Global product-ratio bound (`\eqref{Drib-oz}`). -/
theorem prod_rpow_quot_global_le {m : ℕ} {X : Fin m → ℂ} {γ β : Fin m → ℝ} {β_top : ℝ}
    (hm : 0 < m) (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hγ_nn : ∀ k, 0 ≤ γ k) (hβ_top : ∀ k, γ k + max 0 (-β k) ≤ β_top) :
    ∃ C ≥ 0, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ Z ∈ closedBall (0 : ℂ) 1,
      (∏ k, ‖S - X k‖ ^ (-(γ k))) *
          (1 + ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) ≤
        C / (mathcalR X S) ^ β_top := by
  let μ : Fin m → ℝ := fun k ↦ max 0 (-β k)
  let p : Fin m → ℝ := fun k ↦ γ k + μ k
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ add_nonneg (hγ_nn k) (le_max_left _ _)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := prod_rpow_neg_le_div_mathcalR hm hX hX_inj hp_nn hβ_top
  let K_rat : ℝ := ∏ k : Fin m, (4 : ℝ) ^ (μ k)
  have hK_nn : 0 ≤ K_rat := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by norm_num) _
  refine ⟨2 * K_rat * C₀, by positivity, fun S hS Z hZ ↦ ?_⟩
  have hS_cb : S ∈ closedBall (0 : ℂ) 1 \ cornerSet X := ⟨sphere_subset_closedBall hS.1, hS.2⟩
  have h1 : ∀ k : Fin m, ‖S - X k‖ ^ (-(γ k)) ≤ (4 : ℝ) ^ (μ k) * ‖S - X k‖ ^ (-(p k)) :=
    fun k ↦ by
      have ha_pos : 0 < ‖S - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩)
      have ha_le4 : ‖S - X k‖ ≤ 4 := by
        linarith [mem_sphere_zero_iff_norm.mp hS.1, mem_sphere_zero_iff_norm.mp (hX k),
          norm_sub_le S (X k)]
      have hpow : 1 ≤ (4 / ‖S - X k‖) ^ (μ k) :=
        Real.one_le_rpow ((one_le_div ha_pos).mpr ha_le4) (le_max_left _ _)
      have heq : (4 : ℝ) ^ (μ k) * ‖S - X k‖ ^ (-(p k)) =
          (4 / ‖S - X k‖) ^ (μ k) * ‖S - X k‖ ^ (-(γ k)) := by
        rw [Real.div_rpow (by norm_num) ha_pos.le, neg_add, Real.rpow_add ha_pos,
          Real.rpow_neg ha_pos.le, Real.rpow_neg ha_pos.le]
        ring
      rw [heq]; exact le_mul_of_one_le_left (Real.rpow_nonneg ha_pos.le _) hpow
  have h2 : ∀ k : Fin m, ‖S - X k‖ ^ (-(γ k)) *
      (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) ≤
      (4 : ℝ) ^ (μ k) * ‖S - X k‖ ^ (-(p k)) := fun k ↦ by
    have ha_pos : 0 < ‖S - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩)
    have hsum_pos : 0 < ‖S - X k‖ + ‖Z - X k‖ := add_pos_of_pos_of_nonneg ha_pos (norm_nonneg _)
    have hsum_le4 : ‖S - X k‖ + ‖Z - X k‖ ≤ 4 := by
      linarith [mem_sphere_zero_iff_norm.mp hS.1, mem_closedBall_zero_iff.mp hZ,
        mem_sphere_zero_iff_norm.mp (hX k), norm_sub_le S (X k), norm_sub_le Z (X k)]
    rcases le_total 0 (β k) with hβ0 | hβ0
    · have hrat_le1 : (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) ≤ 1 :=
        Real.rpow_le_one (div_nonneg ha_pos.le hsum_pos.le)
          ((div_le_one hsum_pos).mpr (le_add_of_nonneg_right (norm_nonneg _))) hβ0
      exact (mul_le_of_le_one_right (Real.rpow_nonneg ha_pos.le _) hrat_le1).trans (h1 k)
    · have hμ : μ k = -β k := max_eq_right (neg_nonneg.mpr hβ0)
      have hrat : (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) ≤
          (4 : ℝ) ^ (μ k) * ‖S - X k‖ ^ (-(μ k)) := by
        rw [← neg_neg (β k), Real.rpow_neg (div_nonneg ha_pos.le hsum_pos.le),
          ← Real.inv_rpow (div_nonneg ha_pos.le hsum_pos.le), inv_div, ← hμ]
        calc ((‖S - X k‖ + ‖Z - X k‖) / ‖S - X k‖) ^ (μ k)
            ≤ (4 / ‖S - X k‖) ^ (μ k) := Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_right hsum_le4 ha_pos.le) (le_max_left _ _)
          _ = (4 : ℝ) ^ (μ k) * ‖S - X k‖ ^ (-(μ k)) := by
              rw [Real.div_rpow (by norm_num) ha_pos.le, Real.rpow_neg ha_pos.le]; ring
      calc ‖S - X k‖ ^ (-(γ k)) * (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)
          ≤ ‖S - X k‖ ^ (-(γ k)) * ((4 : ℝ) ^ (μ k) * ‖S - X k‖ ^ (-(μ k))) :=
            mul_le_mul_of_nonneg_left hrat (Real.rpow_nonneg ha_pos.le _)
        _ = (4 : ℝ) ^ (μ k) * ‖S - X k‖ ^ (-(p k)) := by
            rw [← mul_assoc, mul_comm (‖S - X k‖ ^ (-(γ k))), mul_assoc, ← Real.rpow_add ha_pos]
            congr 2; dsimp only [p]; ring
  have hp1 : ∏ k, ‖S - X k‖ ^ (-(γ k)) ≤ K_rat * ∏ k, ‖S - X k‖ ^ (-(p k)) :=
    (prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      fun k _ ↦ h1 k).trans_eq Finset.prod_mul_distrib
  have hp2 : (∏ k, ‖S - X k‖ ^ (-(γ k))) *
      ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) ≤
      K_rat * ∏ k, ‖S - X k‖ ^ (-(p k)) := by
    rw [← Finset.prod_mul_distrib]
    exact (prod_le_prod_nn' Finset.univ (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (by positivity) _)) fun k _ ↦ h2 k).trans_eq Finset.prod_mul_distrib
  rw [mul_add, mul_one]
  calc ∏ k, ‖S - X k‖ ^ (-(γ k)) + (∏ k, ‖S - X k‖ ^ (-(γ k))) *
        ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)
      ≤ K_rat * ∏ k, ‖S - X k‖ ^ (-(p k)) + K_rat * ∏ k, ‖S - X k‖ ^ (-(p k)) :=
        add_le_add hp1 hp2
    _ = 2 * K_rat * ∏ k, ‖S - X k‖ ^ (-(p k)) := by ring
    _ ≤ 2 * K_rat * (C₀ / (mathcalR X S) ^ β_top) :=
        mul_le_mul_of_nonneg_left (hC₀ S hS_cb) (by positivity)
    _ = (2 * K_rat * C₀) / (mathcalR X S) ^ β_top := by ring

/-- Local corner product-ratio bound (`\eqref{Drib-oz-2}`). -/
theorem prod_rpow_quot_local_le {m : ℕ} {X : Fin m → ℂ} {γ β : Fin m → ℝ} {r₀ : ℝ}
    (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hr₀_lt : r₀ < mathcalR0 X / 4) (hγ_nn : ∀ k, 0 ≤ γ k) :
    let γ' : Fin m → ℝ := fun k ↦ if β k < 0 then -β k else 0
    ∃ C ≥ 0, ∀ j : Fin m,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR0 X / 2) (X j) \ cornerSet X,
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
        (∏ k, ‖S - X k‖ ^ (-(γ k))) *
            (1 + ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) ≤
          C * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
            (mathcalR X S) ^ (γ j + γ' j)) := by
  intro γ'
  have hR₀_pos : 0 < mathcalR0 X := mathcalR0_pos hX_inj
  let K_other : ℝ := ∏ k : Fin m,
    max ((mathcalR0 X / 2) ^ (-(γ k))) 1 * max ((8 / mathcalR0 X) ^ (γ' k)) 1
  let K_j : ℝ := ∏ k : Fin m, (1 + (2 : ℝ) ^ (γ' k))
  let C : ℝ := K_other * (1 + K_j)
  have hK_other_nn : 0 ≤ K_other := Finset.prod_nonneg fun k _ ↦
    mul_nonneg (zero_le_one.trans (le_max_right _ _)) (zero_le_one.trans (le_max_right _ _))
  have hK_j_ge1 : 1 ≤ K_j :=
    one_le_prod_nn' _ fun k _ ↦ le_add_of_nonneg_right (by positivity)
  refine ⟨C, by positivity, fun j S hS Z hZ ↦ ?_⟩
  have hRS := mathcalR_eq_norm_sub_of_le hS.1.2
  have hRZ := mathcalR_eq_norm_sub_of_lt
    (show ‖Z - X j‖ < mathcalR0 X / 2 by linarith [hZ.1.2, hr₀_lt, hR₀_pos])
  have ha_pos : 0 < ‖S - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨j, h.symm⟩)
  have hc_pos : 0 < ‖Z - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ.2 ⟨j, h.symm⟩)
  have hγ'_nn : ∀ k, 0 ≤ γ' k := fun k ↦ by dsimp only [γ']; split_ifs <;> linarith
  have hprod_other_a : ∏ k ∈ Finset.univ.erase j, ‖S - X k‖ ^ (-(γ k)) ≤
      ∏ k ∈ Finset.univ.erase j, max ((mathcalR0 X / 2) ^ (-(γ k))) 1 :=
    prod_le_prod_nn' _ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun k hk ↦
      (Real.rpow_le_rpow_of_nonpos (half_pos hR₀_pos) (hRS.2 k (Finset.mem_erase.mp hk).1)
        (neg_nonpos.mpr (hγ_nn k))).trans (le_max_left _ _)
  have hprod_other_r : ∏ k ∈ Finset.univ.erase j,
      (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) ≤
      ∏ k ∈ Finset.univ.erase j, max ((8 / mathcalR0 X) ^ (γ' k)) 1 := by
    refine prod_le_prod_nn' _ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hSk_ge : mathcalR0 X / 2 ≤ ‖S - X k‖ := hRS.2 k hkj
    have hSk_pos : 0 < ‖S - X k‖ := lt_of_lt_of_le (half_pos hR₀_pos) hSk_ge
    have hsum_pos : 0 < ‖S - X k‖ + ‖Z - X k‖ := add_pos_of_pos_of_nonneg hSk_pos (norm_nonneg _)
    rcases lt_or_ge (β k) 0 with hβ0 | hβ0
    · have hγ'k : γ' k = -β k := ite_eq_left hβ0
      have hsum_le4 : ‖S - X k‖ + ‖Z - X k‖ ≤ 4 := by
        linarith [mem_sphere_zero_iff_norm.mp hS.1.1, mem_closedBall_zero_iff.mp hZ.1.1,
          mem_sphere_zero_iff_norm.mp (hX k), norm_sub_le S (X k), norm_sub_le Z (X k)]
      rw [← neg_neg (β k), Real.rpow_neg (div_nonneg hSk_pos.le hsum_pos.le),
        ← Real.inv_rpow (div_nonneg hSk_pos.le hsum_pos.le), inv_div, ← hγ'k]
      have hdiv_le : (‖S - X k‖ + ‖Z - X k‖) / ‖S - X k‖ ≤ 8 / mathcalR0 X := by
        calc (‖S - X k‖ + ‖Z - X k‖) / ‖S - X k‖
            ≤ 4 / (mathcalR0 X / 2) := div_le_div₀ (by norm_num) hsum_le4 (half_pos hR₀_pos) hSk_ge
          _ = 8 / mathcalR0 X := by ring
      exact (Real.rpow_le_rpow (by positivity) hdiv_le (hγ'_nn k)).trans (le_max_left _ _)
    · exact (Real.rpow_le_one (by positivity)
        ((div_le_one hsum_pos).mpr (le_add_of_nonneg_right (norm_nonneg _))) hβ0).trans
        (le_max_right _ _)
  have hK_other_bound1 : ∏ k ∈ Finset.univ.erase j, ‖S - X k‖ ^ (-(γ k)) ≤ K_other := by
    refine hprod_other_a.trans ((prod_le_prod_nn' (Finset.univ.erase j)
      (fun _ _ ↦ zero_le_one.trans (le_max_right _ _))
      (g := fun k ↦ max ((mathcalR0 X / 2) ^ (-(γ k))) 1 * max ((8 / mathcalR0 X) ^ (γ' k)) 1)
      fun k _ ↦ le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _))
        (le_max_right ((8 / mathcalR0 X) ^ (γ' k)) 1)).trans ?_)
    dsimp only [K_other]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (zero_le_one.trans (le_max_right _ _)) (zero_le_one.trans (le_max_right _ _)))
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))
  have hK_other_bound2 : ∏ k ∈ Finset.univ.erase j,
      (‖S - X k‖ ^ (-(γ k)) * (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) ≤ K_other := by
    rw [Finset.prod_mul_distrib]
    refine (mul_le_mul hprod_other_a hprod_other_r
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _))).trans ?_
    rw [← Finset.prod_mul_distrib]
    dsimp only [K_other]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (zero_le_one.trans (le_max_right _ _)) (zero_le_one.trans (le_max_right _ _)))
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))
  let M : ℝ := max (mathcalR X S) (mathcalR X Z)
  have hRS_pos : 0 < mathcalR X S := hRS.1.symm ▸ ha_pos
  have hM_pos : 0 < M := lt_max_of_lt_left hRS_pos
  let Q : ℝ := M ^ (γ' j) / (mathcalR X S) ^ (γ j + γ' j)
  have hQ_nn : 0 ≤ Q := by positivity
  have hj1 : ‖S - X j‖ ^ (-(γ j)) ≤ Q := by
    dsimp only [Q, M]; rw [hRS.1, Real.rpow_add ha_pos, Real.rpow_neg ha_pos.le]
    have hle : ‖S - X j‖ ^ (γ' j) ≤ (max ‖S - X j‖ (mathcalR X Z)) ^ (γ' j) :=
      Real.rpow_le_rpow ha_pos.le (le_max_left _ _) (hγ'_nn j)
    calc (‖S - X j‖ ^ (γ j))⁻¹ = ‖S - X j‖ ^ (γ' j) / (‖S - X j‖ ^ (γ j) * ‖S - X j‖ ^ (γ' j)) :=
          by field_simp [(Real.rpow_pos_of_pos ha_pos (γ j)).ne',
            (Real.rpow_pos_of_pos ha_pos (γ' j)).ne']
      _ ≤ (max ‖S - X j‖ (mathcalR X Z)) ^ (γ' j) /
            (‖S - X j‖ ^ (γ j) * ‖S - X j‖ ^ (γ' j)) :=
          div_le_div_of_nonneg_right hle (by positivity)
  have hj2 : ‖S - X j‖ ^ (-(γ j)) * (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j) ≤
      K_j * Q := by
    have hK_fac : (2 : ℝ) ^ (γ' j) ≤ K_j := by
      have h1 : (2 : ℝ) ^ (γ' j) ≤ 1 + (2 : ℝ) ^ (γ' j) := le_add_of_nonneg_left zero_le_one
      refine h1.trans ?_
      dsimp only [K_j]
      rw [← Finset.prod_erase_mul Finset.univ (fun k ↦ 1 + (2 : ℝ) ^ (γ' k)) (Finset.mem_univ j)]
      exact le_mul_of_one_le_left (by positivity)
        (one_le_prod_nn' _ fun _ _ ↦ le_add_of_nonneg_right (by positivity))
    rcases lt_or_ge (β j) 0 with hβ0 | hβ0
    · have hγ'j : γ' j = -β j := ite_eq_left hβ0
      have hsum_pos : 0 < ‖S - X j‖ + ‖Z - X j‖ := add_pos ha_pos hc_pos
      have hsum_le : ‖S - X j‖ + ‖Z - X j‖ ≤ 2 * M := by
        dsimp only [M]; rw [hRS.1, hRZ.1]
        linarith [le_max_left ‖S - X j‖ ‖Z - X j‖, le_max_right ‖S - X j‖ ‖Z - X j‖]
      have hrat : (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j) ≤
          (2 : ℝ) ^ (γ' j) * M ^ (γ' j) * ‖S - X j‖ ^ (-(γ' j)) := by
        rw [← neg_neg (β j), Real.rpow_neg (div_nonneg ha_pos.le hsum_pos.le),
          ← Real.inv_rpow (div_nonneg ha_pos.le hsum_pos.le), inv_div, ← hγ'j,
          Real.div_rpow hsum_pos.le ha_pos.le, Real.rpow_neg ha_pos.le, div_eq_mul_inv,
          ← Real.mul_rpow zero_le_two hM_pos.le]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hsum_pos.le hsum_le (hγ'_nn j)) (by positivity)
      have hprod_j : ‖S - X j‖ ^ (-(γ j)) * (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j) ≤
          (2 : ℝ) ^ (γ' j) * Q := by
        refine (mul_le_mul_of_nonneg_left hrat (Real.rpow_nonneg ha_pos.le _)).trans_eq ?_
        dsimp only [Q]; rw [hRS.1, Real.rpow_add ha_pos, Real.rpow_neg ha_pos.le,
          Real.rpow_neg ha_pos.le]
        ring
      exact hprod_j.trans (mul_le_mul_of_nonneg_right hK_fac hQ_nn)
    · have hsum_pos : 0 < ‖S - X j‖ + ‖Z - X j‖ := add_pos ha_pos hc_pos
      have hrat : (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j) ≤ 1 :=
        Real.rpow_le_one (by positivity)
          ((div_le_one hsum_pos).mpr (le_add_of_nonneg_right hc_pos.le)) hβ0
      exact (mul_le_of_le_one_right (Real.rpow_nonneg ha_pos.le _) hrat).trans
        (hj1.trans (le_mul_of_one_le_left hQ_nn hK_j_ge1))
  rw [mul_add, mul_one, ← Finset.prod_mul_distrib]
  nth_rw 1 [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  nth_rw 1 [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  calc ‖S - X j‖ ^ (-(γ j)) * ∏ k ∈ Finset.univ.erase j, ‖S - X k‖ ^ (-(γ k)) +
        (‖S - X j‖ ^ (-(γ j)) * (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j)) *
          ∏ k ∈ Finset.univ.erase j,
            (‖S - X k‖ ^ (-(γ k)) * (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k))
      ≤ Q * K_other + (K_j * Q) * K_other :=
        add_le_add (mul_le_mul hj1 hK_other_bound1 (Finset.prod_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) hQ_nn)
          (mul_le_mul hj2 hK_other_bound2 (Finset.prod_nonneg fun _ _ ↦
            mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _))
            (by positivity))
    _ = C * Q := by dsimp only [C]; ring

/-- Global two-point product-ratio bound (`\eqref{Dob-drob-oz-2}`). -/
theorem prod_rpow_diff_global_le {m : ℕ} {X : Fin m → ℂ} {γ β : Fin m → ℝ} {β_top β₀ : ℝ}
    (hm : 0 < m) (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hγ_nn : ∀ k, 0 ≤ γ k) (hβ_top : ∀ k, γ k + max 0 (-β k) ≤ β_top)
    (hβ₀ : ∀ k, max 0 (-β k) ≤ β₀) :
    ∃ C ≥ 0, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedBall (0 : ℂ) 1, 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
        (∏ k, ‖S - X k‖ ^ (-(γ k))) *
            (∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) *
            (1 + ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k)) ≤
          C / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) := by
  let μ : Fin m → ℝ := fun k ↦ max 0 (-β k)
  let p : Fin m → ℝ := fun k ↦ γ k + μ k
  have hμ_nn : ∀ k, 0 ≤ μ k := fun k ↦ le_max_left _ _
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ add_nonneg (hγ_nn k) (hμ_nn k)
  let k₀ : Fin m := ⟨0, hm⟩
  have hβ₀_nn : 0 ≤ β₀ := (hμ_nn k₀).trans (hβ₀ k₀)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := prod_rpow_quot_global_le hm hX hX_inj hγ_nn hβ_top
  obtain ⟨Cs, hCs_pos, hCs⟩ := prod_rpow_neg_le_div_mathcalR hm hX hX_inj hp_nn hβ_top
  obtain ⟨Cz, hCz_pos, hCz⟩ := prod_rpow_neg_le_div_mathcalR hm hX hX_inj hμ_nn hβ₀
  let K : ℝ := ∏ k : Fin m, max ((5 / 2 : ℝ) ^ (β k)) ((24 : ℝ) ^ (μ k))
  have hK_nn : 0 ≤ K := Finset.prod_nonneg fun _ _ ↦ by positivity
  refine ⟨C₁ * 2 ^ β₀ + K * Cs * Cz, by positivity, fun S hS Z₀ hZ₀ Z hZ h2 ↦ ?_⟩
  have hS_cb : S ∈ closedBall (0 : ℂ) 1 \ cornerSet X := ⟨sphere_subset_closedBall hS.1, hS.2⟩
  have hZ₀_cb : Z₀ ∈ closedBall (0 : ℂ) 1 \ cornerSet X := ⟨sphere_subset_closedBall hZ₀.1, hZ₀.2⟩
  have hRZ₀_pos : 0 < mathcalR X Z₀ := (mathcalR_pos_iff hm Z₀).mpr hZ₀.2
  have hRZ₀_le2 : mathcalR X Z₀ ≤ 2 := by
    linarith [mathcalR_le_norm_sub X Z₀ k₀, mem_sphere_zero_iff_norm.mp hZ₀.1,
      mem_sphere_zero_iff_norm.mp (hX k₀), norm_sub_le Z₀ (X k₀)]
  have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).mpr hS.2
  have hterm1 : (∏ k, ‖S - X k‖ ^ (-(γ k))) *
      ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) ≤
      (C₁ * 2 ^ β₀) / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) := by
    have hq := hC₁ S hS Z hZ
    have hle1 : (∏ k, ‖S - X k‖ ^ (-(γ k))) *
        ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) ≤ C₁ / (mathcalR X S) ^ β_top :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).trans hq
    have h2_pow : (mathcalR X Z₀) ^ β₀ ≤ 2 ^ β₀ :=
      Real.rpow_le_rpow hRZ₀_pos.le hRZ₀_le2 hβ₀_nn
    calc (∏ k, ‖S - X k‖ ^ (-(γ k))) * ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)
        ≤ C₁ / (mathcalR X S) ^ β_top := hle1
      _ = (C₁ * (mathcalR X Z₀) ^ β₀) / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) := by
          field_simp [(Real.rpow_pos_of_pos hRZ₀_pos β₀).ne']
      _ ≤ (C₁ * 2 ^ β₀) / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2_pow hC₁_nn) (by positivity)
  have hfac2 : ∀ k : Fin m, ‖S - X k‖ ^ (-(γ k)) *
      (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) *
      ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k) ≤
      max ((5 / 2 : ℝ) ^ (β k)) ((24 : ℝ) ^ (μ k)) *
        (‖S - X k‖ ^ (-(p k)) * ‖Z₀ - X k‖ ^ (-(μ k))) := fun k ↦ by
    have ha_pos : 0 < ‖S - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩)
    have hb_pos : 0 < ‖Z₀ - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ₀.2 ⟨k, h.symm⟩)
    have ha_le2 : ‖S - X k‖ ≤ 2 := by
      linarith [mem_sphere_zero_iff_norm.mp hS.1, mem_sphere_zero_iff_norm.mp (hX k),
        norm_sub_le S (X k)]
    have hb_le2 : ‖Z₀ - X k‖ ≤ 2 := by
      linarith [mem_sphere_zero_iff_norm.mp hZ₀.1, mem_sphere_zero_iff_norm.mp (hX k),
        norm_sub_le Z₀ (X k)]
    have hac_pos : 0 < ‖S - X k‖ + ‖Z - X k‖ := add_pos_of_pos_of_nonneg ha_pos (norm_nonneg _)
    have hab_pos : 0 < ‖S - X k‖ + ‖Z₀ - X k‖ := add_pos ha_pos hb_pos
    have hcb_pos : 0 < ‖Z - X k‖ + ‖Z₀ - X k‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) hb_pos
    have hcomp := norm_sub_add_norm_sub_comparable (Xk := X k) h2
    have hmul_eq : (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) *
        ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k) =
        ((‖S - X k‖ * (‖Z - X k‖ + ‖Z₀ - X k‖)) /
          ((‖S - X k‖ + ‖Z - X k‖) * (‖S - X k‖ + ‖Z₀ - X k‖))) ^ (β k) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]
    rw [mul_assoc, hmul_eq]
    rcases le_total 0 (β k) with hβ0 | hβ0
    · have hμ0 : μ k = 0 := max_eq_left (neg_nonpos.mpr hβ0)
      have hrat : (‖S - X k‖ * (‖Z - X k‖ + ‖Z₀ - X k‖)) /
          ((‖S - X k‖ + ‖Z - X k‖) * (‖S - X k‖ + ‖Z₀ - X k‖)) ≤ 5 / 2 := by
        rw [div_le_iff₀ (mul_pos hac_pos hab_pos)]
        calc ‖S - X k‖ * (‖Z - X k‖ + ‖Z₀ - X k‖)
            ≤ (‖S - X k‖ + ‖Z - X k‖) * ((5 / 2) * (‖S - X k‖ + ‖Z₀ - X k‖)) :=
              mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) hcomp.2.2.2
                hcb_pos.le hac_pos.le
          _ = (5 / 2) * ((‖S - X k‖ + ‖Z - X k‖) * (‖S - X k‖ + ‖Z₀ - X k‖)) := by ring
      have hpow : ((‖S - X k‖ * (‖Z - X k‖ + ‖Z₀ - X k‖)) /
          ((‖S - X k‖ + ‖Z - X k‖) * (‖S - X k‖ + ‖Z₀ - X k‖))) ^ (β k) ≤ (5 / 2 : ℝ) ^ (β k) :=
        Real.rpow_le_rpow (by positivity) hrat hβ0
      refine (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ha_pos.le _)).trans ?_
      rw [hμ0, neg_zero, Real.rpow_zero, Real.rpow_zero, mul_one,
        show p k = γ k by dsimp only [p]; rw [hμ0, add_zero], mul_comm (‖S - X k‖ ^ (-(γ k)))]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha_pos.le _)
    · have hμ : μ k = -β k := max_eq_right (neg_nonneg.mpr hβ0)
      have hab_le4 : ‖S - X k‖ + ‖Z₀ - X k‖ ≤ 4 := by linarith
      have hrat : ((‖S - X k‖ + ‖Z - X k‖) * (‖S - X k‖ + ‖Z₀ - X k‖)) /
          (‖S - X k‖ * (‖Z - X k‖ + ‖Z₀ - X k‖)) ≤ 24 / (‖S - X k‖ * ‖Z₀ - X k‖) := by
        have hnum_le : (‖S - X k‖ + ‖Z - X k‖) * (‖S - X k‖ + ‖Z₀ - X k‖) ≤ 24 := by
          calc (‖S - X k‖ + ‖Z - X k‖) * (‖S - X k‖ + ‖Z₀ - X k‖)
              ≤ ((3 / 2) * (‖S - X k‖ + ‖Z₀ - X k‖)) * (‖S - X k‖ + ‖Z₀ - X k‖) :=
                mul_le_mul_of_nonneg_right hcomp.2.2.1 hab_pos.le
            _ ≤ ((3 / 2) * 4) * 4 := mul_le_mul (mul_le_mul_of_nonneg_left hab_le4 (by norm_num))
                hab_le4 hab_pos.le (by norm_num)
            _ = 24 := by norm_num
        exact div_le_div₀ (by positivity) hnum_le (mul_pos ha_pos hb_pos)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) ha_pos.le)
      have hpow : ((‖S - X k‖ * (‖Z - X k‖ + ‖Z₀ - X k‖)) /
          ((‖S - X k‖ + ‖Z - X k‖) * (‖S - X k‖ + ‖Z₀ - X k‖))) ^ (β k) ≤
          (24 : ℝ) ^ (μ k) * (‖S - X k‖ ^ (-(μ k)) * ‖Z₀ - X k‖ ^ (-(μ k))) := by
        rw [← neg_neg (β k), Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
          inv_div, ← hμ]
        refine (Real.rpow_le_rpow (by positivity) hrat
          (hγ_nn k |> fun _ ↦ le_max_left _ _)).trans_eq ?_
        rw [Real.div_rpow (by norm_num) (mul_pos ha_pos hb_pos).le,
          Real.mul_rpow ha_pos.le hb_pos.le, Real.rpow_neg ha_pos.le, Real.rpow_neg hb_pos.le]
        ring
      calc ‖S - X k‖ ^ (-(γ k)) * ((‖S - X k‖ * (‖Z - X k‖ + ‖Z₀ - X k‖)) /
            ((‖S - X k‖ + ‖Z - X k‖) * (‖S - X k‖ + ‖Z₀ - X k‖))) ^ (β k)
          ≤ ‖S - X k‖ ^ (-(γ k)) *
              ((24 : ℝ) ^ (μ k) * (‖S - X k‖ ^ (-(μ k)) * ‖Z₀ - X k‖ ^ (-(μ k)))) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ha_pos.le _)
        _ = (24 : ℝ) ^ (μ k) * ((‖S - X k‖ ^ (-(γ k)) * ‖S - X k‖ ^ (-(μ k))) *
              ‖Z₀ - X k‖ ^ (-(μ k))) := by ring
        _ = (24 : ℝ) ^ (μ k) * (‖S - X k‖ ^ (-(p k)) * ‖Z₀ - X k‖ ^ (-(μ k))) := by
            rw [← Real.rpow_add ha_pos]; congr 3; dsimp only [p]; ring
        _ ≤ max ((5 / 2 : ℝ) ^ (β k)) ((24 : ℝ) ^ (μ k)) *
              (‖S - X k‖ ^ (-(p k)) * ‖Z₀ - X k‖ ^ (-(μ k))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hterm2 : (∏ k, ‖S - X k‖ ^ (-(γ k))) *
      (∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) *
      (∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k)) ≤
      (K * Cs * Cz) / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine (prod_le_prod_nn' Finset.univ (fun _ _ ↦ by positivity) fun k _ ↦ hfac2 k).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    calc K * ((∏ k, ‖S - X k‖ ^ (-(p k))) * ∏ k, ‖Z₀ - X k‖ ^ (-(μ k)))
        ≤ K * ((Cs / (mathcalR X S) ^ β_top) * (Cz / (mathcalR X Z₀) ^ β₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hCs S hS_cb) (hCz Z₀ hZ₀_cb)
            (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
            hK_nn
      _ = (K * Cs * Cz) / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) := by ring
  rw [mul_add, mul_one]
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

/-- Local two-point product-ratio bound near a corner `X j`. -/
theorem prod_rpow_diff_local_le {m : ℕ} {X : Fin m → ℂ} {γ β : Fin m → ℝ} {r₀ : ℝ}
    (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hγ_nn : ∀ k, 0 ≤ γ k) :
    ∃ C ≥ 0, ∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
        (∏ k, ‖S - X k‖ ^ (-(γ k))) *
            (∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) *
            (1 + ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k)) ≤
          C / (mathcalR X Z₀) ^ (γ j) := by
  have hR₀_pos : 0 < mathcalR0 X := mathcalR0_pos hX_inj
  let K_other_1 : ℝ := ∏ k : Fin m, max (((3 / 8 : ℝ) * mathcalR0 X) ^ (-(γ k))) 1 *
    max 1 (((32 / 3 : ℝ) / mathcalR0 X) ^ (-β k))
  let K_other_2 : ℝ := ∏ k : Fin m,
    max ((8 / mathcalR0 X) ^ (β k)) ((8 / mathcalR0 X) ^ (-β k))
  let K_j : ℝ := ∏ k : Fin m, (2 ^ (γ k) * max 1 ((2 / 11 : ℝ) ^ (β k)) *
    (1 + max ((7 / 10 : ℝ) ^ (β k)) ((3 / 2 : ℝ) ^ (β k))))
  have hR0_ge1 : 1 ≤ 8 / mathcalR0 X := by
    have := mathcalR0_le_two hX
    rw [one_le_div hR₀_pos]; linarith
  have hK1_nn : 0 ≤ K_other_1 := Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (zero_le_one.trans (le_max_right _ _)) (zero_le_one.trans (le_max_left _ _))
  have hK2_fac_ge1 : ∀ k : Fin m,
      1 ≤ max ((8 / mathcalR0 X) ^ (β k)) ((8 / mathcalR0 X) ^ (-β k)) := fun k ↦ by
    rcases le_total 0 (β k) with hβ0 | hβ0
    · exact (Real.one_le_rpow hR0_ge1 hβ0).trans (le_max_left _ _)
    · exact (Real.one_le_rpow hR0_ge1 (neg_nonneg.mpr hβ0)).trans (le_max_right _ _)
  have hK2_ge1 : 1 ≤ K_other_2 := one_le_prod_nn' _ fun k _ ↦ hK2_fac_ge1 k
  have hKj_ge1 : 1 ≤ K_j := one_le_prod_nn' _ fun k _ ↦ by
    have h1 : 1 ≤ (2 : ℝ) ^ (γ k) := Real.one_le_rpow one_le_two (hγ_nn k)
    have h2 : 1 ≤ max (1 : ℝ) ((2 / 11 : ℝ) ^ (β k)) := le_max_left _ _
    have h3 : 1 ≤ 1 + max ((7 / 10 : ℝ) ^ (β k)) ((3 / 2 : ℝ) ^ (β k)) :=
      le_add_of_nonneg_right (le_max_of_le_left (Real.rpow_nonneg (by norm_num) _))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  refine ⟨K_other_1 * (1 + K_other_2) * K_j, by positivity, fun j Z₀ hZ₀ Z hZ S hS ↦ ?_⟩
  have hRZ₀ := mathcalR_eq_norm_sub_of_lt
    (show ‖Z₀ - X j‖ < mathcalR0 X / 2 by linarith [hZ₀.1.2, hr₀_lt, hR₀_pos])
  have hR_pos : 0 < mathcalR X Z₀ :=
    hRZ₀.1 ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hZ₀.2)
  have hSXj_low : (1 / 2) * mathcalR X Z₀ ≤ ‖S - X j‖ := by
    have htri := norm_add_le (Z₀ - S) (S - X j)
    rw [show (Z₀ - S) + (S - X j) = Z₀ - X j by ring, norm_sub_rev Z₀ S, ← hRZ₀.1] at htri
    linarith [hS.2]
  have hSXj_up : ‖S - X j‖ ≤ (3 / 2) * mathcalR X Z₀ := by
    have htri := norm_add_le (S - Z₀) (Z₀ - X j)
    rw [show (S - Z₀) + (Z₀ - X j) = S - X j by ring, ← hRZ₀.1] at htri
    linarith [hS.2]
  have hZXj_low : (3 / 4) * mathcalR X Z₀ ≤ ‖Z - X j‖ := by
    have htri := norm_add_le (Z₀ - Z) (Z - X j)
    rw [show (Z₀ - Z) + (Z - X j) = Z₀ - X j by ring, norm_sub_rev Z₀ Z, ← hRZ₀.1] at htri
    linarith [hZ.2]
  have hZXj_up : ‖Z - X j‖ ≤ (5 / 4) * mathcalR X Z₀ := by
    have htri := norm_add_le (Z - Z₀) (Z₀ - X j)
    rw [show (Z - Z₀) + (Z₀ - X j) = Z - X j by ring, ← hRZ₀.1] at htri
    linarith [hZ.2]
  have hS_other : ∀ k ≠ j, (3 / 8) * mathcalR0 X ≤ ‖S - X k‖ := fun k hkj ↦ by
    have htri := norm_add_le (Z₀ - S) (S - X k)
    rw [show (Z₀ - S) + (S - X k) = Z₀ - X k by ring, norm_sub_rev Z₀ S] at htri
    have h1 := hRZ₀.2 k hkj
    have h2 : mathcalR X Z₀ < mathcalR0 X / 4 := by
      rw [hRZ₀.1]; exact lt_of_le_of_lt hZ₀.1.2 hr₀_lt
    linarith [hS.2]
  have hZ₀_other : ∀ k ≠ j, mathcalR0 X / 2 ≤ ‖Z₀ - X k‖ := hRZ₀.2
  have hother_1 : ∏ k ∈ Finset.univ.erase j, (‖S - X k‖ ^ (-(γ k)) *
      (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) ≤ K_other_1 := by
    have hle : ∏ k ∈ Finset.univ.erase j, (‖S - X k‖ ^ (-(γ k)) *
        (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) ≤
        ∏ k ∈ Finset.univ.erase j, (max (((3 / 8 : ℝ) * mathcalR0 X) ^ (-(γ k))) 1 *
          max 1 (((32 / 3 : ℝ) / mathcalR0 X) ^ (-β k))) := by
      refine prod_le_prod_nn' _ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hSk_ge := hS_other k hkj
      have hSk_pos : 0 < ‖S - X k‖ := lt_of_lt_of_le (by positivity) hSk_ge
      have hsum_pos : 0 < ‖S - X k‖ + ‖Z - X k‖ := add_pos_of_pos_of_nonneg hSk_pos (norm_nonneg _)
      have ha : ‖S - X k‖ ^ (-(γ k)) ≤ max (((3 / 8 : ℝ) * mathcalR0 X) ^ (-(γ k))) 1 :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hSk_ge (neg_nonpos.mpr (hγ_nn k))).trans
          (le_max_left _ _)
      have hr : (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) ≤
          max 1 (((32 / 3 : ℝ) / mathcalR0 X) ^ (-β k)) := by
        rcases le_total 0 (β k) with hβ0 | hβ0
        · exact (Real.rpow_le_one (by positivity)
            ((div_le_one hsum_pos).mpr (le_add_of_nonneg_right (norm_nonneg _))) hβ0).trans
            (le_max_left _ _)
        · have hsum_le4 : ‖S - X k‖ + ‖Z - X k‖ ≤ 4 := by
            linarith [mem_sphere_zero_iff_norm.mp hS.1, mem_closedBall_zero_iff.mp hZ.1,
              mem_sphere_zero_iff_norm.mp (hX k), norm_sub_le S (X k), norm_sub_le Z (X k)]
          nth_rw 1 [← neg_neg (β k)]
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          have hdiv : (‖S - X k‖ + ‖Z - X k‖) / ‖S - X k‖ ≤ (32 / 3 : ℝ) / mathcalR0 X := by
            calc (‖S - X k‖ + ‖Z - X k‖) / ‖S - X k‖
                ≤ 4 / ((3 / 8 : ℝ) * mathcalR0 X) :=
                  div_le_div₀ (by norm_num) hsum_le4 (by positivity) hSk_ge
              _ = (32 / 3 : ℝ) / mathcalR0 X := by ring
          exact (Real.rpow_le_rpow (by positivity) hdiv (neg_nonneg.mpr hβ0)).trans
            (le_max_right _ _)
      exact mul_le_mul ha hr (by positivity) (by positivity)
    refine hle.trans ?_
    dsimp only [K_other_1]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (zero_le_one.trans (le_max_right _ _)) (zero_le_one.trans (le_max_left _ _)))
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_left _ _))
  have hother_2 : ∏ k ∈ Finset.univ.erase j,
      ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k) ≤ K_other_2 := by
    have hle : ∏ k ∈ Finset.univ.erase j,
        ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k) ≤
        ∏ k ∈ Finset.univ.erase j,
          max ((8 / mathcalR0 X) ^ (β k)) ((8 / mathcalR0 X) ^ (-β k)) := by
      refine prod_le_prod_nn' _ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hSk_ge := hS_other k hkj
      have hZ₀k_ge := hZ₀_other k hkj
      have hsum1_le4 : ‖Z - X k‖ + ‖Z₀ - X k‖ ≤ 4 := by
        linarith [mem_closedBall_zero_iff.mp hZ.1, mem_sphere_zero_iff_norm.mp hZ₀.1.1,
          mem_sphere_zero_iff_norm.mp (hX k), norm_sub_le Z (X k), norm_sub_le Z₀ (X k)]
      have hsum2_le4 : ‖S - X k‖ + ‖Z₀ - X k‖ ≤ 4 := by
        linarith [mem_sphere_zero_iff_norm.mp hS.1, mem_sphere_zero_iff_norm.mp hZ₀.1.1,
          mem_sphere_zero_iff_norm.mp (hX k), norm_sub_le S (X k), norm_sub_le Z₀ (X k)]
      have hsum1_pos : 0 < ‖Z - X k‖ + ‖Z₀ - X k‖ :=
        add_pos_of_nonneg_of_pos (norm_nonneg _) (lt_of_lt_of_le (half_pos hR₀_pos) hZ₀k_ge)
      have hsum2_pos : 0 < ‖S - X k‖ + ‖Z₀ - X k‖ :=
        add_pos (lt_of_lt_of_le (by positivity) hSk_ge) (lt_of_lt_of_le (half_pos hR₀_pos) hZ₀k_ge)
      rcases le_total 0 (β k) with hβ0 | hβ0
      · have hdiv : (‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖) ≤ 8 / mathcalR0 X := by
          calc (‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)
              ≤ 4 / (mathcalR0 X / 2) := div_le_div₀ (by norm_num) hsum1_le4
                (half_pos hR₀_pos) (by linarith [norm_nonneg (S - X k)])
            _ = 8 / mathcalR0 X := by ring
        exact (Real.rpow_le_rpow (by positivity) hdiv hβ0).trans (le_max_left _ _)
      · nth_rw 1 [← neg_neg (β k)]
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        have hdiv : (‖S - X k‖ + ‖Z₀ - X k‖) / (‖Z - X k‖ + ‖Z₀ - X k‖) ≤ 8 / mathcalR0 X := by
          calc (‖S - X k‖ + ‖Z₀ - X k‖) / (‖Z - X k‖ + ‖Z₀ - X k‖)
              ≤ 4 / (mathcalR0 X / 2) := div_le_div₀ (by norm_num) hsum2_le4
                (half_pos hR₀_pos) (by linarith [norm_nonneg (Z - X k)])
            _ = 8 / mathcalR0 X := by ring
        exact (Real.rpow_le_rpow (by positivity) hdiv (neg_nonneg.mpr hβ0)).trans
          (le_max_right _ _)
    refine hle.trans ?_
    dsimp only [K_other_2]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun k _ ↦ (zero_le_one.trans (hK2_fac_ge1 k)))
      (hK2_fac_ge1 j)
  have hSj_pos : 0 < ‖S - X j‖ := by linarith
  have ha_j : ‖S - X j‖ ^ (-(γ j)) ≤ 2 ^ (γ j) / (mathcalR X Z₀) ^ (γ j) := by
    have hlow : (1 / 2) * mathcalR X Z₀ ≤ ‖S - X j‖ := hSXj_low
    have heq : ((1 / 2 : ℝ) * mathcalR X Z₀) ^ (-(γ j)) = 2 ^ (γ j) / (mathcalR X Z₀) ^ (γ j) := by
      rw [Real.mul_rpow (by norm_num) hR_pos.le, one_div, Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv, Real.rpow_neg hR_pos.le, div_eq_mul_inv]
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (neg_nonpos.mpr (hγ_nn j))).trans_eq heq
  have hr_j : (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j) ≤
      max 1 ((2 / 11 : ℝ) ^ (β j)) := by
    have hsum_pos : 0 < ‖S - X j‖ + ‖Z - X j‖ := by linarith
    have hlow : (2 / 11 : ℝ) ≤ ‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖) := by
      rw [le_div_iff₀ hsum_pos]; linarith
    have hup : ‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖) ≤ 1 :=
      (div_le_one hsum_pos).mpr (by linarith)
    rcases le_total 0 (β j) with hβ0 | hβ0
    · exact (Real.rpow_le_one (by positivity) hup hβ0).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlow hβ0).trans (le_max_right _ _)
  have hq_j : ((‖Z - X j‖ + ‖Z₀ - X j‖) / (‖S - X j‖ + ‖Z₀ - X j‖)) ^ (β j) ≤
      max ((7 / 10 : ℝ) ^ (β j)) ((3 / 2 : ℝ) ^ (β j)) := by
    rw [← hRZ₀.1]
    have hden_pos : 0 < ‖S - X j‖ + mathcalR X Z₀ := by linarith
    have hlow : (7 / 10 : ℝ) ≤ (‖Z - X j‖ + mathcalR X Z₀) / (‖S - X j‖ + mathcalR X Z₀) := by
      rw [le_div_iff₀ hden_pos]; linarith
    have hup : (‖Z - X j‖ + mathcalR X Z₀) / (‖S - X j‖ + mathcalR X Z₀) ≤ 3 / 2 := by
      rw [div_le_iff₀ hden_pos]; linarith
    rcases le_total 0 (β j) with hβ0 | hβ0
    · exact (Real.rpow_le_rpow (by positivity) hup hβ0).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlow hβ0).trans (le_max_left _ _)
  have hj_fac : ‖S - X j‖ ^ (-(γ j)) * (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j) *
      (1 + ((‖Z - X j‖ + ‖Z₀ - X j‖) / (‖S - X j‖ + ‖Z₀ - X j‖)) ^ (β j)) ≤
      K_j / (mathcalR X Z₀) ^ (γ j) := by
    have hK_j_fac : 2 ^ (γ j) * max 1 ((2 / 11 : ℝ) ^ (β j)) *
        (1 + max ((7 / 10 : ℝ) ^ (β j)) ((3 / 2 : ℝ) ^ (β j))) ≤ K_j := by
      have hterm_le : 2 ^ (γ j) * max 1 ((2 / 11 : ℝ) ^ (β j)) *
          (1 + max ((7 / 10 : ℝ) ^ (β j)) ((3 / 2 : ℝ) ^ (β j))) ≤ K_j := by
        dsimp only [K_j]
        rw [← Finset.prod_erase_mul Finset.univ (fun k ↦ 2 ^ (γ k) * max 1 ((2 / 11 : ℝ) ^ (β k)) *
          (1 + max ((7 / 10 : ℝ) ^ (β k)) ((3 / 2 : ℝ) ^ (β k)))) (Finset.mem_univ j)]
        exact le_mul_of_one_le_left (by positivity) (one_le_prod_nn' _ fun k _ ↦ by
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (hγ_nn k))
              (le_max_left _ _))
            (le_add_of_nonneg_right (le_max_of_le_left (Real.rpow_nonneg (by norm_num) _))))
      exact hterm_le
    calc ‖S - X j‖ ^ (-(γ j)) * (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j) *
          (1 + ((‖Z - X j‖ + ‖Z₀ - X j‖) / (‖S - X j‖ + ‖Z₀ - X j‖)) ^ (β j))
        ≤ (2 ^ (γ j) / (mathcalR X Z₀) ^ (γ j)) * max 1 ((2 / 11 : ℝ) ^ (β j)) *
            (1 + max ((7 / 10 : ℝ) ^ (β j)) ((3 / 2 : ℝ) ^ (β j))) :=
          mul_le_mul (mul_le_mul ha_j hr_j (by positivity) (by positivity))
            (add_le_add le_rfl hq_j) (by positivity) (by positivity)
      _ = (2 ^ (γ j) * max 1 ((2 / 11 : ℝ) ^ (β j)) *
            (1 + max ((7 / 10 : ℝ) ^ (β j)) ((3 / 2 : ℝ) ^ (β j)))) / (mathcalR X Z₀) ^ (γ j) :=
          by ring
      _ ≤ K_j / (mathcalR X Z₀) ^ (γ j) :=
          div_le_div_of_nonneg_right hK_j_fac (by positivity)
  have hprod_2 : 1 + ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k) ≤
      (1 + K_other_2) * (1 + ((‖Z - X j‖ + ‖Z₀ - X j‖) / (‖S - X j‖ + ‖Z₀ - X j‖)) ^ (β j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hq_nn : 0 ≤ ((‖Z - X j‖ + ‖Z₀ - X j‖) / (‖S - X j‖ + ‖Z₀ - X j‖)) ^ (β j) := by
      positivity
    have hmul : ((‖Z - X j‖ + ‖Z₀ - X j‖) / (‖S - X j‖ + ‖Z₀ - X j‖)) ^ (β j) *
        ∏ k ∈ Finset.univ.erase j,
          ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k) ≤
        ((‖Z - X j‖ + ‖Z₀ - X j‖) / (‖S - X j‖ + ‖Z₀ - X j‖)) ^ (β j) * K_other_2 :=
      mul_le_mul_of_nonneg_left hother_2 hq_nn
    nlinarith
  rw [← Finset.prod_mul_distrib]
  nth_rw 1 [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  calc (‖S - X j‖ ^ (-(γ j)) * (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j)) *
        (∏ k ∈ Finset.univ.erase j, (‖S - X k‖ ^ (-(γ k)) *
          (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k))) *
        (1 + ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k))
      ≤ (‖S - X j‖ ^ (-(γ j)) * (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j)) * K_other_1 *
          ((1 + K_other_2) *
            (1 + ((‖Z - X j‖ + ‖Z₀ - X j‖) / (‖S - X j‖ + ‖Z₀ - X j‖)) ^ (β j))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hother_1 (by positivity)) hprod_2
          (by positivity) (by positivity)
    _ = K_other_1 * (1 + K_other_2) *
          (‖S - X j‖ ^ (-(γ j)) * (‖S - X j‖ / (‖S - X j‖ + ‖Z - X j‖)) ^ (β j) *
            (1 + ((‖Z - X j‖ + ‖Z₀ - X j‖) / (‖S - X j‖ + ‖Z₀ - X j‖)) ^ (β j))) := by ring
    _ ≤ K_other_1 * (1 + K_other_2) * (K_j / (mathcalR X Z₀) ^ (γ j)) :=
        mul_le_mul_of_nonneg_left hj_fac (by positivity)
    _ = (K_other_1 * (1 + K_other_2) * K_j) / (mathcalR X Z₀) ^ (γ j) := by ring

end ProductRatioBounds

/-! ### Section 3: Circle Measurability of `kernelOmega1`, `kernelOmega2Reg`, and `kernelOmega2` -/

section CircleMeasurability

private lemma aestronglyMeasurable_circleMap_of_continuousOn {m : ℕ} {X : Fin m → ℂ}
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : ℂ → E} (hf : ContinuousOn f (sphere (0 : ℂ) 1 \ cornerSet X)) :
    AEStronglyMeasurable (fun θ ↦ f (circleMap 0 1 θ)) volume := by
  let U : Set ℝ := circleMap 0 1 ⁻¹' (cornerSet X)ᶜ
  have hU_open : IsOpen U :=
    ((Set.finite_range X).isClosed.isOpen_compl).preimage (continuous_circleMap 0 1)
  have hU_ae : ∀ᵐ θ ∂volume, θ ∈ U := by
    have hpre := (Set.finite_range X).countable.preimage_circleMap 0 one_ne_zero
    exact hpre.ae_notMem volume
  have hfU : ContinuousOn (fun θ ↦ f (circleMap 0 1 θ)) U :=
    hf.comp (continuous_circleMap 0 1).continuousOn
      fun θ hθ ↦ ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
  have hmU : AEStronglyMeasurable (fun θ ↦ f (circleMap 0 1 θ)) (volume.restrict U) :=
    hfU.aestronglyMeasurable hU_open.measurableSet
  have hvol : (volume : Measure ℝ).restrict U = volume :=
    (Measure.restrict_congr_set (ae_eq_univ.mpr hU_ae)).trans Measure.restrict_univ
  exact hvol ▸ hmU

private lemma aemeasurable_conformalQuot_circleMap {m : ℕ} {X : Fin m → ℂ} {σ : ℂ → ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1)) (Z : ℂ) :
    AEMeasurable (fun θ ↦ conformalQuot σ (circleMap 0 1 θ) Z) volume := by
  have hσ_meas : AEStronglyMeasurable (fun θ ↦ σ (circleMap 0 1 θ)) volume :=
    aestronglyMeasurable_circleMap_of_continuousOn (X := X)
      (hσ_cont.mono (sdiff_subset.trans sphere_subset_closedBall))
  have hcm_ae : AEMeasurable (fun θ : ℝ ↦ circleMap 0 1 θ) volume :=
    (continuous_circleMap 0 1).aestronglyMeasurable.aemeasurable
  have hnum : AEMeasurable (fun θ ↦ σ (circleMap 0 1 θ) - σ Z) volume :=
    hσ_meas.aemeasurable.sub_const _
  have hden : AEMeasurable (fun θ ↦ circleMap 0 1 θ - Z) volume :=
    hcm_ae.sub_const _
  simpa only [conformalQuot_apply, Pi.div_def] using hnum.div hden

/-- Circle `AEStronglyMeasurable` for `kernelOmega1` given an `AEStronglyMeasurable` density. -/
theorem aestronglyMeasurable_kernelOmega1_of_aestronglyMeasurable {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    {m : ℕ} {X : Fin m → ℂ}
    (hψ : AEStronglyMeasurable (fun θ ↦ ψ (circleMap 0 1 θ)) volume)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X)) (Z : ℂ) :
    AEStronglyMeasurable (fun θ ↦ kernelOmega1 ψ σ σ'Γ (circleMap 0 1 θ) Z) volume := by
  have hψc : AEMeasurable (fun θ ↦ (ψ (circleMap 0 1 θ) : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hψ).aemeasurable
  have hσ' : AEMeasurable (fun θ ↦ σ'Γ (circleMap 0 1 θ)) volume :=
    (aestronglyMeasurable_circleMap_of_continuousOn hσ'Γ_cont).aemeasurable
  have hd := aemeasurable_conformalQuot_circleMap (X := X) hσ_cont Z
  simpa only [kernelOmega1_apply, Pi.mul_def, Pi.div_def, Pi.sub_def] using
    (hψc.mul ((hσ'.div hd).sub_const _)).aestronglyMeasurable

/-- Circle `AEStronglyMeasurable` for `kernelOmega1` when `ψ` and `σ'Γ` are continuous on
`sphere 0 1 \ cornerSet X` and `σ` is continuous on `closedBall 0 1`. -/
theorem aestronglyMeasurable_kernelOmega1 {m : ℕ} {X : Fin m → ℂ} {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    (hψ_cont : ContinuousOn ψ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X)) (Z : ℂ) :
    AEStronglyMeasurable (fun θ ↦ kernelOmega1 ψ σ σ'Γ (circleMap 0 1 θ) Z) volume :=
  aestronglyMeasurable_kernelOmega1_of_aestronglyMeasurable
    (aestronglyMeasurable_circleMap_of_continuousOn hψ_cont) hσ_cont hσ'Γ_cont Z

/-- Circle `AEStronglyMeasurable` for `kernelOmega2Reg` given an `AEStronglyMeasurable` density. -/
theorem aestronglyMeasurable_kernelOmega2Reg_of_aestronglyMeasurable {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    {m : ℕ} {X : Fin m → ℂ}
    (hψ : AEStronglyMeasurable (fun θ ↦ ψ (circleMap 0 1 θ)) volume)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X)) (Z : ℂ) :
    AEStronglyMeasurable (fun θ ↦ kernelOmega2Reg ψ σ σ'Γ (circleMap 0 1 θ) Z) volume := by
  have hψc : AEMeasurable (fun θ ↦ -((ψ (circleMap 0 1 θ) : ℂ) / (4 * Complex.I))) volume :=
    ((Complex.continuous_ofReal.div_const (4 * Complex.I)).neg.comp_aestronglyMeasurable
      hψ).aemeasurable
  have hσ' : AEMeasurable (fun θ ↦ σ'Γ (circleMap 0 1 θ)) volume :=
    (aestronglyMeasurable_circleMap_of_continuousOn hσ'Γ_cont).aemeasurable
  have hσ'_conj : AEMeasurable (fun θ ↦ starRingEnd ℂ (σ'Γ (circleMap 0 1 θ))) volume :=
    Complex.continuous_conj.measurable.comp_aemeasurable hσ'
  have hd := aemeasurable_conformalQuot_circleMap (X := X) hσ_cont Z
  have hd_conj : AEMeasurable (fun θ ↦ starRingEnd ℂ (conformalQuot σ (circleMap 0 1 θ) Z))
      volume := Complex.continuous_conj.measurable.comp_aemeasurable hd
  have hw : AEMeasurable
      (fun θ ↦ (starRingEnd ℂ (circleMap 0 1 θ) - starRingEnd ℂ Z) / (circleMap 0 1 θ - Z))
      volume :=
    (((Complex.continuous_conj.comp (continuous_circleMap 0 1)).sub
        continuous_const).aestronglyMeasurable.aemeasurable).div
      (((continuous_circleMap 0 1).sub continuous_const).aestronglyMeasurable.aemeasurable)
  have hzpow : AEMeasurable (fun θ : ℝ ↦ (circleMap 0 1 θ) ^ (-2 : ℤ)) volume :=
    (Continuous.zpow₀ (continuous_circleMap 0 1) (-2) fun θ ↦
      Or.inl (circleMap_ne_center one_ne_zero)).aestronglyMeasurable.aemeasurable
  have ht1 : AEMeasurable (fun θ ↦
      (σ'Γ (circleMap 0 1 θ) * starRingEnd ℂ (conformalQuot σ (circleMap 0 1 θ) Z) /
          (conformalQuot σ (circleMap 0 1 θ) Z) ^ 2 -
        starRingEnd ℂ (σ'Γ (circleMap 0 1 θ)) / σ'Γ (circleMap 0 1 θ)) *
        ((starRingEnd ℂ (circleMap 0 1 θ) - starRingEnd ℂ Z) / (circleMap 0 1 θ - Z)))
      volume := by
    simpa only [Pi.mul_def, Pi.sub_def, Pi.div_def, Pi.pow_def] using
      (((hσ'.mul hd_conj).div (hd.pow_const 2)).sub (hσ'_conj.div hσ')).mul hw
  have ht2 : AEMeasurable (fun θ ↦
      starRingEnd ℂ (σ'Γ (circleMap 0 1 θ)) *
        ((conformalQuot σ (circleMap 0 1 θ) Z)⁻¹ - (σ'Γ (circleMap 0 1 θ))⁻¹) *
        (circleMap 0 1 θ) ^ (-2 : ℤ)) volume := by
    simpa only [Pi.mul_def, Pi.sub_def, Pi.inv_def] using
      ((hσ'_conj.mul (hd.inv.sub hσ'.inv)).mul hzpow)
  simpa only [kernelOmega2Reg_apply, Pi.mul_def, Pi.add_def] using
    (hψc.mul (ht1.add ht2)).aestronglyMeasurable

/-- Circle `AEStronglyMeasurable` for `kernelOmega2Reg` when `ψ` and `σ'Γ` are continuous on
`sphere 0 1 \ cornerSet X` and `σ` is continuous on `closedBall 0 1`. -/
theorem aestronglyMeasurable_kernelOmega2Reg {m : ℕ} {X : Fin m → ℂ} {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    (hψ_cont : ContinuousOn ψ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X)) (Z : ℂ) :
    AEStronglyMeasurable (fun θ ↦ kernelOmega2Reg ψ σ σ'Γ (circleMap 0 1 θ) Z) volume :=
  aestronglyMeasurable_kernelOmega2Reg_of_aestronglyMeasurable
    (aestronglyMeasurable_circleMap_of_continuousOn hψ_cont) hσ_cont hσ'Γ_cont Z

/-- Circle `AEStronglyMeasurable` for `kernelOmega2` given an `AEStronglyMeasurable` density. -/
theorem aestronglyMeasurable_kernelOmega2_of_aestronglyMeasurable {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    {m : ℕ} {X : Fin m → ℂ}
    (hψ : AEStronglyMeasurable (fun θ ↦ ψ (circleMap 0 1 θ)) volume)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X)) (Z : ℂ) :
    AEStronglyMeasurable (fun θ ↦ kernelOmega2 ψ σ σ'Γ (circleMap 0 1 θ) Z) volume := by
  have hψc : AEMeasurable (fun θ ↦ (ψ (circleMap 0 1 θ) : ℂ) / 2) volume :=
    ((Complex.continuous_ofReal.div_const (2 : ℂ)).comp_aestronglyMeasurable hψ).aemeasurable
  have hσ_meas : AEStronglyMeasurable (fun θ ↦ σ (circleMap 0 1 θ)) volume :=
    aestronglyMeasurable_circleMap_of_continuousOn (X := X)
      (hσ_cont.mono (sdiff_subset.trans sphere_subset_closedBall))
  have hσ' : AEMeasurable (fun θ ↦ σ'Γ (circleMap 0 1 θ)) volume :=
    (aestronglyMeasurable_circleMap_of_continuousOn hσ'Γ_cont).aemeasurable
  have hσ'_conj : AEMeasurable (fun θ ↦ starRingEnd ℂ (σ'Γ (circleMap 0 1 θ))) volume :=
    Complex.continuous_conj.measurable.comp_aemeasurable hσ'
  have hcm : Measurable (fun θ : ℝ ↦ circleMap 0 1 θ) := (continuous_circleMap 0 1).measurable
  have hd := aemeasurable_conformalQuot_circleMap (X := X) hσ_cont Z
  have hdim : AEMeasurable (fun θ ↦ conformalQuotIm σ (circleMap 0 1 θ) Z) volume := by
    have him : AEMeasurable (fun θ ↦ (((σ (circleMap 0 1 θ)).im - (σ Z).im : ℝ) : ℂ)) volume :=
      Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((Complex.continuous_im.measurable.comp_aemeasurable hσ_meas.aemeasurable).sub_const _)
    simpa only [conformalQuotIm_apply, conformalIm_apply, Pi.div_def] using
      him.div (hcm.sub_const _).aemeasurable
  have hcdim : AEMeasurable (fun θ ↦ circleDerivIm σ'Γ (circleMap 0 1 θ)) volume := by
    have hzpow : AEMeasurable (fun θ : ℝ ↦ (circleMap 0 1 θ) ^ (-2 : ℤ)) volume :=
      (hcm.pow_const (-2 : ℤ)).aemeasurable
    simpa only [circleDerivIm_apply, Pi.div_def, Pi.add_def, Pi.mul_def] using
      (hσ'.add (hσ'_conj.mul hzpow)).div_const _
  simpa only [kernelOmega2_apply, Pi.mul_def, Pi.sub_def, Pi.div_def, Pi.pow_def] using
    (hψc.mul (((hσ'.mul hdim).div (hd.pow_const 2)).sub (hcdim.div hd))).aestronglyMeasurable

/-- Circle `AEStronglyMeasurable` for `kernelOmega2` when `ψ` and `σ'Γ` are continuous on
`sphere 0 1 \ cornerSet X` and `σ` is continuous on `closedBall 0 1`. -/
theorem aestronglyMeasurable_kernelOmega2 {m : ℕ} {X : Fin m → ℂ} {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    (hψ_cont : ContinuousOn ψ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X)) (Z : ℂ) :
    AEStronglyMeasurable (fun θ ↦ kernelOmega2 ψ σ σ'Γ (circleMap 0 1 θ) Z) volume :=
  aestronglyMeasurable_kernelOmega2_of_aestronglyMeasurable
    (aestronglyMeasurable_circleMap_of_continuousOn hψ_cont) hσ_cont hσ'Γ_cont Z

end CircleMeasurability

end Papers.arxiv_2504_17351
