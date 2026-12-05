/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. A. Otero, P. M. Suarez, C. Tasis, "Mid-term bio-economic optimization of
   multi-species fisheries", arXiv:2501.09452, https://arxiv.org/abs/2501.09452v1, DOI:
   https://doi.org/10.1016/j.apm.2018.09.032. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09452.TwoBumpVariation

/-!
# Theorem 1: Necessary Maximum Condition for the Unidimensional Problem

Proves Theorem 1 (`A necessary maximum condition`) of L. Bayón, P. Fortuny Ayuso,
P. J. García-Nieto, J. A. Otero, P. M. Suárez, and C. Tasis, *Mid-term bio-economic optimization
of multi-species fisheries* (`arXiv:2501.09452`, *Applied Mathematical Modelling* 66 (2019),
548–561), directly from local and global optimality in the unidimensional fixed-endpoint problem
`\label{Pr Pont}` under standard Lean axioms, together with fishery specializations for
`literalUnidimSet`, decoupled `coupledCoordSlice`, and interior-partner coupled slices.

## Main declarations

- `Papers.arxiv_2501_09452.exists_coordination_const_of_isLocalOptimalUnidim`,
  `Papers.arxiv_2501_09452.exists_coordination_const_of_isOptimalUnidim`,
  `Papers.arxiv_2501_09452.exists_coordination_const_Icc_of_continuousOn`.
- `Papers.arxiv_2501_09452.fishery_necessary_maximum_condition`,
  `Papers.arxiv_2501_09452.fishery_necessary_maximum_condition_coupled_of_decoupled`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`), Section 3.2,
  Theorem 1 (`\label{T1}`–`\label{T3}`):
  `exists_coordination_const_of_isLocalOptimalUnidim`,
  `exists_coordination_const_of_isOptimalUnidim`,
  `exists_coordination_const_Icc_of_continuousOn`,
  `fishery_necessary_maximum_condition`,
  `fishery_necessary_maximum_condition_coupled_of_decoupled`.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set Filter
open scoped Topology

section TheoremOne

/-- **Theorem 1 (`\label{T1}`–`\label{T3}`), local-ball unidimensional form:**
Along any piecewise-`C¹` local maximizer `(x_star, u_star)` within uniform radius `r_loc > 0`
of the fixed-endpoint unidimensional problem on `[0, T]` (`0 < T`) with `hMin < hMax`, there
exists `K : ℝ` satisfying the coordination trichotomy at every `t ∈ Ioo 0 T \ F_u`. -/
theorem exists_coordination_const_of_isLocalOptimalUnidim {T hMin hMax x₀ xT r_loc : ℝ}
    (hT : 0 < T) (hbounds : hMin < hMax) (hr_loc : 0 < r_loc) {U_x : Set ℝ} (hU : IsOpen U_x)
    {drift df_x_fun : ℝ → ℝ → ℝ}
    (hdrift_cont : ContinuousOn (fun q : ℝ × ℝ ↦ drift q.1 q.2) (Icc 0 T ×ˢ U_x))
    (hdrift_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, HasDerivAt (drift t) (df_x_fun t y) y)
    (hdf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ df_x_fun q.1 q.2) (Icc 0 T ×ˢ U_x))
    {F_i dF_x_fun dF_u_fun : ℝ → ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_i p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hFx_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun z ↦ F_i t z v) (dF_x_fun t y v) y)
    (hFu_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun w ↦ F_i t y w) (dF_u_fun t y v) v)
    (hdFx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_x_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hdFu_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_u_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    {x_star u_star : ℝ → ℝ} (hx_pw : TauCeti.IsPiecewiseC1On x_star 0 T)
    (hx0 : x_star 0 = x₀) (hxT : x_star T = xT) (hx_mem : ∀ t ∈ Icc 0 T, x_star t ∈ U_x)
    (hu_mem : ∀ t ∈ Icc 0 T, u_star t ∈ Icc hMin hMax)
    {F_u F_ode : Finset ℝ} (hu_cont : ContinuousOn u_star (Icc 0 T \ (F_u : Set ℝ)))
    (hode_star : ∀ t ∈ Ioo 0 T \ (F_ode : Set ℝ),
      HasDerivAt x_star (drift t (x_star t) - u_star t) t)
    (hopt : ∀ x u : ℝ → ℝ, TauCeti.IsPiecewiseC1On x 0 T → x 0 = x₀ → x T = xT →
      (∀ t ∈ Icc 0 T, |x t - x_star t| ≤ r_loc) →
      (∀ t ∈ Icc 0 T, x t ∈ U_x) → (∀ t ∈ Icc 0 T, u t ∈ Icc hMin hMax) →
      (∃ F_u' : Finset ℝ, ContinuousOn u (Icc 0 T \ (F_u' : Set ℝ))) →
      (∃ F' : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F' : Set ℝ), HasDerivAt x (drift t (x t) - u t) t) →
      (∫ t in (0 : ℝ)..T, F_i t (x t) (u t)) ≤ ∫ t in (0 : ℝ)..T, F_i t (x_star t) (u_star t)) :
    ∃ K : ℝ, ∀ t ∈ Ioo 0 T \ (F_u : Set ℝ),
      ((hMin < u_star t ∧ u_star t < hMax) →
        unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t = K) ∧
      (u_star t = hMin →
        unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t ≤ K) ∧
      (u_star t = hMax →
        K ≤ unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t) := by
  let dF_u := fun τ ↦ dF_u_fun τ (x_star τ) (u_star τ)
  let dF_x := fun v ↦ dF_x_fun v (x_star v) (u_star v)
  let df_x := fun z ↦ df_x_fun z (x_star z)
  let Φ := coordinationFun dF_u dF_x df_x
  obtain ⟨r_x, L, M_F, hr_pos, hL_nn, hM_F_nn, hTube_sub, hL_bnd, hM_Fxu,
    hμ_cont, hdF_x_cont, hdF_u_cont, hΦ_cont, B_Φ, hΦ_bdd⟩ :=
    unidimCoordinationFun_profiles hT hU hdf_cont hdFx_cont hdFu_cont hx_pw hx_mem hu_mem hu_cont
  let S_good : Set ℝ := Ioo 0 T \ ((F_u ∪ F_ode : Finset ℝ) : Set ℝ)
  let S_upper : Set ℝ := {t ∈ S_good | u_star t < hMax}
  let S_lower : Set ℝ := {t ∈ S_good | hMin < u_star t}
  have hpair_le : ∀ t₁ ∈ S_upper, ∀ t₂ ∈ S_lower, Φ t₁ ≤ Φ t₂ := fun t₁ ht₁ t₂ ht₂ ↦
    coord_le_of_two_bump hT hr_pos hr_loc hL_nn hM_F_nn hTube_sub hdrift_cont hdrift_deriv
      hdf_cont hL_bnd hF_cont hFx_deriv hFu_deriv hdFx_cont hdFu_cont
      (fun t ht y hy v hv ↦ (hM_Fxu t ht y hy v hv).1)
      (fun t ht y hy v hv ↦ (hM_Fxu t ht y hy v hv).2)
      hx_pw hx0 hxT hx_mem hu_mem hu_cont hode_star hopt hμ_cont hdF_x_cont hdF_u_cont
      hΦ_cont ht₁.1 ht₂.1 ht₁.2 ht₂.2
  have hBddUp : ∀ S : Set ℝ, S ⊆ S_good → BddAbove (Φ '' S) := fun S hS ↦
    ⟨B_Φ, by rintro _ ⟨t, ht, rfl⟩; exact (abs_le.mp (hΦ_bdd t (Ioo_subset_Icc_self (hS ht).1))).2⟩
  have hBddLo : ∀ S : Set ℝ, S ⊆ S_good → BddBelow (Φ '' S) := fun S hS ↦
    ⟨-B_Φ, by rintro _ ⟨t, ht, rfl⟩; exact (abs_le.mp (hΦ_bdd t (Ioo_subset_Icc_self (hS ht).1))).1⟩
  have hexK : ∃ K : ℝ, (∀ t ∈ S_upper, Φ t ≤ K) ∧ (∀ t ∈ S_lower, K ≤ Φ t) := by
    by_cases hU_ne : S_upper.Nonempty <;> by_cases hL_ne : S_lower.Nonempty
    · refine ⟨sSup (Φ '' S_upper),
        fun t ht ↦ le_csSup (hBddUp S_upper fun _ h ↦ h.1) ⟨t, ht, rfl⟩,
        fun t₂ ht₂ ↦ csSup_le (hU_ne.image Φ) ?_⟩
      rintro _ ⟨t₁, ht₁, rfl⟩; exact hpair_le t₁ ht₁ t₂ ht₂
    · exact ⟨sSup (Φ '' S_good), fun t ht ↦ le_csSup (hBddUp S_good Subset.rfl) ⟨t, ht.1, rfl⟩,
        fun t ht ↦ False.elim (hL_ne ⟨t, ht⟩)⟩
    · exact ⟨sInf (Φ '' S_good), fun t ht ↦ False.elim (hU_ne ⟨t, ht⟩),
        fun t ht ↦ csInf_le (hBddLo S_good Subset.rfl) ⟨t, ht.1, rfl⟩⟩
    · exact ⟨0, fun t ht ↦ False.elim (hU_ne ⟨t, ht⟩), fun t ht ↦ False.elim (hL_ne ⟨t, ht⟩)⟩
  obtain ⟨K, hK_up, hK_lo⟩ := hexK
  refine ⟨K, fun t ht ↦ ?_⟩
  rw [unidimCoordinationFun_eq_of_deriv hdrift_deriv hFx_deriv hFu_deriv hx_mem hu_mem
    (Ioo_subset_Icc_self ht.1)]
  have hS_acc : ∀ r > 0, ∃ s ∈ Metric.ball t r, s ∈ S_good := fun r hr ↦ by
    have hlt_ab : max (t - r) 0 < min (t + r) T := lt_min (max_lt (by linarith [hr])
      (by linarith [ht.1.1, hr])) (max_lt (by linarith [ht.1.2, hr]) hT)
    have hinf : (Metric.ball t r ∩ Ioo 0 T).Infinite := by
      rw [Real.ball_eq_Ioo, Ioo_inter_Ioo]; exact Set.Ioo_infinite hlt_ab
    obtain ⟨s, hs, hns⟩ := (hinf.sdiff (F_u ∪ F_ode).finite_toSet).nonempty
    exact ⟨s, hs.1, hs.2, hns⟩
  let S_open := Ioo 0 T \ (F_u : Set ℝ)
  have hSo : IsOpen S_open := isOpen_Ioo.sdiff F_u.finite_toSet.isClosed
  have hS_sub : S_open ⊆ Icc 0 T \ (F_u : Set ℝ) := fun s hs ↦ ⟨Ioo_subset_Icc_self hs.1, hs.2⟩
  have hle_K : u_star t < hMax → Φ t ≤ K := fun hu_lt ↦ by
    by_contra! hK_lt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
      (((hu_cont.mono hS_sub).continuousAt (hSo.mem_nhds ht)).eventually (gt_mem_nhds hu_lt))
      (((hΦ_cont.mono hS_sub).continuousAt (hSo.mem_nhds ht)).eventually (lt_mem_nhds hK_lt)))
    obtain ⟨s, hs_ball, hs_good⟩ := hS_acc r hr
    exact absurd (hK_up s ⟨hs_good, (hball hs_ball).1⟩) (not_le_of_gt (hball hs_ball).2)
  have hge_K : hMin < u_star t → K ≤ Φ t := fun hu_gt ↦ by
    by_contra! hK_gt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
      (((hu_cont.mono hS_sub).continuousAt (hSo.mem_nhds ht)).eventually (lt_mem_nhds hu_gt))
      (((hΦ_cont.mono hS_sub).continuousAt (hSo.mem_nhds ht)).eventually (gt_mem_nhds hK_gt)))
    obtain ⟨s, hs_ball, hs_good⟩ := hS_acc r hr
    exact absurd (hK_lo s ⟨hs_good, (hball hs_ball).1⟩) (not_le_of_gt (hball hs_ball).2)
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (hle_K h2) (hge_K h1),
    fun h ↦ hle_K (h ▸ hbounds), fun h ↦ hge_K (h.symm ▸ hbounds)⟩

/-- **Theorem 1 (`\label{T1}`–`\label{T3}`), general unidimensional form:**
Along any piecewise-`C¹` optimal pair `(x_star, u_star)` of the fixed-endpoint unidimensional
problem on `[0, T]` (`0 < T`) with `hMin < hMax`, there exists `K : ℝ` such that at every
interior continuity point `t ∈ Ioo 0 T \ F_u` of `u_star`, the coordination function satisfies
`= K` on the interior `(hMin, hMax)`, `≤ K` at `hMin`, and `≥ K` at `hMax`. -/
theorem exists_coordination_const_of_isOptimalUnidim {T hMin hMax x₀ xT : ℝ} (hT : 0 < T)
    (hbounds : hMin < hMax) {U_x : Set ℝ} (hU : IsOpen U_x)
    {drift df_x_fun : ℝ → ℝ → ℝ}
    (hdrift_cont : ContinuousOn (fun q : ℝ × ℝ ↦ drift q.1 q.2) (Icc 0 T ×ˢ U_x))
    (hdrift_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, HasDerivAt (drift t) (df_x_fun t y) y)
    (hdf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ df_x_fun q.1 q.2) (Icc 0 T ×ˢ U_x))
    {F_i dF_x_fun dF_u_fun : ℝ → ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_i p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hFx_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun z ↦ F_i t z v) (dF_x_fun t y v) y)
    (hFu_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun w ↦ F_i t y w) (dF_u_fun t y v) v)
    (hdFx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_x_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hdFu_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_u_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    {x_star u_star : ℝ → ℝ} (hx_pw : TauCeti.IsPiecewiseC1On x_star 0 T)
    (hx0 : x_star 0 = x₀) (hxT : x_star T = xT) (hx_mem : ∀ t ∈ Icc 0 T, x_star t ∈ U_x)
    (hu_mem : ∀ t ∈ Icc 0 T, u_star t ∈ Icc hMin hMax)
    {F_u F_ode : Finset ℝ} (hu_cont : ContinuousOn u_star (Icc 0 T \ (F_u : Set ℝ)))
    (hode_star : ∀ t ∈ Ioo 0 T \ (F_ode : Set ℝ),
      HasDerivAt x_star (drift t (x_star t) - u_star t) t)
    (hopt : ∀ x u : ℝ → ℝ, TauCeti.IsPiecewiseC1On x 0 T → x 0 = x₀ → x T = xT →
      (∀ t ∈ Icc 0 T, x t ∈ U_x) → (∀ t ∈ Icc 0 T, u t ∈ Icc hMin hMax) →
      (∃ F_u' : Finset ℝ, ContinuousOn u (Icc 0 T \ (F_u' : Set ℝ))) →
      (∃ F' : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F' : Set ℝ), HasDerivAt x (drift t (x t) - u t) t) →
      (∫ t in (0 : ℝ)..T, F_i t (x t) (u t)) ≤ ∫ t in (0 : ℝ)..T, F_i t (x_star t) (u_star t)) :
    ∃ K : ℝ, ∀ t ∈ Ioo 0 T \ (F_u : Set ℝ),
      ((hMin < u_star t ∧ u_star t < hMax) →
        unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t = K) ∧
      (u_star t = hMin →
        unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t ≤ K) ∧
      (u_star t = hMax →
        K ≤ unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t) :=
  exists_coordination_const_of_isLocalOptimalUnidim hT hbounds one_pos hU hdrift_cont
    hdrift_deriv hdf_cont hF_cont hFx_deriv hFu_deriv hdFx_cont hdFu_cont hx_pw hx0 hxT hx_mem
    hu_mem hu_cont hode_star
    (fun x u hx hx0' hxT' _ hxU hu hc hode ↦ hopt x u hx hx0' hxT' hxU hu hc hode)

/-- **Theorem 1 (`\label{T1}`–`\label{T3}`), everywhere-continuous control form:**
When `u_star` is continuous on `Icc 0 T`, the coordination trichotomy holds at **every**
`t ∈ Icc 0 T` (including the endpoints `0` and `T` and any corner points of `x_star`). -/
theorem exists_coordination_const_Icc_of_continuousOn {T hMin hMax x₀ xT : ℝ} (hT : 0 < T)
    (hbounds : hMin < hMax) {U_x : Set ℝ} (hU : IsOpen U_x)
    {drift df_x_fun : ℝ → ℝ → ℝ}
    (hdrift_cont : ContinuousOn (fun q : ℝ × ℝ ↦ drift q.1 q.2) (Icc 0 T ×ˢ U_x))
    (hdrift_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, HasDerivAt (drift t) (df_x_fun t y) y)
    (hdf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ df_x_fun q.1 q.2) (Icc 0 T ×ˢ U_x))
    {F_i dF_x_fun dF_u_fun : ℝ → ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_i p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hFx_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun z ↦ F_i t z v) (dF_x_fun t y v) y)
    (hFu_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun w ↦ F_i t y w) (dF_u_fun t y v) v)
    (hdFx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_x_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hdFu_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_u_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    {x_star u_star : ℝ → ℝ} (hx_pw : TauCeti.IsPiecewiseC1On x_star 0 T)
    (hx0 : x_star 0 = x₀) (hxT : x_star T = xT) (hx_mem : ∀ t ∈ Icc 0 T, x_star t ∈ U_x)
    (hu_mem : ∀ t ∈ Icc 0 T, u_star t ∈ Icc hMin hMax) (hu_cont : ContinuousOn u_star (Icc 0 T))
    {F_ode : Finset ℝ} (hode_star : ∀ t ∈ Ioo 0 T \ (F_ode : Set ℝ),
      HasDerivAt x_star (drift t (x_star t) - u_star t) t)
    (hopt : ∀ x u : ℝ → ℝ, TauCeti.IsPiecewiseC1On x 0 T → x 0 = x₀ → x T = xT →
      (∀ t ∈ Icc 0 T, x t ∈ U_x) → (∀ t ∈ Icc 0 T, u t ∈ Icc hMin hMax) →
      (∃ F_u' : Finset ℝ, ContinuousOn u (Icc 0 T \ (F_u' : Set ℝ))) →
      (∃ F' : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F' : Set ℝ), HasDerivAt x (drift t (x t) - u t) t) →
      (∫ t in (0 : ℝ)..T, F_i t (x t) (u t)) ≤ ∫ t in (0 : ℝ)..T, F_i t (x_star t) (u_star t)) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T,
      ((hMin < u_star t ∧ u_star t < hMax) →
        unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t = K) ∧
      (u_star t = hMin →
        unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t ≤ K) ∧
      (u_star t = hMax →
        K ≤ unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t) := by
  have hu_c0 : ContinuousOn u_star (Icc 0 T \ ((∅ : Finset ℝ) : Set ℝ)) := by simpa using hu_cont
  obtain ⟨K, hK⟩ := exists_coordination_const_of_isOptimalUnidim hT hbounds hU hdrift_cont
    hdrift_deriv hdf_cont hF_cont hFx_deriv hFu_deriv hdFx_cont hdFu_cont hx_pw hx0 hxT hx_mem
    hu_mem hu_c0 hode_star hopt
  let Φ := coordinationFun (fun τ ↦ dF_u_fun τ (x_star τ) (u_star τ))
    (fun v ↦ dF_x_fun v (x_star v) (u_star v)) (fun z ↦ df_x_fun z (x_star z))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hΦ_c0, -⟩ :=
    unidimCoordinationFun_profiles hT hU hdf_cont hdFx_cont hdFu_cont hx_pw hx_mem hu_mem hu_c0
  have hΦ_c : ContinuousOn Φ (Icc 0 T) := by simpa using hΦ_c0
  have hΦ_eq : ∀ t ∈ Icc 0 T,
      unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t = Φ t := fun t ht ↦
    unidimCoordinationFun_eq_of_deriv hdrift_deriv hFx_deriv hFu_deriv hx_mem hu_mem ht
  refine ⟨K, fun t ht ↦ ?_⟩; rw [hΦ_eq t ht]
  have hacc : ∀ r > 0, ∃ s ∈ Metric.ball t r, s ∈ Ioo 0 T := fun r hr ↦ by
    let a := max 0 (t - r); let b := min T (t + r)
    have ha_lt : a < b := lt_min (max_lt hT (by linarith [ht.2, hr]))
      (max_lt (by linarith [ht.1, hr]) (by linarith [hr]))
    obtain ⟨s, hs⟩ : (Ioo a b).Nonempty := ⟨(a + b) / 2, by constructor <;> linarith⟩
    exact ⟨s, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
      linarith [hs.1, hs.2, le_max_right 0 (t - r), min_le_right T (t + r)],
      ⟨(le_max_left 0 (t - r)).trans_lt hs.1, hs.2.trans_le (min_le_left T (t + r))⟩⟩
  have hle_K : u_star t < hMax → Φ t ≤ K := fun hu_lt ↦ by
    by_contra! hK_lt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (((hu_cont.continuousWithinAt ht).eventually (gt_mem_nhds hu_lt)).and
        ((hΦ_c.continuousWithinAt ht).eventually (lt_mem_nhds hK_lt)))
    obtain ⟨s, hs_ball, hs_Ioo⟩ := hacc r hr
    have h_ev := hball ⟨hs_ball, Ioo_subset_Icc_self hs_Ioo⟩
    have hΦ_s := hΦ_eq s (Ioo_subset_Icc_self hs_Ioo) ▸ (hK s ⟨hs_Ioo, by simp⟩)
    rcases (hu_mem s (Ioo_subset_Icc_self hs_Ioo)).1.eq_or_lt with hmin | hmin
    · linarith [hΦ_s.2.1 hmin.symm, h_ev.2]
    · linarith [hΦ_s.1 ⟨hmin, h_ev.1⟩, h_ev.2]
  have hge_K : hMin < u_star t → K ≤ Φ t := fun hu_gt ↦ by
    by_contra! hK_gt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (((hu_cont.continuousWithinAt ht).eventually (lt_mem_nhds hu_gt)).and
        ((hΦ_c.continuousWithinAt ht).eventually (gt_mem_nhds hK_gt)))
    obtain ⟨s, hs_ball, hs_Ioo⟩ := hacc r hr
    have h_ev := hball ⟨hs_ball, Ioo_subset_Icc_self hs_Ioo⟩
    have hΦ_s := hΦ_eq s (Ioo_subset_Icc_self hs_Ioo) ▸ (hK s ⟨hs_Ioo, by simp⟩)
    rcases (hu_mem s (Ioo_subset_Icc_self hs_Ioo)).2.eq_or_lt with hmax | hmax
    · linarith [hΦ_s.2.2 hmax, h_ev.2]
    · linarith [hΦ_s.1 ⟨h_ev.1, hmax⟩, h_ev.2]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (hle_K h2) (hge_K h1),
    fun h ↦ hle_K (h ▸ hbounds), fun h ↦ hge_K (h.symm ▸ hbounds)⟩

private lemma fishery_rem_intervalIntegrable {n : ℕ} {P : FisheryProblem n} (hwp : P.IsWellPosed)
    (i : Fin n) {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs_pw : TauCeti.IsPiecewiseC1On s 0 P.horizon)
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j) :
    IntervalIntegrable (fun t ↦ (∑ j ∈ Finset.univ.erase i,
      speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j) (s t j)
        (stateInducedHarvest P s t j)) * Real.exp (-P.δ * t)) volume 0 P.horizon := by
  have hT := hwp.1
  have hs_c : ContinuousOn s (Icc 0 P.horizon) := uIcc_of_le hT.le ▸ hs_pw.continuousOn
  have hexp_c : Continuous (fun t : ℝ ↦ Real.exp (-P.δ * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨F_s, hF_s⟩ := hs_pw.exists_finset_differentiableAt
  have hcs : ∀ j : Fin n, ContinuousOn (fun t ↦ s t j) (Icc 0 P.horizon) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).continuousOn.comp hs_c (mapsTo_univ _ _)
  have hs_ae : ∀ j : Fin n, AEMeasurable (fun t ↦ s t j) (volume.restrict (Ioc 0 P.horizon)) :=
    fun j ↦ ((hcs j).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      |>.aemeasurable
  have hds_ae : ∀ j : Fin n,
      AEMeasurable (fun t ↦ deriv (fun τ ↦ s τ j) t) (volume.restrict (Ioc 0 P.horizon)) := by
    intro j
    have hdz := ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp_aestronglyMeasurable
      (uIoc_of_le hT.le ▸ hs_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc)
      ).aemeasurable
    refine hdz.congr ?_; rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_notMem_finset_real (insert P.horizon F_s)] with t ht ht_Ioc
    have ht0 : t ∈ Ioo (min 0 P.horizon) (max 0 P.horizon) \ (F_s : Set ℝ) := by
      rw [min_eq_left hT.le, max_eq_right hT.le]
      exact ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦ ht (by simp [h])⟩, fun h ↦ ht (by simp [h])⟩
    exact (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt t
      (hF_s t ht0).hasDerivAt).deriv).symm
  have hcoup_ae : ∀ j : Fin n, AEMeasurable (fun t ↦ speciesCoupling P.bio (s t).ofLp j)
      (volume.restrict (Ioc 0 P.horizon)) := fun j ↦ by
    simp only [speciesCoupling_apply]
    refine (Finset.aemeasurable_fun_sum _ fun m _ ↦
      (aemeasurable_const.mul ((hs_ae j).pow_const _)).mul ((hs_ae m).pow_const _)).add
      (Finset.aemeasurable_fun_sum _ fun m _ ↦ Finset.aemeasurable_fun_sum _ fun q _ ↦
        ((aemeasurable_const.mul ((hs_ae j).pow_const _)).mul
          ((hs_ae m).pow_const _)).mul ((hs_ae q).pow_const _))
  have hh_ae : ∀ j : Fin n, AEMeasurable (fun t ↦ stateInducedHarvest P s t j)
      (volume.restrict (Ioc 0 P.horizon)) := fun j ↦ by
    simp only [stateInducedHarvest_apply, inverseHarvestRate_apply, logisticGrowth_apply]
    exact (((aemeasurable_const.mul (hs_ae j)).mul
      (aemeasurable_const.sub ((hs_ae j).div_const _))).sub (hcoup_ae j)).sub (hds_ae j)
  have hrem_ae : AEStronglyMeasurable (fun t ↦ (∑ j ∈ Finset.univ.erase i,
      speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j) (s t j)
        (stateInducedHarvest P s t j)) * Real.exp (-P.δ * t))
      (volume.restrict (Ioc 0 P.horizon)) :=
    AEMeasurable.aestronglyMeasurable <| (Finset.aemeasurable_fun_sum _ fun j _ ↦ by
      simp only [speciesRevenue_apply]
      exact ((aemeasurable_const.mul (hh_ae j)).sub
        (aemeasurable_const.mul ((hh_ae j).pow_const 2))).sub
        ((aemeasurable_const.mul ((hh_ae j).pow_const _)).div (hs_ae j))).mul
      (aemeasurable_id.const_mul (-P.δ)).exp
  obtain ⟨B_d, hB_d⟩ := isBounded_iff_forall_norm_le.mp hs_pw.isBounded_image_deriv
  have hds_bnd : ∀ t ∈ Ioo 0 P.horizon \ (F_s : Set ℝ), ∀ j : Fin n,
      |deriv (fun τ ↦ s τ j) t| ≤ max B_d 0 := fun t ht j ↦ by
    have ht0 : t ∈ Ioo (min 0 P.horizon) (max 0 P.horizon) \ (F_s : Set ℝ) := by
      rwa [min_eq_left hT.le, max_eq_right hT.le]
    have hdeq : deriv (fun τ ↦ s τ j) t = deriv s t j :=
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt t
        (hF_s t ht0).hasDerivAt).deriv
    have hn := (PiLp.norm_apply_le (deriv s t) j).trans
      (hB_d (deriv s t) ⟨t, uIcc_of_le hT.le ▸ Ioo_subset_Icc_self ht.1, rfl⟩)
    rw [hdeq]; exact (Real.norm_eq_abs _ ▸ hn).trans (le_max_left _ _)
  have hsc_pos_b : ∀ j : Fin n, ∃ M_s L_s : ℝ, 0 ≤ M_s ∧ 0 ≤ L_s ∧
      ∀ t ∈ Icc 0 P.horizon, |s t j| ≤ M_s ∧ |(s t j)⁻¹| ≤ L_s := fun j ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (hcs j).abs).bddAbove
    obtain ⟨L, hL⟩ := (isCompact_Icc.image_of_continuousOn
      (((hcs j).inv₀ fun t ht ↦ (hs_pos t ht j).ne').abs)).bddAbove
    exact ⟨max M 0, max L 0, le_max_right _ _, le_max_right _ _, fun t ht ↦
      ⟨(hM ⟨t, ht, rfl⟩).trans (le_max_left _ _), (hL ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩⟩
  choose M_s L_s hM_s_nn hL_s_nn hs_ML using hsc_pos_b
  have hcont_rem_fn : ContinuousOn (fun t ↦
      ∑ j ∈ Finset.univ.erase i, (|P.econ.p₀ j| *
        (|P.bio.r j * s t j * (1 - s t j / P.bio.k j) - speciesCoupling P.bio (s t).ofLp j| +
          max B_d 0) + |P.econ.p₁ j| *
        (|P.bio.r j * s t j * (1 - s t j / P.bio.k j) - speciesCoupling P.bio (s t).ofLp j| +
          max B_d 0) ^ 2 + |P.econ.c j| *
        (|P.bio.r j * s t j * (1 - s t j / P.bio.k j) - speciesCoupling P.bio (s t).ofLp j| +
          max B_d 0) ^ P.econ.α j * L_s j) * Real.exp (-P.δ * t)) (Icc 0 P.horizon) := by
    refine continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.mul ?_
      (hexp_c.continuousOn.comp continuousOn_id (mapsTo_univ _ _))
    have hcoup_c :
        ContinuousOn (fun t ↦ speciesCoupling P.bio (s t).ofLp j) (Icc 0 P.horizon) := by
      simp only [speciesCoupling_apply]
      refine (continuousOn_finsetSum _ fun m _ ↦ (continuousOn_const.mul
        ((hcs j).rpow_const fun t ht ↦ Or.inl (hs_pos t ht j).ne')).mul
        ((hcs m).rpow_const fun t ht ↦ Or.inl (hs_pos t ht m).ne')).add
        (continuousOn_finsetSum _ fun m _ ↦ continuousOn_finsetSum _ fun q _ ↦
          ((continuousOn_const.mul ((hcs j).rpow_const fun t ht ↦
            Or.inl (hs_pos t ht j).ne')).mul
            ((hcs m).rpow_const fun t ht ↦ Or.inl (hs_pos t ht m).ne')).mul
            ((hcs q).rpow_const fun t ht ↦ Or.inl (hs_pos t ht q).ne'))
    have hterm_c : ContinuousOn (fun t ↦ |P.bio.r j * s t j * (1 - s t j / P.bio.k j) -
        speciesCoupling P.bio (s t).ofLp j| + max B_d 0) (Icc 0 P.horizon) :=
      (((continuousOn_const.mul (hcs j)).mul
        (continuousOn_const.sub ((hcs j).div_const _))).sub hcoup_c).abs.add continuousOn_const
    refine ((continuousOn_const.mul hterm_c).add
      (continuousOn_const.mul (hterm_c.pow 2))).add ((continuousOn_const.mul
      (hterm_c.rpow_const fun t _ ↦ Or.inr (zero_le_one.trans (hwp.2.2.2.2.1 j)))).mul
      continuousOn_const)
  obtain ⟨C_rem, hC_rem⟩ := (isCompact_Icc.image_of_continuousOn hcont_rem_fn).bddAbove
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hrem_ae (max C_rem 0) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_notMem_finset_real (insert P.horizon F_s)] with t ht ht_Ioc
  have htI : t ∈ Icc 0 P.horizon := Ioc_subset_Icc_self ht_Ioc
  have ht_oo : t ∈ Ioo 0 P.horizon \ (F_s : Set ℝ) :=
    ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦ ht (by simp [h])⟩, fun h ↦ ht (by simp [h])⟩
  have hrem_le : |(∑ j ∈ Finset.univ.erase i, speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j)
      (P.econ.c j) (P.econ.α j) (s t j) (stateInducedHarvest P s t j)) * Real.exp (-P.δ * t)| ≤
      C_rem := by
    refine le_trans ?_ (hC_rem ⟨t, htI, rfl⟩)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hH : |stateInducedHarvest P s t j| ≤
        |P.bio.r j * s t j * (1 - s t j / P.bio.k j) - speciesCoupling P.bio (s t).ofLp j| +
          max B_d 0 := by
      simp only [stateInducedHarvest_apply, inverseHarvestRate_apply, logisticGrowth_apply]
      exact (abs_sub _ _).trans (add_le_add le_rfl (hds_bnd t ht_oo j))
    have hH_nn : 0 ≤ |P.bio.r j * s t j * (1 - s t j / P.bio.k j) -
        speciesCoupling P.bio (s t).ofLp j| + max B_d 0 :=
      add_nonneg (abs_nonneg _) (le_max_right _ _)
    rw [speciesRevenue_apply]
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_pow]
      exact add_le_add (mul_le_mul_of_nonneg_left hH (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hH 2) (abs_nonneg _))
    · rw [div_eq_mul_inv, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((Real.abs_rpow_le_abs_rpow _ _).trans
        (Real.rpow_le_rpow (abs_nonneg _) hH (zero_le_one.trans (hwp.2.2.2.2.1 j))))
        (abs_nonneg _))
        (hs_ML j t htI).2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hH_nn _))
  exact (Real.norm_eq_abs _).le.trans (hrem_le.trans (le_max_left _ _))

/-- **Theorem 1 (`\label{T1}`–`\label{T3}`), direct fishery specialization:**
Along an optimal positive trajectory `x_star ∈ literalUnidimSet P s i` with induced control
`u_star` continuous on `Icc 0 P.horizon \ F_u` (`P.IsWellPosed`, `P.hMin i < P.hMax i`),
`fisheryCoordinationFun P s i x_star u_star` satisfies the coordination trichotomy at every
`t ∈ Ioo 0 P.horizon \ F_u`. -/
theorem fishery_necessary_maximum_condition {n : ℕ} {P : FisheryProblem n} (hwp : P.IsWellPosed)
    (i : Fin n) (hbounds : P.hMin i < P.hMax i) {s : ℝ → EuclideanSpace ℝ (Fin n)}
    (hs_pw : TauCeti.IsPiecewiseC1On s 0 P.horizon)
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j)
    {x_star : ℝ → ℝ} (hx_mem_set : x_star ∈ literalUnidimSet P s i)
    (hx_pos : ∀ t ∈ Icc 0 P.horizon, 0 < x_star t)
    (hmax : IsMaxOn (literalUnidimProfit P s i) (literalUnidimSet P s i) x_star)
    {u_star : ℝ → ℝ} (hu_mem : ∀ t ∈ Icc 0 P.horizon, u_star t ∈ Icc (P.hMin i) (P.hMax i))
    {F_u F_ode : Finset ℝ} (hu_cont : ContinuousOn u_star (Icc 0 P.horizon \ (F_u : Set ℝ)))
    (hu_ode : ∀ t ∈ Ioo 0 P.horizon \ (F_ode : Set ℝ),
      u_star t = inverseHarvestRate P.bio (coordUpdate s i x_star t) (deriv x_star t) i) :
    ∃ K : ℝ, ∀ t ∈ Ioo 0 P.horizon \ (F_u : Set ℝ),
      ((P.hMin i < u_star t ∧ u_star t < P.hMax i) →
        fisheryCoordinationFun P s i x_star u_star t = K) ∧
      (u_star t = P.hMin i → fisheryCoordinationFun P s i x_star u_star t ≤ K) ∧
      (u_star t = P.hMax i → K ≤ fisheryCoordinationFun P s i x_star u_star t) := by
  obtain ⟨hx0, hxT, hx_pw, -⟩ := mem_literalUnidimSet_iff.mp hx_mem_set
  have hT := hwp.1
  have hs_c : ContinuousOn s (Icc 0 P.horizon) := uIcc_of_le hT.le ▸ hs_pw.continuousOn
  have hs_nz : ∀ t ∈ Icc 0 P.horizon, ∀ j ≠ i, s t j ≠ 0 := fun t ht j _ ↦ (hs_pos t ht j).ne'
  have hk_ne : P.bio.k i ≠ 0 := (hwp.2.2.1 i).2.ne'
  have hdrift_c := continuousOn_unidimDrift P i hs_c hs_nz
  have hdf_c := continuousOn_deriv_unidimDrift P i hk_ne hs_c hs_nz
  let F_0 : ℝ → ℝ → ℝ → ℝ := fun t y v ↦
    speciesRevenue (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i) (P.econ.α i) y v * Real.exp (-P.δ * t)
  let dF_x : ℝ → ℝ → ℝ → ℝ := fun t y v ↦
    (P.econ.c i * v ^ P.econ.α i / y ^ 2) * Real.exp (-P.δ * t)
  let dF_u : ℝ → ℝ → ℝ → ℝ := fun t y v ↦
    marginalHarvestRevenue (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i) (P.econ.α i) y v *
      Real.exp (-P.δ * t)
  let rem : ℝ → ℝ := fun t ↦ (∑ j ∈ Finset.univ.erase i,
    speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j) (s t j)
      (stateInducedHarvest P s t j)) * Real.exp (-P.δ * t)
  have hα : 1 ≤ P.econ.α i := hwp.2.2.2.2.1 i
  have hrpow : Continuous (fun v : ℝ ↦ v ^ P.econ.α i) :=
    Real.continuous_rpow_const (by linarith)
  have hrpow1 : Continuous (fun v : ℝ ↦ v ^ (P.econ.α i - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr hα)
  have hexp_c : Continuous (fun t : ℝ ↦ Real.exp (-P.δ * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have ht_f : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.1)
      (Icc 0 P.horizon ×ˢ Ioi 0 ×ˢ Icc (P.hMin i) (P.hMax i)) := continuousOn_fst
  have hy_f : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.1)
      (Icc 0 P.horizon ×ˢ Ioi 0 ×ˢ Icc (P.hMin i) (P.hMax i)) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hv_f : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.2)
      (Icc 0 P.horizon ×ˢ Ioi 0 ×ˢ Icc (P.hMin i) (P.hMax i)) :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hF0_c : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_0 p.1 p.2.1 p.2.2)
      (Icc 0 P.horizon ×ˢ Ioi 0 ×ˢ Icc (P.hMin i) (P.hMax i)) :=
    ((((continuousOn_const.mul hv_f).sub (continuousOn_const.mul (hv_f.pow 2))).sub
      ((continuousOn_const.mul (hrpow.continuousOn.comp hv_f (mapsTo_univ _ _))).div hy_f
        fun p hp ↦ hp.2.1.ne')).mul
      (hexp_c.continuousOn.comp ht_f (mapsTo_univ _ _)))
  have hdFx_c : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_x p.1 p.2.1 p.2.2)
      (Icc 0 P.horizon ×ˢ Ioi 0 ×ˢ Icc (P.hMin i) (P.hMax i)) :=
    (((continuousOn_const.mul (hrpow.continuousOn.comp hv_f (mapsTo_univ _ _))).div
      (hy_f.pow 2) fun p hp ↦ pow_ne_zero 2 hp.2.1.ne').mul
      (hexp_c.continuousOn.comp ht_f (mapsTo_univ _ _)))
  have hdFu_c : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_u p.1 p.2.1 p.2.2)
      (Icc 0 P.horizon ×ˢ Ioi 0 ×ˢ Icc (P.hMin i) (P.hMax i)) :=
    (((continuousOn_const.sub (continuousOn_const.mul hv_f)).sub
      ((continuousOn_const.mul (hrpow1.continuousOn.comp hv_f (mapsTo_univ _ _))).div hy_f
        fun p hp ↦ hp.2.1.ne')).mul
      (hexp_c.continuousOn.comp ht_f (mapsTo_univ _ _)))
  have hrem_int : IntervalIntegrable rem volume 0 P.horizon :=
    fishery_rem_intervalIntegrable hwp i hs_pw hs_pos
  have hopt_F0 : ∀ x u : ℝ → ℝ, TauCeti.IsPiecewiseC1On x 0 P.horizon →
      x 0 = P.x₀ i → x P.horizon = P.xT i → (∀ t ∈ Icc 0 P.horizon, x t ∈ Ioi (0 : ℝ)) →
      (∀ t ∈ Icc 0 P.horizon, u t ∈ Icc (P.hMin i) (P.hMax i)) →
      (∃ F_u' : Finset ℝ, ContinuousOn u (Icc 0 P.horizon \ (F_u' : Set ℝ))) →
      (∃ F' : Finset ℝ, ∀ t ∈ Ioo 0 P.horizon \ (F' : Set ℝ),
        HasDerivAt x (unidimDrift P s i t (x t) - u t) t) →
      (∫ t in (0 : ℝ)..P.horizon, F_0 t (x t) (u t)) ≤
        ∫ t in (0 : ℝ)..P.horizon, F_0 t (x_star t) (u_star t) := by
    intro x u hx_pw' hx0' hxT' hx_pos' hu_mem' ⟨F_u', hu_c'⟩ ⟨F', hdx'⟩
    have hx_mem' : x ∈ literalUnidimSet P s i := by
      rw [mem_literalUnidimSet_iff]
      refine ⟨hx0', hxT', hx_pw', F', fun t ht ↦ ?_⟩
      have hu_eq := (eq_inverseHarvestRate_coordUpdate_iff P s i x t (deriv x t) (u t)).mpr
        (by rw [(hdx' t ht).deriv, unidimRHS_apply])
      rw [← hu_eq]; exact hu_mem' t (Ioo_subset_Icc_self ht.1)
    have hsplit_int : ∀ y v : ℝ → ℝ, TauCeti.IsPiecewiseC1On y 0 P.horizon →
        (∀ t ∈ Icc 0 P.horizon, 0 < y t) →
        (∀ t ∈ Icc 0 P.horizon, v t ∈ Icc (P.hMin i) (P.hMax i)) →
        {F_v : Finset ℝ} → ContinuousOn v (Icc 0 P.horizon \ (F_v : Set ℝ)) →
        {F_d : Finset ℝ} → (∀ t ∈ Ioo 0 P.horizon \ (F_d : Set ℝ),
          v t = inverseHarvestRate P.bio (coordUpdate s i y t) (deriv y t) i) →
        IntervalIntegrable (fun t ↦ F_0 t (y t) (v t)) volume 0 P.horizon ∧
          literalUnidimProfit P s i y =
            (∫ t in (0 : ℝ)..P.horizon, F_0 t (y t) (v t)) +
              ∫ t in (0 : ℝ)..P.horizon, rem t := by
      intro y v hy_pw hy_pos hv_mem F_v hv_c F_d hv_ode
      have hy_c : ContinuousOn y (Icc 0 P.horizon) := uIcc_of_le hT.le ▸ hy_pw.continuousOn
      obtain ⟨m_y, hm_y_in, hm_y_min⟩ := isCompact_Icc.exists_isMinOn
        ⟨0, left_mem_Icc.mpr hT.le⟩ hy_c
      have hm_y_pos : 0 < y m_y := hy_pos m_y hm_y_in
      have hF0_ae_c : ContinuousOn (fun t ↦ F_0 t (y t) (v t)) (Ioo 0 P.horizon \ (F_v : Set ℝ)) :=
        hF0_c.comp ((continuousOn_id.mono (sdiff_subset.trans Ioo_subset_Icc_self)).prodMk
          ((hy_c.mono (sdiff_subset.trans Ioo_subset_Icc_self)).prodMk
            (hv_c.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)))) fun t ht ↦
          ⟨Ioo_subset_Icc_self ht.1, hy_pos t (Ioo_subset_Icc_self ht.1),
            hv_mem t (Ioo_subset_Icc_self ht.1)⟩
      let F_0_int_bnd : ℝ → ℝ := fun t ↦
        (|P.econ.p₀ i| * max |P.hMin i| |P.hMax i| +
          |P.econ.p₁ i| * (max |P.hMin i| |P.hMax i|) ^ 2 +
          |P.econ.c i| * (max |P.hMin i| |P.hMax i|) ^ P.econ.α i / y m_y) * Real.exp (-P.δ * t)
      obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.image_of_continuousOn
        ((continuous_const.mul hexp_c).continuousOn :
          ContinuousOn F_0_int_bnd (Icc 0 P.horizon))).bddAbove
      have hF0_ii : IntervalIntegrable (fun t ↦ F_0 t (y t) (v t)) volume 0 P.horizon := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          (integrableOn_of_continuousOn_sdiff_bounded hF0_ae_c (M := max C₀ 0) fun t ht ↦ ?_)
        have htI := Ioo_subset_Icc_self ht.1
        have hv_b : |v t| ≤ max |P.hMin i| |P.hMax i| := abs_le.mpr
          ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans (hv_mem t htI).1,
            (hv_mem t htI).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
        refine le_trans ?_ ((hC₀ ⟨t, htI, rfl⟩).trans (le_max_left _ _))
        dsimp only [F_0, F_0_int_bnd]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [speciesRevenue_apply]
        refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_pow]
          exact add_le_add (mul_le_mul_of_nonneg_left hv_b (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv_b 2) (abs_nonneg _))
        · rw [abs_div, abs_mul, abs_of_pos (hy_pos t htI)]
          exact div_le_div₀ (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg
              (le_max_of_le_left (abs_nonneg _)) _))
            (mul_le_mul_of_nonneg_left ((Real.abs_rpow_le_abs_rpow _ _).trans
              (Real.rpow_le_rpow (abs_nonneg _) hv_b (zero_le_one.trans hα))) (abs_nonneg _))
            hm_y_pos (hm_y_min htI)
      have hprof_eq : literalUnidimProfit P s i y =
          ∫ t in (0 : ℝ)..P.horizon, (F_0 t (y t) (v t) + rem t) := by
        rw [literalUnidimProfit_apply]; refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hT.le]
        filter_upwards [ae_notMem_finset_real (insert P.horizon F_d)] with t ht htI
        have ht0 : t ∈ Ioo 0 P.horizon \ (F_d : Set ℝ) :=
          ⟨⟨htI.1, htI.2.lt_of_ne fun h ↦ ht (by simp [h])⟩, fun h ↦ ht (by simp [h])⟩
        rw [← hv_ode t ht0, literalUnidimIntegrand_split]
      exact ⟨hF0_ii, hprof_eq.trans (intervalIntegral.integral_add hF0_ii hrem_int)⟩
    have h1 := hsplit_int x u hx_pw' hx_pos' hu_mem' hu_c' fun t ht ↦
      (eq_inverseHarvestRate_coordUpdate_iff P s i x t (deriv x t) (u t)).mpr
        (by rw [(hdx' t ht).deriv, unidimRHS_apply])
    have h2 := hsplit_int x_star u_star hx_pw hx_pos hu_mem hu_cont hu_ode
    have hprof_le : literalUnidimProfit P s i x ≤ literalUnidimProfit P s i x_star := hmax hx_mem'
    rw [h1.2, h2.2] at hprof_le; linarith
  obtain ⟨F_0_x, hF_0_x⟩ := hx_pw.exists_finset_differentiableAt
  obtain ⟨K, hK⟩ := exists_coordination_const_of_isOptimalUnidim hT hbounds isOpen_Ioi hdrift_c
    (fun t _ y hy ↦ hasDerivAt_unidimDrift_state P s i hk_ne t hy.ne')
    (hdf_c.congr fun q hq ↦ ((hasDerivAt_unidimDrift_state P s i hk_ne q.1 hq.2.ne').deriv).symm)
    hF0_c
    (fun t _ y hy v _ ↦ by
      simpa only [F_0, dF_x] using (hasDerivAt_speciesRevenue_stock (P.econ.p₀ i) (P.econ.p₁ i)
        (P.econ.c i) (P.econ.α i) hy.ne' v).mul_const (Real.exp (-P.δ * t)))
    (fun t _ y _ v _ ↦ by
      simpa only [F_0, dF_u] using (hasDerivAt_speciesRevenue_marginalHarvestRevenue (P.econ.p₀ i)
        (P.econ.p₁ i) (P.econ.c i) (P.econ.α i) y v (Or.inr hα)).mul_const (Real.exp (-P.δ * t)))
    hdFx_c hdFu_c hx_pw hx0 hxT hx_pos hu_mem hu_cont (F_ode := F_0_x ∪ F_ode)
    (fun t ht ↦ by
      have hderiv := ((eq_inverseHarvestRate_coordUpdate_iff P s i x_star t (deriv x_star t)
        (u_star t)).mp (hu_ode t ⟨ht.1,
          fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F_0_x h))⟩))
      rw [unidimRHS_apply] at hderiv
      have ht0 : t ∈ Ioo (min 0 P.horizon) (max 0 P.horizon) \ (F_0_x : Set ℝ) := by
        rw [min_eq_left hT.le, max_eq_right hT.le]
        exact ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F_ode h))⟩
      exact hderiv ▸ (hF_0_x t ht0).hasDerivAt)
    hopt_F0
  have hfish_eq : ∀ t ∈ Icc 0 P.horizon,
      fisheryCoordinationFun P s i x_star u_star t =
        unidimCoordinationFun F_0 (fun τ y v ↦ unidimDrift P s i τ y - v) x_star u_star t := by
    intro t _
    simp only [fisheryCoordinationFun_apply, unidimCoordinationFun_apply, coordinationFun_apply]
    have hdu : deriv (fun w ↦ literalUnidimIntegrand P s i t (x_star t) w) (u_star t) =
        deriv (fun w ↦ F_0 t (x_star t) w) (u_star t) := by
      have hfn : (fun w ↦ literalUnidimIntegrand P s i t (x_star t) w) =
          fun w ↦ F_0 t (x_star t) w + rem t := funext fun w ↦ by
        dsimp only [F_0, rem]; exact literalUnidimIntegrand_split P s i t (x_star t) w
      rw [hfn, deriv_add_const]
    have hdx_eq : ∀ v ∈ uIcc 0 t,
        deriv (fun y ↦ literalUnidimIntegrand P s i v y (u_star v)) (x_star v) =
          deriv (fun y ↦ F_0 v y (u_star v)) (x_star v) := fun v _ ↦ by
      have hfn : (fun y ↦ literalUnidimIntegrand P s i v y (u_star v)) =
          fun y ↦ F_0 v y (u_star v) + rem v := funext fun y ↦ by
        dsimp only [F_0, rem]; exact literalUnidimIntegrand_split P s i v y (u_star v)
      rw [hfn, deriv_add_const]
    have hdf_eq : ∀ z, unidimRHS P s i z = fun y v ↦ unidimDrift P s i z y - v := fun _ ↦ rfl
    rw [hdu]; simp_rw [hdf_eq]; congr 1
    exact intervalIntegral.integral_congr fun v hv ↦ by rw [hdx_eq v hv]
  exact ⟨K, fun t ht ↦ by rw [hfish_eq t (Ioo_subset_Icc_self ht.1)]; exact hK t ht⟩

/-- **Theorem 1 (`\label{T1}`–`\label{T3}`), coupled slice form for decoupled fisheries.** -/
theorem fishery_necessary_maximum_condition_coupled_of_decoupled {n : ℕ} {P : FisheryProblem n}
    (hwp : P.IsWellPosed) (i : Fin n) (hbounds : P.hMin i < P.hMax i)
    (hc₂ : ∀ a b : Fin n, b ≠ a → P.bio.c₂ a b = 0)
    (hc₃ : ∀ a b c : Fin n, b < c → b ≠ a → c ≠ a → P.bio.c₃ a b c = 0)
    {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs_adm : s ∈ admissibleSet P)
    (hs_pw : TauCeti.IsPiecewiseC1On s 0 P.horizon)
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j)
    {x_star : ℝ → ℝ} (hx_mem : x_star ∈ coupledCoordSlice P s i)
    (hx_pos : ∀ t ∈ Icc 0 P.horizon, 0 < x_star t)
    (hmax : IsMaxOn (fun z ↦ stateProfit P (coordUpdate s i z)) (coupledCoordSlice P s i) x_star)
    {u_star : ℝ → ℝ} (hu_mem : ∀ t ∈ Icc 0 P.horizon, u_star t ∈ Icc (P.hMin i) (P.hMax i))
    {F_u F_ode : Finset ℝ} (hu_cont : ContinuousOn u_star (Icc 0 P.horizon \ (F_u : Set ℝ)))
    (hu_ode : ∀ t ∈ Ioo 0 P.horizon \ (F_ode : Set ℝ),
      u_star t = inverseHarvestRate P.bio (coordUpdate s i x_star t) (deriv x_star t) i) :
    ∃ K : ℝ, ∀ t ∈ Ioo 0 P.horizon \ (F_u : Set ℝ),
      ((P.hMin i < u_star t ∧ u_star t < P.hMax i) →
        fisheryCoordinationFun P s i x_star u_star t = K) ∧
      (u_star t = P.hMin i → fisheryCoordinationFun P s i x_star u_star t ≤ K) ∧
      (u_star t = P.hMax i → K ≤ fisheryCoordinationFun P s i x_star u_star t) := by
  have hset := literalUnidimSet_eq_coupledCoordSlice_of_decoupled hc₂ hc₃ hs_adm i
  have hprof : literalUnidimProfit P s i = fun z ↦ stateProfit P (coordUpdate s i z) :=
    funext fun z ↦ literalUnidimProfit_eq_stateProfit_of_decoupled hc₂ hc₃ s i z
  rw [← hset] at hx_mem hmax
  exact fishery_necessary_maximum_condition hwp i hbounds hs_pw hs_pos hx_mem hx_pos
    (hprof ▸ hmax) hu_mem hu_cont hu_ode

end TheoremOne

end Papers.arxiv_2501_09452
