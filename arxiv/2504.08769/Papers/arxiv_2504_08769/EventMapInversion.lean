module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Izzo, Sebastien Origer, Giacomo
   Acciarini, Francesco Biscani, "High-order expansion of Neural Ordinary Differential Equations
   flows", arXiv:2504.08769 (v1), https://arxiv.org/abs/2504.08769v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Papers.arxiv_2504_08769.EventTransitionTensor
public import Papers.arxiv_2504_08769.MultiIndexTaylor
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Dynamics.Flow.Variational

/-!
# Multivariate Jet Map Inversion and Nonvacuity for Event Transition Tensors

This module completes the map-inversion jet calculus and intended-domain nonvacuity witnesses
for Event Transition Tensors (ETTs), under standard Lean axioms:

1. **Multivariate Taylor Jet Composition and Map Inversion**: algebraic composition functoriality
   `mvTaylorPoly_comp_eq`, exact polynomial jet inversion (`eq_mvTaylorPoly_inv_of_comp`),
   the augmented event-input map (`augmentedEventInputMap`) and its differential isomorphism
   (`augmentedEventInputEquiv`), polynomial substitution
   (`eventMapTaylorPoly_eq_subst_of_isLittleO`),
   and the equivalence between truncated augmented-flow jet inversion and `eventMapTaylorPoly`
   (`augmented_jet_inversion_eq_eventMapTaylorPoly`).
2. **Intended-Domain Nonvacuity Witnesses**: a genuine non-autonomous nonlinear time-dependent
   flow coupled with `sphericalEvent` (`nonvacuity_timeDependentFlow_sphericalEvent`), verifying
   the full `TimeDependentFlow` / `HasFirstVariationalFlow` / transversal event / open-neighborhood
   `C^k` ETT chain, plus a gate-crossing witness for `planarGateEvent`.

## Main declarations

* `Papers.arxiv_2504_08769.truncateMultiIndexPoly`,
  `Papers.arxiv_2504_08769.truncateMultiIndexPoly_stateParamEquiv_zero`,
  `Papers.arxiv_2504_08769.mvTaylorPoly_comp_eq`,
  `Papers.arxiv_2504_08769.eq_mvTaylorPoly_inv_of_comp`,
  `Papers.arxiv_2504_08769.augmentedEventInputMap`,
  `Papers.arxiv_2504_08769.augmentedEventInputEquiv`,
  `Papers.arxiv_2504_08769.augmented_jet_composition_eq_eventMapTaylorPoly`,
  `Papers.arxiv_2504_08769.eventMapTaylorPoly_eq_subst_of_isLittleO`,
  `Papers.arxiv_2504_08769.augmented_jet_inversion_eq_eventMapTaylorPoly`.
* `Papers.arxiv_2504_08769.nonvacuity_timeDependentFlow_sphericalEvent`,
  `Papers.arxiv_2504_08769.nonvacuity_planarGateEvent`.

## Source correspondence

From `main.tex` (`arXiv:2504.08769v1`):

* `Methods: Computing ETTs` (lines 318–364): Section 1 (map-inversion jet calculus).
* `Results: Application to Astrodynamics & Drone Racing` (lines 170–317): Section 2 (concrete
  time-dependent flow + spherical/gate event nonvacuity).
-/

public section

open Filter Set Topology
open scoped BigOperators ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_2504_08769

/-! ### 1. Multivariate Taylor Jet Functoriality and Map Inversion -/

section JetMapInversion

/-- Truncation of a multivariate polynomial `∑_{|α| ≤ k} c α * u^α` at total degree `k`. -/
noncomputable def truncateMultiIndexPoly {d : ℕ} (k : ℕ)
    (c : (Fin d → ℕ) → ℝ) (u : TauCeti.CoordinateSpace d) : ℝ :=
  ∑ α ∈ multiIndexLeSet d k, c α * multiIndexMonomial u α

lemma truncateMultiIndexPoly_def {d : ℕ} (k : ℕ)
    (c : (Fin d → ℕ) → ℝ) (u : TauCeti.CoordinateSpace d) :
    truncateMultiIndexPoly k c u = ∑ α ∈ multiIndexLeSet d k, c α * multiIndexMonomial u α := by
  rw [truncateMultiIndexPoly]

/-- Restricting `truncateMultiIndexPoly` to the subspace `(u, 0)` drops all multi-indices with
positive exponent in the appended coordinate. -/
lemma truncateMultiIndexPoly_stateParamEquiv_zero {d k : ℕ}
    (c : (Fin (d + 1) → ℕ) → ℝ) (u : TauCeti.CoordinateSpace d) :
    truncateMultiIndexPoly k c (stateParamEquiv d 1 (u, 0)) =
      truncateMultiIndexPoly k (fun β : Fin d → ℕ ↦ c (Fin.addCases β (fun _ ↦ 0))) u := by
  rw [truncateMultiIndexPoly_def, truncateMultiIndexPoly_def]
  let extZ : (Fin d → ℕ) → (Fin (d + 1) → ℕ) := fun β ↦ Fin.addCases β (fun _ ↦ 0)
  have hext_inj : Function.Injective extZ := by
    intro β₁ β₂ h
    ext i
    have hi := congrFun h (Fin.castAdd 1 i)
    simpa [extZ] using hi
  have hext_deg : ∀ β : Fin d → ℕ, multiIndexDeg (extZ β) = multiIndexDeg β := by
    intro β
    simp only [multiIndexDeg_def, Fin.sum_univ_add, extZ]
    simp
  have hsub : Finset.image extZ (multiIndexLeSet d k) ⊆ multiIndexLeSet (d + 1) k := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
    rw [mem_multiIndexLeSet, hext_deg]
    exact mem_multiIndexLeSet.mp hβ
  have hvanish : ∀ α ∈ multiIndexLeSet (d + 1) k,
      α ∉ Finset.image extZ (multiIndexLeSet d k) →
        c α * multiIndexMonomial (stateParamEquiv d 1 (u, 0)) α = 0 := by
    intro α hα hnot
    have hlast : α (Fin.natAdd d 0) ≠ 0 := by
      intro h0
      apply hnot
      refine Finset.mem_image.mpr ⟨fun i ↦ α (Fin.castAdd 1 i), ?_, ?_⟩
      · rw [mem_multiIndexLeSet]
        have hdeg_le : multiIndexDeg (fun i : Fin d ↦ α (Fin.castAdd 1 i)) =
            multiIndexDeg α := by
          simp only [multiIndexDeg_def, Fin.sum_univ_add, Fin.sum_univ_one]
          rw [h0, add_zero]
        rw [hdeg_le]
        exact mem_multiIndexLeSet.mp hα
      · ext idx
        induction idx using Fin.addCases with
        | left i => simp [extZ]
        | right j => fin_cases j; simp [extZ, h0]
    have hmon0 : multiIndexMonomial (stateParamEquiv d 1 (u, 0)) α = 0 := by
      rw [multiIndexMonomial_def, Fin.prod_univ_add, Fin.prod_univ_one]
      simp [stateParamEquiv_apply_natAdd, hlast]
    rw [hmon0, mul_zero]
  rw [← Finset.sum_subset hsub hvanish, Finset.sum_image (fun β₁ _ β₂ _ h ↦ hext_inj h)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  congr 1
  rw [multiIndexMonomial_def, multiIndexMonomial_def, Fin.prod_univ_add, Fin.prod_univ_one]
  simp [extZ, stateParamEquiv_apply_castAdd, stateParamEquiv_apply_natAdd]

private lemma mvTaylorPolyVec_smooth {d₁ d₂ k : ℕ}
    (G : TauCeti.CoordinateSpace d₁ → TauCeti.CoordinateSpace d₂)
    (z₀ : TauCeti.CoordinateSpace d₁) :
    ContDiff ℝ k (fun z : TauCeti.CoordinateSpace d₁ ↦ mvTaylorPolyVec k G z₀ (z - z₀)) := by
  have hcomp : ∀ j : Fin d₂, ContDiff ℝ k
      (fun z : TauCeti.CoordinateSpace d₁ ↦ mvTaylorPolyVec k G z₀ (z - z₀) j) := by
    intro j
    have heq : (fun z : TauCeti.CoordinateSpace d₁ ↦ mvTaylorPolyVec k G z₀ (z - z₀) j) =
        fun z ↦ ∑ α ∈ multiIndexLeSet d₁ k,
          mvTaylorCoeff α (fun y ↦ G y j) z₀ * multiIndexMonomial (z - z₀) α := by
      funext z
      simp only [mvTaylorPolyVec_apply, mvTaylorPoly_eq_sum_multiIndexLeSet]
    rw [heq]
    refine ContDiff.sum fun α _ ↦ ContDiff.mul contDiff_const ?_
    exact (contDiff_multiIndexMonomial α).comp (contDiff_id.sub contDiff_const)
  exact (contDiff_piLp (𝕜 := ℝ) (p := 2) (n := (k : WithTop ℕ∞))).mpr hcomp

private lemma exists_vec_lipschitz_nhds_of_contDiffAt {d₁ d₂ : ℕ}
    {H : TauCeti.CoordinateSpace d₁ → TauCeti.CoordinateSpace d₂}
    {y₀ : TauCeti.CoordinateSpace d₁} (hH : ContDiffAt ℝ 1 H y₀) :
    ∃ C > (0 : ℝ), ∀ᶠ y in 𝓝 y₀, ‖H y - H y₀‖ ≤ C * ‖y - y₀‖ := by
  obtain ⟨u, hu_open, hy₀_u, hHu⟩ := hH.contDiffOn' le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hu_open.mem_nhds hy₀_u)
  have hHu_ball : ContDiffOn ℝ 1 H (Metric.ball y₀ r) :=
    hHu.mono (Set.subset_inter (fun _ _ ↦ by simp) hr_sub)
  have hcont : ContinuousOn (fderiv ℝ H) (Metric.ball y₀ r) :=
    hHu_ball.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hhalf_pos : 0 < r / 2 := half_pos hr_pos
  have hc_ball : IsCompact (Metric.closedBall y₀ (r / 2)) :=
    isCompact_closedBall y₀ (r / 2)
  have hcb_sub : Metric.closedBall y₀ (r / 2) ⊆ Metric.ball y₀ r :=
    Metric.closedBall_subset_ball (half_lt_self hr_pos)
  obtain ⟨y_max, _, hy_max⟩ := hc_ball.exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hhalf_pos.le) ((hcont.mono hcb_sub).norm)
  let C : ℝ := ‖fderiv ℝ H y_max‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [Metric.ball_mem_nhds y₀ hhalf_pos] with y hy
  have hy_cb : y ∈ Metric.closedBall y₀ (r / 2) := (Metric.mem_ball.mp hy).le
  have hy₀_cb : y₀ ∈ Metric.closedBall y₀ (r / 2) := Metric.mem_closedBall_self hhalf_pos.le
  have hdiff : ∀ z ∈ Metric.closedBall y₀ (r / 2), DifferentiableAt ℝ H z := fun z hz ↦
    (hHu_ball.differentiableOn one_ne_zero z (hcb_sub hz)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hcb_sub hz))
  have hbound : ∀ z ∈ Metric.closedBall y₀ (r / 2), ‖fderiv ℝ H z‖ ≤ C := fun z hz ↦
    (hy_max hz).trans (le_add_of_nonneg_right zero_le_one)
  exact (convex_closedBall y₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    hy₀_cb hy_cb

/-- **Functoriality of multivariate Taylor jets under composition**:
for `C^k` maps `G : CoordinateSpace d₁ → CoordinateSpace d₂` at `z₀` and
`H : CoordinateSpace d₂ → ℝ` at `G z₀`, the degree-`≤ k` Taylor polynomial of `H ∘ (P_G)` around
`z₀` (where `P_G` is the degree-`≤ k` Taylor polynomial of `G`) equals
`mvTaylorPoly k (H ∘ G) z₀`. -/
theorem mvTaylorPoly_comp_eq {d₁ d₂ k : ℕ}
    {G : TauCeti.CoordinateSpace d₁ → TauCeti.CoordinateSpace d₂}
    {H : TauCeti.CoordinateSpace d₂ → ℝ} {z₀ : TauCeti.CoordinateSpace d₁}
    (hG : ContDiffAt ℝ k G z₀) (hH : ContDiffAt ℝ k H (G z₀)) :
    ∀ δz : TauCeti.CoordinateSpace d₁,
      mvTaylorPoly k (fun z ↦ H (mvTaylorPolyVec k G z₀ (z - z₀))) z₀ δz =
        mvTaylorPoly k (H ∘ G) z₀ δz := by
  let P_G : TauCeti.CoordinateSpace d₁ → TauCeti.CoordinateSpace d₂ :=
    fun z ↦ mvTaylorPolyVec k G z₀ (z - z₀)
  have hPG_smooth : ContDiff ℝ k P_G := mvTaylorPolyVec_smooth G z₀
  have hPG_at : P_G z₀ = G z₀ := by simp [P_G]
  have hH_PG : ContDiffAt ℝ k (H ∘ P_G) z₀ :=
    ContDiffWithinAt.comp_of_eq (s := univ) (t := univ) z₀ hH
      hPG_smooth.contDiffAt (mapsTo_univ _ _) hPG_at
  have hH_G : ContDiffAt ℝ k (H ∘ G) z₀ := hH.comp z₀ hG
  by_cases hk0 : k = 0
  · subst hk0
    intro δz
    simp
  have hk1 : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
  have hH1 : ContDiffAt ℝ 1 H (G z₀) := hH.of_le hk1
  have hG_diff : (fun δz : TauCeti.CoordinateSpace d₁ ↦ G (z₀ + δz) - P_G (z₀ + δz)) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
    simpa only [P_G, add_sub_cancel_left] using isLittleO_sub_mvTaylorPolyVec hG
  have hPG_cont : ContinuousAt P_G z₀ := hPG_smooth.continuous.continuousAt
  have hG_cont : ContinuousAt G z₀ := hG.continuousAt
  obtain ⟨u_H, hu_H_open, hy_H_mem, hHu⟩ := hH1.contDiffOn' le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hu_H_open.mem_nhds hy_H_mem)
  have hHu_ball : ContDiffOn ℝ 1 H (Metric.ball (G z₀) r) :=
    hHu.mono (Set.subset_inter (fun _ _ ↦ by simp) hr_sub)
  have hhalf_pos : 0 < r / 2 := half_pos hr_pos
  have hc_ball : IsCompact (Metric.closedBall (G z₀) (r / 2)) :=
    isCompact_closedBall (G z₀) (r / 2)
  have hcb_sub : Metric.closedBall (G z₀) (r / 2) ⊆ Metric.ball (G z₀) r :=
    Metric.closedBall_subset_ball (half_lt_self hr_pos)
  have hcont_fd : ContinuousOn (fderiv ℝ H) (Metric.ball (G z₀) r) :=
    hHu_ball.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  obtain ⟨y_max, _, hy_max⟩ := hc_ball.exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hhalf_pos.le) ((hcont_fd.mono hcb_sub).norm)
  let C : ℝ := ‖fderiv ℝ H y_max‖ + 1
  have hdiff_ball : ∀ z ∈ Metric.closedBall (G z₀) (r / 2), DifferentiableAt ℝ H z := fun z hz ↦
    (hHu_ball.differentiableOn one_ne_zero z (hcb_sub hz)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hcb_sub hz))
  have hbound_ball : ∀ z ∈ Metric.closedBall (G z₀) (r / 2), ‖fderiv ℝ H z‖ ≤ C := fun z hz ↦
    (hy_max hz).trans (le_add_of_nonneg_right zero_le_one)
  have hadd : Tendsto (fun δz : TauCeti.CoordinateSpace d₁ ↦ z₀ + δz) (𝓝 0) (𝓝 z₀) := by
    have h0 : z₀ + (0 : TauCeti.CoordinateSpace d₁) = z₀ := add_zero z₀
    have hadd' : Tendsto (fun δz : TauCeti.CoordinateSpace d₁ ↦ z₀ + δz)
        (𝓝 (0 : TauCeti.CoordinateSpace d₁)) (𝓝 (z₀ + 0)) :=
      (tendsto_const_nhds (x := z₀)).add tendsto_id
    rwa [h0] at hadd'
  have hG_ball : ∀ᶠ δz in 𝓝 (0 : TauCeti.CoordinateSpace d₁),
      G (z₀ + δz) ∈ Metric.closedBall (G z₀) (r / 2) := by
    have hlim : Tendsto (fun δz : TauCeti.CoordinateSpace d₁ ↦ G (z₀ + δz)) (𝓝 0) (𝓝 (G z₀)) :=
      hG_cont.tendsto.comp hadd
    exact hlim.eventually (Metric.closedBall_mem_nhds (G z₀) hhalf_pos)
  have hPG_ball : ∀ᶠ δz in 𝓝 (0 : TauCeti.CoordinateSpace d₁),
      P_G (z₀ + δz) ∈ Metric.closedBall (G z₀) (r / 2) := by
    have hlim : Tendsto (fun δz : TauCeti.CoordinateSpace d₁ ↦ P_G (z₀ + δz)) (𝓝 0) (𝓝 (G z₀)) := by
      have h1 : Tendsto (fun δz ↦ P_G (z₀ + δz)) (𝓝 0) (𝓝 (P_G z₀)) :=
        hPG_cont.tendsto.comp hadd
      simpa only [hPG_at] using h1
    exact hlim.eventually (Metric.closedBall_mem_nhds (G z₀) hhalf_pos)
  have hH_diff_o : (fun δz : TauCeti.CoordinateSpace d₁ ↦
      H (G (z₀ + δz)) - H (P_G (z₀ + δz))) =o[𝓝 0] fun δz ↦ ‖δz‖ ^ k := by
    have hBig : (fun δz : TauCeti.CoordinateSpace d₁ ↦
        H (G (z₀ + δz)) - H (P_G (z₀ + δz))) =O[𝓝 0]
        fun δz ↦ G (z₀ + δz) - P_G (z₀ + δz) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [hG_ball, hPG_ball] with δz hGδ hPGδ
      have hmv := (convex_closedBall (G z₀) (r / 2)).norm_image_sub_le_of_norm_fderiv_le
        hdiff_ball hbound_ball hPGδ hGδ
      simpa only [Real.norm_eq_abs] using hmv
    exact hBig.trans_isLittleO hG_diff
  have hlo_all : (fun δz : TauCeti.CoordinateSpace d₁ ↦
      (H ∘ G) (z₀ + δz) - mvTaylorPoly k (H ∘ P_G) z₀ δz) =o[𝓝 0] fun δz ↦ ‖δz‖ ^ k := by
    have h1 := hH_diff_o.add (isLittleO_sub_mvTaylorPoly hH_PG)
    have heq : (fun δz : TauCeti.CoordinateSpace d₁ ↦
        (H (G (z₀ + δz)) - H (P_G (z₀ + δz))) +
          ((H ∘ P_G) (z₀ + δz) - mvTaylorPoly k (H ∘ P_G) z₀ δz)) =
        fun δz ↦ (H ∘ G) (z₀ + δz) - mvTaylorPoly k (H ∘ P_G) z₀ δz := by
      funext δz
      simp [Function.comp_def]
    rwa [heq] at h1
  have hpoly : ∀ δz : TauCeti.CoordinateSpace d₁,
      mvTaylorPoly k (H ∘ P_G) z₀ δz =
        ∑ α ∈ multiIndexLeSet d₁ k,
          mvTaylorCoeff α (H ∘ P_G) z₀ * multiIndexMonomial δz α := fun δz ↦
    mvTaylorPoly_eq_sum_multiIndexLeSet k (H ∘ P_G) z₀ δz
  have hlo_sum : (fun δz : TauCeti.CoordinateSpace d₁ ↦
      (H ∘ G) (z₀ + δz) - ∑ α ∈ multiIndexLeSet d₁ k,
        mvTaylorCoeff α (H ∘ P_G) z₀ * multiIndexMonomial δz α) =o[𝓝 0] fun δz ↦ ‖δz‖ ^ k := by
    simpa only [hpoly] using hlo_all
  intro δz
  have heq := eq_mvTaylorPoly_of_isLittleO hH_G hlo_sum δz
  rw [← hpoly δz] at heq
  exact heq

/-- **Exact polynomial jet inversion**: if `H : CoordinateSpace d → CoordinateSpace d` admits a
`C^k` local inverse `H_inv` at `H z₀` (`H_inv (H z) = z` near `z₀` and `H (H_inv y) = y` near
`H z₀`), then any degree-`≤ k` polynomial `Q_j(δy) = ∑_{|α| ≤ k} c j α * δy^α` satisfying
`Q_j(H(z₀ + δz) - H(z₀)) - (z₀ + δz)_j = o(‖δz‖^k)` as `δz → 0` must coincide identically with
`mvTaylorPoly k (fun y ↦ H_inv y j) (H z₀)`. -/
theorem eq_mvTaylorPoly_inv_of_comp {d k : ℕ}
    {H : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
    {H_inv : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
    {z₀ : TauCeti.CoordinateSpace d}
    (hH_inv : ContDiffAt ℝ k H_inv (H z₀))
    (hleft : ∀ᶠ z in 𝓝 z₀, H_inv (H z) = z)
    (hright : ∀ᶠ y in 𝓝 (H z₀), H (H_inv y) = y)
    {c : Fin d → (Fin d → ℕ) → ℝ}
    (hcomp_inv : ∀ j : Fin d,
      (fun δz : TauCeti.CoordinateSpace d ↦
        (∑ α ∈ multiIndexLeSet d k,
          c j α * multiIndexMonomial (H (z₀ + δz) - H z₀) α) - (z₀ + δz) j) =o[𝓝 0]
        fun δz ↦ ‖δz‖ ^ k) :
    ∀ (j : Fin d) (δy : TauCeti.CoordinateSpace d),
      ∑ α ∈ multiIndexLeSet d k, c j α * multiIndexMonomial δy α =
        mvTaylorPoly k (fun y ↦ H_inv y j) (H z₀) δy := by
  intro j δy
  have hj : ContDiffAt ℝ k (fun y ↦ H_inv y j) (H z₀) :=
    (EuclideanSpace.proj j : TauCeti.CoordinateSpace d →L[ℝ] ℝ).contDiff.contDiffAt.comp
      (H z₀) hH_inv
  have hadd_y : Tendsto (fun δy : TauCeti.CoordinateSpace d ↦ H z₀ + δy) (𝓝 0) (𝓝 (H z₀)) := by
    have h0 : H z₀ + (0 : TauCeti.CoordinateSpace d) = H z₀ := add_zero (H z₀)
    have hadd' : Tendsto (fun δy : TauCeti.CoordinateSpace d ↦ H z₀ + δy)
        (𝓝 (0 : TauCeti.CoordinateSpace d)) (𝓝 (H z₀ + 0)) :=
      (tendsto_const_nhds (x := H z₀)).add tendsto_id
    rwa [h0] at hadd'
  have hH_inv_at : H_inv (H z₀) = z₀ := hleft.self_of_nhds
  let δzOf : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d :=
    fun δy ↦ H_inv (H z₀ + δy) - z₀
  have hδz_tend : Tendsto δzOf (𝓝 0) (𝓝 0) := by
    have hlim : Tendsto (fun δy ↦ H_inv (H z₀ + δy)) (𝓝 0) (𝓝 (H_inv (H z₀))) :=
      hH_inv.continuousAt.tendsto.comp hadd_y
    simpa [δzOf, hH_inv_at] using hlim.sub_const z₀
  have hev_eq : ∀ᶠ δy in 𝓝 (0 : TauCeti.CoordinateSpace d),
      H (z₀ + δzOf δy) - H z₀ = δy ∧ z₀ + δzOf δy = H_inv (H z₀ + δy) := by
    filter_upwards [hadd_y.eventually hright] with δy hy
    refine ⟨?_, by simp [δzOf]⟩
    have h1 : z₀ + δzOf δy = H_inv (H z₀ + δy) := by simp [δzOf]
    rw [h1, hy, add_sub_cancel_left]
  have hcomp_y : (fun δy : TauCeti.CoordinateSpace d ↦
      (∑ α ∈ multiIndexLeSet d k, c j α * multiIndexMonomial δy α) - H_inv (H z₀ + δy) j) =o[𝓝 0]
      fun δy ↦ ‖δzOf δy‖ ^ k := by
    have hsub := (hcomp_inv j).comp_tendsto hδz_tend
    refine hsub.congr' ?_ (by filter_upwards with _; rfl)
    filter_upwards [hev_eq] with δy ⟨hHy, hz_y⟩
    simp only [Function.comp_def]
    rw [hHy, hz_y]
  have hpow_O : (fun δy : TauCeti.CoordinateSpace d ↦ ‖δzOf δy‖ ^ k) =O[𝓝 0]
      fun δy ↦ ‖δy‖ ^ k := by
    by_cases hk0 : k = 0
    · subst hk0
      simp [Asymptotics.isBigO_refl]
    have hk1 : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
    obtain ⟨C, _, hLip⟩ := exists_vec_lipschitz_nhds_of_contDiffAt (hH_inv.of_le hk1)
    refine Asymptotics.IsBigO.of_bound (C ^ k) ?_
    filter_upwards [hadd_y.eventually hLip] with δy hδy
    have hle : ‖δzOf δy‖ ≤ C * ‖δy‖ := by
      simpa only [δzOf, hH_inv_at, add_sub_cancel_left] using hδy
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hle k
  have hlo : (fun δy : TauCeti.CoordinateSpace d ↦
      (fun y ↦ H_inv y j) (H z₀ + δy) -
        ∑ α ∈ multiIndexLeSet d k, c j α * multiIndexMonomial δy α) =o[𝓝 0]
      fun δy ↦ ‖δy‖ ^ k := by
    simpa only [neg_sub] using (hcomp_y.trans_isBigO hpow_O).neg_left
  exact eq_mvTaylorPoly_of_isLittleO hj hlo δy

/-- Canonical Euclidean isomorphism identifying `((CoordinateSpace n × CoordinateSpace p) × ℝ)`
with `CoordinateSpace ((n + p) + 1)`. -/
noncomputable def augCoordEquiv (n p : ℕ) :
    ((TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) ≃L[ℝ]
      TauCeti.CoordinateSpace ((n + p) + 1) :=
  (ContinuousLinearEquiv.prodCongr (stateParamEquiv n p)
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm).trans
    (stateParamEquiv (n + p) 1)

lemma augCoordEquiv_def (n p : ℕ) :
    augCoordEquiv n p =
      (ContinuousLinearEquiv.prodCongr (stateParamEquiv n p)
        (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm).trans
        (stateParamEquiv (n + p) 1) := by
  rw [augCoordEquiv]

@[simp, grind =]
lemma augCoordEquiv_apply_castAdd {n p : ℕ}
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ)
    (i : Fin (n + p)) :
    augCoordEquiv n p ((x, θ), t) (Fin.castAdd 1 i) = stateParamEquiv n p (x, θ) i := by
  rw [augCoordEquiv_def]
  change (stateParamEquiv (n + p) 1 (stateParamEquiv n p (x, θ), _)) (Fin.castAdd 1 i) = _
  rw [stateParamEquiv_apply_castAdd]

@[simp, grind =]
lemma augCoordEquiv_apply_natAdd {n p : ℕ}
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    augCoordEquiv n p ((x, θ), t) (Fin.natAdd (n + p) 0) = t := by
  rw [augCoordEquiv_def]
  change (stateParamEquiv (n + p) 1 (stateParamEquiv n p (x, θ), _)) (Fin.natAdd (n + p) 0) = _
  rw [stateParamEquiv_apply_natAdd]
  rfl

/-- At `t = 0`, `augCoordEquiv n p (q, 0)` agrees with `stateParamEquiv (n + p) 1` on
`(stateParamEquiv n p q, 0)`. -/
@[simp]
lemma augCoordEquiv_zero_eq_stateParamEquiv {n p : ℕ}
    (q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) :
    augCoordEquiv n p (q, 0) = stateParamEquiv (n + p) 1 (stateParamEquiv n p q, 0) := by
  rw [augCoordEquiv_def]
  change stateParamEquiv (n + p) 1
    (stateParamEquiv n p q, (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm 0) = _
  rw [map_zero]

/-- Augmented event-input map `(q, t) ↦ (q, e(Φ t q.1 q.2) q.2 t)` in
`CoordinateSpace ((n + p) + 1)` whose inverse at `δε = 0` recovers the trigger time `t*(q)`. -/
noncomputable def augmentedEventInputMap {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ) :
    TauCeti.CoordinateSpace ((n + p) + 1) → TauCeti.CoordinateSpace ((n + p) + 1) :=
  fun w ↦
    let q := ((augCoordEquiv n p).symm w).1
    let t := ((augCoordEquiv n p).symm w).2
    augCoordEquiv n p (q, eventCondition Φ e (q, t))

lemma augmentedEventInputMap_def {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (w : TauCeti.CoordinateSpace ((n + p) + 1)) :
    augmentedEventInputMap Φ e w =
      augCoordEquiv n p (((augCoordEquiv n p).symm w).1,
        eventCondition Φ e (((augCoordEquiv n p).symm w).1, ((augCoordEquiv n p).symm w).2)) := by
  rw [augmentedEventInputMap]

/-- Evaluation of `augmentedEventInputMap` on `augCoordEquiv n p (q, t)`. -/
@[simp, grind =]
lemma augmentedEventInputMap_apply {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) (t : ℝ) :
    augmentedEventInputMap Φ e (augCoordEquiv n p (q, t)) =
      augCoordEquiv n p (q, e (Φ t q.1 q.2) q.2 t) := by
  simp [augmentedEventInputMap_def]

/-- Under the nominal event condition `e (Φ t_nom x₀ θ) θ t_nom = 0`, `augmentedEventInputMap`
sends `augCoordEquiv n p ((x₀, θ), t_nom)` to `augCoordEquiv n p ((x₀, θ), 0)`. -/
lemma augmentedEventInputMap_nominal {n p : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    (hnom : e (Φ t_nom x₀ θ) θ t_nom = 0) :
    augmentedEventInputMap Φ e (augCoordEquiv n p ((x₀, θ), t_nom)) =
      augCoordEquiv n p ((x₀, θ), 0) := by
  rw [augmentedEventInputMap_apply, hnom]

/-- Smoothness (`ContDiffAt ℝ k`) of `augmentedEventInputMap` at the nominal augmented input
`augCoordEquiv n p ((x₀, θ), t_nom)`. -/
theorem contDiffAt_augmentedEventInputMap {n p : ℕ} {k : ℕ∞ω}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom)) :
    ContDiffAt ℝ k (augmentedEventInputMap Φ e) (augCoordEquiv n p ((x₀, θ), t_nom)) := by
  let A := augCoordEquiv n p
  let G : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ →
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ :=
    fun qt ↦ (qt.1, eventCondition Φ e qt)
  have heq : augmentedEventInputMap Φ e = fun w ↦ A (G (A.symm w)) := by
    funext w
    rw [augmentedEventInputMap_def]
  have hG : ContDiffAt ℝ k G ((x₀, θ), t_nom) := contDiffAt_fst.prodMk hc
  have hcomp := ContDiffWithinAt.comp_of_eq (s := univ) (t := univ) (A ((x₀, θ), t_nom))
    hG A.symm.contDiff.contDiffAt (mapsTo_univ _ _) (by simp [A])
  rw [heq]
  exact A.contDiff.contDiffAt.comp (A ((x₀, θ), t_nom)) hcomp

/-- Explicit linear differential isomorphism of `augmentedEventInputMap Φ e` at
`augCoordEquiv n p ((x₀, θ), t_nom)` induced by transversality `hi`. -/
noncomputable def augmentedEventInputEquiv {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ)
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible) :
    TauCeti.CoordinateSpace ((n + p) + 1) ≃L[ℝ] TauCeti.CoordinateSpace ((n + p) + 1) :=
  let qt₀ := ((x₀, θ), t_nom)
  let D := fderiv ℝ (eventCondition Φ e) qt₀
  let T := D ∘L ContinuousLinearMap.inr ℝ
    (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ
  let T_inv := T.inverse
  let L_fwd : ((TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) →L[ℝ]
      ((TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).prod D
  let L_bwd : ((TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) →L[ℝ]
      ((TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).prod
      (T_inv ∘L (ContinuousLinearMap.snd ℝ _ ℝ -
        (D ∘L ContinuousLinearMap.inl ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ ℝ)))
  let E_G := ContinuousLinearEquiv.equivOfInverse' L_fwd L_bwd
    (by
      apply ContinuousLinearMap.ext
      rintro ⟨δq, δε⟩
      apply Prod.ext
      · rfl
      · change D (δq, T_inv (δε - D (δq, 0))) = δε
        have hdecomp : (δq, T_inv (δε - D (δq, 0))) =
            (δq, 0) + ContinuousLinearMap.inr ℝ
              (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ
              (T_inv (δε - D (δq, 0))) := by
          ext <;> simp
        rw [hdecomp, map_add]
        change D (δq, 0) + T (T_inv (δε - D (δq, 0))) = δε
        rw [hi.self_apply_inverse, add_sub_cancel])
    (by
      apply ContinuousLinearMap.ext
      rintro ⟨δq, δt⟩
      apply Prod.ext
      · rfl
      · change T_inv (D (δq, δt) - D (δq, 0)) = δt
        rw [← map_sub]
        have hsub : (δq, δt) - (δq, (0 : ℝ)) =
            ContinuousLinearMap.inr ℝ
              (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ δt := by
          ext <;> simp
        rw [hsub]
        exact hi.inverse_apply_self δt)
  ((augCoordEquiv n p).symm.trans E_G).trans (augCoordEquiv n p)

/-- Fréchet derivative of `augmentedEventInputMap Φ e` at `augCoordEquiv n p ((x₀, θ), t_nom)`
equals `augmentedEventInputEquiv Φ e x₀ θ t_nom hi`. -/
theorem hasFDerivAt_augmentedEventInputMap {n p : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    (hd : DifferentiableAt ℝ (eventCondition Φ e) ((x₀, θ), t_nom))
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible) :
    HasFDerivAt (augmentedEventInputMap Φ e)
      (augmentedEventInputEquiv Φ e x₀ θ t_nom hi :
        TauCeti.CoordinateSpace ((n + p) + 1) →L[ℝ]
          TauCeti.CoordinateSpace ((n + p) + 1))
      (augCoordEquiv n p ((x₀, θ), t_nom)) := by
  let A := augCoordEquiv n p
  let qt₀ := ((x₀, θ), t_nom)
  let G : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ →
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ :=
    fun qt ↦ (qt.1, eventCondition Φ e qt)
  have hG0 : HasFDerivAt G ((ContinuousLinearMap.fst ℝ _ ℝ).prod
      (fderiv ℝ (eventCondition Φ e) qt₀)) qt₀ :=
    (hasFDerivAt_fst).prodMk hd.hasFDerivAt
  have hG : HasFDerivAt G ((ContinuousLinearMap.fst ℝ _ ℝ).prod
      (fderiv ℝ (eventCondition Φ e) qt₀)) (A.symm (A qt₀)) := by
    rw [A.symm_apply_apply qt₀]; exact hG0
  have heq_fn : augmentedEventInputMap Φ e = fun w ↦ A (G (A.symm w)) := by
    funext w
    rw [augmentedEventInputMap_def]
  have hcomp : HasFDerivAt (fun w ↦ A (G (A.symm w)))
      (A.toContinuousLinearMap ∘L ((ContinuousLinearMap.fst ℝ _ ℝ).prod
        (fderiv ℝ (eventCondition Φ e) qt₀)) ∘L A.symm.toContinuousLinearMap) (A qt₀) :=
    (A.toContinuousLinearMap.hasFDerivAt (x := G (A.symm (A qt₀)))).comp (A qt₀)
      (hG.comp (A qt₀) A.symm.hasFDerivAt)
  rw [heq_fn]
  refine hcomp.congr_fderiv ?_
  ext1 w
  rfl

/-- Exact polynomial jet composition for `eventMap`: substituting the degree-`≤ k` Taylor
polynomial `P^k_{t*}` of the event trigger time into the flow `Φ` and re-expanding to degree `≤ k`
around `(x₀, θ)` produces `eventMapTaylorPoly k (eventMap Φ t_star)`. -/
theorem augmented_jet_composition_eq_eventMapTaylorPoly {n p k : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    (hk : (k : ℕ∞ω) ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hΦ : ContDiffAt ℝ k
      (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
        Φ qt.2 qt.1.1 qt.1.2) ((x₀, θ), t_nom))
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible) :
    ∀ (δx₀ : TauCeti.CoordinateSpace n) (δθ : TauCeti.CoordinateSpace p) (j : Fin n),
      mvTaylorPoly k (fun z ↦
        let q := (stateParamEquiv n p).symm z
        let P_t := mvTaylorPoly k (fun w ↦
          eventTriggerTime Φ e x₀ θ t_nom hk hc hi ((stateParamEquiv n p).symm w))
          (stateParamEquiv n p (x₀, θ)) (z - stateParamEquiv n p (x₀, θ))
        Φ P_t q.1 q.2 j) (stateParamEquiv n p (x₀, θ)) (stateParamEquiv n p (δx₀, δθ)) =
      eventMapTaylorPoly k (eventMap Φ (eventTriggerTime Φ e x₀ θ t_nom hk hc hi))
        x₀ δx₀ θ δθ j := by
  intro δx₀ δθ j
  let t_star := eventTriggerTime Φ e x₀ θ t_nom hk hc hi
  let z₀ := stateParamEquiv n p (x₀, θ)
  let r1 : ℝ ≃L[ℝ] TauCeti.CoordinateSpace 1 :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  let G_t : TauCeti.CoordinateSpace (n + p) → TauCeti.CoordinateSpace ((n + p) + 1) :=
    fun z ↦ stateParamEquiv (n + p) 1 (z, r1 (t_star ((stateParamEquiv n p).symm z)))
  let H_Φ : TauCeti.CoordinateSpace ((n + p) + 1) → ℝ :=
    fun w ↦
      let p' := (stateParamEquiv (n + p) 1).symm w
      let q := (stateParamEquiv n p).symm p'.1
      Φ (r1.symm p'.2) q.1 q.2 j
  have ht_cd : ContDiffAt ℝ k t_star (x₀, θ) := by
    simpa only [t_star, eventTriggerTime_def] using hc.contDiffAt_implicitFunction hk hi
  have ht_z : ContDiffAt ℝ k (fun z ↦ t_star ((stateParamEquiv n p).symm z)) z₀ := by
    have hsym : ((stateParamEquiv n p).symm : _ →L[ℝ] _) z₀ = (x₀, θ) := by simp [z₀]
    exact ContDiffWithinAt.comp_of_eq (s := univ) (t := univ) z₀ ht_cd
      ((stateParamEquiv n p).symm : TauCeti.CoordinateSpace (n + p) →L[ℝ]
        TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p).contDiff.contDiffAt
      (mapsTo_univ _ _) hsym
  have hGt : ContDiffAt ℝ k G_t z₀ := by
    have hr1 : ContDiffAt ℝ k (fun z ↦ r1 (t_star ((stateParamEquiv n p).symm z))) z₀ :=
      (r1 : ℝ →L[ℝ] TauCeti.CoordinateSpace 1).contDiff.contDiffAt.comp z₀ ht_z
    have hpair : ContDiffAt ℝ k (fun z ↦ (z, r1 (t_star ((stateParamEquiv n p).symm z)))) z₀ :=
      contDiffAt_id.prodMk hr1
    exact ((stateParamEquiv (n + p) 1 :
      TauCeti.CoordinateSpace (n + p) × TauCeti.CoordinateSpace 1 →L[ℝ]
        TauCeti.CoordinateSpace ((n + p) + 1)).contDiff.contDiffAt).comp z₀ hpair
  have hH_cd : ContDiffAt ℝ k H_Φ (G_t z₀) := by
    let L_back : TauCeti.CoordinateSpace ((n + p) + 1) →L[ℝ]
        ((TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) :=
      (augCoordEquiv n p).symm
    have hL_eq : L_back (G_t z₀) = ((x₀, θ), t_nom) := by
      have htn : t_star (x₀, θ) = t_nom := by simp [t_star]
      have hG0 : G_t z₀ = augCoordEquiv n p ((x₀, θ), t_nom) := by
        simp [G_t, htn, augCoordEquiv_def, z₀, r1]
      rw [hG0]
      simp [L_back]
    have hproj : ContDiffAt ℝ k
        (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
          Φ qt.2 qt.1.1 qt.1.2 j) ((x₀, θ), t_nom) :=
      (EuclideanSpace.proj j : TauCeti.CoordinateSpace n →L[ℝ] ℝ).contDiff.contDiffAt.comp
        ((x₀, θ), t_nom) hΦ
    have hcomp := ContDiffWithinAt.comp_of_eq (s := univ) (t := univ) (G_t z₀) hproj
      L_back.contDiff.contDiffAt (mapsTo_univ _ _) hL_eq
    have heq_fn : H_Φ = (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
        Φ qt.2 qt.1.1 qt.1.2 j) ∘ L_back := by
      funext w
      simp [H_Φ, L_back, augCoordEquiv_def, r1]
    rwa [heq_fn]
  have hfun_comp := mvTaylorPoly_comp_eq hGt hH_cd (stateParamEquiv n p (δx₀, δθ))
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hk (by simp [hk0])
  have hLHS : (fun z ↦ H_Φ (mvTaylorPolyVec k G_t z₀ (z - z₀))) =
      fun z ↦
        let q := (stateParamEquiv n p).symm z
        let P_t := mvTaylorPoly k (fun w ↦
          t_star ((stateParamEquiv n p).symm w)) z₀ (z - z₀)
        Φ P_t q.1 q.2 j := by
    funext z
    have hG_at : ∀ (w : TauCeti.CoordinateSpace (n + p)),
        (stateParamEquiv (n + p) 1).symm (mvTaylorPolyVec k G_t z₀ w) =
          (WithLp.toLp 2 (fun i : Fin (n + p) ↦
              mvTaylorPoly k (fun y ↦ G_t y (Fin.castAdd 1 i)) z₀ w),
            WithLp.toLp 2 (fun _ : Fin 1 ↦
              mvTaylorPoly k (fun y ↦ G_t y (Fin.natAdd (n + p) 0)) z₀ w)) := by
      intro w
      refine (stateParamEquiv (n + p) 1).symm_apply_eq.mpr ?_
      ext idx
      induction idx using Fin.addCases with
      | left i => simp
      | right j' => fin_cases j'; simp
    have hpoly_id : ∀ (i : Fin (n + p)),
        mvTaylorPoly k (fun y : TauCeti.CoordinateSpace (n + p) ↦ G_t y (Fin.castAdd 1 i))
          z₀ (z - z₀) = z i := by
      intro i
      have hGi : (fun y : TauCeti.CoordinateSpace (n + p) ↦ G_t y (Fin.castAdd 1 i)) =
          fun y ↦ y i := by
        funext y; simp [G_t, stateParamEquiv_apply_castAdd]
      rw [hGi]
      have hcoord : ContDiffAt ℝ k (fun y : TauCeti.CoordinateSpace (n + p) ↦ y i) z₀ :=
        (EuclideanSpace.proj i : TauCeti.CoordinateSpace (n + p) →L[ℝ] ℝ).contDiff.contDiffAt
      have hsub : (fun δy : TauCeti.CoordinateSpace (n + p) ↦
          (z₀ + δy) i - (z₀ i + δy i)) = 0 := by
        funext δy; simp
      have hlo : (fun δy : TauCeti.CoordinateSpace (n + p) ↦
          (z₀ + δy) i - (z₀ i + δy i)) =o[𝓝 0] fun δy ↦ ‖δy‖ ^ k := by
        rw [hsub]; exact Asymptotics.isLittleO_zero _ _
      let c : (Fin (n + p) → ℕ) → ℝ := fun α ↦
        if α = 0 then z₀ i else if α = Pi.single i 1 then 1 else 0
      have hsum_eq : ∀ δy : TauCeti.CoordinateSpace (n + p),
          ∑ α ∈ multiIndexLeSet (n + p) k, c α * multiIndexMonomial δy α = z₀ i + δy i := by
        intro δy
        have h0_mem : (0 : Fin (n + p) → ℕ) ∈ multiIndexLeSet (n + p) k :=
          mem_multiIndexLeSet.mpr (by simp)
        have h1_mem : Pi.single i 1 ∈ multiIndexLeSet (n + p) k := by
          rw [mem_multiIndexLeSet, multiIndexDeg_def]
          simpa using hk_pos
        have h0_ne_1 : (0 : Fin (n + p) → ℕ) ≠ Pi.single i 1 := by
          intro heq
          have := congrFun heq i
          simp at this
        have heval : ∀ α ∈ multiIndexLeSet (n + p) k,
            α ∉ ({(0 : Fin (n + p) → ℕ), Pi.single i 1} : Finset _) →
              c α * multiIndexMonomial δy α = 0 := by
          intro α _ hα
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
          simp [c, hα.1, hα.2]
        rw [← Finset.sum_subset (Finset.insert_subset_iff.mpr ⟨h0_mem,
            Finset.singleton_subset_iff.mpr h1_mem⟩) heval,
          Finset.sum_pair h0_ne_1]
        have hprod1 : ∏ x : Fin (n + p), δy x ^ (Pi.single i (1 : ℕ) x) = δy i := by
          rw [Finset.prod_eq_single i]
          · simp
          · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
          · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
        simp [c, h0_ne_1.symm, multiIndexMonomial_def, hprod1]
      have hlo' : (fun δy : TauCeti.CoordinateSpace (n + p) ↦
          (z₀ + δy) i - ∑ α ∈ multiIndexLeSet (n + p) k, c α * multiIndexMonomial δy α) =o[𝓝 0]
          fun δy ↦ ‖δy‖ ^ k := by
        simpa only [hsum_eq] using hlo
      rw [← eq_mvTaylorPoly_of_isLittleO hcoord hlo' (z - z₀), hsum_eq]
      simp
    have hpoly_t :
        mvTaylorPoly k (fun y : TauCeti.CoordinateSpace (n + p) ↦
          G_t y (Fin.natAdd (n + p) 0)) z₀ (z - z₀) =
          mvTaylorPoly k (fun w ↦ t_star ((stateParamEquiv n p).symm w)) z₀ (z - z₀) := by
      congr 1
      funext y
      simp [G_t, stateParamEquiv_apply_natAdd, r1]
    simp only [H_Φ, hG_at]
    have hq_id : WithLp.toLp 2 (fun i : Fin (n + p) ↦
        mvTaylorPoly k (fun y ↦ G_t y (Fin.castAdd 1 i)) z₀ (z - z₀)) = z := by
      ext i; exact hpoly_id i
    have hr_id : r1.symm (WithLp.toLp 2 (fun _ : Fin 1 ↦
        mvTaylorPoly k (fun y ↦ G_t y (Fin.natAdd (n + p) 0)) z₀ (z - z₀))) =
        mvTaylorPoly k (fun w ↦ t_star ((stateParamEquiv n p).symm w)) z₀ (z - z₀) := by
      simp [r1, hpoly_t]
    rw [hq_id, hr_id]
  have hRHS : (H_Φ ∘ G_t) = fun z ↦
      eventMap Φ t_star ((stateParamEquiv n p).symm z) j := by
    funext z
    simp [H_Φ, G_t, eventMap_def, r1]
  rw [hLHS, hRHS] at hfun_comp
  simpa only [eventMapTaylorPoly_def, z₀] using hfun_comp

/-- Substituting any degree-`≤ k` polynomial `P_t` approximating `eventTriggerTime` up to
`o(‖δq‖^k)` into the flow `Φ` re-expands at degree `≤ k` to `eventMapTaylorPoly`. -/
theorem eventMapTaylorPoly_eq_subst_of_isLittleO {n p k : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    (hk : (k : ℕ∞ω) ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hΦ : ContDiffAt ℝ k
      (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
        Φ qt.2 qt.1.1 qt.1.2) ((x₀, θ), t_nom))
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible)
    {c_t : (Fin (n + p) → ℕ) → ℝ}
    (hc_t_inv :
      (fun δq : TauCeti.CoordinateSpace (n + p) ↦
        let q := (stateParamEquiv n p).symm (stateParamEquiv n p (x₀, θ) + δq)
        let t_star := eventTriggerTime Φ e x₀ θ t_nom hk hc hi
        truncateMultiIndexPoly k c_t δq - t_star q) =o[𝓝 0]
        fun δq ↦ ‖δq‖ ^ k) :
    ∀ (δx₀ : TauCeti.CoordinateSpace n) (δθ : TauCeti.CoordinateSpace p) (j : Fin n),
      mvTaylorPoly k (fun z ↦
        let q := (stateParamEquiv n p).symm z
        let P_t := truncateMultiIndexPoly k c_t (z - stateParamEquiv n p (x₀, θ))
        Φ P_t q.1 q.2 j) (stateParamEquiv n p (x₀, θ)) (stateParamEquiv n p (δx₀, δθ)) =
      eventMapTaylorPoly k (eventMap Φ (eventTriggerTime Φ e x₀ θ t_nom hk hc hi))
        x₀ δx₀ θ δθ j := by
  intro δx₀ δθ j
  let t_star := eventTriggerTime Φ e x₀ θ t_nom hk hc hi
  let z₀ := stateParamEquiv n p (x₀, θ)
  have ht_cd : ContDiffAt ℝ k (fun w ↦ t_star ((stateParamEquiv n p).symm w)) z₀ := by
    have hcd : ContDiffAt ℝ k t_star (x₀, θ) := by
      simpa only [t_star, eventTriggerTime_def] using hc.contDiffAt_implicitFunction hk hi
    have hsym : ((stateParamEquiv n p).symm : _ →L[ℝ] _) z₀ = (x₀, θ) := by simp [z₀]
    exact ContDiffWithinAt.comp_of_eq (s := univ) (t := univ) z₀ hcd
      ((stateParamEquiv n p).symm : TauCeti.CoordinateSpace (n + p) →L[ℝ]
        TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p).contDiff.contDiffAt
      (mapsTo_univ _ _) hsym
  have hlo_t : (fun δq : TauCeti.CoordinateSpace (n + p) ↦
      t_star ((stateParamEquiv n p).symm (z₀ + δq)) -
        ∑ α ∈ multiIndexLeSet (n + p) k, c_t α * multiIndexMonomial δq α) =o[𝓝 0]
      fun δq ↦ ‖δq‖ ^ k := by
    simpa only [truncateMultiIndexPoly_def, neg_sub] using hc_t_inv.neg_left
  have hPt_eq : ∀ w,
      truncateMultiIndexPoly k c_t (w - z₀) =
        mvTaylorPoly k (fun w' ↦ t_star ((stateParamEquiv n p).symm w')) z₀ (w - z₀) :=
    fun w ↦ by
      rw [truncateMultiIndexPoly_def]
      exact eq_mvTaylorPoly_of_isLittleO ht_cd hlo_t (w - z₀)
  have hfn_eq : (fun z ↦
      let q := (stateParamEquiv n p).symm z
      let P_t := truncateMultiIndexPoly k c_t (z - z₀)
      Φ P_t q.1 q.2 j) =
      fun z ↦
        let q := (stateParamEquiv n p).symm z
        let P_t := mvTaylorPoly k (fun w ↦ t_star ((stateParamEquiv n p).symm w)) z₀ (z - z₀)
        Φ P_t q.1 q.2 j := by
    funext z
    simp only [hPt_eq z]
  rw [hfn_eq]
  exact augmented_jet_composition_eq_eventMapTaylorPoly hk hc hΦ hi δx₀ δθ j

/-- **Truncated augmented jet inversion coincides with `eventMapTaylorPoly`**:
given coefficients `c_aug` for the degree-`≤ k` polynomial inverse of
`H := augmentedEventInputMap Φ e` around `w₀ := augCoordEquiv n p ((x₀, θ), t_nom)`
centered at `y₀ := augCoordEquiv n p ((x₀, θ), 0)` (assuming nominal event intersection
`hnom : e (Φ t_nom x₀ θ) θ t_nom = 0`), forcing the final event variation `δε_f = 0` via
`P_t z := truncateMultiIndexPoly k (c_aug (Fin.natAdd (n + p) 0))` applied to
`(stateParamEquiv (n + p) 1 (z - z₀, 0))` recovers `t*` at order `k`, so both substituting
`P_t` into `Φ` and substituting `(q, P_t)` into the degree-`k` flow Taylor polynomial `P^k_{x_f}`
around `w₀` re-expand to `eventMapTaylorPoly k (eventMap Φ t_star)`. -/
theorem augmented_jet_inversion_eq_eventMapTaylorPoly {n p k : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    (hk : (k : ℕ∞ω) ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hΦ : ContDiffAt ℝ k
      (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
        Φ qt.2 qt.1.1 qt.1.2) ((x₀, θ), t_nom))
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible)
    (hnom : e (Φ t_nom x₀ θ) θ t_nom = 0)
    {c_aug : Fin ((n + p) + 1) → (Fin ((n + p) + 1) → ℕ) → ℝ}
    (hc_aug_inv : ∀ j : Fin ((n + p) + 1),
      (fun δw : TauCeti.CoordinateSpace ((n + p) + 1) ↦
        truncateMultiIndexPoly k (c_aug j)
          (augmentedEventInputMap Φ e (augCoordEquiv n p ((x₀, θ), t_nom) + δw) -
            augCoordEquiv n p ((x₀, θ), 0)) -
          (augCoordEquiv n p ((x₀, θ), t_nom) + δw) j) =o[𝓝 0]
        fun δw ↦ ‖δw‖ ^ k) :
    ∀ (δx₀ : TauCeti.CoordinateSpace n) (δθ : TauCeti.CoordinateSpace p) (j : Fin n),
      let z₀ := stateParamEquiv n p (x₀, θ)
      let w₀ := augCoordEquiv n p ((x₀, θ), t_nom)
      let P_t : TauCeti.CoordinateSpace (n + p) → ℝ := fun z ↦
        truncateMultiIndexPoly k (c_aug (Fin.natAdd (n + p) 0))
          (stateParamEquiv (n + p) 1 (z - z₀, 0))
      let F := eventMap Φ (eventTriggerTime Φ e x₀ θ t_nom hk hc hi)
      mvTaylorPoly k (fun z ↦
          let q := (stateParamEquiv n p).symm z
          Φ (P_t z) q.1 q.2 j) z₀ (stateParamEquiv n p (δx₀, δθ)) =
        eventMapTaylorPoly k F x₀ δx₀ θ δθ j ∧
      mvTaylorPoly k (fun z ↦
          let q := (stateParamEquiv n p).symm z
          mvTaylorPolyVec k (fun w ↦
            let qt := (augCoordEquiv n p).symm w
            Φ qt.2 qt.1.1 qt.1.2) w₀ (augCoordEquiv n p (q, P_t z) - w₀) j)
        z₀ (stateParamEquiv n p (δx₀, δθ)) =
        eventMapTaylorPoly k F x₀ δx₀ θ δθ j := by
  intro δx₀ δθ j
  dsimp only
  let z₀ := stateParamEquiv n p (x₀, θ)
  let w₀ := augCoordEquiv n p ((x₀, θ), t_nom)
  let y₀ := augCoordEquiv n p ((x₀, θ), 0)
  let H := augmentedEventInputMap Φ e
  let t_star := eventTriggerTime Φ e x₀ θ t_nom hk hc hi
  let c_sub : (Fin (n + p) → ℕ) → ℝ :=
    fun β ↦ c_aug (Fin.natAdd (n + p) 0) (Fin.addCases β (fun _ ↦ 0))
  let P_t : TauCeti.CoordinateSpace (n + p) → ℝ := fun z ↦
    truncateMultiIndexPoly k (c_aug (Fin.natAdd (n + p) 0))
      (stateParamEquiv (n + p) 1 (z - z₀, 0))
  have hHw₀ : H w₀ = y₀ := augmentedEventInputMap_nominal hnom
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hk (by simp [hk0])
  have hc1 : ContDiffAt ℝ 1 (eventCondition Φ e) ((x₀, θ), t_nom) :=
    hc.of_le (by exact_mod_cast hk_pos)
  have hH_cd : ContDiffAt ℝ k H w₀ := contDiffAt_augmentedEventInputMap hc
  have hH_fd : HasFDerivAt H (augmentedEventInputEquiv Φ e x₀ θ t_nom hi : _ →L[ℝ] _) w₀ :=
    hasFDerivAt_augmentedEventInputMap (hc1.differentiableAt one_ne_zero) hi
  let hstrict := hH_cd.hasStrictFDerivAt hH_fd hk
  let H_inv := hH_cd.localInverse hH_fd hk
  have hH_inv_cd : ContDiffAt ℝ k H_inv (H w₀) := hH_cd.to_localInverse hH_fd hk
  have hleft : ∀ᶠ w in 𝓝 w₀, H_inv (H w) = w := hstrict.eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 (H w₀), H (H_inv y) = y := hstrict.eventually_right_inverse
  have hinv_poly : ∀ (idx : Fin ((n + p) + 1))
      (δy : TauCeti.CoordinateSpace ((n + p) + 1)),
      truncateMultiIndexPoly k (c_aug idx) δy =
        mvTaylorPoly k (fun y ↦ H_inv y idx) (H w₀) δy := by
    intro idx δy
    rw [truncateMultiIndexPoly_def]
    refine eq_mvTaylorPoly_inv_of_comp hH_inv_cd hleft hright (fun l ↦ ?_) idx δy
    simpa only [hHw₀, truncateMultiIndexPoly_def] using hc_aug_inv l
  let L_embed : TauCeti.CoordinateSpace (n + p) →L[ℝ]
      TauCeti.CoordinateSpace ((n + p) + 1) :=
    (stateParamEquiv (n + p) 1).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have hPt_embed : ∀ δz : TauCeti.CoordinateSpace (n + p),
      P_t (z₀ + δz) =
        mvTaylorPoly k (fun y ↦ H_inv y (Fin.natAdd (n + p) 0)) y₀ (L_embed δz) := by
    intro δz
    have hL : L_embed δz = stateParamEquiv (n + p) 1 (δz, 0) := rfl
    have h := hinv_poly (Fin.natAdd (n + p) 0) (L_embed δz)
    simpa only [P_t, add_sub_cancel_left, hHw₀, hL] using h
  have hH_inv_t_cd : ContDiffAt ℝ k (fun y ↦ H_inv y (Fin.natAdd (n + p) 0)) y₀ := by
    rw [← hHw₀]
    exact (EuclideanSpace.proj (Fin.natAdd (n + p) 0) :
      TauCeti.CoordinateSpace ((n + p) + 1) →L[ℝ] ℝ).contDiff.contDiffAt.comp (H w₀) hH_inv_cd
  have hL_tend : Tendsto (L_embed : TauCeti.CoordinateSpace (n + p) →
      TauCeti.CoordinateSpace ((n + p) + 1)) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (L_embed.continuous.continuousAt (x := 0)).tendsto
  have hL_pow : (fun δz : TauCeti.CoordinateSpace (n + p) ↦ ‖L_embed δz‖ ^ k) =O[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
    refine Asymptotics.IsBigO.of_bound (‖L_embed‖ ^ k) ?_
    filter_upwards with δz
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L_embed.le_opNorm δz) k
  have hlo_Hinv : (fun δz : TauCeti.CoordinateSpace (n + p) ↦
      H_inv (y₀ + L_embed δz) (Fin.natAdd (n + p) 0) - P_t (z₀ + δz)) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
    have h1 := ((isLittleO_sub_mvTaylorPoly hH_inv_t_cd).comp_tendsto hL_tend).trans_isBigO hL_pow
    refine h1.congr' (by filter_upwards with δz; simp [hPt_embed])
      (by filter_upwards with _; rfl)
  have hev_Hinv_eq : ∀ᶠ δz in 𝓝 (0 : TauCeti.CoordinateSpace (n + p)),
      H_inv (y₀ + L_embed δz) (Fin.natAdd (n + p) 0) =
        t_star ((stateParamEquiv n p).symm (z₀ + δz)) := by
    have hy_tend : Tendsto (fun δz : TauCeti.CoordinateSpace (n + p) ↦ y₀ + L_embed δz)
        (𝓝 0) (𝓝 (H w₀)) := by
      have h0 : y₀ + (0 : TauCeti.CoordinateSpace ((n + p) + 1)) = H w₀ := by rw [add_zero, hHw₀]
      simpa only [h0] using (tendsto_const_nhds (x := y₀)).add hL_tend
    have hinv_at : H_inv (H w₀) = w₀ := hleft.self_of_nhds
    have hHinv_tend : Tendsto (fun δz : TauCeti.CoordinateSpace (n + p) ↦
        (augCoordEquiv n p).symm (H_inv (y₀ + L_embed δz))) (𝓝 0) (𝓝 ((x₀, θ), t_nom)) := by
      have h1 : Tendsto (fun δz ↦ H_inv (y₀ + L_embed δz)) (𝓝 0) (𝓝 w₀) := by
        have hcont : ContinuousAt H_inv (H w₀) := hH_inv_cd.continuousAt
        simpa only [Function.comp_def, hinv_at] using hcont.tendsto.comp hy_tend
      have h2 := (augCoordEquiv n p).symm.continuous.continuousAt.tendsto.comp h1
      simpa only [Function.comp_def, w₀, ContinuousLinearEquiv.symm_apply_apply] using h2
    filter_upwards [hy_tend.eventually hright,
      hHinv_tend.eventually (eventually_eq_eventTriggerTime_iff hk hc hi hnom)] with
      δz hy_right htrig
    have hy_eq : y₀ + L_embed δz =
        augCoordEquiv n p ((stateParamEquiv n p).symm (z₀ + δz), 0) := by
      dsimp only [y₀]
      rw [augCoordEquiv_zero_eq_stateParamEquiv, augCoordEquiv_zero_eq_stateParamEquiv,
        ContinuousLinearEquiv.apply_symm_apply]
      change stateParamEquiv (n + p) 1 (z₀, 0) + stateParamEquiv (n + p) 1 (δz, 0) =
        stateParamEquiv (n + p) 1 (z₀ + δz, 0)
      rw [← map_add, Prod.mk_add_mk, add_zero]
    rw [hy_eq] at hy_right
    let q := (stateParamEquiv n p).symm (z₀ + δz)
    let qt' := (augCoordEquiv n p).symm (H_inv (augCoordEquiv n p (q, 0)))
    have hH_qt' : H (H_inv (augCoordEquiv n p (q, 0))) =
        augCoordEquiv n p (qt'.1, e (Φ qt'.2 qt'.1.1 qt'.1.2) qt'.1.2 qt'.2) := by
      have hA : H_inv (augCoordEquiv n p (q, 0)) = augCoordEquiv n p (qt'.1, qt'.2) := by
        simp [qt']
      dsimp only [H]
      rw [hA, augmentedEventInputMap_apply]
    have hpair : (qt'.1, e (Φ qt'.2 qt'.1.1 qt'.1.2) qt'.1.2 qt'.2) = (q, 0) :=
      (augCoordEquiv n p).injective (hH_qt'.symm.trans hy_right)
    have hq' : qt'.1 = q := (Prod.ext_iff.mp hpair).1
    have he0 : e (Φ qt'.2 q.1 q.2) q.2 qt'.2 = 0 := by
      have he0' := (Prod.ext_iff.mp hpair).2
      simpa only [hq'] using he0'
    have htrig' : e (Φ qt'.2 qt'.1.1 qt'.1.2) qt'.1.2 qt'.2 = 0 ↔
        qt'.2 = t_star qt'.1 := by
      dsimp only [qt', q, t_star]
      simpa only [← hy_eq] using htrig
    rw [hq'] at htrig'
    have ht_eq : qt'.2 = t_star q := htrig'.mp he0
    have hnat : H_inv (augCoordEquiv n p (q, 0)) (Fin.natAdd (n + p) 0) = qt'.2 := by
      have hA : H_inv (augCoordEquiv n p (q, 0)) = augCoordEquiv n p (qt'.1, qt'.2) := by
        simp [qt']
      rw [hA, augCoordEquiv_apply_natAdd]
    rw [hy_eq, hnat, ht_eq]
  have hlo_t_sub : (fun δz : TauCeti.CoordinateSpace (n + p) ↦
      truncateMultiIndexPoly k c_sub δz - t_star ((stateParamEquiv n p).symm (z₀ + δz))) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
    have h1 : (fun δz : TauCeti.CoordinateSpace (n + p) ↦
        t_star ((stateParamEquiv n p).symm (z₀ + δz)) - P_t (z₀ + δz)) =o[𝓝 0]
        fun δz ↦ ‖δz‖ ^ k :=
      hlo_Hinv.congr' (by filter_upwards [hev_Hinv_eq] with δz h; rw [h])
        (by filter_upwards with _; rfl)
    refine h1.neg_left.congr' ?_ (by filter_upwards with _; rfl)
    filter_upwards with δz
    have hsub_poly : P_t (z₀ + δz) = truncateMultiIndexPoly k c_sub δz := by
      simpa only [P_t, add_sub_cancel_left] using
        truncateMultiIndexPoly_stateParamEquiv_zero (c := c_aug (Fin.natAdd (n + p) 0)) (k := k) δz
    rw [neg_sub, hsub_poly]
  have hpart1 : mvTaylorPoly k (fun z ↦
      let q := (stateParamEquiv n p).symm z
      Φ (P_t z) q.1 q.2 j) z₀ (stateParamEquiv n p (δx₀, δθ)) =
      eventMapTaylorPoly k (eventMap Φ t_star) x₀ δx₀ θ δθ j := by
    have heq_fn : (fun z ↦ let q := (stateParamEquiv n p).symm z; Φ (P_t z) q.1 q.2 j) =
        fun z ↦
          let q := (stateParamEquiv n p).symm z
          let Pt := truncateMultiIndexPoly k c_sub (z - z₀)
          Φ Pt q.1 q.2 j := by
      funext z
      have hsub_poly : P_t z = truncateMultiIndexPoly k c_sub (z - z₀) := by
        simpa only [P_t] using
          truncateMultiIndexPoly_stateParamEquiv_zero (c := c_aug (Fin.natAdd (n + p) 0)) (k := k)
            (z - z₀)
      simp only [hsub_poly]
    rw [heq_fn]
    exact eventMapTaylorPoly_eq_subst_of_isLittleO hk hc hΦ hi hlo_t_sub δx₀ δθ j
  refine ⟨hpart1, ?_⟩
  have hPt_at_z₀ : P_t z₀ = t_nom := by
    have hcd_t : ContDiffAt ℝ k (fun w ↦ t_star ((stateParamEquiv n p).symm w)) z₀ := by
      have hcd : ContDiffAt ℝ k t_star (x₀, θ) := by
        simpa only [t_star, eventTriggerTime_def] using hc.contDiffAt_implicitFunction hk hi
      have hsym : ((stateParamEquiv n p).symm : _ →L[ℝ] _) z₀ = (x₀, θ) := by simp [z₀]
      exact ContDiffWithinAt.comp_of_eq (s := univ) (t := univ) z₀ hcd
        ((stateParamEquiv n p).symm : TauCeti.CoordinateSpace (n + p) →L[ℝ]
          TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p).contDiff.contDiffAt
        (mapsTo_univ _ _) hsym
    have hPt_0 : truncateMultiIndexPoly k c_sub (0 : TauCeti.CoordinateSpace (n + p)) =
        mvTaylorPoly k (fun w ↦ t_star ((stateParamEquiv n p).symm w)) z₀ 0 := by
      rw [truncateMultiIndexPoly_def]
      exact eq_mvTaylorPoly_of_isLittleO hcd_t (by
        simpa only [truncateMultiIndexPoly_def, neg_sub] using hlo_t_sub.neg_left) 0
    have hPt_eq0 : P_t z₀ = truncateMultiIndexPoly k c_sub 0 := by
      simpa only [P_t, sub_self] using
        truncateMultiIndexPoly_stateParamEquiv_zero (c := c_aug (Fin.natAdd (n + p) 0)) (k := k) 0
    rw [hPt_eq0, hPt_0, mvTaylorPoly_at_zero]
    simp [t_star, z₀]
  let F_aug : TauCeti.CoordinateSpace ((n + p) + 1) → ℝ := fun w ↦
    let qt := (augCoordEquiv n p).symm w
    Φ qt.2 qt.1.1 qt.1.2 j
  let G_poly : TauCeti.CoordinateSpace (n + p) → TauCeti.CoordinateSpace ((n + p) + 1) :=
    fun z ↦ augCoordEquiv n p ((stateParamEquiv n p).symm z, P_t z)
  let P_xf : TauCeti.CoordinateSpace (n + p) → ℝ :=
    fun z ↦ mvTaylorPoly k F_aug w₀ (G_poly z - w₀)
  have hF_aug_cd : ContDiffAt ℝ k F_aug w₀ := by
    have hproj : ContDiffAt ℝ k
        (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
          Φ qt.2 qt.1.1 qt.1.2 j) ((x₀, θ), t_nom) :=
      (EuclideanSpace.proj j : TauCeti.CoordinateSpace n →L[ℝ] ℝ).contDiff.contDiffAt.comp
        ((x₀, θ), t_nom) hΦ
    have heq_F : F_aug = (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
        Φ qt.2 qt.1.1 qt.1.2 j) ∘ (augCoordEquiv n p).symm := rfl
    rw [heq_F]
    exact ContDiffWithinAt.comp_of_eq (s := univ) (t := univ) w₀ hproj
      (augCoordEquiv n p).symm.contDiff.contDiffAt (mapsTo_univ _ _) (by simp [w₀])
  have hPt_smooth : ContDiff ℝ ⊤ P_t := by
    have heq_P : P_t = fun z ↦ ∑ α ∈ multiIndexLeSet ((n + p) + 1) k,
        c_aug (Fin.natAdd (n + p) 0) α *
          multiIndexMonomial (L_embed (z - z₀)) α := by
      funext z
      rw [show P_t z = truncateMultiIndexPoly k (c_aug (Fin.natAdd (n + p) 0)) (L_embed (z - z₀))
        from rfl, truncateMultiIndexPoly_def]
    rw [heq_P]
    refine ContDiff.sum fun α _ ↦ ContDiff.mul contDiff_const ?_
    exact (contDiff_multiIndexMonomial α).comp
      (L_embed.contDiff.comp (contDiff_id.sub contDiff_const))
  have hG_poly_smooth : ContDiff ℝ ⊤ G_poly :=
    (augCoordEquiv n p).contDiff.comp
      (((stateParamEquiv n p).symm.contDiff).prodMk hPt_smooth)
  have hG_poly_z₀ : G_poly z₀ = w₀ := by
    simp [G_poly, z₀, hPt_at_z₀, w₀]
  have hadd : Tendsto (fun δz : TauCeti.CoordinateSpace (n + p) ↦ z₀ + δz) (𝓝 0) (𝓝 z₀) := by
    simpa only [add_zero] using ((continuous_const_add z₀).continuousAt (x := 0)).tendsto
  have hG_tend : Tendsto (fun δz : TauCeti.CoordinateSpace (n + p) ↦ G_poly (z₀ + δz) - w₀)
      (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt G_poly z₀ := hG_poly_smooth.continuous.continuousAt
    simpa [hG_poly_z₀] using (hcont.tendsto.comp hadd).sub_const w₀
  have hG_pow_O : (fun δz : TauCeti.CoordinateSpace (n + p) ↦ ‖G_poly (z₀ + δz) - w₀‖ ^ k) =O[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
    obtain ⟨C, hC_pos, hLip⟩ :=
      exists_vec_lipschitz_nhds_of_contDiffAt (hG_poly_smooth.contDiffAt.of_le le_top)
    refine Asymptotics.IsBigO.of_bound (C ^ k) ?_
    filter_upwards [hadd.eventually hLip] with δz hδz
    have hle : ‖G_poly (z₀ + δz) - w₀‖ ≤ C * ‖δz‖ := by
      simpa only [hG_poly_z₀, add_sub_cancel_left] using hδz
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hle k
  have hlo_F_Pxf : (fun δz : TauCeti.CoordinateSpace (n + p) ↦
      F_aug (G_poly (z₀ + δz)) - P_xf (z₀ + δz)) =o[𝓝 0] fun δz ↦ ‖δz‖ ^ k := by
    have h1 := ((isLittleO_sub_mvTaylorPoly hF_aug_cd).comp_tendsto hG_tend).trans_isBigO hG_pow_O
    refine h1.congr' (by filter_upwards with δz; simp [P_xf])
      (by filter_upwards with _; rfl)
  have hFG_cd : ContDiffAt ℝ k (fun z ↦ F_aug (G_poly z)) z₀ :=
    ContDiffWithinAt.comp_of_eq (s := univ) (t := univ) z₀ hF_aug_cd
      (hG_poly_smooth.contDiffAt.of_le le_top) (mapsTo_univ _ _) hG_poly_z₀
  have hlo_F_T : (fun δz : TauCeti.CoordinateSpace (n + p) ↦
      F_aug (G_poly (z₀ + δz)) -
        mvTaylorPoly k (fun z ↦ F_aug (G_poly z)) z₀ δz) =o[𝓝 0] fun δz ↦ ‖δz‖ ^ k :=
    isLittleO_sub_mvTaylorPoly hFG_cd
  have hlo_Pxf_T : (fun δz : TauCeti.CoordinateSpace (n + p) ↦
      P_xf (z₀ + δz) -
        ∑ α ∈ multiIndexLeSet (n + p) k,
          mvTaylorCoeff α (fun z ↦ F_aug (G_poly z)) z₀ * multiIndexMonomial δz α) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
    have hsub := hlo_F_T.sub hlo_F_Pxf
    refine hsub.congr' ?_ (by filter_upwards with _; rfl)
    filter_upwards with δz
    rw [mvTaylorPoly_eq_sum_multiIndexLeSet]
    ring
  have hP_xf_cd : ContDiffAt ℝ k P_xf z₀ := by
    have heq_Pxf : P_xf = fun z ↦ ∑ α ∈ multiIndexLeSet ((n + p) + 1) k,
        mvTaylorCoeff α F_aug w₀ * multiIndexMonomial (G_poly z - w₀) α := by
      funext z
      dsimp only [P_xf]
      rw [mvTaylorPoly_eq_sum_multiIndexLeSet]
    rw [heq_Pxf]
    refine (ContDiff.sum fun α _ ↦ ContDiff.mul contDiff_const ?_).contDiffAt
    exact (contDiff_multiIndexMonomial α).comp
      ((hG_poly_smooth.of_le le_top).sub contDiff_const)
  have hpoly_eq := eq_mvTaylorPoly_of_isLittleO hP_xf_cd hlo_Pxf_T (stateParamEquiv n p (δx₀, δθ))
  have hsum_eq : ∑ α ∈ multiIndexLeSet (n + p) k,
      mvTaylorCoeff α (fun z ↦ F_aug (G_poly z)) z₀ *
        multiIndexMonomial (stateParamEquiv n p (δx₀, δθ)) α =
      mvTaylorPoly k (fun z ↦ F_aug (G_poly z)) z₀ (stateParamEquiv n p (δx₀, δθ)) :=
    (mvTaylorPoly_eq_sum_multiIndexLeSet k _ z₀ _).symm
  have hFG_eq : (fun z ↦ F_aug (G_poly z)) =
      fun z ↦ let q := (stateParamEquiv n p).symm z; Φ (P_t z) q.1 q.2 j := by
    funext z
    simp [F_aug, G_poly]
  have hP_xf_eq : P_xf = fun z ↦
      let q := (stateParamEquiv n p).symm z
      mvTaylorPolyVec k (fun w ↦ let qt := (augCoordEquiv n p).symm w; Φ qt.2 qt.1.1 qt.1.2) w₀
        (augCoordEquiv n p (q, P_t z) - w₀) j := by
    funext z
    simp [P_xf, F_aug, G_poly]
  rw [← hP_xf_eq, ← hpoly_eq, hsum_eq, hFG_eq]
  exact hpart1

end JetMapInversion

/-! ### 2. Intended-Domain Nonvacuity Witnesses -/

section Nonvacuity

/-- Non-autonomous nonlinear ODE flow witness satisfying `ContDiff`, trajectory derivative,
`IsTransversalNominalEvent`, `exists_isOpen_contDiffOn_eventMap`, and `eventMap_nominal`
simultaneously on a genuine time-dependent spherical landing event (`sphericalEvent`). -/
theorem nonvacuity_timeDependentFlow_sphericalEvent :
    let f : TauCeti.CoordinateSpace 1 → TauCeti.CoordinateSpace 1 → ℝ →
        TauCeti.CoordinateSpace 1 :=
      fun _ _ t ↦ (2 * t) • EuclideanSpace.single 0 (1 : ℝ)
    let Φ : ℝ → TauCeti.CoordinateSpace 1 → TauCeti.CoordinateSpace 1 →
        TauCeti.CoordinateSpace 1 :=
      fun t x₀ _ ↦ x₀ + (t ^ 2) • EuclideanSpace.single 0 (1 : ℝ)
    let piPos : TauCeti.CoordinateSpace 1 →L[ℝ] TauCeti.CoordinateSpace 1 :=
      ContinuousLinearMap.id ℝ _
    let e := sphericalEvent (p := 1) piPos 0 4
    let x₀ : TauCeti.CoordinateSpace 1 := 0
    let θ : TauCeti.CoordinateSpace 1 := 0
    let t_nom : ℝ := 2
    ContDiff ℝ ⊤ (fun q : (TauCeti.CoordinateSpace 1 × TauCeti.CoordinateSpace 1) × ℝ ↦
        f q.1.1 q.1.2 q.2) ∧
      (∀ t x θ', HasDerivAt (fun s ↦ Φ s x θ') (f (Φ t x θ') θ' t) t) ∧
      IsTransversalNominalEvent Φ f e x₀ θ t_nom ∧
      (∃ (hc : ContDiffAt ℝ 2 (eventCondition Φ e) ((x₀, θ), t_nom))
        (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
          ContinuousLinearMap.inr ℝ
            (TauCeti.CoordinateSpace 1 × TauCeti.CoordinateSpace 1) ℝ).IsInvertible)
        (U : Set (TauCeti.CoordinateSpace 1 × TauCeti.CoordinateSpace 1)),
        IsOpen U ∧ (x₀, θ) ∈ U ∧
          ContDiffOn ℝ 2 (eventTriggerTime Φ e x₀ θ t_nom (by simp) hc hi) U ∧
          ContDiffOn ℝ 2 (eventMap Φ (eventTriggerTime Φ e x₀ θ t_nom (by simp) hc hi)) U ∧
          eventMap Φ (eventTriggerTime Φ e x₀ θ t_nom (by simp) hc hi) (x₀, θ) 0 = 4) := by
  dsimp only
  let f : TauCeti.CoordinateSpace 1 → TauCeti.CoordinateSpace 1 → ℝ →
      TauCeti.CoordinateSpace 1 :=
    fun _ _ t ↦ (2 * t) • EuclideanSpace.single 0 (1 : ℝ)
  let Φ : ℝ → TauCeti.CoordinateSpace 1 → TauCeti.CoordinateSpace 1 →
      TauCeti.CoordinateSpace 1 :=
    fun t x₀ _ ↦ x₀ + (t ^ 2) • EuclideanSpace.single 0 (1 : ℝ)
  let piPos : TauCeti.CoordinateSpace 1 →L[ℝ] TauCeti.CoordinateSpace 1 :=
    ContinuousLinearMap.id ℝ _
  let e := sphericalEvent (p := 1) piPos 0 4
  let x₀ : TauCeti.CoordinateSpace 1 := 0
  let θ : TauCeti.CoordinateSpace 1 := 0
  let t_nom : ℝ := 2
  have hf_cd : ContDiff ℝ ⊤
      (fun q : (TauCeti.CoordinateSpace 1 × TauCeti.CoordinateSpace 1) × ℝ ↦
        f q.1.1 q.1.2 q.2) :=
    (contDiff_const.mul contDiff_snd).smul contDiff_const
  have hΦ_deriv : ∀ t x θ', HasDerivAt (fun s ↦ Φ s x θ') (f (Φ t x θ') θ' t) t := by
    intro t x θ'
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact (hpow.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).const_add x
  have htrans : IsTransversalNominalEvent Φ f e x₀ θ t_nom := by
    rw [isTransversalNominalEvent_sphericalEvent_iff]
    refine ⟨?_, ?_⟩
    · simp only [Φ, x₀, θ, t_nom, piPos, ContinuousLinearMap.id_apply, zero_add, sub_zero,
        norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      norm_num
    · simp only [Φ, f, x₀, θ, t_nom, piPos, ContinuousLinearMap.id_apply, zero_add, sub_zero]
      simp [inner_smul_left, inner_smul_right]
  let L_symm : TauCeti.CoordinateSpace (1 + 1) →L[ℝ]
      TauCeti.CoordinateSpace 1 × TauCeti.CoordinateSpace 1 :=
    (stateParamEquiv 1 1).symm
  have hΦ_cd : ContDiff ℝ 2
      (fun q : TauCeti.CoordinateSpace (1 + 1) × ℝ ↦ flowSlice Φ q.2 q.1) := by
    have hcomp1 : ContDiff ℝ 2 (fun q : TauCeti.CoordinateSpace (1 + 1) × ℝ ↦
        (L_symm q.1).1) :=
      contDiff_fst.comp (L_symm.contDiff.comp contDiff_fst)
    have hcomp2 : ContDiff ℝ 2 (fun q : TauCeti.CoordinateSpace (1 + 1) × ℝ ↦
        (q.2 ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      (contDiff_snd.pow 2).smul contDiff_const
    have heq : (fun q : TauCeti.CoordinateSpace (1 + 1) × ℝ ↦ flowSlice Φ q.2 q.1) =
        fun q ↦ (L_symm q.1).1 + (q.2 ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext q
      simp [flowSlice_def, Φ, L_symm]
    rw [heq]
    exact hcomp1.add hcomp2
  have hslice_Φ : ContDiffOn ℝ 2
      (fun q : TauCeti.CoordinateSpace (1 + 1) × ℝ ↦ flowSlice Φ q.2 q.1) univ :=
    hΦ_cd.contDiffOn
  have hslice_e : ContDiffOn ℝ 2
      (fun q : TauCeti.CoordinateSpace (1 + 1) × ℝ ↦
        e (flowSlice Φ q.2 q.1) ((stateParamEquiv 1 1).symm q.1).2 q.2) univ := by
    have he_cd := (contDiff_sphericalEvent (n := 1) (p := 1) piPos 0 4).of_le
      (le_top : (2 : ℕ∞ω) ≤ ⊤)
    have hpair : ContDiff ℝ 2 (fun q : TauCeti.CoordinateSpace (1 + 1) × ℝ ↦
        ((flowSlice Φ q.2 q.1, (L_symm q.1).2), q.2)) :=
      (hΦ_cd.prodMk (contDiff_snd.comp (L_symm.contDiff.comp contDiff_fst))).prodMk
        contDiff_snd
    exact (he_cd.comp hpair).contDiffOn
  have he_da : DifferentiableAt ℝ (fun q : TauCeti.CoordinateSpace 1 × ℝ ↦ e q.1 θ q.2)
      (Φ t_nom x₀ θ, t_nom) := by
    have he_cd := contDiff_sphericalEvent (n := 1) (p := 1) piPos 0 4
    have hsub : ContDiff ℝ ⊤ (fun q : TauCeti.CoordinateSpace 1 × ℝ ↦ ((q.1, θ), q.2)) :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    exact (he_cd.comp hsub).differentiable (by simp) (Φ t_nom x₀ θ, t_nom)
  obtain ⟨hc, hi, U, hU_open, hU_mem, ht_on, hF_on, _⟩ :=
    exists_isOpen_contDiffOn_eventMap (k := 2) (by simp) isOpen_univ (mem_univ _)
      hslice_e hslice_Φ (hΦ_deriv t_nom x₀ θ) he_da htrans
  refine ⟨hf_cd, hΦ_deriv, htrans, hc, hi, U, hU_open, hU_mem, ht_on, hF_on, ?_⟩
  rw [eventMap_nominal]
  change (Φ t_nom x₀ θ) 0 = 4
  simp only [Φ, x₀, t_nom, zero_add, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, ↓reduceIte, mul_one]
  norm_num

/-- Planar gate crossing nonvacuity witness (`planarGateEvent`). -/
theorem nonvacuity_planarGateEvent :
    let f : TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 1 → ℝ →
        TauCeti.CoordinateSpace 2 :=
      fun _ θ _ ↦ (1 + θ 0) • EuclideanSpace.single 0 (1 : ℝ)
    let Φ : ℝ → TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 1 →
        TauCeti.CoordinateSpace 2 :=
      fun t x₀ θ ↦ x₀ + (t * (1 + θ 0)) • EuclideanSpace.single 0 (1 : ℝ)
    let piPos : TauCeti.CoordinateSpace 2 →L[ℝ] TauCeti.CoordinateSpace 2 :=
      ContinuousLinearMap.id ℝ _
    let n_gate := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let c_gate := EuclideanSpace.single (0 : Fin 2) (3 : ℝ)
    let e := planarGateEvent (p := 1) piPos n_gate c_gate
    let x₀ : TauCeti.CoordinateSpace 2 := 0
    let θ : TauCeti.CoordinateSpace 1 := 0
    let t_nom : ℝ := 3
    IsTransversalNominalEvent Φ f e x₀ θ t_nom ∧
      eventTotalDeriv f e (Φ t_nom x₀ θ) θ t_nom = 1 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [isTransversalNominalEvent_planarGateEvent_iff]
    refine ⟨?_, ?_⟩
    · simp [inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right]
    · simp
  · simp

end Nonvacuity

end Papers.arxiv_2504_08769
