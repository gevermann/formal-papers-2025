module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Proximal aiming in weak
   KAM theory with nonsmooth Lagrangian", arXiv:2506.21373, https://arxiv.org/abs/2506.21373v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21373.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Superlinear Hamiltonians, Viscosity Regularity, and the Moreau–Yosida Transform

This module formalizes superlinear Lagrangians, Legendre Hamiltonians, viscosity sub- and
supersolutions and their Lipschitz regularity, and the Moreau–Yosida infimal convolution on
`UnitAddTorus (Fin d)`, under standard Lean axioms:

- **Superlinear Lagrangians and Legendre Hamiltonian**: `IsSuperlinearLagrangian`, compact
  attainment, joint continuity, and momentum coercivity of `legendreHamiltonian`, viscosity
  solution predicates (`IsSubsolution`, `IsSupersolution`, `IsViscositySolution`), and Lipschitz
  regularity of continuous subsolutions (`exists_isTorusLipschitz_of_isSubsolution`).
- **Moreau–Yosida infimal convolution on the torus**: `moreauYosida`, minimizer existence and
  quantitative `O(κ)` displacement bound, `O(κ)` uniform approximation, preservation of the
  Lipschitz constant, proximal subgradient inclusion and norm bound, and upper quadratic Taylor
  inequality.

## Main declarations

- `Papers.arxiv_2506_21373.IsSuperlinearLagrangian`,
  `Papers.arxiv_2506_21373.legendreHamiltonian`, `Papers.arxiv_2506_21373.IsSubsolution`,
  `Papers.arxiv_2506_21373.IsSupersolution`, `Papers.arxiv_2506_21373.IsViscositySolution`,
  `Papers.arxiv_2506_21373.exists_isTorusLipschitz_of_isSubsolution`
- `Papers.arxiv_2506_21373.moreauYosida`, `Papers.arxiv_2506_21373.IsMoreauMinimizer`,
  `Papers.arxiv_2506_21373.IsMoreauMinimizer.bddBelow_range`,
  `Papers.arxiv_2506_21373.IsMoreauMinimizer.moreauYosida_eq`,
  `Papers.arxiv_2506_21373.isMoreauMinimizer_iff_eq_moreauYosida`,
  `Papers.arxiv_2506_21373.moreauMinimizer`, `Papers.arxiv_2506_21373.moreauSubgrad`,
  `Papers.arxiv_2506_21373.moreauDispConst`,
  `Papers.arxiv_2506_21373.exists_C1_norm_le_mul_of_lipschitz`,
  `Papers.arxiv_2506_21373.moreauApproxConst`,
  `Papers.arxiv_2506_21373.abs_sub_moreauYosida_le`,
  `Papers.arxiv_2506_21373.isTorusLipschitz_moreauYosida`,
  `Papers.arxiv_2506_21373.moreauSubgrad_mem_proximalSubdiff`,
  `Papers.arxiv_2506_21373.norm_moreauSubgrad_le`,
  `Papers.arxiv_2506_21373.moreauYosida_torusShift_le`

## Source correspondence

From `th49_aiming_weak_KAM_en_ba.tex`:
- `\label{intrd:intro:H}`: `legendreHamiltonian`, `exists_maximizer_legendreHamiltonian`,
  `continuous_legendreHamiltonian`
- `\label{notation:def:subsolution}`: `IsSubsolution`, `IsSupersolution`, `IsViscositySolution`,
  `exists_isTorusLipschitz_of_isSubsolution`
- `\label{notation:cond:H_coercitivity}`: `isCoercive_legendreHamiltonian`
- `\label{notation:intrd:IM}`: `moreauYosida`, `moreauYosida_eq_sInf_torusDist`
- `\label{notation:intro:y_varkapp}`: `IsMoreauMinimizer`, `IsMoreauMinimizer.moreauYosida_eq`,
  `isMoreauMinimizer_iff_eq_moreauYosida`, `moreauMinimizer`
- `\label{notation:prop:y_varkappa}`: `exists_isMoreauMinimizer_of_lsc`,
  `exists_isMoreauMinimizer_of_isTorusLipschitz`, `moreauDispConst`,
  `norm_le_two_mul_mul_of_isMoreauMinimizer`, `norm_le_moreauDispConst_mul`,
  `norm_moreauMinimizer_le_mul`, `exists_C1_norm_le_mul_of_lipschitz`
- `\label{notation:corollary:vicinity}`: `moreauApproxConst`, `abs_sub_moreauYosida_le`
- `\label{notation:prop:Lips_IM}`: `isTorusLipschitz_moreauYosida`
- `\label{notation:prop:prox_diff}` / `\label{notation:intro:p_varkappa}`:
  `moreauSubgrad`, `moreauSubgrad_mem_proximalSubdiff`
- `\label{notation:corollary:bound_p}`: `norm_moreauSubgrad_le`
- `\label{notation:prop:taylor}`: `moreauYosida_torusShift_le`
- `\label{feedback:cond:L}`: `IsSuperlinearLagrangian`
-/

@[expose] public section

namespace Papers.arxiv_2506_21373

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

private local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Superlinear Lagrangian, Legendre Hamiltonian, and viscosity regularity -/

section HamiltonianAndViscosity

variable {d : ℕ}

/-- Uniform superlinear velocity growth of a Lagrangian `L` on `UnitAddTorus (Fin d) × ℝ^d`. -/
def IsSuperlinearLagrangian
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
    ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      R ≤ ‖v‖ → M * ‖v‖ ≤ L (x, v)

lemma isSuperlinearLagrangian_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSuperlinearLagrangian L =
      (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
        ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
          R ≤ ‖v‖ → M * ‖v‖ ≤ L (x, v)) := rfl

@[simp, grind =]
lemma isSuperlinearLagrangian_iff
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSuperlinearLagrangian L ↔
      ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
        ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
          R ≤ ‖v‖ → M * ‖v‖ ≤ L (x, v) := Iff.rfl

/-- Filter-limit characterization of `IsSuperlinearLagrangian` when `L` is continuous. -/
theorem isSuperlinearLagrangian_iff_tendsto
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hL_cont : Continuous L) :
    IsSuperlinearLagrangian L ↔
      Tendsto
        (fun v : EuclideanSpace ℝ (Fin d) ↦
          sInf (Set.range fun x : UnitAddTorus (Fin d) ↦ L (x, v) / ‖v‖))
        (Filter.comap norm atTop) atTop := by
  rw [Filter.tendsto_atTop]
  constructor
  · intro hsup M
    obtain ⟨R, hR, hM⟩ := hsup M
    refine Filter.mem_comap.mpr ⟨Set.Ici R, Filter.Ici_mem_atTop R, fun v hv ↦ ?_⟩
    refine le_csInf ⟨L (0, v) / ‖v‖, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact (le_div_iff₀ (hR.trans_le hv)).mpr (hM x v hv)
  · intro htend M
    obtain ⟨s, hs_top, hs_sub⟩ := Filter.mem_comap.mp (htend M)
    obtain ⟨R₀, hR₀⟩ := Filter.mem_atTop_sets.mp hs_top
    refine ⟨max R₀ 1, by positivity, fun x v hv ↦ ?_⟩
    have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hv)
    have hcont_x : Continuous (fun y : UnitAddTorus (Fin d) ↦ L (y, v) / ‖v‖) :=
      (hL_cont.comp (continuous_id.prodMk continuous_const)).div_const ‖v‖
    have hle : M ≤ L (x, v) / ‖v‖ :=
      (hs_sub (hR₀ (‖v‖) ((le_max_left R₀ 1).trans hv))).trans
        (csInf_le (isCompact_range hcont_x).bddBelow ⟨x, rfl⟩)
    exact (le_div_iff₀ hv_pos).mp hle

/-- Every continuous superlinear Lagrangian admits a global nonpositive lower bound. -/
theorem IsSuperlinearLagrangian.exists_lower_bound
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) :
    ∃ m : ℝ, m ≤ 0 ∧ ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)), m ≤ L (x, v) := by
  obtain ⟨R, hR, h0⟩ := hL_sup 0
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_univ.prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).exists_isMinOn
    ⟨(0, 0), mem_univ 0, mem_closedBall_self hR.le⟩ hL_cont.continuousOn
  refine ⟨min (L z₀) 0, min_le_right _ _, fun x v ↦ ?_⟩
  by_cases hv : ‖v‖ ≤ R
  · exact (min_le_left _ _).trans (hz₀ ⟨mem_univ x, by simpa [mem_closedBall] using hv⟩)
  · have hge := h0 x v (le_of_not_ge hv); rw [zero_mul] at hge; exact (min_le_right _ _).trans hge

/-- Legendre–Fenchel Hamiltonian `H(x, p) = sup_{v ∈ ℝ^d} (p v - L(x, v))`. -/
noncomputable def legendreHamiltonian
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ℝ :=
  sSup (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦ p v - L (x, v))

lemma legendreHamiltonian_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    legendreHamiltonian L =
      fun x p ↦ sSup (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦ p v - L (x, v)) := rfl

@[simp, grind =]
lemma legendreHamiltonian_apply
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    legendreHamiltonian L x p =
      sSup (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦ p v - L (x, v)) := rfl

/-- Uniform compact attainment of `legendreHamiltonian` on bounded momentum balls `‖p‖ ≤ R`:
there exists `C ≥ 1` such that `legendreHamiltonian L x p` is attained inside `‖v₀‖ ≤ C` and
every maximizer `v` satisfies `‖v‖ ≤ C`. -/
theorem exists_maximizer_legendreHamiltonian
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (x : UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R →
        (∃ v₀ : EuclideanSpace ℝ (Fin d), ‖v₀‖ ≤ C ∧
          legendreHamiltonian L x p = p v₀ - L (x, v₀) ∧
          ∀ v : EuclideanSpace ℝ (Fin d), p v - L (x, v) ≤ p v₀ - L (x, v₀)) ∧
        ∀ v : EuclideanSpace ℝ (Fin d),
          p v - L (x, v) = legendreHamiltonian L x p → ‖v‖ ≤ C := by
  have hL0_cont : Continuous (fun y : UnitAddTorus (Fin d) ↦ |L (y, 0)|) :=
    (hL_cont.comp (continuous_id.prodMk continuous_const)).abs
  obtain ⟨y_m, _, hy_m⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := UnitAddTorus (Fin d)))
    hL0_cont.continuousOn
  set C₀ : ℝ := |L (y_m, 0)|
  obtain ⟨R₁, _, hsup_R₁⟩ := hL_sup (max R 0 + C₀ + 1)
  set C : ℝ := max R₁ 1
  refine ⟨C, le_max_right _ _, fun x p hp ↦ ?_⟩
  have hout_strict : ∀ v : EuclideanSpace ℝ (Fin d), C < ‖v‖ → p v - L (x, v) < -C₀ := fun v hv ↦ by
    have hv_R₁ : R₁ ≤ ‖v‖ := (le_max_left R₁ 1).trans hv.le
    have hv_one : 1 < ‖v‖ := (le_max_right R₁ 1).trans_lt hv
    have hpv : p v ≤ max R 0 * ‖v‖ :=
      (le_abs_self _).trans ((p.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hp.trans (le_max_left R 0)) (norm_nonneg v)))
    have hLv := hsup_R₁ x v hv_R₁
    have hC₀ : 0 ≤ C₀ := abs_nonneg _
    nlinarith
  have h0_ge : -C₀ ≤ p 0 - L (x, 0) := by
    simp only [map_zero, zero_sub, neg_le_neg_iff]
    exact (le_abs_self _).trans (hy_m (mem_univ x))
  have hf_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ p v - L (x, v)) :=
    p.continuous.sub (hL_cont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨v₀, hv₀_ball, hv₀_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) C).exists_isMaxOn
      ⟨0, mem_closedBall_self (by positivity)⟩ hf_cont.continuousOn
  have hv₀_norm : ‖v₀‖ ≤ C := by simpa [mem_closedBall, dist_zero_right] using hv₀_ball
  have hv₀_ge_zero : p 0 - L (x, 0) ≤ p v₀ - L (x, v₀) :=
    hv₀_max (mem_closedBall_self (by positivity))
  have hv₀_global : ∀ v : EuclideanSpace ℝ (Fin d), p v - L (x, v) ≤ p v₀ - L (x, v₀) := fun v ↦ by
    by_cases hv : ‖v‖ ≤ C
    · exact hv₀_max (by simpa [mem_closedBall, dist_zero_right] using hv)
    · linarith [hout_strict v (not_le.mp hv)]
  have hSup_eq : legendreHamiltonian L x p = p v₀ - L (x, v₀) := by
    rw [legendreHamiltonian_apply]; apply le_antisymm
    · refine csSup_le ⟨p 0 - L (x, 0), 0, rfl⟩ ?_; rintro _ ⟨v, rfl⟩; exact hv₀_global v
    · exact le_csSup ⟨p v₀ - L (x, v₀), by rintro _ ⟨v, rfl⟩; exact hv₀_global v⟩ ⟨v₀, rfl⟩
  refine ⟨⟨v₀, hv₀_norm, hSup_eq, hv₀_global⟩, fun v hv_eq ↦ ?_⟩
  by_contra hv_gt; linarith [hout_strict v (not_le.mp hv_gt), hv_eq]

/-- Young–Fenchel inequality `p v - L (x, v) ≤ legendreHamiltonian L x p`. -/
theorem le_legendreHamiltonian
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (x : UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    p v - L (x, v) ≤ legendreHamiltonian L x p := by
  obtain ⟨C, _, hC⟩ := exists_maximizer_legendreHamiltonian hL_cont hL_sup ‖p‖
  obtain ⟨⟨v₀, _, hSup, hmax⟩, -⟩ := hC x p le_rfl
  rw [hSup]; exact hmax v

/-- Joint continuity of `legendreHamiltonian L` when `L` is continuous and superlinear. -/
theorem continuous_legendreHamiltonian
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) :
    Continuous (fun xp : UnitAddTorus (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ↦
      legendreHamiltonian L xp.1 xp.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨x₀, p₀⟩ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set R : ℝ := ‖p₀‖ + 1
  obtain ⟨C, hC1, hC⟩ := exists_maximizer_legendreHamiltonian hL_cont hL_sup R
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  set S : Set (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) C
  obtain ⟨δ₁, hδ₁, hL_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (IsCompact.uniformContinuousOn_of_continuous
      (isCompact_univ.prod (isCompact_closedBall 0 C)) hL_cont.continuousOn) (ε / 2) (by positivity)
  set δ : ℝ := min 1 (min δ₁ (ε / (2 * C)))
  have hδ : 0 < δ := lt_min one_pos (lt_min hδ₁ (div_pos hε (by positivity)))
  refine ⟨δ, hδ, fun ⟨x, p⟩ hxp ↦ ?_⟩
  rw [Prod.dist_eq] at hxp
  have hx_dist : dist x x₀ < δ := (le_max_left _ _).trans_lt hxp
  have hp_dist : ‖p - p₀‖ < δ := by simpa only [dist_eq_norm] using (le_max_right _ _).trans_lt hxp
  have hp_R : ‖p‖ ≤ R := by
    linarith [norm_sub_norm_le p p₀, hp_dist.trans_le (min_le_left _ _)]
  obtain ⟨⟨v₁, hv₁_C, hH₁, hmax₁⟩, -⟩ := hC x p hp_R
  obtain ⟨⟨v₂, hv₂_C, hH₂, hmax₂⟩, -⟩ := hC x₀ p₀ (by linarith)
  have hstep : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ C →
      |(p u - L (x, u)) - (p₀ u - L (x₀, u))| < ε := fun u hu ↦ by
    have hp_diff : |p u - p₀ u| ≤ ε / 2 := by
      calc
        |p u - p₀ u| = ‖(p - p₀) u‖ := by rw [sub_apply, Real.norm_eq_abs]
        _ ≤ ‖p - p₀‖ * ‖u‖ := (p - p₀).le_opNorm u
        _ ≤ (ε / (2 * C)) * C :=
          mul_le_mul (hp_dist.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hu
            (norm_nonneg u) (by positivity)
        _ = ε / 2 := by field_simp [hC_pos.ne']
    have hL_diff : |L (x, u) - L (x₀, u)| < ε / 2 := by
      have hm₁ : (x, u) ∈ S := ⟨mem_univ x, by simpa [mem_closedBall] using hu⟩
      have hm₂ : (x₀, u) ∈ S := ⟨mem_univ x₀, by simpa [mem_closedBall] using hu⟩
      have hd : dist (x, u) (x₀, u) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      simpa only [Real.dist_eq] using hL_uc (x, u) hm₁ (x₀, u) hm₂ hd
    calc
      |(p u - L (x, u)) - (p₀ u - L (x₀, u))|
        = |(p u - p₀ u) + (L (x₀, u) - L (x, u))| := by ring_nf
      _ ≤ |p u - p₀ u| + |L (x₀, u) - L (x, u)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by
        rw [abs_sub_comm (L (x₀, u))]; exact add_lt_add_of_le_of_lt hp_diff hL_diff
      _ = ε := add_halves ε
  have h1 := abs_lt.mp (hstep v₁ hv₁_C)
  have h2 := abs_lt.mp (hstep v₂ hv₂_C)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hH₁, hH₂, hmax₁ v₂], by linarith [hH₁, hH₂, hmax₂ v₁]⟩

/-- Uniform superlinear coercivity of `legendreHamiltonian L` in momentum `p`. -/
theorem isCoercive_legendreHamiltonian
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ (x : UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        R ≤ ‖p‖ → M * ‖p‖ ≤ legendreHamiltonian L x p := by
  intro M
  set A : ℝ := max M 0 + 1; have hA : 0 < A := by positivity
  obtain ⟨z_m, _, hz_m⟩ := (isCompact_univ.prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) A)).exists_isMaxOn
    ⟨(0, 0), mem_univ 0, mem_closedBall_self hA.le⟩ hL_cont.abs.continuousOn
  set B : ℝ := |L z_m|; have hB0 : 0 ≤ B := abs_nonneg _
  refine ⟨B + 1, by positivity, fun x p hp ↦ ?_⟩
  have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le (by positivity) hp
  set u_p : EuclideanSpace ℝ (Fin d) := (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p
  have hu_norm : ‖u_p‖ = ‖p‖ := (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.norm_map p
  set v : EuclideanSpace ℝ (Fin d) := (A / ‖p‖) • u_p
  have hv_norm : ‖v‖ = A := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hA.le hp_pos.le), hu_norm,
      div_mul_cancel₀ A hp_pos.ne']
  have hpv : p v = A * ‖p‖ := by
    have hp_apply : p u_p = ‖p‖ ^ 2 := by
      have h1 : ⟪u_p, u_p⟫_ℝ = p u_p :=
        toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (x := u_p) (y := p)
      rw [← h1, real_inner_self_eq_norm_sq, hu_norm]
    rw [map_smul, smul_eq_mul, hp_apply]; field_simp [hp_pos.ne']
  have hLv : L (x, v) ≤ B :=
    (le_abs_self _).trans (hz_m ⟨mem_univ x, by simp [mem_closedBall, hv_norm]⟩)
  have hMA : M + 1 ≤ A := by linarith [le_max_left M 0]
  nlinarith [le_legendreHamiltonian hL_cont hL_sup x p v]

/-- Viscosity subsolution `(φ, H_bar)` of `H(x, -∇φ) = H_bar` on `UnitAddTorus (Fin d)`. -/
def IsSubsolution
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (H_bar : ℝ) : Prop :=
  UpperSemicontinuous φ ∧
    ∀ x : UnitAddTorus (Fin d), ∀ p ∈ hadamardSuperdiff φ x,
      legendreHamiltonian L x (-p) ≤ H_bar

lemma isSubsolution_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (H_bar : ℝ) :
    IsSubsolution L φ H_bar =
      (UpperSemicontinuous φ ∧
        ∀ x : UnitAddTorus (Fin d), ∀ p ∈ hadamardSuperdiff φ x,
          legendreHamiltonian L x (-p) ≤ H_bar) := rfl

@[simp, grind =]
lemma isSubsolution_iff
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar : ℝ} :
    IsSubsolution L φ H_bar ↔
      UpperSemicontinuous φ ∧
        ∀ x : UnitAddTorus (Fin d), ∀ p ∈ hadamardSuperdiff φ x,
          legendreHamiltonian L x (-p) ≤ H_bar := Iff.rfl

/-- Viscosity supersolution `(φ, H_bar)` of `H(x, -∇φ) = H_bar` on `UnitAddTorus (Fin d)`. -/
def IsSupersolution
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (H_bar : ℝ) : Prop :=
  LowerSemicontinuous φ ∧
    ∀ x : UnitAddTorus (Fin d), ∀ p ∈ hadamardSubdiff φ x,
      H_bar ≤ legendreHamiltonian L x (-p)

lemma isSupersolution_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (H_bar : ℝ) :
    IsSupersolution L φ H_bar =
      (LowerSemicontinuous φ ∧
        ∀ x : UnitAddTorus (Fin d), ∀ p ∈ hadamardSubdiff φ x,
          H_bar ≤ legendreHamiltonian L x (-p)) := rfl

@[simp, grind =]
lemma isSupersolution_iff
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar : ℝ} :
    IsSupersolution L φ H_bar ↔
      LowerSemicontinuous φ ∧
        ∀ x : UnitAddTorus (Fin d), ∀ p ∈ hadamardSubdiff φ x,
          H_bar ≤ legendreHamiltonian L x (-p) := Iff.rfl

/-- Continuous viscosity solution `(φ, H_bar)` of `H(x, -∇φ) = H_bar` on `UnitAddTorus (Fin d)`. -/
def IsViscositySolution
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (H_bar : ℝ) : Prop :=
  Continuous φ ∧ IsSubsolution L φ H_bar ∧ IsSupersolution L φ H_bar

lemma isViscositySolution_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (H_bar : ℝ) :
    IsViscositySolution L φ H_bar =
      (Continuous φ ∧ IsSubsolution L φ H_bar ∧ IsSupersolution L φ H_bar) := rfl

@[simp, grind =]
lemma isViscositySolution_iff
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar : ℝ} :
    IsViscositySolution L φ H_bar ↔
      Continuous φ ∧ IsSubsolution L φ H_bar ∧ IsSupersolution L φ H_bar := Iff.rfl

/-- Every continuous viscosity subsolution for a continuous superlinear Lagrangian on
`UnitAddTorus (Fin d)` is Lipschitz continuous with respect to `torusDist`. -/
theorem exists_isTorusLipschitz_of_isSubsolution
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_cont : Continuous φ) (hsub : IsSubsolution L φ H_bar) :
    ∃ K : ℝ, 0 < K ∧ IsTorusLipschitz K φ := by
  let H_tor : UnitAddTorus (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ :=
    fun xp ↦ legendreHamiltonian L xp.1 xp.2
  have hvisc := (hadamardSuperdiff_le_iff_isHJViscositySub
    (H := H_tor) (continuous_legendreHamiltonian hL_cont hL_sup) hφ_cont).mp hsub.2
  have hu_cont : Continuous (φ ∘ Dynamics.toUnitAddTorus) :=
    hφ_cont.comp Dynamics.continuous_toUnitAddTorus
  have hu_bdd : ∃ B : ℝ, ∀ z : EuclideanSpace ℝ (Fin d), |(φ ∘ Dynamics.toUnitAddTorus) z| ≤ B :=
    ⟨supNorm φ, fun z ↦ abs_le_supNorm_of_continuous hφ_cont (Dynamics.toUnitAddTorus z)⟩
  have hcoerc : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ x' p' : EuclideanSpace ℝ (Fin d), R ≤ ‖p'‖ →
        M ≤ H_tor (Dynamics.toUnitAddTorus x', rowVec (-p')) := fun M ↦ by
    obtain ⟨R₀, _, hco⟩ := isCoercive_legendreHamiltonian hL_cont hL_sup (max M 0)
    refine ⟨max R₀ 1, by positivity, fun x' p' hp' ↦ ?_⟩
    have hnorm : ‖rowVec (-p')‖ = ‖p'‖ := by rw [norm_rowVec, norm_neg]
    have h1 := hco (Dynamics.toUnitAddTorus x') (rowVec (-p'))
      (by rw [hnorm]; exact (le_max_left _ _).trans hp')
    rw [hnorm] at h1
    have h2 : M ≤ max M 0 * ‖p'‖ := by
      have hp1 : 1 ≤ ‖p'‖ := (le_max_right R₀ 1).trans hp'
      calc
        M ≤ max M 0 := le_max_left M 0
        _ = max M 0 * 1 := (mul_one _).symm
        _ ≤ max M 0 * ‖p'‖ := mul_le_mul_of_nonneg_left hp1 (le_max_right M 0)
    exact h2.trans h1
  obtain ⟨K, hK, hlip⟩ :=
    Dynamics.exists_lipschitz_of_isHJViscositySubsolution hu_cont hu_bdd hcoerc hvisc
  exact ⟨K, hK, (isTorusLipschitz_iff_lift hK.le).mpr hlip⟩

end HamiltonianAndViscosity

/-! ### Moreau–Yosida transform on `UnitAddTorus (Fin d)` -/

section MoreauYosida

variable {d : ℕ}

/-- Moreau–Yosida infimal convolution `φ_κ(x) = inf_{v ∈ ℝ^d} (φ(x + v) + ‖v‖² / (2 κ))` on
`UnitAddTorus (Fin d)`. -/
noncomputable def moreauYosida (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  sInf (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦ φ (torusShift x v) + ‖v‖ ^ 2 / (2 * κ))

lemma moreauYosida_def (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) :
    moreauYosida φ κ =
      fun x ↦ sInf (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦
        φ (torusShift x v) + ‖v‖ ^ 2 / (2 * κ)) := rfl

@[simp, grind =]
lemma moreauYosida_apply (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) (x : UnitAddTorus (Fin d)) :
    moreauYosida φ κ x =
      sInf (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦
        φ (torusShift x v) + ‖v‖ ^ 2 / (2 * κ)) := rfl

private lemma bddBelow_moreauRange {φ : UnitAddTorus (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range φ)) {κ : ℝ} (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    BddBelow (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦
      φ (torusShift x v) + ‖v‖ ^ 2 / (2 * κ)) := by
  obtain ⟨m, hm⟩ := hbdd
  refine ⟨m, ?_⟩; rintro _ ⟨v, rfl⟩
  linarith [hm ⟨torusShift x v, rfl⟩, show 0 ≤ ‖v‖ ^ 2 / (2 * κ) by positivity]

private lemma bddBelow_range_of_lsc {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : LowerSemicontinuous φ) : BddBelow (Set.range φ) := by
  obtain ⟨x₀, _, hx₀⟩ := (hφ.lowerSemicontinuousOn univ).exists_isMinOn
    (univ_nonempty (α := UnitAddTorus (Fin d))) isCompact_univ
  exact ⟨φ x₀, by rintro _ ⟨x, rfl⟩; exact hx₀ (mem_univ x)⟩

/-- Upper bound `moreauYosida φ κ x ≤ φ (torusShift x v) + ‖v‖² / (2 κ)` for bounded-below `φ`
and `0 < κ`. -/
theorem moreauYosida_le_add_div {φ : UnitAddTorus (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range φ)) {κ : ℝ} (hκ : 0 < κ) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    moreauYosida φ κ x ≤ φ (torusShift x v) + ‖v‖ ^ 2 / (2 * κ) :=
  csInf_le (bddBelow_moreauRange hbdd hκ x) ⟨v, rfl⟩

/-- Pointwise inequality `moreauYosida φ κ x ≤ φ x` whenever `φ` is bounded below and `0 < κ`. -/
theorem moreauYosida_le_self {φ : UnitAddTorus (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range φ)) {κ : ℝ} (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    moreauYosida φ κ x ≤ φ x := by
  simpa using moreauYosida_le_add_div hbdd hκ x 0

/-- Equivalence of `moreauYosida φ κ x` with `inf_{y ∈ 𝕋^d} (φ y + torusDist x y ^ 2 / (2 κ))`
for bounded-below `φ` and `0 < κ`. -/
theorem moreauYosida_eq_sInf_torusDist {φ : UnitAddTorus (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range φ)) {κ : ℝ} (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    moreauYosida φ κ x =
      sInf (Set.range fun y : UnitAddTorus (Fin d) ↦
        φ y + torusDist x y ^ 2 / (2 * κ)) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_y : BddBelow (Set.range fun y : UnitAddTorus (Fin d) ↦
      φ y + torusDist x y ^ 2 / (2 * κ)) :=
    ⟨m, by rintro _ ⟨y, rfl⟩; linarith [hm ⟨y, rfl⟩,
      show 0 ≤ torusDist x y ^ 2 / (2 * κ) by positivity]⟩
  rw [moreauYosida_apply]; apply le_antisymm
  · refine le_csInf ⟨φ x + torusDist x x ^ 2 / (2 * κ), x, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    simpa only [torusShift_minDisp, norm_minDisp_eq_torusDist] using
      csInf_le (bddBelow_moreauRange ⟨m, hm⟩ hκ x) ⟨minDisp x y, rfl⟩
  · refine le_csInf ⟨φ (torusShift x 0) + ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (2 * κ),
      0, rfl⟩ ?_
    rintro _ ⟨v, rfl⟩
    have hle : torusDist x (torusShift x v) ^ 2 / (2 * κ) ≤ ‖v‖ ^ 2 / (2 * κ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (torusDist_nonneg _ _) (torusDist_torusShift_le x v) 2) (by positivity)
    exact (csInf_le hbdd_y ⟨torusShift x v, rfl⟩).trans (by linarith)

/-- Predicate stating that `b : ℝ^d` minimizes `v ↦ φ (torusShift x v) + ‖v‖² / (2 κ)`. -/
def IsMoreauMinimizer (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) (x : UnitAddTorus (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin d),
    φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ) ≤ φ (torusShift x v) + ‖v‖ ^ 2 / (2 * κ)

lemma isMoreauMinimizer_def (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ)
    (x : UnitAddTorus (Fin d)) (b : EuclideanSpace ℝ (Fin d)) :
    IsMoreauMinimizer φ κ x b =
      (∀ v : EuclideanSpace ℝ (Fin d),
        φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ) ≤ φ (torusShift x v) + ‖v‖ ^ 2 / (2 * κ)) := rfl

@[simp, grind =]
lemma isMoreauMinimizer_iff {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)} :
    IsMoreauMinimizer φ κ x b ↔
      ∀ v : EuclideanSpace ℝ (Fin d),
        φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ) ≤ φ (torusShift x v) + ‖v‖ ^ 2 / (2 * κ) := Iff.rfl

/-- Any function admitting a Moreau–Yosida minimizer is automatically bounded below on
`UnitAddTorus (Fin d)`. -/
theorem IsMoreauMinimizer.bddBelow_range {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hb : IsMoreauMinimizer φ κ x b) : BddBelow (Set.range φ) := by
  refine ⟨φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ) - max ((d : ℝ) / (8 * κ)) 0, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hstep := hb (minDisp x y)
  rw [torusShift_minDisp] at hstep
  have hdiv : ‖minDisp x y‖ ^ 2 / (2 * κ) ≤ max ((d : ℝ) / (8 * κ)) 0 := by
    rcases lt_trichotomy κ 0 with hκ | rfl | hκ
    · exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)).trans (le_max_right _ _)
    · simp
    · have hdist : ‖minDisp x y‖ ^ 2 ≤ (d : ℝ) / 4 := by
        rw [norm_minDisp_eq_torusDist]
        have h1 := pow_le_pow_left₀ (torusDist_nonneg x y) (torusDist_le_half_sqrt x y) 2
        rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg d), show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
      have h1 : ‖minDisp x y‖ ^ 2 / (2 * κ) ≤ ((d : ℝ) / 4) / (2 * κ) :=
        div_le_div_of_nonneg_right hdist (by positivity)
      rw [show ((d : ℝ) / 4) / (2 * κ) = (d : ℝ) / (8 * κ) by ring] at h1
      exact h1.trans (le_max_left _ _)
  linarith

/-- A Moreau–Yosida minimizer attains `moreauYosida φ κ x` without prior boundedness
assumptions. -/
theorem IsMoreauMinimizer.moreauYosida_eq {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hb : IsMoreauMinimizer φ κ x b) :
    φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ) = moreauYosida φ κ x := by
  rw [moreauYosida_apply]
  refine eq_comm.mp (le_antisymm ?_ ?_)
  · refine csInf_le ⟨φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ), ?_⟩ ⟨b, rfl⟩
    rintro _ ⟨v, rfl⟩
    exact hb v
  · refine le_csInf ⟨φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ), b, rfl⟩ ?_
    rintro _ ⟨v, rfl⟩
    exact hb v

/-- Characterization of `IsMoreauMinimizer` via attainment of `moreauYosida φ κ x` when `φ` is
bounded below and `0 < κ`. -/
theorem isMoreauMinimizer_iff_eq_moreauYosida {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hbdd : BddBelow (Set.range φ)) (hκ : 0 < κ) :
    IsMoreauMinimizer φ κ x b ↔
      φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ) = moreauYosida φ κ x :=
  ⟨fun hb ↦ hb.moreauYosida_eq,
    fun heq v ↦ heq.le.trans (moreauYosida_le_add_div hbdd hκ x v)⟩

/-- Canonical selector `b_κ[x]` choosing a Moreau–Yosida minimizer when one exists (else `0`). -/
noncomputable def moreauMinimizer (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ b : EuclideanSpace ℝ (Fin d), IsMoreauMinimizer φ κ x b then h.choose else 0

/-- Proximal subgradient `p_κ = κ⁻¹ (-b)^⊤` associated to a Moreau–Yosida displacement `b`. -/
noncomputable def moreauSubgrad (b : EuclideanSpace ℝ (Fin d)) (κ : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (1 / κ) • rowVec (-b)

lemma moreauSubgrad_def (b : EuclideanSpace ℝ (Fin d)) (κ : ℝ) :
    moreauSubgrad b κ = (1 / κ) • rowVec (-b) := rfl

@[simp, grind =]
lemma moreauSubgrad_apply (b : EuclideanSpace ℝ (Fin d)) (κ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    moreauSubgrad b κ w = -(⟪b, w⟫_ℝ / κ) := by
  simp only [moreauSubgrad_def, smul_apply, rowVec_neg, neg_apply, rowVec_apply, smul_eq_mul]; ring

/-- Existence of a Moreau–Yosida minimizer `b` for any lower semicontinuous `φ` and `κ > 0`. -/
theorem exists_isMoreauMinimizer_of_lsc {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hφ : LowerSemicontinuous φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    ∃ b : EuclideanSpace ℝ (Fin d), IsMoreauMinimizer φ κ x b := by
  obtain ⟨m, hm⟩ := bddBelow_range_of_lsc hφ
  set R : ℝ := Real.sqrt (2 * κ * (max (φ x - m) 0 + 1))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hlsc_obj : LowerSemicontinuous
      (fun v : EuclideanSpace ℝ (Fin d) ↦ φ (torusShift x v) + ‖v‖ ^ 2 / (2 * κ)) :=
    (hφ.comp (continuous_const.add Dynamics.continuous_toUnitAddTorus)).add
      ((continuous_norm.pow 2).div_const _).lowerSemicontinuous
  obtain ⟨b, _, hb_min⟩ :=
    (hlsc_obj.lowerSemicontinuousOn (Metric.closedBall 0 R)).exists_isMinOn
      ⟨0, mem_closedBall_self hR⟩ (isCompact_closedBall 0 R)
  refine ⟨b, fun v ↦ ?_⟩
  by_cases hv : v ∈ Metric.closedBall 0 R
  · exact hb_min hv
  · have hv_gt : R < ‖v‖ := by simpa [mem_closedBall, dist_zero_right] using hv
    have hsq : R ^ 2 < ‖v‖ ^ 2 := pow_lt_pow_left₀ hv_gt hR two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hdiv : max (φ x - m) 0 + 1 < ‖v‖ ^ 2 / (2 * κ) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hb_le0 : φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ) ≤ φ x := by
      simpa using hb_min (mem_closedBall_self hR)
    linarith [hm ⟨torusShift x v, rfl⟩, le_max_left (φ x - m) 0]

/-- For lower semicontinuous `φ` and `κ > 0`, `moreauMinimizer φ κ x` is a Moreau minimizer. -/
theorem isMoreauMinimizer_moreauMinimizer_of_lsc {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hφ : LowerSemicontinuous φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    IsMoreauMinimizer φ κ x (moreauMinimizer φ κ x) := by
  classical
  have hex := exists_isMoreauMinimizer_of_lsc hφ hκ x
  dsimp only [moreauMinimizer]
  split_ifs
  exact hex.choose_spec

/-- Existence of a Moreau–Yosida minimizer `b` for any `K`-Lipschitz `φ` and `κ > 0`. -/
theorem exists_isMoreauMinimizer_of_isTorusLipschitz {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    ∃ b : EuclideanSpace ℝ (Fin d), IsMoreauMinimizer φ κ x b :=
  exists_isMoreauMinimizer_of_lsc hφ.continuous.lowerSemicontinuous hκ x

/-- For `K`-Lipschitz `φ` and `κ > 0`, `moreauMinimizer φ κ x` is a Moreau minimizer. -/
theorem isMoreauMinimizer_moreauMinimizer_of_isTorusLipschitz
    {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    IsMoreauMinimizer φ κ x (moreauMinimizer φ κ x) :=
  isMoreauMinimizer_moreauMinimizer_of_lsc hφ.continuous.lowerSemicontinuous hκ x

/-- Explicit displacement constant `C₁ = 2 * K` for Moreau–Yosida minimizers of `K`-Lipschitz
functions. -/
def moreauDispConst (K : ℝ) : ℝ := 2 * K

lemma moreauDispConst_def (K : ℝ) : moreauDispConst K = 2 * K := rfl

/-- Quantitative `O(κ)` displacement bound `‖b‖ ≤ 2 * K * κ` for Moreau–Yosida minimizers of
`K`-Lipschitz `φ`. -/
theorem norm_le_two_mul_mul_of_isMoreauMinimizer {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (hb : IsMoreauMinimizer φ κ x b) :
    ‖b‖ ≤ 2 * K * κ := by
  have h0 := hb 0
  simp only [torusShift_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at h0
  have hlip_b : φ x - φ (torusShift x b) ≤ K * ‖b‖ :=
    (le_abs_self _).trans ((hφ.2 x (torusShift x b)).trans
      (mul_le_mul_of_nonneg_left (torusDist_torusShift_le x b) hφ.1))
  have hdiv : ‖b‖ ^ 2 / (2 * κ) ≤ K * ‖b‖ := by linarith
  rw [div_le_iff₀ (by positivity)] at hdiv
  rcases eq_or_lt_of_le (norm_nonneg b) with hb0 | hb_pos
  · rw [← hb0]; have := hφ.1; positivity
  · nlinarith

/-- Quantitative `O(κ)` displacement bound `‖b‖ ≤ moreauDispConst K * κ` for Moreau–Yosida
minimizers of `K`-Lipschitz `φ`. -/
theorem norm_le_moreauDispConst_mul {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (hb : IsMoreauMinimizer φ κ x b) :
    ‖b‖ ≤ moreauDispConst K * κ := by
  rw [moreauDispConst_def]
  exact norm_le_two_mul_mul_of_isMoreauMinimizer hφ hκ hb

/-- Specialization of `norm_le_moreauDispConst_mul` to `moreauMinimizer φ κ x`. -/
theorem norm_moreauMinimizer_le_mul {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    ‖moreauMinimizer φ κ x‖ ≤ moreauDispConst K * κ :=
  norm_le_moreauDispConst_mul hφ hκ
    (isMoreauMinimizer_moreauMinimizer_of_isTorusLipschitz hφ hκ x)

/-- Existential `O(κ)` Moreau–Yosida displacement bound with constant `C₁ = 2 * K`. -/
theorem exists_C1_norm_le_mul_of_lipschitz {φ : UnitAddTorus (Fin d) → ℝ} {K : ℝ}
    (hφ : IsTorusLipschitz K φ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ κ : ℝ, 0 < κ → ∀ (x : UnitAddTorus (Fin d))
      (b : EuclideanSpace ℝ (Fin d)), IsMoreauMinimizer φ κ x b → ‖b‖ ≤ C₁ * κ :=
  ⟨moreauDispConst K, by rw [moreauDispConst_def]; have := hφ.1; positivity,
    fun _ hκ _ _ hb ↦ norm_le_moreauDispConst_mul hφ hκ hb⟩

/-- Explicit approximation constant `C₂ = K² / 2` for the Moreau–Yosida transform. -/
noncomputable def moreauApproxConst (K : ℝ) : ℝ := (1 / 2 : ℝ) * K ^ 2

lemma moreauApproxConst_def (K : ℝ) : moreauApproxConst K = (1 / 2 : ℝ) * K ^ 2 := rfl

/-- Uniform `O(κ)` approximation `|φ x - moreauYosida φ κ x| ≤ moreauApproxConst K * κ`. -/
theorem abs_sub_moreauYosida_le {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    |φ x - moreauYosida φ κ x| ≤ moreauApproxConst K * κ := by
  obtain ⟨b, hb⟩ := exists_isMoreauMinimizer_of_isTorusLipschitz hφ hκ x
  have hb_eq : φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ) = moreauYosida φ κ x := hb.moreauYosida_eq
  have hb0 := hb 0
  simp only [torusShift_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at hb0
  have hnonneg : 0 ≤ φ x - moreauYosida φ κ x := by linarith
  have hlip_b : φ x - φ (torusShift x b) ≤ K * ‖b‖ :=
    (le_abs_self _).trans ((hφ.2 x (torusShift x b)).trans
      (mul_le_mul_of_nonneg_left (torusDist_torusShift_le x b) hφ.1))
  have hcomp_sq : 0 ≤ (‖b‖ - K * κ) ^ 2 / (2 * κ) := by positivity
  have hid :
      (1 / 2 : ℝ) * K ^ 2 * κ - (K * ‖b‖ - ‖b‖ ^ 2 / (2 * κ)) =
        (‖b‖ - K * κ) ^ 2 / (2 * κ) := by field_simp [hκ.ne']; ring
  rw [abs_of_nonneg hnonneg, moreauApproxConst_def]
  linarith

/-- If `φ` is `K`-Lipschitz on `UnitAddTorus (Fin d)` and `κ > 0`, then `moreauYosida φ κ` is
also `K`-Lipschitz on `UnitAddTorus (Fin d)`. -/
theorem isTorusLipschitz_moreauYosida {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) :
    IsTorusLipschitz K (moreauYosida φ κ) := by
  have hbdd := bddBelow_range_of_lsc hφ.continuous.lowerSemicontinuous
  refine ⟨hφ.1, fun x y ↦ ?_⟩
  suffices hstep : ∀ a c : UnitAddTorus (Fin d),
      moreauYosida φ κ c - moreauYosida φ κ a ≤ K * torusDist a c from
    abs_sub_le_iff.mpr ⟨by simpa [torusDist_comm] using hstep y x, hstep x y⟩
  intro a c
  obtain ⟨b, hb⟩ := exists_isMoreauMinimizer_of_isTorusLipschitz hφ hκ a
  have hb_eq : φ (torusShift a b) + ‖b‖ ^ 2 / (2 * κ) = moreauYosida φ κ a := hb.moreauYosida_eq
  have hc_le := moreauYosida_le_add_div hbdd hκ c b
  calc
    moreauYosida φ κ c - moreauYosida φ κ a
      ≤ φ (torusShift c b) - φ (torusShift a b) := by linarith
    _ ≤ |φ (torusShift c b) - φ (torusShift a b)| := le_abs_self _
    _ ≤ K * torusDist (torusShift c b) (torusShift a b) := hφ.2 _ _
    _ = K * torusDist a c := by rw [torusDist_torusShift_right, torusDist_comm]

/-- Proximal subgradient inclusion: `moreauSubgrad b κ ∈ proximalSubdiff φ (torusShift x b)`
whenever `0 < κ` and `IsMoreauMinimizer φ κ x b`. -/
theorem moreauSubgrad_mem_proximalSubdiff {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hκ : 0 < κ) (hb : IsMoreauMinimizer φ κ x b) :
    moreauSubgrad b κ ∈ proximalSubdiff φ (torusShift x b) := by
  refine ⟨1, one_pos, 1 / (2 * κ), by positivity, fun w _ ↦ ?_⟩
  have hle := hb (b + w)
  rw [← torusShift_add] at hle
  have hquad :
      ‖b‖ ^ 2 / (2 * κ) - ‖b + w‖ ^ 2 / (2 * κ) =
        moreauSubgrad b κ w - (1 / (2 * κ)) * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, moreauSubgrad_apply]; field_simp [hκ.ne']; ring
  linarith

/-- Specialization of `moreauSubgrad_mem_proximalSubdiff` to `moreauMinimizer φ κ x`. -/
theorem moreauSubgrad_moreauMinimizer_mem_proximalSubdiff
    {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hφ : LowerSemicontinuous φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    moreauSubgrad (moreauMinimizer φ κ x) κ ∈
      proximalSubdiff φ (torusShift x (moreauMinimizer φ κ x)) :=
  moreauSubgrad_mem_proximalSubdiff hκ (isMoreauMinimizer_moreauMinimizer_of_lsc hφ hκ x)

/-- Norm bound `‖moreauSubgrad b κ‖ ≤ K` for any Moreau–Yosida minimizer `b` of `K`-Lipschitz
`φ`. -/
theorem norm_moreauSubgrad_le {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (hb : IsMoreauMinimizer φ κ x b) :
    ‖moreauSubgrad b κ‖ ≤ K :=
  norm_le_of_mem_hadamardSubdiff hφ
    (proximalSubdiff_subset_hadamardSubdiff φ (torusShift x b)
      (moreauSubgrad_mem_proximalSubdiff hκ hb))

/-- Specialization of `norm_moreauSubgrad_le` to `moreauMinimizer φ κ x`. -/
theorem norm_moreauSubgrad_moreauMinimizer_le {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    ‖moreauSubgrad (moreauMinimizer φ κ x) κ‖ ≤ K :=
  norm_moreauSubgrad_le hφ hκ
    (isMoreauMinimizer_moreauMinimizer_of_isTorusLipschitz hφ hκ x)

/-- Quadratic upper Taylor inequality for `moreauYosida φ κ` at any Moreau–Yosida minimizer `b`. -/
theorem moreauYosida_torusShift_le {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hκ : 0 < κ) (hb : IsMoreauMinimizer φ κ x b) (w : EuclideanSpace ℝ (Fin d)) :
    moreauYosida φ κ (torusShift x w) ≤
      moreauYosida φ κ x + moreauSubgrad b κ w + ‖w‖ ^ 2 / (2 * κ) := by
  have hb_eq : φ (torusShift x b) + ‖b‖ ^ 2 / (2 * κ) = moreauYosida φ κ x := hb.moreauYosida_eq
  have hle := moreauYosida_le_add_div hb.bddBelow_range hκ (torusShift x w) (b - w)
  rw [torusShift_sub_cancel] at hle
  have hquad :
      ‖b - w‖ ^ 2 / (2 * κ) =
        ‖b‖ ^ 2 / (2 * κ) + moreauSubgrad b κ w + ‖w‖ ^ 2 / (2 * κ) := by
    rw [norm_sub_sq_real, moreauSubgrad_apply]; field_simp [hκ.ne']; ring
  linarith

/-- Specialization of `moreauYosida_torusShift_le` to `moreauMinimizer φ κ x`. -/
theorem moreauYosida_torusShift_le_moreauMinimizer
    {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hφ : LowerSemicontinuous φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    moreauYosida φ κ (torusShift x w) ≤
      moreauYosida φ κ x + moreauSubgrad (moreauMinimizer φ κ x) κ w + ‖w‖ ^ 2 / (2 * κ) :=
  moreauYosida_torusShift_le hκ (isMoreauMinimizer_moreauMinimizer_of_lsc hφ hκ x) w

end MoreauYosida


end Papers.arxiv_2506_21373
