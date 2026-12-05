module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Shumo Cui, Kailiang Wu, Tao
   Xiong, Baoyue Yu, "Bound-Preserving WENO Schemes for Temple-class systems", arXiv:2510.04123,
   https://arxiv.org/abs/2510.04123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04123.Models

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasibility of Bound-Preserving Schemes on Fixed and Moving Meshes

Formalizes Section 2 of `arXiv:2510.04123`: convexity of `Ω₁` and `Ω₂`, nonconvexity of `Ω`,
impossibility of conservative consistent bound-preserving schemes on a fixed mesh under strict
CFL `< 1` (plus a CFL `= 1` counterexample), and impossibility on a moving mesh when `c ≠ v`
under exact volume flux `-c` (plus an off-diagonal flux witness showing necessity).

## Main declarations

* `Papers.arxiv_2510_04123.convex_omega1`, `Papers.arxiv_2510_04123.convex_omega2`,
  `Papers.arxiv_2510_04123.not_convex_omega_of_exists`: convexity of `Ω₁` and `Ω₂` (via
  `TauCeti.convexOn_realPerspective`) and nonconvexity of `Ω` (via
  `TauCeti.strictConvex_realPerspective_of_ne`), together with `convex_omega_counterexample` and
  non-degenerate `vMin < vMax` witnesses `not_convex_omega_arzPos` and
  `not_convex_omega_sedimentation`.
* `Papers.arxiv_2510_04123.fixedMeshStep`, `Papers.arxiv_2510_04123.riemannData`,
  `Papers.arxiv_2510_04123.IsConsistentTwoPointFlux`: fixed-mesh two-point schemes and Riemann
  initial data.
* `Papers.arxiv_2510_04123.contradiction_at_cfl_one_counterexample`: CFL `= 1` counterexample
  for `arzPosLaw` preserving `I^G ∩ {φ > 0}`.
* `Papers.arxiv_2510_04123.fixed_mesh_vmax_destroyed`,
  `Papers.arxiv_2510_04123.fixed_mesh_bp_impossible`: sharp fixed-mesh impossibility and
  destruction of `vMax` under `0 < dt * vDag / dx < 1` and `StrictMonoOn` of
  `φ ↦ y(vDag, φ) / φ`, instantiated for `arzPosLaw`, `arzZeroLaw`, and `sedimentationLaw`.
* `Papers.arxiv_2510_04123.movingMeshStep`, `Papers.arxiv_2510_04123.curvRiemannData`,
  `Papers.arxiv_2510_04123.IsConsistentTwoPointCurvFlux`,
  `Papers.arxiv_2510_04123.moving_mesh_bp_impossible_of_flux_ne`,
  `Papers.arxiv_2510_04123.moving_mesh_bp_impossible_of_const_mesh_speed`,
  `Papers.arxiv_2510_04123.exists_offdiag_flux_preserving_omega`: impossibility of stable BP
  moving-mesh schemes with constant speed `c ≠ vDag` and exact volume flux `-c`.

## Source correspondence

* `paper.tex:394-440` (`\label{contradiction}`, `\eqref{equal}`, Figure `\ref{z_curves}`):
  `fixedMeshStep`, `riemannData`, `IsConsistentTwoPointFlux`,
  `contradiction_at_cfl_one_counterexample`, `fixedMeshStep_riemann_midpoint`,
  `fixed_mesh_vmax_destroyed`, `fixed_mesh_bp_impossible`. Note that the proof in `paper.tex:437`
  requires monotonicity of `φ ↦ y(vDag, φ) / φ` (shown in Figure `\ref{z_curves}` and satisfied
  by ARZ and Sedimentation), recorded explicitly as `StrictMonoOn`.
* `paper.tex:479-518`: `convex_omega1`, `convex_omega2`,
  `not_convex_omega_of_exists`, `not_convex_omega_of_eq`, `not_convex_omega_arzPos`,
  `not_convex_omega_sedimentation`, `convex_omega_counterexample`.
* `paper.tex:520-563` (`\label{infeasible}`, `\eqref{90}`, `\eqref{76}`): `movingMeshStep`,
  `curvRiemannData`, `IsConsistentTwoPointCurvFlux`, `moving_mesh_bp_impossible_of_flux_ne`,
  `moving_mesh_bp_impossible_of_const_mesh_speed`, `offdiag_flux_preserves_omega`,
  `exists_offdiag_flux_preserving_omega`.

## Formalization Notes

* `paper.tex:406` states the fixed-mesh impossibility for `0 < Δt_n v† / Δx ≤ 1` without
  requiring `U_L ≠ U_R` or strict inequality `< 1`; at `Δt v† / Δx = 1` the consistent two-point
  upwind scheme preserves `I^G ∩ {φ > 0}` (`contradiction_at_cfl_one_counterexample`). The sharp
  repair requires `0 < dt * vDag / dx < 1`, `UL.1 ≠ UR.1`, and `StrictMonoOn` of
  `φ ↦ y(vDag, φ) / φ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04123

open Set

/-! ### 1. Convexity of Ω₁, Ω₂ and Nonconvexity of Ω -/

/-- The curvilinear invariant domain `omega1` is convex when `0 ≤ ε`. -/
theorem convex_omega1 {ε kMin kMax : ℝ} (hε : 0 ≤ ε) :
    Convex ℝ (omega1 ε kMin kMax) := by
  intro U₀ hU₀ U₁ hU₁ a b ha hb hab
  have hx₀ : 0 < U₀.1 := fst_pos_of_mem_omega1 hε hU₀
  have hx₁ : 0 < U₁.1 := fst_pos_of_mem_omega1 hε hU₁
  rw [mem_omega1_iff] at hU₀ hU₁ ⊢
  have hJ₀ : 0 < U₀.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hU₀.1
  have hJ₁ : 0 < U₁.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hU₁.1
  have hJ_gt : ε < a * U₀.2.2 + b * U₁.2.2 := by
    rw [← curvJ_def U₀, ← curvJ_def U₁]
    exact convex_Ioi ε hU₀.1 hU₁.1 ha hb hab
  have hJ : ε < curvJ (a • U₀ + b • U₁) := by
    rw [curvJ_def]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact hJ_gt
  have hJpos : 0 < a * U₀.2.2 + b * U₁.2.2 := hε.trans_lt hJ_gt
  have hx : 0 < a * U₀.1 + b * U₁.1 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · positivity
  refine ⟨hJ, ?_, ?_⟩
  · let w₀ : ℝ := a * U₀.2.2 / (a * U₀.2.2 + b * U₁.2.2)
    let w₁ : ℝ := b * U₁.2.2 / (a * U₀.2.2 + b * U₁.2.2)
    have hw₀ : 0 ≤ w₀ := div_nonneg (mul_nonneg ha hJ₀.le) hJpos.le
    have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg hb hJ₁.le) hJpos.le
    have hw_sum : w₀ + w₁ = 1 := by dsimp only [w₀, w₁]; rw [← add_div, div_self hJpos.ne']
    have hφ_eq : curvPhi (a • U₀ + b • U₁) = w₀ * curvPhi U₀ + w₁ * curvPhi U₁ := by
      rw [curvPhi_def, curvPhi_def, curvPhi_def]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      dsimp only [w₀, w₁]
      field_simp [hJ₀.ne', hJ₁.ne', hJpos.ne']
    rw [hφ_eq]
    exact convex_Ioo 0 1 hU₀.2.1 hU₁.2.1 hw₀ hw₁ hw_sum
  · let t₀ : ℝ := a * U₀.1 / (a * U₀.1 + b * U₁.1)
    let t₁ : ℝ := b * U₁.1 / (a * U₀.1 + b * U₁.1)
    have ht₀ : 0 ≤ t₀ := div_nonneg (mul_nonneg ha hx₀.le) hx.le
    have ht₁ : 0 ≤ t₁ := div_nonneg (mul_nonneg hb hx₁.le) hx.le
    have ht_sum : t₀ + t₁ = 1 := by dsimp only [t₀, t₁]; rw [← add_div, div_self hx.ne']
    have hk_eq : curvK (a • U₀ + b • U₁) = t₀ * curvK U₀ + t₁ * curvK U₁ := by
      rw [curvK_def, curvK_def, curvK_def]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      dsimp only [t₀, t₁]
      field_simp [hx₀.ne', hx₁.ne', hx.ne']
    rw [hk_eq]
    exact convex_Icc kMin kMax hU₀.2.2 hU₁.2.2 ht₀ ht₁ ht_sum

/-- The curvilinear invariant domain `omega2` is convex when `0 ≤ ε` and
`vMin ∈ M.vBoundDomain`. -/
theorem convex_omega2 (M : TempleLaw) {ε vMin : ℝ} (hε : 0 ≤ ε)
    (hvMin : vMin ∈ M.vBoundDomain) : Convex ℝ (omega2 M ε vMin) := by
  intro U₀ hU₀ U₁ hU₁ a b ha hb hab
  rw [mem_omega2_iff] at hU₀ hU₁ ⊢
  have hpersp := TauCeti.convexOn_realPerspective (M.convex_yFn vMin hvMin)
  have hJ₀ : 0 < U₀.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hU₀.1
  have hJ₁ : 0 < U₁.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hU₁.1
  have hJ_gt : ε < a * U₀.2.2 + b * U₁.2.2 := by
    rw [← curvJ_def U₀, ← curvJ_def U₁]
    exact convex_Ioi ε hU₀.1 hU₁.1 ha hb hab
  have hJ : ε < curvJ (a • U₀ + b • U₁) := by
    rw [curvJ_def]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact hJ_gt
  have hJpos : 0 < (a • U₀ + b • U₁).2.2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact hε.trans_lt hJ_gt
  have hp₀ : (U₀.1, U₀.2.2) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ M.phiDomain} :=
    ⟨hJ₀, by simpa [smul_eq_mul, inv_mul_eq_div, curvPhi_def] using hU₀.2.1⟩
  have hp₁ : (U₁.1, U₁.2.2) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ M.phiDomain} :=
    ⟨hJ₁, by simpa [smul_eq_mul, inv_mul_eq_div, curvPhi_def] using hU₁.2.1⟩
  have hcomb : a • (U₀.1, U₀.2.2) + b • (U₁.1, U₁.2.2) =
      ((a • U₀ + b • U₁).1, (a • U₀ + b • U₁).2.2) := by
    ext <;> simp [smul_eq_mul]
  have hp_mem := hpersp.1 hp₀ hp₁ ha hb hab
  rw [hcomb] at hp_mem
  have hphi : curvPhi (a • U₀ + b • U₁) ∈ M.phiDomain := by
    simpa [smul_eq_mul, inv_mul_eq_div, curvPhi_def] using hp_mem.2
  have hineq := hpersp.2 hp₀ hp₁ ha hb hab
  rw [hcomb] at hineq
  have hp_pos : 0 < ((a • U₀ + b • U₁).1, (a • U₀ + b • U₁).2.2).2 := hJpos
  have hp₀_pos : 0 < (U₀.1, U₀.2.2).2 := hJ₀
  have hp₁_pos : 0 < (U₁.1, U₁.2.2).2 := hJ₁
  simp only [smul_eq_mul] at hineq
  rw [TauCeti.realPerspective_of_pos _ hp_pos, TauCeti.realPerspective_of_pos _ hp₀_pos,
    TauCeti.realPerspective_of_pos _ hp₁_pos] at hineq
  have hy₀ : U₀.2.2 * M.yFn vMin (U₀.2.2⁻¹ • U₀.1) ≤ U₀.2.1 := by
    have h0 := hU₀.2.2
    rw [curvV_def, M.le_vFn_iff hU₀.2.1, curvY_def, le_div_iff₀ hJ₀] at h0
    rw [show U₀.2.2⁻¹ • U₀.1 = curvPhi U₀ by rw [curvPhi_def, smul_eq_mul, inv_mul_eq_div]]
    linarith
  have hy₁ : U₁.2.2 * M.yFn vMin (U₁.2.2⁻¹ • U₁.1) ≤ U₁.2.1 := by
    have h1 := hU₁.2.2
    rw [curvV_def, M.le_vFn_iff hU₁.2.1, curvY_def, le_div_iff₀ hJ₁] at h1
    rw [show U₁.2.2⁻¹ • U₁.1 = curvPhi U₁ by rw [curvPhi_def, smul_eq_mul, inv_mul_eq_div]]
    linarith
  have hy_bound : (a • U₀ + b • U₁).2.2 *
      M.yFn vMin (curvPhi (a • U₀ + b • U₁)) ≤ (a • U₀ + b • U₁).2.1 := by
    have hrhs : a * (U₀.2.2 * M.yFn vMin (U₀.2.2⁻¹ • U₀.1)) +
        b * (U₁.2.2 * M.yFn vMin (U₁.2.2⁻¹ • U₁.1)) ≤ (a • U₀ + b • U₁).2.1 := by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hy₀ ha) (mul_le_mul_of_nonneg_left hy₁ hb)
    have hleft : (a • U₀ + b • U₁).2.2 * M.yFn vMin (curvPhi (a • U₀ + b • U₁)) =
        (a • U₀ + b • U₁).2.2 *
          M.yFn vMin ((a • U₀ + b • U₁).2.2⁻¹ • (a • U₀ + b • U₁).1) := by
      rw [curvPhi_def, smul_eq_mul, inv_mul_eq_div]
    rw [hleft]
    exact hineq.trans hrhs
  refine ⟨hJ, hphi, ?_⟩
  rw [curvV_def, M.le_vFn_iff hphi, curvY_def, le_div_iff₀ hJpos]
  linarith

/-- When `vMax` is non-binding for `arzPosLaw 1 1`, `omega` coincides with `omega1` and is
therefore convex. -/
theorem convex_omega_counterexample :
    Convex ℝ (omega (arzPosLaw 1 1 zero_lt_one zero_lt_one) (1 / 100) 1 2 0 10) := by
  let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
  have heq : omega M (1 / 100) 1 2 0 10 = omega1 (1 / 100) 1 2 := by
    refine Subset.antisymm (omega_subset_omega1 M _ _ _ _ _) fun U hU ↦ ?_
    rw [mem_omega1_iff] at hU
    rw [mem_omega_iff]
    have hJ : 0 < curvJ U := by linarith [hU.1]
    have hv : curvV M U = curvK U - curvPhi U := by
      rw [curvV_def, arzPosLaw_vFn, curvY_div_curvPhi hJ.ne', div_self one_ne_zero, one_mul,
        Real.rpow_one]
    refine ⟨hU.1, hU.2.1, hU.2.2, ?_⟩
    rw [hv]
    exact ⟨by linarith [hU.2.1.2, hU.2.2.1], by linarith [hU.2.1.1, hU.2.2.2]⟩
  change Convex ℝ (omega M (1 / 100) 1 2 0 10)
  rw [heq]
  exact convex_omega1 (by norm_num)

/-- Non-vacuity witness for `convex_omega_counterexample`. -/
theorem convex_omega_counterexample_nonempty :
    (omega (arzPosLaw 1 1 zero_lt_one zero_lt_one) (1 / 100) 1 2 0 10).Nonempty := by
  refine ⟨mkCurvState 1 (1 / 2) (3 / 4), ?_⟩
  rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
    curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero, arzPosLaw_vFn]
  norm_num

private lemma smul_add_smul_not_mem_omega (M : TempleLaw) {ε kMin kMax vMin vMax : ℝ}
    (hε : 0 ≤ ε) (hvMax : vMax ∈ M.vDomain) {U₀ U₁ : ℝ × ℝ × ℝ}
    (hU₀ : U₀ ∈ omega M ε kMin kMax vMin vMax)
    (hU₁ : U₁ ∈ omega M ε kMin kMax vMin vMax)
    (hv₀ : curvV M U₀ = vMax) (hv₁ : curvV M U₁ = vMax) (hφ : curvPhi U₀ ≠ curvPhi U₁)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • U₀ + b • U₁ ∉ omega M ε kMin kMax vMin vMax := by
  intro hU
  have hU1 := omega_subset_omega1 M ε kMin kMax vMin vMax hU
  have hU_mem := (mem_omega_iff _ _ _ _ _ _ _).mp hU
  have hU₀_mem := (mem_omega_iff _ _ _ _ _ _ _).mp hU₀
  have hU₁_mem := (mem_omega_iff _ _ _ _ _ _ _).mp hU₁
  have hJ₀ : 0 < U₀.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hU₀_mem.1
  have hJ₁ : 0 < U₁.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hU₁_mem.1
  have hJ : 0 < (a • U₀ + b • U₁).2.2 := by rw [← curvJ_def]; exact hε.trans_lt hU_mem.1
  have hphi₀ : curvPhi U₀ ∈ M.phiDomain := M.Ioo_subset_phiDomain hU₀_mem.2.1
  have hphi₁ : curvPhi U₁ ∈ M.phiDomain := M.Ioo_subset_phiDomain hU₁_mem.2.1
  have hphiU : curvPhi (a • U₀ + b • U₁) ∈ M.phiDomain :=
    M.Ioo_subset_phiDomain ((mem_omega1_iff _ _ _ _).mp hU1).2.1
  have hp₀ : (U₀.1, U₀.2.2) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ M.phiDomain} :=
    ⟨hJ₀, by simpa [smul_eq_mul, inv_mul_eq_div, curvPhi_def] using hphi₀⟩
  have hp₁ : (U₁.1, U₁.2.2) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ M.phiDomain} :=
    ⟨hJ₁, by simpa [smul_eq_mul, inv_mul_eq_div, curvPhi_def] using hphi₁⟩
  have hpne : (U₀.2.2)⁻¹ • U₀.1 ≠ (U₁.2.2)⁻¹ • U₁.1 := by
    simpa [smul_eq_mul, inv_mul_eq_div, curvPhi_def] using hφ
  have hstrict := TauCeti.strictConvex_realPerspective_of_ne (M.strictConvex_yFn vMax hvMax)
    hp₀ hp₁ hpne ha hb hab
  have hcomb : a • (U₀.1, U₀.2.2) + b • (U₁.1, U₁.2.2) =
      ((a • U₀ + b • U₁).1, (a • U₀ + b • U₁).2.2) := by
    ext <;> simp [smul_eq_mul]
  have hp_pos : 0 < ((a • U₀ + b • U₁).1, (a • U₀ + b • U₁).2.2).2 := hJ
  have hp₀_pos : 0 < (U₀.1, U₀.2.2).2 := hJ₀
  have hp₁_pos : 0 < (U₁.1, U₁.2.2).2 := hJ₁
  rw [hcomb, TauCeti.realPerspective_of_pos _ hp_pos, TauCeti.realPerspective_of_pos _ hp₀_pos,
    TauCeti.realPerspective_of_pos _ hp₁_pos] at hstrict
  have hy₀ : U₀.2.2 * M.yFn vMax (U₀.2.2⁻¹ • U₀.1) = U₀.2.1 := by
    have h0 := hv₀
    rw [curvV_def, M.vFn_eq_iff hphi₀, curvY_def] at h0
    rw [show U₀.2.2⁻¹ • U₀.1 = curvPhi U₀ by rw [curvPhi_def, smul_eq_mul, inv_mul_eq_div],
      ← h0, mul_div_cancel₀ _ hJ₀.ne']
  have hy₁ : U₁.2.2 * M.yFn vMax (U₁.2.2⁻¹ • U₁.1) = U₁.2.1 := by
    have h1 := hv₁
    rw [curvV_def, M.vFn_eq_iff hphi₁, curvY_def] at h1
    rw [show U₁.2.2⁻¹ • U₁.1 = curvPhi U₁ by rw [curvPhi_def, smul_eq_mul, inv_mul_eq_div],
      ← h1, mul_div_cancel₀ _ hJ₁.ne']
  rw [hy₀, hy₁] at hstrict
  have hyU : (a • U₀ + b • U₁).2.1 ≤ (a • U₀ + b • U₁).2.2 *
      M.yFn vMax ((a • U₀ + b • U₁).2.2⁻¹ • (a • U₀ + b • U₁).1) := by
    have hvU := hU_mem.2.2.2.2
    rw [curvV_def, M.vFn_le_iff hphiU, curvY_def, div_le_iff₀ hJ] at hvU
    rw [show (a • U₀ + b • U₁).2.2⁻¹ • (a • U₀ + b • U₁).1 = curvPhi (a • U₀ + b • U₁) by
      rw [curvPhi_def, smul_eq_mul, inv_mul_eq_div]]
    linarith
  have hrhs : a * U₀.2.1 + b * U₁.2.1 = (a • U₀ + b • U₁).2.1 := by simp [smul_eq_mul]
  linarith

/-- If two points in `omega` attain the upper velocity bound `vMax ∈ M.vDomain` at distinct
densities `φ`, then `omega` is not convex. -/
theorem not_convex_omega_of_exists (M : TempleLaw) {ε kMin kMax vMin vMax : ℝ} (hε : 0 ≤ ε)
    (hvMax : vMax ∈ M.vDomain) {U₀ U₁ : ℝ × ℝ × ℝ}
    (hU₀ : U₀ ∈ omega M ε kMin kMax vMin vMax)
    (hU₁ : U₁ ∈ omega M ε kMin kMax vMin vMax)
    (hv₀ : curvV M U₀ = vMax) (hv₁ : curvV M U₁ = vMax) (hφ : curvPhi U₀ ≠ curvPhi U₁) :
    ¬ Convex ℝ (omega M ε kMin kMax vMin vMax) := by
  intro hconv
  exact smul_add_smul_not_mem_omega M hε hvMax hU₀ hU₁ hv₀ hv₁ hφ
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (hconv hU₀ hU₁ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num))

/-- Degenerate `vMin = vMax` nonconvexity criterion for `omega`. -/
theorem not_convex_omega_of_eq (M : TempleLaw) {ε kMin kMax vEq : ℝ} (hε : 0 ≤ ε)
    (hv : vEq ∈ M.vDomain) {U₀ U₁ : ℝ × ℝ × ℝ}
    (hU₀ : U₀ ∈ omega M ε kMin kMax vEq vEq)
    (hU₁ : U₁ ∈ omega M ε kMin kMax vEq vEq)
    (hφ : curvPhi U₀ ≠ curvPhi U₁) :
    ¬ Convex ℝ (omega M ε kMin kMax vEq vEq) := by
  rw [mem_omega_iff] at hU₀ hU₁
  exact not_convex_omega_of_exists M hε hv ((mem_omega_iff _ _ _ _ _ _ _).mpr hU₀)
    ((mem_omega_iff _ _ _ _ _ _ _).mpr hU₁) (le_antisymm hU₀.2.2.2.2 hU₀.2.2.2.1)
    (le_antisymm hU₁.2.2.2.2 hU₁.2.2.2.1) hφ

/-- Non-degenerate (`vMin = 0 < 1 = vMax`) nonconvexity witness for `arzPosLaw`. -/
theorem not_convex_omega_arzPos :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    ¬ Convex ℝ (omega M (1 / 100) (5 / 4) (3 / 2) 0 1) := by
  intro M hconv
  let U₀ : ℝ × ℝ × ℝ := mkCurvState 1 (1 / 4) (5 / 16)
  let U₁ : ℝ × ℝ × ℝ := mkCurvState 1 (1 / 2) (3 / 4)
  have hU₀ : U₀ ∈ omega M (1 / 100) (5 / 4) (3 / 2) 0 1 := by
    rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
      curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero, arzPosLaw_vFn]
    norm_num
  have hU₁ : U₁ ∈ omega M (1 / 100) (5 / 4) (3 / 2) 0 1 := by
    rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
      curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero, arzPosLaw_vFn]
    norm_num
  have hmid := hconv hU₀ hU₁ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • U₀ + (1 / 2 : ℝ) • U₁ = mkCurvState 1 (3 / 8) (17 / 32) := by
    simp only [U₀, U₁, mkCurvState_def]; ext <;> norm_num
  rw [hmid_eq, mem_omega_iff, curvV_mkCurvState _ one_ne_zero, arzPosLaw_vFn] at hmid
  norm_num at hmid

/-- Non-degenerate (`vMin = 1/2 < 1 = vMax`) nonconvexity witness for `sedimentationLaw`. -/
theorem not_convex_omega_sedimentation :
    ¬ Convex ℝ (omega sedimentationLaw (1 / 100) (16 / 9) 4 (1 / 2) 1) := by
  intro hconv
  let U₀ : ℝ × ℝ × ℝ := mkCurvState 1 (1 / 4) (4 / 9)
  let U₁ : ℝ × ℝ × ℝ := mkCurvState 1 (1 / 2) 2
  have hU₀ : U₀ ∈ omega sedimentationLaw (1 / 100) (16 / 9) 4 (1 / 2) 1 := by
    rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
      curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero,
      sedimentationLaw_vFn]
    norm_num
  have hU₁ : U₁ ∈ omega sedimentationLaw (1 / 100) (16 / 9) 4 (1 / 2) 1 := by
    rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
      curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero,
      sedimentationLaw_vFn]
    norm_num
  have hmid := hconv hU₀ hU₁ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • U₀ + (1 / 2 : ℝ) • U₁ = mkCurvState 1 (3 / 8) (11 / 9) := by
    simp only [U₀, U₁, mkCurvState_def]; ext <;> norm_num
  rw [hmid_eq, mem_omega_iff, curvV_mkCurvState _ one_ne_zero, sedimentationLaw_vFn] at hmid
  norm_num at hmid

/-! ### 2. Fixed-Mesh Impossibility and Velocity Blowup -/

/-- One conservative explicit step on a fixed Eulerian mesh with two-point numerical flux
`Fhat`. -/
def fixedMeshStep (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) (dt dx : ℝ)
    (U : ℤ → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  U j - (dt / dx) • (Fhat (U j) (U (j + 1)) - Fhat (U (j - 1)) (U j))

/-- Definitional expansion of `fixedMeshStep`. -/
theorem fixedMeshStep_def (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) (dt dx : ℝ)
    (U : ℤ → ℝ × ℝ) (j : ℤ) :
    fixedMeshStep Fhat dt dx U j =
      U j - (dt / dx) • (Fhat (U j) (U (j + 1)) - Fhat (U (j - 1)) (U j)) := by rfl

@[simp, grind =] lemma fixedMeshStep_apply (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) (dt dx : ℝ)
    (U : ℤ → ℝ × ℝ) (j : ℤ) :
    fixedMeshStep Fhat dt dx U j =
      U j - (dt / dx) • (Fhat (U j) (U (j + 1)) - Fhat (U (j - 1)) (U j)) := by rfl

/-- Discrete Riemann initial data `U_L` for `j ≤ S` and `U_R` for `S < j`. -/
def riemannData (UL UR : ℝ × ℝ) (S j : ℤ) : ℝ × ℝ :=
  if j ≤ S then UL else UR

/-- Definitional expansion of `riemannData`. -/
theorem riemannData_def (UL UR : ℝ × ℝ) (S j : ℤ) :
    riemannData UL UR S j = if j ≤ S then UL else UR := by rfl

@[simp, grind =] lemma riemannData_of_le {UL UR : ℝ × ℝ} {S j : ℤ} (h : j ≤ S) :
    riemannData UL UR S j = UL := by
  rw [riemannData_def]
  split_ifs
  · rfl

@[simp, grind =] lemma riemannData_of_gt {UL UR : ℝ × ℝ} {S j : ℤ} (h : S < j) :
    riemannData UL UR S j = UR := by
  rw [riemannData_def]
  split_ifs with hj
  · exact absurd (hj.trans_lt h) (lt_irrefl _)
  · rfl

/-- Consistency of a two-point numerical flux `Fhat` with the Eulerian flux `flux M`. -/
def IsConsistentTwoPointFlux (M : TempleLaw) (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) : Prop :=
  ∀ U : ℝ × ℝ, Fhat U U = flux M U

/-- Definitional expansion of `IsConsistentTwoPointFlux`. -/
theorem isConsistentTwoPointFlux_def (M : TempleLaw)
    (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsConsistentTwoPointFlux M Fhat ↔ ∀ U : ℝ × ℝ, Fhat U U = flux M U := by rfl

@[simp] lemma isConsistentTwoPointFlux_iff (M : TempleLaw)
    (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsConsistentTwoPointFlux M Fhat ↔ ∀ U : ℝ × ℝ, Fhat U U = flux M U := by rfl

/-- Counterexample at CFL `= 1`: for `arzPosLaw 1 1` with `vDag = 1`, `φ_L = 1/2 ≠ 1/4 = φ_R`,
`dt = 1`, `dx = 1`, the consistent two-point upwind flux `fun U _ ↦ flux M U` keeps every
updated cell in `globalInvariantDomain M 1 1 (kRatio UR) (kRatio UL)` with `φ > 0`. -/
theorem contradiction_at_cfl_one_counterexample (S : ℤ) :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    let UL : ℝ × ℝ := (1 / 2, 3 / 4)
    let UR : ℝ × ℝ := (1 / 4, 5 / 16)
    let Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) := fun U _ ↦ flux M U
    let U₁ := fixedMeshStep Fhat 1 1 (riemannData UL UR S)
    IsConsistentTwoPointFlux M Fhat ∧
      (1 : ℝ) * 1 / 1 = 1 ∧
      UL.1 ≠ UR.1 ∧
      M.vFn UL.1 UL.2 = 1 ∧
      M.vFn UR.1 UR.2 = 1 ∧
      ∀ j : ℤ, U₁ j ∈ globalInvariantDomain M 1 1 (kRatio UR) (kRatio UL) ∧ 0 < (U₁ j).1 := by
  intro M UL UR Fhat U₁
  have hcons : IsConsistentTwoPointFlux M Fhat := fun _ ↦ rfl
  have hvL : M.vFn UL.1 UL.2 = 1 := by simp [M, UL, arzPosLaw_vFn]; norm_num
  have hvR : M.vFn UR.1 UR.2 = 1 := by simp [M, UR, arzPosLaw_vFn]; norm_num
  have hUL_dom : UL ∈ globalInvariantDomain M 1 1 (kRatio UR) (kRatio UL) := by
    rw [mem_globalInvariantDomain_iff, kRatio_apply, kRatio_apply, hvL]; norm_num [UL, UR]
  have hUR_dom : UR ∈ globalInvariantDomain M 1 1 (kRatio UR) (kRatio UL) := by
    rw [mem_globalInvariantDomain_iff, kRatio_apply, kRatio_apply, hvR]; norm_num [UL, UR]
  refine ⟨hcons, by norm_num, by norm_num [UL, UR], hvL, hvR, fun j ↦ ?_⟩
  rcases le_or_gt j S with hj | hj
  · have hU : U₁ j = UL := by
      dsimp only [U₁]
      rw [fixedMeshStep_apply, riemannData_of_le hj, riemannData_of_le (by omega : j - 1 ≤ S)]
      simp [Fhat]
    rw [hU]; exact ⟨hUL_dom, by norm_num [UL]⟩
  · rcases eq_or_lt_of_le (by omega : S + 1 ≤ j) with rfl | hj1
    · have hU : U₁ (S + 1) = UL := by
        dsimp only [U₁]
        rw [fixedMeshStep_apply, riemannData_of_gt hj, add_sub_cancel_right,
          riemannData_of_le (le_refl S)]
        simp only [Fhat, flux_def, hvL, hvR]
        ext <;> norm_num [UL, UR]
      rw [hU]; exact ⟨hUL_dom, by norm_num [UL]⟩
    · have hU : U₁ j = UR := by
        dsimp only [U₁]
        rw [fixedMeshStep_apply, riemannData_of_gt hj, riemannData_of_gt (by omega : S < j - 1)]
        simp [Fhat]
      rw [hU]; exact ⟨hUR_dom, by norm_num [UR]⟩

/-- Midpoint identity `(1/2) • (U_S^1 + U_{S+1}^1) = λ • U_L + (1 - λ) • U_R` for any
consistent two-point fixed-mesh update of Riemann data with `v_L = v_R = vDag`. -/
theorem fixedMeshStep_riemann_midpoint (M : TempleLaw)
    (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) (UL UR : ℝ × ℝ) (S : ℤ) {dt dx vDag : ℝ}
    (hvUL : M.vFn UL.1 UL.2 = vDag) (hvUR : M.vFn UR.1 UR.2 = vDag)
    (hFhat : IsConsistentTwoPointFlux M Fhat) :
    let U₁ := fixedMeshStep Fhat dt dx (riemannData UL UR S)
    let lam : ℝ := (1 + dt * vDag / dx) / 2
    (1 / 2 : ℝ) • (U₁ S + U₁ (S + 1)) = lam • UL + (1 - lam) • UR := by
  intro U₁ lam
  have hS : U₁ S = UL - (dt / dx) • (Fhat UL UR - flux M UL) := by
    dsimp only [U₁]
    rw [fixedMeshStep_apply, riemannData_of_le (le_refl S), riemannData_of_gt (by omega),
      riemannData_of_le (by omega), hFhat UL]
  have hS1 : U₁ (S + 1) = UR - (dt / dx) • (flux M UR - Fhat UL UR) := by
    dsimp only [U₁]
    rw [fixedMeshStep_apply, riemannData_of_gt (by omega : S < S + 1),
      riemannData_of_gt (by omega : S < S + 1 + 1), add_sub_cancel_right,
      riemannData_of_le (le_refl S), hFhat UR]
  rw [hS, hS1]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, flux_fst, flux_snd, hvUL, hvUR] <;>
    dsimp only [lam] <;> ring

private lemma fixed_mesh_vmax_destroyed_core {M : TempleLaw}
    {Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)} {UL UR : ℝ × ℝ} {S : ℤ}
    {dt dx vDag : ℝ} {phiSet : Set ℝ}
    (hsub : phiSet ⊆ Ioi 0)
    (h_le : ∀ φ ∈ phiSet, ∀ y : ℝ, M.vFn φ y ≤ vDag ↔ y ≤ M.yFn vDag φ)
    (h_eq : ∀ φ ∈ phiSet, ∀ y : ℝ, M.vFn φ y = vDag ↔ y = M.yFn vDag φ)
    (hsc : StrictConvexOn ℝ phiSet (M.yFn vDag))
    (hkMono : StrictMonoOn (fun φ ↦ M.yFn vDag φ / φ) phiSet)
    (hCFL_pos : 0 < dt * vDag / dx) (hCFL_lt : dt * vDag / dx < 1)
    (hUL : UL.1 ∈ phiSet) (hUR : UR.1 ∈ phiSet) (hne : UL.1 ≠ UR.1)
    (hvUL : M.vFn UL.1 UL.2 = vDag) (hvUR : M.vFn UR.1 UR.2 = vDag)
    (hFhat : IsConsistentTwoPointFlux M Fhat)
    (hS_phi : (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1 ∈ phiSet)
    (hS1_phi : (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1 ∈ phiSet)
    (hS_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) S) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR)))
    (hS1_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR))) :
    vDag < M.vFn (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).2 ∨
      vDag < M.vFn (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).2 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hSv, hS1v⟩
  set U_S := fixedMeshStep Fhat dt dx (riemannData UL UR S) S
  set U_S1 := fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)
  set φm : ℝ := min UL.1 UR.1
  set φM : ℝ := max UL.1 UR.1
  set Um : ℝ × ℝ := (φm, M.yFn vDag φm)
  set UM : ℝ × ℝ := (φM, M.yFn vDag φM)
  set kMin : ℝ := min (kRatio UL) (kRatio UR)
  set kMax : ℝ := max (kRatio UL) (kRatio UR)
  have hyUL : UL.2 = M.yFn vDag UL.1 := (h_eq UL.1 hUL UL.2).mp hvUL
  have hyUR : UR.2 = M.yFn vDag UR.1 := (h_eq UR.1 hUR UR.2).mp hvUR
  have hφm_lt : φm < φM := min_lt_max.mpr hne
  have hφm_mem : φm ∈ phiSet := by
    rcases min_cases UL.1 UR.1 with h | h <;> simp [φm, h.1, hUL, hUR]
  have hφM_mem : φM ∈ phiSet := by
    rcases max_cases UL.1 UR.1 with h | h <;> simp [φM, h.1, hUL, hUR]
  have hφm_pos : 0 < φm := hsub hφm_mem
  have hk_lt : M.yFn vDag φm / φm < M.yFn vDag φM / φM := hkMono hφm_mem hφM_mem hφm_lt
  have hUL_pair : UL = Um ∧ UR = UM ∨ UL = UM ∧ UR = Um := by
    rcases lt_or_gt_of_ne hne with hLR | hRL
    · exact Or.inl ⟨by ext <;> simp [Um, φm, min_eq_left hLR.le, hyUL],
        by ext <;> simp [UM, φM, max_eq_right hLR.le, hyUR]⟩
    · exact Or.inr ⟨by ext <;> simp [UM, φM, max_eq_left hRL.le, hyUL],
        by ext <;> simp [Um, φm, min_eq_right hRL.le, hyUR]⟩
  have hkMin_eq : kMin = M.yFn vDag φm / φm := by
    dsimp only [kMin]
    rcases hUL_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      simp [kRatio_apply, Um, UM, min_eq_left hk_lt.le, min_eq_right hk_lt.le]
  have hkMax_eq : kMax = M.yFn vDag φM / φM := by
    dsimp only [kMax]
    rcases hUL_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      simp [kRatio_apply, Um, UM, max_eq_right hk_lt.le, max_eq_left hk_lt.le]
  let L : ℝ → ℝ := fun φ ↦ Um.2 + ((UM.2 - Um.2) / (φM - φm)) * (φ - φm)
  have hdiff_pos : 0 < φM - φm := sub_pos.mpr hφm_lt
  have hL_m : L φm = Um.2 := by simp [L]
  have hL_M : L φM = UM.2 := by dsimp only [L]; field_simp [hdiff_pos.ne']; ring
  have hL_UL : L UL.1 = UL.2 := by
    rcases hUL_pair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> simp [Um, UM, hL_m, hL_M]
  have hL_UR : L UR.1 = UR.2 := by
    rcases hUL_pair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> simp [Um, UM, hL_m, hL_M]
  have hL_aff : ∀ t φ₁ φ₂ : ℝ, L (t * φ₁ + (1 - t) * φ₂) = t * L φ₁ + (1 - t) * L φ₂ := by
    intro t φ₁ φ₂; dsimp only [L]; ring
  have hL_sum : ∀ φ₁ φ₂ : ℝ, L φ₁ + L φ₂ = 2 * L ((φ₁ + φ₂) / 2) := by
    intro φ₁ φ₂; dsimp only [L]; ring
  have hUm2 : Um.2 = kMin * φm := by rw [hkMin_eq, div_mul_cancel₀ _ hφm_pos.ne']
  have hUM2 : UM.2 = kMax * φM := by rw [hkMax_eq, div_mul_cancel₀ _ (hφm_pos.trans hφm_lt).ne']
  have hbound : ∀ U : ℝ × ℝ, U.1 ∈ phiSet → kRatio U ∈ Icc kMin kMax → M.vFn U.1 U.2 ≤ vDag →
      U.2 ≤ L U.1 ∧ (U.2 = L U.1 → U = Um ∨ U = UM) := by
    intro U hUphi hUk hUv
    have hUpos : 0 < U.1 := hsub hUphi
    have hUy : U.2 ≤ M.yFn vDag U.1 := (h_le U.1 hUphi U.2).mp hUv
    rcases lt_trichotomy U.1 φm with hltm | heqm | hgtm
    · have hkU_lt : M.yFn vDag U.1 / U.1 < kMin := hkMin_eq ▸ hkMono hUphi hφm_mem hltm
      have hkU_le : kMin ≤ U.2 / U.1 := by simpa [kRatio_def] using hUk.1
      have hdiv : U.2 / U.1 ≤ M.yFn vDag U.1 / U.1 := div_le_div_of_nonneg_right hUy hUpos.le
      linarith
    · rw [heqm] at hUy ⊢
      exact ⟨hUy.trans_eq hL_m.symm, fun heq ↦ Or.inl (Prod.ext heqm (heq.trans hL_m))⟩
    · rcases lt_trichotomy U.1 φM with hltM | heqM | hgtM
      · let t : ℝ := (φM - U.1) / (φM - φm)
        have ht : 0 < t := div_pos (sub_pos.mpr hltM) hdiff_pos
        have h1mt : 0 < 1 - t := by dsimp only [t]; rw [sub_pos, div_lt_one hdiff_pos]; linarith
        have hcomb : t * φm + (1 - t) * φM = U.1 := by
          dsimp only [t]; field_simp [hdiff_pos.ne']; ring
        have hsc_lt := hsc.2 hφm_mem hφM_mem hφm_lt.ne ht h1mt (by ring : t + (1 - t) = 1)
        simp only [smul_eq_mul, hcomb] at hsc_lt
        have hL_comb : t * M.yFn vDag φm + (1 - t) * M.yFn vDag φM = L U.1 := by
          rw [← hcomb, hL_aff, hL_m, hL_M]
        have hlt_L : U.2 < L U.1 := by linarith
        exact ⟨hlt_L.le, fun heq ↦ absurd heq hlt_L.ne⟩
      · rw [heqM] at hUy ⊢
        exact ⟨hUy.trans_eq hL_M.symm, fun heq ↦ Or.inr (Prod.ext heqM (heq.trans hL_M))⟩
      · have hUkM : U.2 ≤ kMax * U.1 := by
          have hk2 := hUk.2; rw [kRatio_def, div_le_iff₀ hUpos] at hk2; exact hk2
        have hL_diff : L U.1 - kMax * U.1 = (φm * (kMax - kMin) / (φM - φm)) * (U.1 - φM) := by
          dsimp only [L]; rw [hUm2, hUM2]; field_simp [hdiff_pos.ne']; ring
        have hpos_diff : 0 < L U.1 - kMax * U.1 := by
          rw [hL_diff]
          exact mul_pos (div_pos (mul_pos hφm_pos
            (by rw [hkMin_eq, hkMax_eq]; linarith)) hdiff_pos) (sub_pos.mpr hgtM)
        have hlt_L : U.2 < L U.1 := by linarith
        exact ⟨hlt_L.le, fun heq ↦ absurd heq hlt_L.ne⟩
  obtain ⟨hS_le, hS_eq⟩ := hbound U_S hS_phi hS_k hSv
  obtain ⟨hS1_le, hS1_eq⟩ := hbound U_S1 hS1_phi hS1_k hS1v
  let lam : ℝ := (1 + dt * vDag / dx) / 2
  have hmid := fixedMeshStep_riemann_midpoint M Fhat UL UR S (dt := dt) (dx := dx) hvUL hvUR hFhat
  have hmid1 : U_S.1 + U_S1.1 = 2 * (lam * UL.1 + (1 - lam) * UR.1) := by
    have h1 := congrArg Prod.fst hmid
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
    dsimp only [U_S, U_S1, lam]; linarith
  have hmid2 : U_S.2 + U_S1.2 = 2 * (lam * UL.2 + (1 - lam) * UR.2) := by
    have h2 := congrArg Prod.snd hmid
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
    dsimp only [U_S, U_S1, lam]; linarith
  have hL_eq : L U_S.1 + L U_S1.1 = U_S.2 + U_S1.2 := by
    rw [hL_sum, hmid1, mul_div_cancel_left₀ _ (by norm_num), hL_aff, hL_UL, hL_UR, hmid2]
  have hU_S_mem : U_S = UL ∨ U_S = UR := by
    rcases hS_eq (by linarith) with h | h <;> rcases hUL_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h, h1, h2]
  have hU_S1_mem : U_S1 = UL ∨ U_S1 = UR := by
    rcases hS1_eq (by linarith) with h | h <;> rcases hUL_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h, h1, h2]
  have hlam_gt : 1 / 2 < lam := by dsimp only [lam]; linarith
  have hlam_lt : lam < 1 := by dsimp only [lam]; linarith
  rcases hU_S_mem with hS | hS <;> rcases hU_S1_mem with hS1 | hS1
  · rw [hS, hS1] at hmid1
    rcases mul_eq_zero.mp (by linarith : (1 - lam) * (UL.1 - UR.1) = 0) with h | h <;>
      [linarith; exact hne (sub_eq_zero.mp h)]
  · rw [hS, hS1] at hmid1
    rcases mul_eq_zero.mp (by linarith : (2 * lam - 1) * (UL.1 - UR.1) = 0) with h | h <;>
      [linarith; exact hne (sub_eq_zero.mp h)]
  · rw [hS, hS1] at hmid1
    rcases mul_eq_zero.mp (by linarith : (2 * lam - 1) * (UL.1 - UR.1) = 0) with h | h <;>
      [linarith; exact hne (sub_eq_zero.mp h)]
  · rw [hS, hS1] at hmid1
    rcases mul_eq_zero.mp (by linarith : lam * (UL.1 - UR.1) = 0) with h | h <;>
      [linarith; exact hne (sub_eq_zero.mp h)]

/-- Under `0 < dt * vDag / dx < 1`, distinct Riemann states at constant velocity
`vDag ∈ M.vDomain`, strict monotonicity of `φ ↦ y(vDag, φ) / φ`, and consistent two-point flux
`Fhat`, preserving `φ ∈ M.phiDomain` and `k ∈ [k_min, k_max]` at cells `S` and `S + 1` forces
`v > vDag` at cell `S` or `S + 1`. -/
theorem fixed_mesh_vmax_destroyed (M : TempleLaw)
    (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) (UL UR : ℝ × ℝ) (S : ℤ)
    {dt dx vDag : ℝ} (hCFL_pos : 0 < dt * vDag / dx) (hCFL_lt : dt * vDag / dx < 1)
    (hUL : UL.1 ∈ M.phiDomain) (hUR : UR.1 ∈ M.phiDomain) (hne : UL.1 ≠ UR.1)
    (hvDag : vDag ∈ M.vDomain) (hvUL : M.vFn UL.1 UL.2 = vDag) (hvUR : M.vFn UR.1 UR.2 = vDag)
    (hkMono : StrictMonoOn (fun φ ↦ M.yFn vDag φ / φ) M.phiDomain)
    (hFhat : IsConsistentTwoPointFlux M Fhat)
    (hS_phi : (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1 ∈ M.phiDomain)
    (hS1_phi : (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1 ∈ M.phiDomain)
    (hS_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) S) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR)))
    (hS1_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR))) :
    vDag < M.vFn (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).2 ∨
      vDag < M.vFn (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).2 :=
  fixed_mesh_vmax_destroyed_core M.phiDomain_subset_Ioi
    (fun _ hφ _ ↦ M.vFn_le_iff hφ) (fun _ hφ _ ↦ M.vFn_eq_iff hφ)
    (M.strictConvex_yFn vDag hvDag) hkMono hCFL_pos hCFL_lt hUL hUR hne hvUL hvUR hFhat
    hS_phi hS1_phi hS_k hS1_k

/-- Sharp fixed-mesh BP impossibility under `0 < dt * vDag / dx < 1`, `UL.1 ≠ UR.1`, and
`StrictMonoOn` of `φ ↦ y(vDag, φ) / φ`: `U₁ S` and `U₁ (S + 1)` cannot both remain in
`globalInvariantDomain M vDag vDag (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR))`
with `.1 ∈ M.phiDomain`. -/
theorem fixed_mesh_bp_impossible (M : TempleLaw)
    (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) (UL UR : ℝ × ℝ) (S : ℤ)
    {dt dx vDag : ℝ} (hCFL_pos : 0 < dt * vDag / dx) (hCFL_lt : dt * vDag / dx < 1)
    (hUL : UL.1 ∈ M.phiDomain) (hUR : UR.1 ∈ M.phiDomain) (hne : UL.1 ≠ UR.1)
    (hvDag : vDag ∈ M.vDomain) (hvUL : M.vFn UL.1 UL.2 = vDag) (hvUR : M.vFn UR.1 UR.2 = vDag)
    (hkMono : StrictMonoOn (fun φ ↦ M.yFn vDag φ / φ) M.phiDomain)
    (hFhat : IsConsistentTwoPointFlux M Fhat) :
    let U₁ := fixedMeshStep Fhat dt dx (riemannData UL UR S)
    let kMin := min (kRatio UL) (kRatio UR)
    let kMax := max (kRatio UL) (kRatio UR)
    ¬ ((U₁ S).1 ∈ M.phiDomain ∧ (U₁ (S + 1)).1 ∈ M.phiDomain ∧
        U₁ S ∈ globalInvariantDomain M vDag vDag kMin kMax ∧
        U₁ (S + 1) ∈ globalInvariantDomain M vDag vDag kMin kMax) := by
  intro U₁ kMin kMax ⟨hS_phi, hS1_phi, hS_dom, hS1_dom⟩
  rw [mem_globalInvariantDomain_iff] at hS_dom hS1_dom
  rcases fixed_mesh_vmax_destroyed M Fhat UL UR S hCFL_pos hCFL_lt hUL hUR hne hvDag hvUL hvUR
      hkMono hFhat hS_phi hS1_phi hS_dom.2 hS1_dom.2 with h | h
  · exact absurd h (not_lt.mpr hS_dom.1.2)
  · exact absurd h (not_lt.mpr hS1_dom.1.2)

/-- Strict monotonicity of `φ ↦ y(vDag, φ) / φ` on `(0, ∞)` for `arzPosLaw`. -/
lemma strictMonoOn_k_arzPos (vRef γ : ℝ) (hvRef : 0 < vRef) (hγ : 0 < γ) (vDag : ℝ) :
    StrictMonoOn (fun φ ↦ (arzPosLaw vRef γ hvRef hγ).yFn vDag φ / φ) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [arzPosLaw_yFn, arzPosLaw_yFn, mul_div_cancel_left₀ _ hx.ne',
    mul_div_cancel_left₀ _ hy.ne']
  linarith [mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxy hγ) (div_pos hvRef hγ)]

/-- Strict monotonicity of `φ ↦ y(vDag, φ) / φ` on `(0, ∞)` for `arzZeroLaw`. -/
lemma strictMonoOn_k_arzZero (vRef : ℝ) (hvRef : 0 < vRef) (vDag : ℝ) :
    StrictMonoOn (fun φ ↦ (arzZeroLaw vRef hvRef).yFn vDag φ / φ) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [arzZeroLaw_yFn, arzZeroLaw_yFn, mul_div_cancel_left₀ _ hx.ne',
    mul_div_cancel_left₀ _ hy.ne']
  linarith [mul_lt_mul_of_pos_left (Real.log_lt_log hx hxy) hvRef]

/-- Strict monotonicity of `φ ↦ y(vDag, φ) / φ` on `(0, 1)` for `sedimentationLaw` when
`0 < vDag`. -/
lemma strictMonoOn_k_sedimentation {vDag : ℝ} (hvDag : 0 < vDag) :
    StrictMonoOn (fun φ ↦ sedimentationLaw.yFn vDag φ / φ) (Ioo 0 1) := by
  intro x hx y hy hxy
  dsimp only
  have hsimp : ∀ φ ∈ Ioo (0 : ℝ) 1,
      sedimentationLaw.yFn vDag φ / φ = vDag / (1 - φ) ^ 2 := fun φ hφ ↦ by
    rw [sedimentationLaw_yFn]; field_simp [hφ.1.ne']
  rw [hsimp x hx, hsimp y hy]
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  exact div_lt_div_of_pos_left hvDag (pow_pos h1y 2)
    (pow_lt_pow_left₀ (by linarith) h1y.le (by decide))

private lemma strictConvexOn_add_linear {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    (v : ℝ) : StrictConvexOn ℝ s (fun φ ↦ v * φ + f φ) := by
  have hlin : ConvexOn ℝ s (fun φ : ℝ ↦ v * φ) :=
    ⟨hf.1, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  exact hlin.add_strictConvexOn hf

private lemma strictConvexOn_smul_pos {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {c : ℝ} (hc : 0 < c) : StrictConvexOn ℝ s (fun φ ↦ c * f φ) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith

/-- Destruction of the upper velocity bound `vMax = vDag` on a fixed mesh for `arzPosLaw`. -/
theorem fixed_mesh_vmax_destroyed_arzPos (vRef γ : ℝ) (hvRef : 0 < vRef) (hγ : 0 < γ)
    (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) (UL UR : ℝ × ℝ) (S : ℤ)
    {dt dx vDag : ℝ} (hCFL_pos : 0 < dt * vDag / dx) (hCFL_lt : dt * vDag / dx < 1)
    (hUL : 0 < UL.1) (hUR : 0 < UR.1) (hne : UL.1 ≠ UR.1)
    (hvUL : (arzPosLaw vRef γ hvRef hγ).vFn UL.1 UL.2 = vDag)
    (hvUR : (arzPosLaw vRef γ hvRef hγ).vFn UR.1 UR.2 = vDag)
    (hFhat : IsConsistentTwoPointFlux (arzPosLaw vRef γ hvRef hγ) Fhat)
    (hS_phi : 0 < (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1)
    (hS1_phi : 0 < (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1)
    (hS_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) S) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR)))
    (hS1_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR))) :
    vDag < (arzPosLaw vRef γ hvRef hγ).vFn
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).2 ∨
      vDag < (arzPosLaw vRef γ hvRef hγ).vFn
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).2 := by
  let M := arzPosLaw vRef γ hvRef hγ
  have hbase : StrictConvexOn ℝ (Ioi 0) (fun φ : ℝ ↦ φ ^ (γ + 1)) :=
    (strictConvexOn_rpow (by linarith : 1 < γ + 1)).subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hsc : StrictConvexOn ℝ (Ioi 0) (M.yFn vDag) := by
    refine (strictConvexOn_add_linear
      (strictConvexOn_smul_pos hbase (div_pos hvRef hγ)) vDag).congr fun φ (hφ : 0 < φ) ↦ ?_
    dsimp only; rw [arzPosLaw_yFn, Real.rpow_add_one hφ.ne']; ring
  have hle : ∀ φ ∈ Ioi (0 : ℝ), ∀ y : ℝ, M.vFn φ y ≤ vDag ↔ y ≤ M.yFn vDag φ := by
    intro φ (hφ : 0 < φ) y
    rw [arzPosLaw_vFn, arzPosLaw_yFn, sub_le_iff_le_add, div_le_iff₀ hφ]
    constructor <;> intro h <;> linarith
  have heq : ∀ φ ∈ Ioi (0 : ℝ), ∀ y : ℝ, M.vFn φ y = vDag ↔ y = M.yFn vDag φ := by
    intro φ (hφ : 0 < φ) y
    rw [arzPosLaw_vFn, arzPosLaw_yFn, sub_eq_iff_eq_add, div_eq_iff hφ.ne']
    constructor <;> intro h <;> linarith
  exact fixed_mesh_vmax_destroyed_core Subset.rfl hle heq hsc
    (strictMonoOn_k_arzPos vRef γ hvRef hγ vDag) hCFL_pos hCFL_lt hUL hUR hne hvUL hvUR hFhat
    hS_phi hS1_phi hS_k hS1_k

/-- Destruction of the upper velocity bound `vMax = vDag` on a fixed mesh for `arzZeroLaw`. -/
theorem fixed_mesh_vmax_destroyed_arzZero (vRef : ℝ) (hvRef : 0 < vRef)
    (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)) (UL UR : ℝ × ℝ) (S : ℤ)
    {dt dx vDag : ℝ} (hCFL_pos : 0 < dt * vDag / dx) (hCFL_lt : dt * vDag / dx < 1)
    (hUL : 0 < UL.1) (hUR : 0 < UR.1) (hne : UL.1 ≠ UR.1)
    (hvUL : (arzZeroLaw vRef hvRef).vFn UL.1 UL.2 = vDag)
    (hvUR : (arzZeroLaw vRef hvRef).vFn UR.1 UR.2 = vDag)
    (hFhat : IsConsistentTwoPointFlux (arzZeroLaw vRef hvRef) Fhat)
    (hS_phi : 0 < (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1)
    (hS1_phi : 0 < (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1)
    (hS_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) S) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR)))
    (hS1_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR))) :
    vDag < (arzZeroLaw vRef hvRef).vFn
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).2 ∨
      vDag < (arzZeroLaw vRef hvRef).vFn
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).2 := by
  let M := arzZeroLaw vRef hvRef
  have hbase : StrictConvexOn ℝ (Ioi 0) (fun φ : ℝ ↦ φ * Real.log φ) := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
      (continuousOn_id.mul (Real.continuousOn_log.mono fun _ h ↦ ne_of_gt h)) ?_
    rw [interior_Ioi]
    intro x hx y hy hxy
    have hd : ∀ z ∈ Ioi (0 : ℝ),
        HasDerivAt (fun φ : ℝ ↦ φ * Real.log φ) (Real.log z + 1) z := fun z hz ↦ by
      have h : HasDerivAt (fun φ : ℝ ↦ id φ * Real.log φ) (1 * Real.log z + z * z⁻¹) z :=
        (hasDerivAt_id z).mul (Real.hasDerivAt_log (ne_of_gt hz))
      simpa [id_eq, mul_inv_cancel₀ (ne_of_gt hz), add_comm] using h
    rw [(hd x hx).deriv, (hd y hy).deriv]
    linarith [Real.log_lt_log hx hxy]
  have hsc : StrictConvexOn ℝ (Ioi 0) (M.yFn vDag) := by
    refine (strictConvexOn_add_linear (strictConvexOn_smul_pos hbase hvRef) vDag).congr
      fun φ _ ↦ by dsimp only; rw [arzZeroLaw_yFn]; ring
  have hle : ∀ φ ∈ Ioi (0 : ℝ), ∀ y : ℝ, M.vFn φ y ≤ vDag ↔ y ≤ M.yFn vDag φ := by
    intro φ (hφ : 0 < φ) y
    rw [arzZeroLaw_vFn, arzZeroLaw_yFn, sub_le_iff_le_add, div_le_iff₀ hφ]
    constructor <;> intro h <;> linarith
  have heq : ∀ φ ∈ Ioi (0 : ℝ), ∀ y : ℝ, M.vFn φ y = vDag ↔ y = M.yFn vDag φ := by
    intro φ (hφ : 0 < φ) y
    rw [arzZeroLaw_vFn, arzZeroLaw_yFn, sub_eq_iff_eq_add, div_eq_iff hφ.ne']
    constructor <;> intro h <;> linarith
  exact fixed_mesh_vmax_destroyed_core Subset.rfl hle heq hsc
    (strictMonoOn_k_arzZero vRef hvRef vDag) hCFL_pos hCFL_lt hUL hUR hne hvUL hvUR hFhat
    hS_phi hS1_phi hS_k hS1_k

/-- Destruction of the upper velocity bound `vMax = vDag` on a fixed mesh for
`sedimentationLaw` (with `0 < dt`, `0 < dx` ensuring `0 < vDag` from positive CFL). -/
theorem fixed_mesh_vmax_destroyed_sedimentation (Fhat : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (UL UR : ℝ × ℝ) (S : ℤ) {dt dx vDag : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (hCFL_pos : 0 < dt * vDag / dx) (hCFL_lt : dt * vDag / dx < 1)
    (hUL : UL.1 ∈ Ioo 0 1) (hUR : UR.1 ∈ Ioo 0 1) (hne : UL.1 ≠ UR.1)
    (hvUL : sedimentationLaw.vFn UL.1 UL.2 = vDag)
    (hvUR : sedimentationLaw.vFn UR.1 UR.2 = vDag)
    (hFhat : IsConsistentTwoPointFlux sedimentationLaw Fhat)
    (hS_phi : (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1 ∈ Ioo 0 1)
    (hS1_phi : (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1 ∈ Ioo 0 1)
    (hS_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) S) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR)))
    (hS1_k : kRatio (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)) ∈
      Icc (min (kRatio UL) (kRatio UR)) (max (kRatio UL) (kRatio UR))) :
    vDag < sedimentationLaw.vFn
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) S).2 ∨
      vDag < sedimentationLaw.vFn
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).1
        (fixedMeshStep Fhat dt dx (riemannData UL UR S) (S + 1)).2 := by
  have hvDag : 0 < vDag :=
    (mul_pos_iff_of_pos_left hdt).mp ((div_pos_iff_of_pos_right hdx).mp hCFL_pos)
  have hderiv : ∀ {x : ℝ}, 1 - x ≠ 0 →
      HasDerivAt (fun φ : ℝ ↦ φ / (1 - φ) ^ 2) ((1 + x) / (1 - x) ^ 3) x := by
    intro x hx
    have hsub : HasDerivAt (fun φ : ℝ ↦ (1 : ℝ) - φ) (-1) x := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id x).neg.const_add (1 : ℝ))
    have hden : HasDerivAt (fun φ : ℝ ↦ (1 - φ) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x :=
      hsub.pow 2
    have hq : HasDerivAt (fun φ : ℝ ↦ id φ / (1 - φ) ^ 2)
        ((1 * (1 - x) ^ 2 - x * (2 * (1 - x) ^ 1 * (-1))) / ((1 - x) ^ 2) ^ 2) x :=
      (hasDerivAt_id x).div hden (pow_ne_zero 2 hx)
    refine (hq.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    field_simp [hx]; ring
  have hbase : StrictConvexOn ℝ (Ioo 0 1) (fun φ : ℝ ↦ φ / (1 - φ) ^ 2) := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1)
      (continuousOn_id.div ((continuousOn_const.sub continuousOn_id).pow 2)
        fun x hx ↦ pow_ne_zero 2 (sub_pos.mpr hx.2).ne') ?_
    rw [interior_Ioo]
    intro x hx y hy hxy
    rw [(hderiv (sub_pos.mpr hx.2).ne').deriv, (hderiv (sub_pos.mpr hy.2).ne').deriv,
      div_lt_div_iff₀ (pow_pos (sub_pos.mpr hx.2) 3) (pow_pos (sub_pos.mpr hy.2) 3)]
    have h1 : 1 + x < 1 + y := by linarith
    have h2 : (1 - y) ^ 3 < (1 - x) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (sub_pos.mpr hy.2).le (by decide)
    have hp1 : 0 < 1 + x := by linarith [hx.1]
    have hp2 : 0 < (1 - y) ^ 3 := pow_pos (sub_pos.mpr hy.2) 3
    nlinarith
  have hsc : StrictConvexOn ℝ (Ioo 0 1) (sedimentationLaw.yFn vDag) := by
    refine (strictConvexOn_smul_pos hbase hvDag).congr fun φ _ ↦ ?_
    dsimp only; rw [sedimentationLaw_yFn]; ring
  have hle : ∀ φ ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ,
      sedimentationLaw.vFn φ y ≤ vDag ↔ y ≤ sedimentationLaw.yFn vDag φ := by
    intro φ hφ y
    have hφ0 : 0 < φ := hφ.1
    have hsq : 0 < (1 - φ) ^ 2 := pow_pos (sub_pos.mpr hφ.2) 2
    rw [sedimentationLaw_vFn, sedimentationLaw_yFn, div_mul_eq_mul_div,
      div_le_iff₀ hφ0, le_div_iff₀ hsq, mul_comm vDag φ]
  have heq : ∀ φ ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ,
      sedimentationLaw.vFn φ y = vDag ↔ y = sedimentationLaw.yFn vDag φ := by
    intro φ hφ y
    have hφ0 : 0 < φ := hφ.1
    have hsq : 0 < (1 - φ) ^ 2 := pow_pos (sub_pos.mpr hφ.2) 2
    rw [sedimentationLaw_vFn, sedimentationLaw_yFn, div_mul_eq_mul_div,
      div_eq_iff hφ0.ne', eq_div_iff hsq.ne', mul_comm vDag φ]
  exact fixed_mesh_vmax_destroyed_core Ioo_subset_Ioi_self hle heq hsc
    (strictMonoOn_k_sedimentation hvDag) hCFL_pos hCFL_lt hUL hUR hne hvUL hvUR hFhat
    hS_phi hS1_phi hS_k hS1_k

/-! ### 3. Moving-Mesh Impossibility for c ≠ v -/

/-- One conservative explicit step on a curvilinear moving mesh with two-point numerical flux
`Ghat`. -/
def movingMeshStep (Ghat : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (Δτ Δξ : ℝ)
    (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) : ℝ × ℝ × ℝ :=
  U j - (Δτ / Δξ) • (Ghat (U j) (U (j + 1)) - Ghat (U (j - 1)) (U j))

/-- Definitional expansion of `movingMeshStep`. -/
theorem movingMeshStep_def (Ghat : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (Δτ Δξ : ℝ)
    (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) :
    movingMeshStep Ghat Δτ Δξ U j =
      U j - (Δτ / Δξ) • (Ghat (U j) (U (j + 1)) - Ghat (U (j - 1)) (U j)) := by rfl

@[simp, grind =] lemma movingMeshStep_apply
    (Ghat : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (Δτ Δξ : ℝ)
    (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) :
    movingMeshStep Ghat Δτ Δξ U j =
      U j - (Δτ / Δξ) • (Ghat (U j) (U (j + 1)) - Ghat (U (j - 1)) (U j)) := by rfl

/-- Discrete curvilinear Riemann initial data `U_L` for `j ≤ S` and `U_R` for `S < j`. -/
def curvRiemannData (UL UR : ℝ × ℝ × ℝ) (S j : ℤ) : ℝ × ℝ × ℝ :=
  if j ≤ S then UL else UR

/-- Definitional expansion of `curvRiemannData`. -/
theorem curvRiemannData_def (UL UR : ℝ × ℝ × ℝ) (S j : ℤ) :
    curvRiemannData UL UR S j = if j ≤ S then UL else UR := by rfl

@[simp, grind =] lemma curvRiemannData_of_le {UL UR : ℝ × ℝ × ℝ} {S j : ℤ} (h : j ≤ S) :
    curvRiemannData UL UR S j = UL := by
  rw [curvRiemannData_def]
  split_ifs
  · rfl

@[simp, grind =] lemma curvRiemannData_of_gt {UL UR : ℝ × ℝ × ℝ} {S j : ℤ} (h : S < j) :
    curvRiemannData UL UR S j = UR := by
  rw [curvRiemannData_def]
  split_ifs with hj
  · exact absurd (hj.trans_lt h) (lt_irrefl _)
  · rfl

/-- Consistency of a two-point curvilinear flux `Ghat` with `curvFlux M · c` at speed `c`. -/
def IsConsistentTwoPointCurvFlux (M : TempleLaw) (c : ℝ)
    (Ghat : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) : Prop :=
  ∀ U : ℝ × ℝ × ℝ, Ghat U U = curvFlux M U c

/-- Definitional expansion of `IsConsistentTwoPointCurvFlux`. -/
theorem isConsistentTwoPointCurvFlux_def (M : TempleLaw) (c : ℝ)
    (Ghat : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) :
    IsConsistentTwoPointCurvFlux M c Ghat ↔ ∀ U : ℝ × ℝ × ℝ, Ghat U U = curvFlux M U c := by
  rfl

@[simp] lemma isConsistentTwoPointCurvFlux_iff (M : TempleLaw) (c : ℝ)
    (Ghat : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) :
    IsConsistentTwoPointCurvFlux M c Ghat ↔ ∀ U : ℝ × ℝ × ℝ, Ghat U U = curvFlux M U c := by
  rfl

/-- If `U₀ ∈ Ω` lies on the constant-velocity boundary `v_min = v_max = vDag` and the flux
difference `ΔG` satisfies `U₀.2.2 * ΔG.1 ≠ U₀.1 * ΔG.2.2`, then `U₀ - (Δτ₀ / Δξ) • ΔG ∈ Ω`
forces `U₀ - (Δτ / Δξ) • ΔG ∉ Ω` for every intermediate step `Δτ ∈ (0, Δτ₀)`. -/
theorem moving_mesh_bp_impossible_of_flux_ne (M : TempleLaw)
    {ε kMin kMax vDag Δξ Δτ₀ : ℝ} {U₀ ΔG : ℝ × ℝ × ℝ}
    (hε : 0 ≤ ε) (hvDag : vDag ∈ M.vDomain)
    (hU₀ : U₀ ∈ omega M ε kMin kMax vDag vDag)
    (hdξ : 0 < Δξ) (hdτ₀ : 0 < Δτ₀)
    (hflux : U₀.2.2 * ΔG.1 ≠ U₀.1 * ΔG.2.2)
    (hstep₀ : U₀ - (Δτ₀ / Δξ) • ΔG ∈ omega M ε kMin kMax vDag vDag)
    {Δτ : ℝ} (hdτ : Δτ ∈ Ioo 0 Δτ₀) :
    U₀ - (Δτ / Δξ) • ΔG ∉ omega M ε kMin kMax vDag vDag := by
  let U₁ := U₀ - (Δτ₀ / Δξ) • ΔG
  let θ : ℝ := Δτ / Δτ₀
  have hθ_pos : 0 < θ := div_pos hdτ.1 hdτ₀
  have h1mθ_pos : 0 < 1 - θ := by
    dsimp only [θ]; rw [sub_pos, div_lt_one hdτ₀]; exact hdτ.2
  have hcomb : θ • U₁ + (1 - θ) • U₀ = U₀ - (Δτ / Δξ) • ΔG := by
    dsimp only [U₁, θ]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hdτ₀.ne'] <;> ring
  have hU₀' := (mem_omega_iff _ _ _ _ _ _ _).mp hU₀
  have hstep₀' := (mem_omega_iff _ _ _ _ _ _ _).mp hstep₀
  have hJ₀ : 0 < U₀.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hU₀'.1
  have hJ₁ : 0 < U₁.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hstep₀'.1
  have hphi_ne : curvPhi U₁ ≠ curvPhi U₀ := by
    intro hpeq
    rw [curvPhi_def, curvPhi_def, div_eq_div_iff hJ₁.ne' hJ₀.ne'] at hpeq
    have halg : (Δτ₀ / Δξ) * (U₀.2.2 * ΔG.1 - U₀.1 * ΔG.2.2) = 0 := by
      dsimp only [U₁] at hpeq
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hpeq
      linarith
    rcases mul_eq_zero.mp halg with hr | hd
    · exact (div_pos hdτ₀ hdξ).ne' hr
    · exact hflux (sub_eq_zero.mp hd)
  rw [← hcomb]
  exact smul_add_smul_not_mem_omega M hε hvDag hstep₀ hU₀
    (le_antisymm hstep₀'.2.2.2.2 hstep₀'.2.2.2.1) (le_antisymm hU₀'.2.2.2.2 hU₀'.2.2.2.1)
    hphi_ne θ (1 - θ) hθ_pos h1mθ_pos (by ring)

/-- For any consistent two-point moving-mesh flux `Ghat` with constant mesh speed `c ≠ vDag` and
exact volume flux `(Ghat _ _).2.2 = -c`, no positive time step `Δτ₀` keeps both Riemann interface
cells `S` and `S + 1` in `omega M ε kMin kMax vDag vDag` for all `Δτ ∈ (0, Δτ₀]`. -/
theorem moving_mesh_bp_impossible_of_const_mesh_speed (M : TempleLaw)
    (Ghat : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))
    {c vDag ε kMin kMax Δξ : ℝ} {UL UR : ℝ × ℝ × ℝ} (S : ℤ)
    (hε : 0 ≤ ε) (hc : c ≠ vDag) (hvDag : vDag ∈ M.vDomain) (hdξ : 0 < Δξ)
    (hUL : UL ∈ omega M ε kMin kMax vDag vDag) (hUR : UR ∈ omega M ε kMin kMax vDag vDag)
    (hphi : curvPhi UL ≠ curvPhi UR)
    (hGhat : IsConsistentTwoPointCurvFlux M c Ghat)
    (hvol : ∀ U V : ℝ × ℝ × ℝ, (Ghat U V).2.2 = -c) :
    ¬ ∃ Δτ₀ : ℝ, 0 < Δτ₀ ∧ ∀ Δτ ∈ Ioc 0 Δτ₀,
      movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) S ∈
        omega M ε kMin kMax vDag vDag ∧
      movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) (S + 1) ∈
        omega M ε kMin kMax vDag vDag := by
  rintro ⟨Δτ₀, hdτ₀, hbp⟩
  let ΔG_S := Ghat UL UR - curvFlux M UL c
  let ΔG_S1 := curvFlux M UR c - Ghat UL UR
  have hstep_S : ∀ Δτ : ℝ,
      movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) S = UL - (Δτ / Δξ) • ΔG_S := by
    intro Δτ
    rw [movingMeshStep_apply, curvRiemannData_of_le (le_refl S),
      curvRiemannData_of_gt (by omega), curvRiemannData_of_le (by omega), hGhat UL]
  have hstep_S1 : ∀ Δτ : ℝ,
      movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) (S + 1) =
        UR - (Δτ / Δξ) • ΔG_S1 := by
    intro Δτ
    rw [movingMeshStep_apply, curvRiemannData_of_gt (by omega : S < S + 1),
      curvRiemannData_of_gt (by omega : S < S + 1 + 1), add_sub_cancel_right,
      curvRiemannData_of_le (le_refl S), hGhat UR]
  have hvol_S : ΔG_S.2.2 = 0 := by
    dsimp only [ΔG_S]; rw [Prod.snd_sub, Prod.snd_sub, hvol UL UR, curvFlux_two_two, sub_self]
  have hvol_S1 : ΔG_S1.2.2 = 0 := by
    dsimp only [ΔG_S1]; rw [Prod.snd_sub, Prod.snd_sub, curvFlux_two_two, hvol UL UR, sub_self]
  have hUL' := (mem_omega_iff _ _ _ _ _ _ _).mp hUL
  have hUR' := (mem_omega_iff _ _ _ _ _ _ _).mp hUR
  have hvL : curvV M UL = vDag := le_antisymm hUL'.2.2.2.2 hUL'.2.2.2.1
  have hvR : curvV M UR = vDag := le_antisymm hUR'.2.2.2.2 hUR'.2.2.2.1
  have hsum_ne : ΔG_S.1 + ΔG_S1.1 ≠ 0 := by
    have hsum : ΔG_S.1 + ΔG_S1.1 = (vDag - c) * (curvPhi UR - curvPhi UL) := by
      dsimp only [ΔG_S, ΔG_S1]; rw [Prod.fst_sub, Prod.fst_sub, curvFlux_one, curvFlux_one, hvL,
        hvR]; ring
    rw [hsum]
    exact mul_ne_zero (sub_ne_zero.mpr hc.symm) (sub_ne_zero.mpr hphi.symm)
  have hJL : 0 < UL.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hUL'.1
  have hJR : 0 < UR.2.2 := by rw [← curvJ_def]; exact hε.trans_lt hUR'.1
  have hhalf_mem : Δτ₀ / 2 ∈ Ioo 0 Δτ₀ := ⟨by linarith, by linarith⟩
  have hhalf_ioc : Δτ₀ / 2 ∈ Ioc 0 Δτ₀ := ⟨by linarith, by linarith⟩
  have hmax_ioc : Δτ₀ ∈ Ioc 0 Δτ₀ := ⟨hdτ₀, le_refl _⟩
  by_cases hS_zero : ΔG_S.1 = 0
  · have hS1_ne : ΔG_S1.1 ≠ 0 := fun h ↦ hsum_ne (by linarith)
    have hflux1 : UR.2.2 * ΔG_S1.1 ≠ UR.1 * ΔG_S1.2.2 := by
      rw [hvol_S1, mul_zero]; exact mul_ne_zero hJR.ne' hS1_ne
    have h0 := (hbp Δτ₀ hmax_ioc).2; rw [hstep_S1] at h0
    have hhalf := (hbp (Δτ₀ / 2) hhalf_ioc).2; rw [hstep_S1] at hhalf
    exact moving_mesh_bp_impossible_of_flux_ne M hε hvDag hUR hdξ hdτ₀ hflux1 h0 hhalf_mem hhalf
  · have hflux0 : UL.2.2 * ΔG_S.1 ≠ UL.1 * ΔG_S.2.2 := by
      rw [hvol_S, mul_zero]; exact mul_ne_zero hJL.ne' hS_zero
    have h0 := (hbp Δτ₀ hmax_ioc).1; rw [hstep_S] at h0
    have hhalf := (hbp (Δτ₀ / 2) hhalf_ioc).1; rw [hstep_S] at hhalf
    exact moving_mesh_bp_impossible_of_flux_ne M hε hvDag hUL hdξ hdτ₀ hflux0 h0 hhalf_mem hhalf

private lemma smul_mem_omega_of_pos (M : TempleLaw) {ε kMin kMax vMin vMax α : ℝ}
    {U : ℝ × ℝ × ℝ} (hα : 0 < α)
    (hU : U ∈ omega M ε kMin kMax vMin vMax) (hJ : ε < α * curvJ U) :
    α • U ∈ omega M ε kMin kMax vMin vMax := by
  rw [mem_omega_iff] at hU ⊢
  have hphi : curvPhi (α • U) = curvPhi U := by
    rw [curvPhi_def, curvPhi_def, Prod.smul_fst, Prod.smul_snd, Prod.smul_snd, smul_eq_mul,
      smul_eq_mul, mul_div_mul_left _ _ hα.ne']
  have hy : curvY (α • U) = curvY U := by
    rw [curvY_def, curvY_def, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      smul_eq_mul, mul_div_mul_left _ _ hα.ne']
  have hk : curvK (α • U) = curvK U := by
    rw [curvK_def, curvK_def, Prod.smul_snd, Prod.smul_fst, Prod.smul_fst, smul_eq_mul,
      smul_eq_mul, mul_div_mul_left _ _ hα.ne']
  have hv : curvV M (α • U) = curvV M U := by rw [curvV_def, curvV_def, hphi, hy]
  refine ⟨?_, hphi ▸ hU.2.1, hk ▸ hU.2.2.1, hv ▸ hU.2.2.2⟩
  simpa [curvJ_def, smul_eq_mul] using hJ

/-- Dropping the exact volume flux requirement `(Ghat _ _).2.2 = -c` allows a consistent
two-point moving-mesh flux with off-diagonal value `(0, 0, -vDag)` to preserve `omega` for small
`Δτ > 0` even when `c ≠ vDag`. -/
theorem offdiag_flux_preserves_omega (M : TempleLaw) {c vDag ε kMin kMax Δξ : ℝ}
    {UL UR : ℝ × ℝ × ℝ} (S : ℤ) (hε : 0 ≤ ε) (hc : c ≠ vDag) (hdξ : 0 < Δξ)
    (hUL : UL ∈ omega M ε kMin kMax vDag vDag) (hUR : UR ∈ omega M ε kMin kMax vDag vDag) :
    let Ghat : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) :=
      fun U V ↦ if U = V then curvFlux M U c else (0, 0, -vDag)
    ∃ Δτ₀ : ℝ, 0 < Δτ₀ ∧
      IsConsistentTwoPointCurvFlux M c Ghat ∧
      ∀ Δτ ∈ Ioc 0 Δτ₀, ∀ j : ℤ,
        movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) j ∈
          omega M ε kMin kMax vDag vDag := by
  intro Ghat
  have hcons : IsConsistentTwoPointCurvFlux M c Ghat := fun U ↦ by simp [Ghat]
  have hUL' := (mem_omega_iff _ _ _ _ _ _ _).mp hUL
  have hUR' := (mem_omega_iff _ _ _ _ _ _ _).mp hUR
  have hJL_pos : 0 < curvJ UL := hε.trans_lt hUL'.1
  have hJR_pos : 0 < curvJ UR := hε.trans_lt hUR'.1
  let δ := min (curvJ UL - ε) (curvJ UR - ε)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hUL'.1) (sub_pos.mpr hUR'.1)
  have hvc_pos : 0 < |vDag - c| := abs_pos.mpr (sub_ne_zero.mpr hc.symm)
  let Δτ₀ : ℝ := Δξ * δ / (2 * |vDag - c|)
  have hdτ₀ : 0 < Δτ₀ := div_pos (mul_pos hdξ hδ) (by positivity)
  refine ⟨Δτ₀, hdτ₀, hcons, fun Δτ hΔτ j ↦ ?_⟩
  have hstep_abs : |(Δτ / Δξ) * (vDag - c)| ≤ δ / 2 := by
    rw [abs_mul, abs_div, abs_of_pos hΔτ.1, abs_of_pos hdξ]
    have hle : Δτ / Δξ ≤ δ / (2 * |vDag - c|) := by
      rw [div_le_div_iff₀ hdξ (by positivity)]
      have h := mul_le_mul_of_nonneg_right hΔτ.2 (by positivity : 0 ≤ 2 * |vDag - c|)
      dsimp only [Δτ₀] at h
      rw [div_mul_cancel₀ _ (by positivity : (2 * |vDag - c|) ≠ 0)] at h
      linarith
    calc (Δτ / Δξ) * |vDag - c| ≤ (δ / (2 * |vDag - c|)) * |vDag - c| :=
          mul_le_mul_of_nonneg_right hle hvc_pos.le
      _ = δ / 2 := by field_simp [hvc_pos.ne']
  have hbound := abs_le.mp hstep_abs
  have hvL : curvV M UL = vDag := le_antisymm hUL'.2.2.2.2 hUL'.2.2.2.1
  have hvR : curvV M UR = vDag := le_antisymm hUR'.2.2.2.2 hUR'.2.2.2.1
  rcases le_or_gt j S with hj | hj
  · rcases eq_or_lt_of_le hj with rfl | hjlt
    · by_cases hLR : UL = UR
      · have hU : movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR j) j = UL := by
          rw [movingMeshStep_apply, curvRiemannData_of_le (le_refl j),
            curvRiemannData_of_gt (by omega), curvRiemannData_of_le (by omega), hLR, hcons UR,
            sub_self, smul_zero, sub_zero]
        rwa [hU]
      · let α : ℝ := 1 + (Δτ / Δξ) * (vDag - c) / curvJ UL
        have hJ_gt : ε < α * curvJ UL := by
          have h1 : α * curvJ UL = curvJ UL + (Δτ / Δξ) * (vDag - c) := by
            dsimp only [α]; field_simp [hJL_pos.ne']
          rw [h1]
          linarith [hbound.1, (min_le_left (curvJ UL - ε) (curvJ UR - ε) : δ ≤ curvJ UL - ε)]
        have hα : 0 < α := (mul_pos_iff_of_pos_right hJL_pos).mp (hε.trans_lt hJ_gt)
        have hJL' : UL.2.2 ≠ 0 := by rw [← curvJ_def]; exact hJL_pos.ne'
        have hU : movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR j) j = α • UL := by
          rw [movingMeshStep_apply, curvRiemannData_of_le (le_refl j),
            curvRiemannData_of_gt (by omega), curvRiemannData_of_le (by omega), hcons UL]
          rw [show Ghat UL UR = (0, 0, -vDag) by simp [Ghat, hLR]]
          ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, curvFlux_one, curvFlux_two_one, curvFlux_two_two, hvL,
            curvPhi_def, curvY_def] <;> dsimp only [α] <;> rw [curvJ_def] <;>
            field_simp [hJL'] <;> ring
        rw [hU]
        exact smul_mem_omega_of_pos M hα hUL hJ_gt
    · have hU : movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) j = UL := by
        rw [movingMeshStep_apply, curvRiemannData_of_le hj,
          curvRiemannData_of_le (by omega : j + 1 ≤ S),
          curvRiemannData_of_le (by omega : j - 1 ≤ S), hcons UL, sub_self, smul_zero, sub_zero]
      rwa [hU]
  · rcases eq_or_lt_of_le (by omega : S + 1 ≤ j) with rfl | hj1
    · by_cases hLR : UL = UR
      · have hU : movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) (S + 1) = UR := by
          rw [movingMeshStep_apply, curvRiemannData_of_gt (by omega : S < S + 1),
            curvRiemannData_of_gt (by omega : S < S + 1 + 1), add_sub_cancel_right,
            curvRiemannData_of_le (le_refl S), hLR, hcons UR, sub_self, smul_zero, sub_zero]
        rwa [hU]
      · let α : ℝ := 1 - (Δτ / Δξ) * (vDag - c) / curvJ UR
        have hJ_gt : ε < α * curvJ UR := by
          have h1 : α * curvJ UR = curvJ UR - (Δτ / Δξ) * (vDag - c) := by
            dsimp only [α]; field_simp [hJR_pos.ne']
          rw [h1]
          linarith [hbound.2, (min_le_right (curvJ UL - ε) (curvJ UR - ε) : δ ≤ curvJ UR - ε)]
        have hα : 0 < α := (mul_pos_iff_of_pos_right hJR_pos).mp (hε.trans_lt hJ_gt)
        have hJR' : UR.2.2 ≠ 0 := by rw [← curvJ_def]; exact hJR_pos.ne'
        have hU : movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) (S + 1) = α • UR := by
          rw [movingMeshStep_apply, curvRiemannData_of_gt (by omega : S < S + 1),
            curvRiemannData_of_gt (by omega : S < S + 1 + 1), add_sub_cancel_right,
            curvRiemannData_of_le (le_refl S), hcons UR]
          rw [show Ghat UL UR = (0, 0, -vDag) by simp [Ghat, hLR]]
          ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, curvFlux_one, curvFlux_two_one, curvFlux_two_two, hvR,
            curvPhi_def, curvY_def] <;> dsimp only [α] <;> rw [curvJ_def] <;>
            field_simp [hJR'] <;> ring
        rw [hU]
        exact smul_mem_omega_of_pos M hα hUR hJ_gt
    · have hU : movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) j = UR := by
        rw [movingMeshStep_apply, curvRiemannData_of_gt hj,
          curvRiemannData_of_gt (by omega : S < j + 1),
          curvRiemannData_of_gt (by omega : S < j - 1), hcons UR, sub_self, smul_zero, sub_zero]
      rwa [hU]

/-- Concrete witness showing necessity of exact volume flux `-c`: for `arzPosLaw 1 1` at
`c = 0 ≠ 1 = vDag` and distinct Riemann states `φ_L = 1/2 ≠ 1/4 = φ_R`, the off-diagonal flux
`(0, 0, -vDag)` yields a consistent two-point moving-mesh scheme preserving `omega` at every cell
for all `Δτ ∈ (0, Δτ₀]`. -/
theorem exists_offdiag_flux_preserving_omega (S : ℤ) :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    ∃ (c vDag ε kMin kMax Δξ : ℝ) (UL UR : ℝ × ℝ × ℝ)
      (Ghat : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (Δτ₀ : ℝ),
      0 ≤ ε ∧ c ≠ vDag ∧ 0 < Δξ ∧ 0 < Δτ₀ ∧
      curvPhi UL ≠ curvPhi UR ∧
      UL ∈ omega M ε kMin kMax vDag vDag ∧
      UR ∈ omega M ε kMin kMax vDag vDag ∧
      IsConsistentTwoPointCurvFlux M c Ghat ∧
      ∀ Δτ ∈ Ioc 0 Δτ₀, ∀ j : ℤ,
        movingMeshStep Ghat Δτ Δξ (curvRiemannData UL UR S) j ∈
          omega M ε kMin kMax vDag vDag := by
  intro M
  let UL : ℝ × ℝ × ℝ := mkCurvState 1 (1 / 2) (3 / 4)
  let UR : ℝ × ℝ × ℝ := mkCurvState 1 (1 / 4) (5 / 16)
  have hUL : UL ∈ omega M (1 / 100) (5 / 4) (3 / 2) 1 1 := by
    rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
      curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero, arzPosLaw_vFn]
    norm_num
  have hUR : UR ∈ omega M (1 / 100) (5 / 4) (3 / 2) 1 1 := by
    rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
      curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero, arzPosLaw_vFn]
    norm_num
  obtain ⟨Δτ₀, hdτ₀, hcons, hpres⟩ :=
    offdiag_flux_preserves_omega M (c := 0) (vDag := 1) S (by norm_num) (by norm_num)
      zero_lt_one hUL hUR
  exact ⟨0, 1, 1 / 100, 5 / 4, 3 / 2, 1, UL, UR, _, Δτ₀, by norm_num, by norm_num, zero_lt_one,
    hdτ₀, by simp [UL, UR, curvPhi_mkCurvState one_ne_zero], hUL, hUR, hcons, hpres⟩

end Papers.arxiv_2510_04123
