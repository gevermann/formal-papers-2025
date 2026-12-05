module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayur Sawant, Abdelhamid Tayebi,
   "Constrained Stabilization on the n-Sphere with Conic and Star-shaped Constraints",
   arXiv:2509.02487v1, https://arxiv.org/abs/2509.02487v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02487.ConicFlowAndEquilibria
public import Papers.arxiv_2509_02487.SphereMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Topology.OmegaLimit

/-!
# Closed-Loop Conic Jacobian Spectral Analysis and Almost Global Stability (Theorem 1)

This module formalizes the closed-loop Jacobian spectral analysis
(`\label{jacobian_expression_navigation}`, `\label{jacobian_at_minus_xd}`,
`\label{final_expression_of_eigenvalue_analysis}`) and almost global asymptotic stability of `x_d`
on the free space `M₀` (`\label{maintheorem:conic_constraints}`) for `arXiv:2509.02487`,
re-exporting
`Papers.«arxiv-2509.02487».ConicFlowAndEquilibria`.

## Main declarations

* `Papers.«arxiv-2509.02487».conicJacobian`,
  `Papers.«arxiv-2509.02487».conicJacobian_xd_eigenspace`,
  `Papers.«arxiv-2509.02487».conicJacobian_neg_xd_eigenspace`,
  `Papers.«arxiv-2509.02487».undesiredSubspace`,
  `Papers.«arxiv-2509.02487».finrank_undesiredSubspace`,
  `Papers.«arxiv-2509.02487».conicJacobian_undesired_eigenspace`: closed-loop Jacobian
  `\label{jacobian_expression_navigation}`, negative eigenvalues at `x_d`, positive eigenvalues at
  `-x_d ∈ M_ε`, and `(dim E - 2)`-dimensional positive eigenspaces at undesired equilibria.
* `Papers.«arxiv-2509.02487».conic_tendsto_equilibriumSet`,
  `Papers.«arxiv-2509.02487».toSphere_stableSet_neg_xd_eq_zero`,
  `Papers.«arxiv-2509.02487».toSphere_stableSet_undesired_eq_zero`,
  `Papers.«arxiv-2509.02487».conic_almostGlobalAsymptoticStability`,
  `Papers.«arxiv-2509.02487».conic_stabilization_mainTheorem`,
  `Papers.«arxiv-2509.02487».section73_conic_stabilization`: trajectory convergence to equilibria,
  spherical measure zero of undesired stable sets, Claim 2 and full Theorem 1
  (`\label{maintheorem:conic_constraints}`), and instantiation on the Section 7.3 `S³` parameters.

## Source correspondence

`main.tex` (`arXiv:2509.02487`), Section 4, Appendix D, and
Appendix E: `\label{jacobian_expression_navigation}` (`conicJacobian`),
`\label{jacobian_at_minus_xd}` (`conicJacobian_neg_xd_eigenspace`),
`\label{final_expression_of_eigenvalue_analysis}` (`conicJacobian_undesired_eigenspace`),
`\label{maintheorem:conic_constraints}` (`conic_almostGlobalAsymptoticStability`,
`conic_stabilization_mainTheorem`), and Section 7.3 (`section73_conic_stabilization`).
-/

@[expose] public section

open Metric Filter MeasureTheory Measure
open scoped ContDiff RealInnerProductSpace Topology ENNReal NNReal

namespace Papers.arxiv_2509_02487

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Closed-Loop Jacobian and Spectral Analysis -/

section ConicJacobianAnalysis

private lemma conicParams_U_eq {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    P.U i = conicObstacle (P.g i) (P.ξ i) := (rfl)

private lemma conicParams_deltaLo_eq {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    P.deltaLo i = 1 - Real.cos (P.ξ i) := (rfl)

private lemma conicParams_deltaHi_eq {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    P.deltaHi i = 1 - Real.cos (P.ξ i + Real.arccos (1 - P.ε)) := (rfl)

private lemma conicIndividualControl_eq {ι : Type*} (P : ConicNavigationParams E ι) (i : ι)
    (x : E) :
    conicIndividualControl P i x =
      P.barrier i (sphericalSep x (P.g i : E)) • (P.xd : E) -
        (deriv (P.barrier i) (sphericalSep x (P.g i : E)) * sphericalSep x (P.xd : E)) •
          (P.g i : E) := (rfl)

private lemma conicControl_eq {ι : Type*} (P : ConicNavigationParams E ι) (x : E) :
    conicControl P x = by
      classical
      exact if h : ∃ i, P.deltaLo i ≤ sphericalSep x (P.g i : E) ∧
          sphericalSep x (P.g i : E) ≤ P.deltaHi i then
        (P.k₁ / (P.barrier h.choose (sphericalSep x (P.g h.choose : E)) +
          sphericalSep x (P.xd : E)) ^ 2) • conicIndividualControl P h.choose x
      else
        (P.k₁ / (1 + sphericalSep x (P.xd : E)) ^ 2) • (P.xd : E) := (rfl)

private lemma obstacleBeta_eq {ι : Type*} (P : ConicNavigationParams E ι) (x : E) :
    obstacleBeta P x = by
      classical
      exact if h : ∃ i, sphericalSep x (P.g i : E) ≤ P.deltaHi i then
        P.barrier h.choose (sphericalSep x (P.g h.choose : E))
      else 1 := (rfl)

private lemma navigationFunc_eq {ι : Type*} (P : ConicNavigationParams E ι) (x : E) :
    navigationFunc P x =
      P.k₁ * sphericalSep x (P.xd : E) / (sphericalSep x (P.xd : E) + obstacleBeta P x) := (rfl)

private lemma conicBarrier_extend_eq {Δ_lo Δ_hi : ℝ} (h : ConicBarrier Δ_lo Δ_hi) (p : ℝ) :
    h.extend p = if p ≤ Δ_hi then h.toFun p else 1 := (rfl)

private lemma inner_self_eq_one_unit (x : sphere (0 : E) 1) : ⟪(x : E), (x : E)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

private lemma cos_arccos_inner (a b : sphere (0 : E) 1) :
    Real.cos (Real.arccos ⟪(a : E), (b : E)⟫) = ⟪(a : E), (b : E)⟫ :=
  Real.cos_arccos (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere a)
    (norm_eq_of_mem_sphere b)) (real_inner_le_one_of_norm_eq_one
    (norm_eq_of_mem_sphere a) (norm_eq_of_mem_sphere b))

private lemma cos_arccos_inner_of_mem {u v : E} (hu : u ∈ sphere (0 : E) 1)
    (hv : v ∈ sphere (0 : E) 1) : Real.cos (Real.arccos ⟪u, v⟫) = ⟪u, v⟫ :=
  cos_arccos_inner ⟨u, hu⟩ ⟨v, hv⟩

/-- Closed-loop Jacobian linear operator `J(x) : E →ₗ[ℝ] E` of the system `ẋ = P(x) u(x)`
(`\label{jacobian_expression_navigation}`, Eqs. (31)–(33)). -/
noncomputable def conicJacobian {ι : Type*} (P : ConicNavigationParams E ι)
    (x : sphere (0 : E) 1) : E →ₗ[ℝ] E := by
  classical
  let du : E →ₗ[ℝ] E :=
    if h : ∃ i, P.deltaLo i ≤ sphericalSep (x : E) (P.g i : E) ∧
        sphericalSep (x : E) (P.g i : E) ≤ P.deltaHi i then
      let i := h.choose
      let dg := sphericalSep (x : E) (P.g i : E)
      let dxd := sphericalSep (x : E) (P.xd : E)
      let hi := P.barrier i dg
      let dhi := deriv (P.barrier i) dg
      let ddhi := deriv (deriv (P.barrier i)) dg
      let ψ := P.k₁ / (dxd + hi) ^ 2
      let gradψ := (2 * P.k₁ / (dxd + hi) ^ 3) • ((P.xd : E) + dhi • (P.g i : E))
      let duic : E →ₗ[ℝ] E :=
        dhi • ((innerSL ℝ (P.xd : E)).toLinearMap.smulRight (P.g i : E) -
          (innerSL ℝ (P.g i : E)).toLinearMap.smulRight (P.xd : E)) +
        (ddhi * dxd) • ((innerSL ℝ (P.g i : E)).toLinearMap.smulRight (P.g i : E))
      (innerSL ℝ gradψ).toLinearMap.smulRight (conicIndividualControl P i (x : E)) + ψ • duic
    else
      (2 * P.k₁ / (1 + sphericalSep (x : E) (P.xd : E)) ^ 3) •
        ((innerSL ℝ (P.xd : E)).toLinearMap.smulRight (P.xd : E))
  exact (sphereProj (x : E)).toLinearMap.comp du -
    (innerSL ℝ (conicControl P (x : E))).toLinearMap.smulRight (x : E) -
    ⟪(x : E), conicControl P (x : E)⟫ • LinearMap.id

theorem conicJacobian_apply {ι : Type*} (P : ConicNavigationParams E ι)
    (x : sphere (0 : E) 1) (v : E) :
    conicJacobian P x v = by
      classical
      exact sphereProj (x : E) (if h : ∃ i, P.deltaLo i ≤ sphericalSep (x : E) (P.g i : E) ∧
          sphericalSep (x : E) (P.g i : E) ≤ P.deltaHi i then
        let i := h.choose
        let dg := sphericalSep (x : E) (P.g i : E)
        let dxd := sphericalSep (x : E) (P.xd : E)
        let hi := P.barrier i dg
        let dhi := deriv (P.barrier i) dg
        let ddhi := deriv (deriv (P.barrier i)) dg
        let ψ := P.k₁ / (dxd + hi) ^ 2
        let gradψ := (2 * P.k₁ / (dxd + hi) ^ 3) • ((P.xd : E) + dhi • (P.g i : E))
        ⟪gradψ, v⟫ • conicIndividualControl P i (x : E) +
          ψ • (dhi • (⟪(P.xd : E), v⟫ • (P.g i : E) - ⟪(P.g i : E), v⟫ • (P.xd : E)) +
            (ddhi * dxd * ⟪(P.g i : E), v⟫) • (P.g i : E))
      else
        ((2 * P.k₁ / (1 + sphericalSep (x : E) (P.xd : E)) ^ 3) * ⟪(P.xd : E), v⟫) • (P.xd : E)) -
      ⟪conicControl P (x : E), v⟫ • (x : E) -
      ⟪(x : E), conicControl P (x : E)⟫ • v := by
  classical
  simp only [conicJacobian, LinearMap.sub_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, LinearMap.smulRight_apply, innerSL_apply_apply,
    LinearMap.smul_apply, LinearMap.id_apply]
  split_ifs with h
  · simp only [LinearMap.add_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_smul]
  · simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, smul_smul]

/-- **Jacobian spectrum at `x_d`** (Eq. (34)): `J(x_d) = -k₁ (I + x_d x_dᵀ)`, having eigenvalue
`-2 k₁` along `x_d` and `-k₁` on `T_{x_d}(Sⁿ)`. -/
theorem conicJacobian_xd_eigenspace (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*}
    (P : ConicNavigationParams E ι) :
    conicJacobian P P.xd (P.xd : E) = (-2 * P.k₁) • (P.xd : E) ∧
      ∀ v ∈ sphereTangent P.xd, conicJacobian P P.xd v = (-P.k₁) • v := by
  classical
  have hno : ¬ ∃ i, P.deltaLo i ≤ sphericalSep (P.xd : E) (P.g i : E) ∧
      sphericalSep (P.xd : E) (P.g i : E) ≤ P.deltaHi i := by
    rintro ⟨i, hi⟩
    have hmem_i := ((mem_pNeighborhood_conicObstacle_iff hdim P.xd (P.g i) (P.hξ i).1 P.hε_pos
      (P.ξ_add_arccos_lt_pi hdim i)).2 hi).1
    exact P.hxd_safe (mem_dilation.2 ⟨⟨P.g i,
      mem_combinedUnsafeSet.2 ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩⟩,
      le_trans (csInf_le_csInf
        ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg P.xd.2 a.2⟩
        (Set.Nonempty.image _ ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)
        (Set.image_mono fun a ha ↦ mem_combinedUnsafeSet.2 ⟨i, ha⟩)) hmem_i.2⟩)
  have hctrl : conicControl P (P.xd : E) = P.k₁ • (P.xd : E) := by
    simp only [conicControl_eq, hno, ↓reduceDIte, sphericalSep_self P.xd.2]
    norm_num
  have hJ : ∀ v : E, conicJacobian P P.xd v = (-P.k₁) • (v + ⟪(P.xd : E), v⟫ • (P.xd : E)) := by
    intro v; rw [conicJacobian_apply]
    simp only [hno, ↓reduceDIte, map_smul, sphereProj_self_of_mem P.xd.2, smul_zero, zero_sub,
      hctrl, real_inner_smul_left, real_inner_smul_right, inner_self_eq_one_unit P.xd, mul_one]
    module
  refine ⟨by rw [hJ, inner_self_eq_one_unit P.xd]; module, fun v hv ↦ ?_⟩
  rw [mem_sphereTangent, real_inner_comm] at hv; rw [hJ, hv]; simp

private lemma neg_xd_sphericalSep_eq_deltaHi (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*}
    (P : ConicNavigationParams E ι) (hnxd : -P.xd ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U))
    {i : ι} (hmem_p : -P.xd ∈ pNeighborhood P.ε (P.U i)) :
    sphericalSep (-P.xd : E) (P.g i : E) = P.deltaHi i := by
  have hIcc := (mem_pNeighborhood_conicObstacle_iff hdim (-P.xd) (P.g i) (P.hξ i).1 P.hε_pos
    (P.ξ_add_arccos_lt_pi hdim i)).1 hmem_p
  refine le_antisymm hIcc.2 ?_
  by_contra! hlt
  have hU_ne : (combinedUnsafeSet P.U).Nonempty :=
    ⟨P.g i, mem_combinedUnsafeSet.2 ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩⟩
  have hge := (mem_erodedFreeSpace_iff_of_nonempty hU_ne).1 hnxd |>.2
  have hd_i : sphericalSetSep (-P.xd) (P.U i) < P.ε := by
    rw [conicParams_U_eq P i, sphericalSetSep_conicObstacle hdim (-P.xd) (P.g i) (P.hξ i)]
    split_ifs with hcos
    · exact P.hε_pos
    · have hcos_arc : Real.cos (Real.arccos (1 - P.ε)) = 1 - P.ε :=
        Real.cos_arccos (by linarith [P.ε_lt_one]) (by linarith [P.hε_pos])
      have hmem_nxd : (-(P.xd : E)) ∈ sphere (0 : E) 1 := by
        rw [← coe_neg_sphere]; exact (-P.xd).2
      have hcos_nxd : ¬Real.cos (P.ξ i) ≤ ⟪(-(P.xd : E)), (P.g i : E)⟫ := by
        rwa [← coe_neg_sphere]
      have hlt_nxd :
          1 - ⟪(-(P.xd : E)), (P.g i : E)⟫ < 1 - Real.cos (P.ξ i + Real.arccos (1 - P.ε)) := by
        simpa only [conicParams_deltaHi_eq P i, sphericalSep_apply, coe_neg_sphere] using hlt
      have h1 : Real.arccos ⟪(-(P.xd : E)), (P.g i : E)⟫ < P.ξ i + Real.arccos (1 - P.ε) := by
        by_contra! hle'
        have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
          (by linarith [(P.hξ i).1, P.arccos_one_sub_ε_pos]) (Real.arccos_le_pi _) hle'
        rw [cos_arccos_inner_of_mem hmem_nxd (P.g i).2] at hcm
        linarith
      have hsub_nn : 0 ≤ Real.arccos ⟪(-(P.xd : E)), (P.g i : E)⟫ - P.ξ i := by
        by_contra! hneg
        have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
          (Real.arccos_nonneg _) (P.hξ i).2.le (sub_neg.1 hneg).le
        rw [cos_arccos_inner_of_mem hmem_nxd (P.g i).2] at hcm
        exact hcos_nxd hcm
      have hcm := Real.cos_lt_cos_of_nonneg_of_le_pi hsub_nn
        (Real.arccos_le_pi (1 - P.ε)) (sub_lt_iff_lt_add'.2 h1)
      rw [coe_neg_sphere]; linarith
  have hlt_ε : sphericalSetSep (-P.xd) (combinedUnsafeSet P.U) < P.ε :=
    lt_of_le_of_lt (csInf_le_csInf
      ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg (-P.xd).2 a.2⟩
      (Set.Nonempty.image _ ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)
      (Set.image_mono fun a ha ↦ mem_combinedUnsafeSet.2 ⟨i, ha⟩)) hd_i
  linarith

/-- **Jacobian spectrum at `-x_d ∈ M_ε`** (`\label{jacobian_at_minus_xd}`, Eq. (35)): whether
`-x_d` lies in the interior or on the boundary `∂M_ε`, `J(-x_d) = (k₁ / 9) (I + x_d x_dᵀ)`, having
eigenvalue `2 k₁ / 9` along `x_d` and `k₁ / 9` on `T_{-x_d}(Sⁿ)`. -/
theorem conicJacobian_neg_xd_eigenspace (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*}
    (P : ConicNavigationParams E ι)
    (hnxd : -P.xd ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U)) :
    conicJacobian P (-P.xd) (P.xd : E) = (2 * P.k₁ / 9) • (P.xd : E) ∧
      ∀ v ∈ sphereTangent (-P.xd), conicJacobian P (-P.xd) v = (P.k₁ / 9) • v := by
  classical
  have hd_xd : sphericalSep (-P.xd : E) (P.xd : E) = 2 := by
    simp [sphericalSep_apply]; ring
  have hproj_xd : sphereProj (-P.xd : E) (P.xd : E) = 0 := by
    have h1 := sphereProj_self_of_mem (-P.xd).2
    rw [coe_neg_sphere, map_neg, neg_eq_zero] at h1; exact h1
  have hJ : ∀ v : E,
      conicJacobian P (-P.xd) v = (P.k₁ / 9) • (v + ⟪(P.xd : E), v⟫ • (P.xd : E)) := by
    intro v; rw [conicJacobian_apply]
    by_cases hex : ∃ i, P.deltaLo i ≤ sphericalSep (-P.xd : E) (P.g i : E) ∧
        sphericalSep (-P.xd : E) (P.g i : E) ≤ P.deltaHi i
    · set i := hex.choose
      have hhi := neg_xd_sphericalSep_eq_deltaHi hdim P hnxd
        ((mem_pNeighborhood_conicObstacle_iff hdim (-P.xd) (P.g i) (P.hξ i).1 P.hε_pos
          (P.ξ_add_arccos_lt_pi hdim i)).2 hex.choose_spec)
      have hctrl : conicControl P (-P.xd : E) = (P.k₁ / 9) • (P.xd : E) := by
        simp only [conicControl_eq, hex, ↓reduceDIte]
        change (P.k₁ / (P.barrier i (sphericalSep (-P.xd : E) (P.g i : E)) +
          sphericalSep (-P.xd : E) (P.xd : E)) ^ 2) • conicIndividualControl P i (-P.xd : E) = _
        rw [conicIndividualControl_eq, hhi, hd_xd, conicParams_deltaHi_eq P i,
          (P.barrier i).map_hi, (P.barrier i).deriv_hi]
        norm_num
      simp only [coe_neg_sphere, hex, ↓reduceDIte]
      change sphereProj (-P.xd : E) (_ • conicIndividualControl P i (-P.xd : E) +
        _ • (_ • (_ - _) + (_ * _ * _) • _)) - _ - _ = _
      rw [conicIndividualControl_eq, hhi, hd_xd, conicParams_deltaHi_eq P i,
        (P.barrier i).map_hi, (P.barrier i).deriv_hi, (P.barrier i).secondDeriv_hi, hctrl]
      simp only [zero_mul, zero_smul, sub_zero, add_zero, one_smul, map_smul, hproj_xd,
        smul_zero, zero_sub, real_inner_smul_left, real_inner_smul_right,
        inner_neg_left, inner_self_eq_one_unit P.xd]; module
    · have hctrl : conicControl P (-P.xd : E) = (P.k₁ / 9) • (P.xd : E) := by
        simp only [conicControl_eq, hex, ↓reduceDIte, hd_xd]; norm_num
      simp only [coe_neg_sphere, hex, ↓reduceDIte, hd_xd, map_smul, hproj_xd, smul_zero,
        zero_sub, hctrl, real_inner_smul_left, real_inner_smul_right, inner_neg_left,
        inner_self_eq_one_unit P.xd]; module
  refine ⟨by rw [hJ, inner_self_eq_one_unit P.xd]; module, fun v hv ↦ ?_⟩
  rw [mem_sphereTangent, coe_neg_sphere, inner_neg_right, neg_eq_zero, real_inner_comm] at hv
  rw [hJ, hv]; simp

/-- The `(dim E - 2)`-dimensional subspace `U_i(x^*) = {p ∈ T_{x^*}(Sⁿ) | pᵀ g_i = 0}`
associated to an undesired equilibrium
`x^* ∈ (\mathcal{E} \cap \mathcal{N}_{\mathcal{E}}^i) \setminus \{\pm x_d\}`
(Section 4, Eq. (36)). -/
noncomputable def undesiredSubspace {ι : Type*} (P : ConicNavigationParams E ι) (i : ι)
    (xStar : sphere (0 : E) 1) : Submodule ℝ E :=
  sphereTangent xStar ⊓ (ℝ ∙ (P.g i : E))ᗮ

theorem mem_undesiredSubspace {ι : Type*} (P : ConicNavigationParams E ι) (i : ι)
    {xStar : sphere (0 : E) 1} {p : E} :
    p ∈ undesiredSubspace P i xStar ↔ p ∈ sphereTangent xStar ∧ ⟪p, (P.g i : E)⟫ = 0 := by
  simp [undesiredSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left]

theorem finrank_undesiredSubspace [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {i : ι} {xStar : sphere (0 : E) 1}
    (hxStar : xStar ∈ (conicEquilibriumSet P ∩ conicUndesiredSet P i) \ {P.xd, -P.xd}) :
    Module.finrank ℝ (undesiredSubspace P i xStar) = Module.finrank ℝ E - 2 := by
  let S : Submodule ℝ E := Submodule.span ℝ {(xStar : E), (P.g i : E)}
  have hU_eq : undesiredSubspace P i xStar = Sᗮ := by
    ext p; rw [mem_undesiredSubspace, mem_sphereTangent, Submodule.mem_orthogonal]
    refine ⟨fun ⟨hp1, hp2⟩ u hu ↦ ?_, fun h ↦
      ⟨by rw [real_inner_comm]; exact h _ (Submodule.subset_span (Set.mem_insert _ _)),
        by rw [real_inner_comm]; exact
          h _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, hp1,
      real_inner_comm, hp2, mul_zero, mul_zero, add_zero]
  have hx_ne_g : xStar ≠ P.g i := fun h ↦ by
    have hmem := (interior_subset hxStar.1.2.1).2
    rw [h, conicParams_U_eq P i, interior_conicObstacle (P.g i) (P.hξ i)] at hmem
    have hlt1 : Real.cos (P.ξ i) < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (P.hξ i).2.le (P.hξ i).1
    exact hmem (by simp [hlt1])
  have hx_ne_ng : xStar ≠ -P.g i := fun h ↦ by
    have hlo := (mem_pNeighborhood_conicObstacle_iff hdim xStar (P.g i) (P.hξ i).1 P.hε_pos
      (P.ξ_add_arccos_lt_pi hdim i)).1 (interior_subset hxStar.1.2.1) |>.2
    rw [h] at hlo
    simp only [sphericalSep_apply, coe_neg_sphere, inner_neg_left,
      inner_self_eq_one_unit (P.g i)] at hlo
    have hgt1 : -1 < Real.cos (P.ξ i + Real.arccos (1 - P.ε)) := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi
        (by linarith [(P.hξ i).1, P.arccos_one_sub_ε_pos]) le_rfl (P.ξ_add_arccos_lt_pi hdim i)
    linarith
  have hli : LinearIndependent ℝ ![((xStar : E)), (P.g i : E)] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    by_cases hc1 : c 1 = 0
    · rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc
      have hx0 : (xStar : E) ≠ 0 := fun h0 ↦ by
        have hn := norm_eq_of_mem_sphere xStar; rw [h0, norm_zero] at hn; exact zero_ne_one hn
      intro k; fin_cases k; exacts [hc.resolve_right hx0, hc1]
    · exfalso
      have hgx : (P.g i : E) = -(c 0 / c 1) • (xStar : E) := by
        have h1 : c 1 • (P.g i : E) = -(c 0 • (xStar : E)) := eq_neg_of_add_eq_zero_right hc
        simpa [smul_smul, hc1, div_eq_inv_mul, neg_smul] using congrArg ((c 1)⁻¹ • ·) h1
      have hn := norm_eq_of_mem_sphere (P.g i)
      rw [hgx, norm_smul, norm_eq_of_mem_sphere xStar, mul_one, Real.norm_eq_abs] at hn
      rcases abs_eq zero_le_one |>.1 hn with h_abs | h_abs
      · rw [h_abs, one_smul] at hgx; exact hx_ne_g (Subtype.ext hgx.symm)
      · rw [h_abs, neg_one_smul] at hgx
        exact hx_ne_ng (Subtype.ext (by simp [hgx, coe_neg_sphere]))
  have hS_fin : Module.finrank ℝ S = 2 := by
    have hrange : Set.range ![((xStar : E)), (P.g i : E)] = {(xStar : E), (P.g i : E)} := by
      ext y
      simp only [Set.mem_range, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.exists_fin_two,
        Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    rw [show S = Submodule.span ℝ (Set.range ![((xStar : E)), (P.g i : E)]) by rw [hrange],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hsum := S.finrank_add_finrank_orthogonal; rw [hU_eq]; omega

/-- **Jacobian unstable eigenspace at an undesired equilibrium**
(`\label{final_expression_of_eigenvalue_analysis}`, Eq. (36)): for
`x^* ∈ (\mathcal{E} \cap \mathcal{N}_{\mathcal{E}}^i) \setminus \{\pm x_d\}`, every
`p ∈ undesiredSubspace P i x^*` is an eigenvector of `J(x^*)` with strictly positive eigenvalue
`-(k₁ / (d_s(x^*, x_d) + h_i(d_s(x^*, g_i)))²) * ⟪x^*, u_i^c(x^*)⟫ > 0`. -/
theorem conicJacobian_undesired_eigenspace (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*}
    (P : ConicNavigationParams E ι) {i : ι} {xStar : sphere (0 : E) 1}
    (hxStar : xStar ∈ (conicEquilibriumSet P ∩ conicUndesiredSet P i) \ {P.xd, -P.xd}) :
    let eig := -(P.k₁ / (sphericalSep (xStar : E) (P.xd : E) +
        P.barrier i (sphericalSep (xStar : E) (P.g i : E))) ^ 2) *
      ⟪(xStar : E), conicIndividualControl P i (xStar : E)⟫
    0 < eig ∧ ∀ p ∈ undesiredSubspace P i xStar, conicJacobian P xStar p = eig • p := by
  classical
  have hx_p : xStar ∈ pNeighborhood P.ε (P.U i) := interior_subset hxStar.1.2.1
  have hIcc := (mem_pNeighborhood_conicObstacle_iff hdim xStar (P.g i) (P.hξ i).1 P.hε_pos
    (P.ξ_add_arccos_lt_pi hdim i)).1 hx_p
  have hex : ∃ j, P.deltaLo j ≤ sphericalSep (xStar : E) (P.g j : E) ∧
      sphericalSep (xStar : E) (P.g j : E) ≤ P.deltaHi j := ⟨i, hIcc⟩
  have hch : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (P.disjoint_pNeighborhood hne)
      ((mem_pNeighborhood_conicObstacle_iff hdim xStar (P.g hex.choose) (P.hξ hex.choose).1 P.hε_pos
        (P.ξ_add_arccos_lt_pi hdim hex.choose)).2 hex.choose_spec) hx_p
  have hctrl_eq := conicControl_eq_of_mem_pNeighborhood hdim P hx_p
  have hd_xd_pos : 0 < sphericalSep (xStar : E) (P.xd : E) :=
    lt_of_le_of_ne (sphericalSep_nonneg xStar.2 P.xd.2) fun h0 ↦
      hxStar.2 (Or.inl (Subtype.ext ((sphericalSep_eq_zero_iff xStar.2 P.xd.2).1 h0.symm)))
  have hb_nn := (P.barrier i).nonneg_of_mem_Icc hIcc
  obtain ⟨_, c, hc_neg, hctrl_smul⟩ :=
    equilibrium_interior_pNeighborhood_spec hdim P ⟨hxStar.1.1, hxStar.1.2.1⟩
  rw [hctrl_eq, add_comm (P.barrier i _)] at hctrl_smul
  have hinner_neg : ⟪(xStar : E), conicIndividualControl P i (xStar : E)⟫ < 0 := by
    have h1 := congrArg (⟪(xStar : E), ·⟫) hctrl_smul
    rw [real_inner_smul_right, real_inner_smul_right, inner_self_eq_one_unit xStar, mul_one] at h1
    have hden : 0 < P.k₁ / (sphericalSep (xStar : E) (P.xd : E) +
        P.barrier i (sphericalSep (xStar : E) (P.g i : E))) ^ 2 := div_pos P.hk₁ (by positivity)
    by_contra! hge
    linarith [mul_nonneg hden.le hge]
  refine ⟨mul_pos_of_neg_of_neg (neg_lt_zero.2 (div_pos P.hk₁ (by positivity))) hinner_neg,
    fun p hp ↦ ?_⟩
  obtain ⟨hp_tan, hp_g⟩ := (mem_undesiredSubspace P i).1 hp
  rw [mem_sphereTangent, real_inner_comm] at hp_tan
  rw [real_inner_comm] at hp_g
  obtain ⟨c₁, c₂, _, _, hx_cone⟩ := mem_convexCone.1 hxStar.1.2.2
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_add] at hx_cone
    have hn := norm_eq_of_mem_sphere xStar
    rw [hx_cone, norm_smul, norm_eq_of_mem_sphere (P.g i), mul_one, Real.norm_eq_abs] at hn
    have hgt : xStar = P.g i := Subtype.ext (by
      rw [hx_cone, abs_of_nonneg (by linarith [hn] : 0 ≤ c₂) |>.symm.trans hn, one_smul])
    have hmem := (interior_subset hxStar.1.2.1).2
    rw [hgt, conicParams_U_eq P i, interior_conicObstacle (P.g i) (P.hξ i)] at hmem
    have hlt1 : Real.cos (P.ξ i) < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (P.hξ i).2.le (P.hξ i).1
    exact hmem (by simp [hlt1])
  have hp_xd : ⟪(P.xd : E), p⟫ = 0 := by
    have h0 := congrArg (⟪·, p⟫) hx_cone
    rw [hp_tan, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_neg_left, hp_g, mul_zero, add_zero, eq_comm, mul_eq_zero, neg_eq_zero] at h0
    exact h0.resolve_left hc₁_ne
  have hproj_uic : sphereProj (xStar : E) (conicIndividualControl P i (xStar : E)) = 0 := by
    have h1 := hxStar.1.1.2
    rw [hctrl_eq, map_smul, smul_eq_zero] at h1
    exact h1.resolve_left (div_ne_zero P.hk₁.ne' (by positivity))
  rw [conicJacobian_apply]
  simp only [hex, ↓reduceDIte, hch]
  rw [hp_xd, hp_g, hctrl_eq, add_comm (P.barrier i _)]
  simp only [zero_smul, sub_zero, mul_zero, add_zero, map_smul, hproj_uic, smul_zero,
    real_inner_smul_left, real_inner_smul_right,
    show ⟪conicIndividualControl P i (xStar : E), p⟫ = 0 by
      simp [conicIndividualControl_eq, inner_sub_left, real_inner_smul_left, hp_xd, hp_g]]
  module

end ConicJacobianAnalysis

/-! ### LaSalle Convergence, Zero-Measure Stable Sets, and Theorem 1 -/

section AlmostGlobalStability

/-- Every trajectory starting in `M₀` converges forward in time to an equilibrium point in
`conicEquilibriumSet P` (LaSalle invariance principle on compact `M₀`). -/
theorem conic_tendsto_equilibriumSet [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} [Finite ι] (P : ConicNavigationParams E ι) {x₀ : sphere (0 : E) 1}
    (hx₀ : x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    ∃ xStar ∈ conicEquilibriumSet P,
      Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 xStar) := by
  let M₀ : Set (sphere (0 : E) 1) := erodedFreeSpace 0 (combinedUnsafeSet P.U)
  let γ : ℝ → sphere (0 : E) 1 := fun t ↦ conicFlow hdim P t x₀
  have hγ_cont : Continuous γ :=
    (continuous_conicFlow hdim P).comp (continuous_id.prodMk continuous_const)
  have hmaps : Set.MapsTo γ (Set.Ici 0) M₀ := fun t ht ↦
    conic_forwardInvariant_erodedFreeSpace hdim P hx₀ ht
  let W : sphere (0 : E) 1 → ℝ := fun x ↦ navigationFunc P (x : E)
  have hW_cont_on : ContinuousOn W M₀ := by
    obtain ⟨U, hU_open, hM₀U, hU_cd⟩ := contDiffOn_navigationFunc_ambient hdim P
    exact hU_cd.continuousOn.comp continuous_subtype_val.continuousOn fun x hx ↦ hM₀U ⟨x, hx, rfl⟩
  have hanti : AntitoneOn (W ∘ γ) (Set.Ici 0) :=
    antitoneOn_navigationFunc_along_conicFlow hdim P hx₀
  set c := ⨅ t : Set.Ici (0 : ℝ), (W ∘ γ) t.1
  have hlim : Tendsto (fun t : Set.Ici (0 : ℝ) ↦ (W ∘ γ) t.1) atTop (𝓝 c) :=
    tendsto_atTop_ciInf (fun s t hst ↦ hanti s.2 t.2 hst)
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (navigationFunc_bounds hdim P (hmaps t.2)).1⟩
  have hW_cl : ∀ z, MapClusterPt z atTop γ → z ∈ M₀ ∧ W z = c := by
    intro z hz
    have hzM₀ : z ∈ M₀ := (isClosed_erodedFreeSpace 0 (combinedUnsafeSet P.U)).mem_of_mapClusterPt
      hz (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hmaps ht)
    have hcl_sub : MapClusterPt z atTop (fun t : Set.Ici (0 : ℝ) ↦ γ t.1) := by
      rw [MapClusterPt, clusterPt_iff_forall_mem_closure] at hz ⊢
      intro A hA
      obtain ⟨T, hT⟩ := mem_atTop_sets.1 (mem_map.1 hA)
      refine closure_mono
        (by rintro _ ⟨r, hr, rfl⟩; exact hT ⟨r, T.2.trans hr⟩ hr)
        (hz (γ '' {r : ℝ | T.1 ≤ r}) (image_mem_map (mem_atTop_sets.2 ⟨T.1, fun _ hr ↦ hr⟩)))
    have hcl_W : MapClusterPt (W z) atTop (fun t : Set.Ici (0 : ℝ) ↦ (W ∘ γ) t.1) := by
      rw [MapClusterPt, clusterPt_iff_forall_mem_closure] at hcl_sub ⊢
      intro S hS
      rw [mem_closure_iff_nhds]
      intro B hB
      obtain ⟨u, hu_nhds, hu_sub⟩ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hW_cont_on z hzM₀ hB)
      have hcl_u := mem_closure_iff_nhds.1
        (hcl_sub _ (image_mem_map (mem_map.1 hS))) u hu_nhds
      obtain ⟨_, hxu, t, htS, rfl⟩ := hcl_u
      exact ⟨(W ∘ γ) t.1, hu_sub ⟨hxu, hmaps t.2⟩, htS⟩
    exact ⟨hzM₀, eq_of_nhds_neBot (NeBot.mono hcl_W (inf_le_inf_left _ hlim))⟩
  let φ : Flow ℝ (sphere (0 : E) 1) :=
    { toFun := conicFlow hdim P
      cont' := continuous_conicFlow hdim P
      map_add' := conicFlow_add hdim P
      map_zero' := conicFlow_zero hdim P }
  refine TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset
    (isCompact_erodedFreeSpace 0 (combinedUnsafeSet P.U)) hγ_cont.continuousOn hmaps
    (finite_conicEquilibriumSet hdim P) fun z hz ↦ ?_
  obtain ⟨hzM₀, hzW⟩ := hW_cl z hz
  have hz_free : conicFlow hdim P 0 z ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) := by
    dsimp only [M₀] at hzM₀; rwa [conicFlow_zero]
  have hconst : ∀ s ≥ (0 : ℝ), W (conicFlow hdim P s z) = W z := fun s _ ↦
    (hW_cl _ (Flow.mapClusterPt_atTop_flow (φ := φ) hz s)).2.trans hzW.symm
  have hd0 := (hasDerivAt_navigationFunc_along_conicFlow hdim P hz_free).deriv
  have hderiv0 : deriv (fun s ↦ W (conicFlow hdim P s z)) 0 = 0 := by
    have hslope : Tendsto (slope (fun s ↦ W (conicFlow hdim P s z)) 0) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ W (conicFlow hdim P s z)) 0)) := by
      rw [hd0]
      exact (hasDerivAt_iff_tendsto_slope.1
        (hasDerivAt_navigationFunc_along_conicFlow hdim P hz_free)).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ h ↦ (Set.mem_Ioi.1 h).ne')
    exact tendsto_nhds_unique hslope ((tendsto_const_nhds (x := (0 : ℝ))).congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ by
        simp [slope_def_field, hconst s hs.le]))
  rw [hderiv0, conicFlow_zero] at hd0
  exact ⟨hzM₀, norm_eq_zero.1 (sq_eq_zero_iff.1 (neg_eq_zero.1 hd0.symm))⟩

private lemma barrier_one_sub_le_cube (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    ∃ M ≥ 0, ∃ r > 0, ∀ p ∈ Metric.closedBall (P.deltaHi i) r,
      1 - (P.barrier i).toFun p ≤ M * |p - P.deltaHi i| ^ 3 := by
  set Δ := P.deltaHi i
  let f₀ : ℝ → ℝ := fun p ↦ 1 - (P.barrier i).toFun p
  have hf₀_an : AnalyticAt ℝ f₀ Δ :=
    analyticAt_const.sub ((P.barrier i).analyticOnNhd Δ ⟨(P.deltaLo_lt_deltaHi hdim i).le, le_rfl⟩)
  obtain ⟨r₃, hr₃0, hr₃_an⟩ := Metric.eventually_nhds_iff.1 hf₀_an.eventually_analyticAt
  have hcb_sub : ∀ {q : ℝ}, q ∈ Metric.closedBall Δ (r₃ / 2) → dist q Δ < r₃ := fun hq ↦
    (Metric.mem_closedBall.1 hq).trans_lt (half_lt_self hr₃0)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall Δ (r₃ / 2)).exists_bound_of_continuousOn
    (fun p hp ↦ (hr₃_an (hcb_sub hp)).deriv.deriv.deriv.continuousAt.continuousWithinAt)
  set M := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  have hfd_0 : deriv f₀ Δ = 0 := by
    have hd := ((hasDerivAt_const Δ (1 : ℝ)).sub
      ((((P.barrier i).analyticOnNhd Δ ⟨(P.deltaLo_lt_deltaHi hdim i).le, le_rfl⟩).contDiffAt
        (n := 1) |>.differentiableAt one_ne_zero).hasDerivAt)).deriv
    change deriv f₀ Δ = 0 - deriv (P.barrier i).toFun Δ at hd
    dsimp only [Δ] at hd ⊢
    rw [conicParams_deltaHi_eq P i, (P.barrier i).deriv_hi, sub_zero] at hd; exact hd
  have hfdd_0 : deriv (deriv f₀) Δ = 0 := by
    have han_Δ := (P.barrier i).analyticOnNhd Δ ⟨(P.deltaLo_lt_deltaHi hdim i).le, le_rfl⟩
    have hev : deriv f₀ =ᶠ[𝓝 Δ] (fun _ : ℝ ↦ (0 : ℝ)) - deriv (P.barrier i).toFun := by
      filter_upwards [han_Δ.eventually_analyticAt] with p hp
      exact ((hasDerivAt_const p (1 : ℝ)).sub
        ((hp.contDiffAt (n := 1) |>.differentiableAt one_ne_zero).hasDerivAt)).deriv
    have hd := (((hasDerivAt_const Δ (0 : ℝ)).sub
      ((han_Δ.deriv.contDiffAt
        (n := 1) |>.differentiableAt one_ne_zero).hasDerivAt)).congr_of_eventuallyEq hev).deriv
    dsimp only [Δ] at hd ⊢
    rw [conicParams_deltaHi_eq P i, (P.barrier i).secondDeriv_hi, sub_zero] at hd; exact hd
  have habs_seg : ∀ {p z : ℝ}, z ∈ Set.Icc (min Δ p) (max Δ p) → |z - Δ| ≤ |p - Δ| := by
    intro p z hz; rcases le_total Δ p with hΔp | hpΔ
    · rw [min_eq_left hΔp, max_eq_right hΔp] at hz
      rw [abs_of_nonneg (sub_nonneg.2 hz.1), abs_of_nonneg (sub_nonneg.2 hΔp)]; linarith [hz.2]
    · rw [min_eq_right hpΔ, max_eq_left hpΔ] at hz
      rw [abs_of_nonpos (sub_nonpos.2 hz.2), abs_of_nonpos (sub_nonpos.2 hpΔ)]; linarith [hz.1]
  have hseg_cb : ∀ {q : ℝ}, q ∈ Metric.closedBall Δ (r₃ / 2) →
      ∀ z ∈ Set.Icc (min Δ q) (max Δ q), z ∈ Metric.closedBall Δ (r₃ / 2) := by
    intro q hq z hz
    have hmem_seg : z ∈ segment ℝ Δ q := by
      rcases le_total Δ q with hΔq | hqΔ
      · rw [segment_eq_Icc hΔq]
        rwa [min_eq_left hΔq, max_eq_right hΔq] at hz
      · rw [segment_symm, segment_eq_Icc hqΔ]
        rwa [min_eq_right hqΔ, max_eq_left hqΔ] at hz
    exact (convex_closedBall Δ (r₃ / 2)).segment_subset
      (Metric.mem_closedBall_self (half_pos hr₃0).le) hq hmem_seg
  refine ⟨M, hM_nn, r₃ / 2, half_pos hr₃0, fun p hp ↦ (le_abs_self (f₀ p)).trans ?_⟩
  have hd2 : ∀ q ∈ Metric.closedBall Δ (r₃ / 2), ‖deriv (deriv f₀) q‖ ≤ M * |q - Δ| := fun q hq ↦ by
    have h1 := (convex_closedBall Δ (r₃ / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ ((hr₃_an (hcb_sub hz)).deriv.deriv.contDiffAt (n := 1)
        |>.differentiableAt one_ne_zero))
      (fun z hz ↦ (hM₀ z hz).trans (le_max_left M₀ 0))
      (Metric.mem_closedBall_self (half_pos hr₃0).le) hq
    rw [hfdd_0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs]; exact h1
  have hd1 : ∀ q ∈ Metric.closedBall Δ (r₃ / 2), ‖deriv f₀ q‖ ≤ M * |q - Δ| ^ 2 := fun q hq ↦ by
    have h1 := (convex_Icc (min Δ q) (max Δ q)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ ((hr₃_an (hcb_sub (hseg_cb hq z hz))).deriv.contDiffAt (n := 1)
        |>.differentiableAt one_ne_zero))
      (fun z hz ↦ (hd2 z (hseg_cb hq z hz)).trans
        (mul_le_mul_of_nonneg_left (habs_seg hz) hM_nn))
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    rw [hfd_0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs]
    linarith [show M * |q - Δ| * |q - Δ| = M * |q - Δ| ^ 2 by ring]
  have h1 := (convex_Icc (min Δ p) (max Δ p)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦
      ((hr₃_an (hcb_sub (hseg_cb hp z hz))).contDiffAt (n := 1) |>.differentiableAt one_ne_zero))
    (fun z hz ↦ (hd1 z (hseg_cb hp z hz)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (habs_seg hz) 2) hM_nn))
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hf₀_0 : f₀ Δ = 0 := by
    dsimp only [f₀, Δ]; rw [conicParams_deltaHi_eq P i, (P.barrier i).map_hi, sub_self]
  rw [hf₀_0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  linarith [show M * |p - Δ| ^ 2 * |p - Δ| = M * |p - Δ| ^ 3 by ring]

private lemma exists_local_obstacleBeta_eq_barrier (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1} {i : ι}
    (hx : x ∈ dilation (P.ε + (1 - Real.cos P.δ - P.ε) / 2) (P.U i)) :
    ∃ r > 0, ∀ y ∈ Metric.ball (x : E) r,
      obstacleBeta P y = (P.barrier i).extend (sphericalSep y (P.g i : E)) := by
  classical
  set η : ℝ := (1 - Real.cos P.δ - P.ε) / 2
  set γ : ℝ := (P.δ - Real.arccos (1 - P.ε)) / 4
  have hγ : 0 < γ := by have hlt := P.arccos_one_sub_ε_lt_δ; dsimp [γ]; linarith
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by
    dsimp [γ]; linarith [P.hnonOverlap.2.1, Real.arccos_nonneg (1 - P.ε), Real.pi_pos])
  have hj_gap : ∀ j, j ≠ i →
      P.deltaHi j + 2 * Real.sin γ ^ 2 ≤ sphericalSep (x : E) (P.g j : E) := by
    intro j hjne
    have hd_j : 1 - Real.cos P.δ ≤ sphericalSetSep x (P.U j) := by
      by_contra! hlt
      set ε' := max (P.ε + η) (sphericalSetSep x (P.U j))
      have hε'0 : 0 < ε' :=
        lt_of_lt_of_le (by have h := P.hε_delta; dsimp [η]; linarith [P.hε_pos]) (le_max_left _ _)
      have hε'δ : ε' < 1 - Real.cos P.δ :=
        max_lt (by have h := P.hε_delta; dsimp [η]; linarith) hlt
      exact Set.disjoint_left.1
        (disjoint_dilation_of_nonOverlapping P.hnonOverlap hε'0 hε'δ hjne.symm)
        ⟨hx.1, hx.2.trans (le_max_left _ _)⟩
        ⟨⟨P.g j, self_mem_conicObstacle (P.g j) (P.hξ j)⟩, le_max_right _ _⟩
    rw [conicParams_U_eq P j, sphericalSetSep_conicObstacle hdim x (P.g j) (P.hξ j)] at hd_j
    split_ifs at hd_j with hle
    · have hδ_pi : P.δ < Real.pi := by linarith [P.hnonOverlap.2.1, Real.pi_pos]
      have hlt1 : Real.cos P.δ < 1 := by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδ_pi.le P.hnonOverlap.1
      linarith
    · push Not at hle
      have harc_le : P.δ ≤ Real.arccos ⟪(x : E), (P.g j : E)⟫ - P.ξ j := by
        by_contra! hlt
        have hsub_nn : 0 ≤ Real.arccos ⟪(x : E), (P.g j : E)⟫ - P.ξ j := by
          by_contra! hneg
          have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
            (Real.arccos_nonneg _) (P.hξ j).2.le (by linarith)
          rw [cos_arccos_inner] at hcm; exact hle.not_ge hcm
        have hlt' := Real.cos_lt_cos_of_nonneg_of_le_pi hsub_nn
          (by linarith [P.hnonOverlap.2.1, Real.pi_pos]) hlt
        linarith
      set u := P.ξ j + Real.arccos (1 - P.ε)
      have hu0 : 0 < u := by linarith [(P.hξ j).1, P.arccos_one_sub_ε_pos]
      have hle' : u + 2 * γ ≤ Real.arccos ⟪(x : E), (P.g j : E)⟫ := by
        have hlt := P.arccos_one_sub_ε_lt_δ; dsimp [u, γ]; linarith
      have harc_pi := Real.arccos_le_pi ⟪(x : E), (P.g j : E)⟫
      have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) harc_pi hle'
      rw [cos_arccos_inner] at hmono
      have hsub : Real.cos u - Real.cos (u + 2 * γ) = 2 * Real.sin (u + γ) * Real.sin γ := by
        have h1 : Real.cos u = Real.cos ((u + γ) - γ) := by congr 1; ring
        have h2 : Real.cos (u + 2 * γ) = Real.cos ((u + γ) + γ) := by congr 1; ring
        rw [h1, h2, Real.cos_sub (u + γ) γ, Real.cos_add (u + γ) γ]; ring
      have hsin_ge : Real.sin γ ≤ Real.sin (u + γ) := by
        by_cases hmid : u + γ ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid (by linarith)
        · push Not at hmid; rw [← Real.sin_pi_sub (u + γ)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by linarith) (by linarith)
      simp only [conicParams_deltaHi_eq P j, sphericalSep_apply]; nlinarith
  refine ⟨Real.sin γ ^ 2, sq_pos_of_ne_zero hsinγ_pos.ne', fun y hy ↦ ?_⟩
  have hno_other : ∀ j, j ≠ i → P.deltaHi j < sphericalSep y (P.g j : E) := fun j hjne ↦ by
    have hlip := (lipschitzWith_sphericalSep (P.g j).2).dist_le_mul y (x : E)
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
    have hcl := abs_sub_lt_iff.1 (lt_of_le_of_lt hlip (Metric.mem_ball.1 hy))
    linarith [hj_gap j hjne, sq_pos_of_ne_zero hsinγ_pos.ne']
  by_cases hy_i : sphericalSep y (P.g i : E) ≤ P.deltaHi i
  · have hex_y : ∃ j, sphericalSep y (P.g j : E) ≤ P.deltaHi j := ⟨i, hy_i⟩
    have hch : hex_y.choose = i := by
      by_contra hne; linarith [hno_other hex_y.choose hne, hex_y.choose_spec]
    simp only [obstacleBeta_eq, hex_y, ↓reduceDIte]; rw [hch]
    simp only [conicBarrier_extend_eq, conicParams_deltaHi_eq] at hy_i ⊢; split_ifs; rfl
  · have hno_y : ¬ ∃ j, sphericalSep y (P.g j : E) ≤ P.deltaHi j := by
      rintro ⟨j, hj⟩; by_cases hji : j = i
      · subst hji; exact hy_i hj
      · linarith [hno_other j hji, hj]
    simp only [obstacleBeta_eq, hno_y, ↓reduceDIte]
    simp only [conicBarrier_extend_eq, conicParams_deltaHi_eq] at hy_i ⊢; split_ifs; rfl

private lemma strictLocalMax_navigationFunc_at_neg_xd [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι)
    (hnxd : -P.xd ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U)) :
    ∃ ρ > 0, ∀ x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U), x ≠ -P.xd → dist x (-P.xd) < ρ →
      navigationFunc P (x : E) < navigationFunc P (-P.xd : E) := by
  have hd_nxd_xd : sphericalSep (-P.xd : E) (P.xd : E) = 2 := by
    simp [sphericalSep_apply]; ring
  have hd_sep_xd : ∀ x : sphere (0 : E) 1,
      sphericalSep (x : E) (P.xd : E) = 2 - dist x (-P.xd) ^ 2 / 2 := fun x ↦ by
    have hd := dist_sq_unitSphere_eq x (-P.xd)
    rw [coe_neg_sphere, inner_neg_right] at hd; rw [sphericalSep_apply]; linarith
  by_cases hex : ∃ i, -P.xd ∈ pNeighborhood P.ε (P.U i)
  · obtain ⟨i, hi⟩ := hex
    have hhi := neg_xd_sphericalSep_eq_deltaHi hdim P hnxd hi
    have hdil : -P.xd ∈ dilation (P.ε + (1 - Real.cos P.δ - P.ε) / 2) (P.U i) :=
      ⟨hi.1.1, hi.1.2.trans (by have h := P.hε_delta; linarith [P.hε_pos])⟩
    obtain ⟨rβ, hrβ0, hβ_loc⟩ := exists_local_obstacleBeta_eq_barrier hdim P hdil
    have hβ_nxd : obstacleBeta P (-P.xd : E) = 1 := by
      rw [← coe_neg_sphere, hβ_loc _ (Metric.mem_ball_self hrβ0), coe_neg_sphere, hhi,
        conicBarrier_extend_eq, conicParams_deltaHi_eq P i,
        ite_eq_left_iff.2 (fun h ↦ absurd le_rfl h), (P.barrier i).map_hi]
    have hW_nxd : navigationFunc P (-P.xd : E) = 2 * P.k₁ / 3 := by
      rw [navigationFunc_eq, hd_nxd_xd, hβ_nxd]; ring
    obtain ⟨M, hM_nn, r₃, hr₃0, h_taylor⟩ := barrier_one_sub_le_cube hdim P i
    refine ⟨min (min rβ r₃) (min 1 (1 / (4 * M + 1))),
      lt_min (lt_min hrβ0 hr₃0) (lt_min zero_lt_one (by positivity)), fun x hx hx_ne hx_dist ↦ ?_⟩
    have hr_pos : 0 < dist x (-P.xd) := dist_pos.2 hx_ne
    have hr_lt1 : dist x (-P.xd) < 1 :=
      hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hdiff_p : |sphericalSep (x : E) (P.g i : E) - P.deltaHi i| ≤ dist x (-P.xd) := by
      have hlip := (lipschitzWith_sphericalSep (P.g i).2).dist_le_mul (x : E) (-P.xd : E)
      rwa [Real.dist_eq, NNReal.coe_one, one_mul, hhi] at hlip
    have hx_ball_β : (x : E) ∈ Metric.ball (-P.xd : E) rβ :=
      Metric.mem_ball.2 (hx_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hβ_bound : 1 - obstacleBeta P (x : E) ≤ M * dist x (-P.xd) ^ 3 := by
      rw [hβ_loc (x : E) hx_ball_β]; rw [conicBarrier_extend_eq]; split_ifs with hle
      · have hp_cb : sphericalSep (x : E) (P.g i : E) ∈ Metric.closedBall (P.deltaHi i) r₃ :=
          Metric.mem_closedBall.2 <| by
            rw [Real.dist_eq]
            exact hdiff_p.trans (hx_dist.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
        exact (h_taylor _ hp_cb).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdiff_p 3) hM_nn)
      · rw [sub_self]; exact mul_nonneg hM_nn (pow_nonneg dist_nonneg 3)
    have hβ_nn : 0 ≤ obstacleBeta P (x : E) := by
      rw [hβ_loc (x : E) hx_ball_β]; rw [conicBarrier_extend_eq]; split_ifs with hle
      · refine (P.barrier i).nonneg_of_mem_Icc ⟨?_, hle⟩
        have hni : x ∉ interior (P.U i) := fun h ↦ hx.1 (interior_mono (Set.subset_iUnion P.U i) h)
        rw [conicParams_U_eq P i, interior_conicObstacle (P.g i) (P.hξ i),
          Set.mem_ofPred_eq, not_lt] at hni
        simp only [sphericalSep_apply]; linarith
      · exact zero_le_one
    have h4M : 4 * M * dist x (-P.xd) < 1 := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * M + 1)).1
        (hx_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))); linarith
    have hd_pos : 0 < sphericalSep (x : E) (P.xd : E) := by rw [hd_sep_xd]; nlinarith
    have h2β_gt : sphericalSep (x : E) (P.xd : E) < 2 * obstacleBeta P (x : E) := by
      rw [hd_sep_xd]; have hsq_pos := sq_pos_of_ne_zero hr_pos.ne'
      rw [show dist x (-P.xd) ^ 3 = dist x (-P.xd) ^ 2 * dist x (-P.xd) by ring] at hβ_bound
      nlinarith
    rw [hW_nxd, navigationFunc_eq, div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [P.hk₁]
  · push Not at hex
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      have hU_ne : (combinedUnsafeSet P.U).Nonempty := ⟨P.g i₀,
        mem_combinedUnsafeSet.2 ⟨i₀, self_mem_conicObstacle (P.g i₀) (P.hξ i₀)⟩⟩
      have hsep_gt : P.ε < sphericalSetSep (-P.xd) (combinedUnsafeSet P.U) := by
        refine lt_of_le_of_ne ((mem_erodedFreeSpace_iff_of_nonempty hU_ne).1 hnxd).2 fun heq ↦ ?_
        obtain ⟨a, haU, ha_eq⟩ :=
          exists_mem_sphericalSetSep_eq (-P.xd) (isClosed_combinedUnsafeSet P) hU_ne
        obtain ⟨i, hi⟩ := mem_combinedUnsafeSet.1 haU
        exact hex i ⟨⟨⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩,
          (sphericalSetSep_le_of_mem hi).trans (ha_eq.trans heq.symm).le⟩,
          fun h ↦ hnxd.1 (interior_mono (Set.subset_iUnion P.U i) h)⟩
      have hW_nxd : navigationFunc P (-P.xd : E) = 2 * P.k₁ / 3 := by
        classical
        have hno : ¬ ∃ i, sphericalSep (-P.xd : E) (P.g i : E) ≤ P.deltaHi i := by
          rintro ⟨i, hi⟩
          have hni : -P.xd ∉ interior (P.U i) := fun h ↦
            hnxd.1 (interior_mono (Set.subset_iUnion P.U i) h)
          rw [conicParams_U_eq P i, interior_conicObstacle (P.g i) (P.hξ i),
            Set.mem_ofPred_eq, not_lt] at hni
          exact hex i ((mem_pNeighborhood_conicObstacle_iff hdim (-P.xd) (P.g i) (P.hξ i).1 P.hε_pos
            (P.ξ_add_arccos_lt_pi hdim i)).2
            ⟨(by simp only [sphericalSep_apply]; linarith), hi⟩)
        rw [navigationFunc_eq, hd_nxd_xd]; simp only [obstacleBeta_eq, hno, ↓reduceDIte]; ring
      refine ⟨min 1 ((sphericalSetSep (-P.xd) (combinedUnsafeSet P.U) - P.ε) / 2),
        lt_min zero_lt_one (half_pos (sub_pos.2 hsep_gt)), fun x hx hx_ne hx_dist ↦ ?_⟩
      have hno_p : ∀ i, x ∉ pNeighborhood P.ε (P.U i) := fun i hxp ↦ by
        have hle_ε : sphericalSetSep x (combinedUnsafeSet P.U) ≤ P.ε :=
          (csInf_le_csInf ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg x.2 a.2⟩
            (Set.Nonempty.image _ ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)
            (Set.image_mono fun a ha ↦ mem_combinedUnsafeSet.2 ⟨i, ha⟩)).trans hxp.1.2
        have hlip := (lipschitzWith_sphericalSetSep hU_ne).dist_le_mul (-P.xd) x
        rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm] at hlip
        have hlt_ρ := hx_dist.trans_le (min_le_right _ _)
        linarith [(abs_le.1 hlip).2]
      classical
      have hno : ¬ ∃ i, sphericalSep (x : E) (P.g i : E) ≤ P.deltaHi i := by
        rintro ⟨i, hi⟩
        have hni : x ∉ interior (P.U i) := fun h ↦ hx.1 (interior_mono (Set.subset_iUnion P.U i) h)
        rw [conicParams_U_eq P i, interior_conicObstacle (P.g i) (P.hξ i),
          Set.mem_ofPred_eq, not_lt] at hni
        exact hno_p i ((mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
          (P.ξ_add_arccos_lt_pi hdim i)).2
          ⟨(by simp only [sphericalSep_apply]; linarith), hi⟩)
      have hβ_one : obstacleBeta P (x : E) = 1 := by simp only [obstacleBeta_eq, hno, ↓reduceDIte]
      have hd_lt2 : sphericalSep (x : E) (P.xd : E) < 2 := by
        rw [hd_sep_xd]; linarith [sq_pos_of_ne_zero (dist_pos.2 hx_ne).ne']
      have hd_nn := sphericalSep_nonneg x.2 P.xd.2
      rw [hW_nxd, navigationFunc_eq, hβ_one, div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [P.hk₁]
    · have hemp : IsEmpty ι := not_nonempty_iff.1 hι
      have hβ_all : ∀ y : E, obstacleBeta P y = 1 := fun y ↦ by
        simp [obstacleBeta_eq]
      have hW_nxd : navigationFunc P (-P.xd : E) = 2 * P.k₁ / 3 := by
        rw [navigationFunc_eq, hd_nxd_xd, hβ_all]; ring
      refine ⟨1, zero_lt_one, fun x _ hx_ne _ ↦ ?_⟩
      have hd_lt2 : sphericalSep (x : E) (P.xd : E) < 2 := by
        rw [hd_sep_xd]; linarith [sq_pos_of_ne_zero (dist_pos.2 hx_ne).ne']
      have hd_nn := sphericalSep_nonneg x.2 P.xd.2
      rw [hW_nxd, navigationFunc_eq, hβ_all, div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [P.hk₁]

private lemma conicControl_frontier_obstacle_proj_ne_zero (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1} {i : ι}
    (hx : x ∈ frontier (P.U i)) :
    sphereProj (x : E) (conicControl P (x : E)) ≠ 0 := by
  have hx_inner : ⟪(x : E), (P.g i : E)⟫ = Real.cos (P.ξ i) := by
    rw [conicParams_U_eq P i, frontier_conicObstacle (P.g i) (P.hξ i)] at hx; exact hx
  have hsep_lo : sphericalSep (x : E) (P.g i : E) = P.deltaLo i := by
    simp [conicParams_deltaLo_eq P i, sphericalSep_apply, hx_inner]
  have hΔlt : P.deltaLo i < P.deltaHi i := P.deltaLo_lt_deltaHi hdim i
  have hmem_p : x ∈ pNeighborhood P.ε (P.U i) :=
    (mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
      (P.ξ_add_arccos_lt_pi hdim i)).2 (by rw [hsep_lo]; exact ⟨le_rfl, hΔlt.le⟩)
  have hd_xd_pos : 0 < sphericalSep (x : E) (P.xd : E) :=
    lt_of_le_of_ne (sphericalSep_nonneg x.2 P.xd.2) fun h0 ↦
      P.hxd_safe (mem_dilation.2 ⟨⟨P.g i,
        mem_combinedUnsafeSet.2 ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩⟩,
        le_trans (csInf_le_csInf
          ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg P.xd.2 a.2⟩
          (Set.Nonempty.image _ ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)
          (Set.image_mono fun a ha ↦ mem_combinedUnsafeSet.2 ⟨i, ha⟩))
          ((Subtype.ext ((sphericalSep_eq_zero_iff x.2 P.xd.2).1 h0.symm) : x = P.xd) ▸
            hmem_p.1).2⟩)
  have hdh_pos : 0 < deriv (P.barrier i).toFun (1 - Real.cos (P.ξ i)) :=
    (P.barrier i).deriv_pos _ ⟨le_rfl, hΔlt⟩
  intro h0
  rw [conicControl_eq_of_mem_pNeighborhood hdim P hmem_p, conicIndividualControl_eq,
    hsep_lo, conicParams_deltaLo_eq P i, (P.barrier i).map_lo, zero_smul, zero_sub, smul_neg,
    map_neg, neg_eq_zero, map_smul, map_smul, smul_eq_zero, smul_eq_zero] at h0
  have hproj_g : sphereProj (x : E) (P.g i : E) = 0 :=
    (h0.resolve_left (div_ne_zero P.hk₁.ne' (by positivity))).resolve_left
      (mul_ne_zero hdh_pos.ne' hd_xd_pos.ne')
  obtain ⟨c, hc⟩ := (sphereProj_apply_eq_zero_iff x.2 (P.g i : E)).1 hproj_g
  have hn := norm_eq_of_mem_sphere (P.g i)
  rw [hc, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs] at hn
  have hlt1 : Real.cos (P.ξ i) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (P.hξ i).2.le (P.hξ i).1
  have hgt1 : -1 < Real.cos (P.ξ i) := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (P.hξ i).1.le le_rfl (P.hξ i).2
  rcases abs_eq zero_le_one |>.1 hn with rfl | rfl
  · rw [hc, one_smul, inner_self_eq_one_unit x] at hx_inner; linarith
  · rw [hc, neg_one_smul, inner_neg_right, inner_self_eq_one_unit x] at hx_inner; linarith

private lemma neg_xd_equilibrium_of_tendsto [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {x₀ : sphere (0 : E) 1}
    (hx₀ : x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U))
    (htend : Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 (-P.xd))) :
    -P.xd ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) ∧
      sphereProj ((-P.xd : sphere (0 : E) 1) : E)
        (conicControl P ((-P.xd : sphere (0 : E) 1) : E)) = 0 := by
  have hnxd_M₀ : -P.xd ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) :=
    (isClosed_erodedFreeSpace 0 (combinedUnsafeSet P.U)).mem_of_tendsto htend
      (eventually_atTop.2 ⟨0, fun t ht ↦ conic_forwardInvariant_erodedFreeSpace hdim P hx₀ ht⟩)
  have hflow_fix : ∀ s : ℝ, conicFlow hdim P s (-P.xd) = -P.xd := fun s ↦
    tendsto_nhds_unique
      (((continuous_conicFlow hdim P).comp
        (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp htend)
      ((htend.comp (tendsto_atTop_add_const_left atTop s tendsto_id)).congr fun t ↦
        conicFlow_add hdim P s t x₀)
  have hderiv0 : HasDerivAt (fun s ↦ (conicFlow hdim P s (-P.xd) : E)) 0 0 := by
    simpa [hflow_fix] using hasDerivAt_const (0 : ℝ) (-P.xd : E)
  have hp0 : sphereProj ((-P.xd : sphere (0 : E) 1) : E)
      (conicControl P ((-P.xd : sphere (0 : E) 1) : E)) = 0 := by
    have hd1 := hasDerivAt_conicFlow hdim P (x := -P.xd) (t := 0) (by rwa [conicFlow_zero])
    rw [conicFlow_zero] at hd1
    exact hd1.unique hderiv0
  exact ⟨hnxd_M₀, hp0⟩

private lemma neg_xd_mem_erodedFreeSpace_eps_of_eq
    (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι)
    (hnxd_M₀ : -P.xd ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U))
    (hp0 : sphereProj ((-P.xd : sphere (0 : E) 1) : E)
      (conicControl P ((-P.xd : sphere (0 : E) 1) : E)) = 0) :
    -P.xd ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
  refine ⟨hnxd_M₀.1, fun a ha ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_combinedUnsafeSet.1 ha
  have hnot_int : -P.xd ∉ interior (pNeighborhood P.ε (P.U i)) := fun hint ↦
    (conic_undesired_equilibrium_isolated hdim P ⟨⟨hnxd_M₀, hp0⟩, hint⟩).1.2 rfl
  have hni : (-P.xd : sphere (0 : E) 1) ∉ interior (P.U i) := fun h ↦
    hnxd_M₀.1 (interior_mono (Set.subset_iUnion P.U i) h)
  rw [conicParams_U_eq P i, interior_conicObstacle (P.g i) (P.hξ i),
    Set.mem_ofPred_eq, not_lt] at hni
  have hcos_arc : Real.cos (Real.arccos (1 - P.ε)) = 1 - P.ε :=
    Real.cos_arccos (by linarith [P.ε_lt_one]) (by linarith [P.hε_pos])
  have hsep_ge_ε : P.ε ≤ sphericalSetSep (-P.xd) (P.U i) := by
    rw [conicParams_U_eq P i, sphericalSetSep_conicObstacle hdim (-P.xd) (P.g i) (P.hξ i)]
    split_ifs at ⊢ with hcos
    · have hfr : -P.xd ∈ frontier (P.U i) := by
        rw [conicParams_U_eq P i, frontier_conicObstacle (P.g i) (P.hξ i)]
        exact le_antisymm hni hcos
      exact absurd hp0 (conicControl_frontier_obstacle_proj_ne_zero hdim P hfr)
    · by_cases hxp : -P.xd ∈ pNeighborhood P.ε (P.U i)
      · have hIcc := (mem_pNeighborhood_conicObstacle_iff hdim (-P.xd)
          (P.g i) (P.hξ i).1 P.hε_pos (P.ξ_add_arccos_lt_pi hdim i)).1 hxp
        have hIoo := (interior_pNeighborhood_conicObstacle_iff hdim P i (-P.xd)).not.1 hnot_int
        have hhi : sphericalSep (-P.xd : E) (P.g i : E) = P.deltaHi i := by
          by_cases hlo : P.deltaLo i < sphericalSep (-P.xd : E) (P.g i : E)
          · exact le_antisymm hIcc.2 (not_lt.1 fun hhi ↦ hIoo ⟨hlo, hhi⟩)
          · exfalso
            have hlo' : sphericalSep (-P.xd : E) (P.g i : E) = P.deltaLo i :=
              le_antisymm (not_lt.1 hlo) hIcc.1
            have hfr : -P.xd ∈ frontier (P.U i) := by
              rw [conicParams_U_eq P i, frontier_conicObstacle (P.g i) (P.hξ i)]
              simp only [conicParams_deltaLo_eq P i, sphericalSep_apply] at hlo'
              exact sub_right_inj.1 hlo'
            exact conicControl_frontier_obstacle_proj_ne_zero hdim P hfr hp0
        have harc_eq : Real.arccos ⟪(-P.xd : E), (P.g i : E)⟫ =
            P.ξ i + Real.arccos (1 - P.ε) :=
          Real.injOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
            ⟨add_nonneg (P.hξ i).1.le (Real.arccos_nonneg _), (P.ξ_add_arccos_lt_pi hdim i).le⟩
            (by rw [← coe_neg_sphere, cos_arccos_inner_of_mem (-P.xd).2 (P.g i).2]
                simp only [conicParams_deltaHi_eq P i, sphericalSep_apply] at hhi
                exact sub_right_inj.1 hhi)
        rw [coe_neg_sphere, harc_eq, add_sub_cancel_left, hcos_arc]; ring; exact le_rfl
      · have hhi_lt : P.deltaHi i < sphericalSep (-P.xd : E) (P.g i : E) := by
          by_contra! hle
          exact hxp ((mem_pNeighborhood_conicObstacle_iff hdim (-P.xd)
            (P.g i) (P.hξ i).1 P.hε_pos (P.ξ_add_arccos_lt_pi hdim i)).2
            ⟨(by simp only [sphericalSep_apply]; linarith [hni]), hle⟩)
        have hmem_nxd : (-(P.xd : E)) ∈ sphere (0 : E) 1 := by
          rw [← coe_neg_sphere]; exact (-P.xd).2
        have harc_gt :
            P.ξ i + Real.arccos (1 - P.ε) < Real.arccos ⟪(-(P.xd : E)), (P.g i : E)⟫ := by
          by_contra! hle
          have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
            (Real.arccos_nonneg _) (P.ξ_add_arccos_lt_pi hdim i).le hle
          rw [cos_arccos_inner_of_mem hmem_nxd (P.g i).2] at hcm
          simp only [conicParams_deltaHi_eq P i, sphericalSep_apply] at hhi_lt
          linarith [hhi_lt, hcm]
        have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
          (Real.arccos_nonneg (1 - P.ε))
          ((sub_le_self _ (P.hξ i).1.le).trans (Real.arccos_le_pi _))
          (le_sub_iff_add_le'.2 harc_gt.le)
        rw [coe_neg_sphere]; linarith [hcm, hcos_arc]
  exact hsep_ge_ε.trans (sphericalSetSep_le_of_mem hi)

/-- The stable set of `-x_d` in `M₀` has spherical surface measure zero
(`\label{maintheorem:conic_constraints}`). -/
theorem toSphere_stableSet_neg_xd_eq_zero [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} (P : ConicNavigationParams E ι) :
    (volume : Measure E).toSphere
      {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
        Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 (-P.xd))} = 0 := by
  by_cases hnxd : -P.xd ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U)
  · obtain ⟨ρ, hρ0, hmax⟩ := strictLocalMax_navigationFunc_at_neg_xd hdim P hnxd
    have hsub : {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
        Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 (-P.xd))} ⊆
        ⋃ N : ℕ, (conicFlow hdim P (N : ℝ)) ⁻¹' {-P.xd} := by
      intro x₀ ⟨hx₀, htend⟩
      obtain ⟨T, hT⟩ := eventually_atTop.1 (htend.eventually (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hρ0)))
      obtain ⟨N, hN⟩ := exists_nat_ge T
      refine Set.mem_iUnion.2 ⟨N, Set.mem_singleton_iff.2 ?_⟩
      by_contra hne
      have hN_M₀ := conic_forwardInvariant_erodedFreeSpace hdim P hx₀ (Nat.cast_nonneg N)
      have hW_lt := hmax _ hN_M₀ hne (Metric.mem_ball.1 (hT (N : ℝ) hN))
      have hanti := antitoneOn_navigationFunc_along_conicFlow hdim P hx₀
      have hlim : Tendsto (fun t ↦ navigationFunc P (conicFlow hdim P t x₀ : E)) atTop
          (𝓝 (navigationFunc P (-P.xd : E))) := by
        obtain ⟨U, hU_open, hM₀U, hU_cd⟩ := contDiffOn_navigationFunc_ambient hdim P
        have hnxd_M₀ : -P.xd ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) := by
          rw [erodedFreeSpace_zero_eq]; exact hnxd.1
        exact (hU_cd.continuousOn.continuousAt
          (hU_open.mem_nhds (hM₀U ⟨-P.xd, hnxd_M₀, rfl⟩))).tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp htend)
      have hle := le_of_tendsto hlim (eventually_atTop.2 ⟨(N : ℝ), fun t ht ↦
        hanti (Nat.cast_nonneg N) ((Nat.cast_nonneg N).trans ht) ht⟩)
      linarith
    refine measure_mono_null hsub (measure_iUnion_null fun N ↦ ?_)
    obtain ⟨_, hLip⟩ := lipschitzWith_conicFlow hdim P (-(N : ℝ))
    exact toSphere_preimage_of_lipschitzInverse_null
      (fun x ↦ by rw [← conicFlow_add, neg_add_cancel, conicFlow_zero]) hLip
      (toSphere_singleton_eq_zero (by omega) (-P.xd))
  · have hemp : {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
        Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 (-P.xd))} = ∅ := by
      ext x₀; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx₀ htend
      obtain ⟨hnxd_M₀, hp0⟩ := neg_xd_equilibrium_of_tendsto hdim P hx₀ htend
      exact hnxd (neg_xd_mem_erodedFreeSpace_eps_of_eq hdim P hnxd_M₀ hp0)
    rw [hemp]; simp

private lemma mem_span_xd_g_of_eventually_in_pNeighborhood [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι) (i : ι)
    {α : ℝ} (hα0 : 0 < α) {x₀ : sphere (0 : E) 1}
    (hx₀ : x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) {N : ℕ}
    (hstay : ∀ t ≥ (N : ℝ),
      conicFlow hdim P t x₀ ∈ interior (pNeighborhood P.ε (P.U i)) ∧
        α < -⟪(conicFlow hdim P t x₀ : E), conicControl P (conicFlow hdim P t x₀ : E)⟫) :
    (conicFlow hdim P (N : ℝ) x₀ : E) ∈ Submodule.span ℝ {(P.xd : E), (P.g i : E)} := by
  let W_i : Submodule ℝ E := Submodule.span ℝ {(P.xd : E), (P.g i : E)}
  let π_i : E →L[ℝ] E := W_iᗮ.starProjection
  have hπ_ctrl : ∀ x ∈ pNeighborhood P.ε (P.U i), π_i (conicControl P (x : E)) = 0 := by
    intro x hxp
    refine Submodule.starProjection_orthogonal_apply_eq_zero ?_
    rw [conicControl_eq_of_mem_pNeighborhood hdim P hxp, conicIndividualControl_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have hπ_proj : ∀ x ∈ pNeighborhood P.ε (P.U i),
      π_i (sphereProj (x : E) (conicControl P (x : E))) =
        (-⟪(x : E), conicControl P (x : E)⟫) • π_i (x : E) := by
    intro x hxp
    rw [sphereProj_apply, map_sub, map_smul, hπ_ctrl x hxp, zero_sub, neg_smul]
  let φ : ℝ → ℝ := fun t ↦ ⟪π_i (conicFlow hdim P t x₀ : E), π_i (conicFlow hdim P t x₀ : E)⟫
  let ψ : ℝ → ℝ := fun t ↦ φ t * Real.exp (-2 * α * (t - (N : ℝ)))
  have hψ_mono : MonotoneOn ψ (Set.Ici (N : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (N : ℝ)) ?_ ?_ ?_
    · intro t _
      have hf_c : Continuous (fun s ↦ π_i (conicFlow hdim P s x₀ : E)) :=
        π_i.continuous.comp (continuous_subtype_val.comp
          ((continuous_conicFlow hdim P).comp (continuous_id.prodMk continuous_const)))
      exact ((hf_c.inner hf_c).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have hmem := conic_forwardInvariant_erodedFreeSpace hdim P hx₀
        ((Nat.cast_nonneg N).trans ht.le)
      have hd_π : HasDerivAt (fun s ↦ π_i (conicFlow hdim P s x₀ : E))
          (π_i (sphereProj (conicFlow hdim P t x₀ : E)
            (conicControl P (conicFlow hdim P t x₀ : E)))) t :=
        π_i.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_conicFlow hdim P hmem)
      have hd_exp : HasDerivAt (fun s ↦ Real.exp (-2 * α * (s - (N : ℝ))))
          ((-2 * α) * Real.exp (-2 * α * (t - (N : ℝ)))) t := by
        simpa [mul_comm] using ((hasDerivAt_id t |>.sub_const (N : ℝ)).const_mul (-2 * α)).exp
      exact ((hd_π.inner ℝ hd_π).mul hd_exp).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have hmem := conic_forwardInvariant_erodedFreeSpace hdim P hx₀
        ((Nat.cast_nonneg N).trans ht.le)
      obtain ⟨ht_int, ht_α⟩ := hstay t ht.le
      have hd_π : HasDerivAt (fun s ↦ π_i (conicFlow hdim P s x₀ : E))
          ((-⟪(conicFlow hdim P t x₀ : E), conicControl P (conicFlow hdim P t x₀ : E)⟫) •
            π_i (conicFlow hdim P t x₀ : E)) t := by
        have hd := π_i.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_conicFlow hdim P hmem)
        rwa [hπ_proj _ (interior_subset ht_int)] at hd
      have hd_exp : HasDerivAt (fun s ↦ Real.exp (-2 * α * (s - (N : ℝ))))
          ((-2 * α) * Real.exp (-2 * α * (t - (N : ℝ)))) t := by
        simpa [mul_comm] using ((hasDerivAt_id t |>.sub_const (N : ℝ)).const_mul (-2 * α)).exp
      dsimp only [ψ, φ]
      rw [← Pi.mul_def, ((hd_π.inner ℝ hd_π).mul hd_exp).deriv]
      have hφ_nn : 0 ≤ φ t := real_inner_self_nonneg
      have hφ_d : ⟪π_i (conicFlow hdim P t x₀ : E),
            (-⟪(conicFlow hdim P t x₀ : E), conicControl P (conicFlow hdim P t x₀ : E)⟫) •
              π_i (conicFlow hdim P t x₀ : E)⟫ +
          ⟪(-⟪(conicFlow hdim P t x₀ : E), conicControl P (conicFlow hdim P t x₀ : E)⟫) •
            π_i (conicFlow hdim P t x₀ : E), π_i (conicFlow hdim P t x₀ : E)⟫ =
          2 * (-⟪(conicFlow hdim P t x₀ : E),
            conicControl P (conicFlow hdim P t x₀ : E)⟫) * φ t := by
        rw [real_inner_smul_right, real_inner_smul_left]; dsimp [φ]; ring
      rw [hφ_d]
      have hfac : 2 * (-⟪(conicFlow hdim P t x₀ : E),
            conicControl P (conicFlow hdim P t x₀ : E)⟫) *
            φ t * Real.exp (-2 * α * (t - (N : ℝ))) +
          φ t * (-2 * α * Real.exp (-2 * α * (t - (N : ℝ)))) =
          2 * (-⟪(conicFlow hdim P t x₀ : E), conicControl P (conicFlow hdim P t x₀ : E)⟫ - α) *
            φ t * Real.exp (-2 * α * (t - (N : ℝ))) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 ht_α.le)) hφ_nn)
        (Real.exp_pos _).le
  have hφ_le1 : ∀ t : ℝ, φ t ≤ 1 := fun t ↦ by
    dsimp [φ]; rw [real_inner_self_eq_norm_sq]
    have hn : ‖π_i (conicFlow hdim P t x₀ : E)‖ ≤ 1 :=
      (W_iᗮ.norm_starProjection_apply_le _).trans_eq (norm_eq_of_mem_sphere _)
    nlinarith [norm_nonneg (π_i (conicFlow hdim P t x₀ : E))]
  have hφN0 : φ (N : ℝ) = 0 := by
    refine le_antisymm ?_ real_inner_self_nonneg
    by_contra! hpos
    set t₁ : ℝ := (N : ℝ) + (1 / φ (N : ℝ)) / (2 * α)
    have ht₁_ge : (N : ℝ) ≤ t₁ := le_add_of_nonneg_right (by positivity)
    have hψ_le := hψ_mono le_rfl ht₁_ge ht₁_ge
    simp only [ψ, sub_self, mul_zero, Real.exp_zero, mul_one] at hψ_le
    have hexp_ge : 1 + 2 * α * (t₁ - (N : ℝ)) ≤ Real.exp (2 * α * (t₁ - (N : ℝ))) :=
      (add_comm 1 (2 * α * (t₁ - (N : ℝ)))).le.trans
        (Real.add_one_le_exp (2 * α * (t₁ - (N : ℝ))))
    have hval : 2 * α * (t₁ - (N : ℝ)) = 1 / φ (N : ℝ) := by
      dsimp [t₁]; field_simp [hα0.ne', hpos.ne']; ring
    have hmul : φ (N : ℝ) ≤ Real.exp (-2 * α * (t₁ - (N : ℝ))) :=
      hψ_le.trans (mul_le_of_le_one_left (Real.exp_pos _).le (hφ_le1 t₁))
    have h1 : φ (N : ℝ) * Real.exp (2 * α * (t₁ - (N : ℝ))) ≤ 1 := by
      calc φ (N : ℝ) * Real.exp (2 * α * (t₁ - (N : ℝ)))
          ≤ Real.exp (-2 * α * (t₁ - (N : ℝ))) * Real.exp (2 * α * (t₁ - (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have h2 : φ (N : ℝ) * (1 + 1 / φ (N : ℝ)) ≤ 1 := by
      calc φ (N : ℝ) * (1 + 1 / φ (N : ℝ))
          = φ (N : ℝ) * (1 + 2 * α * (t₁ - (N : ℝ))) := by rw [hval]
        _ ≤ φ (N : ℝ) * Real.exp (2 * α * (t₁ - (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_ge hpos.le
        _ ≤ 1 := h1
    rw [mul_add, mul_one, mul_one_div_cancel hpos.ne'] at h2; linarith
  have hπ0 : π_i (conicFlow hdim P (N : ℝ) x₀ : E) = 0 := inner_self_eq_zero.1 hφN0
  have hmem_orth : (conicFlow hdim P (N : ℝ) x₀ : E) ∈ W_iᗮᗮ := by
    rw [← Submodule.ker_starProjection W_iᗮ]; exact hπ0
  rwa [Submodule.orthogonal_orthogonal] at hmem_orth

/-- The stable set of each undesired equilibrium
`x^* ∈ (\mathcal{E} \cap \mathcal{N}_{\mathcal{E}}^i) \setminus \{\pm x_d\}`
in `M₀` has spherical surface measure zero (`\label{maintheorem:conic_constraints}`). -/
theorem toSphere_stableSet_undesired_eq_zero [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) [MeasurableSpace E] [BorelSpace E] {ι : Type*}
    (P : ConicNavigationParams E ι) {i : ι} {xStar : sphere (0 : E) 1}
    (hxStar : xStar ∈ (conicEquilibriumSet P ∩ conicUndesiredSet P i) \ {P.xd, -P.xd}) :
    (volume : Measure E).toSphere
      {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
        Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 xStar)} = 0 := by
  obtain ⟨_, c, hc_neg, hctrl_smul⟩ :=
    equilibrium_interior_pNeighborhood_spec hdim P ⟨hxStar.1.1, hxStar.1.2.1⟩
  set α : ℝ := -c / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hat_xStar : α < -⟪(xStar : E), conicControl P (xStar : E)⟫ := by
    rw [hctrl_smul, real_inner_smul_right, inner_self_eq_one_unit xStar, mul_one]
    dsimp [α]; linarith
  have hcont_c : ContinuousOn (fun x : sphere (0 : E) 1 ↦ -⟪(x : E), conicControl P (x : E)⟫)
      (interior (pNeighborhood P.ε (P.U i))) := by
    have heq : Set.EqOn (fun x : sphere (0 : E) 1 ↦ -⟪(x : E), conicControl P (x : E)⟫)
        (fun x : sphere (0 : E) 1 ↦ -⟪(x : E),
          (P.k₁ / ((P.barrier i).toFun (sphericalSep (x : E) (P.g i : E)) +
            sphericalSep (x : E) (P.xd : E)) ^ 2) •
          ((P.barrier i).toFun (sphericalSep (x : E) (P.g i : E)) • (P.xd : E) -
            (deriv (P.barrier i).toFun (sphericalSep (x : E) (P.g i : E)) *
              sphericalSep (x : E) (P.xd : E)) • (P.g i : E))⟫)
        (interior (pNeighborhood P.ε (P.U i))) := fun x hx ↦ by
      dsimp only
      rw [conicControl_eq_of_mem_pNeighborhood hdim P (interior_subset hx),
        conicIndividualControl_eq]
    refine ContinuousOn.congr ?_ heq
    have hIcc_maps : Set.MapsTo (fun x : sphere (0 : E) 1 ↦ sphericalSep (x : E) (P.g i : E))
        (interior (pNeighborhood P.ε (P.U i))) (Set.Icc (P.deltaLo i) (P.deltaHi i)) := fun x hx ↦
      (mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
        (P.ξ_add_arccos_lt_pi hdim i)).1 (interior_subset hx)
    have hsep_g : Continuous (fun x : sphere (0 : E) 1 ↦ sphericalSep (x : E) (P.g i : E)) :=
      continuous_const.sub (continuous_subtype_val.inner continuous_const)
    have hsep_xd : Continuous (fun x : sphere (0 : E) 1 ↦ sphericalSep (x : E) (P.xd : E)) :=
      continuous_const.sub (continuous_subtype_val.inner continuous_const)
    have hb_co : ContinuousOn (P.barrier i).toFun (Set.Icc (P.deltaLo i) (P.deltaHi i)) :=
      fun p hp ↦ ((P.barrier i).analyticOnNhd p hp).continuousAt.continuousWithinAt
    have hdb_co : ContinuousOn (deriv (P.barrier i).toFun) (Set.Icc (P.deltaLo i) (P.deltaHi i)) :=
      fun p hp ↦ ((P.barrier i).analyticOnNhd p hp).deriv.continuousAt.continuousWithinAt
    have hden_ne : ∀ x ∈ interior (pNeighborhood P.ε (P.U i)),
        ((P.barrier i).toFun (sphericalSep (x : E) (P.g i : E)) +
          sphericalSep (x : E) (P.xd : E)) ^ 2 ≠ 0 := fun x hx ↦ by
      have hb_nn := (P.barrier i).nonneg_of_mem_Icc (hIcc_maps hx)
      have hxd_ne : x ≠ P.xd := fun h ↦ P.hxd_safe (mem_dilation.2 ⟨⟨P.g i,
        mem_combinedUnsafeSet.2 ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩⟩,
        le_trans (csInf_le_csInf
          ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg P.xd.2 a.2⟩
          (Set.Nonempty.image _ ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)
          (Set.image_mono fun a ha ↦ mem_combinedUnsafeSet.2 ⟨i, ha⟩))
          (h ▸ (interior_subset hx).1).2⟩)
      have hd_pos : 0 < sphericalSep (x : E) (P.xd : E) :=
        lt_of_le_of_ne (sphericalSep_nonneg x.2 P.xd.2) fun h0 ↦
          hxd_ne (Subtype.ext ((sphericalSep_eq_zero_iff x.2 P.xd.2).1 h0.symm))
      positivity
    refine (continuous_subtype_val.continuousOn.inner (((continuousOn_const.div
      (((hb_co.comp hsep_g.continuousOn hIcc_maps).add hsep_xd.continuousOn).pow 2) hden_ne)).smul
      (((hb_co.comp hsep_g.continuousOn hIcc_maps).smul continuousOn_const).sub
        (((hdb_co.comp hsep_g.continuousOn hIcc_maps).mul hsep_xd.continuousOn).smul
          continuousOn_const)))).neg
  have hat_mem :
      xStar ∈ (fun x : sphere (0 : E) 1 ↦ -⟪(x : E), conicControl P (x : E)⟫) ⁻¹' Set.Ioi α :=
    hat_xStar
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.1
    (hcont_c.isOpen_inter_preimage isOpen_interior isOpen_Ioi)
    xStar ⟨hxStar.1.2.1, hat_mem⟩
  have hsub : {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
      Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 xStar)} ⊆
      ⋃ N : ℕ, (conicFlow hdim P (N : ℝ)) ⁻¹'
        {x : sphere (0 : E) 1 | (x : E) ∈ Submodule.span ℝ {(P.xd : E), (P.g i : E)}} := by
    intro x₀ ⟨hx₀, htend⟩
    obtain ⟨T, hT⟩ := eventually_atTop.1 (htend.eventually (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr0)))
    obtain ⟨N, hN⟩ := exists_nat_ge T
    refine Set.mem_iUnion.2 ⟨N, Set.mem_preimage.2 ?_⟩
    exact mem_span_xd_g_of_eventually_in_pNeighborhood hdim P i hα0 hx₀
      fun t ht ↦ hr_sub (hT t (hN.trans ht))
  refine measure_mono_null hsub (measure_iUnion_null fun N ↦ ?_)
  obtain ⟨_, hLip⟩ := lipschitzWith_conicFlow hdim P (-(N : ℝ))
  exact toSphere_preimage_of_lipschitzInverse_null
    (fun x ↦ by rw [← conicFlow_add, neg_add_cancel, conicFlow_zero]) hLip
    (toSphere_image_twoPlane_eq_zero hdim (P.xd : E) (P.g i : E))

/-- **Theorem 1 (Claim 2 — almost global attractivity)** (`\label{maintheorem:conic_constraints}`):
the set of initial states in `M₀` whose trajectories fail to converge to `x_d` has spherical
surface measure zero. -/
theorem conic_almostGlobalAsymptoticStability [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Finite ι]
    (P : ConicNavigationParams E ι) :
    (volume : Measure E).toSphere
      {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
        ¬ Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 P.xd)} = 0 := by
  have hsub : {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
      ¬ Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 P.xd)} ⊆
      ⋃ xStar ∈ conicEquilibriumSet P \ {P.xd},
        {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
          Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 xStar)} := by
    intro x₀ ⟨hx₀, hnot_xd⟩
    obtain ⟨xStar, hxStar_eq, htend⟩ := conic_tendsto_equilibriumSet hdim P hx₀
    refine Set.mem_biUnion ⟨hxStar_eq, fun h ↦ hnot_xd (h ▸ htend)⟩ ⟨hx₀, htend⟩
  refine measure_mono_null hsub
    ((measure_biUnion_null_iff ((finite_conicEquilibriumSet hdim P).sdiff).countable).2
      fun xStar hxStar ↦ ?_)
  by_cases hnxd : xStar = -P.xd
  · subst hnxd; exact toSphere_stableSet_neg_xd_eq_zero hdim P
  · by_cases hex : ∃ i, xStar ∈ interior (pNeighborhood P.ε (P.U i))
    · obtain ⟨i, hi⟩ := hex
      exact toSphere_stableSet_undesired_eq_zero hdim P
        ⟨⟨hxStar.1, (conic_undesired_equilibrium_isolated hdim P ⟨hxStar.1, hi⟩).1.1⟩,
          fun hmem ↦ hmem.elim hxStar.2 hnxd⟩
    · exfalso; push Not at hex
      have h_xd_proj : sphereProj (xStar : E) (P.xd : E) = 0 →
          xStar ∈ ({P.xd, -P.xd} : Set _) := fun hp0 ↦ by
        obtain ⟨c, hc⟩ := (sphereProj_apply_eq_zero_iff xStar.2 (P.xd : E)).1 hp0
        have hn := norm_eq_of_mem_sphere P.xd
        rw [hc, norm_smul, norm_eq_of_mem_sphere xStar, mul_one, Real.norm_eq_abs] at hn
        rcases abs_eq zero_le_one |>.1 hn with rfl | rfl
        · exact Or.inl (Subtype.ext (by simpa using hc.symm))
        · exact Or.inr (Subtype.ext (by simp [hc, coe_neg_sphere]))
      have hsc_ne : P.k₁ / (1 + sphericalSep (xStar : E) (P.xd : E)) ^ 2 ≠ 0 :=
        div_ne_zero P.hk₁.ne' (by have := sphericalSep_nonneg xStar.2 P.xd.2; positivity)
      by_cases hex_p : ∃ i, xStar ∈ pNeighborhood P.ε (P.U i)
      · obtain ⟨i, hi⟩ := hex_p
        have hIcc := (mem_pNeighborhood_conicObstacle_iff hdim xStar (P.g i) (P.hξ i).1 P.hε_pos
          (P.ξ_add_arccos_lt_pi hdim i)).1 hi
        have hIoo := (interior_pNeighborhood_conicObstacle_iff hdim P i xStar).not.1 (hex i)
        by_cases hlo : P.deltaLo i < sphericalSep (xStar : E) (P.g i : E)
        · have hhi : sphericalSep (xStar : E) (P.g i : E) = P.deltaHi i :=
            le_antisymm hIcc.2 (not_lt.1 fun hhi ↦ hIoo ⟨hlo, hhi⟩)
          have hp0 := hxStar.1.2
          rw [conicControl_eq_of_mem_pNeighborhood hdim P hi, hhi, conicIndividualControl_eq, hhi,
            conicParams_deltaHi_eq P i, (P.barrier i).map_hi, (P.barrier i).deriv_hi,
            zero_mul, zero_smul, sub_zero, one_smul, map_smul, smul_eq_zero] at hp0
          rcases h_xd_proj (hp0.resolve_left hsc_ne) with h1 | h2
          exacts [hxStar.2 h1, hnxd h2]
        · have hlo' : sphericalSep (xStar : E) (P.g i : E) = P.deltaLo i :=
            le_antisymm (not_lt.1 hlo) hIcc.1
          have hfr : xStar ∈ frontier (P.U i) := by
            rw [conicParams_U_eq P i, frontier_conicObstacle (P.g i) (P.hξ i)]
            simp only [conicParams_deltaLo_eq P i, sphericalSep_apply] at hlo'
            exact sub_right_inj.1 hlo'
          exact conicControl_frontier_obstacle_proj_ne_zero hdim P hfr hxStar.1.2
      · push Not at hex_p
        have hp0 := hxStar.1.2
        rw [conicControl_eq_of_notMem_pNeighborhood hdim P hex_p, map_smul, smul_eq_zero] at hp0
        rcases h_xd_proj (hp0.resolve_left hsc_ne) with h1 | h2
        exacts [hxStar.2 h1, hnxd h2]

/-- **Theorem 1** (`\label{maintheorem:conic_constraints}`): on the free space
`M₀ = erodedFreeSpace 0 (combinedUnsafeSet P.U)`, the closed-loop system under `conicControl P`
renders `M₀` forward invariant, makes the target equilibrium `P.xd` Lyapunov stable on `M₀`, and
renders `P.xd` almost globally asymptotically stable on `M₀`. -/
theorem conic_stabilization_mainTheorem [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Finite ι]
    (P : ConicNavigationParams E ι) :
    (∀ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U), ∀ t ≥ (0 : ℝ),
        conicFlow hdim P t x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) ∧
      (∀ ε' > 0, ∃ δ' > 0, ∀ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U),
        dist x₀ P.xd < δ' → ∀ t ≥ (0 : ℝ), dist (conicFlow hdim P t x₀) P.xd < ε') ∧
      (volume : Measure E).toSphere
        {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
          ¬ Tendsto (fun t ↦ conicFlow hdim P t x₀) atTop (𝓝 P.xd)} = 0 := by
  refine ⟨fun _ hx₀ _ ht ↦ conic_forwardInvariant_erodedFreeSpace hdim P hx₀ ht,
    fun ε' hε'0 ↦ ?_, conic_almostGlobalAsymptoticStability hdim P⟩
  let M₀ : Set (sphere (0 : E) 1) := erodedFreeSpace 0 (combinedUnsafeSet P.U)
  let K : Set (sphere (0 : E) 1) := M₀ \ Metric.ball P.xd ε'
  obtain ⟨U, hU_open, hM₀U, hU_cd⟩ := contDiffOn_navigationFunc_ambient hdim P
  have hW_cont : ContinuousOn (fun x : sphere (0 : E) 1 ↦ navigationFunc P (x : E)) M₀ :=
    hU_cd.continuousOn.comp continuous_subtype_val.continuousOn fun x hx ↦ hM₀U ⟨x, hx, rfl⟩
  by_cases hK_emp : K = ∅
  · refine ⟨1, zero_lt_one, fun x₀ hx₀ _ t ht ↦ ?_⟩
    by_contra hnot
    have hmemK : conicFlow hdim P t x₀ ∈ K :=
      ⟨conic_forwardInvariant_erodedFreeSpace hdim P hx₀ ht, hnot⟩
    rw [hK_emp] at hmemK; exact hmemK
  · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.2 hK_emp
    have hK_comp : IsCompact K :=
      (isCompact_erodedFreeSpace 0 (combinedUnsafeSet P.U)).diff Metric.isOpen_ball
    obtain ⟨xm, hxmK, hxm_min⟩ := hK_comp.exists_isMinOn hK_ne
      (hW_cont.mono Set.sdiff_subset)
    have hW_xm_pos : 0 < navigationFunc P (xm : E) := by
      refine lt_of_le_of_ne (navigationFunc_bounds hdim P hxmK.1).1 fun h0 ↦ hxmK.2 ?_
      rw [(navigationFunc_eq_zero_iff hdim P hxmK.1).1 h0.symm]
      exact Metric.mem_ball_self hε'0
    have hxd_M₀ : P.xd ∈ M₀ := by
      dsimp only [M₀]; rw [erodedFreeSpace_zero_eq]; intro hint
      have hmem := interior_subset hint
      exact P.hxd_safe (mem_dilation.2 ⟨⟨P.xd, hmem⟩,
        (sphericalSetSep_le_of_mem hmem).trans_eq (sphericalSep_self P.xd.2) |>.trans P.hε_pos.le⟩)
    have hW_xd : navigationFunc P (P.xd : E) = 0 :=
      (navigationFunc_eq_zero_iff hdim P hxd_M₀).2 rfl
    have hW_at_xd : ContinuousAt (fun y : E ↦ navigationFunc P y) (P.xd : E) :=
      hU_cd.continuousOn.continuousAt (hU_open.mem_nhds (hM₀U ⟨P.xd, hxd_M₀, rfl⟩))
    obtain ⟨δ', hδ'0, hδ'⟩ := Metric.continuousAt_iff.1 hW_at_xd
      (navigationFunc P (xm : E)) hW_xm_pos
    refine ⟨δ', hδ'0, fun x₀ hx₀ hx₀_d t ht ↦ ?_⟩
    have hW_x₀ : navigationFunc P (x₀ : E) < navigationFunc P (xm : E) := by
      have h1 := hδ' hx₀_d
      rw [hW_xd, Real.dist_eq, sub_zero, abs_of_nonneg (navigationFunc_bounds hdim P hx₀).1] at h1
      exact h1
    have ht_M₀ := conic_forwardInvariant_erodedFreeSpace hdim P hx₀ ht
    have hW_t : navigationFunc P (conicFlow hdim P t x₀ : E) < navigationFunc P (xm : E) := by
      have hle := antitoneOn_navigationFunc_along_conicFlow hdim P hx₀ le_rfl ht ht
      dsimp only [Function.comp_apply] at hle
      rw [conicFlow_zero] at hle
      exact hle.trans_lt hW_x₀
    by_contra hnot
    exact not_lt_of_ge (hxm_min ⟨ht_M₀, hnot⟩) hW_t

/-- Concrete instantiation of Theorem 1 (`\label{maintheorem:conic_constraints}`) on the Section 7.3
`S³` 7-cone navigation environment `section73ConicParams`. -/
theorem section73_conic_stabilization :
    section73ConicParams.xd ∈ erodedFreeSpace 0 (combinedUnsafeSet section73ConicParams.U) ∧
      (∀ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet section73ConicParams.U), ∀ t ≥ (0 : ℝ),
        conicFlow (by simp) section73ConicParams t x₀ ∈
          erodedFreeSpace 0 (combinedUnsafeSet section73ConicParams.U)) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
        {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet section73ConicParams.U) |
          ¬ Tendsto (fun t ↦ conicFlow (by simp) section73ConicParams t x₀)
            atTop (𝓝 section73ConicParams.xd)} = 0 := by
  have hmain := conic_stabilization_mainTheorem (by simp) section73ConicParams
  exact ⟨section73_xd_mem_erodedFreeSpace_and_nav_zero.1, hmain.1, hmain.2.2⟩

end AlmostGlobalStability

end Papers.arxiv_2509_02487
