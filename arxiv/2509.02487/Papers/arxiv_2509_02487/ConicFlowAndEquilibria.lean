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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2509_02487.ConicNavigation
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Loop Conic Flow, Forward Invariance, and Equilibrium Isolation (Fact 1)

This module formalizes the globally Lipschitz extension of the projected negative-gradient conic
control law, the closed-loop spherical flow `conicFlow`, Lyapunov dissipation
(`\label{time_derivative_of_W}`), forward invariance of the free space `M₀` (Claim 1 of Theorem 1,
`\label{maintheorem:conic_constraints}`), the equilibrium set `\mathcal{E}`
(`\label{largest_invariant_set_defnition}`, `\label{alternate_expression_for_equilibrium_set}`),
the undesired equilibrium cones `\mathcal{N}_{\mathcal{E}}^i` (`\label{expression_for_NE}`), Fact 1
(`\label{fact:undesired}`), and finiteness of the equilibrium set for `arXiv:2509.02487`.

## Main declarations

* `Papers.«arxiv-2509.02487».conicAmbientField`, `Papers.«arxiv-2509.02487».conicFlow`,
  `Papers.«arxiv-2509.02487».hasDerivAt_navigationFunc_along_conicFlow`,
  `Papers.«arxiv-2509.02487».conic_forwardInvariant_erodedFreeSpace`,
  `Papers.«arxiv-2509.02487».antitoneOn_navigationFunc_along_conicFlow`: closed-loop flow on
  `Metric.sphere (0 : E) 1`, dissipation `dW/dt = -‖P(x)u(x)‖² ≤ 0`, and forward invariance of
  `M₀`.
* `Papers.«arxiv-2509.02487».conicEquilibriumSet`,
  `Papers.«arxiv-2509.02487».conicControl_ne_zero_of_mem_erodedFreeSpace`,
  `Papers.«arxiv-2509.02487».mem_conicEquilibriumSet_iff_exists_smul`,
  `Papers.«arxiv-2509.02487».conicUndesiredSet`,
  `Papers.«arxiv-2509.02487».conic_undesired_equilibrium_isolated`,
  `Papers.«arxiv-2509.02487».finite_conicEquilibriumSet`: equilibrium set `\mathcal{E}`,
  collinearity characterization, undesired equilibrium sets `\mathcal{N}_{\mathcal{E}}^i`,
  Fact 1 (`\label{fact:undesired}`), and finiteness of `\mathcal{E}`.

## Source correspondence

`main.tex` (`arXiv:2509.02487`), Section 4 and Appendix E:
`\label{time_derivative_of_W}` (`hasDerivAt_navigationFunc_along_conicFlow`),
`\label{maintheorem:conic_constraints}` (`conic_forwardInvariant_erodedFreeSpace`),
`\label{largest_invariant_set_defnition}` (`conicEquilibriumSet`),
`\label{alternate_expression_for_equilibrium_set}` (`mem_conicEquilibriumSet_iff_exists_smul`),
`\label{expression_for_NE}` (`conicUndesiredSet`), and `\label{fact:undesired}`
(`conic_undesired_equilibrium_isolated`).
-/

@[expose] public section

open Metric Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal NNReal

namespace Papers.arxiv_2509_02487

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Closed-Loop Ambient Vector Field, Spherical Flow, and Forward Invariance -/

section ConicFlowAndInvariance

private lemma conicParams_U_eq {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    P.U i = conicObstacle (P.g i) (P.ξ i) := (rfl)

private lemma conicParams_deltaLo_eq {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    P.deltaLo i = 1 - Real.cos (P.ξ i) := (rfl)

private lemma conicParams_deltaHi_eq {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    P.deltaHi i = 1 - Real.cos (P.ξ i + Real.arccos (1 - P.ε)) := (rfl)

private lemma conicIndividualControl_eq {ι : Type*} (P : ConicNavigationParams E ι) (i : ι)
    (x : E) :
    conicIndividualControl P i x = P.barrier i (sphericalSep x (P.g i : E)) • (P.xd : E) -
      (deriv (P.barrier i) (sphericalSep x (P.g i : E)) * sphericalSep x (P.xd : E)) •
        (P.g i : E) := (rfl)

private lemma conicControl_eq {ι : Type*} (P : ConicNavigationParams E ι) (x : E) :
    conicControl P x = by
      classical
      exact if h : ∃ i, P.deltaLo i ≤ sphericalSep x (P.g i : E) ∧
          sphericalSep x (P.g i : E) ≤ P.deltaHi i then
        (P.k₁ / (P.barrier h.choose (sphericalSep x (P.g h.choose : E)) +
          sphericalSep x (P.xd : E)) ^ 2) • conicIndividualControl P h.choose x
      else (P.k₁ / (1 + sphericalSep x (P.xd : E)) ^ 2) • (P.xd : E) := (rfl)

private lemma obstacleBeta_eq {ι : Type*} (P : ConicNavigationParams E ι) (x : E) :
    obstacleBeta P x = by
      classical
      exact if h : ∃ i, sphericalSep x (P.g i : E) ≤ P.deltaHi i then
        P.barrier h.choose (sphericalSep x (P.g h.choose : E)) else 1 := (rfl)

private lemma navigationFunc_eq {ι : Type*} (P : ConicNavigationParams E ι) (x : E) :
    navigationFunc P x =
      P.k₁ * sphericalSep x (P.xd : E) / (sphericalSep x (P.xd : E) + obstacleBeta P x) := (rfl)

private lemma conicBarrier_extend_eq {Δ_lo Δ_hi : ℝ} (h : ConicBarrier Δ_lo Δ_hi) (p : ℝ) :
    h.extend p = if p ≤ Δ_hi then h.toFun p else 1 := (rfl)

private lemma exists_pairwise_obstacle_sep_radius {ι : Type*} (P : ConicNavigationParams E ι) :
    ∃ r₀ > 0, ∀ {i j : ι}, i ≠ j → ∀ a ∈ P.U i, ∀ b ∈ P.U j, r₀ ≤ dist a b := by
  obtain ⟨hδ0, hδpi, hsep_ij⟩ := P.hnonOverlap
  have hcos_lt : Real.cos (2 * P.δ) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  refine ⟨Real.sqrt (2 * (1 - Real.cos (2 * P.δ))), Real.sqrt_pos.2 (by linarith), ?_⟩
  intro i j hij a ha b hb
  refine (sq_le_sq₀ (Real.sqrt_pos.2 (by linarith)).le dist_nonneg).1 ?_
  rw [Real.sq_sqrt (by linarith), dist_sq_unitSphere_eq]; linarith [hsep_ij i j hij a ha b hb]

private lemma inner_self_eq_one_unit (x : sphere (0 : E) 1) : ⟪(x : E), (x : E)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

private lemma cos_arccos_inner (a b : sphere (0 : E) 1) :
    Real.cos (Real.arccos ⟪(a : E), (b : E)⟫) = ⟪(a : E), (b : E)⟫ :=
  Real.cos_arccos (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere a)
    (norm_eq_of_mem_sphere b)) (real_inner_le_one_of_norm_eq_one
    (norm_eq_of_mem_sphere a) (norm_eq_of_mem_sphere b))

private lemma sphereProj_ne_zero_of_inner_eq_cos {a x : sphere (0 : E) 1} {θ : ℝ}
    (hθ : 0 < θ ∧ θ < Real.pi) (hinner : ⟪(x : E), (a : E)⟫ = Real.cos θ) :
    sphereProj (a : E) (x : E) ≠ 0 := by
  intro h; obtain ⟨c, hc⟩ := (sphereProj_apply_eq_zero_iff a.2 (x : E)).1 h
  have hn := norm_eq_of_mem_sphere x
  rw [hc, norm_smul, norm_eq_of_mem_sphere a, mul_one, Real.norm_eq_abs] at hn
  have hlt1 : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
  have hgt1 : -1 < Real.cos θ := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  rcases abs_eq zero_le_one |>.1 hn with rfl | rfl
  · rw [hc, one_smul, inner_self_eq_one_unit a] at hinner; linarith
  · rw [hc, neg_one_smul, inner_neg_left, inner_self_eq_one_unit a] at hinner; linarith

private lemma exists_greatCircle_eq_of_inner_eq_cos {g x : sphere (0 : E) 1} {θ : ℝ}
    (hθ : 0 < θ ∧ θ < Real.pi) (hinner : ⟪(x : E), (g : E)⟫ = Real.cos θ) :
    ∃ (q : sphere (0 : E) 1) (hgq : ⟪(g : E), (q : E)⟫ = 0),
      TauCeti.greatCircle g q hgq θ = x := by
  have hPne := sphereProj_ne_zero_of_inner_eq_cos hθ hinner
  let q := radialProjSphere (sphereProj (g : E) (x : E)) hPne
  have hgq : ⟪(g : E), (q : E)⟫ = 0 := by
    simp only [q, coe_radialProjSphere, radialProj_apply, real_inner_smul_right]
    rw [real_inner_comm, inner_sphereProj_self_of_mem g.2 (x : E), mul_zero]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hnormP : ‖sphereProj (g : E) (x : E)‖ = Real.sin θ :=
    (sq_eq_sq₀ (norm_nonneg _) hsin.le).1 (by
      rw [norm_sphereProj_sq g.2, norm_eq_of_mem_sphere x, one_pow, real_inner_comm, hinner]
      linear_combination -Real.cos_sq_add_sin_sq θ)
  refine ⟨q, hgq, Subtype.ext ?_⟩
  rw [TauCeti.coe_greatCircle_apply]; dsimp only [q]
  rw [coe_radialProjSphere, radialProj_apply, hnormP, smul_smul, mul_inv_cancel₀ hsin.ne',
    one_smul, sphereProj_apply, real_inner_comm (x : E) (g : E), hinner]
  abel

/-- The union `combinedUnsafeSet P.U` of pairwise separated conic obstacles is closed in
`Metric.sphere (0 : E) 1`. -/
theorem isClosed_combinedUnsafeSet {ι : Type*} (P : ConicNavigationParams E ι) :
    IsClosed (combinedUnsafeSet P.U) := by
  obtain ⟨r₀, hr₀, hdist_sep⟩ := exists_pairwise_obstacle_sep_radius P
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro y hy
  rw [Set.mem_compl_iff, mem_combinedUnsafeSet] at hy; push Not at hy
  by_cases hex : ∃ i, (P.U i ∩ Metric.ball y (r₀ / 2)).Nonempty
  · obtain ⟨i₀, a₀, ha₀U, ha₀b⟩ := hex
    refine Filter.mem_of_superset
      ((Metric.isOpen_ball.sdiff (isClosed_conicObstacle (P.g i₀) (P.ξ i₀))).mem_nhds
        ⟨Metric.mem_ball_self (half_pos hr₀), hy i₀⟩) ?_
    rintro z ⟨hzball, hznot⟩ hzU; obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 hzU
    have hjeq : j = i₀ := by
      by_contra hne; have h1 := hdist_sep hne _ hj _ ha₀U; have h2 := dist_triangle z y a₀
      have hb1 := Metric.mem_ball.1 hzball; have hb2 := Metric.mem_ball.1 ha₀b
      rw [dist_comm a₀ y] at hb2; linarith
    exact hznot (hjeq ▸ hj)
  · push Not at hex
    refine Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr₀))) fun z hzball hzU ↦ ?_
    obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 hzU
    exact Set.not_nonempty_iff_eq_empty.2 (hex j) ⟨z, hj, hzball⟩

private lemma norm_sq_sub_one_eq_zero_of_proj_ode {u : E → E} {γ : ℝ → E} (hu : Continuous u)
    (hγ : ∀ t : ℝ, HasDerivAt γ (sphereProj (γ t) (u (γ t))) t) (h0 : γ 0 ∈ sphere (0 : E) 1) :
    ∀ t : ℝ, γ t ∈ sphere (0 : E) 1 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  let f : ℝ → ℝ := fun t ↦ ⟪γ t, γ t⟫ - 1; let a : ℝ → ℝ := fun t ↦ 2 * ⟪γ t, u (γ t)⟫
  have ha_cont : Continuous a := continuous_const.mul (hγc.inner (hu.comp hγc))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-(a t) * f t) t := fun t ↦ by
    have hd : HasDerivAt f (2 * ⟪γ t, sphereProj (γ t) (u (γ t))⟫) t := by
      convert ((hγ t).inner (𝕜 := ℝ) (hγ t)).sub_const (1 : ℝ) using 1
      rw [real_inner_comm (sphereProj (γ t) (u (γ t))) (γ t), two_mul]
    convert hd using 1; dsimp only [f, a]
    rw [sphereProj_apply, inner_sub_right, real_inner_smul_right]; ring
  let g : ℝ → ℝ := fun t ↦ f t * Real.exp (∫ s in (0 : ℝ)..t, a s)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hint : HasDerivAt (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, a s) (a t) t :=
      intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 t)
        (ha_cont.stronglyMeasurableAtFilter _ _) ha_cont.continuousAt
    convert (hf_deriv t).mul hint.exp using 1; ring
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦ is_const_of_deriv_eq_zero
    (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t 0
  intro t; have hgt := hg_const t
  have hg0 : g 0 = 0 := by simp [g, f, mem_sphere_zero_iff_norm.1 h0]
  rw [hg0, mul_eq_zero, or_iff_left (Real.exp_pos _).ne'] at hgt; rw [mem_sphere_zero_iff_norm]
  have hsq : ‖γ t‖ ^ 2 = 1 := by linarith [real_inner_self_eq_norm_sq (γ t)]
  nlinarith [norm_nonneg (γ t)]

private lemma exists_compact_cutoff [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {W : Set E} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      ∀ y ∈ K, χ y = 1 := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ ↦ 0, contDiff_const, HasCompactSupport.zero, by simp, by simp⟩
  have hpt : ∀ x ∈ K, ∃ φ : E → ℝ, tsupport φ ⊆ W ∧ HasCompactSupport φ ∧
      ContDiff ℝ 1 φ ∧ Set.range φ ⊆ Set.Icc 0 1 ∧ φ x = 1 := fun x hx ↦
    exists_contDiff_tsupport_subset (hW.mem_nhds (hKW hx))
  choose φ hφ_sub hφ_comp hφ_cd hφ_rng hφ_one using hpt
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ {y | (1 / 2 : ℝ) < φ x.1 x.2 y})
    (fun x ↦ isOpen_lt continuous_const (hφ_cd x.1 x.2).continuous)
    (fun y hy ↦ Set.mem_iUnion.2 ⟨⟨y, hy⟩, by simp only [Set.mem_ofPred_eq, hφ_one y hy]; norm_num⟩)
  let S : E → ℝ := fun y ↦ ∑ x ∈ s, φ x.1 x.2 y
  have hS_cd : ContDiff ℝ 1 S := ContDiff.sum fun x _ ↦ hφ_cd x.1 x.2
  have hsupp_sub : Function.support S ⊆ ⋃ x ∈ s, Function.support (φ x.1 x.2) := by
    intro y hy; contrapose hy
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hy ⊢
    exact Finset.sum_eq_zero fun x hx ↦ hy x hx
  have htsupp_sub : tsupport S ⊆ ⋃ x ∈ s, tsupport (φ x.1 x.2) :=
    (s.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure).closure_subset_iff.2
      (hsupp_sub.trans (Set.iUnion₂_mono fun _ _ ↦ subset_closure))
  have hS_supp : tsupport S ⊆ W := htsupp_sub.trans (Set.iUnion₂_subset fun x _ ↦ hφ_sub x.1 x.2)
  have hS_comp : HasCompactSupport S := isCompact_of_isClosed_isBounded isClosed_closure
    ((s.isCompact_biUnion fun x _ ↦ hφ_comp x.1 x.2).isBounded.subset htsupp_sub)
  have hS_lo : ∀ y ∈ K, (1 / 2 : ℝ) < S y := fun y hy ↦ by
    obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.1 (hs hy)
    exact lt_of_lt_of_le hyx (Finset.single_le_sum
      (fun z _ ↦ ((hφ_rng z.1 z.2) (Set.mem_range_self y)).1) hxs)
  have hS_hi : ∀ y : E, S y ≤ (s.card : ℝ) := fun y ↦
    (Finset.sum_le_sum fun z _ ↦ ((hφ_rng z.1 z.2) (Set.mem_range_self y)).2).trans_eq (by simp)
  have hs_pos : (1 : ℝ) ≤ (s.card : ℝ) := by
    have h1 : (1 / 2 : ℝ) < (s.card : ℝ) := (hS_lo x₀ hx₀).trans_le (hS_hi x₀)
    have hcard : 0 < s.card := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at h1; linarith
    exact_mod_cast hcard
  let b : ContDiffBump ((1 / 2 + (s.card : ℝ)) / 2) :=
    { rIn := ((s.card : ℝ) - 1 / 2) / 2, rOut := ((s.card : ℝ) + 1 / 2) / 2
      rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  have hb0_eq : b 0 = 0 := by
    have hnot :
        (0 : ℝ) ∉ Metric.ball ((1 / 2 + (s.card : ℝ)) / 2) (((s.card : ℝ) + 1 / 2) / 2) := by
      simp only [Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg, not_lt]
      rw [abs_of_nonneg (by linarith)]; linarith
    by_contra hne; exact hnot (b.support_eq ▸ Function.mem_support.2 hne)
  refine ⟨fun y ↦ b (S y), b.contDiff.comp hS_cd, ?_, ?_, fun y hy ↦ ?_⟩
  · refine isCompact_of_isClosed_isBounded isClosed_closure
      (hS_comp.isBounded.subset (closure_mono fun y hy ↦ ?_))
    by_contra hnot; exact hy (by simp [Function.notMem_support.1 hnot, hb0_eq])
  · refine (closure_mono fun y hy ↦ ?_).trans hS_supp
    by_contra hnot; exact hy (by simp [Function.notMem_support.1 hnot, hb0_eq])
  · refine b.one_of_mem_closedBall ?_; simp only [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp only [b]; constructor <;> linarith [hS_lo y hy, hS_hi y]

/-- Existence of a globally Lipschitz ambient tangent vector field agreeing with
`x ↦ sphereProj x (conicControl P x)` on `erodedFreeSpace 0 (combinedUnsafeSet P.U)`. -/
lemma exists_conicAmbientField_spec [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι) :
    ∃ V : E → E, (∃ u : E → E, Continuous u ∧ ∀ y : E, V y = sphereProj y (u y)) ∧
      (∃ K : ℝ≥0, LipschitzWith K V) ∧
      (∀ x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U),
        V (x : E) = sphereProj (x : E) (conicControl P (x : E))) := by
  classical
  let K₀ : Set E := Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U)
  have hK₀ : IsCompact K₀ :=
    (isCompact_erodedFreeSpace 0 (combinedUnsafeSet P.U)).image continuous_subtype_val
  obtain ⟨W, hW_open, hK₀W, hW_cd⟩ := contDiffOn_navigationFunc_ambient hdim P
  obtain ⟨χ, hχ_cd, hχ_comp, hχ_supp, hχ_one⟩ := exists_compact_cutoff hK₀ hW_open hK₀W
  let g : E → E := fun y ↦ (InnerProductSpace.toDual ℝ E).symm (-fderiv ℝ (navigationFunc P) y)
  have hg_cd : ContDiffOn ℝ 1 g W := by
    have hf1 : ContDiffOn ℝ (1 + 1) (navigationFunc P) W := hW_cd
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ (navigationFunc P)) W :=
      (contDiffOn_succ_iff_fderiv_of_isOpen hW_open).1 hf1 |>.2.2
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hfd.neg
  let u : E → E := fun y ↦ if hy : y ∈ W then χ y • g y else 0
  have hu_cd : ContDiff ℝ 1 u := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hyW : y ∈ W
    · have hev : u =ᶠ[𝓝 y] fun z ↦ χ z • g z := by
        filter_upwards [hW_open.mem_nhds hyW] with z hz; simp [u, hz]
      exact (hχ_cd.contDiffAt.smul
        (hg_cd.contDiffAt (hW_open.mem_nhds hyW))).congr_of_eventuallyEq hev
    · have hnot_supp : y ∉ tsupport χ := fun hy_s ↦ hyW (hχ_supp hy_s)
      have hev : u =ᶠ[𝓝 y] fun _ : E ↦ (0 : E) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot_supp] with z hz
        have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        by_cases hzW : z ∈ W <;> simp [u, hzW, hχz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let V : E → E := fun y ↦ sphereProj y (u y)
  have hV_cd : ContDiff ℝ 1 V := contDiff_sphereProj.clm_apply hu_cd
  have hV_supp : HasCompactSupport V := by
    refine isCompact_of_isClosed_isBounded isClosed_closure
      (hχ_comp.isBounded.subset (closure_mono fun y hy ↦ ?_))
    by_contra hnot; have hχy : χ y = 0 := Function.notMem_support.1 hnot
    have huy : u y = 0 := by by_cases hyW : y ∈ W <;> simp [u, hyW, hχy]
    exact hy (by simp [V, huy])
  obtain ⟨K, hK⟩ := hV_cd.lipschitzWith_of_hasCompactSupport hV_supp one_ne_zero
  refine ⟨V, ⟨u, hu_cd.continuous, fun _ ↦ rfl⟩, ⟨K, hK⟩, fun x hx ↦ ?_⟩
  have hxK : (x : E) ∈ K₀ := ⟨x, hx, rfl⟩
  have hxW : (x : E) ∈ W := hK₀W hxK
  have hux : u (x : E) = conicControl P (x : E) := by
    simp only [u, hxW, ↓reduceDIte, hχ_one (x : E) hxK, one_smul, g]
    apply (InnerProductSpace.toDual ℝ E).injective; ext v
    rw [LinearIsometryEquiv.apply_symm_apply]
    change -fderiv ℝ (navigationFunc P) (x : E) v = ⟪conicControl P (x : E), v⟫
    rw [fderiv_navigationFunc_apply hdim P hx v, neg_neg, real_inner_comm]
  simp [V, hux]

/-- Globally Lipschitz ambient vector field extending `y ↦ sphereProj y (conicControl P y)` on
the free space `M₀` and tangent to `Metric.sphere (0 : E) 1` everywhere. -/
noncomputable def conicAmbientField [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) (y : E) : E :=
  Classical.choose (exists_conicAmbientField_spec hdim P) y

theorem exists_lipschitzWith_conicAmbientField [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι) :
    ∃ K : ℝ≥0, LipschitzWith K (conicAmbientField hdim P) :=
  (Classical.choose_spec (exists_conicAmbientField_spec hdim P)).2.1

theorem conicAmbientField_eq_of_mem_erodedFreeSpace [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι)
    {x : sphere (0 : E) 1} (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    conicAmbientField hdim P (x : E) = sphereProj (x : E) (conicControl P (x : E)) :=
  (Classical.choose_spec (exists_conicAmbientField_spec hdim P)).2.2 x hx

theorem inner_conicAmbientField_self_of_mem_sphere [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι)
    {y : E} (hy : y ∈ sphere (0 : E) 1) :
    ⟪y, conicAmbientField hdim P y⟫ = 0 := by
  obtain ⟨u, _, hu⟩ := (Classical.choose_spec (exists_conicAmbientField_spec hdim P)).1
  rw [conicAmbientField, hu y, real_inner_comm]
  exact inner_sphereProj_self_of_mem hy (u y)

/-- Forward and backward invariance of `Metric.sphere (0 : E) 1` under the flow of
`conicAmbientField`. -/
lemma flow_conicAmbientField_mem_sphere [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι)
    (x : sphere (0 : E) 1) (t : ℝ) :
    TauCeti.flowOfLipschitz (conicAmbientField hdim P)
      (exists_lipschitzWith_conicAmbientField hdim P).choose_spec t (x : E) ∈ sphere (0 : E) 1 := by
  obtain ⟨u, hu_cont, hu_eq⟩ := (Classical.choose_spec (exists_conicAmbientField_spec hdim P)).1
  have hLip := (exists_lipschitzWith_conicAmbientField hdim P).choose_spec
  refine norm_sq_sub_one_eq_zero_of_proj_ode
    (γ := fun s ↦ TauCeti.flowOfLipschitz (conicAmbientField hdim P) hLip s (x : E))
    hu_cont (fun s ↦ ?_) ?_ t
  · simpa only [conicAmbientField, hu_eq] using TauCeti.hasDerivAt_flowOfLipschitz hLip (x : E) s
  · simpa only [Flow.map_zero_apply] using x.2

/-- Closed-loop spherical flow `conicFlow hdim P : ℝ → sphere (0 : E) 1 → sphere (0 : E) 1`
generated by the projected negative-gradient conic control law. -/
noncomputable def conicFlow [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) (t : ℝ) (x : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨TauCeti.flowOfLipschitz (conicAmbientField hdim P)
      (exists_lipschitzWith_conicAmbientField hdim P).choose_spec t (x : E),
    flow_conicAmbientField_mem_sphere hdim P x t⟩

@[simp] theorem conicFlow_zero [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) (x : sphere (0 : E) 1) :
    conicFlow hdim P 0 x = x := by
  ext; simp [conicFlow]

theorem conicFlow_add [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) (s t : ℝ) (x : sphere (0 : E) 1) :
    conicFlow hdim P (s + t) x = conicFlow hdim P s (conicFlow hdim P t x) := by
  ext; simp only [conicFlow]; rw [Flow.map_add]

theorem continuous_conicFlow [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) :
    Continuous (Function.uncurry (conicFlow hdim P)) := by
  have hLip := (exists_lipschitzWith_conicAmbientField hdim P).choose_spec
  exact Continuous.subtype_mk ((TauCeti.flowOfLipschitz (conicAmbientField hdim P) hLip).continuous
    continuous_fst (continuous_subtype_val.comp continuous_snd)) _

theorem lipschitzWith_conicFlow [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) (t : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (conicFlow hdim P t) := by
  have hLip := (exists_lipschitzWith_conicAmbientField hdim P).choose_spec
  exact ⟨_, LipschitzWith.of_dist_le_mul fun x y ↦
    (TauCeti.lipschitzWith_flowOfLipschitz hLip t).dist_le_mul (x : E) (y : E)⟩

theorem hasDerivAt_conicFlow [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1} {t : ℝ}
    (hx : conicFlow hdim P t x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    HasDerivAt (fun s ↦ (conicFlow hdim P s x : E))
      (sphereProj (conicFlow hdim P t x : E) (conicControl P (conicFlow hdim P t x : E))) t := by
  have hLip := (exists_lipschitzWith_conicAmbientField hdim P).choose_spec
  have hd : HasDerivAt (fun s ↦ (conicFlow hdim P s x : E))
      (conicAmbientField hdim P (conicFlow hdim P t x : E)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz hLip (x : E) t
  rwa [conicAmbientField_eq_of_mem_erodedFreeSpace hdim P hx] at hd

/-- Time derivative of `W(x(t))` along the closed-loop flow (`\label{time_derivative_of_W}`):
`d/dt W(x(t)) = -‖P(x(t)) u(x(t))‖² ≤ 0` whenever `x(t) ∈ M₀`. -/
theorem hasDerivAt_navigationFunc_along_conicFlow [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι)
    {x : sphere (0 : E) 1} {t : ℝ}
    (hx : conicFlow hdim P t x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    HasDerivAt (fun s ↦ navigationFunc P (conicFlow hdim P s x : E))
      (-‖sphereProj (conicFlow hdim P t x : E) (conicControl P (conicFlow hdim P t x : E))‖ ^ 2)
      t := by
  set y := conicFlow hdim P t x
  obtain ⟨W, hW_open, hM₀W, hW_cd⟩ := contDiffOn_navigationFunc_ambient hdim P
  have hW_diff : DifferentiableAt ℝ (navigationFunc P) (y : E) :=
    (hW_cd.contDiffAt (hW_open.mem_nhds (hM₀W ⟨y, hx, rfl⟩))).differentiableAt (by decide)
  convert hW_diff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_conicFlow hdim P hx) using 1
  · rfl
  · rw [sphereProj_conicControl_eq_neg_fderiv hdim P hx, ← real_inner_self_eq_norm_sq, neg_inj]
    calc ⟪sphereProj (y : E) (conicControl P (y : E)),
            sphereProj (y : E) (conicControl P (y : E))⟫
        = ⟪sphereProj (y : E) (sphereProj (y : E) (conicControl P (y : E))),
            conicControl P (y : E)⟫ := (isSymmetric_sphereProj _ _ _).symm
      _ = ⟪sphereProj (y : E) (conicControl P (y : E)), conicControl P (y : E)⟫ := by
            rw [sphereProj_sphereProj y.2 (conicControl P (y : E))]

private lemma continuous_greatCircle (a b : sphere (0 : E) 1) (hab : ⟪(a : E), (b : E)⟫ = 0) :
    Continuous (TauCeti.greatCircle a b hab) :=
  Continuous.subtype_mk (by
    rw [show (fun s : ℝ ↦ (TauCeti.greatCircle a b hab s : E)) =
        fun s ↦ Real.cos s • (a : E) + Real.sin s • (b : E) by
      ext s; exact TauCeti.coe_greatCircle_apply _ _ _ s]
    fun_prop) _

private lemma mem_frontier_erodedFreeSpace_iff {ι : Type*} (P : ConicNavigationParams E ι)
    (x : sphere (0 : E) 1) :
    x ∈ frontier (erodedFreeSpace 0 (combinedUnsafeSet P.U)) ↔ ∃ i, x ∈ frontier (P.U i) := by
  obtain ⟨r₀, hr₀, hdist_sep⟩ := exists_pairwise_obstacle_sep_radius P
  have hint_eq : interior (combinedUnsafeSet P.U) = ⋃ i, interior (P.U i) := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_)
      (Set.iUnion_subset fun i ↦ interior_mono (Set.subset_iUnion P.U i))
    obtain ⟨i₀, hi₀⟩ := mem_combinedUnsafeSet.1 (interior_subset hy)
    obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    refine Set.mem_iUnion.2 ⟨i₀, interior_maximal ?_
      (Metric.isOpen_ball (x := y) (ε := min r (r₀ / 2)))
      (Metric.mem_ball_self (lt_min hr0 (half_pos hr₀)))⟩
    intro z hz; rw [Metric.mem_ball] at hz
    obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 (interior_subset (hrsub
      (Metric.mem_ball.2 (lt_of_lt_of_le hz (min_le_left _ _)))))
    have hjeq : j = i₀ := by
      by_contra hne; have h1 := hdist_sep hne _ hj _ hi₀
      have h2 := lt_of_lt_of_le hz (min_le_right _ _); linarith
    exact hjeq ▸ hj
  rw [erodedFreeSpace_zero_eq, frontier_compl,
    (isOpen_interior (s := combinedUnsafeSet P.U)).frontier_eq, hint_eq]
  simp only [Set.mem_sdiff, Set.mem_iUnion]
  refine ⟨fun ⟨hxcl, hnot⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := mem_combinedUnsafeSet.1 ((isClosed_combinedUnsafeSet P).closure_subset_iff.2
      (Set.iUnion_subset fun i ↦ interior_subset.trans (Set.subset_iUnion P.U i)) hxcl)
    exact ⟨i, ⟨subset_closure hi, fun hxi ↦ hnot ⟨i, hxi⟩⟩⟩
  · have hfr_i := (isClosed_conicObstacle (P.g i) (P.ξ i)).frontier_eq ▸ hi
    have hcl_int : x ∈ closure (interior (P.U i)) := by
      have hx_in : ⟪(x : E), (P.g i : E)⟫ = Real.cos (P.ξ i) := by
        rw [conicParams_U_eq P i, frontier_conicObstacle (P.g i) (P.hξ i),
          Set.mem_ofPred_eq] at hi; exact hi
      obtain ⟨q, hgq, hx_gc⟩ := exists_greatCircle_eq_of_inner_eq_cos (P.hξ i) hx_in
      rw [mem_closure_iff_nhds]; intro U hU
      have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, TauCeti.greatCircle (P.g i) q hgq (P.ξ i - t) ∈ U :=
        ((continuous_greatCircle (P.g i) q hgq).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt.eventually
          (by simp only [Function.comp_apply, Pi.sub_apply, id_eq, sub_zero, hx_gc]; exact hU)
      obtain ⟨t, htU, htxi⟩ := (ht.and (Ioo_mem_nhdsGT (P.hξ i).1)).exists
      refine ⟨TauCeti.greatCircle (P.g i) q hgq (P.ξ i - t), htU, ?_⟩
      rw [conicParams_U_eq P i, interior_conicObstacle (P.g i) (P.hξ i), Set.mem_ofPred_eq,
        TauCeti.inner_greatCircle_left]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi
        (sub_nonneg.2 htxi.2.le) (P.hξ i).2.le (sub_lt_self _ htxi.1)
    refine ⟨closure_mono (Set.subset_iUnion _ i) hcl_int, fun ⟨j, hj⟩ ↦ ?_⟩
    have hjeq : j = i := by
      by_contra hne; have h1 := hdist_sep hne _ (interior_subset hj) _ hfr_i.1
      rw [dist_self] at h1; linarith
    exact hfr_i.2 (hjeq ▸ hj)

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

private lemma sphericalSep_pos_of_ne {a b : sphere (0 : E) 1} (hab : a ≠ b) :
    0 < sphericalSep (a : E) (b : E) :=
  lt_of_le_of_ne (sphericalSep_nonneg a.2 b.2) fun h0 ↦
    hab (Subtype.ext ((sphericalSep_eq_zero_iff a.2 b.2).1 h0.symm))

private lemma ne_xd_of_mem_pNeighborhood {ι : Type*} (P : ConicNavigationParams E ι) {i : ι}
    {x : sphere (0 : E) 1} (hx : x ∈ pNeighborhood P.ε (P.U i)) : x ≠ P.xd := fun h ↦
  P.hxd_safe (mem_dilation.2 ⟨⟨P.g i,
    mem_combinedUnsafeSet.2 ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩⟩,
    le_trans (csInf_le_csInf
      ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg P.xd.2 a.2⟩
      (Set.Nonempty.image _ ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)
      (Set.image_mono fun a ha ↦ mem_combinedUnsafeSet.2 ⟨i, ha⟩)) (h ▸ hx.1).2⟩)

private lemma g_ne_xd {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) : P.g i ≠ P.xd :=
  fun h ↦ P.hxd_safe (mem_dilation.2 ⟨⟨P.g i,
    mem_combinedUnsafeSet.2 ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩⟩,
    (sphericalSetSep_le_of_mem (mem_combinedUnsafeSet.2
      ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)).trans_eq
      (by rw [← h, sphericalSep_self (P.g i).2]) |>.trans P.hε_pos.le⟩)

private lemma conicControl_frontier_obstacle (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*}
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1} {i : ι}
    (hx : x ∈ frontier (P.U i)) :
    conicControl P (x : E) =
      -(P.k₁ * deriv (P.barrier i) (P.deltaLo i) / sphericalSep (x : E) (P.xd : E)) •
        (P.g i : E) ∧
      sphereProj (x : E) (conicControl P (x : E)) ≠ 0 := by
  classical
  have hx_inner : ⟪(x : E), (P.g i : E)⟫ = Real.cos (P.ξ i) := by
    rw [conicParams_U_eq P i, frontier_conicObstacle (P.g i) (P.hξ i)] at hx; exact hx
  have hsep_lo : sphericalSep (x : E) (P.g i : E) = P.deltaLo i := by
    simp [conicParams_deltaLo_eq P i, sphericalSep_apply, hx_inner]
  have hΔlt : P.deltaLo i < P.deltaHi i := P.deltaLo_lt_deltaHi hdim i
  have hmem_p : x ∈ pNeighborhood P.ε (P.U i) :=
    (mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
      (P.ξ_add_arccos_lt_pi hdim i)).2 (by rw [hsep_lo]; exact ⟨le_rfl, hΔlt.le⟩)
  have hex : ∃ j, P.deltaLo j ≤ sphericalSep (x : E) (P.g j : E) ∧
      sphericalSep (x : E) (P.g j : E) ≤ P.deltaHi j :=
    ⟨i, by rw [hsep_lo]; exact ⟨le_rfl, hΔlt.le⟩⟩
  have hch : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (P.disjoint_pNeighborhood hne)
      ((mem_pNeighborhood_conicObstacle_iff hdim x (P.g hex.choose) (P.hξ hex.choose).1 P.hε_pos
        (P.ξ_add_arccos_lt_pi hdim hex.choose)).2 hex.choose_spec) hmem_p
  have hd_xd_pos := sphericalSep_pos_of_ne (ne_xd_of_mem_pNeighborhood P hmem_p)
  have hctrl : conicControl P (x : E) =
      -(P.k₁ * deriv (P.barrier i) (P.deltaLo i) / sphericalSep (x : E) (P.xd : E)) •
        (P.g i : E) := by
    simp only [conicControl_eq, hex, ↓reduceDIte]; rw [hch]
    simp only [hsep_lo, conicIndividualControl_eq]
    rw [conicParams_deltaLo_eq P i, (P.barrier i).map_lo]
    simp only [zero_smul, zero_sub, smul_neg, neg_smul, smul_smul, neg_inj]
    refine congrArg (fun c : ℝ ↦ c • (P.g i : E)) ?_; field_simp [hd_xd_pos.ne']; ring
  refine ⟨hctrl, fun h0 ↦ ?_⟩
  rw [hctrl, map_smul, smul_eq_zero] at h0
  have hdh_pos : 0 < deriv (P.barrier i) (P.deltaLo i) := by
    rw [conicParams_deltaLo_eq P i]; exact (P.barrier i).deriv_pos _ ⟨le_rfl, hΔlt⟩
  rcases h0 with hc | hproj
  · exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero P.hk₁.ne' hdh_pos.ne') hd_xd_pos.ne') hc
  · exact sphereProj_ne_zero_of_inner_eq_cos (P.hξ i) (by rwa [real_inner_comm]) hproj

/-- **Theorem 1 (Claim 1 — forward invariance)** (`\label{maintheorem:conic_constraints}`):
the free space `M₀ = erodedFreeSpace 0 (combinedUnsafeSet P.U)` is forward invariant under the
closed-loop conic flow. -/
theorem conic_forwardInvariant_erodedFreeSpace [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι)
    {x₀ : sphere (0 : E) 1} (hx₀ : x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U))
    {t : ℝ} (ht : 0 ≤ t) :
    conicFlow hdim P t x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) := by
  by_contra hnot
  let M₀ : Set (sphere (0 : E) 1) := erodedFreeSpace 0 (combinedUnsafeSet P.U)
  let S : Set ℝ := {s ∈ Set.Icc 0 t | conicFlow hdim P s x₀ ∈ M₀}
  have hS_comp : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_erodedFreeSpace 0 (combinedUnsafeSet P.U)).preimage
      ((continuous_conicFlow hdim P).comp (continuous_id.prodMk continuous_const)))
  obtain ⟨⟨htStar0, htStart⟩, hxStar_M₀⟩ :=
    hS_comp.sSup_mem ⟨0, ⟨le_rfl, ht⟩, by rw [conicFlow_zero]; exact hx₀⟩
  set tStar := sSup S
  have htStar_lt : tStar < t := lt_of_le_of_ne htStart fun heq ↦ hnot (heq ▸ hxStar_M₀)
  have h_out : ∀ s ∈ Set.Ioo tStar t, conicFlow hdim P s x₀ ∉ M₀ := fun s hs hmem ↦
    not_lt_of_ge (le_csSup hS_comp.bddAbove ⟨⟨htStar0.trans hs.1.le, hs.2.le⟩, hmem⟩) hs.1
  set xStar := conicFlow hdim P tStar x₀
  have hcont_flow : ContinuousAt (fun s ↦ conicFlow hdim P s x₀) tStar :=
    ((continuous_conicFlow hdim P).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hxStar_fr : xStar ∈ frontier M₀ := by
    refine ⟨subset_closure hxStar_M₀, fun hx_int ↦ ?_⟩
    obtain ⟨s, hs_in, hs_t⟩ :=
      (((hcont_flow.eventually (isOpen_interior.mem_nhds hx_int)).filter_mono
        nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT htStar_lt)).exists
    exact h_out s hs_t (interior_subset hs_in)
  have hW_max : navigationFunc P (xStar : E) = P.k₁ :=
    (navigationFunc_eq_max_iff hdim P hxStar_M₀).2 hxStar_fr
  obtain ⟨i, hi_fr⟩ := (mem_frontier_erodedFreeSpace_iff P xStar).1 hxStar_fr
  have hd_neg : -‖sphereProj (xStar : E) (conicControl P (xStar : E))‖ ^ 2 < 0 :=
    neg_lt_zero.2 (sq_pos_of_ne_zero (norm_ne_zero_iff.2
      (conicControl_frontier_obstacle hdim P hi_fr).2))
  have hW_lt : ∀ᶠ s in 𝓝[>] tStar, navigationFunc P (conicFlow hdim P s x₀ : E) < P.k₁ := by
    have hlt_ev := ((hasDerivAt_iff_tendsto_slope.1
      (hasDerivAt_navigationFunc_along_conicFlow hdim P hxStar_M₀)).mono_left
      (nhdsWithin_mono tStar fun _ h ↦ (Set.mem_Ioi.1 h).ne')).eventually (gt_mem_nhds hd_neg)
    rw [eventually_nhdsWithin_iff] at hlt_ev ⊢
    filter_upwards [hlt_ev] with s hs hgt
    have hsl := hs hgt
    rwa [slope_def_field, div_lt_iff₀ (sub_pos.2 hgt), zero_mul, sub_lt_zero, hW_max] at hsl
  obtain ⟨r₀, hr₀, hdist_sep⟩ := exists_pairwise_obstacle_sep_radius P
  have hd_xd_pos := sphericalSep_pos_of_ne fun h ↦ by
    have h0 := (navigationFunc_eq_zero_iff hdim P hxStar_M₀).2 h; linarith [P.hk₁]
  have hxStar_U : xStar ∈ P.U i := ((isClosed_conicObstacle (P.g i) (P.ξ i)).frontier_eq ▸ hi_fr).1
  have hxStar_dil : xStar ∈ dilation (P.ε + (1 - Real.cos P.δ - P.ε) / 2) (P.U i) :=
    ⟨⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩,
      (sphericalSetSep_le_of_mem hxStar_U).trans_eq (sphericalSep_self xStar.2) |>.trans
        (by have h := P.hε_delta; linarith [P.hε_pos])⟩
  obtain ⟨rβ, hrβ0, hβ_loc⟩ := exists_local_obstacleBeta_eq_barrier hdim P hxStar_dil
  have hΔlt : P.deltaLo i < P.deltaHi i := P.deltaLo_lt_deltaHi hdim i
  have hbar_deriv : HasDerivAt (P.barrier i) (deriv (P.barrier i) (P.deltaLo i)) (P.deltaLo i) :=
    (((P.barrier i).analyticOnNhd (P.deltaLo i) ⟨le_rfl, hΔlt.le⟩).contDiffAt
      (n := 1) |>.differentiableAt one_ne_zero).hasDerivAt
  have hderiv_pos : 0 < deriv (P.barrier i) (P.deltaLo i) := by
    rw [conicParams_deltaLo_eq P i]; exact (P.barrier i).deriv_pos _ ⟨le_rfl, hΔlt⟩
  have hbar_neg_ev : ∀ᶠ p in 𝓝[<] (P.deltaLo i), (P.barrier i) p < 0 := by
    have hlt_ev := ((hasDerivAt_iff_tendsto_slope.1 hbar_deriv).mono_left
      (nhdsWithin_mono (P.deltaLo i) fun _ h ↦ (Set.mem_Iio.1 h).ne)).eventually
      (lt_mem_nhds hderiv_pos)
    rw [eventually_nhdsWithin_iff] at hlt_ev ⊢
    filter_upwards [hlt_ev] with p hp hplt
    have h1 := hp hplt
    rw [slope_def_field, conicParams_deltaLo_eq P i, (P.barrier i).map_lo, sub_zero] at h1
    by_contra! hnn
    exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hnn (sub_nonpos.2 hplt.le)) h1
  have hcont_val : ContinuousAt (fun s ↦ (conicFlow hdim P s x₀ : E)) tStar :=
    continuous_subtype_val.continuousAt.comp hcont_flow
  have hcont_sep_g : ContinuousAt (fun s ↦ sphericalSep (conicFlow hdim P s x₀ : E) (P.g i : E))
      tStar := continuousAt_const.sub (hcont_val.inner continuousAt_const)
  have hcont_sep_xd : ContinuousAt (fun s ↦ sphericalSep (conicFlow hdim P s x₀ : E) (P.xd : E))
      tStar := continuousAt_const.sub (hcont_val.inner continuousAt_const)
  have hsep_xStar_g : sphericalSep (xStar : E) (P.g i : E) = P.deltaLo i := by
    have hx_in : ⟪(xStar : E), (P.g i : E)⟫ = Real.cos (P.ξ i) := by
      rw [conicParams_U_eq P i, frontier_conicObstacle (P.g i) (P.hξ i)] at hi_fr; exact hi_fr
    simp [conicParams_deltaLo_eq P i, sphericalSep_apply, hx_in]
  have hcont_den : ContinuousAt
      (fun s ↦ sphericalSep (conicFlow hdim P s x₀ : E) (P.xd : E) +
        obstacleBeta P (conicFlow hdim P s x₀ : E)) tStar := by
    refine hcont_sep_xd.add (ContinuousAt.congr ?_ (Filter.eventuallyEq_iff_exists_mem.2
      ⟨(fun s ↦ (conicFlow hdim P s x₀ : E)) ⁻¹' Metric.ball (xStar : E) rβ,
        hcont_val.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrβ0)),
        fun s hs ↦ (hβ_loc _ hs).symm⟩))
    have hext_cont : ContinuousAt (P.barrier i).extend (sphericalSep (xStar : E) (P.g i : E)) := by
      rw [hsep_xStar_g, conicParams_deltaLo_eq P i]
      exact ((P.barrier i).hasDerivAt_extend_of_mem_Icc ⟨le_rfl, hΔlt.le⟩).continuousAt
    exact ContinuousAt.comp (g := (P.barrier i).extend)
      (f := fun s ↦ sphericalSep (conicFlow hdim P s x₀ : E) (P.g i : E)) hext_cont hcont_sep_g
  have hden_xStar : 0 < sphericalSep (xStar : E) (P.xd : E) + obstacleBeta P (xStar : E) := by
    have hle_hi : P.deltaLo i ≤ 1 - Real.cos (P.ξ i + Real.arccos (1 - P.ε)) := hΔlt.le
    rw [hβ_loc _ (Metric.mem_ball_self hrβ0), hsep_xStar_g, conicBarrier_extend_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd hle_hi h, conicParams_deltaLo_eq P i,
      (P.barrier i).map_lo, add_zero]
    exact hd_xd_pos
  have h_in_int : ∀ᶠ s in 𝓝[>] tStar,
      sphericalSep (conicFlow hdim P s x₀ : E) (P.g i : E) < P.deltaLo i := by
    filter_upwards [Ioo_mem_nhdsGT htStar_lt,
      (hcont_flow.eventually (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (half_pos hr₀)))).filter_mono nhdsWithin_le_nhds]
      with s hs_t hs_ball
    have hs_out : conicFlow hdim P s x₀ ∉ M₀ := h_out s hs_t
    have hs_out' := hs_out; dsimp only [M₀] at hs_out'
    rw [erodedFreeSpace_zero_eq, Set.mem_compl_iff, not_not] at hs_out'
    obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 (interior_subset hs_out')
    have hji : j = i := by
      by_contra hne
      have h1 := hdist_sep hne _ hj _ hxStar_U
      have hb1 := Metric.mem_ball.1 hs_ball; linarith
    have hsi_int : conicFlow hdim P s x₀ ∈ interior (P.U i) := by
      by_contra hnot_int
      have hfr_i : conicFlow hdim P s x₀ ∈ frontier (P.U i) := by
        rw [conicParams_U_eq P i, (isClosed_conicObstacle (P.g i) (P.ξ i)).frontier_eq]
        exact ⟨hji ▸ hj, hnot_int⟩
      exact hs_out ((isClosed_erodedFreeSpace 0 (combinedUnsafeSet P.U)).closure_subset_iff.2
        subset_rfl (frontier_subset_closure ((mem_frontier_erodedFreeSpace_iff P _).2 ⟨i, hfr_i⟩)))
    rw [conicParams_U_eq P i, interior_conicObstacle (P.g i) (P.hξ i), Set.mem_ofPred_eq] at hsi_int
    simp only [conicParams_deltaLo_eq P i, sphericalSep_apply]; linarith
  have h_bar_lt : ∀ᶠ s in 𝓝[>] tStar,
      (P.barrier i) (sphericalSep (conicFlow hdim P s x₀ : E) (P.g i : E)) < 0 := by
    have hc : Tendsto (fun s ↦ sphericalSep (conicFlow hdim P s x₀ : E) (P.g i : E))
        (𝓝[>] tStar) (𝓝 (sphericalSep (xStar : E) (P.g i : E))) := hcont_sep_g.continuousWithinAt
    rw [hsep_xStar_g] at hc
    exact (tendsto_nhdsWithin_iff.2 ⟨hc, h_in_int⟩).eventually hbar_neg_ev
  obtain ⟨s, hs_wlt, hs_in_int, hs_blt, hs_ball, hs_den, hs_xd⟩ :=
    (hW_lt.and (h_in_int.and (h_bar_lt.and
      ((hcont_val.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrβ0))).and
        ((hcont_den.eventually (lt_mem_nhds hden_xStar)).and
          (hcont_sep_xd.eventually (lt_mem_nhds hd_xd_pos)))
      |>.filter_mono nhdsWithin_le_nhds)))).exists
  have hβ_s : obstacleBeta P (conicFlow hdim P s x₀ : E) < 0 := by
    rw [hβ_loc _ hs_ball, conicBarrier_extend_eq]
    split_ifs with hle
    · exact hs_blt
    · exact absurd (hs_in_int.le.trans hΔlt.le) hle
  have hW_gt : P.k₁ < navigationFunc P (conicFlow hdim P s x₀ : E) := by
    rw [navigationFunc_eq, lt_div_iff₀ hs_den]; nlinarith [P.hk₁]
  linarith

theorem antitoneOn_navigationFunc_along_conicFlow [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι)
    {x₀ : sphere (0 : E) 1} (hx₀ : x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    AntitoneOn (fun t ↦ navigationFunc P (conicFlow hdim P t x₀ : E)) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · intro t ht
    obtain ⟨W, hW_open, hM₀W, hW_cd⟩ := contDiffOn_navigationFunc_ambient hdim P
    have hW_c := hW_cd.continuousOn.continuousAt
      (hW_open.mem_nhds (hM₀W ⟨_, conic_forwardInvariant_erodedFreeSpace hdim P hx₀ ht, rfl⟩))
    have h_flow_val : ContinuousAt (fun s : ℝ ↦ (conicFlow hdim P s x₀ : E)) t :=
      (continuous_subtype_val.comp ((continuous_conicFlow hdim P).comp
        (continuous_id.prodMk continuous_const))).continuousAt
    exact (ContinuousAt.comp (g := navigationFunc P)
      (f := fun s : ℝ ↦ (conicFlow hdim P s x₀ : E)) hW_c h_flow_val).continuousWithinAt
  · intro t ht; rw [interior_Ici] at ht
    exact (hasDerivAt_navigationFunc_along_conicFlow hdim P
      (conic_forwardInvariant_erodedFreeSpace hdim P
        hx₀ ht.le)).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht
    rw [(hasDerivAt_navigationFunc_along_conicFlow hdim P
      (conic_forwardInvariant_erodedFreeSpace hdim P hx₀ ht.le)).deriv]
    exact neg_nonpos.2 (sq_nonneg _)

end ConicFlowAndInvariance

/-! ### Equilibrium Set and Fact 1 (Isolated Undesired Equilibria) -/

section EquilibriaAndFact1

/-- The equilibrium / largest invariant set
`\mathcal{E} = \{x \in \mathcal{M}_0 \mid P(x) u(x) = 0\}`
(`\label{largest_invariant_set_defnition}`, Eq. (28)). -/
noncomputable def conicEquilibriumSet {ι : Type*} (P : ConicNavigationParams E ι) :
    Set (sphere (0 : E) 1) :=
  {x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
    sphereProj (x : E) (conicControl P (x : E)) = 0}

theorem conicEquilibriumSet_def {ι : Type*} (P : ConicNavigationParams E ι) :
    conicEquilibriumSet P =
      {x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
        sphereProj (x : E) (conicControl P (x : E)) = 0} := (rfl)

@[simp, grind =] theorem mem_conicEquilibriumSet {ι : Type*} (P : ConicNavigationParams E ι)
    {x : sphere (0 : E) 1} :
    x ∈ conicEquilibriumSet P ↔
      x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) ∧
        sphereProj (x : E) (conicControl P (x : E)) = 0 := Iff.rfl

theorem conicFlow_eq_self_of_mem_conicEquilibriumSet [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι)
    {x : sphere (0 : E) 1} (hx : x ∈ conicEquilibriumSet P) (t : ℝ) :
    conicFlow hdim P t x = x := by
  have hLip := (exists_lipschitzWith_conicAmbientField hdim P).choose_spec
  have hzero : conicAmbientField hdim P (x : E) = 0 := by
    rw [conicAmbientField_eq_of_mem_erodedFreeSpace hdim P hx.1, hx.2]
  ext; exact (TauCeti.forall_flowOfLipschitz_eq_self_iff hLip (x : E)).2 hzero t

/-- Evaluation of `conicControl P` inside the `ε`-neighborhood `pNeighborhood P.ε (P.U i)`. -/
theorem conicControl_eq_of_mem_pNeighborhood (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1} {i : ι}
    (hx : x ∈ pNeighborhood P.ε (P.U i)) :
    conicControl P (x : E) =
      (P.k₁ / (P.barrier i (sphericalSep (x : E) (P.g i : E)) +
        sphericalSep (x : E) (P.xd : E)) ^ 2) • conicIndividualControl P i (x : E) := by
  classical
  have hex : ∃ j, P.deltaLo j ≤ sphericalSep (x : E) (P.g j : E) ∧
      sphericalSep (x : E) (P.g j : E) ≤ P.deltaHi j :=
    ⟨i, (mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
      (P.ξ_add_arccos_lt_pi hdim i)).1 hx⟩
  have hch : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (P.disjoint_pNeighborhood hne)
      ((mem_pNeighborhood_conicObstacle_iff hdim x (P.g hex.choose) (P.hξ hex.choose).1 P.hε_pos
        (P.ξ_add_arccos_lt_pi hdim hex.choose)).2 hex.choose_spec) hx
  simp only [conicControl_eq, hex, ↓reduceDIte]; rw [hch]

/-- Evaluation of `conicControl P` outside all obstacle `ε`-neighborhoods. -/
theorem conicControl_eq_of_notMem_pNeighborhood (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx : ∀ i, x ∉ pNeighborhood P.ε (P.U i)) :
    conicControl P (x : E) =
      (P.k₁ / (1 + sphericalSep (x : E) (P.xd : E)) ^ 2) • (P.xd : E) := by
  classical
  have hno : ¬ ∃ i, P.deltaLo i ≤ sphericalSep (x : E) (P.g i : E) ∧
      sphericalSep (x : E) (P.g i : E) ≤ P.deltaHi i := by
    rintro ⟨i, hi⟩
    exact hx i ((mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
      (P.ξ_add_arccos_lt_pi hdim i)).2 hi)
  simp only [conicControl_eq, hno, ↓reduceDIte]

/-- The feedback control vector `conicControl P x` never vanishes on `M₀`. -/
theorem conicControl_ne_zero_of_mem_erodedFreeSpace (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (_hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    conicControl P (x : E) ≠ 0 := by
  by_cases hex : ∃ i, x ∈ pNeighborhood P.ε (P.U i)
  · obtain ⟨i, hi⟩ := hex
    rw [conicControl_eq_of_mem_pNeighborhood hdim P hi]
    have hIcc := (mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
      (P.ξ_add_arccos_lt_pi hdim i)).1 hi
    have hd_xd_pos := sphericalSep_pos_of_ne (ne_xd_of_mem_pNeighborhood P hi)
    have hb_nn := (P.barrier i).nonneg_of_mem_Icc hIcc
    rw [smul_ne_zero_iff]
    refine ⟨div_ne_zero P.hk₁.ne' (by positivity), fun h0 ↦ ?_⟩
    rw [conicIndividualControl_eq, sub_eq_zero] at h0
    have hn := congrArg norm h0
    by_cases heq : sphericalSep (x : E) (P.g i : E) = P.deltaHi i
    · rw [heq, conicParams_deltaHi_eq P i, (P.barrier i).map_hi, (P.barrier i).deriv_hi] at hn
      simp only [zero_mul, zero_smul, norm_zero, norm_smul, norm_eq_of_mem_sphere P.xd, mul_one,
        Real.norm_of_nonneg zero_le_one] at hn
      exact zero_ne_one hn.symm
    · have hdh_pos : 0 < deriv (P.barrier i) (sphericalSep (x : E) (P.g i : E)) :=
        (P.barrier i).deriv_pos _ ⟨hIcc.1, lt_of_le_of_ne hIcc.2 heq⟩
      have hc_pos := mul_pos hdh_pos hd_xd_pos
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere P.xd, norm_eq_of_mem_sphere (P.g i),
        mul_one, mul_one, Real.norm_of_nonneg hb_nn, Real.norm_of_nonneg hc_pos.le] at hn
      rw [hn, smul_right_inj hc_pos.ne'] at h0
      exact g_ne_xd P i (Subtype.ext h0.symm)
  · push Not at hex
    rw [conicControl_eq_of_notMem_pNeighborhood hdim P hex, smul_ne_zero_iff]
    refine ⟨div_ne_zero P.hk₁.ne' (by have := sphericalSep_nonneg x.2 P.xd.2; positivity),
      fun h0 ↦ ?_⟩
    have hn := norm_eq_of_mem_sphere P.xd; rw [h0, norm_zero] at hn; exact zero_ne_one hn

/-- Alternate characterization of `\mathcal{E}` (`\label{alternate_expression_for_equilibrium_set}`,
Eq. (29)): `x ∈ conicEquilibriumSet P` iff `x ∈ M₀` and `u(x) = c • x` for some `c ≠ 0`. -/
theorem mem_conicEquilibriumSet_iff_exists_smul (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1} :
    x ∈ conicEquilibriumSet P ↔
      x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) ∧
        ∃ c : ℝ, c ≠ 0 ∧ conicControl P (x : E) = c • (x : E) := by
  rw [mem_conicEquilibriumSet]
  refine and_congr_right fun hx ↦ ?_
  rw [sphereProj_apply_eq_zero_iff x.2 (conicControl P (x : E))]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun h0 ↦ ?_, hc⟩, fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩
  rw [h0, zero_smul] at hc
  exact conicControl_ne_zero_of_mem_erodedFreeSpace hdim P hx hc

/-- The undesired equilibrium cone set
`\mathcal{N}_{\mathcal{E}}^i = (\mathcal{N}_\epsilon(\mathcal{U}_i))^\circ \cap`
`\mathcal{C}(-\mathbf{x}_d, \mathbf{g}_i)`
(`\label{expression_for_NE}`, Eq. (30)). -/
noncomputable def conicUndesiredSet {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    Set (sphere (0 : E) 1) :=
  {x | x ∈ interior (pNeighborhood P.ε (P.U i)) ∧ (x : E) ∈ convexCone (-P.xd : E) (P.g i : E)}

theorem conicUndesiredSet_def {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    conicUndesiredSet P i =
      {x | x ∈ interior (pNeighborhood P.ε (P.U i)) ∧
        (x : E) ∈ convexCone (-P.xd : E) (P.g i : E)} := (rfl)

@[simp, grind =] theorem mem_conicUndesiredSet {ι : Type*} (P : ConicNavigationParams E ι) (i : ι)
    {x : sphere (0 : E) 1} :
    x ∈ conicUndesiredSet P i ↔
      x ∈ interior (pNeighborhood P.ε (P.U i)) ∧
        (x : E) ∈ convexCone (-P.xd : E) (P.g i : E) := Iff.rfl

/-- Characterization of the topological interior of `pNeighborhood P.ε (P.U i)` in terms of strict
spherical separation bounds `(P.deltaLo i, P.deltaHi i)`. -/
theorem interior_pNeighborhood_conicObstacle_iff (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) (x : sphere (0 : E) 1) :
    x ∈ interior (pNeighborhood P.ε (P.U i)) ↔
      P.deltaLo i < sphericalSep (x : E) (P.g i : E) ∧
        sphericalSep (x : E) (P.g i : E) < P.deltaHi i := by
  refine ⟨fun hx ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hIcc := (mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
      (P.ξ_add_arccos_lt_pi hdim i)).1 (interior_subset hx)
    refine ⟨lt_of_le_of_ne hIcc.1 fun heq ↦ ?_, lt_of_le_of_ne hIcc.2 fun heq ↦ ?_⟩
    · have hinner : ⟪(x : E), (P.g i : E)⟫ = Real.cos (P.ξ i) := by
        simp only [conicParams_deltaLo_eq P i, sphericalSep_apply] at heq; linarith
      obtain ⟨q, hgq, hx_gc⟩ := exists_greatCircle_eq_of_inner_eq_cos (P.hξ i) hinner
      have ht : ∀ᶠ t : ℝ in 𝓝[>] 0,
          TauCeti.greatCircle (P.g i) q hgq (P.ξ i - t) ∈ interior (pNeighborhood P.ε (P.U i)) :=
        ((continuous_greatCircle (P.g i) q hgq).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt.eventually
          (by simp only [Function.comp_apply, Pi.sub_apply, id_eq, sub_zero, hx_gc]
              exact isOpen_interior.mem_nhds hx)
      obtain ⟨t, hmem, htxi⟩ := (ht.and (Ioo_mem_nhdsGT (P.hξ i).1)).exists
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi
        (sub_nonneg.2 htxi.2.le) (P.hξ i).2.le (sub_lt_self _ htxi.1)
      have hle := (mem_pNeighborhood_conicObstacle_iff hdim _ (P.g i) (P.hξ i).1 P.hε_pos
        (P.ξ_add_arccos_lt_pi hdim i)).1 (interior_subset hmem) |>.1
      simp only [sphericalSep_apply, TauCeti.inner_greatCircle_left] at hle; linarith
    · set u := P.ξ i + Real.arccos (1 - P.ε)
      have hu : 0 < u ∧ u < Real.pi :=
        ⟨by linarith [(P.hξ i).1, P.arccos_one_sub_ε_pos], P.ξ_add_arccos_lt_pi hdim i⟩
      have hinner : ⟪(x : E), (P.g i : E)⟫ = Real.cos u := by
        simp only [conicParams_deltaHi_eq P i, sphericalSep_apply] at heq; linarith
      obtain ⟨q, hgq, hx_gc⟩ := exists_greatCircle_eq_of_inner_eq_cos hu hinner
      have ht : ∀ᶠ t : ℝ in 𝓝[>] 0,
          TauCeti.greatCircle (P.g i) q hgq (u + t) ∈ interior (pNeighborhood P.ε (P.U i)) :=
        ((continuous_greatCircle (P.g i) q hgq).continuousAt.comp
          (continuousAt_const.add continuousAt_id)).continuousWithinAt.eventually
          (by simp only [Function.comp_apply, Pi.add_apply, id_eq, add_zero]
              rw [hx_gc]; exact isOpen_interior.mem_nhds hx)
      obtain ⟨t, hmem, htu⟩ := (ht.and (Ioo_mem_nhdsGT (sub_pos.2 hu.2))).exists
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi
        hu.1.le (add_le_of_le_sub_left htu.2.le) (lt_add_of_pos_right u htu.1)
      have hle := (mem_pNeighborhood_conicObstacle_iff hdim _ (P.g i) (P.hξ i).1 P.hε_pos
        (P.ξ_add_arccos_lt_pi hdim i)).1 (interior_subset hmem) |>.2
      simp only [sphericalSep_apply, TauCeti.inner_greatCircle_left] at hle
      dsimp only [u] at hlt; linarith
  · let U : Set (sphere (0 : E) 1) :=
      {y | P.deltaLo i < sphericalSep (y : E) (P.g i : E)} ∩
      {y | sphericalSep (y : E) (P.g i : E) < P.deltaHi i}
    have hU : IsOpen U := by
      simp only [U, sphericalSep_apply]
      exact (isOpen_lt continuous_const
        (continuous_const.sub (continuous_subtype_val.inner continuous_const))).inter
        (isOpen_lt
          (continuous_const.sub (continuous_subtype_val.inner continuous_const)) continuous_const)
    refine interior_maximal (fun y hy ↦ ?_) hU ⟨hlo, hhi⟩
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hy
    exact (mem_pNeighborhood_conicObstacle_iff hdim y (P.g i) (P.hξ i).1 P.hε_pos
      (P.ξ_add_arccos_lt_pi hdim i)).2 ⟨le_of_lt hy.1, le_of_lt hy.2⟩

private lemma inner_le_of_mem_convexCone_neg {a b x : sphere (0 : E) 1} (hab : a ≠ b)
    (hx : (x : E) ∈ convexCone (a : E) (-b : E)) :
    ⟪(x : E), (b : E)⟫ ≤ ⟪(a : E), (b : E)⟫ := by
  obtain ⟨c₁, c₂, hc1, hc2, hxc⟩ := mem_convexCone.1 hx
  rw [smul_neg, ← sub_eq_add_neg] at hxc
  set u := ⟪(a : E), (b : E)⟫
  have hu_lt : u < 1 := (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere a)
    (norm_eq_of_mem_sphere b)).2 (Subtype.coe_ne_coe.2 hab)
  have hu_ge : -1 ≤ u :=
    neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere a) (norm_eq_of_mem_sphere b)
  have hnorm_sq : c₁ ^ 2 + c₂ ^ 2 - 2 * c₁ * c₂ * u = 1 := by
    have h1 : ⟪(x : E), (x : E)⟫ = 1 := inner_self_eq_one_unit x
    have hba : ⟪(b : E), (a : E)⟫ = ⟪(a : E), (b : E)⟫ := real_inner_comm (a : E) (b : E)
    simp only [hxc, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, inner_self_eq_one_unit a, inner_self_eq_one_unit b, hba] at h1
    dsimp [u]; linarith
  have hxb : ⟪(x : E), (b : E)⟫ = c₁ * u - c₂ := by
    rw [hxc, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_self_eq_one_unit b]
    dsimp [u]; ring
  rw [hxb]; by_contra! hgt
  by_cases hc1_le : c₁ ≤ 1
  · have hu_neg : u < 0 := by nlinarith
    have hc1_lt : c₁ < 1 := by nlinarith
    have hsq1 : c₂ ^ 2 < u ^ 2 - 2 * c₁ * u ^ 2 + c₁ ^ 2 * u ^ 2 := by
      have h2 : c₂ ^ 2 < (c₁ * u - u) ^ 2 :=
        sq_lt_sq.2 (by rw [abs_of_nonneg hc2, abs_of_pos (by nlinarith)]; linarith)
      rw [show (c₁ * u - u) ^ 2 = u ^ 2 - 2 * c₁ * u ^ 2 + c₁ ^ 2 * u ^ 2 by ring] at h2; exact h2
    have hprod : 2 * c₁ ^ 2 * u ^ 2 - 2 * c₁ * u ^ 2 - 2 * c₁ * c₂ * u ≤ 0 := by
      have hnonpos : (2 * c₁ * u) * (c₁ * u - u - c₂) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
      linarith [show (2 * c₁ * u) * (c₁ * u - u - c₂) =
        2 * c₁ ^ 2 * u ^ 2 - 2 * c₁ * u ^ 2 - 2 * c₁ * c₂ * u by ring]
    have h1c : 0 < 1 - c₁ ^ 2 := by nlinarith
    have h1u : 0 < 1 - u ^ 2 := by nlinarith
    nlinarith [h1c, h1u]
  · push Not at hc1_le
    have hu_pos : 0 < u := by nlinarith
    have hsq1 : u ^ 2 < (c₁ * u - c₂) ^ 2 := by nlinarith
    have hid : (c₁ * u - c₂) ^ 2 = 1 - c₁ ^ 2 * (1 - u ^ 2) := by
      calc (c₁ * u - c₂) ^ 2
          = (c₁ ^ 2 + c₂ ^ 2 - 2 * c₁ * c₂ * u) - c₁ ^ 2 * (1 - u ^ 2) := by ring
        _ = 1 - c₁ ^ 2 * (1 - u ^ 2) := by rw [hnorm_sq]
    have h1c : 1 < c₁ ^ 2 := by nlinarith
    have h1u : 0 < 1 - u ^ 2 := by nlinarith
    nlinarith [h1c, h1u]

private lemma disjoint_pNeighborhood_convexCone_xd_neg_g (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) :
    Disjoint (pNeighborhood P.ε (P.U i)) {x | (x : E) ∈ convexCone (P.xd : E) (-P.g i : E)} := by
  rw [Set.disjoint_left]; intro x hxp hxcone
  have hle1 := inner_le_of_mem_convexCone_neg (g_ne_xd P i).symm hxcone
  have hhi := (mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
    (P.ξ_add_arccos_lt_pi hdim i)).1 hxp |>.2
  simp only [sphericalSep_apply] at hhi
  have hxd_gt : P.ε < sphericalSetSep P.xd (P.U i) := by
    have hnot := P.hxd_safe; rw [mem_dilation] at hnot; push Not at hnot
    exact lt_of_lt_of_le (hnot ⟨P.g i, mem_combinedUnsafeSet.2
      ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩⟩) (csInf_le_csInf
      ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg P.xd.2 a.2⟩
      (Set.Nonempty.image _ ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)
      (Set.image_mono fun a ha ↦ mem_combinedUnsafeSet.2 ⟨i, ha⟩))
  rw [conicParams_U_eq P i, sphericalSetSep_conicObstacle hdim P.xd (P.g i) (P.hξ i)] at hxd_gt
  split_ifs at hxd_gt with hcos
  · linarith [P.hε_pos]
  · have hcos_arc : Real.cos (Real.arccos (1 - P.ε)) = 1 - P.ε :=
      Real.cos_arccos (by linarith [P.ε_lt_one]) (by linarith [P.hε_pos])
    have harc_lt : Real.arccos (1 - P.ε) < Real.arccos ⟪(P.xd : E), (P.g i : E)⟫ - P.ξ i := by
      by_contra! hle'
      have hsub_nn : 0 ≤ Real.arccos ⟪(P.xd : E), (P.g i : E)⟫ - P.ξ i := by
        by_contra! hneg
        have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
          (Real.arccos_nonneg ⟪(P.xd : E), (P.g i : E)⟫) (P.hξ i).2.le (by linarith)
        rw [cos_arccos_inner] at hcm; exact hcos hcm
      have hcm := Real.cos_le_cos_of_nonneg_of_le_pi hsub_nn (Real.arccos_le_pi (1 - P.ε)) hle'
      rw [hcos_arc] at hcm; linarith
    have hcm := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [(P.hξ i).1, P.arccos_one_sub_ε_pos])
      (Real.arccos_le_pi ⟪(P.xd : E), (P.g i : E)⟫) (add_lt_of_lt_sub_left harc_lt)
    rw [cos_arccos_inner] at hcm; exact absurd (lt_of_le_of_lt hle1 hcm) (by linarith)

/-- Any equilibrium in `interior (pNeighborhood P.ε (P.U i))` lies in
`conicUndesiredSet P i \ {-P.xd}` and satisfies `conicControl P xStar = c • xStar` with `c < 0`. -/
theorem equilibrium_interior_pNeighborhood_spec (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) {i : ι} {xStar : sphere (0 : E) 1}
    (hxStar : xStar ∈ conicEquilibriumSet P ∩ interior (pNeighborhood P.ε (P.U i))) :
    xStar ∈ conicUndesiredSet P i \ {-P.xd} ∧
      ∃ c : ℝ, c < 0 ∧ conicControl P (xStar : E) = c • (xStar : E) := by
  obtain ⟨hx_eq, hx_int⟩ := hxStar
  obtain ⟨_, c, hc_ne, hctrl_smul⟩ := (mem_conicEquilibriumSet_iff_exists_smul hdim P).1 hx_eq
  have hIcc := (mem_pNeighborhood_conicObstacle_iff hdim xStar (P.g i) (P.hξ i).1 P.hε_pos
    (P.ξ_add_arccos_lt_pi hdim i)).1 (interior_subset hx_int)
  have hd_xd_pos := sphericalSep_pos_of_ne (ne_xd_of_mem_pNeighborhood P (interior_subset hx_int))
  have hb_nn := (P.barrier i).nonneg_of_mem_Icc hIcc
  have hΨ_pos : 0 < P.k₁ / (P.barrier i (sphericalSep (xStar : E) (P.g i : E)) +
      sphericalSep (xStar : E) (P.xd : E)) ^ 2 := div_pos P.hk₁ (by positivity)
  have hdh_nn : 0 ≤ deriv (P.barrier i) (sphericalSep (xStar : E) (P.g i : E)) := by
    by_cases heq : sphericalSep (xStar : E) (P.g i : E) = P.deltaHi i
    · rw [heq]; exact le_of_eq (P.barrier i).deriv_hi.symm
    · exact ((P.barrier i).deriv_pos _ ⟨hIcc.1, lt_of_le_of_ne hIcc.2 heq⟩).le
  have hctrl_cone : conicControl P (xStar : E) ∈ convexCone (P.xd : E) (-P.g i : E) := by
    rw [conicControl_eq_of_mem_pNeighborhood hdim P (interior_subset hx_int)]
    exact smul_mem_convexCone ⟨_, _, hb_nn, mul_nonneg hdh_nn hd_xd_pos.le, by
      simp [conicIndividualControl_eq, sub_eq_add_neg, smul_neg]⟩ hΨ_pos.le
  have hc_neg : c < 0 := by
    by_contra! hc_pos
    have hc_gt : 0 < c := lt_of_le_of_ne hc_pos hc_ne.symm
    have hx_cone : (xStar : E) ∈ convexCone (P.xd : E) (-P.g i : E) := by
      have h1 := smul_mem_convexCone hctrl_cone (inv_nonneg.2 hc_gt.le)
      rwa [hctrl_smul, smul_smul, inv_mul_cancel₀ hc_gt.ne', one_smul] at h1
    exact Set.disjoint_left.1 (disjoint_pNeighborhood_convexCone_xd_neg_g hdim P i)
      (interior_subset hx_int) hx_cone
  have hx_undes : xStar ∈ conicUndesiredSet P i := by
    refine ⟨hx_int, ?_⟩
    obtain ⟨a₁, a₂, ha1, ha2, ha_eq⟩ := mem_convexCone.1 hctrl_cone
    have hneg_cone : -conicControl P (xStar : E) ∈ convexCone (-P.xd : E) (P.g i : E) :=
      ⟨a₁, a₂, ha1, ha2, by rw [ha_eq]; simp [smul_neg]; module⟩
    have h1 := smul_mem_convexCone hneg_cone (inv_nonneg.2 (neg_nonneg.2 hc_neg.le))
    rwa [hctrl_smul, ← neg_smul, smul_smul,
      inv_mul_cancel₀ (neg_ne_zero.2 hc_neg.ne), one_smul] at h1
  have hx_ne_nxd : xStar ≠ -P.xd := by
    intro h_eq; subst h_eq
    have hIoo := (interior_pNeighborhood_conicObstacle_iff hdim P i (-P.xd)).1 hx_int
    have hdh_pos := (P.barrier i).deriv_pos _ ⟨hIoo.1.le, hIoo.2⟩
    have hproj0 := hx_eq.2
    have hsp0 : sphereProj ((-P.xd : sphere (0 : E) 1) : E) (P.xd : E) = 0 := by
      have h1 : sphereProj ((-P.xd : sphere (0 : E) 1) : E)
          ((-P.xd : sphere (0 : E) 1) : E) = 0 := sphereProj_self_of_mem (-P.xd).2
      rw [coe_neg_sphere, map_neg, neg_eq_zero] at h1; exact h1
    rw [conicControl_eq_of_mem_pNeighborhood hdim P (interior_subset hx_int),
      conicIndividualControl_eq, map_smul, map_sub, map_smul, map_smul, hsp0,
      smul_zero, zero_sub, smul_neg, neg_eq_zero, smul_eq_zero] at hproj0
    have hd_nxd_pos : 0 < sphericalSep (-P.xd : E) (P.xd : E) := by simp [sphericalSep_apply]
    rcases hproj0 with h | hproj_g
    · exact absurd h hΨ_pos.ne'
    · rw [smul_eq_zero] at hproj_g
      rcases hproj_g with h2 | hproj_g'
      · exact mul_ne_zero hdh_pos.ne' hd_nxd_pos.ne' h2
      · obtain ⟨k, hk⟩ := (sphereProj_apply_eq_zero_iff (-P.xd).2 (P.g i : E)).1 hproj_g'
        have hn := norm_eq_of_mem_sphere (P.g i)
        rw [hk, norm_smul, norm_eq_of_mem_sphere (-P.xd), mul_one, Real.norm_eq_abs] at hn
        rcases abs_eq zero_le_one |>.1 hn with rfl | rfl
        · rw [one_smul] at hk
          have : P.g i = -P.xd := Subtype.ext hk
          rw [this, sphericalSep_self (-P.xd).2] at hIoo
          have hlt1 : Real.cos (P.ξ i) < 1 := by
            simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (P.hξ i).2.le (P.hξ i).1
          simp only [conicParams_deltaLo_eq] at hIoo; linarith
        · rw [neg_one_smul, coe_neg_sphere, neg_neg] at hk
          exact g_ne_xd P i (Subtype.ext hk)
  exact ⟨⟨hx_undes, hx_ne_nxd⟩, c, hc_neg, hctrl_smul⟩

private noncomputable def conicBarrierAnalyticMap {ι : Type*} (P : ConicNavigationParams E ι)
    (i : ι) (lam : ℝ) : ℝ :=
  let θ := Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫
  let γ : E := (Real.sin ((1 - lam) * θ) / Real.sin θ) • (P.g i : E) +
    (Real.sin (lam * θ) / Real.sin θ) • (-P.xd : E)
  ⟪(P.g i : E), sphereProj γ (conicIndividualControl P i γ)⟫

private lemma conicBarrierAnalyticMap_eq_of_mem_Icc {ι : Type*} (P : ConicNavigationParams E ι)
    (i : ι) (hg_ne_nxd : P.g i ≠ -P.xd) (hg_ne_xd : P.g i ≠ P.xd) (lam : ℝ) :
    conicBarrierAnalyticMap P i lam =
      ⟪(P.g i : E), sphereProj (geodesicParam (P.g i) (-P.xd) lam : E)
        (conicIndividualControl P i (geodesicParam (P.g i) (-P.xd) lam : E))⟫ := by
  simp only [conicBarrierAnalyticMap, coe_geodesicParam_of_ne hg_ne_nxd
    (by simpa using hg_ne_xd) lam, coe_neg_sphere]

private lemma analyticAt_real_inner {f g : ℝ → E} {t : ℝ}
    (hf : AnalyticAt ℝ f t) (hg : AnalyticAt ℝ g t) :
    AnalyticAt ℝ (fun s ↦ ⟪f s, g s⟫) t :=
  AnalyticAt.comp (g := fun p : E × E ↦ ⟪p.1, p.2⟫) (f := fun s ↦ (f s, g s))
    ((innerSL ℝ).analyticAt_bilinear (f t, g t)) (hf.prod hg)

private lemma analyticOnNhd_conicBarrierAnalyticMap {ι : Type*}
    (P : ConicNavigationParams E ι) (i : ι) (a b : ℝ)
    (hIcc : ∀ lam ∈ Set.Icc a b,
      sphericalSep ((Real.sin ((1 - lam) * Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫) /
          Real.sin (Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫)) • (P.g i : E) +
        (Real.sin (lam * Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫) /
          Real.sin (Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫)) • (-P.xd : E)) (P.g i : E) ∈
        Set.Icc (P.deltaLo i) (P.deltaHi i)) :
    AnalyticOnNhd ℝ (conicBarrierAnalyticMap P i) (Set.Icc a b) := by
  intro lam hlam
  set θ := Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫
  let γ : ℝ → E := fun s ↦ (Real.sin ((1 - s) * θ) / Real.sin θ) • (P.g i : E) +
    (Real.sin (s * θ) / Real.sin θ) • (-P.xd : E)
  have hγ_an : AnalyticAt ℝ γ lam :=
    (((Real.analyticAt_sin.comp ((analyticAt_const.sub analyticAt_id).mul
      analyticAt_const)).div_const).smul analyticAt_const).add
      (((Real.analyticAt_sin.comp (analyticAt_id.mul analyticAt_const)).div_const).smul
        analyticAt_const)
  let dg : ℝ → ℝ := fun s ↦ 1 - ⟪γ s, (P.g i : E)⟫
  let dxd : ℝ → ℝ := fun s ↦ 1 - ⟪γ s, (P.xd : E)⟫
  have hdg_an : AnalyticAt ℝ dg lam :=
    analyticAt_const.sub (analyticAt_real_inner hγ_an analyticAt_const)
  have hdxd_an : AnalyticAt ℝ dxd lam :=
    analyticAt_const.sub (analyticAt_real_inner hγ_an analyticAt_const)
  have hbar_an : AnalyticAt ℝ (P.barrier i).toFun (dg lam) :=
    (P.barrier i).analyticOnNhd (dg lam) (hIcc lam hlam)
  have hctrl_an : AnalyticAt ℝ (fun s ↦ conicIndividualControl P i (γ s)) lam := by
    have hce : (fun s ↦ conicIndividualControl P i (γ s)) =
        fun s ↦ P.barrier i (dg s) • (P.xd : E) -
          (deriv (P.barrier i) (dg s) * dxd s) • (P.g i : E) := by
      ext s; exact conicIndividualControl_eq P i (γ s)
    rw [hce]
    exact ((hbar_an.comp hdg_an).smul analyticAt_const).sub
      (((hbar_an.deriv.comp hdg_an).mul hdxd_an).smul analyticAt_const)
  have hproj_an :
      AnalyticAt ℝ (fun s ↦ sphereProj (γ s) (conicIndividualControl P i (γ s))) lam := by
    have heq : (fun s ↦ sphereProj (γ s) (conicIndividualControl P i (γ s))) =
        fun s ↦ conicIndividualControl P i (γ s) -
          ⟪γ s, conicIndividualControl P i (γ s)⟫ • γ s := by ext s; rfl
    rw [heq]; exact hctrl_an.sub ((analyticAt_real_inner hγ_an hctrl_an).smul hγ_an)
  exact analyticAt_real_inner analyticAt_const hproj_an

private lemma arccos_g_neg_xd_Ioo {ι : Type*} (P : ConicNavigationParams E ι) (i : ι)
    (hg_ne_nxd : P.g i ≠ -P.xd) (hg_ne_xd : P.g i ≠ P.xd) :
    0 < Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫ ∧
      Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫ < Real.pi := by
  have hne1 : (P.g i : E) ≠ (-P.xd : E) := by
    rw [← coe_neg_sphere]; exact Subtype.coe_ne_coe.2 hg_ne_nxd
  have hne2 : (P.g i : E) ≠ -(-P.xd : E) := by rw [neg_neg]; exact Subtype.coe_ne_coe.2 hg_ne_xd
  have hn_g : ‖(P.g i : E)‖ = 1 := norm_eq_of_mem_sphere (P.g i)
  have hn_nxd : ‖(-P.xd : E)‖ = 1 := by rw [norm_neg]; exact norm_eq_of_mem_sphere P.xd
  exact ⟨Real.arccos_pos.2 ((inner_lt_one_iff_real_of_norm_eq_one hn_g hn_nxd).2 hne1),
    Real.arccos_lt_pi.2 (lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one hn_g hn_nxd)
      fun h ↦ hne2 ((inner_eq_neg_one_iff_of_norm_eq_one hn_g hn_nxd).1 h.symm))⟩

private lemma inner_geodesicParam_g_neg_xd {ι : Type*} (P : ConicNavigationParams E ι) (i : ι)
    (hg_ne_nxd : P.g i ≠ -P.xd) (hg_ne_xd : P.g i ≠ P.xd) (lam : ℝ) :
    ⟪(geodesicParam (P.g i) (-P.xd) lam : E), (P.g i : E)⟫ =
      Real.cos (lam * Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫) := by
  have hanb : P.g i ≠ -(-P.xd) := by simpa using hg_ne_xd
  obtain ⟨hθ0, hθpi⟩ := arccos_g_neg_xd_Ioo P i hg_ne_nxd hg_ne_xd
  set θ := Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcomm : ⟪((-P.xd : sphere (0 : E) 1) : E), (P.g i : E)⟫ = ⟪(P.g i : E), (-P.xd : E)⟫ := by
    rw [coe_neg_sphere, real_inner_comm]
  have hcosθ : ⟪(P.g i : E), (-P.xd : E)⟫ = Real.cos θ :=
    (cos_arccos_inner (P.g i) (-P.xd)).symm
  have harcθ : Real.arccos ⟪(P.g i : E), ((-P.xd : sphere (0 : E) 1) : E)⟫ = θ := by
    rw [coe_neg_sphere]
  rw [coe_geodesicParam_of_ne hg_ne_nxd hanb lam, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_self_eq_one_unit (P.g i), hcomm, hcosθ, harcθ,
    show (1 - lam) * θ = θ - lam * θ by ring, Real.sin_sub]
  field_simp [hsin_pos.ne']; ring

private lemma undesired_interval_spec (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*}
    (P : ConicNavigationParams E ι) (i : ι) {xStar : sphere (0 : E) 1}
    (hxStar : xStar ∈ conicUndesiredSet P i \ {-P.xd}) :
    ∃ (_ : P.g i ≠ -P.xd) (_ : P.g i ≠ P.xd),
      let θ := Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫
      let a := P.ξ i / θ
      let b := min 1 ((P.ξ i + Real.arccos (1 - P.ε)) / θ)
      0 < a ∧ a < b ∧ b ≤ 1 ∧
      (∀ lam ∈ Set.Icc a b,
        sphericalSep (geodesicParam (P.g i) (-P.xd) lam : E) (P.g i : E) ∈
          Set.Icc (P.deltaLo i) (P.deltaHi i)) ∧
      conicBarrierAnalyticMap P i a < 0 ∧
      (∀ x ∈ conicUndesiredSet P i \ {-P.xd},
        ∃ lam ∈ Set.Ioo a b, geodesicParam (P.g i) (-P.xd) lam = x) := by
  have hg_ne_xd : P.g i ≠ P.xd := g_ne_xd P i
  have hg_ne_nxd : P.g i ≠ -P.xd := by
    intro h; obtain ⟨c₁, c₂, hc1, hc2, hxc⟩ := mem_convexCone.1 hxStar.1.2
    rw [h, coe_neg_sphere] at hxc
    have hn : ‖(c₁ + c₂) • (P.xd : E)‖ = 1 := by
      have : (xStar : E) = -((c₁ + c₂) • (P.xd : E)) := by rw [hxc, add_smul]; module
      rw [← norm_neg, ← this, norm_eq_of_mem_sphere xStar]
    rw [norm_smul, norm_eq_of_mem_sphere P.xd, mul_one,
      Real.norm_of_nonneg (add_nonneg hc1 hc2)] at hn
    exact hxStar.2 (Subtype.ext (by
      rw [hxc, coe_neg_sphere, show c₁ • -(P.xd : E) + c₂ • -(P.xd : E) =
        -((c₁ + c₂) • (P.xd : E)) by module, hn, one_smul]))
  have hanb : P.g i ≠ -(-P.xd) := by simpa using hg_ne_xd
  obtain ⟨hθ0, hθpi⟩ := arccos_g_neg_xd_Ioo P i hg_ne_nxd hg_ne_xd
  set θ := Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫
  have hparam_in : ∀ x ∈ conicUndesiredSet P i \ {-P.xd},
      ∃ lam ∈ Set.Ioo (P.ξ i / θ) (min 1 ((P.ξ i + Real.arccos (1 - P.ε)) / θ)),
        geodesicParam (P.g i) (-P.xd) lam = x := by
    intro x ⟨⟨hx_int, hx_cone⟩, hx_ne_nxd⟩
    obtain ⟨lam, hlam0, hlam1, rfl⟩ := mem_geodesicSet.1
      ((mem_geodesicSet_iff_mem_convexCone hanb).2
        (convexCone_comm (-P.xd : E) (P.g i : E) ▸ hx_cone))
    have hlam_lt1 : lam < 1 := lt_of_le_of_ne hlam1 fun h1 ↦
      hx_ne_nxd (by rw [h1, geodesicParam_one]; exact Set.mem_singleton _)
    have hIoo := (interior_pNeighborhood_conicObstacle_iff hdim P i _).1 hx_int
    rw [conicParams_deltaLo_eq P i, conicParams_deltaHi_eq P i, sphericalSep_apply,
      inner_geodesicParam_g_neg_xd P i hg_ne_nxd hg_ne_xd lam] at hIoo
    have hξ_lt : P.ξ i < lam * θ := by
      by_contra! hle
      have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
        (mul_nonneg hlam0 hθ0.le) (P.hξ i).2.le hle
      linarith [hIoo.1]
    have hhi_lt : lam * θ < P.ξ i + Real.arccos (1 - P.ε) := by
      by_contra! hle
      have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
        (by linarith [(P.hξ i).1, P.arccos_one_sub_ε_pos])
        ((mul_le_of_le_one_left hθ0.le hlam1).trans hθpi.le) hle
      linarith [hIoo.2]
    exact ⟨lam, ⟨(div_lt_iff₀ hθ0).2 hξ_lt, lt_min hlam_lt1 ((lt_div_iff₀ hθ0).2 hhi_lt)⟩, rfl⟩
  obtain ⟨lamStar, hlamStar_mem, _⟩ := hparam_in xStar hxStar
  set a := P.ξ i / θ; set b := min 1 ((P.ξ i + Real.arccos (1 - P.ε)) / θ)
  have ha0 : 0 < a := div_pos (P.hξ i).1 hθ0
  have hab : a < b := hlamStar_mem.1.trans hlamStar_mem.2
  have hb1 : b ≤ 1 := min_le_left _ _
  have hIcc_sub : ∀ lam ∈ Set.Icc a b,
      sphericalSep (geodesicParam (P.g i) (-P.xd) lam : E) (P.g i : E) ∈
        Set.Icc (P.deltaLo i) (P.deltaHi i) := by
    intro lam ⟨hlama, hlamb⟩
    rw [conicParams_deltaLo_eq P i, conicParams_deltaHi_eq P i, sphericalSep_apply,
      inner_geodesicParam_g_neg_xd P i hg_ne_nxd hg_ne_xd lam]
    have h1 : P.ξ i ≤ lam * θ := (div_le_iff₀ hθ0).1 hlama
    have h2 : lam * θ ≤ P.ξ i + Real.arccos (1 - P.ε) :=
      (le_div_iff₀ hθ0).1 (hlamb.trans (min_le_right _ _))
    have h3 : lam * θ ≤ Real.pi := (mul_le_of_le_one_left hθ0.le (hlamb.trans hb1)).trans hθpi.le
    refine ⟨?_, ?_⟩
    · have hcm := Real.cos_le_cos_of_nonneg_of_le_pi (P.hξ i).1.le h3 h1; linarith
    · have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
        (by linarith [mul_nonneg (ha0.trans_le hlama).le hθ0.le])
        (P.ξ_add_arccos_lt_pi hdim i).le h2; linarith
  refine ⟨hg_ne_nxd, hg_ne_xd, ha0, hab, hb1, hIcc_sub, ?_, hparam_in⟩
  rw [conicBarrierAnalyticMap_eq_of_mem_Icc P i hg_ne_nxd hg_ne_xd a]
  set xa := geodesicParam (P.g i) (-P.xd) a
  have hsep_a : sphericalSep (xa : E) (P.g i : E) = P.deltaLo i := by
    rw [conicParams_deltaLo_eq P i, sphericalSep_apply,
      inner_geodesicParam_g_neg_xd P i hg_ne_nxd hg_ne_xd a]
    dsimp only [a]; rw [div_mul_cancel₀ _ hθ0.ne']
  have hdh_pos := (P.barrier i).deriv_pos _ ⟨le_rfl, P.deltaLo_lt_deltaHi hdim i⟩
  have hxa_ne_xd : xa ≠ P.xd := fun h ↦ by
    have hxa_U : xa ∈ P.U i := by
      rw [conicParams_U_eq P i, mem_conicObstacle]
      simp only [conicParams_deltaLo_eq P i, sphericalSep_apply] at hsep_a; linarith
    exact P.hxd_safe (mem_dilation.2 ⟨⟨xa, mem_combinedUnsafeSet.2 ⟨i, hxa_U⟩⟩,
      (sphericalSetSep_le_of_mem (mem_combinedUnsafeSet.2 ⟨i, hxa_U⟩)).trans_eq
        (by rw [← h, sphericalSep_self xa.2]) |>.trans P.hε_pos.le⟩)
  have hd_xd_pos := sphericalSep_pos_of_ne hxa_ne_xd
  have hinner_a : ⟪(P.g i : E), (xa : E)⟫ = Real.cos (P.ξ i) := by
    simp only [conicParams_deltaLo_eq P i, sphericalSep_apply] at hsep_a
    rw [real_inner_comm]; linarith
  have hproj_ne := sphereProj_ne_zero_of_inner_eq_cos (P.hξ i) hinner_a
  rw [conicIndividualControl_eq, hsep_a, conicParams_deltaLo_eq P i, (P.barrier i).map_lo]
  simp only [zero_smul, zero_sub, map_neg, map_smul, inner_neg_right, real_inner_smul_right]
  have hself : ⟪(P.g i : E), sphereProj (xa : E) (P.g i : E)⟫ =
      ‖sphereProj (xa : E) (P.g i : E)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪(P.g i : E), sphereProj (xa : E) (P.g i : E)⟫
        = ⟪(P.g i : E), sphereProj (xa : E) (sphereProj (xa : E) (P.g i : E))⟫ := by
            rw [sphereProj_sphereProj xa.2 (P.g i : E)]
      _ = ⟪sphereProj (xa : E) (P.g i : E), sphereProj (xa : E) (P.g i : E)⟫ :=
            (isSymmetric_sphereProj (xa : E) _ _).symm
  rw [hself]
  exact neg_lt_zero.2 (mul_pos (mul_pos hdh_pos hd_xd_pos)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hproj_ne)))

private lemma conicBarrierAnalyticMap_eq_zero_of_equilibrium (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (P : ConicNavigationParams E ι) (i : ι) (hg_ne_nxd : P.g i ≠ -P.xd)
    (hg_ne_xd : P.g i ≠ P.xd) {lam : ℝ}
    (hx_eq : geodesicParam (P.g i) (-P.xd) lam ∈ conicEquilibriumSet P)
    (hx_p : geodesicParam (P.g i) (-P.xd) lam ∈ pNeighborhood P.ε (P.U i))
    (hIcc : sphericalSep (geodesicParam (P.g i) (-P.xd) lam : E) (P.g i : E) ∈
      Set.Icc (P.deltaLo i) (P.deltaHi i)) :
    conicBarrierAnalyticMap P i lam = 0 := by
  rw [conicBarrierAnalyticMap_eq_of_mem_Icc P i hg_ne_nxd hg_ne_xd lam]
  have hp0 := hx_eq.2
  rw [conicControl_eq_of_mem_pNeighborhood hdim P hx_p, map_smul, smul_eq_zero] at hp0
  have hd_xd := sphericalSep_pos_of_ne (ne_xd_of_mem_pNeighborhood P hx_p)
  have hb := (P.barrier i).nonneg_of_mem_Icc hIcc
  rw [hp0.resolve_left (div_ne_zero P.hk₁.ne' (by positivity)), inner_zero_right]

private lemma exists_ball_ne_zero_conicBarrierAnalyticMap {ι : Type*}
    (P : ConicNavigationParams E ι) (i : ι) (hg_ne_nxd : P.g i ≠ -P.xd)
    (hg_ne_xd : P.g i ≠ P.xd) {a b : ℝ} (hab : a < b)
    (hIcc_sub : ∀ lam ∈ Set.Icc a b,
      sphericalSep (geodesicParam (P.g i) (-P.xd) lam : E) (P.g i : E) ∈
        Set.Icc (P.deltaLo i) (P.deltaHi i))
    (hf_neg_a : conicBarrierAnalyticMap P i a < 0) {lam : ℝ} (hlam : lam ∈ Set.Icc a b) :
    ∃ r > 0, ∀ μ ∈ Metric.ball lam r, μ ≠ lam → conicBarrierAnalyticMap P i μ ≠ 0 := by
  have hanb : P.g i ≠ -(-P.xd) := by simpa using hg_ne_xd
  have hf_an : AnalyticOnNhd ℝ (conicBarrierAnalyticMap P i) (Set.Icc a b) :=
    analyticOnNhd_conicBarrierAnalyticMap P i a b fun s hs ↦ by
      have h1 := hIcc_sub s hs; rwa [coe_geodesicParam_of_ne hg_ne_nxd hanb s] at h1
  have hf_nz : ¬ Set.EqOn (conicBarrierAnalyticMap P i) 0 (Set.Icc a b) :=
    fun h0 ↦ hf_neg_a.ne (h0 ⟨le_rfl, hab.le⟩)
  have hne := (hf_an lam hlam).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hev ↦
    hf_nz (hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc hlam
      ((hev.filter_mono nhdsWithin_le_nhds).frequently))
  rwa [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne

/-- **Fact 1** (`\label{fact:undesired}`): every equilibrium `xStar ∈ conicEquilibriumSet P` lying
in `interior (pNeighborhood P.ε (P.U i))` belongs to `conicUndesiredSet P i \ {-P.xd}` and is an
isolated point of `conicEquilibriumSet P`. -/
theorem conic_undesired_equilibrium_isolated
    (hdim : 3 ≤ Module.finrank ℝ E) {ι : Type*} (P : ConicNavigationParams E ι) {i : ι}
    {xStar : sphere (0 : E) 1}
    (hxStar : xStar ∈ conicEquilibriumSet P ∩ interior (pNeighborhood P.ε (P.U i))) :
    xStar ∈ conicUndesiredSet P i \ {-P.xd} ∧
      ∃ U : Set (sphere (0 : E) 1), IsOpen U ∧ U ∩ conicEquilibriumSet P = {xStar} := by
  obtain ⟨hx_undes_nxd, _⟩ := equilibrium_interior_pNeighborhood_spec hdim P hxStar
  refine ⟨hx_undes_nxd, ?_⟩
  obtain ⟨hg_ne_nxd, hg_ne_xd, ha0, hab, hb1, hIcc_sub, hf_neg_a, hparam_in⟩ :=
    undesired_interval_spec hdim P i hx_undes_nxd
  obtain ⟨hθ0, hθpi⟩ := arccos_g_neg_xd_Ioo P i hg_ne_nxd hg_ne_xd
  set θ := Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫
  set a := P.ξ i / θ; set b := min 1 ((P.ξ i + Real.arccos (1 - P.ε)) / θ)
  obtain ⟨lamStar, hlamStar_mem, hlamStar_eq⟩ := hparam_in xStar hx_undes_nxd
  obtain ⟨δlam, hδlam0, hδlam⟩ := exists_ball_ne_zero_conicBarrierAnalyticMap P i hg_ne_nxd hg_ne_xd
    hab hIcc_sub hf_neg_a ⟨hlamStar_mem.1.le, hlamStar_mem.2.le⟩
  let invMap : sphere (0 : E) 1 → ℝ := fun x ↦ Real.arccos ⟪(x : E), (P.g i : E)⟫ / θ
  have hinv_cont : Continuous invMap := by
    have : invMap = fun x : sphere (0 : E) 1 ↦ Real.arccos ⟪(x : E), (P.g i : E)⟫ * θ⁻¹ := by
      ext x; simp [invMap, div_eq_mul_inv]
    rw [this]; fun_prop
  have hinv_eq : ∀ lam ∈ Set.Ioo a b, invMap (geodesicParam (P.g i) (-P.xd) lam) = lam := by
    intro lam hlam; dsimp [invMap]
    rw [inner_geodesicParam_g_neg_xd P i hg_ne_nxd hg_ne_xd lam,
      Real.arccos_cos (mul_nonneg (ha0.trans hlam.1).le hθ0.le)
        ((mul_le_of_le_one_left hθ0.le (hlam.2.le.trans hb1)).trans hθpi.le),
      mul_div_cancel_right₀ _ hθ0.ne']
  refine ⟨interior (pNeighborhood P.ε (P.U i)) ∩ invMap ⁻¹' Metric.ball lamStar δlam,
    isOpen_interior.inter (Metric.isOpen_ball.preimage hinv_cont), ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hx_p_int, hx_ball⟩, hx_eq'⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨⟨hxStar.2, by
    rw [← hlamStar_eq, hinv_eq lamStar hlamStar_mem, dist_self]; exact hδlam0⟩, hxStar.1⟩⟩
  obtain ⟨lam, hlam_mem, rfl⟩ :=
    hparam_in x (equilibrium_interior_pNeighborhood_spec hdim P ⟨hx_eq', hx_p_int⟩).1
  rw [hinv_eq lam hlam_mem] at hx_ball
  have hf_zero := conicBarrierAnalyticMap_eq_zero_of_equilibrium hdim P i hg_ne_nxd hg_ne_xd
    hx_eq' (interior_subset hx_p_int) (hIcc_sub lam ⟨hlam_mem.1.le, hlam_mem.2.le⟩)
  by_cases hlam_eq : lam = lamStar
  · rw [hlam_eq, hlamStar_eq]
  · exact absurd hf_zero (@hδlam _ hx_ball hlam_eq)

/-- Finiteness of the equilibrium set `conicEquilibriumSet P` when `ι` is finite. -/
theorem finite_conicEquilibriumSet (hdim : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} [Finite ι] (P : ConicNavigationParams E ι) :
    (conicEquilibriumSet P).Finite := by
  have hsub : conicEquilibriumSet P ⊆ {P.xd, -P.xd} ∪
      ⋃ i : ι, conicEquilibriumSet P ∩ interior (pNeighborhood P.ε (P.U i)) := by
    intro x hx
    by_cases hex : ∃ i, x ∈ interior (pNeighborhood P.ε (P.U i))
    · obtain ⟨i, hi⟩ := hex; exact Or.inr (Set.mem_iUnion.2 ⟨i, hx, hi⟩)
    · push Not at hex; left
      have h_xd_proj : sphereProj (x : E) (P.xd : E) = 0 → x ∈ ({P.xd, -P.xd} : Set _) := by
        intro hp0; obtain ⟨c, hc⟩ := (sphereProj_apply_eq_zero_iff x.2 (P.xd : E)).1 hp0
        have hn := norm_eq_of_mem_sphere P.xd
        rw [hc, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs] at hn
        rcases abs_eq zero_le_one |>.1 hn with rfl | rfl
        · exact Or.inl (Subtype.ext (by simpa [eq_comm] using hc))
        · exact Or.inr (Subtype.ext (by simp [hc, coe_neg_sphere]))
      have hsc_ne : P.k₁ / (1 + sphericalSep (x : E) (P.xd : E)) ^ 2 ≠ 0 :=
        div_ne_zero P.hk₁.ne' (by have := sphericalSep_nonneg x.2 P.xd.2; positivity)
      by_cases hex_p : ∃ i, x ∈ pNeighborhood P.ε (P.U i)
      · obtain ⟨i, hi⟩ := hex_p
        have hIcc := (mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
          (P.ξ_add_arccos_lt_pi hdim i)).1 hi
        have hIoo := (interior_pNeighborhood_conicObstacle_iff hdim P i x).not.1 (hex i)
        by_cases hlo : P.deltaLo i < sphericalSep (x : E) (P.g i : E)
        · have hhi : sphericalSep (x : E) (P.g i : E) = P.deltaHi i :=
            le_antisymm hIcc.2 (not_lt.1 fun hhi ↦ hIoo ⟨hlo, hhi⟩)
          have hp0 := hx.2
          rw [conicControl_eq_of_mem_pNeighborhood hdim P hi, hhi, conicIndividualControl_eq, hhi,
            conicParams_deltaHi_eq P i, (P.barrier i).map_hi, (P.barrier i).deriv_hi, zero_mul,
            zero_smul, sub_zero, one_smul, map_smul, smul_eq_zero] at hp0
          exact h_xd_proj (hp0.resolve_left hsc_ne)
        · exfalso
          have hlo' := le_antisymm (not_lt.1 hlo) hIcc.1
          have hfr : x ∈ frontier (P.U i) := by
            rw [conicParams_U_eq P i, frontier_conicObstacle (P.g i) (P.hξ i), Set.mem_ofPred_eq]
            simp only [conicParams_deltaLo_eq P i, sphericalSep_apply] at hlo'; linarith
          exact (conicControl_frontier_obstacle hdim P hfr).2 hx.2
      · push Not at hex_p; have hp0 := hx.2
        rw [conicControl_eq_of_notMem_pNeighborhood hdim P hex_p, map_smul, smul_eq_zero] at hp0
        exact h_xd_proj (hp0.resolve_left hsc_ne)
  refine ((Set.toFinite _).union (Set.finite_iUnion fun i ↦ ?_)).subset hsub
  by_cases hempty : (conicEquilibriumSet P ∩ interior (pNeighborhood P.ε (P.U i))).Nonempty
  · obtain ⟨xStar, hxStar⟩ := hempty
    obtain ⟨hx_undes, _⟩ := conic_undesired_equilibrium_isolated hdim P hxStar
    obtain ⟨hg_ne_nxd, hg_ne_xd, _, hab, _, hIcc_sub, hf_neg_a, hparam_in⟩ :=
      undesired_interval_spec hdim P i hx_undes
    set θ := Real.arccos ⟪(P.g i : E), (-P.xd : E)⟫
    set a := P.ξ i / θ; set b := min 1 ((P.ξ i + Real.arccos (1 - P.ε)) / θ)
    have hZ_fin : {lam ∈ Set.Icc a b | conicBarrierAnalyticMap P i lam = 0}.Finite := by
      choose r hr0 hr using fun lam (hlam : lam ∈ Set.Icc a b) ↦
        exists_ball_ne_zero_conicBarrierAnalyticMap P i hg_ne_nxd hg_ne_xd hab hIcc_sub
          hf_neg_a hlam
      obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
        (fun lam : Set.Icc a b ↦ Metric.ball lam.1 (r lam.1 lam.2)) (fun _ ↦ Metric.isOpen_ball)
        (fun lam hlam ↦ Set.mem_iUnion.2 ⟨⟨lam, hlam⟩, Metric.mem_ball_self (hr0 lam hlam)⟩)
      refine (s.finite_toSet.image Subtype.val).subset fun lam ⟨hlam_Icc, hlam_z⟩ ↦ ?_
      obtain ⟨c, hcs, hlam_ball⟩ := Set.mem_iUnion₂.1 (hs hlam_Icc)
      by_cases hlamc : lam = c.1
      · exact ⟨c, hcs, hlamc.symm⟩
      · exact absurd hlam_z (hr c.1 c.2 lam hlam_ball hlamc)
    refine (hZ_fin.image (geodesicParam (P.g i) (-P.xd))).subset fun x hx ↦ ?_
    obtain ⟨lam, hlam_mem, rfl⟩ := hparam_in x (conic_undesired_equilibrium_isolated hdim P hx).1
    exact ⟨lam, ⟨⟨hlam_mem.1.le, hlam_mem.2.le⟩, conicBarrierAnalyticMap_eq_zero_of_equilibrium
      hdim P i hg_ne_nxd hg_ne_xd hx.1 (interior_subset hx.2)
      (hIcc_sub lam ⟨hlam_mem.1.le, hlam_mem.2.le⟩)⟩, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hempty; rw [hempty]; exact Set.finite_empty

end EquilibriaAndFact1

end Papers.arxiv_2509_02487
