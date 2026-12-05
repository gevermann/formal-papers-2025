module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hanks, Cristian F. Nino, Joana Bou
   Barcelo, Austin Copeland, Warren Dixon, James Fairbanks, "Heterogeneous Multi-Agent
   Multi-Target Tracking using Cellular Sheaves", arXiv:2512.24886 (v1),
   https://arxiv.org/abs/2512.24886. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2512_24886.StabilityAnalysis

/-!
# Trajectory Completeness and Drift-Modulus Recovery

This module establishes global existence, uniqueness, and drift-modulus recovery for the
closed-loop error dynamics in Section V of *Heterogeneous Multi-Agent Multi-Target Tracking using
Cellular Sheaves* (`arXiv:2512.24886v1`):

1. **Local-Lipschitz Global Completeness and Uniqueness of Closed-Loop Solutions (Theorem 1)**:
   - Radial projection onto closed balls (`radialClamp`), proved $1$-Lipschitz and continuous on
     any real inner product space (`norm_radialClamp_sub_le`, `continuous_radialClamp`).
   - Continuity and local Lipschitz regularity of `closedLoopErrorVectorField` on compact sets
     $[t_0, T] \times \overline{B}(0, R)$ derived directly from **Assumption 1** ($C^1$ drift),
     **Assumption 3** (continuous disturbances), and continuity of the target trajectory
     $\mathbf{p}$ on $[t_0, \infty)$ — with **no** artificial global Lipschitz assumption.
   - Global existence, uniqueness, interior trapping, and Eq. (24) exponential convergence of the
     complete solution to Eq. (12)–(13) on $[t_0, \infty)$
     (`theorem1_complete_solution_existence_and_convergence`) via radial clamping,
     `ODE.nonautFlow`, and contradiction trapping in $\mathrm{int}(\mathcal{D})$.

2. **Existence of a Time-Independent Drift Modulus $\rho$ (`main.tex:472–474`)**:
   - Recovery of a continuous modulus $\rho$ with $0 \le \rho(0)$ and
     $\overline{\rho} \in \mathcal{K}_\infty$ from **Assumption 1** when the target trajectory is
     bounded and the spatial Fréchet derivative of $f_q(\cdot, t)$ is locally bounded uniformly
     in $t \ge t_0$ (`exists_driftModulus_of_uniformSpatialDerivBound`), and automatically in the
     autonomous case (`exists_driftModulus_of_autonomous_and_bounded_target`).
-/

@[expose] public section

namespace Papers.arxiv_2512_24886

open Filter Finset Function Matrix Metric Set SimpleGraph Topology
open scoped BigOperators NNReal RealInnerProductSpace Sym2

universe u

/-! ### 1. Radial Clamping and Local-Lipschitz Regularity of the Closed-Loop Error Field -/

section RadialClamp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection onto the closed ball $\overline{B}(0, R)$ in a real inner product space:
leaves points with $\|x\| \le R$ fixed and projects points with $\|x\| > R$ onto the sphere of
radius $R$. -/
noncomputable def radialClamp (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

theorem radialClamp_eq_self {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) :
    radialClamp R x = x := by
  simp [radialClamp, hx]

theorem norm_radialClamp_le {R : ℝ} (hR : 0 < R) (x : E) :
    ‖radialClamp R x‖ ≤ R := by
  by_cases hx : ‖x‖ ≤ R
  · rwa [radialClamp_eq_self hx]
  · have hpos : 0 < ‖x‖ := hR.trans (not_le.mp hx)
    simp only [radialClamp, hx, ↓reduceIte]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hpos.le),
      div_mul_cancel₀ R hpos.ne']

private lemma norm_radialClamp_sub_le_of_le_gt {R : ℝ} (hR : 0 < R) {x y : E}
    (hx : ‖x‖ ≤ R) (hy : ¬‖y‖ ≤ R) :
    ‖x - (R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
  have hy_gt : R < ‖y‖ := not_le.mp hy
  have hy_pos : 0 < ‖y‖ := hR.trans hy_gt
  let z : E := (R / ‖y‖) • y
  have hyz : y - z = ((‖y‖ - R) / ‖y‖) • y := by
    dsimp [z]
    rw [sub_div, div_self hy_pos.ne', sub_smul, one_smul]
  have hinner_nonpos : ⟪x - z, y - z⟫ ≤ 0 := by
    rw [hyz, inner_smul_right, inner_sub_left]
    have hcoeff : 0 ≤ (‖y‖ - R) / ‖y‖ := div_nonneg (by linarith) hy_pos.le
    have hzy : ⟪z, y⟫ = R * ‖y‖ := by
      dsimp [z]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hy_pos.ne']
    have hxy : ⟪x, y⟫ ≤ R * ‖y‖ :=
      (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hx hy_pos.le)
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff (by linarith)
  have hsq : ‖x - z‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hdecomp : x - y = (x - z) - (y - z) := by abel
    have hexp : ‖(x - z) - (y - z)‖ ^ 2 =
        ‖x - z‖ ^ 2 - 2 * ⟪x - z, y - z⟫ + ‖y - z‖ ^ 2 := norm_sub_sq_real (x - z) (y - z)
    rw [hdecomp, hexp]
    nlinarith [sq_nonneg ‖y - z‖]
  nlinarith [norm_nonneg (x - z), norm_nonneg (x - y)]

/-- Radial projection onto $\overline{B}(0, R)$ ($R > 0$) is $1$-Lipschitz on any real inner
product space. -/
theorem norm_radialClamp_sub_le {R : ℝ} (hR : 0 < R) (x y : E) :
    ‖radialClamp R x - radialClamp R y‖ ≤ ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ R
  · by_cases hy : ‖y‖ ≤ R
    · rw [radialClamp_eq_self hx, radialClamp_eq_self hy]
    · simp only [radialClamp, hx, hy, ↓reduceIte]
      exact norm_radialClamp_sub_le_of_le_gt hR hx hy
  · by_cases hy : ‖y‖ ≤ R
    · simp only [radialClamp, hx, hy, ↓reduceIte]
      rw [norm_sub_rev, norm_sub_rev x y]
      exact norm_radialClamp_sub_le_of_le_gt hR hy hx
    · have hx_gt : R < ‖x‖ := not_le.mp hx
      have hy_gt : R < ‖y‖ := not_le.mp hy
      have hx_pos : 0 < ‖x‖ := hR.trans hx_gt
      have hy_pos : 0 < ‖y‖ := hR.trans hy_gt
      simp only [radialClamp, hx, hy, ↓reduceIte]
      let ux : E := ‖x‖⁻¹ • x
      let uy : E := ‖y‖⁻¹ • y
      have hux : ‖ux‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have huy : ‖uy‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hinner_le : ⟪ux, uy⟫ ≤ 1 := by
        calc ⟪ux, uy⟫ ≤ ‖ux‖ * ‖uy‖ := real_inner_le_norm ux uy
          _ = 1 := by rw [hux, huy, mul_one]
      have h1sub : 0 ≤ 1 - ⟪ux, uy⟫ := sub_nonneg.mpr hinner_le
      have hLHS : ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖ ^ 2 = 2 * R ^ 2 * (1 - ⟪ux, uy⟫) := by
        have h1 : (R / ‖x‖) • x = R • ux := by
          dsimp [ux]; rw [smul_smul, div_eq_mul_inv]
        have h2 : (R / ‖y‖) • y = R • uy := by
          dsimp [uy]; rw [smul_smul, div_eq_mul_inv]
        rw [h1, h2, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, mul_pow, norm_sub_sq_real,
          hux, huy]
        ring
      have hRHS : ‖x - y‖ ^ 2 = (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖) * (1 - ⟪ux, uy⟫) := by
        have hxy_inner : ⟪x, y⟫ = (‖x‖ * ‖y‖) * ⟪ux, uy⟫ := by
          dsimp [ux, uy]
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          field_simp [hx_pos.ne', hy_pos.ne']
        rw [norm_sub_sq_real, hxy_inner]
        ring
      have hR2 : R ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
      have hsq : ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [hLHS, hRHS]
        have hsq0 : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
        nlinarith
      nlinarith [norm_nonneg ((R / ‖x‖) • x - (R / ‖y‖) • y), norm_nonneg (x - y)]

theorem lipschitzWith_radialClamp {R : ℝ} (hR : 0 < R) :
    LipschitzWith 1 (radialClamp (E := E) R) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using norm_radialClamp_sub_le hR x y

theorem continuous_radialClamp {R : ℝ} (hR : 0 < R) :
    Continuous (radialClamp (E := E) R) :=
  (lipschitzWith_radialClamp hR).continuous

end RadialClamp

section LocalLipschitzCompleteness

variable {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
  (sys : MultiAgentTrackingSystem Vq Vp)
  (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
  {m : Sym2 (Vq ⊕ Vp) → ℕ}
  {res : ∀ (v : Vq ⊕ Vp) (e : Sym2 (Vq ⊕ Vp)),
    EuclideanSpace ℝ (Fin (sys.n v)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m e))}

/-- Radially clamped closed-loop error vector field
$h_R(\mathbf{e}, t) \triangleq h(\mathrm{radialClamp}_R(\mathbf{e}), t)$. -/
noncomputable def clampedClosedLoopErrorVectorField
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ R : ℝ) (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (t : ℝ) (e : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :
    C0 (agentSubsheaf (SystemCellularSheaf sys m res)) :=
  closedLoopErrorVectorField sys G hA6 k₁ p t (radialClamp R e)

private lemma continuous_ensembleAgentDrift
    (hA1 : sys.Assumption1_DriftC1) :
    Continuous (Function.uncurry fun
      (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) ↦
      ensembleAgentDrift (m := m) (res := res) sys q t) := by
  let eEquiv := (PiLp.continuousLinearEquiv 2 ℝ
    (fun i : Vq ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))).symm
  have hpi : Continuous fun pair : C0 (agentSubsheaf (SystemCellularSheaf sys m res)) × ℝ ↦
      fun i : Vq ↦ sys.f (Sum.inl i) (WithLp.ofLp pair.1 i) pair.2 := by
    refine continuous_pi fun i ↦ ?_
    have hfi : Continuous (Function.uncurry (sys.f (Sum.inl i))) := (hA1 (Sum.inl i)).continuous
    have hcoord : Continuous fun pair :
        C0 (agentSubsheaf (SystemCellularSheaf sys m res)) × ℝ ↦
        (WithLp.ofLp pair.1 i, pair.2) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst).prodMk continuous_snd
    exact hfi.comp hcoord
  exact eEquiv.continuous.comp hpi

private lemma continuous_ensembleTargetDrift
    (hA1 : sys.Assumption1_DriftC1) :
    Continuous (Function.uncurry fun
      (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) ↦
      ensembleTargetDrift (m := m) (res := res) sys p t) := by
  let eEquiv := (PiLp.continuousLinearEquiv 2 ℝ
    (fun k : Vp ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inr k))))).symm
  have hpi : Continuous fun pair : C0 (targetSubsheaf (SystemCellularSheaf sys m res)) × ℝ ↦
      fun k : Vp ↦ sys.f (Sum.inr k) (WithLp.ofLp pair.1 k) pair.2 := by
    refine continuous_pi fun k ↦ ?_
    have hfk : Continuous (Function.uncurry (sys.f (Sum.inr k))) := (hA1 (Sum.inr k)).continuous
    have hcoord : Continuous fun pair :
        C0 (targetSubsheaf (SystemCellularSheaf sys m res)) × ℝ ↦
        (WithLp.ofLp pair.1 k, pair.2) :=
      ((PiLp.continuous_apply 2 _ k).comp continuous_fst).prodMk continuous_snd
    exact hfk.comp hcoord
  exact eEquiv.continuous.comp hpi

private lemma continuous_netDisturbance {ωBar : Vq ⊕ Vp → ℝ}
    (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res)) :
    Continuous (netDisturbance (m := m) (res := res) sys G hA6) := by
  let F := SystemCellularSheaf sys m res
  let eQ := (PiLp.continuousLinearEquiv 2 ℝ
    (fun i : Vq ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))).symm
  let eP := (PiLp.continuousLinearEquiv 2 ℝ
    (fun k : Vp ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inr k))))).symm
  have hωq : Continuous (ensembleAgentDisturbance (m := m) (res := res) sys) :=
    eQ.continuous.comp (continuous_pi fun i ↦ (hA3 (Sum.inl i)).1)
  have hωp : Continuous (ensembleTargetDisturbance (m := m) (res := res) sys) :=
    eP.continuous.comp (continuous_pi fun k ↦ (hA3 (Sum.inr k)).1)
  have hH := (harmonicTargetExtensionMap G F hA6).toContinuousLinearMap.continuous
  exact (hH.comp hωp).sub hωq

/-- Under **Assumptions 1, 3, and 6** and continuity of the target trajectory $\mathbf{p}$ on
$[t_0, \infty)$, the closed-loop error vector field $h(\mathbf{e}, t)$ is jointly continuous on
$[t_0, \infty) \times C^0(G_q; \mathcal{F})$. -/
theorem continuousOn_closedLoopErrorVectorField
    (hA1 : sys.Assumption1_DriftC1)
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) {p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res))}
    (hp_cont : ContinuousOn p (Ici sys.t₀)) :
    ContinuousOn
      (Function.uncurry (closedLoopErrorVectorField sys G hA6 k₁ p))
      (Ici sys.t₀ ×ˢ univ) := by
  let F := SystemCellularSheaf sys m res
  let S : Set (ℝ × C0 (agentSubsheaf F)) := Ici sys.t₀ ×ˢ univ
  have hp_fst : ContinuousOn (fun pair : ℝ × C0 (agentSubsheaf F) ↦ p pair.1) S :=
    hp_cont.comp continuous_fst.continuousOn (fun _ hx ↦ hx.1)
  have hqStar_cont : ContinuousOn
      (fun pair : ℝ × C0 (agentSubsheaf F) ↦ harmonicTargetExtension G F hA6 (p pair.1)) S :=
    (harmonicTargetExtensionMap G F hA6).toContinuousLinearMap.continuous.comp_continuousOn hp_fst
  have hfq := continuous_ensembleAgentDrift (m := m) (res := res) sys hA1
  have hfp := continuous_ensembleTargetDrift (m := m) (res := res) sys hA1
  have hlin : ContinuousOn
      (fun pair : ℝ × C0 (agentSubsheaf F) ↦
        -(k₁ • totalAgentInteractionMap G F pair.2)) S :=
    (((totalAgentInteractionMap G F).toContinuousLinearMap.continuous.comp
      continuous_snd).const_smul k₁).neg.continuousOn
  have hfB : ContinuousOn
      (fun pair : ℝ × C0 (agentSubsheaf F) ↦
        dynamicsDiscrepancy sys G hA6 (p pair.1) pair.1) S := by
    have h1 : ContinuousOn (fun pair : ℝ × C0 (agentSubsheaf F) ↦
        harmonicTargetExtension G F hA6 (ensembleTargetDrift sys (p pair.1) pair.1)) S :=
      (harmonicTargetExtensionMap G F hA6).toContinuousLinearMap.continuous.comp_continuousOn
        (hfp.comp_continuousOn (hp_fst.prodMk continuous_fst.continuousOn))
    have h2 : ContinuousOn (fun pair : ℝ × C0 (agentSubsheaf F) ↦
        ensembleAgentDrift sys (harmonicTargetExtension G F hA6 (p pair.1)) pair.1) S :=
      hfq.comp_continuousOn (hqStar_cont.prodMk continuous_fst.continuousOn)
    exact h1.sub h2
  have hfTilde : ContinuousOn
      (fun pair : ℝ × C0 (agentSubsheaf F) ↦
        driftMismatch sys G hA6 pair.2 (p pair.1) pair.1) S := by
    have h1 : ContinuousOn (fun pair : ℝ × C0 (agentSubsheaf F) ↦
        ensembleAgentDrift sys (harmonicTargetExtension G F hA6 (p pair.1)) pair.1) S :=
      hfq.comp_continuousOn (hqStar_cont.prodMk continuous_fst.continuousOn)
    have h2 : ContinuousOn (fun pair : ℝ × C0 (agentSubsheaf F) ↦
        ensembleAgentDrift sys
          (harmonicTargetExtension G F hA6 (p pair.1) - pair.2) pair.1) S :=
      hfq.comp_continuousOn
        ((hqStar_cont.sub continuous_snd.continuousOn).prodMk continuous_fst.continuousOn)
    exact h1.sub h2
  have hΔ : ContinuousOn
      (fun pair : ℝ × C0 (agentSubsheaf F) ↦ netDisturbance sys G hA6 pair.1) S :=
    ((continuous_netDisturbance (m := m) (res := res) sys G hA3 hA6).comp
      continuous_fst).continuousOn
  exact ((hlin.add hfB).add hfTilde).add hΔ

private lemma exists_lipschitz_ensembleAgentDrift_on_ball_Icc
    (hA1 : sys.Assumption1_DriftC1) {a b M : ℝ} :
    ∃ L ≥ (0 : ℝ), ∀ τ ∈ Icc a b,
      ∀ z w : C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
        ‖z‖ ≤ M → ‖w‖ ≤ M →
        ‖ensembleAgentDrift (m := m) (res := res) sys z τ -
          ensembleAgentDrift (m := m) (res := res) sys w τ‖ ≤ L * ‖z - w‖ := by
  have hcoord : ∀ i : Vq, ∃ Li ≥ (0 : ℝ), ∀ τ ∈ Icc a b,
      ∀ zi wi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))),
        ‖zi‖ ≤ M → ‖wi‖ ≤ M →
        ‖sys.f (Sum.inl i) zi τ - sys.f (Sum.inl i) wi τ‖ ≤ Li * ‖zi - wi‖ := by
    intro i
    let fi := Function.uncurry (sys.f (Sum.inl i))
    have hfi_c1 : ContDiff ℝ 1 fi := hA1 (Sum.inl i)
    have hK_comp : IsCompact
        (closedBall (0 : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) M ×ˢ Icc a b) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have hdf_cont : Continuous (fun p ↦ ‖fderiv ℝ fi p‖) :=
      (hfi_c1.continuous_fderiv one_ne_zero).norm
    obtain ⟨Li0, hLi0⟩ := hK_comp.exists_bound_of_continuousOn hdf_cont.continuousOn
    refine ⟨max Li0 0, le_max_right _ _, fun τ hτ zi wi hzi hwi ↦ ?_⟩
    have hball_conv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) M) :=
      convex_closedBall _ _
    have hdiff : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) M,
        DifferentiableAt ℝ (fun q ↦ sys.f (Sum.inl i) q τ) x := fun x _ ↦ by
      have hpair : DifferentiableAt ℝ (fun q ↦ (q, τ)) x :=
        differentiableAt_id.prodMk (differentiableAt_const τ)
      exact (hfi_c1.differentiable one_ne_zero (x, τ)).comp x hpair
    have hbound : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) M,
        ‖fderiv ℝ (fun q ↦ sys.f (Sum.inl i) q τ) x‖ ≤ max Li0 0 := fun x hx ↦ by
      have hpair : HasFDerivAt (fun q ↦ (q, τ))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
      have hfi_d : HasFDerivAt fi (fderiv ℝ fi (x, τ)) (x, τ) :=
        (hfi_c1.differentiable one_ne_zero (x, τ)).hasFDerivAt
      have hcomp_deriv : HasFDerivAt (fi ∘ fun q ↦ (q, τ))
          ((fderiv ℝ fi (x, τ)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) ℝ)) x :=
        HasFDerivAt.comp x hfi_d hpair
      have hfn : (fi ∘ fun q ↦ (q, τ)) = fun q ↦ sys.f (Sum.inl i) q τ :=
        funext fun q ↦ Function.uncurry_apply_pair (sys.f (Sum.inl i)) q τ
      rw [hfn] at hcomp_deriv
      have hcomp : fderiv ℝ (fun q ↦ sys.f (Sum.inl i) q τ) x =
          (fderiv ℝ fi (x, τ)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) ℝ) :=
        hcomp_deriv.fderiv
      rw [hcomp]
      have hinl :
          ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simp [Prod.norm_def]
      have hle_Li0 : ‖fderiv ℝ fi (x, τ)‖ ≤ Li0 := by
        simpa [Real.norm_eq_abs, abs_norm] using hLi0 (x, τ) ⟨hx, hτ⟩
      calc ‖(fderiv ℝ fi (x, τ)).comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) ℝ)‖
          ≤ ‖fderiv ℝ fi (x, τ)‖ *
              ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) ℝ‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ fi (x, τ)‖ * 1 := mul_le_mul_of_nonneg_left hinl (norm_nonneg _)
        _ = ‖fderiv ℝ fi (x, τ)‖ := mul_one _
        _ ≤ max Li0 0 := hle_Li0.trans (le_max_left _ _)
    have hzi' : zi ∈ closedBall (0 : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) M := by
      simpa [mem_closedBall, dist_zero_right] using hzi
    have hwi' : wi ∈ closedBall (0 : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) M := by
      simpa [mem_closedBall, dist_zero_right] using hwi
    exact hball_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hwi' hzi'
  choose Li hLi_nn hLi_lip using hcoord
  let L : ℝ := ∑ i : Vq, Li i
  have hL_nn : 0 ≤ L := sum_nonneg fun i _ ↦ hLi_nn i
  refine ⟨L, hL_nn, fun τ hτ z w hz hw ↦ ?_⟩
  have hsq : ‖ensembleAgentDrift (m := m) (res := res) sys z τ -
      ensembleAgentDrift (m := m) (res := res) sys w τ‖ ^ 2 ≤ (L * ‖z - w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hzi : ‖WithLp.ofLp z i‖ ≤ M := (PiLp.norm_apply_le z i).trans hz
    have hwi : ‖WithLp.ofLp w i‖ ≤ M := (PiLp.norm_apply_le w i).trans hw
    have hle_i : ‖sys.f (Sum.inl i) (WithLp.ofLp z i) τ -
        sys.f (Sum.inl i) (WithLp.ofLp w i) τ‖ ≤ L * ‖WithLp.ofLp (z - w) i‖ := by
      have h1 := hLi_lip i τ hτ (WithLp.ofLp z i) (WithLp.ofLp w i) hzi hwi
      have hLi_le : Li i ≤ L := single_le_sum (fun j _ ↦ hLi_nn j) (mem_univ i)
      exact h1.trans (mul_le_mul_of_nonneg_right hLi_le (norm_nonneg _))
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle_i 2
  nlinarith [norm_nonneg (ensembleAgentDrift (m := m) (res := res) sys z τ -
    ensembleAgentDrift (m := m) (res := res) sys w τ), mul_nonneg hL_nn (norm_nonneg (z - w))]

/-- On any compact interval $[t_0, T]$, the radially clamped closed-loop error vector field
`clampedClosedLoopErrorVectorField` is jointly continuous on $[t_0, T] \times C^0(G_q; \mathcal{F})$
and globally Lipschitz in $\mathbf{e}$ uniformly for $t \in [t_0, T]$, assuming only
**Assumptions 1, 3, 6** and continuity of $\mathbf{p}$ on $[t_0, \infty)$. -/
theorem continuousOn_and_lipschitz_clampedClosedLoopErrorVectorField
    (hA1 : sys.Assumption1_DriftC1)
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) {R T : ℝ} (hR : 0 < R)
    {p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res))}
    (hp_cont : ContinuousOn p (Ici sys.t₀)) :
    ContinuousOn
      (Function.uncurry (clampedClosedLoopErrorVectorField sys G hA6 k₁ R p))
      (Icc sys.t₀ T ×ˢ univ) ∧
    ∃ K ≥ (0 : ℝ), ∀ τ ∈ Icc sys.t₀ T,
      ∀ x y : C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
        ‖clampedClosedLoopErrorVectorField sys G hA6 k₁ R p τ x -
          clampedClosedLoopErrorVectorField sys G hA6 k₁ R p τ y‖ ≤ K * ‖x - y‖ := by
  let F := SystemCellularSheaf sys m res
  have hcont_unclamped :=
    continuousOn_closedLoopErrorVectorField (m := m) (res := res) sys G hA1 hA3 hA6 k₁ hp_cont
  have hcont_clamp : ContinuousOn
      (Function.uncurry (clampedClosedLoopErrorVectorField sys G hA6 k₁ R p))
      (Icc sys.t₀ T ×ˢ univ) := by
    have hmap : ContinuousOn
        (fun pair : ℝ × C0 (agentSubsheaf F) ↦ (pair.1, radialClamp R pair.2))
        (Icc sys.t₀ T ×ˢ univ) :=
      continuous_fst.continuousOn.prodMk
        ((continuous_radialClamp hR).comp continuous_snd).continuousOn
    have hcomp := hcont_unclamped.comp hmap fun pair hpair ↦ ⟨hpair.1.1, trivial⟩
    have hfun : Function.uncurry (clampedClosedLoopErrorVectorField sys G hA6 k₁ R p) =
        Function.uncurry (closedLoopErrorVectorField sys G hA6 k₁ p) ∘
          (fun pair : ℝ × C0 (agentSubsheaf F) ↦ (pair.1, radialClamp R pair.2)) := by
      funext ⟨τ, x⟩
      rfl
    rw [hfun]
    exact hcomp
  refine ⟨hcont_clamp, ?_⟩
  have hqStar_cont : ContinuousOn (fun τ ↦ harmonicTargetExtension G F hA6 (p τ)) (Icc sys.t₀ T) :=
    (harmonicTargetExtensionMap G F hA6).toContinuousLinearMap.continuous.comp_continuousOn
      (hp_cont.mono Icc_subset_Ici_self)
  obtain ⟨Mq0, hMq0⟩ := isCompact_Icc.exists_bound_of_continuousOn hqStar_cont
  let Mq : ℝ := max Mq0 0
  have hMq_nn : 0 ≤ Mq := le_max_right _ _
  obtain ⟨L, hL_nn, hL_lip⟩ :=
    exists_lipschitz_ensembleAgentDrift_on_ball_Icc (m := m) (res := res) sys hA1
      (a := sys.t₀) (b := T) (M := Mq + R)
  let Hnorm : ℝ := ‖(totalAgentInteractionMap G F).toContinuousLinearMap‖
  refine ⟨|k₁| * Hnorm + L, by positivity, fun τ hτ x y ↦ ?_⟩
  let rx := radialClamp R x
  let ry := radialClamp R y
  let qStar := harmonicTargetExtension G F hA6 (p τ)
  have hdiff_eq :
      clampedClosedLoopErrorVectorField sys G hA6 k₁ R p τ x -
        clampedClosedLoopErrorVectorField sys G hA6 k₁ R p τ y =
      -(k₁ • totalAgentInteractionMap G F (rx - ry)) -
        (ensembleAgentDrift sys (qStar - rx) τ - ensembleAgentDrift sys (qStar - ry) τ) := by
    dsimp [clampedClosedLoopErrorVectorField, rx, ry, qStar]
    rw [closedLoopErrorVectorField_def, closedLoopErrorVectorField_def,
      driftMismatch_def, driftMismatch_def, map_sub, smul_sub]
    abel
  have h1 : ‖-(k₁ • totalAgentInteractionMap G F (rx - ry))‖ ≤ |k₁| * Hnorm * ‖x - y‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    calc |k₁| * ‖totalAgentInteractionMap G F (rx - ry)‖
        ≤ |k₁| * (Hnorm * ‖rx - ry‖) :=
          mul_le_mul_of_nonneg_left
            ((totalAgentInteractionMap G F).toContinuousLinearMap.le_opNorm _) (abs_nonneg k₁)
      _ ≤ |k₁| * (Hnorm * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_radialClamp_sub_le hR x y) (norm_nonneg _))
            (abs_nonneg k₁)
      _ = |k₁| * Hnorm * ‖x - y‖ := by ring
  have hqStar_le : ‖qStar‖ ≤ Mq := (hMq0 τ hτ).trans (le_max_left _ _)
  have hzx : ‖qStar - rx‖ ≤ Mq + R :=
    (norm_sub_le _ _).trans (add_le_add hqStar_le (norm_radialClamp_le hR x))
  have hzy : ‖qStar - ry‖ ≤ Mq + R :=
    (norm_sub_le _ _).trans (add_le_add hqStar_le (norm_radialClamp_le hR y))
  have h2 : ‖ensembleAgentDrift sys (qStar - rx) τ - ensembleAgentDrift sys (qStar - ry) τ‖ ≤
      L * ‖x - y‖ := by
    have hlip := hL_lip τ hτ (qStar - rx) (qStar - ry) hzx hzy
    have hsub : (qStar - rx) - (qStar - ry) = -(rx - ry) := by abel
    rw [hsub, norm_neg] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (norm_radialClamp_sub_le hR x y) hL_nn)
  rw [hdiff_eq]
  calc ‖-(k₁ • totalAgentInteractionMap G F (rx - ry)) -
          (ensembleAgentDrift sys (qStar - rx) τ - ensembleAgentDrift sys (qStar - ry) τ)‖
      ≤ ‖-(k₁ • totalAgentInteractionMap G F (rx - ry))‖ +
          ‖ensembleAgentDrift sys (qStar - rx) τ - ensembleAgentDrift sys (qStar - ry) τ‖ :=
        norm_sub_le _ _
    _ ≤ |k₁| * Hnorm * ‖x - y‖ + L * ‖x - y‖ := add_le_add h1 h2
    _ = (|k₁| * Hnorm + L) * ‖x - y‖ := by ring

private lemma clamped_flow_interior_trapping [Nonempty Vq]
    (hA1 : sys.Assumption1_DriftC1)
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {fBar : ℝ} (hA7 : Assumption7_BoundedDifference sys G hA6 fBar)
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {k₁ lamV T : ℝ} (hk₁ : 0 < k₁) (hlamV : 0 < lamV)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    (hgain : SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    (hT : sys.t₀ ≤ T)
    {p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res))}
    (hp_cont : ContinuousOn p (Ici sys.t₀))
    (hmod : ∀ τ ≥ sys.t₀, ∀ x : C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
      ‖driftMismatch sys G hA6 x (p τ) τ‖ ≤ ρ ‖x‖ * ‖x‖)
    {e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    (he₀ : e₀ ∈ initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV) :
    let χ := chiRadius (m := m) (res := res) sys G ρ k₁ lamV
    let R := χ + 1
    let Hr := clampedClosedLoopErrorVectorField sys G hA6 k₁ R p
    let γ := ODE.nonautFlow Hr sys.t₀ (T + 1) sys.t₀ e₀
    ∀ t ∈ Icc sys.t₀ T, ‖γ t‖ < χ := by
  intro χ R Hr γ
  let F := SystemCellularSheaf sys m res
  have hμ_pos := muConst_pos (m := m) (res := res) sys G hA3 hA7.1 hk₁ hlam
  have hrU_pos : 0 < ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV :=
    Real.sqrt_pos.mpr (div_pos hμ_pos hlamV)
  have h2lt : 2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV < χ :=
    two_mul_ultimateRadius_lt_chiRadius (m := m) (res := res) sys G hρBar hgain
  have hχ_pos : 0 < χ := by linarith
  have hR_pos : 0 < R := by linarith
  have hy : 0 ≤ kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0 := by
    have hrU_nn : 0 ≤ 2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV := by
      positivity
    have hρ_sub : rhoBar ρ (2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) <
        kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0 := by
      rw [SufficientGainCondition_def] at hgain
      rw [rhoBar_def]
      linarith
    exact le_trans (hρBar.isClassK.nonneg hrU_nn) hρ_sub.le
  obtain ⟨hHr_cont, K, _, hHr_lip⟩ :=
    continuousOn_and_lipschitz_clampedClosedLoopErrorVectorField (m := m) (res := res) sys G
      hA1 hA3 hA6 k₁ (R := R) (T := T + 1) hR_pos hp_cont
  have ht₀_mem : sys.t₀ ∈ Icc sys.t₀ (T + 1) := ⟨le_rfl, by linarith⟩
  have hγ_cont : ContinuousOn γ (Icc sys.t₀ (T + 1)) :=
    ODE.continuousOn_nonautFlow ht₀_mem hHr_cont hHr_lip e₀
  have hγ_init : γ sys.t₀ = e₀ := ODE.nonautFlow_init Hr ht₀_mem e₀
  intro t ht
  by_contra hnot
  have hge_t : χ ≤ ‖γ t‖ := not_lt.mp hnot
  let Bset : Set ℝ := {s ∈ Icc sys.t₀ t | χ ≤ ‖γ s‖}
  have hsub_t : Icc sys.t₀ t ⊆ Icc sys.t₀ (T + 1) := fun s hs ↦ ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hg_cont : ContinuousOn (fun s ↦ ‖γ s‖) (Icc sys.t₀ t) := (hγ_cont.mono hsub_t).norm
  have hB_closed : IsClosed Bset :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf Bset
  have htstar_mem : tstar ∈ Bset :=
    hB_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hge_t⟩ ⟨sys.t₀, fun _ hs ↦ hs.1.1⟩
  have hlt_before : ∀ u ∈ Ico sys.t₀ tstar, ‖γ u‖ < χ := fun u hu ↦ by
    by_contra hge
    exact (not_le_of_gt hu.2)
      (csInf_le ⟨sys.t₀, fun _ h ↦ h.1.1⟩
        ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
  have hγ_deriv_unclamped : ∀ s ∈ Ico sys.t₀ tstar,
      HasDerivWithinAt γ (closedLoopErrorVectorField sys G hA6 k₁ p s (γ s)) (Ici s) s := by
    intro s hs
    have hs_mem : s ∈ Icc sys.t₀ (T + 1) := hsub_t ⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩
    have hs_lt : s < T + 1 := by linarith [hs.2, htstar_mem.1.2, ht.2]
    have hd_Icc : HasDerivWithinAt γ (Hr s (γ s)) (Icc sys.t₀ (T + 1)) s :=
      ODE.hasDerivWithinAt_nonautFlow ht₀_mem hHr_cont hHr_lip e₀ hs_mem
    have hclamp : Hr s (γ s) = closedLoopErrorVectorField sys G hA6 k₁ p s (γ s) := by
      dsimp [Hr, clampedClosedLoopErrorVectorField]
      rw [radialClamp_eq_self (by linarith [hlt_before s hs])]
    rw [hclamp] at hd_Icc
    have hnhds : Icc sys.t₀ (T + 1) ∈ 𝓝[Ici s] s :=
      Filter.mem_of_superset (Ico_mem_nhdsGE hs_lt) fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩
    exact hd_Icc.mono_of_mem_nhdsWithin hnhds
  let μ := muConst (m := m) (res := res) sys G ωBar fBar k₁
  let V : ℝ → ℝ := fun τ ↦ lyapunovV (γ τ)
  let V' : ℝ → ℝ := fun τ ↦
    -k₁ * ⟪γ τ, totalAgentInteractionMap G F (γ τ)⟫ +
      ⟪γ τ, dynamicsDiscrepancy sys G hA6 (p τ) τ⟫ +
      ⟪γ τ, driftMismatch sys G hA6 (γ τ) (p τ) τ⟫ +
      ⟪γ τ, netDisturbance sys G hA6 τ⟫
  have hsub_tstar : Icc sys.t₀ tstar ⊆ Icc sys.t₀ (T + 1) :=
    fun s hs ↦ hsub_t ⟨hs.1, hs.2.trans htstar_mem.1.2⟩
  have hV_cont : ContinuousOn V (Icc sys.t₀ tstar) :=
    continuousOn_const.mul ((hγ_cont.mono hsub_tstar).norm.pow 2)
  have hV_deriv : ∀ τ ∈ Ico sys.t₀ tstar, HasDerivWithinAt V (V' τ) (Ici τ) τ := fun τ hτ ↦
    hasDerivWithinAt_lyapunovV sys G hA6 k₁ p (hγ_deriv_unclamped τ hτ)
  have hV_le : ∀ τ ∈ Ico sys.t₀ tstar, V' τ ≤ -(2 * lamV) * V τ + μ := fun τ hτ ↦ by
    have h1 := lyapunovDeriv_le_vDot1 sys G hA6 hA3 hA7 ρ hk₁ hlam p hτ.1 (γ τ)
      (hmod τ hτ.1 (γ τ))
    have h2 := lyapunovDeriv_le_vDot2 sys G ωBar ρ fBar hk₁ hlam (γ τ)
    have hD : γ τ ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV := (hlt_before τ hτ).le
    have h3 := lyapunovDeriv_le_vDot5 sys G ωBar hρBar fBar k₁ lamV hy hD
    dsimp only [V', V]
    linarith
  have h2lamV : 0 < 2 * lamV := by positivity
  have hW_le : ∀ τ ∈ Ico sys.t₀ tstar, V' τ ≤ -(2 * lamV) * (V τ - μ / (2 * lamV)) := fun τ hτ ↦ by
    have hc : -(2 * lamV) * (V τ - μ / (2 * lamV)) = -(2 * lamV) * V τ + μ := by
      field_simp [h2lamV.ne']
      ring
    linarith [hV_le τ hτ]
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (hV_cont.sub continuousOn_const)
    (fun τ hτ ↦ (hV_deriv τ hτ).sub_const (μ / (2 * lamV)))
    hW_le ⟨htstar_mem.1.1, le_rfl⟩
  dsimp only [Pi.sub_apply, V] at hgr
  rw [hγ_init] at hgr
  have hV_bound : lyapunovV (γ tstar) ≤
      Real.exp (-2 * lamV * (tstar - sys.t₀)) * lyapunovV e₀ +
        (μ / (2 * lamV)) * (1 - Real.exp (-2 * lamV * (tstar - sys.t₀))) := by
    have hexp : Real.exp (-(2 * lamV * (tstar - sys.t₀))) =
        Real.exp (-2 * lamV * (tstar - sys.t₀)) := by ring_nf
    rw [hexp] at hgr
    linarith
  have hnorm_sq : ‖γ tstar‖ ^ 2 ≤
      Real.exp (-2 * lamV * (tstar - sys.t₀)) * ‖e₀‖ ^ 2 +
        (μ / lamV) * (1 - Real.exp (-2 * lamV * (tstar - sys.t₀))) := by
    have hmul := mul_le_mul_of_nonneg_left hV_bound zero_le_two
    rw [lyapunovV_def, lyapunovV_def] at hmul
    have halg :
        2 * (Real.exp (-2 * lamV * (tstar - sys.t₀)) * (1 / 2 * ‖e₀‖ ^ 2) +
          μ / (2 * lamV) * (1 - Real.exp (-2 * lamV * (tstar - sys.t₀)))) =
        Real.exp (-2 * lamV * (tstar - sys.t₀)) * ‖e₀‖ ^ 2 +
          (μ / lamV) * (1 - Real.exp (-2 * lamV * (tstar - sys.t₀))) := by
      field_simp [hlamV.ne']
    linarith
  have hnorm_le : ‖γ tstar‖ ≤ Real.sqrt (Real.exp (-2 * lamV * (tstar - sys.t₀)) * ‖e₀‖ ^ 2 +
      (μ / lamV) * (1 - Real.exp (-2 * lamV * (tstar - sys.t₀)))) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hnorm_sq
  have hstrict := exp_tracking_bound_lt_chiRadius sys G hA3 hA7.1 hk₁ hlamV hlam hρBar hgain he₀
    htstar_mem.1.1
  linarith [htstar_mem.2]

/-- A continuous curve on `[a, b]` whose right-hand derivative equals a continuous function `v`
on `[a, b)` is differentiable within `[a, b]` with derivative `v` at every point of `[a, b]`. -/
private lemma hasDerivWithinAt_Icc_of_right_continuousOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {f v : ℝ → E}
    (hf_cont : ContinuousOn f (Icc a b))
    (hv_cont : ContinuousOn v (Icc a b))
    (hf_deriv : ∀ τ ∈ Ico a b, HasDerivWithinAt f (v τ) (Ici τ) τ) :
    ∀ s ∈ Icc a b, HasDerivWithinAt f (v s) (Icc a b) s := by
  have hftc : ∀ u ∈ Icc a b, f u - f a = ∫ τ in a..u, v τ := by
    intro u hu
    have hv_u : ContinuousOn v (Icc a u) := hv_cont.mono fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hu.2⟩
    have hint : IntervalIntegrable v MeasureTheory.volume a u :=
      hv_u.intervalIntegrable_of_Icc hu.1
    have hcont_I : ContinuousOn (fun τ ↦ ∫ r in a..τ, v r) (Icc a u) := fun τ hτ ↦
      (intervalIntegral.continuousOn_primitive_interval' hint
        (by rw [uIcc_of_le hu.1]; exact left_mem_Icc.mpr hu.1) τ
        (by rw [uIcc_of_le hu.1]; exact hτ)).mono (by rw [uIcc_of_le hu.1])
    let g : ℝ → E := fun τ ↦ f τ - f a - ∫ r in a..τ, v r
    have hf_u : ContinuousOn f (Icc a u) := hf_cont.mono fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hu.2⟩
    have hg_cont : ContinuousOn g (Icc a u) := (hf_u.sub continuousOn_const).sub hcont_I
    have hg_deriv : ∀ τ ∈ Ico a u, HasDerivWithinAt g 0 (Ici τ) τ := fun τ hτ ↦ by
      have hsub : uIcc a τ ⊆ uIcc a u :=
        uIcc_subset_uIcc_left (by rw [uIcc_of_le hu.1]; exact Ico_subset_Icc_self hτ)
      have hnhds_τ : Icc a u ∈ 𝓝[Ici τ] τ :=
        Filter.mem_of_superset (Ico_mem_nhdsGE hτ.2) fun r hr ↦ ⟨hτ.1.trans hr.1, hr.2.le⟩
      have hI_deriv : HasDerivWithinAt (fun r ↦ ∫ x in a..r, v x) (v τ) (Ici τ) τ := by
        have : Fact (τ ∈ Icc a u) := ⟨Ico_subset_Icc_self hτ⟩
        have hIcc_d : HasDerivWithinAt (fun r ↦ ∫ x in a..r, v x) (v τ) (Icc a u) τ :=
          intervalIntegral.integral_hasDerivWithinAt_right
            (hint.mono_set hsub)
            (hv_u.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ)
            (hv_u τ (Ico_subset_Icc_self hτ))
        exact hIcc_d.mono_of_mem_nhdsWithin hnhds_τ
      have hfd := hf_deriv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hu.2⟩
      have hsub_d : HasDerivWithinAt g (v τ - v τ) (Ici τ) τ :=
        (hfd.sub_const (f a)).sub hI_deriv
      rwa [sub_self] at hsub_d
    have hgn_cont : ContinuousOn (fun τ ↦ ‖g τ‖ ^ 2) (Icc a u) := hg_cont.norm.pow 2
    have hgn_deriv : ∀ τ ∈ Ico a u,
        HasDerivWithinAt (fun r ↦ ‖g r‖ ^ 2) 0 (Ici τ) τ := fun τ hτ ↦ by
      simpa using ODE.hasDerivWithinAt_norm_sq (hg_deriv τ hτ)
    have hgn_le : ‖g u‖ ^ 2 ≤ ‖g a‖ ^ 2 * Real.exp (-(0 * (u - a))) :=
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hgn_cont hgn_deriv
        (fun _ _ ↦ by simp) ⟨hu.1, le_rfl⟩
    have hg0 : g a = 0 := by simp [g]
    rw [hg0, norm_zero] at hgn_le
    have hg_norm0 : ‖g u‖ = 0 := by nlinarith [norm_nonneg (g u)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hg_norm0)
  intro s hs
  have hint_all : IntervalIntegrable v MeasureTheory.volume a b :=
    hv_cont.intervalIntegrable_of_Icc hab
  have hd_int : HasDerivWithinAt (fun u ↦ f a + ∫ τ in a..u, v τ) (v s) (Icc a b) s := by
    have : Fact (s ∈ Icc a b) := ⟨hs⟩
    have h1 : HasDerivWithinAt (fun u ↦ ∫ τ in a..u, v τ) (v s) (Icc a b) s :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hint_all.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hs)))
        (hv_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
        (hv_cont s hs)
    simpa using h1.const_add (f a)
  refine hd_int.congr (fun u hu ↦ ?_) ?_
  · rw [← hftc u hu]
    abel
  · rw [← hftc s hs]
    abel

private lemma closedLoopIVP_eq_clampedFlow [Nonempty Vq]
    (hA1 : sys.Assumption1_DriftC1)
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {fBar : ℝ} (hA7 : Assumption7_BoundedDifference sys G hA6 fBar)
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {k₁ lamV T : ℝ} (hk₁ : 0 < k₁) (hlamV : 0 < lamV)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    (hgain : SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    (hT : sys.t₀ ≤ T)
    {p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res))}
    (hp_cont : ContinuousOn p (Ici sys.t₀))
    (hmod : ∀ τ ≥ sys.t₀, ∀ x : C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
      ‖driftMismatch sys G hA6 x (p τ) τ‖ ≤ ρ ‖x‖ * ‖x‖)
    {e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    (he₀ : e₀ ∈ initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    {e' : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    (he' : SatisfiesClosedLoopIVP sys G hA6 k₁ p e₀ e')
    {t : ℝ} (ht : t ∈ Icc sys.t₀ T) :
    let χ := chiRadius (m := m) (res := res) sys G ρ k₁ lamV
    let Hr := clampedClosedLoopErrorVectorField sys G hA6 k₁ (χ + 1) p
    e' t = ODE.nonautFlow Hr sys.t₀ (T + 1) sys.t₀ e₀ t := by
  intro χ Hr
  have hμ_pos := muConst_pos (m := m) (res := res) sys G hA3 hA7.1 hk₁ hlam
  have hrU_pos : 0 < ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV :=
    Real.sqrt_pos.mpr (div_pos hμ_pos hlamV)
  have h2lt : 2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV < χ :=
    two_mul_ultimateRadius_lt_chiRadius (m := m) (res := res) sys G hρBar hgain
  have hR_pos : 0 < χ + 1 := by linarith
  have htrap' : ∀ s ∈ Icc sys.t₀ (T + 1), ‖e' s‖ < χ := fun s hs ↦ by
    have hivp_s : SatisfiesClosedLoopIVPOn sys G hA6 k₁ p e₀ (T + 2) e' :=
      ⟨he'.1.mono Ico_subset_Ici_self, he'.2.1, fun τ hτ ↦ he'.2.2 τ hτ.1⟩
    exact (maximal_interval_interior_trapping_and_bound sys G hA6 hA3 hA7 hρBar hk₁ hlamV hlam
      hgain p he₀ hivp_s (fun τ hτ ↦ hmod τ hτ.1 (e' τ)) s ⟨hs.1, by linarith [hs.2]⟩).1
  obtain ⟨hHr_cont, _, _, hHr_lip⟩ :=
    continuousOn_and_lipschitz_clampedClosedLoopErrorVectorField (m := m) (res := res) sys G
      hA1 hA3 hA6 k₁ (R := χ + 1) (T := T + 1) hR_pos hp_cont
  have hd_cont : ContinuousOn (fun τ ↦ closedLoopErrorVectorField sys G hA6 k₁ p τ (e' τ))
      (Icc sys.t₀ (T + 1)) := by
    have hcont_unclamped :=
      continuousOn_closedLoopErrorVectorField (m := m) (res := res) sys G hA1 hA3 hA6 k₁ hp_cont
    have hcomp : ContinuousOn
        (Function.uncurry (closedLoopErrorVectorField sys G hA6 k₁ p) ∘ fun τ ↦ (τ, e' τ))
        (Icc sys.t₀ (T + 1)) :=
      hcont_unclamped.comp
        (continuousOn_id.prodMk (he'.1.mono Icc_subset_Ici_self))
        fun τ hτ ↦ ⟨hτ.1, trivial⟩
    exact hcomp.congr fun τ _ ↦
      Function.uncurry_apply_pair (closedLoopErrorVectorField sys G hA6 k₁ p) τ (e' τ)
  have hderiv_unclamped : ∀ s ∈ Icc sys.t₀ (T + 1),
      HasDerivWithinAt e' (closedLoopErrorVectorField sys G hA6 k₁ p s (e' s))
        (Icc sys.t₀ (T + 1)) s :=
    hasDerivWithinAt_Icc_of_right_continuousOn (by linarith)
      (he'.1.mono Icc_subset_Ici_self) hd_cont (fun τ hτ ↦ he'.2.2 τ hτ.1)
  have hderiv_Icc : ∀ s ∈ Icc sys.t₀ (T + 1),
      HasDerivWithinAt e' (Hr s (e' s)) (Icc sys.t₀ (T + 1)) s := by
    intro s hs
    have hclamp : Hr s (e' s) = closedLoopErrorVectorField sys G hA6 k₁ p s (e' s) := by
      dsimp [Hr, clampedClosedLoopErrorVectorField]
      rw [radialClamp_eq_self (by linarith [htrap' s hs])]
    rw [hclamp]
    exact hderiv_unclamped s hs
  exact ODE.eq_nonautFlow_of_hasDerivWithinAt (a := sys.t₀) (b := T + 1)
    ⟨le_rfl, by linarith⟩ hHr_cont hHr_lip (he'.1.mono Icc_subset_Ici_self)
    he'.2.1 hderiv_Icc ⟨ht.1, by linarith [ht.2]⟩

/-- **Theorem 1 (Local-Lipschitz Global Completeness, Uniqueness, and Exponential Convergence)**:
Under **Assumptions 1, 3, 6, 7**, continuity of the target trajectory $\mathbf{p}$ on
$[t_0, \infty)$, a drift-mismatch modulus $\rho$ with $\overline{\rho} \in \mathcal{K}_\infty$,
and the sufficient gain condition
$k_{\min} > \rho\bigl(2\sqrt{\mu/\lambda_V}\bigr) + \lambda_V$, for every initial error
$\mathbf{e}_0 \in \mathcal{S}$ there exists a **unique** complete global solution
$\mathbf{e} : [t_0, \infty) \to C^0(G_q; \mathcal{F})$ of the closed-loop error IVP Eq. (12)–(13)
(without assuming any global Lipschitz condition on $f_q$). Moreover, $\mathbf{e}(t)$ stays
strictly inside $\mathcal{D}$ ($\|\mathbf{e}(t)\| < \chi$) and satisfies the exponential decay
estimate Eq. (24) for all $t \ge t_0$. -/
theorem theorem1_complete_solution_existence_and_convergence [Nonempty Vq]
    [Nontrivial (C0 (agentSubsheaf (SystemCellularSheaf sys m res)))]
    (hA1 : sys.Assumption1_DriftC1)
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {fBar : ℝ} (hA7 : Assumption7_BoundedDifference sys G hA6 fBar)
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {k₁ lamV : ℝ} (hk₁ : 0 < k₁) (hlamV : 0 < lamV)
    (hgain : SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    {p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res))}
    (hp_cont : ContinuousOn p (Ici sys.t₀))
    (hmod : ∀ τ ≥ sys.t₀, ∀ x : C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
      ‖driftMismatch sys G hA6 x (p τ) τ‖ ≤ ρ ‖x‖ * ‖x‖)
    {e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    (he₀ : e₀ ∈ initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV) :
    let μ := muConst (m := m) (res := res) sys G ωBar fBar k₁
    ∃ e : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
      SatisfiesClosedLoopIVP sys G hA6 k₁ p e₀ e ∧
      (∀ e' : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
        SatisfiesClosedLoopIVP sys G hA6 k₁ p e₀ e' → ∀ t ≥ sys.t₀, e' t = e t) ∧
      ∀ t ≥ sys.t₀,
        ‖e t‖ < chiRadius (m := m) (res := res) sys G ρ k₁ lamV ∧
        e t ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV ∧
        ‖e t‖ ≤ Real.sqrt (Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
          (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀)))) := by
  intro μ
  let F := SystemCellularSheaf sys m res
  have hlam : 0 < lambdaMinH G F := lambdaMinH_pos G F hA6
  have hμ_pos := muConst_pos (m := m) (res := res) sys G hA3 hA7.1 hk₁ hlam
  have hrU_pos : 0 < ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV :=
    Real.sqrt_pos.mpr (div_pos hμ_pos hlamV)
  have h2lt : 2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV <
      chiRadius (m := m) (res := res) sys G ρ k₁ lamV :=
    two_mul_ultimateRadius_lt_chiRadius (m := m) (res := res) sys G hρBar hgain
  let χ := chiRadius (m := m) (res := res) sys G ρ k₁ lamV
  have hχ_pos : 0 < χ := by linarith
  let R := χ + 1
  have hR_pos : 0 < R := by linarith
  let Hr := clampedClosedLoopErrorVectorField sys G hA6 k₁ R p
  let γ : ℝ → ℝ → C0 (agentSubsheaf F) :=
    fun T ↦ ODE.nonautFlow Hr sys.t₀ (T + 1) sys.t₀ e₀
  have hagree : ∀ T₁ T₂ : ℝ, sys.t₀ ≤ T₁ → T₁ ≤ T₂ →
      ∀ t ∈ Icc sys.t₀ (T₁ + 1), γ T₂ t = γ T₁ t := by
    intro T₁ T₂ hT₁ h12 t ht
    obtain ⟨hHr_cont1, K1, _, hHr_lip1⟩ :=
      continuousOn_and_lipschitz_clampedClosedLoopErrorVectorField (m := m) (res := res) sys G
        hA1 hA3 hA6 k₁ (R := R) (T := T₁ + 1) hR_pos hp_cont
    obtain ⟨hHr_cont2, K2, _, hHr_lip2⟩ :=
      continuousOn_and_lipschitz_clampedClosedLoopErrorVectorField (m := m) (res := res) sys G
        hA1 hA3 hA6 k₁ (R := R) (T := T₂ + 1) hR_pos hp_cont
    have ht₀1 : sys.t₀ ∈ Icc sys.t₀ (T₁ + 1) := ⟨le_rfl, by linarith⟩
    have ht₀2 : sys.t₀ ∈ Icc sys.t₀ (T₂ + 1) := ⟨le_rfl, by linarith⟩
    have hsub : Icc sys.t₀ (T₁ + 1) ⊆ Icc sys.t₀ (T₂ + 1) :=
      fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
    exact ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀1 hHr_cont1 hHr_lip1
      ((ODE.continuousOn_nonautFlow ht₀2 hHr_cont2 hHr_lip2 e₀).mono hsub)
      (ODE.nonautFlow_init Hr ht₀2 e₀)
      (fun s hs ↦ (ODE.hasDerivWithinAt_nonautFlow ht₀2 hHr_cont2 hHr_lip2 e₀ (hsub hs)).mono hsub)
      ht
  let e : ℝ → C0 (agentSubsheaf F) := fun t ↦ γ (max sys.t₀ t) t
  have he_eq : ∀ T : ℝ, sys.t₀ ≤ T → ∀ t ∈ Icc sys.t₀ T, e t = γ T t := by
    intro T hT t ht
    have hmax : max sys.t₀ t = t := max_eq_right ht.1
    dsimp [e]
    rw [hmax]
    exact (hagree t T ht.1 ht.2 t ⟨ht.1, by linarith⟩).symm
  have he_init : e sys.t₀ = e₀ := by
    rw [he_eq sys.t₀ le_rfl sys.t₀ ⟨le_rfl, le_rfl⟩]
    exact ODE.nonautFlow_init Hr ⟨le_rfl, by linarith⟩ e₀
  have he_cont : ContinuousOn e (Ici sys.t₀) := by
    intro t ht
    have ht' : sys.t₀ ≤ t := ht
    let T := t + 1
    have hT : sys.t₀ ≤ T := by linarith
    obtain ⟨hHr_cont, K, _, hHr_lip⟩ :=
      continuousOn_and_lipschitz_clampedClosedLoopErrorVectorField (m := m) (res := res) sys G
        hA1 hA3 hA6 k₁ (R := R) (T := T + 1) hR_pos hp_cont
    have hγ_cont := ODE.continuousOn_nonautFlow (a := sys.t₀) (b := T + 1)
      ⟨le_rfl, by linarith⟩ hHr_cont hHr_lip e₀
    have hmem : Icc sys.t₀ T ∈ 𝓝[Ici sys.t₀] t :=
      Filter.mem_of_superset
        (inter_mem_nhdsWithin (Ici sys.t₀) (Iio_mem_nhds (lt_add_one t)))
        fun s hs ↦ ⟨hs.1, hs.2.le⟩
    have heq_ev : e =ᶠ[𝓝[Ici sys.t₀] t] γ T :=
      Filter.eventually_of_mem hmem (fun s hs ↦ he_eq T hT s hs)
    have hcont_at : ContinuousWithinAt (γ T) (Ici sys.t₀) t :=
      (hγ_cont t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩)
    exact hcont_at.congr_of_eventuallyEq heq_ev (he_eq T hT t ⟨ht', by linarith⟩)
  have he_deriv : ∀ t ≥ sys.t₀,
      HasDerivWithinAt e (closedLoopErrorVectorField sys G hA6 k₁ p t (e t)) (Ici t) t := by
    intro t ht
    let T := t + 1
    have hT : sys.t₀ ≤ T := by linarith
    obtain ⟨hHr_cont, K, _, hHr_lip⟩ :=
      continuousOn_and_lipschitz_clampedClosedLoopErrorVectorField (m := m) (res := res) sys G
        hA1 hA3 hA6 k₁ (R := R) (T := T + 1) hR_pos hp_cont
    have hd_Icc : HasDerivWithinAt (γ T) (Hr t (γ T t)) (Icc sys.t₀ (T + 1)) t :=
      ODE.hasDerivWithinAt_nonautFlow (a := sys.t₀) (b := T + 1)
        ⟨le_rfl, by linarith⟩ hHr_cont hHr_lip e₀ ⟨ht, by linarith⟩
    have hlt_χ : ‖γ T t‖ < χ :=
      clamped_flow_interior_trapping sys G hA1 hA3 hA6 hA7 hρBar hk₁ hlamV hlam hgain hT
        hp_cont hmod he₀ t ⟨ht, by linarith⟩
    have hclamp : Hr t (γ T t) = closedLoopErrorVectorField sys G hA6 k₁ p t (γ T t) := by
      dsimp [Hr, clampedClosedLoopErrorVectorField]
      rw [radialClamp_eq_self (by linarith)]
    rw [hclamp] at hd_Icc
    have hmem_Icc : Icc sys.t₀ T ∈ 𝓝[Ici t] t :=
      Filter.mem_of_superset (Ico_mem_nhdsGE (lt_add_one t)) fun s hs ↦ ⟨ht.trans hs.1, hs.2.le⟩
    have hd_Ici : HasDerivWithinAt (γ T)
        (closedLoopErrorVectorField sys G hA6 k₁ p t (γ T t)) (Ici t) t :=
      hd_Icc.mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem_Icc fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩)
    have heq_ev : e =ᶠ[𝓝[Ici t] t] γ T :=
      Filter.eventually_of_mem hmem_Icc (fun s hs ↦ he_eq T hT s hs)
    have he_t : e t = γ T t := he_eq T hT t ⟨ht, by linarith⟩
    rw [he_t]
    exact hd_Ici.congr_of_eventuallyEq heq_ev he_t
  have hivp : SatisfiesClosedLoopIVP sys G hA6 k₁ p e₀ e := ⟨he_cont, he_init, he_deriv⟩
  have huniq : ∀ e' : ℝ → C0 (agentSubsheaf F),
      SatisfiesClosedLoopIVP sys G hA6 k₁ p e₀ e' → ∀ t ≥ sys.t₀, e' t = e t := by
    intro e' he' t ht
    rw [he_eq (t + 1) (by linarith) t ⟨ht, by linarith⟩]
    exact closedLoopIVP_eq_clampedFlow sys G hA1 hA3 hA6 hA7 hρBar hk₁ hlamV hlam hgain
      (by linarith) hp_cont hmod he₀ he' ⟨ht, by linarith⟩
  refine ⟨e, hivp, huniq, fun t ht ↦ ?_⟩
  let Tmax := t + 1
  have hivp_T : SatisfiesClosedLoopIVPOn sys G hA6 k₁ p e₀ Tmax e :=
    ⟨hivp.1.mono Ico_subset_Ici_self, hivp.2.1, fun τ hτ ↦ hivp.2.2 τ hτ.1⟩
  exact maximal_interval_interior_trapping_and_bound sys G hA6 hA3 hA7 hρBar hk₁ hlamV hlam hgain
    p he₀ hivp_T (fun τ hτ ↦ hmod τ hτ.1 (e τ)) t ⟨ht, lt_add_one t⟩

end LocalLipschitzCompleteness

/-! ### 2. Recovery of $\rho$ Under Uniform Spatial Derivative Bounds -/

section DriftModulusRecovery

variable {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
  (sys : MultiAgentTrackingSystem Vq Vp)
  (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
  {m : Sym2 (Vq ⊕ Vp) → ℕ}
  {res : ∀ (v : Vq ⊕ Vp) (e : Sym2 (Vq ⊕ Vp)),
    EuclideanSpace ℝ (Fin (sys.n v)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m e))}

/-- Piecewise-linear interpolation on $[0, \infty)$ of a sequence $B : \mathbb{N} \to \mathbb{R}$:
for $r \ge 0$ with $n = \lfloor r \rfloor$,
$\mathrm{pwLinear}(B, r) = B(n) + (r - n)(B(n + 1) - B(n))$. -/
noncomputable def pwLinearModulus (B : ℕ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then
    let n : ℕ := Nat.floor r
    B n + (r - (n : ℝ)) * (B (n + 1) - B n)
  else B 0

private lemma pwLinearModulus_eq_on_Icc {B : ℕ → ℝ} {n : ℕ} {r : ℝ}
    (hr1 : (n : ℝ) ≤ r) (hr2 : r ≤ (n + 1 : ℕ)) :
    pwLinearModulus B r = B n + (r - (n : ℝ)) * (B (n + 1) - B n) := by
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg n) hr1
  simp only [pwLinearModulus, hr0, ↓reduceIte]
  rcases hr2.eq_or_lt with rfl | hlt
  · have hfl : Nat.floor ((n + 1 : ℕ) : ℝ) = n + 1 := Nat.floor_natCast (n + 1)
    rw [hfl]
    push_cast
    ring
  · have hfl : Nat.floor r = n := (Nat.floor_eq_iff hr0).mpr ⟨hr1, by exact_mod_cast hlt⟩
    rw [hfl]

private lemma isClassKInf_rhoBar_pwLinearModulus {B : ℕ → ℝ}
    (hstep : ∀ n : ℕ, B n + 1 ≤ B (n + 1)) :
    ODE.IsClassKInf (rhoBar (pwLinearModulus B)) := by
  have hB0 : pwLinearModulus B 0 = B 0 := by
    have h := pwLinearModulus_eq_on_Icc (B := B) (n := 0) (r := 0) (by norm_num) (by norm_num)
    simpa using h
  have hB_ge : ∀ n : ℕ, B 0 + (n : ℝ) ≤ B n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk := hstep k
      push_cast
      linarith
  have hmono_nat : StrictMono B := strictMono_nat_of_lt_succ fun n ↦ by linarith [hstep n]
  have hcont_pw : ContinuousOn (pwLinearModulus B) (Ici 0) := by
    intro r hr
    let n : ℕ := Nat.floor r
    have hn_le : (n : ℝ) ≤ r := Nat.floor_le hr
    have hr_lt : r < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one r
    rcases hn_le.eq_or_lt with heq | hgt
    · rcases n with _ | k
      · have hr0 : r = 0 := by simpa using heq.symm
        subst hr0
        have hI : Icc (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 :=
          Filter.mem_of_superset (Ico_mem_nhdsGE zero_lt_one) Ico_subset_Icc_self
        have heq_ev : pwLinearModulus B =ᶠ[𝓝[Ici (0 : ℝ)] 0]
            fun x ↦ B 0 + (x - 0) * (B 1 - B 0) :=
          Filter.eventually_of_mem hI fun x hx ↦ by
            simpa using pwLinearModulus_eq_on_Icc (B := B) (n := 0)
              (by simpa using hx.1) (by simpa using hx.2)
        have hcont0 : ContinuousWithinAt (fun x : ℝ ↦ B 0 + (x - 0) * (B 1 - B 0)) (Ici 0) 0 :=
          (continuous_const.add
            ((continuous_id.sub continuous_const).mul continuous_const)).continuousWithinAt
        exact hcont0.congr_of_eventuallyEq heq_ev (by simpa using hB0)
      · have hr_eq : r = ((k + 1 : ℕ) : ℝ) := heq.symm
        rw [hr_eq]
        have hleft : ContinuousWithinAt (pwLinearModulus B) (Iic ((k + 1 : ℕ) : ℝ))
            ((k + 1 : ℕ) : ℝ) := by
          have hmem : Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ∈
              𝓝[Iic ((k + 1 : ℕ) : ℝ)] ((k + 1 : ℕ) : ℝ) :=
            Filter.mem_of_superset
              (Ioc_mem_nhdsLE (by push_cast; linarith : (k : ℝ) < ((k + 1 : ℕ) : ℝ)))
              Ioc_subset_Icc_self
          have heq_ev : pwLinearModulus B =ᶠ[𝓝[Iic ((k + 1 : ℕ) : ℝ)] ((k + 1 : ℕ) : ℝ)]
              fun x ↦ B k + (x - k) * (B (k + 1) - B k) :=
            Filter.eventually_of_mem hmem fun x hx ↦ pwLinearModulus_eq_on_Icc (n := k) hx.1 hx.2
          have hc : ContinuousWithinAt (fun x : ℝ ↦ B k + (x - k) * (B (k + 1) - B k))
              (Iic ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) :=
            (continuous_const.add
              ((continuous_id.sub continuous_const).mul continuous_const)).continuousWithinAt
          exact hc.congr_of_eventuallyEq heq_ev
            (pwLinearModulus_eq_on_Icc (n := k) (by push_cast; linarith) le_rfl)
        have hright : ContinuousWithinAt (pwLinearModulus B) (Ici ((k + 1 : ℕ) : ℝ))
            ((k + 1 : ℕ) : ℝ) := by
          have hmem : Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) ∈
              𝓝[Ici ((k + 1 : ℕ) : ℝ)] ((k + 1 : ℕ) : ℝ) :=
            Filter.mem_of_superset
              (Ico_mem_nhdsGE (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ)))
              Ico_subset_Icc_self
          have heq_ev : pwLinearModulus B =ᶠ[𝓝[Ici ((k + 1 : ℕ) : ℝ)] ((k + 1 : ℕ) : ℝ)]
              fun x ↦ B (k + 1) + (x - ((k + 1 : ℕ) : ℝ)) * (B (k + 2) - B (k + 1)) :=
            Filter.eventually_of_mem hmem fun x hx ↦
              pwLinearModulus_eq_on_Icc (n := k + 1) hx.1 hx.2
          have hc : ContinuousWithinAt
              (fun x : ℝ ↦ B (k + 1) + (x - ((k + 1 : ℕ) : ℝ)) * (B (k + 2) - B (k + 1)))
              (Ici ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) :=
            (continuous_const.add
              ((continuous_id.sub continuous_const).mul continuous_const)).continuousWithinAt
          exact hc.congr_of_eventuallyEq heq_ev
            (pwLinearModulus_eq_on_Icc (n := k + 1) le_rfl (by push_cast; linarith))
        exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
    · have hmem : Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ) ∈ 𝓝 r := Ioo_mem_nhds hgt hr_lt
      have heq_ev : pwLinearModulus B =ᶠ[𝓝 r]
          fun x ↦ B n + (x - n) * (B (n + 1) - B n) :=
        Filter.eventually_of_mem hmem fun x hx ↦
          pwLinearModulus_eq_on_Icc (n := n) hx.1.le hx.2.le
      have hc : ContinuousAt (fun x : ℝ ↦ B n + (x - n) * (B (n + 1) - B n)) r :=
        (continuous_const.add
          ((continuous_id.sub continuous_const).mul continuous_const)).continuousAt
      exact (hc.congr_of_eventuallyEq heq_ev).continuousWithinAt
  have hstrict : StrictMonoOn (pwLinearModulus B) (Ici 0) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    let n₁ := Nat.floor r₁
    let n₂ := Nat.floor r₂
    have hn₁_le : (n₁ : ℝ) ≤ r₁ := Nat.floor_le hr₁
    have hr₁_lt : r₁ < (n₁ + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one r₁
    have hn₂_le : (n₂ : ℝ) ≤ r₂ := Nat.floor_le hr₂
    have hr₂_lt : r₂ < (n₂ + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one r₂
    rw [pwLinearModulus_eq_on_Icc (n := n₁) hn₁_le hr₁_lt.le,
      pwLinearModulus_eq_on_Icc (n := n₂) hn₂_le hr₂_lt.le]
    have hn_le : n₁ ≤ n₂ := Nat.floor_mono hlt.le
    rcases hn_le.eq_or_lt with heq | hn_lt
    · rw [← heq]
      have hpos : 0 < B (n₁ + 1) - B n₁ := by linarith [hstep n₁]
      nlinarith
    · have h1 : B n₁ + (r₁ - n₁) * (B (n₁ + 1) - B n₁) < B (n₁ + 1) := by
        have hpos : 0 < B (n₁ + 1) - B n₁ := by linarith [hstep n₁]
        have hlt1 : r₁ - (n₁ : ℝ) < 1 := by push_cast at hr₁_lt; linarith
        nlinarith
      have h2 : B (n₁ + 1) ≤ B n₂ := hmono_nat.monotone (Nat.succ_le_of_lt hn_lt)
      have h3 : B n₂ ≤ B n₂ + (r₂ - n₂) * (B (n₂ + 1) - B n₂) := by
        have hpos : 0 ≤ B (n₂ + 1) - B n₂ := by linarith [hstep n₂]
        have hnn : 0 ≤ r₂ - (n₂ : ℝ) := sub_nonneg.mpr hn₂_le
        nlinarith
      linarith
  have htend : Tendsto (rhoBar (pwLinearModulus B)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    let n := Nat.floor r
    have hn_le : (n : ℝ) ≤ r := Nat.floor_le hr
    have hr_lt : r < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one r
    rw [rhoBar_def, pwLinearModulus_eq_on_Icc (n := n) hn_le hr_lt.le, hB0]
    have hpos : 0 ≤ B (n + 1) - B n := by linarith [hstep n]
    have hnn : 0 ≤ r - (n : ℝ) := sub_nonneg.mpr hn_le
    have hge := hB_ge n
    push_cast at hr_lt
    dsimp only [id]
    nlinarith
  exact ODE.isClassKInf_iff.mpr
    ⟨⟨hcont_pw.sub continuousOn_const, rhoBar_zero _,
      fun r₁ hr₁ r₂ hr₂ hlt ↦ sub_lt_sub_right (hstrict hr₁ hr₂ hlt) _⟩, htend⟩

/-- **Existence of a Time-Independent Drift Modulus (`main.tex:472–474`)**:
Suppose **Assumption 1** and **Assumption 6** hold, the target trajectory $\mathbf{p}$ is
uniformly bounded on $[t_0, \infty)$ ($\|\mathbf{p}(t)\| \le M_p$), and the spatial Fréchet
derivative of $f_q(\cdot, t)$ is locally bounded uniformly in $t \ge t_0$. Then there exists a
continuous modulus $\rho : \mathbb{R} \to \mathbb{R}$ with $0 \le \rho(0)$,
$\overline{\rho} \in \mathcal{K}_\infty$, and
$\|\tilde{f}(\mathbf{e}, \mathbf{p}(t), t)\| \le \rho(\|\mathbf{e}\|) \|\mathbf{e}\|$ for all
$t \ge t_0$ and $\mathbf{e} \in C^0(G_q; \mathcal{F})$. -/
theorem exists_driftModulus_of_uniformSpatialDerivBound
    (hA1 : sys.Assumption1_DriftC1)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res))}
    {Mp : ℝ} (hMp : 0 ≤ Mp) (hp_bdd : ∀ t ≥ sys.t₀, ‖p t‖ ≤ Mp)
    (hderiv_unif : ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∀ t ≥ sys.t₀,
      ∀ z : C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
        ‖z‖ ≤ R → ‖fderiv ℝ (fun q ↦ ensembleAgentDrift sys q t) z‖ ≤ L) :
    ∃ ρ : ℝ → ℝ, 0 ≤ ρ 0 ∧ ODE.IsClassKInf (rhoBar ρ) ∧
      ∀ t ≥ sys.t₀, ∀ e : C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
        ‖driftMismatch sys G hA6 e (p t) t‖ ≤ ρ ‖e‖ * ‖e‖ := by
  let F := SystemCellularSheaf sys m res
  let Mq : ℝ := ‖(harmonicTargetExtensionMap G F hA6).toContinuousLinearMap‖ * Mp
  have hMq_nn : 0 ≤ Mq := mul_nonneg (norm_nonneg _) hMp
  have hqStar_le : ∀ t ≥ sys.t₀, ‖harmonicTargetExtension G F hA6 (p t)‖ ≤ Mq := fun t ht ↦
    ((harmonicTargetExtensionMap G F hA6).toContinuousLinearMap.le_opNorm (p t)).trans
      (mul_le_mul_of_nonneg_left (hp_bdd t ht) (norm_nonneg _))
  have hL : ∀ n : ℕ, ∃ Ln ≥ (0 : ℝ), ∀ t ≥ sys.t₀,
      ∀ z : C0 (agentSubsheaf F),
        ‖z‖ ≤ Mq + ((n + 1 : ℕ) : ℝ) →
        ‖fderiv ℝ (fun q ↦ ensembleAgentDrift sys q t) z‖ ≤ Ln :=
    fun n ↦ hderiv_unif (Mq + ((n + 1 : ℕ) : ℝ)) (by positivity)
  choose L hL_nn hL_bound using hL
  let B : ℕ → ℝ := Nat.rec (L 0) fun n prev ↦ max (prev + 1) (L (n + 1))
  have hB0_nn : 0 ≤ B 0 := hL_nn 0
  have hB_ge_L : ∀ n : ℕ, L n ≤ B n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hB_step : ∀ n : ℕ, B n + 1 ≤ B (n + 1) := fun n ↦ le_max_left _ _
  refine ⟨pwLinearModulus B, ?_, isClassKInf_rhoBar_pwLinearModulus hB_step, ?_⟩
  · have h0 := pwLinearModulus_eq_on_Icc (B := B) (n := 0) (r := 0) (by norm_num) (by norm_num)
    simpa [h0] using hB0_nn
  · intro t ht e
    let n : ℕ := Nat.floor ‖e‖
    have hn_le : (n : ℝ) ≤ ‖e‖ := Nat.floor_le (norm_nonneg e)
    have he_lt : ‖e‖ < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one ‖e‖
    have hρ_ge : B n ≤ pwLinearModulus B ‖e‖ := by
      rw [pwLinearModulus_eq_on_Icc (n := n) hn_le he_lt.le]
      have h1 : 0 ≤ ‖e‖ - (n : ℝ) := sub_nonneg.mpr hn_le
      have h2 : 0 ≤ B (n + 1) - B n := by linarith [hB_step n]
      nlinarith
    let qStar := harmonicTargetExtension G F hA6 (p t)
    have hdiff : ∀ z ∈ segment ℝ (qStar - e) qStar,
        DifferentiableAt ℝ (fun q ↦ ensembleAgentDrift sys q t) z := fun z _ ↦ by
      let eEquiv := (PiLp.continuousLinearEquiv 2 ℝ
        (fun i : Vq ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))).symm
      have hpi : DifferentiableAt ℝ
          (fun q : C0 (agentSubsheaf F) ↦
            fun i : Vq ↦ sys.f (Sum.inl i) (WithLp.ofLp q i) t) z := by
        rw [differentiableAt_pi]
        intro i
        have hpair : DifferentiableAt ℝ (fun q : C0 (agentSubsheaf F) ↦ (WithLp.ofLp q i, t)) z :=
          ((PiLp.proj (𝕜 := ℝ) 2 (fun i : Vq ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))
            i).differentiableAt).prodMk (differentiableAt_const t)
        exact ((hA1 (Sum.inl i)).differentiable one_ne_zero (WithLp.ofLp z i, t)).comp z hpair
      exact eEquiv.differentiableAt.comp z hpi
    have hfderiv : ∀ z ∈ segment ℝ (qStar - e) qStar,
        ‖fderiv ℝ (fun q ↦ ensembleAgentDrift sys q t) z‖ ≤ pwLinearModulus B ‖e‖ := by
      intro z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hz_eq : (1 - θ) • (qStar - e) + θ • qStar = qStar - (1 - θ) • e := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      dsimp only
      rw [hz_eq]
      have hz_norm : ‖qStar - (1 - θ) • e‖ ≤ Mq + ((n + 1 : ℕ) : ℝ) := by
        calc ‖qStar - (1 - θ) • e‖
            ≤ ‖qStar‖ + ‖(1 - θ) • e‖ := norm_sub_le _ _
          _ = ‖qStar‖ + (1 - θ) * ‖e‖ := by
              rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1)]
          _ ≤ Mq + 1 * ‖e‖ := add_le_add (hqStar_le t ht)
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg e))
          _ ≤ Mq + ((n + 1 : ℕ) : ℝ) := by linarith
      exact (hL_bound n t ht _ hz_norm).trans ((hB_ge_L n).trans hρ_ge)
    have hmvt := (convex_segment (𝕜 := ℝ) (qStar - e) qStar).norm_image_sub_le_of_norm_fderiv_le
      (f := fun q ↦ ensembleAgentDrift sys q t) hdiff hfderiv
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have hsub : qStar - (qStar - e) = e := sub_sub_cancel qStar e
    rw [hsub] at hmvt
    rw [driftMismatch_def]
    exact hmvt

/-- **Autonomous Corollary**: If the controllable-agent drift $f_q$ is time-independent
(autonomous), then **Assumption 1** and boundedness of $\mathbf{p}$ on $[t_0, \infty)$
automatically yield a continuous drift-mismatch modulus $\rho$ with $0 \le \rho(0)$ and
$\overline{\rho} \in \mathcal{K}_\infty$. -/
theorem exists_driftModulus_of_autonomous_and_bounded_target
    (hA1 : sys.Assumption1_DriftC1)
    (hauto : ∀ (i : Vq) (x : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) (t : ℝ),
      sys.f (Sum.inl i) x t = sys.f (Sum.inl i) x sys.t₀)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res))}
    {Mp : ℝ} (hMp : 0 ≤ Mp) (hp_bdd : ∀ t ≥ sys.t₀, ‖p t‖ ≤ Mp) :
    ∃ ρ : ℝ → ℝ, 0 ≤ ρ 0 ∧ ODE.IsClassKInf (rhoBar ρ) ∧
      ∀ t ≥ sys.t₀, ∀ e : C0 (agentSubsheaf (SystemCellularSheaf sys m res)),
        ‖driftMismatch sys G hA6 e (p t) t‖ ≤ ρ ‖e‖ * ‖e‖ := by
  let F := SystemCellularSheaf sys m res
  refine exists_driftModulus_of_uniformSpatialDerivBound sys G hA1 hA6 hMp hp_bdd ?_
  intro R hR
  have hfun_eq : ∀ t : ℝ, (fun q : C0 (agentSubsheaf F) ↦ ensembleAgentDrift sys q t) =
      (fun q : C0 (agentSubsheaf F) ↦ ensembleAgentDrift sys q sys.t₀) := fun t ↦ by
    funext q
    refine PiLp.ext fun i ↦ ?_
    exact hauto i (WithLp.ofLp q i) t
  have hc1_t₀ : ContDiff ℝ 1 (fun q : C0 (agentSubsheaf F) ↦ ensembleAgentDrift sys q sys.t₀) := by
    let eEquiv := (PiLp.continuousLinearEquiv 2 ℝ
      (fun i : Vq ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))).symm
    have hpi : ContDiff ℝ 1
        (fun q : C0 (agentSubsheaf F) ↦
          fun i : Vq ↦ sys.f (Sum.inl i) (WithLp.ofLp q i) sys.t₀) := by
      rw [contDiff_pi]
      intro i
      have hpair : ContDiff ℝ 1 (fun q : C0 (agentSubsheaf F) ↦ (WithLp.ofLp q i, sys.t₀)) :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun i : Vq ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))
          i).contDiff).prodMk contDiff_const
      exact (hA1 (Sum.inl i)).comp hpair
    exact eEquiv.contDiff.comp hpi
  have hcomp : IsCompact (closedBall (0 : C0 (agentSubsheaf F)) R) := isCompact_closedBall 0 R
  obtain ⟨L0, hL0⟩ := hcomp.exists_bound_of_continuousOn
    (hc1_t₀.continuous_fderiv one_ne_zero).norm.continuousOn
  refine ⟨max L0 0, le_max_right _ _, fun t _ z hz ↦ ?_⟩
  rw [hfun_eq t]
  have hz' : z ∈ closedBall (0 : C0 (agentSubsheaf F)) R := by
    simpa [mem_closedBall, dist_zero_right] using hz
  have hle := hL0 z hz'
  rw [Real.norm_eq_abs, abs_norm] at hle
  exact hle.trans (le_max_left _ _)

end DriftModulusRecovery

end Papers.arxiv_2512_24886
