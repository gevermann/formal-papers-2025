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

public import PaperLib.Analysis.ODE.IssLyapunov
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2512_24886.ControlDesign

/-!
# Stability Analysis: Spectral Bounds, Lyapunov Analysis, and Theorem 1

This module formalizes Section V (*Stability Analysis*) of *Heterogeneous Multi-Agent Multi-Target
Tracking using Cellular Sheaves* (`arXiv:2512.24886v1`):

1. **Spectral Bounds and Lyapunov Candidate (Eq. (14))**:
   - Rayleigh minimum eigenvalue $\lambda_{\min}\{\mathcal{H}\} > 0$ (`lambdaMinH`,
     `lambdaMinH_pos`, `lambdaMinH_mul_norm_sq_le_inner`), inverse operator norm bound
     $\|\mathcal{H}^{-1} \mathbf{y}\| \le \|\mathbf{y}\| / \lambda_{\min}\{\mathcal{H}\}$
     (`norm_totalAgentInteractionEquiv_symm_le`), and maximum singular value
     $\sigma_{\max}\{B\} = \|B\|$ (`sigmaMaxB`, `norm_targetInteractionMap_le_sigmaMaxB`,
     `norm_harmonicTargetExtension_le`).
   - Quadratic Lyapunov function $V(\mathbf{e}) \triangleq \frac{1}{2} \mathbf{e}^\top \mathbf{e} =
     \frac{1}{2} \|\mathbf{e}\|^2$ Eq. (14) (`lyapunovV`).

2. **Class-$\mathcal{K}_\infty$ Shifted Modulus $\rho$, Disturbance Bound $\overline{\omega}$, and
   Regions $\mathcal{D}, \mathcal{S}, \mathcal{U}$ (Eq. (15)–(17), (19))**:
   - Shifted modulus $\overline{\rho}(r) \triangleq \rho(r) - \rho(0)$ (`rhoBar`) using the
     canonical `ODE.IsClassKInf` predicate and supremum inverse `ODE.classKInfInv` from
     `PaperLib.Analysis.ODE.IssLyapunov`.
   - Constants $P = \max\{N, M\}$ (`maxAgentTargetCount`), $\overline{\omega}$ (`omegaBarTotal`),
     $k_{\min} = \frac{1}{2} k_1 \lambda_{\min}\{\mathcal{H}\}$ (`kMin`),
     $\mu = \frac{(\overline{f} + \overline{\omega})^2}{2 k_1 \lambda_{\min}\{\mathcal{H}\}}$
     (`muConst`), and $\chi = \overline{\rho}^{-1}(k_{\min} - \lambda_V - \rho(0))$ (`chiRadius`).
   - **Equation (19) (`\label{eq:DeltaBounds}`, `norm_netDisturbance_le_omegaBarTotal`)**:
     $\|\Delta(t)\| \le \bigl(1 + \frac{\sigma_{\max}\{B\}}{\lambda_{\min}\{\mathcal{H}\}}\bigr)
     \sqrt{P} \max_{i \in V} \overline{\omega}_i = \overline{\omega}$.
   - State region $\mathcal{D}$ Eq. (15) (`stateRegionD`), initial condition set $\mathcal{S}$
     Eq. (16) (`initialConditionSetS`), ultimate bound set $\mathcal{U}$ Eq. (17)
     (`ultimateBoundSetU`), feasibility of the sufficient gain condition for all sufficiently
     large $k_1$ (`exists_k1_sufficientGainCondition`,
     `exists_k1_sufficientGainCondition_and_mem_initialConditionSetS`), and
     $\mathcal{U} \subset \mathcal{S} \subset \mathcal{D}$ with $\mathcal{S} \neq \varnothing$
     (`set_inclusions_U_S_D`).

3. **Lyapunov Derivative Bounds (Eq. (18), (20)–(24)), Interior Trapping, and Theorem 1**:
   - Closed-loop error IVP Eq. (12)–(13) (`SatisfiesClosedLoopIVPOn`, `SatisfiesClosedLoopIVP`).
   - **Equations (18), (20)–(22)** (`hasDerivWithinAt_lyapunovV`, `lyapunovDeriv_le_vDot1`,
     `lyapunovDeriv_le_vDot2`, `lyapunovDeriv_le_vDot5`), **Equations (23)–(24)**
     (`lyapunovV_and_norm_le_exp_bound_on_Icc`), strict interior trapping
     (`exp_tracking_bound_lt_chiRadius`, `maximal_interval_interior_trapping_and_bound`), and
     **Theorem 1 (`\label{thm:}`)** (`theorem1_exponential_tracking_convergence`,
     `theorem1_exponential_tracking_convergence_of_satisfiesDynamics`).
   - Post-proof asymptotic limits (`tendsto_error_bound_atTop`, `tendsto_muConst_zero_atTop`,
     `tendsto_chiRadius_atTop`) and uniform signal boundedness of $\eta$ and $\mathbf{u}$
     (`norm_disagreement_and_control_bounded`).

Local-Lipschitz completeness/uniqueness of solutions to Eq. (12)–(13) and recovery of $\rho$ under
uniform spatial derivative bounds are developed in
`Papers.«arxiv-2512.24886».TrajectoryCompleteness`; counterexamples documenting the two Section V
errata and the concrete heterogeneous 2D-USV / 3D-UAV joint non-vacuity theorem are developed in
`Papers.«arxiv-2512.24886».ErrataAndExamples`.
-/

@[expose] public section

namespace Papers.arxiv_2512_24886

open Filter Finset Function Matrix Metric Set SimpleGraph Topology
open scoped BigOperators NNReal RealInnerProductSpace Sym2

universe u

/-! ### 1. Spectral Constants $\lambda_{\min}\{\mathcal{H}\}$ and $\sigma_{\max}\{B\}$ -/

/-- Minimum Rayleigh quotient $\lambda_{\min}\{\mathcal{H}\}$ of the total agent interaction
operator $\mathcal{H}$ on the unit sphere of $C^0(G_q; \mathcal{F})$. -/
noncomputable def lambdaMinH {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) : ℝ :=
  sInf ((fun e : C0 (agentSubsheaf F) ↦ ⟪e, totalAgentInteractionMap G F e⟫) ''
    Metric.sphere (0 : C0 (agentSubsheaf F)) 1)

theorem lambdaMinH_def {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    lambdaMinH G F =
      sInf ((fun e : C0 (agentSubsheaf F) ↦ ⟪e, totalAgentInteractionMap G F e⟫) ''
        Metric.sphere (0 : C0 (agentSubsheaf F)) 1) := rfl

/-- Maximum singular value (operator norm) $\sigma_{\max}\{B\} = \|B\|$ of the agent-target
interaction operator $B : C^0(G_p; \mathcal{F}) \to C^0(G_q; \mathcal{F})$. -/
noncomputable def sigmaMaxB {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) : ℝ :=
  ‖(targetInteractionMap G F).toContinuousLinearMap‖

theorem sigmaMaxB_def {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    sigmaMaxB G F = ‖(targetInteractionMap G F).toContinuousLinearMap‖ := rfl

theorem sigmaMaxB_nonneg {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    0 ≤ sigmaMaxB G F :=
  norm_nonneg _

/-- Operator norm bound $\|B \mathbf{p}\| \le \sigma_{\max}\{B\} \|\mathbf{p}\|$. -/
theorem norm_targetInteractionMap_le_sigmaMaxB {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (p : C0 (targetSubsheaf F)) :
    ‖targetInteractionMap G F p‖ ≤ sigmaMaxB G F * ‖p‖ :=
  (targetInteractionMap G F).toContinuousLinearMap.le_opNorm p

/-- On any controllable-agent cochain space $C^0(G_q; \mathcal{F})$, the Rayleigh minimum eigenvalue
$\lambda_{\min}\{\mathcal{H}\}$ satisfies
$$\lambda_{\min}\{\mathcal{H}\} \|\mathbf{e}\|^2 \le
\langle \mathbf{e}, \mathcal{H} \mathbf{e} \rangle$$
for all $\mathbf{e} \in C^0(G_q; \mathcal{F})$. -/
theorem lambdaMinH_mul_norm_sq_le_inner {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (e : C0 (agentSubsheaf F)) :
    lambdaMinH G F * ‖e‖ ^ 2 ≤ ⟪e, totalAgentInteractionMap G F e⟫ := by
  by_cases he : e = 0
  · simp [he]
  · have hnorm_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
    have hnorm_ne : ‖e‖ ≠ 0 := hnorm_pos.ne'
    let u : C0 (agentSubsheaf F) := ‖e‖⁻¹ • e
    have hu_sphere : u ∈ Metric.sphere (0 : C0 (agentSubsheaf F)) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ hnorm_ne]
    have hbdd : BddBelow ((fun x : C0 (agentSubsheaf F) ↦ ⟪x, totalAgentInteractionMap G F x⟫) ''
        Metric.sphere (0 : C0 (agentSubsheaf F)) 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact inner_totalAgentInteractionMap_self_nonneg G F x
    have hle : lambdaMinH G F ≤ ⟪u, totalAgentInteractionMap G F u⟫ :=
      csInf_le hbdd ⟨u, hu_sphere, rfl⟩
    have hu_inner : ⟪u, totalAgentInteractionMap G F u⟫ =
        ‖e‖⁻¹ ^ 2 * ⟪e, totalAgentInteractionMap G F e⟫ := by
      dsimp [u]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [hu_inner] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖e‖)
    have hcancel : ‖e‖⁻¹ ^ 2 * ⟪e, totalAgentInteractionMap G F e⟫ * ‖e‖ ^ 2 =
        ⟪e, totalAgentInteractionMap G F e⟫ := by
      field_simp [hnorm_ne]
    rwa [hcancel] at hmul

/-- Under **Assumption 6** (`H^0(G, G_p; F) = 0`), on a nontrivial controllable-agent cochain space
$C^0(G_q; \mathcal{F})$, the minimum eigenvalue $\lambda_{\min}\{\mathcal{H}\}$ is strictly
positive: $\lambda_{\min}\{\mathcal{H}\} > 0$. -/
theorem lambdaMinH_pos {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    [Nontrivial (C0 (agentSubsheaf F))]
    (hA6 : Assumption6_TrivialRelativeCohomology G F) :
    0 < lambdaMinH G F := by
  have : ProperSpace (C0 (agentSubsheaf F)) :=
    FiniteDimensional.proper ℝ (C0 (agentSubsheaf F))
  let S : Set (C0 (agentSubsheaf F)) := Metric.sphere (0 : C0 (agentSubsheaf F)) 1
  have hS_comp : IsCompact S := isCompact_sphere (0 : C0 (agentSubsheaf F)) 1
  have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  let φ : C0 (agentSubsheaf F) → ℝ := fun e ↦ ⟪e, totalAgentInteractionMap G F e⟫
  have hφ_cont : Continuous φ := by
    have hL := (totalAgentInteractionMap G F).toContinuousLinearMap.continuous
    exact continuous_id.inner hL
  obtain ⟨e₀, he₀S, he₀_min⟩ := hS_comp.exists_isMinOn hS_ne hφ_cont.continuousOn
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : ‖e₀‖ = 1 := by simpa [S] using he₀S
    simp [h0] at h1
  have hφ_pos : 0 < φ e₀ :=
    (totalAgentInteractionMap_bijective_and_posDef G F hA6).2 e₀ he₀_ne
  have heq : lambdaMinH G F = φ e₀ := by
    refine le_antisymm (csInf_le ⟨φ e₀, ?_⟩ ⟨e₀, he₀S, rfl⟩)
      (le_csInf (hS_ne.image φ) ?_)
    · rintro _ ⟨x, hxS, rfl⟩
      exact he₀_min hxS
    · rintro _ ⟨x, hxS, rfl⟩
      exact he₀_min hxS
  rwa [heq]

/-- Inverse operator norm bound for $\mathcal{H}^{-1}$: when $\lambda_{\min}\{\mathcal{H}\} > 0$,
$$\|\mathcal{H}^{-1} \mathbf{y}\| \le \frac{\|\mathbf{y}\|}{\lambda_{\min}\{\mathcal{H}\}}.$$ -/
theorem norm_totalAgentInteractionEquiv_symm_le {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (hlam : 0 < lambdaMinH G F) (y : C0 (agentSubsheaf F)) :
    ‖(totalAgentInteractionEquiv G F hA6).symm y‖ ≤ ‖y‖ / lambdaMinH G F := by
  let e := (totalAgentInteractionEquiv G F hA6).symm y
  by_cases he : e = 0
  · change ‖e‖ ≤ ‖y‖ / lambdaMinH G F
    rw [he, norm_zero]
    exact div_nonneg (norm_nonneg y) hlam.le
  · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
    have hray := lambdaMinH_mul_norm_sq_le_inner G F e
    have hHe : totalAgentInteractionMap G F e = y :=
      totalAgentInteractionMap_symm_apply G F hA6 y
    rw [hHe] at hray
    have hcs : ⟪e, y⟫ ≤ ‖e‖ * ‖y‖ := real_inner_le_norm e y
    have hle : lambdaMinH G F * ‖e‖ ^ 2 ≤ ‖e‖ * ‖y‖ := hray.trans hcs
    have hle' : ‖e‖ * lambdaMinH G F ≤ ‖y‖ := by nlinarith
    exact (le_div_iff₀ hlam).mpr hle'

/-- Harmonic target extension norm bound: when $\lambda_{\min}\{\mathcal{H}\} > 0$,
$$\|\mathcal{H}^{-1} B \mathbf{p}\| \le
\frac{\sigma_{\max}\{B\}}{\lambda_{\min}\{\mathcal{H}\}} \|\mathbf{p}\|.$$ -/
theorem norm_harmonicTargetExtension_le {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (hlam : 0 < lambdaMinH G F) (p : C0 (targetSubsheaf F)) :
    ‖harmonicTargetExtension G F hA6 p‖ ≤
      (sigmaMaxB G F / lambdaMinH G F) * ‖p‖ := by
  calc ‖harmonicTargetExtension G F hA6 p‖
      ≤ ‖targetInteractionMap G F p‖ / lambdaMinH G F :=
        norm_totalAgentInteractionEquiv_symm_le G F hA6 hlam (targetInteractionMap G F p)
    _ ≤ (sigmaMaxB G F * ‖p‖) / lambdaMinH G F :=
        div_le_div_of_nonneg_right (norm_targetInteractionMap_le_sigmaMaxB G F p) hlam.le
    _ = (sigmaMaxB G F / lambdaMinH G F) * ‖p‖ := by ring

/-! ### 2. Lyapunov Function Eq. (14) and Class-$\mathcal{K}_\infty$ Shifted Modulus $\rho$ -/

/-- **Equation (14) (`\label{eq:Lyapunov}`, Lyapunov Function Candidate)**:
$$V(\mathbf{e}) \triangleq \frac{1}{2} \mathbf{e}^\top \mathbf{e} =
\frac{1}{2} \|\mathbf{e}\|^2.$$ -/
noncomputable def lyapunovV {E : Type*} [NormedAddCommGroup E] (e : E) : ℝ :=
  (1 / 2 : ℝ) * ‖e‖ ^ 2

theorem lyapunovV_def {E : Type*} [NormedAddCommGroup E] (e : E) :
    lyapunovV e = (1 / 2 : ℝ) * ‖e‖ ^ 2 := rfl

theorem lyapunovV_eq_half_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) :
    lyapunovV e = (1 / 2 : ℝ) * ⟪e, e⟫ := by
  rw [lyapunovV_def, real_inner_self_eq_norm_sq]

theorem two_mul_lyapunovV {E : Type*} [NormedAddCommGroup E] (e : E) :
    2 * lyapunovV e = ‖e‖ ^ 2 := by
  rw [lyapunovV_def]
  ring

theorem lyapunovV_nonneg {E : Type*} [NormedAddCommGroup E] (e : E) :
    0 ≤ lyapunovV e := by
  rw [lyapunovV_def]
  positivity

/-- The shifted modulus function $\overline{\rho}(r) \triangleq \rho(r) - \rho(0)$ (Section V,
paragraph after Eq. (14)), which is required to belong to class $\mathcal{K}_\infty$
(`ODE.IsClassKInf`). -/
def rhoBar (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ρ r - ρ 0

theorem rhoBar_def (ρ : ℝ → ℝ) (r : ℝ) : rhoBar ρ r = ρ r - ρ 0 := rfl

@[simp]
theorem rhoBar_zero (ρ : ℝ → ℝ) : rhoBar ρ 0 = 0 :=
  sub_self (ρ 0)

theorem rho_eq_rhoBar_add_zero (ρ : ℝ → ℝ) (r : ℝ) : ρ r = rhoBar ρ r + ρ 0 :=
  (sub_add_cancel (ρ r) (ρ 0)).symm

/-- Strict order-inversion equivalence `x < ODE.classKInfInv g y ↔ g x < y` on $[0, \infty)$. -/
private lemma lt_classKInfInv_iff {g : ℝ → ℝ} (hg : ODE.IsClassKInf g) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : x < ODE.classKInfInv g y ↔ g x < y := by
  rw [← not_le, ← not_le, ODE.classKInfInv_le_iff hg hy hx]

/-- Any affine function $\rho(r) = L_0 + a r$ with $a > 0$ has shifted modulus
$\overline{\rho}(r) = a r \in \mathcal{K}_\infty$. -/
theorem isClassKInf_rhoBar_affine (L₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    ODE.IsClassKInf (rhoBar fun r ↦ L₀ + a * r) := by
  have hfun : rhoBar (fun r ↦ L₀ + a * r) = fun r ↦ a * r := by
    ext r
    dsimp [rhoBar]
    ring
  rw [hfun]
  exact ODE.isClassKInf_mul_left ha

/-- **Fundamental Theorem of Calculus / Mean Value Theorem Drift Mismatch Bound**:
If the controllable-agent drift $f_q(\cdot, t)$ has spatial Fréchet derivative bounded by
$\|D_q f_q(z, t)\| \le L_0 + a \|\mathbf{e}\|$ along the segment between
$\mathbf{q}^*(t) - \mathbf{e}$ and $\mathbf{q}^*(t)$, then the drift mismatch
$\tilde{f} = f_q(\mathbf{q}^*, t) - f_q(\mathbf{q}^* - \mathbf{e}, t)$ satisfies
$\|\tilde{f}\| \le (L_0 + a \|\mathbf{e}\|) \|\mathbf{e}\|$. -/
theorem norm_driftMismatch_le_of_fderiv_le {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (sys : MultiAgentTrackingSystem Vq Vp)
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    {m : Sym2 (Vq ⊕ Vp) → ℕ}
    {res : ∀ (v : Vq ⊕ Vp) (e : Sym2 (Vq ⊕ Vp)),
      EuclideanSpace ℝ (Fin (sys.n v)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m e))}
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {L₀ a : ℝ}
    (e : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ)
    (hdiff : ∀ z ∈ segment ℝ
      (harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p - e)
      (harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p),
      DifferentiableAt ℝ (fun q ↦ ensembleAgentDrift sys q t) z)
    (hfderiv : ∀ z ∈ segment ℝ
      (harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p - e)
      (harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p),
      ‖fderiv ℝ (fun q ↦ ensembleAgentDrift sys q t) z‖ ≤ L₀ + a * ‖e‖) :
    ‖driftMismatch sys G hA6 e p t‖ ≤ (L₀ + a * ‖e‖) * ‖e‖ := by
  let qStar := harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p
  have hmvt := (convex_segment (𝕜 := ℝ) (qStar - e) qStar).norm_image_sub_le_of_norm_fderiv_le
    (f := fun q ↦ ensembleAgentDrift sys q t) hdiff hfderiv
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hsub : qStar - (qStar - e) = e := sub_sub_cancel qStar e
  rw [hsub] at hmvt
  rw [driftMismatch_def]
  exact hmvt

/-! ### 3. Constants $P, \overline{\omega}, k_{\min}, \mu, \chi$, Eq. (19), and Regions -/

section StabilityConstants

variable {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
  (sys : MultiAgentTrackingSystem Vq Vp)
  (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
  {m : Sym2 (Vq ⊕ Vp) → ℕ}
  {res : ∀ (v : Vq ⊕ Vp) (e : Sym2 (Vq ⊕ Vp)),
    EuclideanSpace ℝ (Fin (sys.n v)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m e))}

/-- $P \triangleq \max\{N, M\}$ where $N = |V_q|$ and $M = |V_p|$. -/
def maxAgentTargetCount (_sys : MultiAgentTrackingSystem Vq Vp) : ℕ :=
  max (Fintype.card Vq) (Fintype.card Vp)

theorem maxAgentTargetCount_def (sys' : MultiAgentTrackingSystem Vq Vp) :
    maxAgentTargetCount sys' = max (Fintype.card Vq) (Fintype.card Vp) := rfl

/-- **Disturbance Aggregate Constant $\overline{\omega}$** (Section V, paragraph after Eq. (14)):
$$\overline{\omega} \triangleq
\left(1 + \frac{\sigma_{\max}\{B\}}{\lambda_{\min}\{\mathcal{H}\}}\right)
\sqrt{P} \max_{i \in V} \{\overline{\omega}_i\}.$$ -/
noncomputable def omegaBarTotal [Nonempty Vq] (ωBar : Vq ⊕ Vp → ℝ) : ℝ :=
  let F := SystemCellularSheaf sys m res
  (1 + sigmaMaxB G F / lambdaMinH G F) *
    Real.sqrt (maxAgentTargetCount sys : ℝ) *
    (univ.sup' univ_nonempty ωBar)

theorem omegaBarTotal_def [Nonempty Vq] (ωBar : Vq ⊕ Vp → ℝ) :
    omegaBarTotal (m := m) (res := res) sys G ωBar =
      (1 + sigmaMaxB G (SystemCellularSheaf sys m res) /
          lambdaMinH G (SystemCellularSheaf sys m res)) *
        Real.sqrt (maxAgentTargetCount sys : ℝ) *
        (univ.sup' univ_nonempty ωBar) := rfl

theorem omegaBarTotal_pos [Nonempty Vq] {ωBar : Vq ⊕ Vp → ℝ}
    (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res)) :
    0 < omegaBarTotal (m := m) (res := res) sys G ωBar := by
  let F := SystemCellularSheaf sys m res
  obtain ⟨i₀⟩ := ‹Nonempty Vq›
  have h1 : 0 < 1 + sigmaMaxB G F / lambdaMinH G F :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (sigmaMaxB_nonneg G F) hlam.le)
  have hP_pos : 0 < (maxAgentTargetCount sys : ℝ) := by
    have hN : 0 < Fintype.card Vq := Fintype.card_pos
    have hle : Fintype.card Vq ≤ maxAgentTargetCount sys := le_max_left _ _
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hN hle)
  have hsqrt : 0 < Real.sqrt (maxAgentTargetCount sys : ℝ) := Real.sqrt_pos.mpr hP_pos
  have hsup : 0 < univ.sup' univ_nonempty ωBar :=
    lt_of_lt_of_le (hA3 (Sum.inl i₀)).2.1
      (le_sup' ωBar (mem_univ (Sum.inl i₀)))
  dsimp [omegaBarTotal]
  positivity

/-- Under **Assumption 3**, the ensemble controllable-agent disturbance norm is bounded by
$\sqrt{P} \max_{v \in V} \overline{\omega}_v$. -/
theorem norm_ensembleAgentDisturbance_le [Nonempty Vq] {ωBar : Vq ⊕ Vp → ℝ}
    (hA3 : sys.Assumption3_DisturbanceBound ωBar) {t : ℝ} (ht : sys.t₀ ≤ t) :
    ‖ensembleAgentDisturbance (m := m) (res := res) sys t‖ ≤
      Real.sqrt (maxAgentTargetCount sys : ℝ) * univ.sup' univ_nonempty ωBar := by
  let Mω : ℝ := univ.sup' univ_nonempty ωBar
  obtain ⟨i₀⟩ := ‹Nonempty Vq›
  have hMω_nonneg : 0 ≤ Mω :=
    (hA3 (Sum.inl i₀)).2.1.le.trans (le_sup' ωBar (mem_univ (Sum.inl i₀)))
  have hω_le : ∀ i : Vq, ‖sys.ω (Sum.inl i) t‖ ≤ Mω := fun i ↦
    ((hA3 (Sum.inl i)).2.2 t ht).trans (le_sup' ωBar (mem_univ (Sum.inl i)))
  have hωq_sq : ‖ensembleAgentDisturbance (m := m) (res := res) sys t‖ ^ 2 ≤
      (maxAgentTargetCount sys : ℝ) * Mω ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [ensembleAgentDisturbance_apply]
    calc (∑ i : Vq, ‖sys.ω (Sum.inl i) t‖ ^ 2)
        ≤ ∑ _i : Vq, Mω ^ 2 :=
          sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hω_le i) 2
      _ = (Fintype.card Vq : ℝ) * Mω ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (maxAgentTargetCount sys : ℝ) * Mω ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (sq_nonneg Mω)
  change _ ≤ Real.sqrt (maxAgentTargetCount sys : ℝ) * Mω
  rw [← Real.sqrt_sq hMω_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hωq_sq

/-- Under **Assumption 3**, the ensemble target-agent disturbance norm is bounded by
$\sqrt{P} \max_{v \in V} \overline{\omega}_v$. -/
theorem norm_ensembleTargetDisturbance_le [Nonempty Vq] {ωBar : Vq ⊕ Vp → ℝ}
    (hA3 : sys.Assumption3_DisturbanceBound ωBar) {t : ℝ} (ht : sys.t₀ ≤ t) :
    ‖ensembleTargetDisturbance (m := m) (res := res) sys t‖ ≤
      Real.sqrt (maxAgentTargetCount sys : ℝ) * univ.sup' univ_nonempty ωBar := by
  let Mω : ℝ := univ.sup' univ_nonempty ωBar
  obtain ⟨i₀⟩ := ‹Nonempty Vq›
  have hMω_nonneg : 0 ≤ Mω :=
    (hA3 (Sum.inl i₀)).2.1.le.trans (le_sup' ωBar (mem_univ (Sum.inl i₀)))
  have hω_le : ∀ k : Vp, ‖sys.ω (Sum.inr k) t‖ ≤ Mω := fun k ↦
    ((hA3 (Sum.inr k)).2.2 t ht).trans (le_sup' ωBar (mem_univ (Sum.inr k)))
  have hωp_sq : ‖ensembleTargetDisturbance (m := m) (res := res) sys t‖ ^ 2 ≤
      (maxAgentTargetCount sys : ℝ) * Mω ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [ensembleTargetDisturbance_apply]
    calc (∑ k : Vp, ‖sys.ω (Sum.inr k) t‖ ^ 2)
        ≤ ∑ _k : Vp, Mω ^ 2 :=
          sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hω_le k) 2
      _ = (Fintype.card Vp : ℝ) * Mω ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (maxAgentTargetCount sys : ℝ) * Mω ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (sq_nonneg Mω)
  change _ ≤ Real.sqrt (maxAgentTargetCount sys : ℝ) * Mω
  rw [← Real.sqrt_sq hMω_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hωp_sq

/-- **Equation (19) (`\label{eq:DeltaBounds}`, Net Disturbance Norm Bound)**:
Under **Assumption 3** and **Assumption 6** (with $\lambda_{\min}\{\mathcal{H}\} > 0$), for all
$t \ge t_0$,
$$\|\Delta(t)\| \le
\left(1 + \frac{\sigma_{\max}\{B\}}{\lambda_{\min}\{\mathcal{H}\}}\right)
\sqrt{P} \max_{i \in V} \{\overline{\omega}_i\} = \overline{\omega}.$$ -/
theorem norm_netDisturbance_le_omegaBarTotal [Nonempty Vq] {ωBar : Vq ⊕ Vp → ℝ}
    (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    {t : ℝ} (ht : sys.t₀ ≤ t) :
    ‖netDisturbance (m := m) (res := res) sys G hA6 t‖ ≤
      omegaBarTotal (m := m) (res := res) sys G ωBar := by
  let F := SystemCellularSheaf sys m res
  let Mω : ℝ := univ.sup' univ_nonempty ωBar
  have hωq := norm_ensembleAgentDisturbance_le (m := m) (res := res) sys hA3 ht
  have hωp := norm_ensembleTargetDisturbance_le (m := m) (res := res) sys hA3 ht
  have h1 : ‖netDisturbance (m := m) (res := res) sys G hA6 t‖ ≤
      ‖harmonicTargetExtension G F hA6
        (ensembleTargetDisturbance (m := m) (res := res) sys t)‖ +
        ‖ensembleAgentDisturbance (m := m) (res := res) sys t‖ := by
    rw [netDisturbance_def]
    exact norm_sub_le _ _
  have h2 : ‖harmonicTargetExtension G F hA6
        (ensembleTargetDisturbance (m := m) (res := res) sys t)‖ ≤
      (sigmaMaxB G F / lambdaMinH G F) *
        ‖ensembleTargetDisturbance (m := m) (res := res) sys t‖ :=
    norm_harmonicTargetExtension_le G F hA6 hlam _
  have h3 : (sigmaMaxB G F / lambdaMinH G F) *
        ‖ensembleTargetDisturbance (m := m) (res := res) sys t‖ ≤
      (sigmaMaxB G F / lambdaMinH G F) *
        (Real.sqrt (maxAgentTargetCount sys : ℝ) * Mω) :=
    mul_le_mul_of_nonneg_left hωp (div_nonneg (sigmaMaxB_nonneg G F) hlam.le)
  have h4 : (sigmaMaxB G F / lambdaMinH G F) *
        (Real.sqrt (maxAgentTargetCount sys : ℝ) * Mω) +
        Real.sqrt (maxAgentTargetCount sys : ℝ) * Mω =
      omegaBarTotal (m := m) (res := res) sys G ωBar := by
    change _ = (1 + sigmaMaxB G F / lambdaMinH G F) *
      Real.sqrt (maxAgentTargetCount sys : ℝ) * Mω
    ring
  linarith

/-- **Effective Gain Constant**:
$$k_{\min} \triangleq \frac{1}{2} k_1 \lambda_{\min}\{\mathcal{H}\}.$$ -/
noncomputable def kMin (k₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * k₁ * lambdaMinH G (SystemCellularSheaf sys m res)

theorem kMin_def (k₁ : ℝ) :
    kMin (m := m) (res := res) sys G k₁ =
      (1 / 2 : ℝ) * k₁ * lambdaMinH G (SystemCellularSheaf sys m res) := rfl

theorem kMin_pos {k₁ : ℝ} (hk₁ : 0 < k₁)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res)) :
    0 < kMin (m := m) (res := res) sys G k₁ := by
  dsimp [kMin]
  positivity

/-- **Residual Excitation Constant**:
$$\mu \triangleq \frac{(\overline{f} + \overline{\omega})^2}
{2 k_1 \lambda_{\min}\{\mathcal{H}\}}.$$ -/
noncomputable def muConst [Nonempty Vq] (ωBar : Vq ⊕ Vp → ℝ) (fBar k₁ : ℝ) : ℝ :=
  (fBar + omegaBarTotal (m := m) (res := res) sys G ωBar) ^ 2 /
    (2 * k₁ * lambdaMinH G (SystemCellularSheaf sys m res))

theorem muConst_def [Nonempty Vq] (ωBar : Vq ⊕ Vp → ℝ) (fBar k₁ : ℝ) :
    muConst (m := m) (res := res) sys G ωBar fBar k₁ =
      (fBar + omegaBarTotal (m := m) (res := res) sys G ωBar) ^ 2 /
        (2 * k₁ * lambdaMinH G (SystemCellularSheaf sys m res)) := rfl

theorem muConst_eq_div_four_kMin [Nonempty Vq] (ωBar : Vq ⊕ Vp → ℝ) (fBar k₁ : ℝ) :
    muConst (m := m) (res := res) sys G ωBar fBar k₁ =
      (fBar + omegaBarTotal (m := m) (res := res) sys G ωBar) ^ 2 /
        (4 * kMin (m := m) (res := res) sys G k₁) := by
  dsimp [muConst, kMin]
  ring

theorem muConst_pos [Nonempty Vq] {ωBar : Vq ⊕ Vp → ℝ} {fBar k₁ : ℝ}
    (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hfBar : 0 ≤ fBar) (hk₁ : 0 < k₁)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res)) :
    0 < muConst (m := m) (res := res) sys G ωBar fBar k₁ := by
  have hω := omegaBarTotal_pos (m := m) (res := res) sys G hA3 hlam
  dsimp [muConst]
  positivity

/-- **State-Constraint Radius**:
$$\chi \triangleq \overline{\rho}^{-1}(k_{\min} - \lambda_V - \rho(0)),$$
using the canonical class-$\mathcal{K}_\infty$ inverse `ODE.classKInfInv`. -/
noncomputable def chiRadius (ρ : ℝ → ℝ) (k₁ lamV : ℝ) : ℝ :=
  ODE.classKInfInv (rhoBar ρ) (kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0)

theorem chiRadius_def (ρ : ℝ → ℝ) (k₁ lamV : ℝ) :
    chiRadius (m := m) (res := res) sys G ρ k₁ lamV =
      ODE.classKInfInv (rhoBar ρ) (kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0) := rfl

/-- **Ultimate Bound Radius**:
$$r_{\mathcal{U}} \triangleq \sqrt{\frac{\mu}{\lambda_V}}.$$ -/
noncomputable def ultimateRadius [Nonempty Vq] (ωBar : Vq ⊕ Vp → ℝ) (fBar k₁ lamV : ℝ) : ℝ :=
  Real.sqrt (muConst (m := m) (res := res) sys G ωBar fBar k₁ / lamV)

theorem ultimateRadius_def [Nonempty Vq] (ωBar : Vq ⊕ Vp → ℝ) (fBar k₁ lamV : ℝ) :
    ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV =
      Real.sqrt (muConst (m := m) (res := res) sys G ωBar fBar k₁ / lamV) := rfl

/-- **Equation (15) (`\label{eq:state space}`, Constrained State Region $\mathcal{D}$)**:
$$\mathcal{D} \triangleq \{\iota \in C^0(G_q; \mathcal{F}) : \|\iota\| \le \chi\}.$$ -/
def stateRegionD (ρ : ℝ → ℝ) (k₁ lamV : ℝ) :
    Set (C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :=
  {ι | ‖ι‖ ≤ chiRadius (m := m) (res := res) sys G ρ k₁ lamV}

/-- **Equation (16) (`\label{eq:initial conditions}`, Set of Initial Conditions $\mathcal{S}$)**:
$$\mathcal{S} \triangleq \left\{\iota \in C^0(G_q; \mathcal{F}) :
\|\iota\| \le \chi - \sqrt{\frac{\mu}{\lambda_V}}\right\}.$$ -/
def initialConditionSetS [Nonempty Vq] (ρ : ℝ → ℝ) (ωBar : Vq ⊕ Vp → ℝ)
    (fBar k₁ lamV : ℝ) :
    Set (C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :=
  {ι | ‖ι‖ ≤ chiRadius (m := m) (res := res) sys G ρ k₁ lamV -
    ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV}

/-- **Equation (17) (`\label{eq:equilibrium set}`, Uniform Ultimate Bound Set $\mathcal{U}$)**:
$$\mathcal{U} \triangleq \left\{\iota \in C^0(G_q; \mathcal{F}) :
\|\iota\| \le \sqrt{\frac{\mu}{\lambda_V}}\right\}.$$ -/
def ultimateBoundSetU [Nonempty Vq] (ωBar : Vq ⊕ Vp → ℝ) (fBar k₁ lamV : ℝ) :
    Set (C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :=
  {ι | ‖ι‖ ≤ ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV}

/-- **Sufficient Gain Condition of Theorem 1**:
$$k_{\min} > \rho\left(2 \sqrt{\frac{\mu}{\lambda_V}}\right) + \lambda_V.$$ -/
def SufficientGainCondition [Nonempty Vq] (ρ : ℝ → ℝ) (ωBar : Vq ⊕ Vp → ℝ)
    (fBar k₁ lamV : ℝ) : Prop :=
  ρ (2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) + lamV <
    kMin (m := m) (res := res) sys G k₁

theorem SufficientGainCondition_def [Nonempty Vq] (ρ : ℝ → ℝ) (ωBar : Vq ⊕ Vp → ℝ)
    (fBar k₁ lamV : ℝ) :
    SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV ↔
      ρ (2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) + lamV <
        kMin (m := m) (res := res) sys G k₁ := Iff.rfl

theorem sufficientGainCondition_of_lt [Nonempty Vq] {ρ : ℝ → ℝ}
    {ωBar : Vq ⊕ Vp → ℝ} {fBar k₁ lamV : ℝ}
    (h : ρ (2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) + lamV <
      kMin (m := m) (res := res) sys G k₁) :
    SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV :=
  h

/-- Under the sufficient gain condition $k_{\min} > \rho(2 \sqrt{\mu / \lambda_V}) + \lambda_V$
and $\overline{\rho} \in \mathcal{K}_\infty$, one has $2 \sqrt{\mu / \lambda_V} < \chi$, hence
$0 < \sqrt{\mu / \lambda_V} < \chi - \sqrt{\mu / \lambda_V} < \chi$. -/
theorem two_mul_ultimateRadius_lt_chiRadius [Nonempty Vq] {ρ : ℝ → ℝ}
    (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {ωBar : Vq ⊕ Vp → ℝ} {fBar k₁ lamV : ℝ}
    (hgain : SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV) :
    2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV <
      chiRadius (m := m) (res := res) sys G ρ k₁ lamV := by
  let rU := ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV
  have hrU_nonneg : 0 ≤ 2 * rU := by
    dsimp [rU, ultimateRadius]
    positivity
  have hρ_sub : rhoBar ρ (2 * rU) <
      kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0 := by
    dsimp [SufficientGainCondition, rhoBar, rU] at hgain ⊢
    linarith
  have hy_nonneg : 0 ≤ kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0 :=
    le_trans (hρBar.isClassK.nonneg hrU_nonneg) hρ_sub.le
  exact (lt_classKInfInv_iff hρBar hrU_nonneg hy_nonneg).mpr hρ_sub

/-- **Theorem 1 Set Inclusions and Nonemptiness** (Section V, end of proof of Theorem 1):
Under the sufficient gain condition $k_{\min} > \rho(2 \sqrt{\mu / \lambda_V}) + \lambda_V$,
$\overline{\rho} \in \mathcal{K}_\infty$, and $\lambda_V > 0$, the sets
$\mathcal{U}, \mathcal{S}, \mathcal{D}$ satisfy
$\mathcal{U} \subset \mathcal{S} \subset \mathcal{D}$ and $\mathcal{S} \neq \varnothing$
(with strictly positive radius $\chi - \sqrt{\mu / \lambda_V} > 0$). -/
theorem set_inclusions_U_S_D [Nonempty Vq]
    [Nontrivial (C0 (agentSubsheaf (SystemCellularSheaf sys m res)))]
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {ωBar : Vq ⊕ Vp → ℝ} {fBar k₁ lamV : ℝ}
    (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hfBar : 0 ≤ fBar) (hk₁ : 0 < k₁) (hlamV : 0 < lamV)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    (hgain : SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV) :
    0 < chiRadius (m := m) (res := res) sys G ρ k₁ lamV -
        ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV ∧
      (initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV).Nonempty ∧
      ultimateBoundSetU (m := m) (res := res) sys G ωBar fBar k₁ lamV ⊂
        initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV ∧
      initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV ⊂
        stateRegionD (m := m) (res := res) sys G ρ k₁ lamV := by
  let rU := ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV
  let χ := chiRadius (m := m) (res := res) sys G ρ k₁ lamV
  have hμ_pos := muConst_pos (m := m) (res := res) sys G hA3 hfBar hk₁ hlam
  have hrU_pos : 0 < rU := Real.sqrt_pos.mpr (div_pos hμ_pos hlamV)
  have h2lt : 2 * rU < χ :=
    two_mul_ultimateRadius_lt_chiRadius (m := m) (res := res) sys G hρBar hgain
  have hrad_pos : 0 < χ - rU := by linarith
  have hU_sub_S : ultimateBoundSetU (m := m) (res := res) sys G ωBar fBar k₁ lamV ⊆
      initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV :=
    fun e (he : ‖e‖ ≤ rU) ↦ (by linarith : ‖e‖ ≤ χ - rU)
  have hS_sub_D : initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV ⊆
      stateRegionD (m := m) (res := res) sys G ρ k₁ lamV :=
    fun e (he : ‖e‖ ≤ χ - rU) ↦ (by linarith : ‖e‖ ≤ χ)
  obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (E :=
    C0 (agentSubsheaf (SystemCellularSheaf sys m res))).mpr zero_le_one
  have hu_norm : ‖u‖ = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hu
    exact hu
  have h0_mem : (0 : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) ∈
      initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV := by
    change ‖(0 : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))‖ ≤ χ - rU
    rw [norm_zero]
    exact hrad_pos.le
  refine ⟨hrad_pos, ⟨0, h0_mem⟩, ⟨hU_sub_S, ?_⟩, ⟨hS_sub_D, ?_⟩⟩
  · intro hSU
    let v := (χ - rU) • u
    have hv_norm : ‖v‖ = χ - rU := by
      rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hu_norm, mul_one]
    have hvS : v ∈ initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV :=
      hv_norm.le
    have hvU : ‖v‖ ≤ rU := hSU hvS
    linarith
  · intro hDS
    let w := χ • u
    have hw_norm : ‖w‖ = χ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
    have hwD : w ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV := hw_norm.le
    have hwS : ‖w‖ ≤ χ - rU := hDS hwD
    linarith

/-! ### 4. Proof of Theorem 1: Equations (18), (20)–(24), Interior Trapping, and Convergence -/

/-- **Equations (12)–(13) (`\label{eq:IVP}`, `\label{eq:CLES}`, Closed-Loop Error IVP on
$[t_0, T)$)**:
A trajectory $\mathbf{e} : \mathbb{R} \to C^0(G_q; \mathcal{F})$ satisfies the closed-loop error
initial value problem on $[t_0, T)$ with initial state $\mathbf{e}_0$ if $\mathbf{e}$ is
continuous on $[t_0, T)$, $\mathbf{e}(t_0) = \mathbf{e}_0$, and
$\dot{\mathbf{e}}(t) = h(\mathbf{e}(t), t)$ for all $t \in [t_0, T)$. -/
def SatisfiesClosedLoopIVPOn
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) (T : ℝ)
    (e : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res))) : Prop :=
  ContinuousOn e (Ico sys.t₀ T) ∧
    e sys.t₀ = e₀ ∧
    ∀ t ∈ Ico sys.t₀ T,
      HasDerivWithinAt e (closedLoopErrorVectorField sys G hA6 k₁ p t (e t)) (Ici t) t

/-- Global closed-loop error IVP on $[t_0, \infty)$. -/
def SatisfiesClosedLoopIVP
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (e : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res))) : Prop :=
  ContinuousOn e (Ici sys.t₀) ∧
    e sys.t₀ = e₀ ∧
    ∀ t ≥ sys.t₀,
      HasDerivWithinAt e (closedLoopErrorVectorField sys G hA6 k₁ p t (e t)) (Ici t) t

/-- **Equation (18) (`\label{eq:vDot}`, Time Derivative of the Lyapunov Function)**:
Along any trajectory $\mathbf{e}(t)$ of the closed-loop error IVP Eq. (12)–(13),
$$\frac{\mathrm{d}}{\mathrm{d}t} V(\mathbf{e}(t)) =
-k_1 \langle \mathbf{e}(t), \mathcal{H} \mathbf{e}(t) \rangle +
\langle \mathbf{e}(t), f_B(\mathbf{p}(t), t) \rangle +
\langle \mathbf{e}(t), \tilde{f}(\mathbf{e}(t), \mathbf{p}(t), t) \rangle +
\langle \mathbf{e}(t), \Delta(t) \rangle.$$ -/
theorem hasDerivWithinAt_lyapunovV
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    {e : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res))} {t : ℝ}
    (he : HasDerivWithinAt e (closedLoopErrorVectorField sys G hA6 k₁ p t (e t)) (Ici t) t) :
    let F := SystemCellularSheaf sys m res
    HasDerivWithinAt (fun τ ↦ lyapunovV (e τ))
      (-k₁ * ⟪e t, totalAgentInteractionMap G F (e t)⟫ +
        ⟪e t, dynamicsDiscrepancy sys G hA6 (p t) t⟫ +
        ⟪e t, driftMismatch sys G hA6 (e t) (p t) t⟫ +
        ⟪e t, netDisturbance sys G hA6 t⟫)
      (Ici t) t := by
  intro F
  have hnorm_sq := ODE.hasDerivWithinAt_norm_sq he
  have hV : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ‖e τ‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * ⟪e t, closedLoopErrorVectorField sys G hA6 k₁ p t (e t)⟫))
      (Ici t) t :=
    hnorm_sq.const_mul (1 / 2 : ℝ)
  refine hV.congr_deriv ?_
  rw [closedLoopErrorVectorField_def, inner_add_right, inner_add_right, inner_add_right,
    inner_neg_right, inner_smul_right]
  ring

/-- **Equation (20) (`\label{eq:vDot-1}`, First Upper Bound on $\dot{V}$)**:
$$\begin{aligned}
\dot{V}(\mathbf{e}(t)) &\le -k_1 \lambda_{\min}\{\mathcal{H}\} \|\mathbf{e}(t)\|^2 +
\rho(\|\mathbf{e}(t)\|) \|\mathbf{e}(t)\|^2 +
(\overline{f} + \overline{\omega}) \|\mathbf{e}(t)\|.
\end{aligned}$$ -/
theorem lyapunovDeriv_le_vDot1 [Nonempty Vq]
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    {fBar : ℝ} (hA7 : Assumption7_BoundedDifference sys G hA6 fBar)
    (ρ : ℝ → ℝ) {k₁ : ℝ} (hk₁ : 0 < k₁)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    {t : ℝ} (ht : sys.t₀ ≤ t)
    (e : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (hmod : ‖driftMismatch sys G hA6 e (p t) t‖ ≤ ρ ‖e‖ * ‖e‖) :
    let F := SystemCellularSheaf sys m res
    (-k₁) * ⟪e, totalAgentInteractionMap G F e⟫ +
      ⟪e, dynamicsDiscrepancy sys G hA6 (p t) t⟫ +
      ⟪e, driftMismatch sys G hA6 e (p t) t⟫ +
      ⟪e, netDisturbance sys G hA6 t⟫ ≤
      (-k₁) * lambdaMinH G F * ‖e‖ ^ 2 +
        ρ ‖e‖ * ‖e‖ ^ 2 +
        (fBar + omegaBarTotal (m := m) (res := res) sys G ωBar) * ‖e‖ := by
  intro F
  have hray := lambdaMinH_mul_norm_sq_le_inner G F e
  have h1 : (-k₁) * ⟪e, totalAgentInteractionMap G F e⟫ ≤
      (-k₁) * lambdaMinH G F * ‖e‖ ^ 2 := by
    nlinarith
  have h2 : ⟪e, dynamicsDiscrepancy sys G hA6 (p t) t⟫ ≤ fBar * ‖e‖ := by
    calc ⟪e, dynamicsDiscrepancy sys G hA6 (p t) t⟫
        ≤ ‖e‖ * ‖dynamicsDiscrepancy sys G hA6 (p t) t‖ := real_inner_le_norm _ _
      _ ≤ ‖e‖ * fBar := mul_le_mul_of_nonneg_left (hA7.2 (p t) t ht) (norm_nonneg e)
      _ = fBar * ‖e‖ := mul_comm _ _
  have h3 : ⟪e, driftMismatch sys G hA6 e (p t) t⟫ ≤ ρ ‖e‖ * ‖e‖ ^ 2 := by
    calc ⟪e, driftMismatch sys G hA6 e (p t) t⟫
        ≤ ‖e‖ * ‖driftMismatch sys G hA6 e (p t) t‖ := real_inner_le_norm _ _
      _ ≤ ‖e‖ * (ρ ‖e‖ * ‖e‖) := mul_le_mul_of_nonneg_left hmod (norm_nonneg e)
      _ = ρ ‖e‖ * ‖e‖ ^ 2 := by ring
  have h4 : ⟪e, netDisturbance sys G hA6 t⟫ ≤
      omegaBarTotal (m := m) (res := res) sys G ωBar * ‖e‖ := by
    calc ⟪e, netDisturbance sys G hA6 t⟫
        ≤ ‖e‖ * ‖netDisturbance sys G hA6 t‖ := real_inner_le_norm _ _
      _ ≤ ‖e‖ * omegaBarTotal (m := m) (res := res) sys G ωBar :=
          mul_le_mul_of_nonneg_left
            (norm_netDisturbance_le_omegaBarTotal sys G hA3 hA6 hlam ht) (norm_nonneg e)
      _ = omegaBarTotal (m := m) (res := res) sys G ωBar * ‖e‖ := mul_comm _ _
  linarith

/-- **Equation (21) (`\label{eq:vDot-2}`, Completing-the-Square Bound on $\dot{V}$)**:
$$-k_1 \lambda_{\min}\{\mathcal{H}\} \|\mathbf{e}\|^2 + \rho(\|\mathbf{e}\|) \|\mathbf{e}\|^2 +
(\overline{f} + \overline{\omega}) \|\mathbf{e}\| \le
-\bigl(k_{\min} - \rho(\|\mathbf{e}\|)\bigr) \|\mathbf{e}\|^2 + \mu.$$ -/
theorem lyapunovDeriv_le_vDot2 [Nonempty Vq] (ωBar : Vq ⊕ Vp → ℝ)
    (ρ : ℝ → ℝ) (fBar : ℝ) {k₁ : ℝ} (hk₁ : 0 < k₁)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    (e : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :
    let F := SystemCellularSheaf sys m res
    (-k₁) * lambdaMinH G F * ‖e‖ ^ 2 +
      ρ ‖e‖ * ‖e‖ ^ 2 +
      (fBar + omegaBarTotal (m := m) (res := res) sys G ωBar) * ‖e‖ ≤
      -(kMin (m := m) (res := res) sys G k₁ - ρ ‖e‖) * ‖e‖ ^ 2 +
        muConst (m := m) (res := res) sys G ωBar fBar k₁ := by
  intro F
  let km := kMin (m := m) (res := res) sys G k₁
  let C := fBar + omegaBarTotal (m := m) (res := res) sys G ωBar
  have hkm_pos : 0 < km := kMin_pos (m := m) (res := res) sys G hk₁ hlam
  have hkm_ne : km ≠ 0 := hkm_pos.ne'
  have hsq : 0 ≤ (2 * km * ‖e‖ - C) ^ 2 / (4 * km) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hid :
      -(km - ρ ‖e‖) * ‖e‖ ^ 2 + muConst (m := m) (res := res) sys G ωBar fBar k₁ -
        ((-k₁) * lambdaMinH G F * ‖e‖ ^ 2 + ρ ‖e‖ * ‖e‖ ^ 2 + C * ‖e‖) =
        (2 * km * ‖e‖ - C) ^ 2 / (4 * km) := by
    rw [muConst_eq_div_four_kMin]
    dsimp [km, kMin, C]
    field_simp [hkm_ne, hk₁.ne', hlam.ne']
    ring
  linarith

/-- **Equation (22) (`\label{eq:vDot-5}`, Linear Lyapunov Differential Inequality on
$\mathcal{D}$)**:
Whenever $\mathbf{e} \in \mathcal{D}$ ($\|\mathbf{e}\| \le \chi =
\overline{\rho}^{-1}(k_{\min} - \lambda_V - \rho(0))$),
$$-\bigl(k_{\min} - \rho(\|\mathbf{e}\|)\bigr) \|\mathbf{e}\|^2 + \mu \le
-2 \lambda_V V(\mathbf{e}) + \mu.$$ -/
theorem lyapunovDeriv_le_vDot5 (ωBar : Vq ⊕ Vp → ℝ) [Nonempty Vq]
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ)) (fBar k₁ lamV : ℝ)
    (hy : 0 ≤ kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0)
    {e : C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    (heD : e ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV) :
    -(kMin (m := m) (res := res) sys G k₁ - ρ ‖e‖) * ‖e‖ ^ 2 +
      muConst (m := m) (res := res) sys G ωBar fBar k₁ ≤
      -2 * lamV * lyapunovV e + muConst (m := m) (res := res) sys G ωBar fBar k₁ := by
  have hρ_le : rhoBar ρ ‖e‖ ≤
      kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0 :=
    (ODE.le_classKInfInv_iff hρBar (norm_nonneg e) hy).mp heD
  have hrate : lamV ≤ kMin (m := m) (res := res) sys G k₁ - ρ ‖e‖ := by
    dsimp [rhoBar] at hρ_le
    linarith
  have h2V : -2 * lamV * lyapunovV e = -lamV * ‖e‖ ^ 2 := by
    rw [lyapunovV_def]
    ring
  rw [h2V]
  nlinarith [sq_nonneg ‖e‖]

/-- **Equations (23)–(24) (`\label{eq:vsol}`, `\label{eq: final bound}`, Grönwall–Bellman Bound on
$[t_0, t]$ inside $\mathcal{D}$)**:
If $\mathbf{e}$ solves the closed-loop error IVP on $[t_0, T)$ and
$\mathbf{e}(\tau) \in \mathcal{D}$ for all $\tau \in [t_0, t]$ (where $t \in [t_0, T)$), then
$$V(\mathbf{e}(t)) \le e^{-2 \lambda_V (t - t_0)} V(\mathbf{e}_0) +
\frac{\mu}{2 \lambda_V} \bigl(1 - e^{-2 \lambda_V (t - t_0)}\bigr)$$
and
$$\|\mathbf{e}(t)\| \le \sqrt{e^{-2 \lambda_V (t - t_0)} \|\mathbf{e}_0\|^2 +
\frac{\mu}{\lambda_V} \bigl(1 - e^{-2 \lambda_V (t - t_0)}\bigr)}.$$ -/
theorem lyapunovV_and_norm_le_exp_bound_on_Icc [Nonempty Vq]
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    {fBar : ℝ} (hA7 : Assumption7_BoundedDifference sys G hA6 fBar)
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {k₁ lamV T : ℝ} (hk₁ : 0 < k₁) (hlamV : 0 < lamV)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    (hy : 0 ≤ kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0)
    (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    {e : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    (hivp : SatisfiesClosedLoopIVPOn sys G hA6 k₁ p e₀ T e)
    (hmod : ∀ τ ∈ Ico sys.t₀ T, ‖driftMismatch sys G hA6 (e τ) (p τ) τ‖ ≤ ρ ‖e τ‖ * ‖e τ‖)
    {t : ℝ} (ht : t ∈ Ico sys.t₀ T)
    (hD : ∀ τ ∈ Icc sys.t₀ t, e τ ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV) :
    let μ := muConst (m := m) (res := res) sys G ωBar fBar k₁
    lyapunovV (e t) ≤
      Real.exp (-2 * lamV * (t - sys.t₀)) * lyapunovV e₀ +
        (μ / (2 * lamV)) * (1 - Real.exp (-2 * lamV * (t - sys.t₀))) ∧
    ‖e t‖ ≤ Real.sqrt (Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
      (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀)))) := by
  intro μ
  let F := SystemCellularSheaf sys m res
  let V : ℝ → ℝ := fun τ ↦ lyapunovV (e τ)
  let V' : ℝ → ℝ := fun τ ↦
    -k₁ * ⟪e τ, totalAgentInteractionMap G F (e τ)⟫ +
      ⟪e τ, dynamicsDiscrepancy sys G hA6 (p τ) τ⟫ +
      ⟪e τ, driftMismatch sys G hA6 (e τ) (p τ) τ⟫ +
      ⟪e τ, netDisturbance sys G hA6 τ⟫
  have hsub : Icc sys.t₀ t ⊆ Ico sys.t₀ T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hV_cont : ContinuousOn V (Icc sys.t₀ t) := by
    have he_cont : ContinuousOn e (Icc sys.t₀ t) := hivp.1.mono hsub
    exact continuousOn_const.mul (he_cont.norm.pow 2)
  have hV_deriv : ∀ τ ∈ Ico sys.t₀ t, HasDerivWithinAt V (V' τ) (Ici τ) τ := fun τ hτ ↦
    hasDerivWithinAt_lyapunovV sys G hA6 k₁ p (hivp.2.2 τ (hsub (Ico_subset_Icc_self hτ)))
  have hV_le : ∀ τ ∈ Ico sys.t₀ t, V' τ ≤ -(2 * lamV) * V τ + μ := fun τ hτ ↦ by
    have hτ_Icc := Ico_subset_Icc_self hτ
    have h1 := lyapunovDeriv_le_vDot1 sys G hA6 hA3 hA7 ρ hk₁ hlam p hτ.1 (e τ)
      (hmod τ (hsub hτ_Icc))
    have h2 := lyapunovDeriv_le_vDot2 sys G ωBar ρ fBar hk₁ hlam (e τ)
    have h3 := lyapunovDeriv_le_vDot5 sys G ωBar hρBar fBar k₁ lamV hy (hD τ hτ_Icc)
    dsimp only [V', V]
    linarith
  have h2lamV : 0 < 2 * lamV := by positivity
  have hW_cont : ContinuousOn (fun τ ↦ V τ - μ / (2 * lamV)) (Icc sys.t₀ t) :=
    hV_cont.sub continuousOn_const
  have hW_deriv : ∀ τ ∈ Ico sys.t₀ t,
      HasDerivWithinAt (fun τ ↦ V τ - μ / (2 * lamV)) (V' τ) (Ici τ) τ :=
    fun τ hτ ↦ (hV_deriv τ hτ).sub_const (μ / (2 * lamV))
  have hW_le : ∀ τ ∈ Ico sys.t₀ t, V' τ ≤ -(2 * lamV) * (V τ - μ / (2 * lamV)) := fun τ hτ ↦ by
    have hc : -(2 * lamV) * (V τ - μ / (2 * lamV)) = -(2 * lamV) * V τ + μ := by
      field_simp [h2lamV.ne']
      ring
    linarith [hV_le τ hτ]
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le
    ⟨ht.1, le_rfl⟩
  dsimp only [V] at hgr
  rw [hivp.2.1] at hgr
  have hV_bound : lyapunovV (e t) ≤
      Real.exp (-2 * lamV * (t - sys.t₀)) * lyapunovV e₀ +
        (μ / (2 * lamV)) * (1 - Real.exp (-2 * lamV * (t - sys.t₀))) := by
    have hexp : Real.exp (-(2 * lamV * (t - sys.t₀))) = Real.exp (-2 * lamV * (t - sys.t₀)) := by
      ring_nf
    rw [hexp] at hgr
    linarith
  refine ⟨hV_bound, ?_⟩
  have hnorm_sq : ‖e t‖ ^ 2 ≤
      Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
        (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀))) := by
    have hmul := mul_le_mul_of_nonneg_left hV_bound zero_le_two
    dsimp [lyapunovV] at hmul
    have halg :
        2 * (Real.exp (-2 * lamV * (t - sys.t₀)) * (1 / 2 * ‖e₀‖ ^ 2) +
          μ / (2 * lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀)))) =
        Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
          (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀))) := by
      field_simp [hlamV.ne']
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (e t))]
  exact Real.sqrt_le_sqrt hnorm_sq

/-- **Strict Interior Trapping Estimate** (Section V, lines 584–589):
For any initial error $\mathbf{e}_0 \in \mathcal{S}$
($\|\mathbf{e}_0\| \le \chi - \sqrt{\mu / \lambda_V}$) and any $t \ge t_0$, under the sufficient
gain condition,
$$\sqrt{e^{-2 \lambda_V (t - t_0)} \|\mathbf{e}_0\|^2 +
\frac{\mu}{\lambda_V} \bigl(1 - e^{-2 \lambda_V (t - t_0)}\bigr)} < \chi.$$ -/
theorem exp_tracking_bound_lt_chiRadius [Nonempty Vq]
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    {fBar k₁ lamV : ℝ} (hfBar : 0 ≤ fBar) (hk₁ : 0 < k₁) (hlamV : 0 < lamV)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    (hgain : SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    {e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    (he₀ : e₀ ∈ initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    {t : ℝ} (ht : sys.t₀ ≤ t) :
    let μ := muConst (m := m) (res := res) sys G ωBar fBar k₁
    Real.sqrt (Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
      (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀)))) <
      chiRadius (m := m) (res := res) sys G ρ k₁ lamV := by
  intro μ
  let χ := chiRadius (m := m) (res := res) sys G ρ k₁ lamV
  let rU := ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV
  have hμ_pos := muConst_pos (m := m) (res := res) sys G hA3 hfBar hk₁ hlam
  have hrU_pos : 0 < rU := Real.sqrt_pos.mpr (div_pos hμ_pos hlamV)
  have hrU_sq : rU ^ 2 = μ / lamV := Real.sq_sqrt (div_nonneg hμ_pos.le hlamV.le)
  have h2lt : 2 * rU < χ :=
    two_mul_ultimateRadius_lt_chiRadius (m := m) (res := res) sys G hρBar hgain
  have hχ_pos : 0 < χ := by linarith
  have hrad_pos : 0 < χ - rU := by linarith
  have he₀_sq : ‖e₀‖ ^ 2 ≤ (χ - rU) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg e₀) he₀ 2
  have hexp_pos : 0 < Real.exp (-2 * lamV * (t - sys.t₀)) := Real.exp_pos _
  have hexp_le_one : Real.exp (-2 * lamV * (t - sys.t₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h1m_le_one : 1 - Real.exp (-2 * lamV * (t - sys.t₀)) ≤ 1 := by linarith
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-2 * lamV * (t - sys.t₀)) := by linarith
  have hinside_lt :
      Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
        (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀))) < χ ^ 2 := by
    calc Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
          (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀)))
        ≤ 1 * (χ - rU) ^ 2 + rU ^ 2 * 1 := by
          rw [← hrU_sq]
          exact add_le_add
            (mul_le_mul hexp_le_one he₀_sq (sq_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left h1m_le_one (sq_nonneg rU))
      _ = χ ^ 2 - 2 * rU * (χ - rU) := by ring
      _ < χ ^ 2 := by nlinarith
  change _ < χ
  rw [← Real.sqrt_sq hχ_pos.le]
  exact Real.sqrt_lt_sqrt (add_nonneg (mul_nonneg hexp_pos.le (sq_nonneg _))
    (mul_nonneg (div_nonneg hμ_pos.le hlamV.le) h1m_nonneg)) hinside_lt

/-- **Maximal-Interval Contradiction Trapping** (Section V, lines 550–597):
For any initial state $\mathbf{e}_0 \in \mathcal{S}$ and any solution
$\mathbf{e} : \mathbb{R} \to C^0(G_q; \mathcal{F})$ of the closed-loop error IVP Eq. (12)–(13) on
$[t_0, T_{\max})$, the trajectory remains strictly in the interior of $\mathcal{D}$
($\|\mathbf{e}(t)\| < \chi$, hence $\mathbf{e}(t) \in \mathcal{D}$) and satisfies the exponential
decay estimate Eq. (24) for all $t \in [t_0, T_{\max})$. -/
theorem maximal_interval_interior_trapping_and_bound [Nonempty Vq]
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    {fBar : ℝ} (hA7 : Assumption7_BoundedDifference sys G hA6 fBar)
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {k₁ lamV Tmax : ℝ} (hk₁ : 0 < k₁) (hlamV : 0 < lamV)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    (hgain : SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    {e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    (he₀ : e₀ ∈ initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    {e : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    (hivp : SatisfiesClosedLoopIVPOn sys G hA6 k₁ p e₀ Tmax e)
    (hmod : ∀ τ ∈ Ico sys.t₀ Tmax,
      ‖driftMismatch sys G hA6 (e τ) (p τ) τ‖ ≤ ρ ‖e τ‖ * ‖e τ‖) :
    let μ := muConst (m := m) (res := res) sys G ωBar fBar k₁
    ∀ t ∈ Ico sys.t₀ Tmax,
      ‖e t‖ < chiRadius (m := m) (res := res) sys G ρ k₁ lamV ∧
      e t ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV ∧
      ‖e t‖ ≤ Real.sqrt (Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
        (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀)))) := by
  intro μ t ht
  let χ := chiRadius (m := m) (res := res) sys G ρ k₁ lamV
  let rU := ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV
  have hμ_pos := muConst_pos (m := m) (res := res) sys G hA3 hA7.1 hk₁ hlam
  have hrU_pos : 0 < rU := Real.sqrt_pos.mpr (div_pos hμ_pos hlamV)
  have h2lt : 2 * rU < χ :=
    two_mul_ultimateRadius_lt_chiRadius (m := m) (res := res) sys G hρBar hgain
  have hy : 0 ≤ kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0 := by
    have hrU_nonneg : 0 ≤ 2 * rU := by positivity
    have hρ_sub : rhoBar ρ (2 * rU) <
        kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0 := by
      dsimp [SufficientGainCondition, rhoBar, rU] at hgain ⊢
      linarith
    exact le_trans (hρBar.isClassK.nonneg hrU_nonneg) hρ_sub.le
  have hD_all : ∀ τ ∈ Icc sys.t₀ t,
      e τ ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨τ₁, hτ₁_Icc, hτ₁_notMem⟩
    have hτ₁_gt : χ < ‖e τ₁‖ := not_le.mp hτ₁_notMem
    let Bset : Set ℝ := {s ∈ Icc sys.t₀ τ₁ | χ ≤ ‖e s‖}
    have hsub_τ₁ : Icc sys.t₀ τ₁ ⊆ Ico sys.t₀ Tmax :=
      fun s hs ↦ ⟨hs.1, hs.2.trans_lt (hτ₁_Icc.2.trans_lt ht.2)⟩
    have hg_cont : ContinuousOn (fun s ↦ ‖e s‖) (Icc sys.t₀ τ₁) :=
      (hivp.1.mono hsub_τ₁).norm
    have hB_closed : IsClosed Bset :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sInf Bset
    have htstar_mem : tstar ∈ Bset :=
      hB_closed.csInf_mem ⟨τ₁, ⟨hτ₁_Icc.1, le_rfl⟩, hτ₁_gt.le⟩
        ⟨sys.t₀, fun _ hs ↦ hs.1.1⟩
    have htstar_Ico : tstar ∈ Ico sys.t₀ Tmax := hsub_τ₁ htstar_mem.1
    have hD_tstar : ∀ s ∈ Icc sys.t₀ tstar,
        e s ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV := by
      intro s hs
      rcases hs.2.eq_or_lt with rfl | hslt
      · have hlt_all : ∀ u ∈ Ico sys.t₀ tstar, ‖e u‖ < χ := fun u hu ↦ by
          by_contra hge
          exact (not_le_of_gt hu.2)
            (csInf_le ⟨sys.t₀, fun _ h ↦ h.1.1⟩
              ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
        rcases htstar_mem.1.1.eq_or_lt with heq0 | hgt0
        · rw [← heq0, hivp.2.1]
          have he₀_le : ‖e₀‖ ≤ χ - rU := he₀
          change ‖e₀‖ ≤ χ
          linarith
        · have hcont_left : ContinuousWithinAt (fun u ↦ ‖e u‖) (Ico sys.t₀ tstar) tstar :=
            (hg_cont tstar htstar_mem.1).mono
              (fun u hu ↦ ⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩)
          have : (𝓝[Ico sys.t₀ tstar] tstar).NeBot := by
            rw [nhdsWithin_Ico_eq_nhdsLT hgt0]
            infer_instance
          exact le_of_tendsto hcont_left
            (eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_all u hu).le)
      · by_contra hgt
        exact (not_le_of_gt hslt)
          (csInf_le ⟨sys.t₀, fun _ h ↦ h.1.1⟩
            ⟨⟨hs.1, hslt.le.trans htstar_mem.1.2⟩, (not_le.mp hgt).le⟩)
    have hbound_tstar :=
      (lyapunovV_and_norm_le_exp_bound_on_Icc sys G hA6 hA3 hA7 hρBar hk₁ hlamV hlam hy p e₀ hivp
        hmod htstar_Ico hD_tstar).2
    have hstrict_tstar :=
      exp_tracking_bound_lt_chiRadius sys G hA3 hA7.1 hk₁ hlamV hlam hρBar hgain he₀
        htstar_mem.1.1
    linarith [htstar_mem.2]
  have hbound :=
    (lyapunovV_and_norm_le_exp_bound_on_Icc sys G hA6 hA3 hA7 hρBar hk₁ hlamV hlam hy p e₀ hivp
      hmod ht hD_all).2
  have hstrict :=
    exp_tracking_bound_lt_chiRadius sys G hA3 hA7.1 hk₁ hlamV hlam hρBar hgain he₀ ht.1
  exact ⟨hbound.trans_lt hstrict, hD_all t ⟨ht.1, le_rfl⟩, hbound⟩

/-- **Theorem 1 (`\label{thm:}`, Exponential Convergence of Tracking Error to $\mathcal{U}$)**:
Consider the dynamical system described by Eq. (1) and Eq. (2). Under the standing assumptions
(**Assumptions 2, 3, 6, 7** and drift-mismatch modulus $\rho$ with
$\overline{\rho} \in \mathcal{K}_\infty$) and the sufficient gain condition
$k_{\min} > \rho\bigl(2 \sqrt{\frac{\mu}{\lambda_V}}\bigr) + \lambda_V$, for any trajectory
$(\mathbf{q}(t), \mathbf{p}(t))$ of Eqs. (1)–(2) under the decentralized controller Eq. (4)/(10)
with initial tracking error $\mathbf{e}(t_0) \in \mathcal{S}$:
1. $\mathcal{U} \subset \mathcal{S} \subset \mathcal{D}$ and $\mathcal{S} \neq \varnothing$;
2. The tracking error $\mathbf{e}(t) = \mathbf{q}^*(\mathbf{p}(t)) - \mathbf{q}(t)$ satisfies the
   closed-loop error IVP Eq. (12)–(13) on $[t_0, \infty)$ and remains in the interior of
   $\mathcal{D}$ ($\|\mathbf{e}(t)\| < \chi$, so $\mathbf{e}(t) \in \mathcal{D}$) for all
   $t \ge t_0$;
3. $\mathbf{e}$ semi-globally uniformly exponentially converges to $\mathcal{U}$ with the estimate
   $$\|\mathbf{e}(t)\| \le \sqrt{e^{-2 \lambda_V (t - t_0)} \|\mathbf{e}(t_0)\|^2 +
   \frac{\mu}{\lambda_V} \bigl(1 - e^{-2 \lambda_V (t - t_0)}\bigr)}$$
   for all $t \ge t_0$. -/
theorem theorem1_exponential_tracking_convergence [Nonempty Vq]
    [Nontrivial (C0 (agentSubsheaf (SystemCellularSheaf sys m res)))]
    (hA2 : sys.Assumption2_ControlEffectiveness)
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {fBar : ℝ} (hA7 : Assumption7_BoundedDifference sys G hA6 fBar)
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {k₁ lamV : ℝ} (hk₁ : 0 < k₁) (hlamV : 0 < lamV)
    (hgain : SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    (q : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (hq : ∀ t ≥ sys.t₀,
      HasDerivWithinAt q
        (ensembleAgentDrift sys (q t) t +
          blkDiagG sys (q t) t (ensembleControlInput sys G hA6 k₁ (q t) (p t) t) +
          ensembleAgentDisturbance sys t)
        (Ici sys.t₀) t)
    (hp : ∀ t ≥ sys.t₀,
      HasDerivWithinAt p
        (ensembleTargetDrift sys (p t) t + ensembleTargetDisturbance sys t)
        (Ici sys.t₀) t)
    (he₀ : trackingError G (SystemCellularSheaf sys m res) hA6 (q sys.t₀) (p sys.t₀) ∈
      initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    (hmod : ∀ τ ≥ sys.t₀,
      ‖driftMismatch sys G hA6
        (trackingError G (SystemCellularSheaf sys m res) hA6 (q τ) (p τ)) (p τ) τ‖ ≤
        ρ ‖trackingError G (SystemCellularSheaf sys m res) hA6 (q τ) (p τ)‖ *
          ‖trackingError G (SystemCellularSheaf sys m res) hA6 (q τ) (p τ)‖) :
    let F := SystemCellularSheaf sys m res
    let e := fun τ ↦ trackingError G F hA6 (q τ) (p τ)
    let e₀ := e sys.t₀
    let μ := muConst (m := m) (res := res) sys G ωBar fBar k₁
    (ultimateBoundSetU (m := m) (res := res) sys G ωBar fBar k₁ lamV ⊂
      initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV ∧
      initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV ⊂
        stateRegionD (m := m) (res := res) sys G ρ k₁ lamV) ∧
    SatisfiesClosedLoopIVP sys G hA6 k₁ p e₀ e ∧
    (∀ t ≥ sys.t₀,
      ‖e t‖ < chiRadius (m := m) (res := res) sys G ρ k₁ lamV ∧
      e t ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV ∧
      ‖e t‖ ≤ Real.sqrt (Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
        (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀))))) := by
  intro F e e₀ μ
  have hlam : 0 < lambdaMinH G F := lambdaMinH_pos G F hA6
  have hinc := set_inclusions_U_S_D sys G hρBar hA3 hA7.1 hk₁ hlamV hlam hgain
  have hderiv_Ici := hasDerivWithinAt_trackingError sys G hA2 hA6 k₁ q p hq hp
  have he_cont : ContinuousOn e (Ici sys.t₀) :=
    fun t ht ↦ (hderiv_Ici t ht).continuousWithinAt
  have hivp : SatisfiesClosedLoopIVP sys G hA6 k₁ p e₀ e :=
    ⟨he_cont, rfl, fun t ht ↦ (hderiv_Ici t ht).mono (Ici_subset_Ici.mpr ht)⟩
  refine ⟨⟨hinc.2.2.1, hinc.2.2.2⟩, hivp, fun t ht ↦ ?_⟩
  let Tmax := t + 1
  have hivp_T : SatisfiesClosedLoopIVPOn sys G hA6 k₁ p e₀ Tmax e :=
    ⟨hivp.1.mono Ico_subset_Ici_self, hivp.2.1, fun τ hτ ↦ hivp.2.2 τ hτ.1⟩
  exact maximal_interval_interior_trapping_and_bound sys G hA6 hA3 hA7 hρBar hk₁ hlamV hlam hgain
    p he₀ hivp_T (fun τ hτ ↦ hmod τ hτ.1) t ⟨ht, lt_add_one t⟩

/-- **Theorem 1 from Componentwise Dynamics Eqs. (1)–(2) and Decentralized Controller Eq. (4)**:
Directly takes componentwise solutions `SatisfiesAgentDynamics` under `decentralizedControlInput`
and `SatisfiesTargetDynamics` and deduces the full Theorem 1 conclusion. -/
theorem theorem1_exponential_tracking_convergence_of_satisfiesDynamics [Nonempty Vq]
    [Nontrivial (C0 (agentSubsheaf (SystemCellularSheaf sys m res)))]
    (hA2 : sys.Assumption2_ControlEffectiveness)
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    {fBar : ℝ} (hA7 : Assumption7_BoundedDifference sys G hA6 fBar)
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {k₁ lamV : ℝ} (hk₁ : 0 < k₁) (hlamV : 0 < lamV)
    (hgain : SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    (q : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (hq : ∀ i : Vq,
      sys.SatisfiesAgentDynamics i (fun τ ↦ WithLp.ofLp (q τ) i)
        (fun τ ↦ decentralizedControlInput sys k₁ i (WithLp.ofLp (q τ) i) τ
          (disagreementNode G (SystemCellularSheaf sys m res) (q τ) (p τ) i)))
    (hp : ∀ k : Vp, sys.SatisfiesTargetDynamics k (fun τ ↦ WithLp.ofLp (p τ) k))
    (he₀ : trackingError G (SystemCellularSheaf sys m res) hA6 (q sys.t₀) (p sys.t₀) ∈
      initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV)
    (hmod : ∀ τ ≥ sys.t₀,
      ‖driftMismatch sys G hA6
        (trackingError G (SystemCellularSheaf sys m res) hA6 (q τ) (p τ)) (p τ) τ‖ ≤
        ρ ‖trackingError G (SystemCellularSheaf sys m res) hA6 (q τ) (p τ)‖ *
          ‖trackingError G (SystemCellularSheaf sys m res) hA6 (q τ) (p τ)‖) :
    let F := SystemCellularSheaf sys m res
    let e := fun τ ↦ trackingError G F hA6 (q τ) (p τ)
    let e₀ := e sys.t₀
    let μ := muConst (m := m) (res := res) sys G ωBar fBar k₁
    (ultimateBoundSetU (m := m) (res := res) sys G ωBar fBar k₁ lamV ⊂
      initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV ∧
      initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV ⊂
        stateRegionD (m := m) (res := res) sys G ρ k₁ lamV) ∧
    SatisfiesClosedLoopIVP sys G hA6 k₁ p e₀ e ∧
    (∀ t ≥ sys.t₀,
      ‖e t‖ < chiRadius (m := m) (res := res) sys G ρ k₁ lamV ∧
      e t ∈ stateRegionD (m := m) (res := res) sys G ρ k₁ lamV ∧
      ‖e t‖ ≤ Real.sqrt (Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
        (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀))))) :=
  theorem1_exponential_tracking_convergence sys G hA2 hA3 hA6 hA7 hρBar hk₁ hlamV hgain q p
    (hasDerivWithinAt_ensembleAgent_of_satisfiesAgentDynamics sys G hA6 k₁ q p hq)
    (hasDerivWithinAt_ensembleTarget_of_satisfiesTargetDynamics sys p hp)
    he₀ hmod

/-! ### 5. Post-Proof Corollaries: Asymptotic Limits, Semi-Global Gain Feasibility, Boundedness -/

/-- **Asymptotic Convergence of the Upper Bound Eq. (24) to $\sqrt{\mu / \lambda_V}$**
(Section V, lines 606–609):
As $t \to \infty$, the upper bound in Eq. (24) converges to the radius $\sqrt{\mu / \lambda_V}$ of
the ultimate bound set $\mathcal{U}$. -/
theorem tendsto_error_bound_atTop [Nonempty Vq]
    (ωBar : Vq ⊕ Vp → ℝ) (fBar k₁ : ℝ) {lamV : ℝ} (hlamV : 0 < lamV)
    (e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :
    let μ := muConst (m := m) (res := res) sys G ωBar fBar k₁
    Tendsto
      (fun t : ℝ ↦ Real.sqrt (Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
        (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀)))))
      atTop
      (𝓝 (ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV)) := by
  intro μ
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * lamV * (t - sys.t₀))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (2 * lamV) * (t - sys.t₀)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_id.atTop_add tendsto_const_nhds)
    have hneg : Tendsto (fun t : ℝ ↦ -((2 * lamV) * (t - sys.t₀))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hlin
    refine (Real.tendsto_exp_atBot.comp hneg).congr fun t ↦ ?_
    dsimp
    ring_nf
  have hinner :
      Tendsto
        (fun t : ℝ ↦ Real.exp (-2 * lamV * (t - sys.t₀)) * ‖e₀‖ ^ 2 +
          (μ / lamV) * (1 - Real.exp (-2 * lamV * (t - sys.t₀))))
        atTop (𝓝 (0 * ‖e₀‖ ^ 2 + (μ / lamV) * (1 - 0))) :=
    (hexp0.mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp0))
  simp only [zero_mul, sub_zero, mul_one, zero_add] at hinner
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hinner

/-- **Arbitrary Reduction of $\mu$ by Increasing $k_1$** (Section V, lines 609–611):
$$\lim_{k_1 \to \infty} \mu(k_1) =
\lim_{k_1 \to \infty} \frac{(\overline{f} + \overline{\omega})^2}
{2 k_1 \lambda_{\min}\{\mathcal{H}\}} = 0.$$ -/
theorem tendsto_muConst_zero_atTop [Nonempty Vq]
    (ωBar : Vq ⊕ Vp → ℝ) (fBar : ℝ)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res)) :
    Tendsto (fun k₁ : ℝ ↦ muConst (m := m) (res := res) sys G ωBar fBar k₁) atTop (𝓝 0) := by
  let F := SystemCellularSheaf sys m res
  let C := (fBar + omegaBarTotal (m := m) (res := res) sys G ωBar) ^ 2
  have hdenom : Tendsto (fun k₁ : ℝ ↦ (2 * lambdaMinH G F) * k₁) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  have hdiv : Tendsto (fun k₁ : ℝ ↦ C * ((2 * lambdaMinH G F) * k₁)⁻¹) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hdenom)
  rw [mul_zero] at hdiv
  refine hdiv.congr fun k₁ ↦ ?_
  dsimp [muConst, C]
  ring

/-- **Semi-Global Scaling of $\mathcal{D}$ as $k_1 \to \infty$** (Section V, lines 621–626):
Since $\overline{\rho} \in \mathcal{K}_\infty$ implies $\overline{\rho}^{-1} \in \mathcal{K}_\infty$
(`ODE.isClassKInf_classKInfInv`) and $k_{\min} = \frac{1}{2} k_1 \lambda_{\min}\{\mathcal{H}\}$,
letting $k_1 \to \infty$ yields
$\chi(k_1) = \overline{\rho}^{-1}(k_{\min} - \lambda_V - \rho(0)) \to \infty$. -/
theorem tendsto_chiRadius_atTop {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ)) (lamV : ℝ)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res)) :
    Tendsto (fun k₁ : ℝ ↦ chiRadius (m := m) (res := res) sys G ρ k₁ lamV) atTop atTop := by
  let F := SystemCellularSheaf sys m res
  have hkm : Tendsto (fun k₁ : ℝ ↦ ((1 / 2 : ℝ) * lambdaMinH G F) * k₁) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  have harg : Tendsto
      (fun k₁ : ℝ ↦ kMin (m := m) (res := res) sys G k₁ - lamV - ρ 0) atTop atTop := by
    have h1 : Tendsto
        (fun k₁ : ℝ ↦ ((1 / 2 : ℝ) * lambdaMinH G F) * k₁ + (-lamV - ρ 0)) atTop atTop :=
      hkm.atTop_add tendsto_const_nhds
    refine h1.congr fun k₁ ↦ ?_
    dsimp [kMin]
    ring
  exact (ODE.isClassKInf_classKInfInv hρBar).tendsto_atTop.comp harg

/-- **General Feasibility of the Sufficient Gain Condition for Large $k_1$**:
Under **Assumption 3**, $\overline{f} \ge 0$, $\lambda_V > 0$, $\lambda_{\min}\{\mathcal{H}\} > 0$,
and $\overline{\rho} \in \mathcal{K}_\infty$, for all sufficiently large control gains
$k_1 \ge K_0 > 0$ the ultimate radius $\sqrt{\mu(k_1)/\lambda_V}$ is strictly positive and the
sufficient gain condition $k_{\min}(k_1) > \rho(2\sqrt{\mu(k_1)/\lambda_V}) + \lambda_V$ holds. -/
theorem exists_k1_sufficientGainCondition [Nonempty Vq]
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    {fBar lamV : ℝ} (hfBar : 0 ≤ fBar) (hlamV : 0 < lamV)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res)) :
    ∃ K₀ > (0 : ℝ), ∀ k₁ ≥ K₀,
      0 < ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV ∧
      SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV := by
  have hμ0 := tendsto_muConst_zero_atTop (m := m) (res := res) sys G ωBar fBar hlam
  have hrU0 : Tendsto (fun k₁ : ℝ ↦
      2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k₁ : ℝ ↦
        muConst (m := m) (res := res) sys G ωBar fBar k₁ / lamV) atTop (𝓝 (0 / lamV)) :=
      hμ0.div_const lamV
    rw [zero_div] at hdiv
    have hsqrt : Tendsto (fun k₁ : ℝ ↦
        ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) atTop (𝓝 0) := by
      have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
      rw [Real.sqrt_zero] at hc
      exact hc
    simpa [mul_zero] using hsqrt.const_mul 2
  have hnonneg : ∀ k₁ : ℝ,
      2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV ∈ Ici (0 : ℝ) := by
    intro k₁
    change 0 ≤ 2 * Real.sqrt _
    positivity
  have hwithin : Tendsto (fun k₁ : ℝ ↦
      2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrU0 (Eventually.of_forall hnonneg)
  have hrhoBar0 : Tendsto (fun k₁ : ℝ ↦
      rhoBar ρ (2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV)) atTop (𝓝 0) := by
    have hcont0 : ContinuousWithinAt (rhoBar ρ) (Ici 0) 0 := hρBar.isClassK.continuousOn 0 le_rfl
    have hc := hcont0.tendsto.comp hwithin
    rw [rhoBar_zero] at hc
    exact hc
  have hbound : ∀ᶠ k₁ in atTop,
      rhoBar ρ (2 * ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) < 1 :=
    hrhoBar0.eventually (Iio_mem_nhds zero_lt_one)
  have hkm_top : Tendsto (fun k₁ : ℝ ↦ kMin (m := m) (res := res) sys G k₁) atTop atTop := by
    let F := SystemCellularSheaf sys m res
    have h1 : Tendsto (fun k₁ : ℝ ↦ ((1 / 2 : ℝ) * lambdaMinH G F) * k₁) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    refine h1.congr fun k₁ ↦ ?_
    dsimp [kMin]
    ring
  have hkm_gt : ∀ᶠ k₁ in atTop, ρ 0 + lamV + 1 < kMin (m := m) (res := res) sys G k₁ :=
    hkm_top.eventually (Ioi_mem_atTop _)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hbound.and hkm_gt)
  refine ⟨max K₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right K₁ 1), fun k₁ hk₁ ↦ ?_⟩
  have hk₁_pos : 0 < k₁ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right K₁ 1)) hk₁
  have hμ_pos := muConst_pos (m := m) (res := res) sys G hA3 hfBar hk₁_pos hlam
  have hrU_pos : 0 < ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV :=
    Real.sqrt_pos.mpr (div_pos hμ_pos hlamV)
  have ⟨h1, h2⟩ := hK₁ k₁ ((le_max_left K₁ 1).trans hk₁)
  refine ⟨hrU_pos, ?_⟩
  dsimp [SufficientGainCondition, rhoBar] at h1 ⊢
  linarith

/-- **Semi-Global Inclusion of Any Initial Error $\mathbf{e}_0$**:
For any prescribed initial tracking error $\mathbf{e}_0 \in C^0(G_q; \mathcal{F})$, there exists
$K_0 > 0$ such that for all control gains $k_1 \ge K_0$, both the sufficient gain condition
`SufficientGainCondition` and $\mathbf{e}_0 \in \mathcal{S}$ hold simultaneously. -/
theorem exists_k1_sufficientGainCondition_and_mem_initialConditionSetS [Nonempty Vq]
    {ρ : ℝ → ℝ} (hρBar : ODE.IsClassKInf (rhoBar ρ))
    {ωBar : Vq ⊕ Vp → ℝ} (hA3 : sys.Assumption3_DisturbanceBound ωBar)
    {fBar lamV : ℝ} (hfBar : 0 ≤ fBar) (hlamV : 0 < lamV)
    (hlam : 0 < lambdaMinH G (SystemCellularSheaf sys m res))
    (e₀ : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :
    ∃ K₀ > (0 : ℝ), ∀ k₁ ≥ K₀,
      SufficientGainCondition (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV ∧
      e₀ ∈ initialConditionSetS (m := m) (res := res) sys G ρ ωBar fBar k₁ lamV := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ :=
    exists_k1_sufficientGainCondition (m := m) (res := res) sys G hρBar hA3 hfBar hlamV hlam
  have hμ0 := tendsto_muConst_zero_atTop (m := m) (res := res) sys G ωBar fBar hlam
  have hrU0 : Tendsto (fun k₁ : ℝ ↦
      ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k₁ : ℝ ↦
        muConst (m := m) (res := res) sys G ωBar fBar k₁ / lamV) atTop (𝓝 (0 / lamV)) :=
      hμ0.div_const lamV
    rw [zero_div] at hdiv
    have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
    rw [Real.sqrt_zero] at hc
    exact hc
  have hχ_top := tendsto_chiRadius_atTop (m := m) (res := res) sys G hρBar lamV hlam
  have hrad_top : Tendsto (fun k₁ : ℝ ↦
      chiRadius (m := m) (res := res) sys G ρ k₁ lamV -
        ultimateRadius (m := m) (res := res) sys G ωBar fBar k₁ lamV) atTop atTop := by
    have h1 := hχ_top.atTop_add (hrU0.neg)
    refine h1.congr fun k₁ ↦ ?_
    ring
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hrad_top.eventually_ge_atTop ‖e₀‖)
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁_pos (le_max_left K₁ K₂), fun k₁ hk₁ ↦ ?_⟩
  exact ⟨(hK₁ k₁ ((le_max_left K₁ K₂).trans hk₁)).2, hK₂ k₁ ((le_max_right K₁ K₂).trans hk₁)⟩

/-- **Signal Boundedness of $\eta(t)$ and $\mathbf{u}(t)$** (Section V, lines 628–632):
When the tracking error satisfies $\mathbf{e}(t) \in \mathcal{D}$ ($\|\mathbf{e}(t)\| \le \chi$),
the disagreement $\eta(t) = -\mathcal{H} \mathbf{e}(t)$ is uniformly bounded by
$\|\mathcal{H}\| \chi$, and whenever each pseudoinverse $g_i^+(q_i(t), t)$ is bounded in operator
norm by $C_g \ge 0$, the ensemble control input $\mathbf{u}(t) = k_1 \mathbf{g}^+(q(t), t)
\mathcal{H} \mathbf{e}(t)$ is uniformly bounded by $|k_1| C_g \|\mathcal{H}\| \chi$. -/
theorem norm_disagreement_and_control_bounded
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (ρ : ℝ → ℝ) (k₁ lamV : ℝ) {Cg : ℝ} (hCg : 0 ≤ Cg)
    {q : C0 (agentSubsheaf (SystemCellularSheaf sys m res))}
    {p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))} {t : ℝ}
    (heD : trackingError G (SystemCellularSheaf sys m res) hA6 q p ∈
      stateRegionD (m := m) (res := res) sys G ρ k₁ lamV)
    (hpinv_bound : ∀ i : Vq,
      ∀ v : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))),
        ‖matVecEuclidean (sys.gPinv i (WithLp.ofLp q i) t) v‖ ≤ Cg * ‖v‖) :
    let F := SystemCellularSheaf sys m res
    let Hnorm := ‖(totalAgentInteractionMap G F).toContinuousLinearMap‖
    let χ := chiRadius (m := m) (res := res) sys G ρ k₁ lamV
    ‖disagreementEnsemble G F q p‖ ≤ Hnorm * χ ∧
    ‖ensembleControlInput sys G hA6 k₁ q p t‖ ≤ |k₁| * Cg * Hnorm * χ := by
  intro F Hnorm χ
  let e := trackingError G F hA6 q p
  have hHe : ‖totalAgentInteractionMap G F e‖ ≤ Hnorm * χ := by
    calc ‖totalAgentInteractionMap G F e‖
        ≤ Hnorm * ‖e‖ := (totalAgentInteractionMap G F).toContinuousLinearMap.le_opNorm e
      _ ≤ Hnorm * χ := mul_le_mul_of_nonneg_left heD (norm_nonneg _)
  have hη : ‖disagreementEnsemble G F q p‖ ≤ Hnorm * χ := by
    rw [disagreementEnsemble_eq_neg_totalAgentInteractionMap_error G F hA6 q p, norm_neg]
    exact hHe
  refine ⟨hη, ?_⟩
  let w := totalAgentInteractionMap G F e
  have hblk_sq : ‖blkDiagPinv sys q t w‖ ^ 2 ≤ (Cg * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := hpinv_bound i (WithLp.ofLp w i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hi 2
    simpa [mul_pow] using hsq
  have hblk : ‖blkDiagPinv sys q t w‖ ≤ Cg * ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hCg (norm_nonneg w))]
    exact Real.sqrt_le_sqrt hblk_sq
  calc ‖ensembleControlInput sys G hA6 k₁ q p t‖
      = |k₁| * ‖blkDiagPinv sys q t w‖ := by
        rw [ensembleControlInput_def, norm_smul, Real.norm_eq_abs]
    _ ≤ |k₁| * (Cg * ‖w‖) := mul_le_mul_of_nonneg_left hblk (abs_nonneg k₁)
    _ ≤ |k₁| * (Cg * (Hnorm * χ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHe hCg) (abs_nonneg k₁)
    _ = |k₁| * Cg * Hnorm * χ := by ring

end StabilityConstants

end Papers.arxiv_2512_24886
