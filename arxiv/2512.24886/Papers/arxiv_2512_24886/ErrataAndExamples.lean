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

public import Papers.arxiv_2512_24886.TrajectoryCompleteness

/-!
# Section V Counterexamples and Heterogeneous USV–UAV Non-Vacuity

This module provides concrete heterogeneous 2D-USV / 3D-UAV multi-agent tracking systems on
`oneAgentOneTargetGraph` with projection sheaf `usvTracksUavSheaf` (Example 4) that establish:

1. **Spectral Identities on the USV–UAV Example**:
   - `totalAgentInteractionMap_usvTracksUav_eq_id`: $\mathcal{H} = I$ on $C^0(G_q; \mathcal{F})$.
   - `lambdaMinH_usvTracksUav`: $\lambda_{\min}\{\mathcal{H}\} = 1$.
   - `sigmaMaxB_usvTracksUav_le_one`: $\sigma_{\max}\{B\} \le 1$.

2. **Section V Counterexamples**:
   - **Drift-modulus gap (`main.tex:472–474`, Theorem 1 `main.tex:499–513`)**:
     `counterexample_no_driftModulus_and_unbounded_error_of_timeVaryingC1` exhibits
     `timeGrowingDriftSystem` ($f_v(x, t) = t x$) satisfying Assumptions 1–7 for which no
     time-independent modulus $\rho$ exists and for which every nonzero initial tracking error
     diverges to $\infty$ for every control gain $k_1 > 0$.
   - **Control-boundedness gap (`main.tex:630–632`)**:
     `counterexample_unbounded_control_under_assumption4` exhibits
     `stateDependentEffectivenessSystem` ($g_0(q, t) = (1 + \|q\|^2)^{-1} I_2$) satisfying
     Assumptions 1–7, $\overline{\rho} \in \mathcal{K}_\infty$, and `SufficientGainCondition`,
     with exact tracking error $\mathbf{e}(t) \in \mathcal{U} \subset \mathcal{S} \subset
     \mathcal{D}$ for all $t \ge 0$, yet unbounded control input $\|\mathbf{u}(t)\| \to \infty$.

3. **Intended-Domain Heterogeneous 2D-USV / 3D-UAV Joint Non-Vacuity**:
   - `usvUavTrackingSystem_joint_theorem1_nonvacuous` jointly witnesses Assumptions 1–7,
     $\lambda_{\min}\{\mathcal{H}\} > 0$, $\overline{\rho} \in \mathcal{K}_\infty$,
     `SufficientGainCondition`, a nonzero initial error $\mathbf{e}_0 \in \mathcal{S}$, and the
     full Theorem 1 global existence and exponential convergence conclusion.
-/

public section

namespace Papers.arxiv_2512_24886

open Filter Finset Function Matrix Metric Set SimpleGraph Topology
open scoped BigOperators NNReal RealInnerProductSpace Sym2

/-! ### 1. USV–UAV Spectral Helpers -/

private lemma assumption5_oneAgentOneTargetGraph :
    Assumption5_CommunicationTopology oneAgentOneTargetGraph := by
  refine ⟨?_, fun k ↦ ?_⟩
  · refine Connected.mk fun i j ↦ ?_
    fin_cases i; fin_cases j
    exact ⟨Walk.nil⟩
  · fin_cases k
    exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩

private lemma adjAgents_oneAgentOneTargetGraph :
    adjAgents oneAgentOneTargetGraph 0 = ∅ := by
  ext j
  simp [mem_adjAgents, oneAgentOneTargetGraph_adj]

private lemma adjTargets_oneAgentOneTargetGraph :
    adjTargets oneAgentOneTargetGraph 0 = {0} := by
  ext k
  fin_cases k
  simp [mem_adjTargets, oneAgentOneTargetGraph_adj]

/-- Helper lemma: on `oneAgentOneTargetGraph` with `usvTracksUavSheaf`, the total agent
interaction map $\mathcal{H}$ is the identity linear map on $C^0(G_q; \mathcal{F})$. -/
theorem totalAgentInteractionMap_usvTracksUav_eq_id :
    totalAgentInteractionMap oneAgentOneTargetGraph usvTracksUavSheaf = LinearMap.id := by
  ext q i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [totalAgentInteractionMap_def, LinearMap.add_apply, WithLp.ofLp_add, Pi.add_apply,
    agentSheafLaplacian_apply, adjAgents_oneAgentOneTargetGraph, Finset.sum_empty, zero_add,
    targetDegreeMap_apply, adjTargets_oneAgentOneTargetGraph, Finset.sum_singleton,
    usvTracksUavSheaf_res_inl]
  simp

/-- On `oneAgentOneTargetGraph` with `usvTracksUavSheaf`, $\lambda_{\min}\{\mathcal{H}\} = 1$. -/
theorem lambdaMinH_usvTracksUav :
    lambdaMinH oneAgentOneTargetGraph usvTracksUavSheaf = 1 := by
  have hset : ((fun e : C0 (agentSubsheaf usvTracksUavSheaf) ↦
      ⟪e, totalAgentInteractionMap oneAgentOneTargetGraph usvTracksUavSheaf e⟫) ''
      Metric.sphere (0 : C0 (agentSubsheaf usvTracksUavSheaf)) 1) = {1} := by
    ext y
    constructor
    · rintro ⟨e, he, rfl⟩
      dsimp only
      rw [totalAgentInteractionMap_usvTracksUav_eq_id, LinearMap.id_apply,
        real_inner_self_eq_norm_sq]
      rw [Metric.mem_sphere, dist_zero_right] at he
      simp [he]
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      obtain ⟨e, he⟩ := NormedSpace.sphere_nonempty
        (E := C0 (agentSubsheaf usvTracksUavSheaf)).mpr zero_le_one
      refine ⟨e, he, ?_⟩
      dsimp only
      rw [totalAgentInteractionMap_usvTracksUav_eq_id, LinearMap.id_apply,
        real_inner_self_eq_norm_sq]
      rw [Metric.mem_sphere, dist_zero_right] at he
      simp [he, hy]
  rw [lambdaMinH_def, hset, csInf_singleton]

/-- On `oneAgentOneTargetGraph` with `usvTracksUavSheaf`, $\sigma_{\max}\{B\} \le 1$. -/
theorem sigmaMaxB_usvTracksUav_le_one :
    sigmaMaxB oneAgentOneTargetGraph usvTracksUavSheaf ≤ 1 := by
  rw [sigmaMaxB_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul]
  have hsq : ‖targetInteractionMap oneAgentOneTargetGraph usvTracksUavSheaf p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      targetInteractionMap_apply_eq_sum_res, adjTargets_oneAgentOneTargetGraph,
      LinearMap.adjoint_id, LinearMap.id_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_three, planarProjMap_apply_zero, planarProjMap_apply_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((WithLp.ofLp p 0).ofLp 2)]
  change ‖targetInteractionMap oneAgentOneTargetGraph usvTracksUavSheaf p‖ ≤ ‖p‖
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt

/-! ### 2. Section V Counterexamples -/

/-- **Time-Growing Drift Counterexample System**: Concrete 2D-USV / 3D-UAV tracking system with
time-growing smooth drift $f_v(x, t) = t \cdot x$, $g_0(q, t) = I_2$, $\omega_v(t) = 0$, and
$\overline{\omega}_v = 1$. -/
abbrev timeGrowingDriftSystem : MultiAgentTrackingSystem (Fin 1) (Fin 1) where
  t₀ := 0
  ht₀ := le_rfl
  n := usvTracksUavDim
  s _ := 2
  hs _ := by decide
  f _ x t := t • x
  g _ _ _ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ω _ _ := 0

/-- Restriction map family for `timeGrowingDriftSystem` (definitionally identical to
`usvTracksUavSheaf`). -/
abbrev timeGrowingDriftRes (v : Fin 1 ⊕ Fin 1) (_e : Sym2 (Fin 1 ⊕ Fin 1)) :
    EuclideanSpace ℝ (Fin (timeGrowingDriftSystem.n v)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  match v with
  | Sum.inl _ => LinearMap.id
  | Sum.inr _ => planarProjMap

private lemma totalAgentInteractionMap_timeGrowingDrift :
    totalAgentInteractionMap oneAgentOneTargetGraph
      (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes) =
      LinearMap.id :=
  totalAgentInteractionMap_usvTracksUav_eq_id

/-- **Drift-Modulus Counterexample (`main.tex:472–474`, Theorem 1 `main.tex:499–513`)**:
The concrete heterogeneous 2D-USV / 3D-UAV system `timeGrowingDriftSystem` ($f_v(x, t) = t x$)
satisfies **Assumptions 1–7** simultaneously (with $\overline{f} = 0$, $\overline{\omega}_v = 1$,
$\lambda_{\min}\{\mathcal{H}\} = 1 > 0$), yet:
1. Even for the bounded target trajectory $\mathbf{p}(t) \equiv 0$, **no** time-independent
   function $\rho : \mathbb{R} \to \mathbb{R}$ satisfies
   $\|\tilde{f}(\mathbf{e}, 0, t)\| \le \rho(\|\mathbf{e}\|) \|\mathbf{e}\|$ for all $t \ge 0$;
2. For **every** control gain $k_1 > 0$ and **every** nonzero initial error $\mathbf{e}_0 \ne 0$,
   the exact closed-loop solution $\mathbf{e}(t) = e^{t^2/2 - k_1 t} \mathbf{e}_0$ of
   Eqs. (1)–(2)–(4) diverges: $\|\mathbf{e}(t)\| \to \infty$ as $t \to \infty$. -/
theorem counterexample_no_driftModulus_and_unbounded_error_of_timeVaryingC1 :
    timeGrowingDriftSystem.Assumption1_DriftC1 ∧
    timeGrowingDriftSystem.Assumption2_ControlEffectiveness ∧
    timeGrowingDriftSystem.Assumption3_DisturbanceBound (fun _ ↦ 1) ∧
    timeGrowingDriftSystem.Assumption4_PinvBounded ∧
    Assumption5_CommunicationTopology oneAgentOneTargetGraph ∧
    ∃ hA6 : Assumption6_TrivialRelativeCohomology oneAgentOneTargetGraph
        (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes),
      Assumption7_BoundedDifference timeGrowingDriftSystem oneAgentOneTargetGraph hA6 0 ∧
      (¬ ∃ ρ : ℝ → ℝ, ∀ t ≥ (0 : ℝ),
        ∀ e : C0 (agentSubsheaf
          (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)),
          ‖driftMismatch timeGrowingDriftSystem oneAgentOneTargetGraph hA6 e 0 t‖ ≤
            ρ ‖e‖ * ‖e‖) ∧
      (∀ k₁ > (0 : ℝ),
        ∀ e₀ : C0 (agentSubsheaf
          (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)),
          e₀ ≠ 0 →
          let q : ℝ → C0 (agentSubsheaf
            (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)) :=
            fun t ↦ -(Real.exp (t ^ 2 / 2 - k₁ * t) • e₀)
          let p : ℝ → C0 (targetSubsheaf
            (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)) :=
            fun _ ↦ 0
          (∀ i : Fin 1, timeGrowingDriftSystem.SatisfiesAgentDynamics i
            (fun τ ↦ WithLp.ofLp (q τ) i)
            (fun τ ↦ decentralizedControlInput timeGrowingDriftSystem k₁ i
              (WithLp.ofLp (q τ) i) τ
              (disagreementNode oneAgentOneTargetGraph
                (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)
                (q τ) (p τ) i))) ∧
          (∀ k : Fin 1, timeGrowingDriftSystem.SatisfiesTargetDynamics k
            (fun τ ↦ WithLp.ofLp (p τ) k)) ∧
          trackingError oneAgentOneTargetGraph
            (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)
            hA6 (q 0) (p 0) = e₀ ∧
          Tendsto (fun t ↦ ‖trackingError oneAgentOneTargetGraph
            (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)
            hA6 (q t) (p t)‖) atTop atTop) := by
  have hA1 : timeGrowingDriftSystem.Assumption1_DriftC1 := fun _ ↦
    contDiff_snd.smul contDiff_fst
  have hA2 : timeGrowingDriftSystem.Assumption2_ControlEffectiveness := fun i ↦ by
    refine ⟨fun _ _ _ ↦ ?_, continuous_const, fun _ ↦ ⟨1, zero_le_one, fun _ _ u ↦ ?_⟩⟩
    · change (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2
      rw [Matrix.rank_one, Fintype.card_fin]
    · change ‖matVecEuclidean (1 : Matrix (Fin 2) (Fin 2) ℝ) u‖ ≤ 1 * ‖u‖
      rw [matVecEuclidean_one, one_mul]
  have hA3 : timeGrowingDriftSystem.Assumption3_DisturbanceBound (fun _ ↦ 1) := fun v ↦
    ⟨continuous_const, zero_lt_one, fun _ _ ↦ by
      change ‖(0 : EuclideanSpace ℝ (Fin (usvTracksUavDim v)))‖ ≤ 1
      rw [norm_zero]
      exact zero_le_one⟩
  have hpinv : ∀ (i : Fin 1) (qi : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      timeGrowingDriftSystem.gPinv i qi t = (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun i qi t ↦ by
    rw [timeGrowingDriftSystem.gPinv_def]
    exact Matrix.pinv_one
  have hA4 : timeGrowingDriftSystem.Assumption4_PinvBounded := fun i ↦ by
    have hfun : Function.uncurry (timeGrowingDriftSystem.gPinv i) =
        fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext ⟨qi, t⟩ a b
      rw [Function.uncurry_apply_pair, hpinv i qi t]
    refine ⟨by rw [hfun]; exact continuous_const, fun qi ↦ ⟨1, zero_le_one, fun t _ v ↦ ?_⟩⟩
    rw [hpinv i qi t, matVecEuclidean_one, one_mul]
  have hA5 : Assumption5_CommunicationTopology oneAgentOneTargetGraph :=
    assumption5_oneAgentOneTargetGraph
  have hA6 : Assumption6_TrivialRelativeCohomology oneAgentOneTargetGraph
      (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes) :=
    assumption6_usvTracksUav
  have hA7 : Assumption7_BoundedDifference timeGrowingDriftSystem oneAgentOneTargetGraph hA6 0 := by
    refine ⟨le_rfl, fun p t _ ↦ ?_⟩
    have hfp : ensembleTargetDrift (m := fun _ ↦ 2) (res := timeGrowingDriftRes)
        timeGrowingDriftSystem p t = t • p := PiLp.ext fun _ ↦ rfl
    have hfq : ∀ q : C0 (agentSubsheaf
        (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)),
        ensembleAgentDrift (m := fun _ ↦ 2) (res := timeGrowingDriftRes)
          timeGrowingDriftSystem q t = t • q := fun _ ↦ PiLp.ext fun _ ↦ rfl
    have hdisc : dynamicsDiscrepancy timeGrowingDriftSystem oneAgentOneTargetGraph hA6 p t = 0 := by
      rw [dynamicsDiscrepancy_def, hfp, hfq, harmonicTargetExtension_eq_map,
        harmonicTargetExtension_eq_map, map_smul, sub_self]
    rw [hdisc, norm_zero]
  refine ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, ?_, ?_⟩
  · rintro ⟨ρ, hρ⟩
    let u : C0 (agentSubsheaf
        (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)) :=
      WithLp.toLp 2 fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hu_norm : ‖u‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [u]
    let t : ℝ := max 0 (ρ 1 + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hdm : driftMismatch timeGrowingDriftSystem oneAgentOneTargetGraph hA6 u 0 t = t • u := by
      rw [driftMismatch_def, harmonicTargetExtension_eq_map, map_zero, zero_sub]
      refine PiLp.ext fun i ↦ ?_
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [WithLp.ofLp_sub, Pi.sub_apply, ensembleAgentDrift_apply, ensembleAgentDrift_apply]
      change t • (0 : EuclideanSpace ℝ (Fin 2)) - t • (-(WithLp.ofLp u 0)) = t • WithLp.ofLp u 0
      simp
    have hle := hρ t ht0 u
    rw [hdm, norm_smul, Real.norm_of_nonneg ht0, hu_norm, mul_one, mul_one] at hle
    linarith [le_max_right (0 : ℝ) (ρ 1 + 1)]
  · intro k₁ hk₁ e₀ he₀ q p
    have he_eq : ∀ t : ℝ, trackingError oneAgentOneTargetGraph
        (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)
        hA6 (q t) (p t) = Real.exp (t ^ 2 / 2 - k₁ * t) • e₀ := fun t ↦ by
      rw [trackingError_def, harmonicTargetExtension_eq_map]
      simp [q, p]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t _
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hd_phi : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ ^ 2 / 2 - k₁ * τ))
          ((t - k₁) * Real.exp (t ^ 2 / 2 - k₁ * t)) t := by
        have hpoly : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2 - k₁ * τ) (t - k₁) t := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) ((2 * t) / 2) t := by
            simpa using ((hasDerivAt_pow 2 t).div_const 2)
          have h2 : HasDerivAt (fun τ : ℝ ↦ k₁ * τ) k₁ t := by
            simpa using (hasDerivAt_id t).const_mul k₁
          convert h1.sub h2 using 1
          ring
        simpa [mul_comm] using hpoly.exp
      have hd_vec : HasDerivAt (fun τ ↦ WithLp.ofLp (q τ) 0)
          (-(((t - k₁) * Real.exp (t ^ 2 / 2 - k₁ * t)) • WithLp.ofLp e₀ 0)) t :=
        (hd_phi.smul_const (WithLp.ofLp e₀ 0)).neg
      refine hd_vec.hasDerivWithinAt.congr_deriv ?_
      have heta : disagreementNode oneAgentOneTargetGraph
          (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)
          (q t) (p t) 0 = -(Real.exp (t ^ 2 / 2 - k₁ * t) • WithLp.ofLp e₀ 0) := by
        have h1 := disagreementEnsemble_eq_neg_totalAgentInteractionMap_error
          oneAgentOneTargetGraph
          (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)
          hA6 (q t) (p t)
        have h0 := congrFun (congrArg WithLp.ofLp h1) 0
        rw [disagreementEnsemble_apply, totalAgentInteractionMap_timeGrowingDrift,
          LinearMap.id_apply, he_eq t] at h0
        simpa using h0
      rw [MultiAgentTrackingSystem.agentVelocity_def]
      dsimp only
      rw [decentralizedControlInput_def]
      dsimp [q]
      rw [heta, hpinv 0 _ t, matVecEuclidean_one, matVecEuclidean_one, add_zero, smul_neg,
        smul_neg, neg_smul, neg_neg, smul_smul, smul_smul, sub_mul, sub_smul, neg_sub]
      abel
    · intro k t _
      obtain rfl : k = 0 := Subsingleton.elim k 0
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3))) 0 (Ici 0) t :=
        hasDerivWithinAt_const t (Ici 0) 0
      rw [MultiAgentTrackingSystem.targetVelocity_def]
      simpa [p] using h0
    · rw [he_eq 0]
      simp
    · have hnorm_eq : (fun t : ℝ ↦ ‖trackingError oneAgentOneTargetGraph
          (SystemCellularSheaf timeGrowingDriftSystem (fun _ ↦ 2) timeGrowingDriftRes)
          hA6 (q t) (p t)‖) =
          fun t : ℝ ↦ Real.exp (t ^ 2 / 2 - k₁ * t) * ‖e₀‖ := by
        ext t
        rw [he_eq t, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [hnorm_eq]
      have hpoly : Tendsto (fun t : ℝ ↦ t ^ 2 / 2 - k₁ * t) atTop atTop := by
        have hfact : Tendsto (fun t : ℝ ↦ t * (t / 2 - k₁)) atTop atTop :=
          Tendsto.atTop_mul_atTop₀ tendsto_id
            ((tendsto_id.atTop_div_const zero_lt_two).atTop_add tendsto_const_nhds)
        refine hfact.congr fun t ↦ ?_
        ring
      exact (Real.tendsto_exp_atTop.comp hpoly).atTop_mul_const (norm_pos_iff.mpr he₀)

/-- **State-Dependent Control-Effectiveness Counterexample System**: Concrete 2D-USV / 3D-UAV
tracking system with
$f_v \equiv 0$, state-dependent control effectiveness $g_0(q, t) = (1 + \|q\|^2)^{-1} I_2$
(having pseudoinverse $g_0^+(q, t) = (1 + \|q\|^2) I_2$), zero agent disturbance, and constant
unit-velocity target disturbance $\omega_{\mathrm{UAV}} = (1, 0, 0)$. -/
noncomputable abbrev stateDependentEffectivenessSystem :
    MultiAgentTrackingSystem (Fin 1) (Fin 1) where
  t₀ := 0
  ht₀ := le_rfl
  n := usvTracksUavDim
  s _ := 2
  hs _ := by decide
  f _ _ _ := 0
  g _ q _ := ((1 + ‖q‖ ^ 2)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ω v _ :=
    match v with
    | Sum.inl _ => 0
    | Sum.inr _ => EuclideanSpace.single 0 (1 : ℝ)

/-- Restriction map family for `stateDependentEffectivenessSystem` (definitionally identical to
`usvTracksUavSheaf`). -/
abbrev stateDependentRes (v : Fin 1 ⊕ Fin 1) (_e : Sym2 (Fin 1 ⊕ Fin 1)) :
    EuclideanSpace ℝ (Fin (stateDependentEffectivenessSystem.n v)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
  match v with
  | Sum.inl _ => LinearMap.id
  | Sum.inr _ => planarProjMap

private lemma totalAgentInteractionMap_stateDependent :
    totalAgentInteractionMap oneAgentOneTargetGraph
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes) =
      LinearMap.id :=
  totalAgentInteractionMap_usvTracksUav_eq_id

private lemma lambdaMinH_stateDependent :
    lambdaMinH oneAgentOneTargetGraph
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes) = 1 :=
  lambdaMinH_usvTracksUav

private lemma sigmaMaxB_stateDependent_le_one :
    sigmaMaxB oneAgentOneTargetGraph
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes) ≤ 1 :=
  sigmaMaxB_usvTracksUav_le_one

private lemma sigmaMaxB_stateDependent_nonneg :
    0 ≤ sigmaMaxB oneAgentOneTargetGraph
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes) :=
  sigmaMaxB_nonneg oneAgentOneTargetGraph usvTracksUavSheaf

private lemma pinv_stateDependent (i : Fin 1) (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    stateDependentEffectivenessSystem.gPinv i q t =
      (1 + ‖q‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let c : ℝ := (1 + ‖q‖ ^ 2)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have h1 : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      ((1 + ‖q‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, inv_mul_cancel₀ (by positivity),
      one_smul]
  have h2 : ((1 + ‖q‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ (by positivity),
      one_smul]
  have hinj : Function.Injective (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).vecMul := by
    intro u v huv
    have hmul := congrArg
      (fun w ↦ Matrix.vecMul w ((1 + ‖q‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) huv
    simpa [Matrix.vecMul_vecMul, h1] using hmul
  rw [stateDependentEffectivenessSystem.gPinv_def]
  change Matrix.pinv (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = _
  rw [Matrix.pinv_eq_of_vecMul_injective hinj]
  have hH : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᴴ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp
  have hmul_H : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᴴ = (c * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hH, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
  rw [hmul_H, hH]
  have hinv_eq : ((c * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      ((1 + ‖q‖ ^ 2) * (1 + ‖q‖ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
    have hcancel : (c * c) * ((1 + ‖q‖ ^ 2) * (1 + ‖q‖ ^ 2)) = 1 := by
      dsimp [c]
      field_simp [show (1 + ‖q‖ ^ 2) ≠ 0 by positivity]
    rw [hcancel, one_smul]
  rw [hinv_eq, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
  congr 1
  dsimp [c]
  field_simp [show (1 + ‖q‖ ^ 2) ≠ 0 by positivity]

/-- **Control-Boundedness Counterexample (`main.tex:630–632`)**:
The concrete heterogeneous 2D-USV / 3D-UAV system `stateDependentEffectivenessSystem` satisfies
**Assumptions 1–7**, $\overline{\rho} \in \mathcal{K}_\infty$ (for $\rho(r) = r$), and
`SufficientGainCondition` (for $k_1 = 20, \lambda_V = 1$), and admits an exact solution
$(\mathbf{q}(t), \mathbf{p}(t))$ of Eqs. (1)–(2)–(4) whose tracking error stays constant in
$\mathcal{U} \subset \mathcal{S} \subset \mathcal{D}$ for all $t \ge 0$, yet whose control input
$\mathbf{u}(t)$ diverges: $\|\mathbf{u}(t)\| \to \infty$ as $t \to \infty$. -/
theorem counterexample_unbounded_control_under_assumption4 :
    stateDependentEffectivenessSystem.Assumption1_DriftC1 ∧
    stateDependentEffectivenessSystem.Assumption2_ControlEffectiveness ∧
    stateDependentEffectivenessSystem.Assumption3_DisturbanceBound (fun _ ↦ 1) ∧
    stateDependentEffectivenessSystem.Assumption4_PinvBounded ∧
    Assumption5_CommunicationTopology oneAgentOneTargetGraph ∧
    ∃ hA6 : Assumption6_TrivialRelativeCohomology oneAgentOneTargetGraph
        (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes),
      Assumption7_BoundedDifference stateDependentEffectivenessSystem
        oneAgentOneTargetGraph hA6 0 ∧
      ODE.IsClassKInf (rhoBar (id : ℝ → ℝ)) ∧
      SufficientGainCondition (m := fun _ ↦ 2) (res := stateDependentRes)
        stateDependentEffectivenessSystem oneAgentOneTargetGraph id (fun _ ↦ 1) 0 20 1 ∧
      ∃ (q : ℝ → C0 (agentSubsheaf
          (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)))
        (p : ℝ → C0 (targetSubsheaf
          (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes))),
        (∀ i : Fin 1, stateDependentEffectivenessSystem.SatisfiesAgentDynamics i
          (fun τ ↦ WithLp.ofLp (q τ) i)
          (fun τ ↦ decentralizedControlInput stateDependentEffectivenessSystem 20 i
            (WithLp.ofLp (q τ) i) τ
            (disagreementNode oneAgentOneTargetGraph
              (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)
              (q τ) (p τ) i))) ∧
        (∀ k : Fin 1, stateDependentEffectivenessSystem.SatisfiesTargetDynamics k
          (fun τ ↦ WithLp.ofLp (p τ) k)) ∧
        (∀ t ≥ (0 : ℝ),
          trackingError oneAgentOneTargetGraph
            (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)
            hA6 (q t) (p t) ∈
            ultimateBoundSetU (m := fun _ ↦ 2) (res := stateDependentRes)
              stateDependentEffectivenessSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20 1) ∧
        Tendsto (fun t ↦ ‖ensembleControlInput stateDependentEffectivenessSystem
          oneAgentOneTargetGraph hA6 20 (q t) (p t) t‖) atTop atTop := by
  have hA1 : stateDependentEffectivenessSystem.Assumption1_DriftC1 := fun _ ↦ contDiff_const
  have hA2 : stateDependentEffectivenessSystem.Assumption2_ControlEffectiveness := fun i ↦ by
    refine ⟨fun q t _ ↦ ?_, ?_, fun q ↦ ⟨1, zero_le_one, fun t _ u ↦ ?_⟩⟩
    · have hmul : stateDependentEffectivenessSystem.g i q t *
          ((1 + ‖q‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
        dsimp [stateDependentEffectivenessSystem]
        rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
          inv_mul_cancel₀ (by positivity), one_smul]
      have hle1 : (stateDependentEffectivenessSystem.g i q t).rank ≤ 2 := by
        simpa using Matrix.rank_le_height (stateDependentEffectivenessSystem.g i q t)
      have hge1 : 2 ≤ (stateDependentEffectivenessSystem.g i q t).rank := by
        have hr := Matrix.rank_mul_le_left (stateDependentEffectivenessSystem.g i q t)
          ((1 + ‖q‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        rw [hmul, Matrix.rank_one, Fintype.card_fin] at hr
        exact hr
      exact le_antisymm hle1 hge1
    · have hcont_c : Continuous fun pair : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          (1 + ‖pair.1‖ ^ 2)⁻¹ :=
        (continuous_const.add (continuous_fst.norm.pow 2)).inv₀ fun pair ↦
          (by positivity : (0 : ℝ) < 1 + ‖pair.1‖ ^ 2).ne'
      exact hcont_c.smul continuous_const
    · have hsc : matVecEuclidean (stateDependentEffectivenessSystem.g i q t) u =
          ((1 + ‖q‖ ^ 2)⁻¹) • u := by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        ext a
        rw [matVecEuclidean_ofLp]
        fin_cases a <;> simp [stateDependentEffectivenessSystem, Matrix.mulVec, dotProduct]
      rw [hsc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      have hinv_le : (1 + ‖q‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖q‖])
      exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg u)
  have hA3 : stateDependentEffectivenessSystem.Assumption3_DisturbanceBound (fun _ ↦ 1) := by
    intro v
    refine ⟨continuous_const, zero_lt_one, fun _ _ ↦ ?_⟩
    cases v with
    | inl _ => simp [stateDependentEffectivenessSystem]
    | inr _ =>
      change ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ≤ 1
      simp
  have hA4 : stateDependentEffectivenessSystem.Assumption4_PinvBounded := fun i ↦ by
    have hfun : Function.uncurry (stateDependentEffectivenessSystem.gPinv i) =
        fun pair : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          (1 + ‖pair.1‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext ⟨q, t⟩ a b
      rw [Function.uncurry_apply_pair, pinv_stateDependent i q t]
    have hcont : Continuous (Function.uncurry (stateDependentEffectivenessSystem.gPinv i)) := by
      rw [hfun]
      exact (continuous_const.add (continuous_fst.norm.pow 2)).smul continuous_const
    refine ⟨hcont, fun qi ↦ ⟨1 + ‖qi‖ ^ 2, by positivity, fun t _ v ↦ ?_⟩⟩
    rw [pinv_stateDependent i qi t]
    have hsc : matVecEuclidean ((1 + ‖qi‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v =
        (1 + ‖qi‖ ^ 2) • v := by
      ext a
      rw [matVecEuclidean_ofLp]
      fin_cases a <;> simp [Matrix.mulVec, dotProduct]
    rw [hsc, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hA5 : Assumption5_CommunicationTopology oneAgentOneTargetGraph :=
    assumption5_oneAgentOneTargetGraph
  have hA6 : Assumption6_TrivialRelativeCohomology oneAgentOneTargetGraph
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes) :=
    assumption6_usvTracksUav
  have hA7 : Assumption7_BoundedDifference stateDependentEffectivenessSystem
      oneAgentOneTargetGraph hA6 0 := by
    refine ⟨le_rfl, fun p t _ ↦ ?_⟩
    have hfp : ensembleTargetDrift (m := fun _ ↦ 2) (res := stateDependentRes)
        stateDependentEffectivenessSystem p t = 0 := PiLp.ext fun _ ↦ rfl
    have hfq : ∀ q : C0 (agentSubsheaf
        (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)),
        ensembleAgentDrift (m := fun _ ↦ 2) (res := stateDependentRes)
          stateDependentEffectivenessSystem q t = 0 := fun _ ↦ PiLp.ext fun _ ↦ rfl
    rw [dynamicsDiscrepancy_def, hfp, hfq, harmonicTargetExtension_eq_map, map_zero, sub_zero,
      norm_zero]
  have hρBar : ODE.IsClassKInf (rhoBar (id : ℝ → ℝ)) := by
    have heq : rhoBar (id : ℝ → ℝ) = id := by ext r; rw [rhoBar_def]; simp
    rw [heq]
    exact ODE.isClassKInf_id
  have hωBar_le : omegaBarTotal (m := fun _ ↦ 2) (res := stateDependentRes)
      stateDependentEffectivenessSystem oneAgentOneTargetGraph (fun _ ↦ 1) ≤ 2 := by
    rw [omegaBarTotal_def, maxAgentTargetCount_def, lambdaMinH_stateDependent, div_one]
    have hsup : (univ.sup' univ_nonempty (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : ℝ))) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (le_sup' (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : ℝ)) (mem_univ (Sum.inl 0)))
    rw [hsup]
    have hB := sigmaMaxB_stateDependent_le_one
    norm_num at hB ⊢
    linarith
  have hωBar_pos := omegaBarTotal_pos (m := fun _ ↦ 2) (res := stateDependentRes)
    stateDependentEffectivenessSystem oneAgentOneTargetGraph hA3
    (by rw [lambdaMinH_stateDependent]; exact zero_lt_one)
  have hμ_le : muConst (m := fun _ ↦ 2) (res := stateDependentRes)
      stateDependentEffectivenessSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20 ≤ 1 / 10 := by
    rw [muConst_def, lambdaMinH_stateDependent, zero_add]
    have hsq : omegaBarTotal (m := fun _ ↦ 2) (res := stateDependentRes)
        stateDependentEffectivenessSystem oneAgentOneTargetGraph (fun _ ↦ 1) ^ 2 ≤ 4 := by
      nlinarith
    linarith
  have hμ_nonneg : 0 ≤ muConst (m := fun _ ↦ 2) (res := stateDependentRes)
      stateDependentEffectivenessSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20 := by
    rw [muConst_def, lambdaMinH_stateDependent]
    positivity
  have hrU_lt : ultimateRadius (m := fun _ ↦ 2) (res := stateDependentRes)
      stateDependentEffectivenessSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20 1 < 1 := by
    rw [ultimateRadius_def, div_one]
    calc Real.sqrt (muConst (m := fun _ ↦ 2) (res := stateDependentRes)
            stateDependentEffectivenessSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt hμ_nonneg (by linarith)
      _ = 1 := Real.sqrt_one
  have hgain : SufficientGainCondition (m := fun _ ↦ 2) (res := stateDependentRes)
      stateDependentEffectivenessSystem oneAgentOneTargetGraph id (fun _ ↦ 1) 0 20 1 := by
    rw [SufficientGainCondition_def, kMin_def, lambdaMinH_stateDependent]
    dsimp [id]
    linarith
  refine ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hρBar, hgain, ?_⟩
  let e2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let q : ℝ → C0 (agentSubsheaf
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)) :=
    fun t ↦ WithLp.toLp 2 fun _ ↦ (t - 1 / 20 : ℝ) • e2
  let p : ℝ → C0 (targetSubsheaf
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)) :=
    fun t ↦ WithLp.toLp 2 fun _ ↦ t • e3
  have hqStar_eq : ∀ t : ℝ, harmonicTargetExtension oneAgentOneTargetGraph
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)
      hA6 (p t) = WithLp.toLp 2 fun _ ↦ t • e2 := fun t ↦ by
    have hHeq := totalAgentInteractionMap_harmonicTargetExtension oneAgentOneTargetGraph
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)
      hA6 (p t)
    rw [totalAgentInteractionMap_stateDependent, LinearMap.id_apply] at hHeq
    rw [hHeq]
    refine PiLp.ext fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [targetInteractionMap_apply_eq_sum_res, adjTargets_oneAgentOneTargetGraph,
      Finset.sum_singleton]
    simp only [stateDependentRes, LinearMap.adjoint_id, LinearMap.id_apply, p, map_smul]
    congr 1
    ext a
    fin_cases a <;> simp [e2, e3, planarProjMap_apply_zero, planarProjMap_apply_one]
  have herr_eq : ∀ t : ℝ, trackingError oneAgentOneTargetGraph
      (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)
      hA6 (q t) (p t) = WithLp.toLp 2 fun _ ↦ (1 / 20 : ℝ) • e2 := fun t ↦ by
    rw [trackingError_def, hqStar_eq t]
    refine PiLp.ext fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [q, ← sub_smul]
  refine ⟨q, p, ?_, ?_, ?_, ?_⟩
  · intro i t ht
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hd : HasDerivAt (fun τ : ℝ ↦ (τ - 1 / 20 : ℝ) • e2) e2 t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 20 : ℝ)).smul_const e2
    refine hd.hasDerivWithinAt.congr_deriv ?_
    have heta : disagreementNode oneAgentOneTargetGraph
        (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)
        (q t) (p t) 0 = -((1 / 20 : ℝ) • e2) := by
      have h1 := disagreementEnsemble_eq_neg_totalAgentInteractionMap_error
        oneAgentOneTargetGraph
        (SystemCellularSheaf stateDependentEffectivenessSystem (fun _ ↦ 2) stateDependentRes)
        hA6 (q t) (p t)
      have h0 := congrFun (congrArg WithLp.ofLp h1) 0
      rw [disagreementEnsemble_apply, totalAgentInteractionMap_stateDependent,
        LinearMap.id_apply, herr_eq t] at h0
      simpa using h0
    rw [MultiAgentTrackingSystem.agentVelocity_def]
    dsimp only
    rw [decentralizedControlInput_def, heta, ← neg_smul, matVecEuclidean_smul,
      matVecEuclidean_smul, matVecEuclidean_smul, smul_smul,
      show (-20 : ℝ) * -(1 / 20 : ℝ) = 1 by norm_num, one_smul, zero_add, add_zero]
    change e2 = matVecEuclidean (stateDependentEffectivenessSystem.g 0 ((q t).ofLp 0) t)
      (matVecEuclidean (stateDependentEffectivenessSystem.gPinv 0 ((q t).ofLp 0) t) e2)
    exact (stateDependentEffectivenessSystem.g_matVecEuclidean_gPinv hA2 0 _ ht e2).symm
  · intro k t _
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hd : HasDerivAt (fun τ : ℝ ↦ τ • e3) e3 t := by
      simpa using (hasDerivAt_id t).smul_const e3
    rw [MultiAgentTrackingSystem.targetVelocity_def]
    simpa [p, e3] using hd.hasDerivWithinAt
  · intro t _
    change ‖trackingError _ _ hA6 (q t) (p t)‖ ≤ _
    rw [herr_eq t]
    have hnorm_e : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 20 : ℝ) • e2 :
        C0 (agentSubsheaf
          (SystemCellularSheaf stateDependentEffectivenessSystem
            (fun _ ↦ 2) stateDependentRes)))‖ = 1 / 20 := by
      rw [PiLp.norm_eq_of_L2]
      simp [e2, norm_smul]
    rw [hnorm_e]
    have hω_ge : 1 ≤ omegaBarTotal (m := fun _ ↦ 2) (res := stateDependentRes)
        stateDependentEffectivenessSystem oneAgentOneTargetGraph (fun _ ↦ 1) := by
      rw [omegaBarTotal_def, maxAgentTargetCount_def, lambdaMinH_stateDependent, div_one]
      have hsup : (univ.sup' univ_nonempty (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : ℝ))) = 1 :=
        le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
          (le_sup' (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : ℝ)) (mem_univ (Sum.inl 0)))
      rw [hsup]
      have hB := sigmaMaxB_stateDependent_nonneg
      norm_num
      linarith
    have hμ_ge : 1 / 40 ≤ muConst (m := fun _ ↦ 2) (res := stateDependentRes)
        stateDependentEffectivenessSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20 := by
      rw [muConst_def, lambdaMinH_stateDependent, zero_add]
      nlinarith
    rw [ultimateRadius_def, div_one, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    exact Real.sqrt_le_sqrt (by linarith)
  · have hu_norm : ∀ t : ℝ, ‖ensembleControlInput stateDependentEffectivenessSystem
        oneAgentOneTargetGraph hA6 20 (q t) (p t) t‖ = 1 + (t - 1 / 20) ^ 2 := fun t ↦ by
      rw [ensembleControlInput_def, totalAgentInteractionMap_stateDependent,
        LinearMap.id_apply, herr_eq t, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 20),
        PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, blkDiagPinv_apply,
        pinv_stateDependent]
      have hsc : matVecEuclidean
          ((1 + ‖(t - 1 / 20 : ℝ) • e2‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((1 / 20 : ℝ) • e2) = (1 + (t - 1 / 20) ^ 2) • ((1 / 20 : ℝ) • e2) := by
        have hne2 : ‖e2‖ = 1 := by simp [e2]
        have hn : ‖(t - 1 / 20 : ℝ) • e2‖ ^ 2 = (t - 1 / 20) ^ 2 := by
          rw [norm_smul, hne2, mul_one, Real.norm_eq_abs, sq_abs]
        rw [hn]
        ext a
        rw [matVecEuclidean_ofLp]
        fin_cases a <;> simp [Matrix.mulVec, dotProduct]
      rw [hsc, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20),
        show ‖e2‖ = 1 by simp [e2], mul_one,
        Real.sqrt_sq (by positivity)]
      ring
    simp_rw [hu_norm]
    have hshift : Tendsto (fun t : ℝ ↦ t - 1 / 20) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hsq : Tendsto (fun t : ℝ ↦ (t - 1 / 20) ^ 2) atTop atTop := by
      simpa [sq] using Tendsto.atTop_mul_atTop₀ hshift hshift
    exact tendsto_const_nhds.add_atTop hsq

/-! ### 3. Concrete Heterogeneous 2D-USV / 3D-UAV Joint Non-Vacuity Theorem -/

/-- Concrete heterogeneous multi-agent tracking system with 1 surface agent (USV in $\mathbb{R}^2$,
`Sum.inl 0`) tracking 1 aerial target (UAV in $\mathbb{R}^3$, `Sum.inr 0`):
- $t_0 = 0$, $n_{\mathrm{USV}} = 2$, $n_{\mathrm{UAV}} = 3$, $s_{\mathrm{USV}} = 2$,
- Linearly damped drift dynamics $f_v(x, t) = -x$,
- Identity control effectiveness matrix $g_0(q, t) = I_2 \in \mathbb{R}^{2 \times 2}$,
- Bounded disturbances $\omega_v(t) = 0$ with bound $\overline{\omega}_v = 1$. -/
abbrev usvUavTrackingSystem : MultiAgentTrackingSystem (Fin 1) (Fin 1) where
  t₀ := 0
  ht₀ := le_rfl
  n := usvTracksUavDim
  s _ := 2
  hs _ := by decide
  f _ x _ := -x
  g _ _ _ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ω _ _ := 0

/-- Restriction map family for `usvUavTrackingSystem` matching `usvTracksUavSheaf` (Example 4):
$\mathcal{F}_{\mathrm{USV} \trianglelefteqslant e} = I_2$ and
$\mathcal{F}_{\mathrm{UAV} \trianglelefteqslant e} = P$ (`planarProjMap`). -/
abbrev usvUavRes (v : Fin 1 ⊕ Fin 1) (_e : Sym2 (Fin 1 ⊕ Fin 1)) :
    EuclideanSpace ℝ (Fin (usvUavTrackingSystem.n v)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  match v with
  | Sum.inl _ => LinearMap.id
  | Sum.inr _ => planarProjMap

private lemma lambdaMinH_usvUav :
    lambdaMinH oneAgentOneTargetGraph
      (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes) = 1 :=
  lambdaMinH_usvTracksUav

private lemma sigmaMaxB_usvUav_le_one :
    sigmaMaxB oneAgentOneTargetGraph
      (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes) ≤ 1 :=
  sigmaMaxB_usvTracksUav_le_one

private lemma ultimateRadius_usvUavTrackingSystem_lt_one :
    ultimateRadius (m := fun _ ↦ 2) (res := usvUavRes)
      usvUavTrackingSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20 1 < 1 := by
  have hωBar_le : omegaBarTotal (m := fun _ ↦ 2) (res := usvUavRes)
      usvUavTrackingSystem oneAgentOneTargetGraph (fun _ ↦ 1) ≤ 2 := by
    rw [omegaBarTotal_def, maxAgentTargetCount_def, lambdaMinH_usvUav, div_one]
    have hsup : (univ.sup' univ_nonempty (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : ℝ))) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (le_sup' (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : ℝ)) (mem_univ (Sum.inl 0)))
    rw [hsup]
    have hB := sigmaMaxB_usvUav_le_one
    norm_num at hB ⊢
    linarith
  have hωBar_pos := omegaBarTotal_pos (m := fun _ ↦ 2) (res := usvUavRes)
    usvUavTrackingSystem oneAgentOneTargetGraph
    (fun v ↦ ⟨continuous_const, zero_lt_one, fun _ _ ↦ by
      change ‖(0 : EuclideanSpace ℝ (Fin (usvTracksUavDim v)))‖ ≤ 1
      rw [norm_zero]
      exact zero_le_one⟩)
    (lambdaMinH_pos oneAgentOneTargetGraph
      (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes)
      assumption6_usvTracksUav)
  have hμ_le : muConst (m := fun _ ↦ 2) (res := usvUavRes)
      usvUavTrackingSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20 ≤ 1 / 10 := by
    rw [muConst_def, lambdaMinH_usvUav, zero_add]
    nlinarith
  have hμ_nonneg : 0 ≤ muConst (m := fun _ ↦ 2) (res := usvUavRes)
      usvUavTrackingSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20 := by
    rw [muConst_def, lambdaMinH_usvUav]
    positivity
  rw [ultimateRadius_def, div_one]
  calc Real.sqrt (muConst (m := fun _ ↦ 2) (res := usvUavRes)
          usvUavTrackingSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20)
      < Real.sqrt 1 := Real.sqrt_lt_sqrt hμ_nonneg (by linarith)
    _ = 1 := Real.sqrt_one

/-- **Concrete Witness of Theorem 1's Sufficient Gain Condition**:
For the heterogeneous 2D-USV / 3D-UAV tracking system `usvUavTrackingSystem` over
`oneAgentOneTargetGraph` with $\rho(r) = 1 + r$, $\overline{\omega}_v = 1$, $\overline{f} = 0$,
$k_1 = 20$, and $\lambda_V = 1$, $k_{\min} = 10 > \rho(2\sqrt{\mu/\lambda_V}) + \lambda_V$. -/
theorem sufficientGainCondition_usvUavTrackingSystem :
    SufficientGainCondition (m := fun _ ↦ 2) (res := usvUavRes)
      usvUavTrackingSystem oneAgentOneTargetGraph (fun r ↦ 1 + r) (fun _ ↦ 1) 0 20 1 := by
  have hrU_lt := ultimateRadius_usvUavTrackingSystem_lt_one
  rw [SufficientGainCondition_def, kMin_def, lambdaMinH_usvUav]
  linarith

/-- **Intended-Domain Heterogeneous Joint Non-Vacuity Theorem**:
The concrete heterogeneous 2D-USV ($\mathbb{R}^2$) / 3D-UAV ($\mathbb{R}^3$) tracking system
`usvUavTrackingSystem` over `oneAgentOneTargetGraph` with projection sheaf `usvTracksUavSheaf`
(Example 4) simultaneously satisfies **Assumptions 1–7**, $\lambda_{\min}\{\mathcal{H}\} = 1 > 0$,
$\overline{\rho} \in \mathcal{K}_\infty$ for $\rho(r) = 1 + r$, the drift-mismatch bound
$\|\tilde{f}\| \le \rho(\|\mathbf{e}\|)\|\mathbf{e}\|$, the Theorem 1 **`SufficientGainCondition`**
($k_1 = 20, \lambda_V = 1$), admits a nonzero initial tracking error $\mathbf{e}_0 \in \mathcal{S}$,
and yields the full global complete unique solution and exponential tracking convergence conclusion
of Theorem 1 for any continuous target trajectory $\mathbf{p}$ on $[0, \infty)$. -/
theorem usvUavTrackingSystem_joint_theorem1_nonvacuous :
    usvUavTrackingSystem.Assumption1_DriftC1 ∧
    usvUavTrackingSystem.Assumption2_ControlEffectiveness ∧
    usvUavTrackingSystem.Assumption3_DisturbanceBound (fun _ ↦ 1) ∧
    usvUavTrackingSystem.Assumption4_PinvBounded ∧
    Assumption5_CommunicationTopology oneAgentOneTargetGraph ∧
    ∃ hA6 : Assumption6_TrivialRelativeCohomology oneAgentOneTargetGraph
        (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes),
      Assumption7_BoundedDifference usvUavTrackingSystem oneAgentOneTargetGraph hA6 0 ∧
      0 < lambdaMinH oneAgentOneTargetGraph
        (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes) ∧
      ODE.IsClassKInf (rhoBar fun r : ℝ ↦ 1 + r) ∧
      SufficientGainCondition (m := fun _ ↦ 2) (res := usvUavRes)
        usvUavTrackingSystem oneAgentOneTargetGraph (fun r ↦ 1 + r) (fun _ ↦ 1) 0 20 1 ∧
      ∃ e₀ : C0 (agentSubsheaf
          (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes)),
        e₀ ≠ 0 ∧
        e₀ ∈ initialConditionSetS (m := fun _ ↦ 2) (res := usvUavRes)
          usvUavTrackingSystem oneAgentOneTargetGraph (fun r ↦ 1 + r) (fun _ ↦ 1) 0 20 1 ∧
        ∀ p : ℝ → C0 (targetSubsheaf
            (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes)),
          ContinuousOn p (Ici 0) →
          ∃ e : ℝ → C0 (agentSubsheaf
              (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes)),
            SatisfiesClosedLoopIVP usvUavTrackingSystem oneAgentOneTargetGraph hA6 20 p e₀ e ∧
            ∀ t ≥ (0 : ℝ),
              e t ∈ stateRegionD (m := fun _ ↦ 2) (res := usvUavRes)
                usvUavTrackingSystem oneAgentOneTargetGraph (fun r ↦ 1 + r) 20 1 ∧
              ‖e t‖ ≤ Real.sqrt (Real.exp (-2 * 1 * (t - 0)) * ‖e₀‖ ^ 2 +
                (muConst (m := fun _ ↦ 2) (res := usvUavRes)
                  usvUavTrackingSystem oneAgentOneTargetGraph (fun _ ↦ 1) 0 20 / 1) *
                  (1 - Real.exp (-2 * 1 * (t - 0)))) := by
  have hA1 : usvUavTrackingSystem.Assumption1_DriftC1 := fun _ ↦ contDiff_fst.neg
  have hA2 : usvUavTrackingSystem.Assumption2_ControlEffectiveness := fun i ↦ by
    refine ⟨fun _ _ _ ↦ ?_, continuous_const, fun _ ↦ ⟨1, zero_le_one, fun _ _ u ↦ ?_⟩⟩
    · change (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2
      rw [Matrix.rank_one, Fintype.card_fin]
    · change ‖matVecEuclidean (1 : Matrix (Fin 2) (Fin 2) ℝ) u‖ ≤ 1 * ‖u‖
      rw [matVecEuclidean_one, one_mul]
  have hA3 : usvUavTrackingSystem.Assumption3_DisturbanceBound (fun _ ↦ 1) := fun v ↦
    ⟨continuous_const, zero_lt_one, fun _ _ ↦ by
      change ‖(0 : EuclideanSpace ℝ (Fin (usvTracksUavDim v)))‖ ≤ 1
      rw [norm_zero]
      exact zero_le_one⟩
  have hpinv : ∀ (i : Fin 1) (qi : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      usvUavTrackingSystem.gPinv i qi t = (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun i qi t ↦ by
    rw [usvUavTrackingSystem.gPinv_def]
    exact Matrix.pinv_one
  have hA4 : usvUavTrackingSystem.Assumption4_PinvBounded := fun i ↦ by
    have hfun : Function.uncurry (usvUavTrackingSystem.gPinv i) =
        fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext ⟨qi, t⟩ a b
      rw [Function.uncurry_apply_pair, hpinv i qi t]
    refine ⟨by rw [hfun]; exact continuous_const, fun qi ↦ ⟨1, zero_le_one, fun t _ v ↦ ?_⟩⟩
    rw [hpinv i qi t, matVecEuclidean_one, one_mul]
  have hA5 : Assumption5_CommunicationTopology oneAgentOneTargetGraph :=
    assumption5_oneAgentOneTargetGraph
  have hA6 : Assumption6_TrivialRelativeCohomology oneAgentOneTargetGraph
      (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes) :=
    assumption6_usvTracksUav
  have hA7 : Assumption7_BoundedDifference usvUavTrackingSystem oneAgentOneTargetGraph hA6 0 := by
    refine ⟨le_rfl, fun p t _ ↦ ?_⟩
    have hfp : ensembleTargetDrift (m := fun _ ↦ 2) (res := usvUavRes)
        usvUavTrackingSystem p t = -p := PiLp.ext fun _ ↦ rfl
    have hfq : ∀ q : C0 (agentSubsheaf
        (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes)),
        ensembleAgentDrift (m := fun _ ↦ 2) (res := usvUavRes)
          usvUavTrackingSystem q t = -q := fun _ ↦ PiLp.ext fun _ ↦ rfl
    have hdisc : dynamicsDiscrepancy usvUavTrackingSystem oneAgentOneTargetGraph hA6 p t = 0 := by
      rw [dynamicsDiscrepancy_def, hfp, hfq, harmonicTargetExtension_eq_map,
        harmonicTargetExtension_eq_map, map_neg, sub_neg_eq_add, neg_add_cancel]
    rw [hdisc, norm_zero]
  have hlam : 0 < lambdaMinH oneAgentOneTargetGraph
      (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes) :=
    lambdaMinH_pos oneAgentOneTargetGraph
      (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes) hA6
  have hρBar : ODE.IsClassKInf (rhoBar fun r : ℝ ↦ 1 + r) := by
    simpa [one_mul] using isClassKInf_rhoBar_affine 1 zero_lt_one
  have hrU_lt := ultimateRadius_usvUavTrackingSystem_lt_one
  have hgain : SufficientGainCondition (m := fun _ ↦ 2) (res := usvUavRes)
      usvUavTrackingSystem oneAgentOneTargetGraph (fun r ↦ 1 + r) (fun _ ↦ 1) 0 20 1 :=
    sufficientGainCondition_usvUavTrackingSystem
  let e₀ : C0 (agentSubsheaf
      (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes)) :=
    WithLp.toLp 2 fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he₀_norm
    norm_num at he₀_norm
  have hχ_eq : chiRadius (m := fun _ ↦ 2) (res := usvUavRes)
      usvUavTrackingSystem oneAgentOneTargetGraph (fun r ↦ 1 + r) 20 1 = 8 := by
    rw [chiRadius_def, kMin_def, lambdaMinH_usvUav]
    have hrb : rhoBar (fun r : ℝ ↦ 1 + r) = id := by ext r; rw [rhoBar_def]; simp
    rw [hrb]
    have h8 : (1 / 2 * 20 * 1 - 1 - (1 + 0) : ℝ) = 8 := by norm_num
    rw [h8]
    exact ODE.classKInfInv_apply ODE.isClassKInf_id (by norm_num)
  have he₀_mem : e₀ ∈ initialConditionSetS (m := fun _ ↦ 2) (res := usvUavRes)
      usvUavTrackingSystem oneAgentOneTargetGraph (fun r ↦ 1 + r) (fun _ ↦ 1) 0 20 1 := by
    change ‖e₀‖ ≤ _
    rw [he₀_norm, hχ_eq]
    linarith
  refine ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hlam, hρBar, hgain, e₀, he₀_ne, he₀_mem, ?_⟩
  intro p hp_cont
  have hmod : ∀ τ ≥ (0 : ℝ),
      ∀ x : C0 (agentSubsheaf (SystemCellularSheaf usvUavTrackingSystem (fun _ ↦ 2) usvUavRes)),
        ‖driftMismatch usvUavTrackingSystem oneAgentOneTargetGraph hA6 x (p τ) τ‖ ≤
          (1 + ‖x‖) * ‖x‖ := fun τ _ x ↦ by
    have hdm : driftMismatch usvUavTrackingSystem oneAgentOneTargetGraph hA6 x (p τ) τ = -x := by
      rw [driftMismatch_def]
      refine PiLp.ext fun i ↦ ?_
      rw [WithLp.ofLp_sub, Pi.sub_apply, ensembleAgentDrift_apply, ensembleAgentDrift_apply]
      simp only [usvUavTrackingSystem, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_neg, Pi.neg_apply]
      abel
    rw [hdm, norm_neg]
    nlinarith [norm_nonneg x]
  obtain ⟨e, hivp, _, hbound⟩ :=
    theorem1_complete_solution_existence_and_convergence (m := fun _ ↦ 2) (res := usvUavRes)
      usvUavTrackingSystem oneAgentOneTargetGraph hA1 hA3 hA6 hA7 hρBar
      (k₁ := 20) (lamV := 1) (by norm_num) zero_lt_one hgain hp_cont hmod he₀_mem
  exact ⟨e, hivp, fun t ht ↦ ⟨(hbound t ht).2.1, (hbound t ht).2.2⟩⟩

end Papers.arxiv_2512_24886
