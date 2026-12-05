module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.RichardsonStep

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CNN Expressivity for Projected Richardson and Parametric Obstacle Solutions

This module formalizes `Theorem \ref{theorem: CNN for richardson}` and
`Corollary \ref{theorem: full CNN from richardson}` of Martin Eigel, Cosmas Heiß, and
Janina E. Schütte, *Multi-level Neural Networks for high-dimensional parametric obstacle problems*
(`arXiv:2504.05026v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Projected Richardson CNN expressivity** (`Theorem \ref{theorem: CNN for richardson}`):
   * `exists_cnn_approx_projectedRichardson_supNorm`: `supNorm` approximation of `m` projected
     Richardson iterations on `(u, κ, f, φ) ∈ [-M, M]^{4 × n × n}` with sharp linear parameter
     bound `Ψ.paramCount ≤ C * m` for `1 ≤ m` (`Ψ.paramCount ≤ C * max m 1` for all `m ∈ ℕ`,
     `C` independent of `ω, M, ε, m, n`).
   * `exists_cnn_approx_projectedRichardson`: arbitrary finite-element `‖·‖_{V_h}` approximation
     using `norm_feExpand_sub_le_of_supNorm`.
2. **Full CNN expressivity for the parametric obstacle problem**
   (`Corollary \ref{theorem: full CNN from richardson}`):
   * `exists_cnn_approx_obstacle_solution`: combining `exists_cnn_approx_projectedRichardson`,
     `damping_contraction_uniform`, `discreteEnergyNorm_projectedRichardsonIter_sub_le_apriori`,
     uniform spectral condition and eigenvalue bounds across `y ∈ Γ`, and logarithmic iteration
     count `m = ⌈log(ε / (2 * √κ_uni)) / log γ_uni⌉` (`Ψ.paramCount ≤ C * m` for `1 ≤ m`,
     `Ψ.paramCount ≤ C * max m 1` when `m = 0` e.g. at large tolerance `ε ≥ 2 * √κ_hi`).
-/

public section

open Matrix

namespace Papers.arxiv_2504_05026

/-! ### 1. `Theorem \ref{theorem: CNN for richardson}` -/

section ProjectedRichardsonExpressivity

private def richReadoutLayer : Conv2DLayer 9 1 1 1 1 0 where
  weight _ ci _ _ := if ci.1 = 0 then 1 else 0
  bias _ := 0

private lemma eval_richReadoutLayer {n : ℕ} (s : GridTensor 9 n n) :
    richReadoutLayer.eval (hOut := n) (wOut := n) s = fun _ i j ↦ s 0 i j := by
  ext co i j
  have hc : co = 0 := Subsingleton.elim co 0
  subst hc
  simp only [richReadoutLayer, Conv2DLayer.eval_1x1, zero_add]
  rw [Finset.sum_eq_single (0 : Fin 9)]
  · simp
  · intro b _ hne; have : b.1 ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private def richZeroStepReadoutLayer : Conv2DLayer 4 1 1 1 1 0 where
  weight _ ci _ _ := if ci.1 = 0 then 1 else 0
  bias _ := 0

private lemma eval_richZeroStepReadoutLayer {n : ℕ} (u κ f φ : GridTensor 1 n n) :
    richZeroStepReadoutLayer.eval (hOut := n) (wOut := n) (stack4 u κ f φ) = u := by
  ext c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  simp only [richZeroStepReadoutLayer, Conv2DLayer.eval_1x1, zero_add]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp [stack4_apply]
  · intro b _ hne; have : b.1 ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Theorem 1 (`\label{theorem: CNN for richardson}`, uniform `supNorm` form)**:
There exists a universal constant `C : ℕ` (independent of `ω, M, ε, m, n`) such that for any
`ω > 0`, `M > 0`, `ε > 0`, and `m, n ∈ ℕ`, there exists `Ψ : Conv2DNet 4 1` approximating the
`m`-step projected Richardson iterate on `(u, κ, f, φ) ∈ [-M, M]^{4 × n × n}` within `ε` in
`supNorm`, with sharp linear parameter bound `Ψ.paramCount ≤ C * m` for `1 ≤ m` (and
`Ψ.paramCount ≤ C * max m 1` for all `m ∈ ℕ`, accounting for the unavoidable `1 ≤ Ψ.paramCount`
when `m = 0`). -/
theorem exists_cnn_approx_projectedRichardson_supNorm {τ : ℝ → ℝ}
    (hτ : SatisfiesActivationAssump τ) :
    ∃ C : ℕ, ∀ (ω M ε : ℝ), 0 < ω → 0 < M → 0 < ε → ∀ (m n : ℕ),
      ∃ Ψ : Conv2DNet 4 1,
        (1 ≤ m → Ψ.paramCount ≤ C * m) ∧
        Ψ.paramCount ≤ C * max m 1 ∧
        ∀ (u κ f φ : GridTensor 1 n n),
          u.inBox M → κ.inBox M → f.inBox M → φ.inBox M →
            (Ψ.realize τ (stack4 u κ f φ) -
              vecToGrid ((fun v ↦ projectedRichardsonStep (uniformP1StiffnessMatrix κ)
                (gridToVec f) (gridToVec φ) ω v)^[m] (gridToVec u))).supNorm ≤ ε := by
  obtain ⟨C_step, hstep⟩ := exists_cnn_approx_richStateStep hτ
  let C_init : ℕ := 333
  let C : ℕ := 8 * C_step + 2 * C_init + 5
  refine ⟨C, fun ω M ε hω hM hε m n ↦ ?_⟩
  cases m with
  | zero =>
    refine ⟨.linear richZeroStepReadoutLayer, fun hm ↦ by omega, ?_,
      fun u κ f φ _ _ _ _ ↦ ?_⟩
    · simp only [Conv2DNet.paramCount_linear, Conv2DLayer.paramCount_eq, C]
      rw [show max (0 : ℕ) 1 = 1 from rfl, mul_one]
      omega
    · rw [Conv2DNet.realize_linear, eval_richZeroStepReadoutLayer]
      have hid : vecToGrid (gridToVec u) = u := vecToGrid_gridToVec u
      simp [hid, hε.le]
  | succ k =>
    have hg_approx : ∀ (R δ : ℝ), 0 < R → 0 < δ → ∃ Ψ_s : Conv2DNet 9 9,
        Ψ_s.paramCount ≤ C_step ∧
        ∀ y : GridTensor 9 n n, y.inBox R → (Ψ_s.realize τ y - richStateStep ω y).supNorm ≤ δ :=
      fun R δ hR hδ ↦ hstep ω hω R δ hR hδ n
    have hf_box : ∀ x : GridTensor 4 n n, x.inBox M →
        (initTriangleLiftLayer.eval (hOut := n) (wOut := n) x).inBox M :=
      fun _ hx ↦ inBox_eval_initTriangleLiftLayer hM.le hx
    have hf_approx : ∀ δ > 0, ∃ Ψ_f : Conv2DNet 4 9, Ψ_f.paramCount ≤ C_init ∧
        ∀ x : GridTensor 4 n n, x.inBox M →
          (Ψ_f.realize τ x - initTriangleLiftLayer.eval (hOut := n) (wOut := n) x).supNorm ≤
            δ := by
      intro δ hδ
      refine ⟨.linear initTriangleLiftLayer,
        by rw [Conv2DNet.paramCount_linear, initTriangleLiftLayer_paramCount], fun x _ ↦ ?_⟩
      simp [hδ.le]
    have hg_cont : ContinuousOn (fun y : GridTensor 9 n n ↦ (richStateStep ω)^[k + 1] y)
        {y : GridTensor 9 n n | y.inBox (M + 1)} :=
      (Continuous.iterate (continuous_richStateStep (n := n) ω) (k + 1)).continuousOn
    have hg_approx_M1 : ∀ δ > 0, ∃ Ψ_g : Conv2DNet 9 9,
        Ψ_g.paramCount ≤ 4 * C_step * (k + 1) ∧
        ∀ y : GridTensor 9 n n, y.inBox (M + 1) →
          (Ψ_g.realize τ y - (richStateStep ω)^[k + 1] y).supNorm ≤ δ := by
      intro δ hδ
      let M_bound' : ℕ → ℝ := Nat.rec (M + 1) (fun _ r ↦ (1 + ω + 8 * ω * r) * r)
      have hM_pos' : ∀ j, 0 < M_bound' j := by
        intro j
        induction j with
        | zero => change 0 < M + 1; linarith
        | succ j ih =>
          change 0 < (1 + ω + 8 * ω * M_bound' j) * M_bound' j
          positivity
      have hbox' : ∀ j (s : GridTensor 9 n n), s.inBox (M_bound' 0) →
          ((richStateStep ω)^[j] s).inBox (M_bound' j) := by
        intro j s hs
        induction j with
        | zero => exact hs
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact inBox_richStateStep hω (hM_pos' j) _ ih
      obtain ⟨Ψ_g, hgp, _, hg_app⟩ := exists_cnn_approx_iter hτ
        (continuous_richStateStep (n := n) ω) hg_approx M_bound' hM_pos' hbox' (k + 1)
        (Nat.succ_pos k) δ hδ
      exact ⟨Ψ_g, hgp, hg_app⟩
    obtain ⟨Ψ_body, hbody_param, hbody_approx⟩ := exists_cnn_approx_comp_le hτ hM hM
      hf_box hg_cont hf_approx hg_approx_M1 ε hε
    let Ψ := Conv2DNet.appendReadout1x1 richReadoutLayer Ψ_body
    have hΨ_pos : Ψ.paramCount ≤ C * (k + 1) := by
      have hp1 : Ψ.paramCount ≤ Ψ_body.paramCount :=
        Conv2DNet.paramCount_appendReadout1x1_le (by decide) richReadoutLayer Ψ_body
      have hring : 4 * C_step * (k + 1) + (4 * C_step * (k + 1) + C_init) + C_init =
          8 * C_step * (k + 1) + 2 * C_init := by ring
      have hp2 : Ψ_body.paramCount ≤ 8 * C_step * (k + 1) + 2 * C_init := by
        rw [hring] at hbody_param
        exact hbody_param
      have hC_ge : 8 * C_step * (k + 1) + 2 * C_init ≤ C * (k + 1) := by
        calc
          8 * C_step * (k + 1) + 2 * C_init
            ≤ 8 * C_step * (k + 1) + 2 * C_init * (k + 1) + 5 * (k + 1) := by
              have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
              have h2 : 2 * C_init ≤ 2 * C_init * (k + 1) :=
                Nat.le_mul_of_pos_right _ hk1
              omega
          _ = C * (k + 1) := by dsimp only [C]; ring
      exact hp1.trans (hp2.trans hC_ge)
    have hΨ_max : Ψ.paramCount ≤ C * max (k + 1) 1 := by
      rw [Nat.max_eq_left (Nat.succ_pos k)]
      exact hΨ_pos
    refine ⟨Ψ, fun _ ↦ hΨ_pos, hΨ_max, fun u κ f φ hu hκ hf hφ ↦ ?_⟩
    rw [Conv2DNet.realize_appendReadout1x1, eval_richReadoutLayer,
      GridTensor.supNorm_sub_le_iff hε.le]
    intro c i j
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    have hbody := (GridTensor.supNorm_sub_le_iff hε.le _ _).mp
      (hbody_approx (stack4 u κ f φ) (inBox_stack4 hu hκ hf hφ)) 0 i j
    rw [eval_initTriangleLiftLayer] at hbody
    have hrich := (richStateStep_iter_eq_projectedRichardson ω u κ f φ (k + 1)).1 i j
    rw [hrich] at hbody
    simpa [vecToGrid_apply] using hbody

/-- **Theorem 1 (`\label{theorem: CNN for richardson}`, `V_h` norm form)**:
There exists a universal constant `C : ℕ` (independent of `ω, M, ε, m, n, V_h, basis`) such that
for any `ω, M, ε > 0`, `m, n ∈ ℕ`, normed space `V_h`, and `basis : Basis (Fin (n * n)) ℝ V_h`,
there exists a CNN `Ψ : Conv2DNet 4 1` with `Ψ.paramCount ≤ C * m` for `1 ≤ m` (`Ψ.paramCount ≤
C * max m 1` for all `m ∈ ℕ`) satisfying
`‖feExpand basis (gridToVec (Ψ.realize τ (stack4 u κ f φ))) - feExpand basis u^(m)‖_{V_h} ≤ ε`. -/
theorem exists_cnn_approx_projectedRichardson {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C : ℕ, ∀ (ω M ε : ℝ), 0 < ω → 0 < M → 0 < ε → ∀ (m n : ℕ)
      {V_h : Type*} [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
      (basis : Module.Basis (Fin (n * n)) ℝ V_h),
      ∃ Ψ : Conv2DNet 4 1,
        (1 ≤ m → Ψ.paramCount ≤ C * m) ∧
        Ψ.paramCount ≤ C * max m 1 ∧
        ∀ (u κ f φ : GridTensor 1 n n),
          u.inBox M → κ.inBox M → f.inBox M → φ.inBox M →
            ‖feExpand basis (gridToVec (Ψ.realize τ (stack4 u κ f φ))) -
              feExpand basis ((fun v ↦ projectedRichardsonStep (uniformP1StiffnessMatrix κ)
                (gridToVec f) (gridToVec φ) ω v)^[m] (gridToVec u))‖ ≤ ε := by
  obtain ⟨C, hsup⟩ := exists_cnn_approx_projectedRichardson_supNorm hτ
  refine ⟨C, fun ω M ε hω hM hε m n V_h _ _ basis ↦ ?_⟩
  let S_b : ℝ := ∑ idx : Fin (n * n), ‖basis idx‖
  let δ : ℝ := ε / (S_b + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨Ψ, hparam1, hparam2, happrox⟩ := hsup ω M δ hω hM hδ m n
  refine ⟨Ψ, hparam1, hparam2, fun u κ f φ hu hκ hf hφ ↦ ?_⟩
  have hnorm := norm_feExpand_sub_le_of_supNorm basis (Ψ.realize τ (stack4 u κ f φ))
    (vecToGrid ((fun v ↦ projectedRichardsonStep (uniformP1StiffnessMatrix κ)
      (gridToVec f) (gridToVec φ) ω v)^[m] (gridToVec u)))
  rw [gridToVec_vecToGrid] at hnorm
  have hsb : 0 ≤ S_b := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h1 := happrox u κ f φ hu hκ hf hφ
  calc
    ‖feExpand basis (gridToVec (Ψ.realize τ (stack4 u κ f φ))) -
        feExpand basis ((fun v ↦ projectedRichardsonStep (uniformP1StiffnessMatrix κ)
          (gridToVec f) (gridToVec φ) ω v)^[m] (gridToVec u))‖
      ≤ S_b * δ := hnorm.trans (mul_le_mul_of_nonneg_left h1 hsb)
    _ ≤ (S_b + 1) * (ε / (S_b + 1)) := by
        gcongr
        linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

end ProjectedRichardsonExpressivity

/-! ### 2. `Corollary \ref{theorem: full CNN from richardson}` -/

section ParametricObstacleCNNCorollary

private lemma minEigenvalue_stiffnessMatrix_ge_gram {N : ℕ} [NeZero N]
    {V_h : Type*} [NormedAddCommGroup V_h] [InnerProductSpace ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h)
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} (hsym : ∀ u v, a_y u v = a_y v u)
    {C_lb : ℝ} (hClb : 0 < C_lb) (hellip_lo : ∀ v : V_h, C_lb * ‖v‖ ^ 2 ≤ a_y v v) :
    C_lb * (Matrix.isSymm_gramMass (LinearMap.id : V_h →ₗ[ℝ] V_h) basis).minEigenvalue ≤
      (posDef_stiffnessMatrix basis hsym hClb hellip_lo).isHermitian.isSymm.minEigenvalue := by
  have hray : ∀ c : Fin N → ℝ,
      (C_lb * (Matrix.isSymm_gramMass (LinearMap.id : V_h →ₗ[ℝ] V_h) basis).minEigenvalue) *
        dotProduct c c ≤
      dotProduct c (stiffnessMatrix a_y basis *ᵥ c) := by
    intro c
    rw [stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness]
    have hgram := (Matrix.isSymm_gramMass (LinearMap.id : V_h →ₗ[ℝ] V_h)
      basis).minEigenvalue_mul_dotProduct_le c
    rw [Matrix.dotProduct_mulVec_gramMass_self] at hgram
    dsimp only [LinearMap.id_apply] at hgram
    calc
      (C_lb * (Matrix.isSymm_gramMass (LinearMap.id : V_h →ₗ[ℝ] V_h) basis).minEigenvalue) *
          dotProduct c c
        = C_lb * ((Matrix.isSymm_gramMass (LinearMap.id : V_h →ₗ[ℝ] V_h) basis).minEigenvalue *
            dotProduct c c) := by ring
      _ ≤ C_lb * ‖∑ i, c i • basis i‖ ^ 2 := mul_le_mul_of_nonneg_left hgram hClb.le
      _ ≤ a_y (∑ i, c i • basis i) (∑ i, c i • basis i) := hellip_lo _
  exact (posDef_stiffnessMatrix basis hsym hClb
    hellip_lo).isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le hray

/-- **Corollary 2**:
Let `C` be the universal constant from `exists_cnn_approx_projectedRichardson`. Under uniform
ellipticity `C_lb ‖v‖² ≤ a_y(v, v) ≤ C_ub ‖grad v‖²`, uniform norm equivalence
`c_H1 ‖v‖_{a_y} ≤ ‖v‖ ≤ C_H1 ‖v‖_{a_y}`, and reverse Poincaré `‖grad v‖ ≤ C_Vh ‖ι_L2 v‖`,
for any damping parameter `0 < ω ≤ (C_ub C_Vh² λ_max(M))⁻¹`, compact box bound `M > 0`, and
tolerance `0 < ε`, there exist an iteration count `m : ℕ` bounded logarithmically in `ε⁻¹`
and a single parameter-independent CNN `Ψ : Conv2DNet 4 1` with `Ψ.paramCount ≤ C * m` for
`1 ≤ m` (and `Ψ.paramCount ≤ C * max m 1` for all `m`, e.g. when `m = 0` at large tolerance
`ε ≥ 2 * √κ_hi` or deadbeat `ω * lo_eig = 1`) approximating the discrete obstacle solution
`u_vec y` uniformly across all `y ∈ Γ` within
`ε * (C_H1 ^ 2 * ‖f‖_{H⁻¹} + (C_H1 / c_H1) * ‖φ_h‖_{V_h})` (`main.tex` line 352). -/
theorem exists_cnn_approx_obstacle_solution {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C : ℕ, ∀ {Γ : Type*} {n : ℕ} [NeZero (n * n)]
      {V_h H_L2 G_h : Type*} [NormedAddCommGroup V_h] [InnerProductSpace ℝ V_h]
      [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
      [NormedAddCommGroup G_h] [NormedSpace ℝ G_h]
      {basis : Module.Basis (Fin (n * n)) ℝ V_h}
      {ι_L2 : V_h →ₗ[ℝ] H_L2} {grad : V_h →ₗ[ℝ] G_h}
      (a : Γ → V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ),
      (∀ y u v, a y u v = a y v u) →
      ∀ {C_lb C_ub c_H1 C_H1 C_Vh : ℝ},
      0 < C_lb → 0 < C_ub → 0 < c_H1 → 0 ≤ C_H1 →
      (∀ y (v : V_h), C_lb * ‖v‖ ^ 2 ≤ a y v v) →
      (∀ y (v : V_h), a y v v ≤ C_ub * ‖grad v‖ ^ 2) →
      (∀ y (v : V_h), c_H1 * energyNorm (a y) v ≤ ‖v‖) →
      (∀ y (v : V_h), ‖v‖ ≤ C_H1 * energyNorm (a y) v) →
      IsReversePoincare ι_L2 grad C_Vh →
      ∀ {ω : ℝ}, 0 < ω →
      ω ≤ (C_ub * C_Vh ^ 2 * (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue)⁻¹ →
      ∀ (f : StrongDual ℝ V_h) (f_grid φ_grid : GridTensor 1 n n),
      (∀ idx : Fin (n * n), f (basis idx) = gridToVec f_grid idx) →
      ∀ (κ_grid : Γ → GridTensor 1 n n),
      (∀ y : Γ, stiffnessMatrix (a y) basis = uniformP1StiffnessMatrix (κ_grid y)) →
      ∀ {M : ℝ}, 0 < M →
      f_grid.inBox M → φ_grid.inBox M →
      (∀ y : Γ, (κ_grid y).inBox M) →
      ∀ (u_vec : Γ → Fin (n * n) → ℝ),
      (∀ y : Γ,
        IsDiscreteObstacleSol (stiffnessMatrix (a y) basis) (gridToVec f_grid)
          (gridToVec φ_grid) (u_vec y)) →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ (m : ℕ) (Ψ : Conv2DNet 4 1),
        (1 ≤ m → Ψ.paramCount ≤ C * m) ∧
        Ψ.paramCount ≤ C * max m 1 ∧
        (∀ γ_lo : ℝ, 0 < γ_lo →
          γ_lo ≤ C_lb *
            (Matrix.isSymm_gramMass (LinearMap.id : V_h →ₗ[ℝ] V_h) basis).minEigenvalue →
          ∀ κ_hi : ℝ, 1 ≤ κ_hi →
            (C_ub * C_Vh ^ 2 * (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue) / γ_lo ≤
              κ_hi →
            0 < 1 - ω * γ_lo →
            m ≤ Nat.ceil (Real.log (ε / (2 * Real.sqrt κ_hi)) / Real.log (1 - ω * γ_lo))) ∧
        ∀ y : Γ,
          ‖feExpand basis (gridToVec (Ψ.realize τ (stack4 φ_grid (κ_grid y) f_grid φ_grid))) -
            feExpand basis (u_vec y)‖ ≤
          ε * (C_H1 ^ 2 * dualHminus1Norm f +
            (C_H1 / c_H1) * ‖feExpand basis (gridToVec φ_grid)‖) := by
  obtain ⟨C_rich, hrich⟩ := exists_cnn_approx_projectedRichardson hτ
  let C : ℕ := max C_rich 5
  refine ⟨C, fun {Γ n} _ {V_h H_L2 G_h} _ _ _ _ _ _ {basis ι_L2 grad} a hsym
      {C_lb C_ub c_H1 C_H1 C_Vh} hClb hCub hcH1 hCH1 hellip_lo hellip_hi hnorm_lo hnorm_hi hrev
      {ω} hω_pos hω_le f f_grid φ_grid hf_match κ_grid hA_match {M} hM hf_box hφ_box hκ_box
      u_vec hu_sol {ε} hε ↦ ?_⟩
  by_cases hΓ_empty : IsEmpty Γ
  · refine ⟨0, .linear richZeroStepReadoutLayer, fun hm ↦ by omega, ?_, ?_,
      fun y ↦ (hΓ_empty.false y).elim⟩
    · simp only [Conv2DNet.paramCount_linear, Conv2DLayer.paramCount_eq, C]
      rw [show max (0 : ℕ) 1 = 1 from rfl, mul_one]
      omega
    · intro _ _ _ _ _ _ _; exact Nat.zero_le _
  · obtain ⟨y₀⟩ : Nonempty Γ := not_isEmpty_iff.mp hΓ_empty
    have hinj_id : Function.Injective
        ((LinearMap.id : V_h →ₗ[ℝ] V_h).domRestrict (Submodule.span ℝ (Set.range basis))) :=
      fun _ _ hxy ↦ Subtype.ext hxy
    have hG_pos : (Matrix.gramMass (LinearMap.id : V_h →ₗ[ℝ] V_h) basis).PosDef :=
      Matrix.posDef_gramMass basis.linearIndependent hinj_id
    let μ_min : ℝ := (Matrix.isSymm_gramMass (LinearMap.id : V_h →ₗ[ℝ] V_h) basis).minEigenvalue
    have hμ_min_pos : 0 < μ_min := hG_pos.isSymm_minEigenvalue_pos
    let lo_eig : ℝ := C_lb * μ_min
    have hlo_pos : 0 < lo_eig := mul_pos hClb hμ_min_pos
    let hi_eig : ℝ := C_ub * C_Vh ^ 2 * (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue
    have hA₀ := posDef_stiffnessMatrix basis (hsym y₀) hClb (hellip_lo y₀)
    have hhi_ge_lo : lo_eig ≤ hi_eig := by
      have h1 := minEigenvalue_stiffnessMatrix_ge_gram basis (hsym y₀) hClb (hellip_lo y₀)
      have h2 := hA₀.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
      have h3 : hA₀.isHermitian.isSymm.maxEigenvalue ≤ hi_eig :=
        maxEigenvalue_stiffnessMatrix_le basis (hsym y₀) hCub.le (hellip_hi y₀) hrev
      exact h1.trans (h2.trans h3)
    have hhi_pos : 0 < hi_eig := lt_of_lt_of_le hlo_pos hhi_ge_lo
    let κ_uni : ℝ := max 1 (hi_eig / lo_eig)
    have hκ_ge1 : 1 ≤ κ_uni := le_max_left _ _
    have hsqrt_κ_pos : 0 < Real.sqrt κ_uni := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hκ_ge1)
    let γ_uni : ℝ := 1 - ω * lo_eig
    have hγ_lt1 : γ_uni < 1 := by dsimp only [γ_uni]; linarith [mul_pos hω_pos hlo_pos]
    have hω_hi : ω * hi_eig ≤ 1 := by
      have hω_le' : ω ≤ hi_eig⁻¹ := hω_le
      calc
        ω * hi_eig ≤ hi_eig⁻¹ * hi_eig := mul_le_mul_of_nonneg_right hω_le' hhi_pos.le
        _ = 1 := inv_mul_cancel₀ hhi_pos.ne'
    have hγ_nonneg : 0 ≤ γ_uni := by
      dsimp only [γ_uni]
      have : ω * lo_eig ≤ ω * hi_eig := mul_le_mul_of_nonneg_left hhi_ge_lo hω_pos.le
      linarith
    let δ_target : ℝ := ε / (2 * Real.sqrt κ_uni)
    have hδ_pos : 0 < δ_target := div_pos hε (mul_pos zero_lt_two hsqrt_κ_pos)
    let m : ℕ :=
      if 0 < γ_uni then Nat.ceil (Real.log δ_target / Real.log γ_uni) else 0
    have hm_bound : ∀ γ_lo : ℝ, 0 < γ_lo → γ_lo ≤ lo_eig →
        ∀ κ_hi : ℝ, 1 ≤ κ_hi → hi_eig / γ_lo ≤ κ_hi → 0 < 1 - ω * γ_lo →
        m ≤ Nat.ceil (Real.log (ε / (2 * Real.sqrt κ_hi)) / Real.log (1 - ω * γ_lo)) := by
      intro γ_lo hγlo_pos hγlo_le κ_hi hκhi_ge1 hκhi_ge h1m_pos
      dsimp only [m]
      split_ifs with hγ_pos
      · by_cases hδ_lt1 : δ_target < 1
        · refine Nat.ceil_mono ?_
          have hκ_le : κ_uni ≤ κ_hi := by
            refine max_le hκhi_ge1 (le_trans ?_ hκhi_ge)
            exact div_le_div_of_nonneg_left hhi_pos.le hγlo_pos hγlo_le
          have hδ'_le : ε / (2 * Real.sqrt κ_hi) ≤ δ_target := by
            refine div_le_div_of_nonneg_left hε.le (mul_pos zero_lt_two hsqrt_κ_pos) ?_
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hκ_le) zero_le_two
          have hδ'_pos : 0 < ε / (2 * Real.sqrt κ_hi) :=
            div_pos hε
              (mul_pos zero_lt_two (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hκhi_ge1)))
          have hlog_num_le : Real.log (ε / (2 * Real.sqrt κ_hi)) ≤ Real.log δ_target :=
            Real.log_le_log hδ'_pos hδ'_le
          have hlog_num_neg : Real.log δ_target < 0 := Real.log_neg hδ_pos hδ_lt1
          have hγ_le_γlo : γ_uni ≤ 1 - ω * γ_lo := by
            dsimp only [γ_uni]
            linarith [mul_le_mul_of_nonneg_left hγlo_le hω_pos.le]
          have h1m_lt1 : 1 - ω * γ_lo < 1 := by linarith [mul_pos hω_pos hγlo_pos]
          have hlog_γ_le : Real.log γ_uni ≤ Real.log (1 - ω * γ_lo) :=
            Real.log_le_log hγ_pos hγ_le_γlo
          have hlog_1m_neg : Real.log (1 - ω * γ_lo) < 0 := Real.log_neg h1m_pos h1m_lt1
          have h1 : Real.log δ_target / Real.log γ_uni ≤
              Real.log δ_target / Real.log (1 - ω * γ_lo) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            have hinv_le : (Real.log (1 - ω * γ_lo))⁻¹ ≤ (Real.log γ_uni)⁻¹ := by
              have hneg1 : 0 < -Real.log (1 - ω * γ_lo) := neg_pos.mpr hlog_1m_neg
              have hneg2 : -Real.log (1 - ω * γ_lo) ≤ -Real.log γ_uni := neg_le_neg hlog_γ_le
              have := inv_anti₀ hneg1 hneg2
              simpa [inv_neg] using neg_le_neg this
            exact mul_le_mul_of_nonpos_left hinv_le hlog_num_neg.le
          have h2 : Real.log δ_target / Real.log (1 - ω * γ_lo) ≤
              Real.log (ε / (2 * Real.sqrt κ_hi)) / Real.log (1 - ω * γ_lo) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            have hinv_nonpos : (Real.log (1 - ω * γ_lo))⁻¹ ≤ 0 :=
              inv_nonpos.mpr hlog_1m_neg.le
            exact mul_le_mul_of_nonpos_right hlog_num_le hinv_nonpos
          exact h1.trans h2
        · have hδ_ge1 : 1 ≤ δ_target := not_lt.mp hδ_lt1
          have hlog_nonneg : 0 ≤ Real.log δ_target := Real.log_nonneg hδ_ge1
          have hlog_neg : Real.log γ_uni < 0 := Real.log_neg hγ_pos hγ_lt1
          have hdiv_nonpos : Real.log δ_target / Real.log γ_uni ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hlog_nonneg hlog_neg.le
          have hceil_zero : Nat.ceil (Real.log δ_target / Real.log γ_uni) = 0 :=
            Nat.ceil_eq_zero.mpr hdiv_nonpos
          rw [hceil_zero]
          exact Nat.zero_le _
      · exact Nat.zero_le _
    let err_en : ℝ := C_H1 * dualHminus1Norm f + (1 / c_H1) * ‖feExpand basis (gridToVec φ_grid)‖
    let err_H1 : ℝ := C_H1 ^ 2 * dualHminus1Norm f +
      (C_H1 / c_H1) * ‖feExpand basis (gridToVec φ_grid)‖
    have herr_H1_eq : err_H1 = C_H1 * err_en := by
      dsimp only [err_H1, err_en]
      ring
    have herr_en_nonneg : 0 ≤ err_en :=
      add_nonneg (mul_nonneg hCH1 (norm_nonneg _))
        (mul_nonneg (div_nonneg zero_le_one hcH1.le) (norm_nonneg _))
    have herr_H1_nonneg : 0 ≤ err_H1 := by rw [herr_H1_eq]; exact mul_nonneg hCH1 herr_en_nonneg
    have hf_vec_eq : (fun i ↦ f (basis i)) = gridToVec f_grid := funext hf_match
    by_cases herr_zero : err_H1 = 0
    · have hzero_max : (Conv2DNet.linear richZeroStepReadoutLayer).paramCount ≤ C * max m 1 := by
        simp only [Conv2DNet.paramCount_linear, Conv2DLayer.paramCount_eq, C]
        have h5 : 5 ≤ max C_rich 5 := le_max_right _ _
        have hm1 : 1 ≤ max m 1 := le_max_right m 1
        nlinarith
      refine ⟨m, .linear richZeroStepReadoutLayer,
        fun hm ↦ by simpa [Nat.max_eq_left hm] using hzero_max, hzero_max, hm_bound, fun y ↦ ?_⟩
      · rw [Conv2DNet.realize_linear, eval_richZeroStepReadoutLayer]
        have hnonneg_y : ∀ w : V_h, 0 ≤ a y w w :=
          fun w ↦ le_trans (mul_nonneg hClb.le (sq_nonneg _)) (hellip_lo y w)
        have hsol_f : IsDiscreteObstacleSol (stiffnessMatrix (a y) basis)
            (fun i ↦ f (basis i)) (gridToVec φ_grid) (u_vec y) := by
          rw [hf_vec_eq]
          exact hu_sol y
        have henergy_le := energyNorm_obs_sub_sol_le (hsym y) hnonneg_y hcH1 hCH1
          (hnorm_lo y) (hnorm_hi y) f hsol_f
        change discreteEnergyNorm (stiffnessMatrix (a y) basis)
          (gridToVec φ_grid - u_vec y) ≤ err_en at henergy_le
        rw [← energyNorm_feExpand (a y) basis] at henergy_le
        have hnorm_sub : ‖feExpand basis (gridToVec φ_grid - u_vec y)‖ ≤ 0 := by
          have h1 := hnorm_hi y (feExpand basis (gridToVec φ_grid - u_vec y))
          have h2 : C_H1 * energyNorm (a y) (feExpand basis (gridToVec φ_grid - u_vec y)) ≤
              C_H1 * err_en := mul_le_mul_of_nonneg_left henergy_le hCH1
          rw [← herr_H1_eq, herr_zero] at h2
          exact h1.trans h2
        rw [feExpand_sub] at hnorm_sub
        simpa [err_H1, herr_zero] using hnorm_sub
    · have herr_H1_pos : 0 < err_H1 := lt_of_le_of_ne herr_H1_nonneg (Ne.symm herr_zero)
      let m_eff : ℕ := if 0 < γ_uni then m else 1
      let δ_cnn : ℝ := (ε / 2) * err_H1
      have hδ_cnn_pos : 0 < δ_cnn := by positivity
      obtain ⟨Ψ, _, hΨ_param_max, hΨ_approx⟩ := hrich ω M δ_cnn hω_pos hM hδ_cnn_pos m_eff n basis
      have hm_eff_max : max m_eff 1 = max m 1 := by
        dsimp only [m_eff, m]
        split_ifs <;> simp
      have hparam_max : Ψ.paramCount ≤ C * max m 1 := by
        calc
          Ψ.paramCount ≤ C_rich * max m_eff 1 := hΨ_param_max
          _ = C_rich * max m 1 := by rw [hm_eff_max]
          _ ≤ C * max m 1 := Nat.mul_le_mul_right _ (le_max_left C_rich 5)
      have hparam_pos : 1 ≤ m → Ψ.paramCount ≤ C * m := fun hm ↦ by
        simpa [Nat.max_eq_left hm] using hparam_max
      refine ⟨m, Ψ, hparam_pos, hparam_max, hm_bound, fun y ↦ ?_⟩
      have hcnn_y := hΨ_approx φ_grid (κ_grid y) f_grid φ_grid hφ_box (hκ_box y) hf_box hφ_box
      rw [← hA_match y] at hcnn_y
      have hA_y := posDef_stiffnessMatrix basis (hsym y) hClb (hellip_lo y)
      have hmax_le : hA_y.isHermitian.isSymm.maxEigenvalue ≤ hi_eig :=
        maxEigenvalue_stiffnessMatrix_le basis (hsym y) hCub.le (hellip_hi y) hrev
      have hmin_ge : lo_eig ≤ hA_y.isHermitian.isSymm.minEigenvalue :=
        minEigenvalue_stiffnessMatrix_ge_gram basis (hsym y) hClb (hellip_lo y)
      have hω_le_y : ω ≤ (hA_y.isHermitian.isSymm.maxEigenvalue)⁻¹ := by
        have hmax_pos : 0 < hA_y.isHermitian.isSymm.maxEigenvalue := hA_y.maxEigenvalue_pos
        exact hω_le.trans (inv_anti₀ hmax_pos hmax_le)
      have hsol_f : IsDiscreteObstacleSol (stiffnessMatrix (a y) basis)
          (fun i ↦ f (basis i)) (gridToVec φ_grid) (u_vec y) := by
        rw [hf_vec_eq]
        exact hu_sol y
      have hapriori := discreteEnergyNorm_projectedRichardsonIter_sub_le_apriori
        (hsym y) hClb (hellip_lo y) hcH1 hCH1 (hnorm_lo y) (hnorm_hi y) f hsol_f hω_pos hω_le_y
        m_eff
      rw [hf_vec_eq] at hapriori
      have hcond_le : hA_y.spectralCond ≤ κ_uni := by
        rw [PosDef.spectralCond_def]
        refine le_trans ?_ (le_max_right 1 (hi_eig / lo_eig))
        exact (div_le_div_of_nonneg_right hmax_le hA_y.isSymm_minEigenvalue_pos.le).trans
          (div_le_div_of_nonneg_left hhi_pos.le hlo_pos hmin_ge)
      have hγ_y_le : 1 - ω * hA_y.isHermitian.isSymm.minEigenvalue ≤ γ_uni := by
        dsimp only [γ_uni]
        linarith [mul_le_mul_of_nonneg_left hmin_ge hω_pos.le]
      have hγ_y_nonneg : 0 ≤ 1 - ω * hA_y.isHermitian.isSymm.minEigenvalue :=
        (contractionFactor_nonneg_and_lt_one hA_y hω_pos hω_le_y).1
      have hpow_le : γ_uni ^ m_eff ≤ δ_target := by
        by_cases hγ_pos : 0 < γ_uni
        · have hm_eff_eq : m_eff = m := by simp [m_eff, hγ_pos]
          rw [hm_eff_eq]
          have hm_ge : Real.log δ_target / Real.log γ_uni ≤ (m : ℝ) := by
            dsimp only [m]
            simp only [hγ_pos, ↓reduceIte]
            exact Nat.le_ceil _
          exact pow_le_of_log_div_log_le hγ_pos hγ_lt1 hδ_pos hm_ge
        · have hγ_eq0 : γ_uni = 0 := le_antisymm (not_lt.mp hγ_pos) hγ_nonneg
          have hm_eff_eq : m_eff = 1 := by simp [m_eff, hγ_pos]
          rw [hm_eff_eq, hγ_eq0, pow_one]
          exact hδ_pos.le
      have hprod_le : Real.sqrt hA_y.spectralCond *
          (1 - ω * hA_y.isHermitian.isSymm.minEigenvalue) ^ m_eff ≤ ε / 2 := by
        calc
          Real.sqrt hA_y.spectralCond *
              (1 - ω * hA_y.isHermitian.isSymm.minEigenvalue) ^ m_eff
            ≤ Real.sqrt κ_uni * γ_uni ^ m_eff :=
              mul_le_mul (Real.sqrt_le_sqrt hcond_le)
                (pow_le_pow_left₀ hγ_y_nonneg hγ_y_le m_eff) (pow_nonneg hγ_y_nonneg m_eff)
                (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt κ_uni * (ε / (2 * Real.sqrt κ_uni)) :=
              mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
          _ = ε / 2 := by field_simp [hsqrt_κ_pos.ne']
      let u_m := projectedRichardsonIter (stiffnessMatrix (a y) basis)
        (gridToVec f_grid) (gridToVec φ_grid) ω m_eff
      have hiter_eq : ((fun v ↦ projectedRichardsonStep (stiffnessMatrix (a y) basis)
          (gridToVec f_grid) (gridToVec φ_grid) ω v)^[m_eff] (gridToVec φ_grid)) = u_m := by
        dsimp only [u_m]
        induction m_eff with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', projectedRichardsonIter_succ, ih]
      rw [hiter_eq] at hcnn_y
      have hrich_H1 : ‖feExpand basis u_m - feExpand basis (u_vec y)‖ ≤ δ_cnn := by
        rw [← feExpand_sub]
        have hhi_y := hnorm_hi y (feExpand basis (u_m - u_vec y))
        rw [energyNorm_feExpand (a y) basis] at hhi_y
        have h1 : discreteEnergyNorm (stiffnessMatrix (a y) basis) (u_m - u_vec y) ≤
            (ε / 2) * err_en :=
          hapriori.trans (mul_le_mul_of_nonneg_right hprod_le herr_en_nonneg)
        calc
          ‖feExpand basis (u_m - u_vec y)‖
            ≤ C_H1 * discreteEnergyNorm (stiffnessMatrix (a y) basis) (u_m - u_vec y) := hhi_y
          _ ≤ C_H1 * ((ε / 2) * err_en) := mul_le_mul_of_nonneg_left h1 hCH1
          _ = δ_cnn := by
              dsimp only [δ_cnn]
              rw [herr_H1_eq]
              ring
      calc
        ‖feExpand basis (gridToVec (Ψ.realize τ (stack4 φ_grid (κ_grid y) f_grid φ_grid))) -
            feExpand basis (u_vec y)‖
          = ‖(feExpand basis (gridToVec (Ψ.realize τ (stack4 φ_grid (κ_grid y) f_grid φ_grid))) -
              feExpand basis u_m) + (feExpand basis u_m - feExpand basis (u_vec y))‖ := by
              congr 1; abel
        _ ≤ ‖feExpand basis (gridToVec (Ψ.realize τ (stack4 φ_grid (κ_grid y) f_grid φ_grid))) -
              feExpand basis u_m‖ + ‖feExpand basis u_m - feExpand basis (u_vec y)‖ :=
              norm_add_le _ _
        _ ≤ δ_cnn + δ_cnn := add_le_add hcnn_y hrich_H1
        _ = ε * err_H1 := by dsimp only [δ_cnn]; ring

end ParametricObstacleCNNCorollary

end Papers.arxiv_2504_05026
