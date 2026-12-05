
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Fullana, Alejandro Quirós Rodríguez,
   Vincent Le Chenadec, Taraneh Sayadi, "Adjoint-based optimization of the Rayleigh-Bénard
   instability with melting boundary", arXiv:2503.23831, https://arxiv.org/abs/2503.23831.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23831.ForwardProblem

/-!
# Incomplete Continuous Adjoint Problem and Variational Optimality System

Formalizes Section 3 (`\label{sec:methods}`) of Fullana, Quirós Rodríguez, Le Chenadec, and
Sayadi (`arXiv:2503.23831v1`): the tracking-type cost functional (`\eqref{eq:cost_functional}`),
the PDE-constrained minimization problem (`\eqref{MP}`), the Lagrangian functional
(`\eqref{eq:Lagrange}`), the first-variation integration-by-parts identities for temperature
(`\eqref{eq:LT}`), level set (`\eqref{eq:Lphi}`), and boundary control (`\eqref{eq:Grad}`),
and the resulting incomplete continuous adjoint problem (`\eqref{AP}`).

## Main declarations

- `Papers.«arxiv-2503.23831».CostWeights`, `trackingCostFunctional`, `IsOptimalControl`:
  tracking-type objective functional (`\eqref{eq:cost_functional}`) and minimization problem
  (`\eqref{MP}`).
- `Papers.«arxiv-2503.23831».AdjointFields`, `IsAdjointSolution`: incomplete continuous adjoint
  system (`\eqref{AP}`) freezing the forward velocity field `u`.
- `Papers.«arxiv-2503.23831».time_ibp_with_terminal_cost`: temporal integration by parts deriving
  the adjoint terminal condition `(AP.c)`.
- `Papers.«arxiv-2503.23831».spatial_ibp_with_dirichlet_multiplier`: second-order spatial
  integration by parts deriving `Θ^D = Θ` and homogeneous Neumann conditions `(AP.d)`–`(AP.e)`.
- `Papers.«arxiv-2503.23831».advection_ibp_1d`: divergence-free convection integration by parts
  deriving the reverse-time transport sign in `(AP.b)`.
- `Papers.«arxiv-2503.23831».lagrangian_levelSet_interface_ibp`: moving-surface integration by
  parts (`\label{coro:surface_transport}`) deriving the adjoint level-set transport law
  in `\eqref{eq:Lphi}` and `(AP.g)`.
- `Papers.«arxiv-2503.23831».hasDerivAt_control_lagrangian`: directional derivative with respect
  to the upper-wall temperature control `w` deriving the reduced gradient `β₃ w + Θ`
  (`\eqref{eq:Grad}`, `(AP.i)`).

## Source correspondence

- `RB.tex` (`\label{sec:methods}`):
  - `\eqref{eq:cost_functional}`, `\eqref{MP}`: `trackingCostFunctional`, `IsOptimalControl`.
  - `\eqref{eq:Lagrange}`, `\eqref{eq:LT}`: `time_ibp_with_terminal_cost`,
    `spatial_ibp_with_dirichlet_multiplier`, `advection_ibp_1d`.
  - `\eqref{eq:Lphi}`: `lagrangian_levelSet_interface_ibp`.
  - `\eqref{eq:Grad}`: `hasDerivAt_control_lagrangian`.
  - `\eqref{AP}`: `AdjointFields`, `IsAdjointSolution`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Topology InnerProductSpace

namespace Papers.arxiv_2503_23831

/-! ### 1. Tracking Cost Functional (`\eqref{eq:cost_functional}`) & Minimization (`\eqref{MP}`) -/

/-- Objective weights `(β₁, β₂, β₃)` in `\eqref{eq:cost_functional}` (with `β₁ = 1`, `β₂ = 1`,
`β₃ = 10⁻³` in the paper's numerical benchmarks). -/
structure CostWeights where
  /-- Weight on final-time bulk temperature tracking `|T^f - T^d|²`. -/
  betaTemp : ℝ
  /-- Weight on final-time interface level-set tracking `|φ^f - φ^d|²`. -/
  betaInterface : ℝ
  /-- Weight on upper-boundary control regularization `|w|²`. -/
  betaControl : ℝ
  betaTemp_nonneg : 0 ≤ betaTemp
  betaInterface_nonneg : 0 ≤ betaInterface
  betaControl_nonneg : 0 ≤ betaControl

/-- Tracking-type cost functional `\mathcal{J}(T, φ, w)` from `\eqref{eq:cost_functional}` on
the domain `[0, b] × [0, H]` and time horizon `[0, t_f]`. -/
noncomputable def trackingCostFunctional (P : PhysicalParams) (W : CostWeights) (t_f : ℝ)
    (T_d φ_d : Vec2 → ℝ) (Γ_f : PeriodicCurve2D P.aspectRatio)
    (T_f φ_f : Vec2 → ℝ) (w : ℝ → ℝ) : ℝ :=
  (W.betaTemp / 2) *
      (∫ x in (0 : ℝ)..P.aspectRatio, ∫ y in (0 : ℝ)..P.height,
        (T_f (mkVec2 x y) - T_d (mkVec2 x y)) ^ 2) +
    (W.betaInterface / 2) *
      curveIntegral Γ_f (fun x ↦ (φ_f x - φ_d x) ^ 2) +
    (W.betaControl / 2) *
      (∫ _ in (0 : ℝ)..t_f, ∫ x in (0 : ℝ)..P.aspectRatio, (w x) ^ 2)

lemma trackingCostFunctional_nonneg (P : PhysicalParams) (W : CostWeights)
    {t_f : ℝ} (ht_f : 0 ≤ t_f)
    (T_d φ_d : Vec2 → ℝ) (Γ_f : PeriodicCurve2D P.aspectRatio)
    (T_f φ_f : Vec2 → ℝ) (w : ℝ → ℝ) :
    0 ≤ trackingCostFunctional P W t_f T_d φ_d Γ_f T_f φ_f w := by
  rw [trackingCostFunctional, curveIntegral_def]
  have h1 : 0 ≤ (W.betaTemp / 2) *
      (∫ x in (0 : ℝ)..P.aspectRatio, ∫ y in (0 : ℝ)..P.height,
        (T_f (mkVec2 x y) - T_d (mkVec2 x y)) ^ 2) := by
    refine mul_nonneg (div_nonneg W.betaTemp_nonneg (by norm_num)) ?_
    refine intervalIntegral.integral_nonneg P.aspectRatio_pos.le fun x _ ↦ ?_
    exact intervalIntegral.integral_nonneg P.height_pos.le fun y _ ↦ sq_nonneg _
  have h2 : 0 ≤ (W.betaInterface / 2) *
      ∫ ξ in (0 : ℝ)..P.aspectRatio,
        (φ_f (Γ_f.pos ξ) - φ_d (Γ_f.pos ξ)) ^ 2 * ‖deriv Γ_f.pos ξ‖ := by
    refine mul_nonneg (div_nonneg W.betaInterface_nonneg (by norm_num)) ?_
    refine intervalIntegral.integral_nonneg P.aspectRatio_pos.le fun ξ _ ↦ ?_
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have h3 : 0 ≤ (W.betaControl / 2) *
      (∫ _ in (0 : ℝ)..t_f, ∫ x in (0 : ℝ)..P.aspectRatio, (w x) ^ 2) := by
    refine mul_nonneg (div_nonneg W.betaControl_nonneg (by norm_num)) ?_
    refine intervalIntegral.integral_nonneg ht_f fun _ _ ↦ ?_
    exact intervalIntegral.integral_nonneg P.aspectRatio_pos.le fun x _ ↦ sq_nonneg _
  linarith

/-- Two-phase composite temperature field equal to `T_S` in the solid phase `φ(t, x) < 0` and
`T_L` in the liquid phase `0 ≤ φ(t, x)`. -/
noncomputable def compositeTemp (F : ForwardFields) (t : ℝ) (x : Vec2) : ℝ :=
  if F.levelSet t x < 0 then F.tempSolid t x else F.tempLiquid t x

/-- **PDE-Constrained Minimization Problem (`\eqref{MP}`, lines 394–401):**
A control `w_opt`, forward trajectory `F_opt`, and terminal interface curve `Γ_opt` solve
`\eqref{MP}` when `(F_opt, w_opt)` solves `\eqref{FP}` with `Γ_opt` parametrizing
`{x | φ_opt(t_f, x) = 0}` and minimizes `trackingCostFunctional` among all admissible forward
trajectories `(F, w, Γ)` solving `\eqref{FP}` with
`Set.range Γ.pos = interfaceSet F.levelSet t_f`. -/
def IsOptimalControl (P : PhysicalParams) (W : CostWeights) (t_f : ℝ)
    (T₀ φ₀ T_d φ_d : Vec2 → ℝ) (w_opt : ℝ → ℝ) (F_opt : ForwardFields)
    (Γ_opt : PeriodicCurve2D P.aspectRatio) : Prop :=
  IsForwardSolution P t_f w_opt T₀ φ₀ F_opt ∧
    Set.range Γ_opt.pos = interfaceSet F_opt.levelSet t_f ∧
    ∀ (w : ℝ → ℝ) (F : ForwardFields) (Γ : PeriodicCurve2D P.aspectRatio),
      IsForwardSolution P t_f w T₀ φ₀ F →
      Set.range Γ.pos = interfaceSet F.levelSet t_f →
      trackingCostFunctional P W t_f T_d φ_d Γ_opt
          (compositeTemp F_opt t_f) (F_opt.levelSet t_f) w_opt ≤
        trackingCostFunctional P W t_f T_d φ_d Γ
          (compositeTemp F t_f) (F.levelSet t_f) w

/-! ### 2. Incomplete Continuous Adjoint Problem (`\eqref{AP}`) -/

/-- Adjoint state variables and Lagrange multipliers `(Θ_S, Θ_L, Θ_S^D, Θ_L^D, Θ^I, ψ)`
introduced in `\eqref{eq:Lagrange}` and `\eqref{AP}`. -/
structure AdjointFields where
  /-- Adjoint temperature field `Θ_S(t, x)` in the solid phase `Ω_S(t)`. -/
  adjTempSolid : ℝ → Vec2 → ℝ
  /-- Adjoint temperature field `Θ_L(t, x)` in the liquid phase `Ω_L(t)`. -/
  adjTempLiquid : ℝ → Vec2 → ℝ
  /-- Solid outer-boundary Dirichlet multiplier `Θ_S^D(t, x)` on `∂Ω_S`. -/
  adjDirichletSolid : ℝ → Vec2 → ℝ
  /-- Liquid outer-boundary Dirichlet multiplier `Θ_L^D(t, x)` on `∂Ω_L`. -/
  adjDirichletLiquid : ℝ → Vec2 → ℝ
  /-- Interface temperature multiplier `Θ^I(t, x)` on `Γ(t)`. -/
  adjInterface : ℝ → Vec2 → ℝ
  /-- Adjoint level-set field `ψ(t, x)`. -/
  adjLevelSet : ℝ → Vec2 → ℝ

/-- Predicate characterizing classical solutions of the incomplete continuous adjoint problem
`\eqref{AP}` (`AP.a`–`AP.h`, with control optimality `(AP.i)` given by
`hasDerivAt_control_lagrangian`) with frozen forward velocity `u = F.velocity`. -/
def IsAdjointSolution (P : PhysicalParams) (W : CostWeights) (t_f : ℝ)
    (T_d φ_d : Vec2 → ℝ) (F : ForwardFields) (A : AdjointFields) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ solidDomain F.levelSet t,
    -deriv (fun s ↦ A.adjTempSolid s x) t = laplacian2 (A.adjTempSolid t) x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ liquidDomain F.levelSet t,
    -deriv (fun s ↦ A.adjTempLiquid s x) t -
      inner ℝ (F.velocity t x) (grad2 (A.adjTempLiquid t) x) =
      laplacian2 (A.adjTempLiquid t) x) ∧
  (∀ x ∈ solidDomain F.levelSet t_f,
    A.adjTempSolid t_f x = W.betaTemp * (F.tempSolid t_f x - T_d x)) ∧
  (∀ x ∈ liquidDomain F.levelSet t_f,
    A.adjTempLiquid t_f x = W.betaTemp * (F.tempLiquid t_f x - T_d x)) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x : ℝ,
    inner ℝ (grad2 (A.adjTempSolid t) (mkVec2 x P.height)) unitEy = 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x : ℝ,
    inner ℝ (grad2 (A.adjTempLiquid t) (mkVec2 x 0)) (-unitEy) = 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ interfaceSet F.levelSet t,
    A.adjTempSolid t x = A.adjLevelSet t x * ‖grad2 (F.levelSet t) x‖ ∧
      A.adjTempLiquid t x = A.adjLevelSet t x * ‖grad2 (F.levelSet t) x‖) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ interfaceSet F.levelSet t,
    A.adjInterface t x =
      -normalGradJump (F.levelSet t) (A.adjTempSolid t) (A.adjTempLiquid t) x) ∧
  (∀ γ : MovingPeriodicCurve2D P.aspectRatio,
    (∀ t ∈ Set.Icc (0 : ℝ) t_f, Set.range (γ.pos t) = interfaceSet F.levelSet t) →
    ∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ ξ : ℝ,
      let x := γ.pos t ξ;
      -deriv (fun s ↦ A.adjLevelSet s x) t =
        inner ℝ (grad2 (A.adjLevelSet t) x) (γ.velocity t ξ) +
          A.adjLevelSet t x * γ.tangentialDivVelocity t ξ +
          ‖grad2 (F.levelSet t) x‖⁻¹ *
            normalDeriv (F.levelSet t) (F.tempSolid t) x * A.adjInterface t x) ∧
  (∀ x ∈ interfaceSet F.levelSet t_f,
    A.adjLevelSet t_f x =
      -‖grad2 (F.levelSet t_f) x‖⁻¹ * (W.betaInterface / 2) *
        normalDeriv (F.levelSet t_f) (fun y ↦ (F.levelSet t_f y - φ_d y) ^ 2) x)

/-! ### 3. Temperature First-Variation Identities (`\eqref{eq:LT}`) -/

/-- **Temporal Integration by Parts with Terminal Tracking Cost (`\eqref{eq:LT}`, line 438):**
For `C¹` functions `Θ, δT : ℝ → ℝ` with `δT 0 = 0`,
`β₁ (T^f - T^d) δT(t_f) - ∫_0^{t_f} (∂_t δT) Θ dt`
`= ∫_0^{t_f} (∂_t Θ) δT dt - (Θ(t_f) - β₁ (T^f - T^d)) δT(t_f)`,
which vanishes for arbitrary terminal perturbations `δT(t_f)` iff `Θ(t_f) = β₁ (T^f - T^d)`
(`(AP.c)`). -/
theorem time_ibp_with_terminal_cost {t_f β₁ T_f T_d : ℝ} {Θ δT : ℝ → ℝ}
    (hΘ : ContDiff ℝ 1 Θ) (hδT : ContDiff ℝ 1 δT) (hδT0 : δT 0 = 0) :
    β₁ * (T_f - T_d) * δT t_f - ∫ t in (0 : ℝ)..t_f, deriv δT t * Θ t =
      (∫ t in (0 : ℝ)..t_f, deriv Θ t * δT t) -
        (Θ t_f - β₁ * (T_f - T_d)) * δT t_f := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) t_f,
      HasDerivAt (fun s ↦ δT s * Θ s) (deriv δT t * Θ t + δT t * deriv Θ t) t := by
    intro t _
    exact ((hδT.differentiable h1ne t).hasDerivAt).mul ((hΘ.differentiable h1ne t).hasDerivAt)
  have hdΘ_cont : Continuous (deriv Θ) := by
    have heq : deriv Θ = fun t ↦ fderiv ℝ Θ t 1 := by
      funext t
      exact ((hΘ.differentiable h1ne t).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).deriv
    rw [heq]; exact (hΘ.continuous_fderiv h1ne).clm_apply continuous_const
  have hdδT_cont : Continuous (deriv δT) := by
    have heq : deriv δT = fun t ↦ fderiv ℝ δT t 1 := by
      funext t
      exact ((hδT.differentiable h1ne t).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).deriv
    rw [heq]; exact (hδT.continuous_fderiv h1ne).clm_apply continuous_const
  have hint1 : IntervalIntegrable (fun t ↦ deriv δT t * Θ t) volume 0 t_f :=
    (hdδT_cont.mul hΘ.continuous).intervalIntegrable 0 t_f
  have hint2 : IntervalIntegrable (fun t ↦ δT t * deriv Θ t) volume 0 t_f :=
    (hδT.continuous.mul hdΘ_cont).intervalIntegrable 0 t_f
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, hδT0, zero_mul, sub_zero] at hftc
  have hcomm : (∫ t in (0 : ℝ)..t_f, δT t * deriv Θ t) =
      ∫ t in (0 : ℝ)..t_f, deriv Θ t * δT t := by
    congr 1 with t; ring
  linarith

/-- **Second-Order Spatial Integration by Parts with Boundary Multiplier (`\eqref{eq:LT}`,
line 440):** For `C²` functions `u, v : ℝ → ℝ` on `[y₀, y₁]`,
`∫_{y₀}^{y₁} u''(y) v(y) dy - u'(y₁) Θ^D`
`= ∫_{y₀}^{y₁} u(y) v''(y) dy + (-v'(y₁) u(y₁) + u'(y₁) (v(y₁) - Θ^D))`
`  - (u'(y₀) v(y₀) - u(y₀) v'(y₀))`,
deriving `Θ^D = v(y₁)` and the homogeneous Neumann condition `v'(y₁) = 0` (`(AP.d)`–`(AP.e)`). -/
theorem spatial_ibp_with_dirichlet_multiplier {y₀ y₁ Θ_D : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    (∫ y in y₀..y₁, deriv (deriv u) y * v y) - deriv u y₁ * Θ_D =
      (∫ y in y₀..y₁, u y * deriv (deriv v) y) +
        (-deriv v y₁ * u y₁ + deriv u y₁ * (v y₁ - Θ_D)) -
        (deriv u y₀ * v y₀ - u y₀ * deriv v y₀) := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hdu1 : ContDiff ℝ 1 (deriv u) := by
    have heq : deriv u = fun y ↦ fderiv ℝ u y 1 := by
      funext y
      exact ((hu1.differentiable h1ne y).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    rw [heq]; exact (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdv1 : ContDiff ℝ 1 (deriv v) := by
    have heq : deriv v = fun y ↦ fderiv ℝ v y 1 := by
      funext y
      exact ((hv1.differentiable h1ne y).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    rw [heq]; exact (hv.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hderiv_W : ∀ y ∈ Set.uIcc y₀ y₁,
      HasDerivAt (fun s ↦ deriv u s * v s - u s * deriv v s)
        (deriv (deriv u) y * v y - u y * deriv (deriv v) y) y := by
    intro y _
    have h1 :=
      ((hdu1.differentiable h1ne y).hasDerivAt).mul ((hv1.differentiable h1ne y).hasDerivAt)
    have h2 :=
      ((hu1.differentiable h1ne y).hasDerivAt).mul ((hdv1.differentiable h1ne y).hasDerivAt)
    convert h1.sub h2 using 1
    ring
  have hd2u_cont : Continuous (deriv (deriv u)) := by
    have heq : deriv (deriv u) = fun y ↦ fderiv ℝ (deriv u) y 1 := by
      funext y
      exact ((hdu1.differentiable h1ne y).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    rw [heq]; exact (hdu1.continuous_fderiv h1ne).clm_apply continuous_const
  have hd2v_cont : Continuous (deriv (deriv v)) := by
    have heq : deriv (deriv v) = fun y ↦ fderiv ℝ (deriv v) y 1 := by
      funext y
      exact ((hdv1.differentiable h1ne y).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    rw [heq]; exact (hdv1.continuous_fderiv h1ne).clm_apply continuous_const
  have hint1 : IntervalIntegrable (fun y ↦ deriv (deriv u) y * v y) volume y₀ y₁ :=
    (hd2u_cont.mul hv1.continuous).intervalIntegrable y₀ y₁
  have hint2 : IntervalIntegrable (fun y ↦ u y * deriv (deriv v) y) volume y₀ y₁ :=
    (hu1.continuous.mul hd2v_cont).intervalIntegrable y₀ y₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_W (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hI₁ : (∫ y in y₀..y₁, deriv (deriv u) y * v y) =
      (∫ y in y₀..y₁, u y * deriv (deriv v) y) +
        (deriv u y₁ * v y₁ - u y₁ * deriv v y₁ - (deriv u y₀ * v y₀ - u y₀ * deriv v y₀)) := by
    linarith
  rw [hI₁]
  ring

/-- **Convection Integration by Parts (`\eqref{eq:LT}`, line 437):**
For `C¹` functions `u, δT, Θ : ℝ → ℝ` with `u y₀ = 0` and `u y₁ = 0`,
`-∫_{y₀}^{y₁} u(y) δT'(y) Θ(y) dy = ∫_{y₀}^{y₁} (u'(y) Θ(y) + u(y) Θ'(y)) δT(y) dy`,
which reduces to `∫ u Θ' δT dy` when `u' = 0` (matching `-∂_t Θ_L - u · ∇Θ_L = ∇² Θ_L` in
`(AP.b)`). -/
theorem advection_ibp_1d {y₀ y₁ : ℝ} {u δT Θ : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hδT : ContDiff ℝ 1 δT) (hΘ : ContDiff ℝ 1 Θ)
    (hu0 : u y₀ = 0) (hu1 : u y₁ = 0) :
    -(∫ y in y₀..y₁, u y * deriv δT y * Θ y) =
      ∫ y in y₀..y₁, (deriv u y * Θ y + u y * deriv Θ y) * δT y := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hderiv : ∀ y ∈ Set.uIcc y₀ y₁,
      HasDerivAt (fun s ↦ u s * δT s * Θ s)
        (u y * deriv δT y * Θ y + (deriv u y * Θ y + u y * deriv Θ y) * δT y) y := by
    intro y _
    have hp :=
      (((hu.differentiable h1ne y).hasDerivAt).mul ((hδT.differentiable h1ne y).hasDerivAt)).mul
        ((hΘ.differentiable h1ne y).hasDerivAt)
    convert hp using 1
    simp only [Pi.mul_apply]
    ring
  have hdu_cont : Continuous (deriv u) := by
    have heq : deriv u = fun y ↦ fderiv ℝ u y 1 := by
      funext y
      exact ((hu.differentiable h1ne y).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    rw [heq]; exact (hu.continuous_fderiv h1ne).clm_apply continuous_const
  have hdδT_cont : Continuous (deriv δT) := by
    have heq : deriv δT = fun y ↦ fderiv ℝ δT y 1 := by
      funext y
      exact ((hδT.differentiable h1ne y).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    rw [heq]; exact (hδT.continuous_fderiv h1ne).clm_apply continuous_const
  have hdΘ_cont : Continuous (deriv Θ) := by
    have heq : deriv Θ = fun y ↦ fderiv ℝ Θ y 1 := by
      funext y
      exact ((hΘ.differentiable h1ne y).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    rw [heq]; exact (hΘ.continuous_fderiv h1ne).clm_apply continuous_const
  have hint1 : IntervalIntegrable (fun y ↦ u y * deriv δT y * Θ y) volume y₀ y₁ :=
    ((hu.continuous.mul hdδT_cont).mul hΘ.continuous).intervalIntegrable y₀ y₁
  have hint2 : IntervalIntegrable
      (fun y ↦ (deriv u y * Θ y + u y * deriv Θ y) * δT y) volume y₀ y₁ :=
    (((hdu_cont.mul hΘ.continuous).add (hu.continuous.mul hdΘ_cont)).mul
      hδT.continuous).intervalIntegrable y₀ y₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, hu0, hu1] at hftc
  simp only [zero_mul, sub_self] at hftc
  linarith

/-! ### 4. Level-Set First Variation on the Moving Interface (`\eqref{eq:Lphi}`) -/

/-- **Moving-Interface Adjoint Level-Set Integration by Parts (`\eqref{eq:Lphi}`, lines 498–515):**
Applying Corollary B (`integral_movingCurve_ibp`) with `ĝ = ψ` and `ĥ = δφ` along the moving
interface `Γ(t)` with initial condition `δφ(x, 0) = 0` yields the terminal adjoint level-set
contribution `-∫_{Γ^f} ψ^f δφ^f ds` and the interior moving-surface transport adjoint operator
`+∫_0^{t_f} ∫_{Γ(t)} δφ (∂_t ψ + ⟨∇ψ, v⟩ + ψ div_Γ v) ds dt`. -/
theorem lagrangian_levelSet_interface_ibp {b t_f : ℝ} (γ : MovingPeriodicCurve2D b)
    {ψ δφ : ℝ → Vec2 → ℝ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hδφ : ContDiff ℝ 1 (Function.uncurry δφ))
    (hδφ0 : ∀ ξ, δφ 0 (γ.pos 0 ξ) = 0) :
    -(∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b,
      ψ t (γ.pos t ξ) *
        (deriv (fun s ↦ δφ s (γ.pos t ξ)) t +
          inner ℝ (γ.velocity t ξ) (grad2 (δφ t) (γ.pos t ξ))) *
        ‖deriv (γ.pos t) ξ‖) =
      -(∫ ξ in (0 : ℝ)..b,
        ψ t_f (γ.pos t_f ξ) * δφ t_f (γ.pos t_f ξ) * ‖deriv (γ.pos t_f) ξ‖) +
      (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b,
        δφ t (γ.pos t ξ) *
          (deriv (fun s ↦ ψ s (γ.pos t ξ)) t +
            inner ℝ (γ.velocity t ξ) (grad2 (ψ t) (γ.pos t ξ)) +
            ψ t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
          ‖deriv (γ.pos t) ξ‖) := by
  have hibp := integral_movingCurve_ibp (T := t_f) γ hψ hδφ
  have hzero0 : (∫ ξ in (0 : ℝ)..b,
      ψ 0 (γ.pos 0 ξ) * δφ 0 (γ.pos 0 ξ) * ‖deriv (γ.pos 0) ξ‖) = 0 := by
    have heq : (fun ξ ↦ ψ 0 (γ.pos 0 ξ) * δφ 0 (γ.pos 0 ξ) * ‖deriv (γ.pos 0) ξ‖) =
        fun _ ↦ 0 := by
      funext ξ; rw [hδφ0 ξ]; ring
    rw [heq, intervalIntegral.integral_zero]
  rw [hzero0, sub_zero] at hibp
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hgrad_prod : ∀ t ξ,
      inner ℝ (γ.velocity t ξ) (grad2 (fun x ↦ ψ t x * δφ t x) (γ.pos t ξ)) =
        δφ t (γ.pos t ξ) * inner ℝ (γ.velocity t ξ) (grad2 (ψ t) (γ.pos t ξ)) +
          ψ t (γ.pos t ξ) * inner ℝ (γ.velocity t ξ) (grad2 (δφ t) (γ.pos t ξ)) := by
    intro t ξ
    have hψ_t : DifferentiableAt ℝ (ψ t) (γ.pos t ξ) := by
      have hp : DifferentiableAt ℝ (fun x : Vec2 ↦ (t, x)) (γ.pos t ξ) :=
        (differentiableAt_const t).prodMk differentiableAt_id
      exact (hψ.differentiable h1ne (t, γ.pos t ξ)).comp (γ.pos t ξ) hp
    have hδφ_t : DifferentiableAt ℝ (δφ t) (γ.pos t ξ) := by
      have hp : DifferentiableAt ℝ (fun x : Vec2 ↦ (t, x)) (γ.pos t ξ) :=
        (differentiableAt_const t).prodMk differentiableAt_id
      exact (hδφ.differentiable h1ne (t, γ.pos t ξ)).comp (γ.pos t ξ) hp
    have hfderiv : fderiv ℝ (fun x ↦ ψ t x * δφ t x) (γ.pos t ξ) =
        ψ t (γ.pos t ξ) • fderiv ℝ (δφ t) (γ.pos t ξ) +
          δφ t (γ.pos t ξ) • fderiv ℝ (ψ t) (γ.pos t ξ) :=
      (hψ_t.hasFDerivAt.mul hδφ_t.hasFDerivAt).fderiv
    have h1 : inner ℝ (γ.velocity t ξ) (grad2 (fun x ↦ ψ t x * δφ t x) (γ.pos t ξ)) =
        fderiv ℝ (fun x ↦ ψ t x * δφ t x) (γ.pos t ξ) (γ.velocity t ξ) := by
      rw [real_inner_comm, inner_grad2_eq_fderiv]
    have h2 : inner ℝ (γ.velocity t ξ) (grad2 (ψ t) (γ.pos t ξ)) =
        fderiv ℝ (ψ t) (γ.pos t ξ) (γ.velocity t ξ) := by
      rw [real_inner_comm, inner_grad2_eq_fderiv]
    have h3 : inner ℝ (γ.velocity t ξ) (grad2 (δφ t) (γ.pos t ξ)) =
        fderiv ℝ (δφ t) (γ.pos t ξ) (γ.velocity t ξ) := by
      rw [real_inner_comm, inner_grad2_eq_fderiv]
    rw [h1, h2, h3, hfderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdξ_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (γ.pos p.1) p.2) := by
    have h2ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
    have heq : (fun p : ℝ × ℝ ↦ deriv (γ.pos p.1) p.2) =
        (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (0, 1)) := by
      funext p
      have hη : HasDerivAt (fun r : ℝ ↦ (p.1, r)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((γ.contDiff.differentiable h2ne p).hasFDerivAt.comp_hasDerivAt p.2 hη).deriv
    rw [heq]
    exact (γ.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hvel_cont : Continuous (fun p : ℝ × ℝ ↦ γ.velocity p.1 p.2) := by
    have h2ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
    have heq : (fun p : ℝ × ℝ ↦ γ.velocity p.1 p.2) =
        (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (1, 0)) := by
      funext p
      have hs : HasDerivAt (fun r : ℝ ↦ (r, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((γ.contDiff.differentiable h2ne p).hasFDerivAt.comp_hasDerivAt p.1 hs).deriv
    rw [heq]
    exact (γ.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgrad_δφ_cont : Continuous (fun p : ℝ × ℝ ↦ grad2 (δφ p.1) (γ.pos p.1 p.2)) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦
        (toDual ℝ Vec2).symm ((fderiv ℝ (Function.uncurry δφ) (p.1, γ.pos p.1 p.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ Vec2))) := by
      refine (toDual ℝ Vec2).symm.continuous.comp ?_
      exact ((hδφ.continuous_fderiv h1ne).comp
        (continuous_fst.prodMk γ.contDiff.continuous)).clm_comp continuous_const
    convert h1 using 1
    funext p
    have hx : HasFDerivAt (fun x ↦ δφ p.1 x)
        ((fderiv ℝ (Function.uncurry δφ) (p.1, γ.pos p.1 p.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ Vec2)) (γ.pos p.1 p.2) := by
      have hp : HasFDerivAt (fun x : Vec2 ↦ (p.1, x))
          (ContinuousLinearMap.inr ℝ ℝ Vec2) (γ.pos p.1 p.2) :=
        (hasFDerivAt_const (p.1 : ℝ) (γ.pos p.1 p.2)).prodMk (hasFDerivAt_id (γ.pos p.1 p.2))
      exact (hδφ.differentiable h1ne (p.1, γ.pos p.1 p.2)).hasFDerivAt.comp (γ.pos p.1 p.2) hp
    rw [grad2_def, gradient, hx.fderiv]
  have hgrad_ψ_cont : Continuous (fun p : ℝ × ℝ ↦ grad2 (ψ p.1) (γ.pos p.1 p.2)) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦
        (toDual ℝ Vec2).symm ((fderiv ℝ (Function.uncurry ψ) (p.1, γ.pos p.1 p.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ Vec2))) := by
      refine (toDual ℝ Vec2).symm.continuous.comp ?_
      exact ((hψ.continuous_fderiv h1ne).comp
        (continuous_fst.prodMk γ.contDiff.continuous)).clm_comp continuous_const
    convert h1 using 1
    funext p
    have hx : HasFDerivAt (fun x ↦ ψ p.1 x)
        ((fderiv ℝ (Function.uncurry ψ) (p.1, γ.pos p.1 p.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ Vec2)) (γ.pos p.1 p.2) := by
      have hp : HasFDerivAt (fun x : Vec2 ↦ (p.1, x))
          (ContinuousLinearMap.inr ℝ ℝ Vec2) (γ.pos p.1 p.2) :=
        (hasFDerivAt_const (p.1 : ℝ) (γ.pos p.1 p.2)).prodMk (hasFDerivAt_id (γ.pos p.1 p.2))
      exact (hψ.differentiable h1ne (p.1, γ.pos p.1 p.2)).hasFDerivAt.comp (γ.pos p.1 p.2) hp
    rw [grad2_def, gradient, hx.fderiv]
  have hdt_δφ_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ δφ s (γ.pos p.1 p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ δφ s (γ.pos p.1 p.2)) p.1) =
        (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry δφ) (p.1, γ.pos p.1 p.2) (1, 0)) := by
      funext p
      have hp : HasDerivAt (fun s : ℝ ↦ (s, γ.pos p.1 p.2)) ((1 : ℝ), (0 : Vec2)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (γ.pos p.1 p.2))
      have hdf := (hδφ.differentiable h1ne (p.1, γ.pos p.1 p.2)).hasFDerivAt
      exact (hdf.comp_hasDerivAt p.1 hp).deriv
    rw [heq]
    have hfd :=
      (hδφ.continuous_fderiv h1ne).comp (continuous_fst.prodMk γ.contDiff.continuous)
    exact hfd.clm_apply continuous_const
  have hdt_ψ_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s (γ.pos p.1 p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s (γ.pos p.1 p.2)) p.1) =
        (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) (p.1, γ.pos p.1 p.2) (1, 0)) := by
      funext p
      have hp : HasDerivAt (fun s : ℝ ↦ (s, γ.pos p.1 p.2)) ((1 : ℝ), (0 : Vec2)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (γ.pos p.1 p.2))
      exact ((hψ.differentiable h1ne (p.1, γ.pos p.1 p.2)).hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
    rw [heq]
    have hfd := (hψ.continuous_fderiv h1ne).comp (continuous_fst.prodMk γ.contDiff.continuous)
    exact hfd.clm_apply continuous_const
  have hdξ_vel_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun η ↦ γ.velocity p.1 η) p.2) := by
    have hfderiv_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p) :=
      γ.contDiff.fderiv_right (by norm_num)
    have hclm : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (1, 0)) :=
      hfderiv_c1.clm_apply contDiff_const
    have h2ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun η ↦ γ.velocity p.1 η) p.2) =
        (fun p : ℝ × ℝ ↦
          fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) q (1, 0)) p (0, 1)) := by
      funext p
      have heq_ξ : (fun η ↦ γ.velocity p.1 η) =
          (fun η ↦ fderiv ℝ (Function.uncurry γ.pos) (p.1, η) (1, 0)) := by
        funext η
        have hs : HasDerivAt (fun r : ℝ ↦ (r, η)) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 η)
        have hdf := (γ.contDiff.differentiable h2ne (p.1, η)).hasFDerivAt
        exact (hdf.comp_hasDerivAt p.1 hs).deriv
      rw [heq_ξ]
      have hp : HasDerivAt (fun η : ℝ ↦ (p.1, η)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((hclm.differentiable h1ne p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
    rw [heq]
    exact (hclm.continuous_fderiv h1ne).clm_apply continuous_const
  have hdiv_cont : Continuous (fun p : ℝ × ℝ ↦ γ.tangentialDivVelocity p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ γ.tangentialDivVelocity p.1 p.2) =
        fun p : ℝ × ℝ ↦ ‖deriv (γ.pos p.1) p.2‖⁻¹ *
          inner ℝ (‖deriv (γ.pos p.1) p.2‖⁻¹ • deriv (γ.pos p.1) p.2)
            (deriv (fun η ↦ γ.velocity p.1 η) p.2) := by
      funext p
      rw [MovingPeriodicCurve2D.tangentialDivVelocity_def, unitTangent_def,
        MovingPeriodicCurve2D.atTime_pos]
    rw [heq]
    refine Continuous.mul ?_ (Continuous.inner ?_ hdξ_vel_cont)
    · exact hdξ_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (γ.regular p.1 p.2)
    · exact (hdξ_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (γ.regular p.1 p.2)).smul hdξ_cont
  let A1 : ℝ → ℝ → ℝ := fun t ξ ↦
    ψ t (γ.pos t ξ) * deriv (fun s ↦ δφ s (γ.pos t ξ)) t * ‖deriv (γ.pos t) ξ‖
  let A2 : ℝ → ℝ → ℝ := fun t ξ ↦
    ψ t (γ.pos t ξ) * inner ℝ (γ.velocity t ξ) (grad2 (δφ t) (γ.pos t ξ)) *
      ‖deriv (γ.pos t) ξ‖
  let B1 : ℝ → ℝ → ℝ := fun t ξ ↦
    (deriv (fun s ↦ ψ s (γ.pos t ξ)) t * δφ t (γ.pos t ξ) +
      inner ℝ (γ.velocity t ξ) (grad2 (fun x ↦ ψ t x * δφ t x) (γ.pos t ξ)) +
      ψ t (γ.pos t ξ) * δφ t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
      ‖deriv (γ.pos t) ξ‖
  let B2 : ℝ → ℝ → ℝ := fun t ξ ↦
    δφ t (γ.pos t ξ) *
      (deriv (fun s ↦ ψ s (γ.pos t ξ)) t +
        inner ℝ (γ.velocity t ξ) (grad2 (ψ t) (γ.pos t ξ)) +
        ψ t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
      ‖deriv (γ.pos t) ξ‖
  have hA1_cont : Continuous (Function.uncurry A1) :=
    ((hψ.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous)).mul hdt_δφ_cont).mul
      hdξ_cont.norm
  have hA2_cont : Continuous (Function.uncurry A2) :=
    ((hψ.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous)).mul
      (hvel_cont.inner hgrad_δφ_cont)).mul hdξ_cont.norm
  have hB2_cont : Continuous (Function.uncurry B2) :=
    ((hδφ.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous)).mul
      ((hdt_ψ_cont.add (hvel_cont.inner hgrad_ψ_cont)).add
        ((hψ.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous)).mul
          hdiv_cont))).mul hdξ_cont.norm
  have hB1_eq : ∀ t ξ, B1 t ξ = B2 t ξ + A2 t ξ := by
    intro t ξ
    dsimp [B1, B2, A2]
    rw [hgrad_prod t ξ]
    ring
  have hLHS_split : (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b,
      ψ t (γ.pos t ξ) *
        (deriv (fun s ↦ δφ s (γ.pos t ξ)) t +
          inner ℝ (γ.velocity t ξ) (grad2 (δφ t) (γ.pos t ξ))) *
        ‖deriv (γ.pos t) ξ‖) =
      (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b, A1 t ξ) +
      (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b, A2 t ξ) := by
    rw [← intervalIntegral.integral_add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hA1_cont 0 b).intervalIntegrable 0 t_f)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hA2_cont 0 b).intervalIntegrable 0 t_f)]
    congr 1 with t
    have ha1 : Continuous (A1 t) := hA1_cont.comp (continuous_const.prodMk continuous_id)
    have ha2 : Continuous (A2 t) := hA2_cont.comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_add (ha1.intervalIntegrable 0 b) (ha2.intervalIntegrable 0 b)]
    congr 1 with ξ
    dsimp [A1, A2]
    ring
  have hB1_split : (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b, B1 t ξ) =
      (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b, B2 t ξ) +
      (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b, A2 t ξ) := by
    rw [← intervalIntegral.integral_add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hB2_cont 0 b).intervalIntegrable 0 t_f)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hA2_cont 0 b).intervalIntegrable 0 t_f)]
    congr 1 with t
    have hb2 : Continuous (B2 t) := hB2_cont.comp (continuous_const.prodMk continuous_id)
    have ha2 : Continuous (A2 t) := hA2_cont.comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_add (hb2.intervalIntegrable 0 b) (ha2.intervalIntegrable 0 b)]
    congr 1 with ξ
    exact hB1_eq t ξ
  change -((∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b,
      ψ t (γ.pos t ξ) *
        (deriv (fun s ↦ δφ s (γ.pos t ξ)) t +
          inner ℝ (γ.velocity t ξ) (grad2 (δφ t) (γ.pos t ξ))) *
        ‖deriv (γ.pos t) ξ‖)) =
    -(∫ ξ in (0 : ℝ)..b, ψ t_f (γ.pos t_f ξ) * δφ t_f (γ.pos t_f ξ) * ‖deriv (γ.pos t_f) ξ‖) +
    (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b, B2 t ξ)
  change (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b, A1 t ξ) =
    (∫ ξ in (0 : ℝ)..b, ψ t_f (γ.pos t_f ξ) * δφ t_f (γ.pos t_f ξ) * ‖deriv (γ.pos t_f) ξ‖) -
    (∫ t in (0 : ℝ)..t_f, ∫ ξ in (0 : ℝ)..b, B1 t ξ) at hibp
  rw [hLHS_split, hibp, hB1_split]
  ring

/-! ### 5. Control Gradient Equation (`\eqref{eq:Grad}`, `(AP.i)`) -/

/-- Control-dependent terms of the Lagrangian `\eqref{eq:Lagrange}`:
`L_ctrl(w) = (β₃ / 2) ∫_0^{t_f} ∫_0^b w(x)² dx dt + ∫_0^{t_f} ∫_0^b w(x) Θ_S^D(x, t) dx dt`. -/
noncomputable def controlLagrangianPart (b t_f β₃ : ℝ) (Θ_S_D : ℝ → ℝ → ℝ) (w : ℝ → ℝ) : ℝ :=
  (β₃ / 2) * (∫ _ in (0 : ℝ)..t_f, ∫ x in (0 : ℝ)..b, (w x) ^ 2) +
    (∫ t in (0 : ℝ)..t_f, ∫ x in (0 : ℝ)..b, w x * Θ_S_D t x)

/-- **Control Gradient Equation (`\eqref{eq:Grad}`, `(AP.i)`):**
The Gâteaux derivative of `controlLagrangianPart` at `w` in direction `δw` equals
`∫_0^{t_f} ∫_0^b (β₃ w(x) + Θ_S^D(t, x)) δw(x) dx dt`. When `Θ_S^D = Θ` on `∂Ω_S` (`line 527`),
stationarity yields `β₃ w + Θ = 0` (`(AP.i)`). -/
theorem hasDerivAt_control_lagrangian {b t_f β₃ : ℝ} {Θ_S_D : ℝ → ℝ → ℝ} {w δw : ℝ → ℝ}
    (hΘ : Continuous (Function.uncurry Θ_S_D))
    (hw : Continuous w) (hδw : Continuous δw) :
    HasDerivAt (fun eps ↦ controlLagrangianPart b t_f β₃ Θ_S_D (fun x ↦ w x + eps * δw x))
      (∫ t in (0 : ℝ)..t_f, ∫ x in (0 : ℝ)..b, (β₃ * w x + Θ_S_D t x) * δw x) 0 := by
  let G : ℝ → ℝ → ℝ := fun eps t ↦
    (β₃ / 2) * (∫ x in (0 : ℝ)..b, (w x + eps * δw x) ^ 2) +
      (∫ x in (0 : ℝ)..b, (w x + eps * δw x) * Θ_S_D t x)
  let G' : ℝ → ℝ → ℝ := fun eps t ↦
    ∫ x in (0 : ℝ)..b, (β₃ * (w x + eps * δw x) + Θ_S_D t x) * δw x
  have hinner_deriv : ∀ eps t,
      HasDerivAt (fun r ↦ G r t) (G' eps t) eps := by
    intro eps t
    let H : ℝ → ℝ → ℝ := fun r x ↦
      (β₃ / 2) * (w x + r * δw x) ^ 2 + (w x + r * δw x) * Θ_S_D t x
    let H' : ℝ → ℝ → ℝ := fun r x ↦
      (β₃ * (w x + r * δw x) + Θ_S_D t x) * δw x
    have hH_cont : ContinuousOn (Function.uncurry H)
        (Metric.closedBall eps 1 ×ˢ Set.uIcc (0 : ℝ) b) := by
      have hw_r : Continuous (fun p : ℝ × ℝ ↦ w p.2 + p.1 * δw p.2) :=
        (hw.comp continuous_snd).add (continuous_fst.mul (hδw.comp continuous_snd))
      exact ((continuous_const.mul (hw_r.pow 2)).add
        (hw_r.mul (hΘ.comp (continuous_const.prodMk continuous_snd)))).continuousOn
    have hH'_cont : ContinuousOn (Function.uncurry H')
        (Metric.closedBall eps 1 ×ˢ Set.uIcc (0 : ℝ) b) := by
      have hw_r : Continuous (fun p : ℝ × ℝ ↦ w p.2 + p.1 * δw p.2) :=
        (hw.comp continuous_snd).add (continuous_fst.mul (hδw.comp continuous_snd))
      exact (((continuous_const.mul hw_r).add
        (hΘ.comp (continuous_const.prodMk continuous_snd))).mul
          (hδw.comp continuous_snd)).continuousOn
    have hH_deriv : ∀ r ∈ Metric.closedBall eps 1, ∀ x ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun q ↦ H q x) (H' r x) r := by
      intro r _ x _
      have hlin : HasDerivAt (fun q : ℝ ↦ w x + q * δw x) (δw x) r := by
        simpa using ((hasDerivAt_id r).mul_const (δw x)).const_add (w x)
      have hterm1 : HasDerivAt (fun q : ℝ ↦ (β₃ / 2) * (w x + q * δw x) ^ 2)
          (β₃ * (w x + r * δw x) * δw x) r := by
        have hsq : HasDerivAt (fun q : ℝ ↦ (w x + q * δw x) * (w x + q * δw x))
            (δw x * (w x + r * δw x) + (w x + r * δw x) * δw x) r := hlin.mul hlin
        have heq : (fun q : ℝ ↦ (β₃ / 2) * (w x + q * δw x) ^ 2) =
            fun q : ℝ ↦ (β₃ / 2) * ((w x + q * δw x) * (w x + q * δw x)) := by
          funext q; ring
        rw [heq]
        convert hsq.const_mul (β₃ / 2) using 1
        ring
      have hterm2 : HasDerivAt (fun q : ℝ ↦ (w x + q * δw x) * Θ_S_D t x)
          (δw x * Θ_S_D t x) r :=
        hlin.mul_const (Θ_S_D t x)
      have htot := hterm1.add hterm2
      convert htot using 1
      dsimp [H']
      ring
    have hint_deriv := hasDerivAt_intervalIntegral_of_continuousOn hH_cont hH'_cont hH_deriv
    have hG_eq : (fun r ↦ G r t) = (fun r ↦ ∫ x in (0 : ℝ)..b, H r x) := by
      funext r
      dsimp [G, H]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · exact (continuous_const.mul
          ((hw.add (continuous_const.mul hδw)).pow 2)).intervalIntegrable 0 b
      · exact ((hw.add (continuous_const.mul hδw)).mul
          (hΘ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 b
    rwa [hG_eq]
  have h_eps : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := continuous_fst.comp continuous_fst
  have h_t : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := continuous_snd.comp continuous_fst
  have h_x : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ q.2) := continuous_snd
  have h_lin : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ w q.2 + q.1.1 * δw q.2) :=
    (hw.comp h_x).add (h_eps.mul (hδw.comp h_x))
  have hG_cont : ContinuousOn (Function.uncurry G)
      (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) t_f) := by
    let P1 : ℝ × ℝ → ℝ → ℝ := fun p x ↦ (w x + p.1 * δw x) ^ 2
    let P2 : ℝ × ℝ → ℝ → ℝ := fun p x ↦ (w x + p.1 * δw x) * Θ_S_D p.2 x
    have hP1 : Continuous (Function.uncurry P1) := h_lin.pow 2
    have hP2 : Continuous (Function.uncurry P2) := h_lin.mul (hΘ.comp (h_t.prodMk h_x))
    have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hP1 0 b
    have hc2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hP2 0 b
    exact ((continuous_const.mul hc1).add hc2).continuousOn
  have hG'_cont : ContinuousOn (Function.uncurry G')
      (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) t_f) := by
    let Q : ℝ × ℝ → ℝ → ℝ := fun p x ↦ (β₃ * (w x + p.1 * δw x) + Θ_S_D p.2 x) * δw x
    have hQ : Continuous (Function.uncurry Q) :=
      ((continuous_const.mul h_lin).add (hΘ.comp (h_t.prodMk h_x))).mul (hδw.comp h_x)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hQ 0 b).continuousOn
  have houter := hasDerivAt_intervalIntegral_of_continuousOn hG_cont hG'_cont
    (fun eps _ t _ ↦ hinner_deriv eps t)
  have hL_eq : (fun eps ↦ controlLagrangianPart b t_f β₃ Θ_S_D (fun x ↦ w x + eps * δw x)) =
      (fun eps ↦ ∫ t in (0 : ℝ)..t_f, G eps t) := by
    funext eps
    dsimp [controlLagrangianPart, G]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · refine IntervalIntegrable.const_mul ?_ _
      have hc : Continuous (fun _ : ℝ ↦ ∫ x in (0 : ℝ)..b, (w x + eps * δw x) ^ 2) :=
        continuous_const
      exact hc.intervalIntegrable 0 t_f
    · have hc : Continuous (fun t ↦ ∫ x in (0 : ℝ)..b, (w x + eps * δw x) * Θ_S_D t x) := by
        let R : ℝ → ℝ → ℝ := fun t x ↦ (w x + eps * δw x) * Θ_S_D t x
        have hR : Continuous (Function.uncurry R) :=
          ((hw.comp continuous_snd).add
            ((continuous_const : Continuous (fun _ : ℝ × ℝ ↦ eps)).mul
              (hδw.comp continuous_snd))).mul hΘ
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) hR 0 b
      exact hc.intervalIntegrable 0 t_f
  rw [hL_eq]
  convert houter using 1
  congr 1 with t
  dsimp [G']
  congr 1 with x
  ring

end Papers.arxiv_2503_23831
