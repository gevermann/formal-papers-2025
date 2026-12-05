module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Bao, Jorge Cortes, Sonia Martinez,
   "Distributed Time-Varying Coverage Control via Singular Perturbations", arXiv:2512.02163,
   https://arxiv.org/abs/2512.02163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Analysis.ODE.SingularPerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Centralized TVD-C Dynamics, Least-Squares Control Objective, and Boundary-Layer Stability

Formalization of Section IV ("Time-varying Coverage Control via Singular Perturbations") of
Brandon Bao, Jorge Cortés, and Sonia Martínez, *Distributed Time-Varying Coverage Control via
Singular Perturbations* (`arXiv:2512.02163`), covering:

1. The centralized time-varying coverage dynamics `TVD-C` (eq. `(14)`) and global existence,
   uniqueness, and exponential tracking convergence $\|\bar{p}(t) - c(\bar{p}(t), t)\| =
   e^{-\kappa t}\|\bar{p}(0) - c(\bar{p}(0), 0)\| \to 0$ (Theorem `th: main result`, Part 1).
2. The fast-timescale least-squares control objective $F(u)$ (eq. `(15)`), its gradient
   $\nabla F(u) = A u + b$, positive definiteness $A = M^\top M \succ 0$ when $M = I - J_p$ is
   invertible, unique equilibrium $u_* = h(p, t) = M^{-1} r$, the singularly perturbed `TVD-SP_ε`
   system (eq. `(16)`), and global exponential stability of the boundary-layer dynamics
   $\frac{du}{d\eta} = -\nabla F(u)$.

## Main declarations

* `Papers.arxiv_2512_02163.JointState`: joint Euclidean state space $\mathbb{R}^{nd}$
  (`EuclideanSpace ℝ (Fin n × Fin d)`).
* `Papers.arxiv_2512_02163.IsTvdCSolution`: solution predicate for the centralized `TVD-C`
  dynamics `(1 - J_p) ṗ = -κ (p - c) + J_t` on `[0, ∞)`.
* `Papers.arxiv_2512_02163.tvdC_error_eq_exp_smul`,
  `Papers.arxiv_2512_02163.tvdC_norm_error_exp_decay`,
  `Papers.arxiv_2512_02163.tvdC_error_tendsto_zero`,
  `Papers.arxiv_2512_02163.tvdC_error_eq_exp_smul_of_hasFDerivAt`,
  `Papers.arxiv_2512_02163.tvdC_error_tendsto_zero_of_hasFDerivAt`: exponential tracking law and
  convergence to `0` for `TVD-C` (Theorem `th: main result`, Part 1).
* `Papers.arxiv_2512_02163.existsUnique_isGlobalODESolutionIci_of_locallyLipschitz`,
  `Papers.arxiv_2512_02163.existsUnique_tvdCSolution`,
  `Papers.arxiv_2512_02163.existsUnique_tvdCSolution_of_locallyLipschitz`,
  `Papers.arxiv_2512_02163.existsUnique_tvdCSolution_of_bounded`: global well-posedness of
  locally Lipschitz ODEs with linear growth and of `TVD-C` (Theorem `th: main result`, Part 1).
* `Papers.arxiv_2512_02163.leastSquaresObjective`,
  `Papers.arxiv_2512_02163.leastSquaresGrad`: fast-timescale least-squares cost $F(u)$ and
  gradient $\nabla F(u)$.
* `Papers.arxiv_2512_02163.posDef_transpose_mul_self_of_isUnit`,
  `Papers.arxiv_2512_02163.leastSquaresGrad_eq_zero_iff`,
  `Papers.arxiv_2512_02163.isTvdSPSolution_smul_deriv_u`,
  `Papers.arxiv_2512_02163.boundaryLayer_exp_stable`,
  `Papers.arxiv_2512_02163.boundaryLayer_exp_stable_of_isUnit`: positive definiteness of
  $A = M^\top M$, unique root $u_* = M^{-1} r$, scaled-velocity `TVD-SP_ε` characterization, and
  exponential stability of the boundary-layer ODE.

## Source correspondence

* `arxiv.tex`:
  - Eq. `(14)`: `IsTvdCSolution`, `tvdCField`.
  - Eq. `(15)`: `leastSquaresObjective`,
    `leastSquaresGrad`, `hasFDerivAt_leastSquaresObjective`.
  - Eq. `(16)`: `IsTvdSPSolution`, `isTvdSPSolution_smul_deriv_u`.
  - Theorem `th: main result` (lines 512–581, Part 1 & boundary-layer analysis):
    `tvdC_error_eq_exp_smul`, `tvdC_norm_error_exp_decay`, `tvdC_error_tendsto_zero`,
    `tvdC_error_eq_exp_smul_of_hasFDerivAt`, `tvdC_error_tendsto_zero_of_hasFDerivAt`,
    `existsUnique_tvdCSolution`, `existsUnique_tvdCSolution_of_locallyLipschitz`,
    `existsUnique_tvdCSolution_of_bounded`, `posDef_transpose_mul_self_of_isUnit`,
    `boundaryLayer_exp_stable`, `boundaryLayer_exp_stable_of_isUnit`.

## Formalization notes

None.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_02163

section CentralizedDynamics

variable {d n : ℕ}

/-- Joint configuration space $\mathbb{R}^{nd}$ of all `n` agents in `ℝ^d`. -/
abbrev JointState (d n : ℕ) := EuclideanSpace ℝ (Fin n × Fin d)

/-- Joint matrix space $\mathbb{R}^{nd \times nd}$. -/
abbrev JointMatrix (d n : ℕ) := Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ

/-- Predicate asserting that `p : ℝ → JointState d n` solves the centralized `TVD-C` ODE
$(I - J_p(p(t), t)) \dot{p}(t) = -\kappa (p(t) - c(p(t), t)) + J_t(p(t), t)$ on `[0, ∞)`
(eq. `(14)`). -/
def IsTvdCSolution (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ)
    (p₀ : JointState d n) (p : ℝ → JointState d n) : Prop :=
  ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
    ∃ p' : ℝ → JointState d n, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt p (p' t) (Set.Ici 0) t ∧
      (1 - Jp (p t) t).toEuclideanLin (p' t) = -κ • (p t - c (p t) t) + Jt (p t) t

/-- Defining equality for `IsTvdCSolution`. -/
theorem isTvdCSolution_def (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ)
    (p₀ : JointState d n) (p : ℝ → JointState d n) :
    IsTvdCSolution c Jp Jt κ p₀ p =
      (ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
        ∃ p' : ℝ → JointState d n, ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt p (p' t) (Set.Ici 0) t ∧
          (1 - Jp (p t) t).toEuclideanLin (p' t) = -κ • (p t - c (p t) t) + Jt (p t) t) := by
  rfl

/-- Characterization of `IsTvdCSolution`. -/
@[simp, grind =]
theorem isTvdCSolution_iff {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ : ℝ}
    {p₀ : JointState d n} {p : ℝ → JointState d n} :
    IsTvdCSolution c Jp Jt κ p₀ p ↔
      ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
        ∃ p' : ℝ → JointState d n, ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt p (p' t) (Set.Ici 0) t ∧
          (1 - Jp (p t) t).toEuclideanLin (p' t) = -κ • (p t - c (p t) t) + Jt (p t) t := by
  rfl

/-- Exact exponential tracking law for `TVD-C` (Theorem `th: main result`, Part 1): along any
solution `p` of `(1 - J_p) ṗ = -κ (p - c) + J_t` where `c(p(t), t)` has chain-rule derivative
`J_p(p(t), t) ṗ(t) + J_t(p(t), t)`, the tracking error `e(t) = p(t) - c(p(t), t)` obeys
`e(t) = exp (-κ * t) • (p₀ - c p₀ 0)` for all `t ≥ 0`. -/
theorem tvdC_error_eq_exp_smul {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ : ℝ} {p₀ : JointState d n} {p : ℝ → JointState d n}
    (hp : IsTvdCSolution c Jp Jt κ p₀ p)
    (hc_deriv : ∀ (γ γ' : ℝ → JointState d n) (t : ℝ),
      HasDerivWithinAt γ (γ' t) (Set.Ici 0) t →
      HasDerivWithinAt (fun s ↦ c (γ s) s)
        ((Jp (γ t) t).toEuclideanLin (γ' t) + Jt (γ t) t) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    p t - c (p t) t = Real.exp (-κ * t) • (p₀ - c p₀ 0) := by
  rcases hp with ⟨_, hp0, p', hp_ode⟩
  let e : ℝ → JointState d n := fun s ↦ p s - c (p s) s
  have he_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt e (-κ • e s) (Set.Ici 0) s := by
    intro s hs
    rcases hp_ode s hs with ⟨hpd, heq⟩
    have hcd := hc_deriv p p' s hpd
    have hsub := hpd.sub hcd
    have hlin : p' s - ((Jp (p s) s).toEuclideanLin (p' s) + Jt (p s) s) = -κ • e s := by
      have h1 : (1 - Jp (p s) s).toEuclideanLin (p' s) =
          p' s - (Jp (p s) s).toEuclideanLin (p' s) := by
        simp [map_sub]
      dsimp [e]
      calc p' s - ((Jp (p s) s).toEuclideanLin (p' s) + Jt (p s) s)
        _ = (p' s - (Jp (p s) s).toEuclideanLin (p' s)) - Jt (p s) s := by abel
        _ = (1 - Jp (p s) s).toEuclideanLin (p' s) - Jt (p s) s := by rw [h1]
        _ = (-κ • (p s - c (p s) s) + Jt (p s) s) - Jt (p s) s := by rw [heq]
        _ = -κ • (p s - c (p s) s) := add_sub_cancel_right _ _
    rwa [hlin] at hsub
  let w : ℝ → JointState d n := fun s ↦ Real.exp (κ * s) • e s
  have hw_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w 0 (Set.Ici 0) s := by
    intro s hs
    have hexp :
        HasDerivWithinAt (fun u ↦ Real.exp (κ * u)) (κ * Real.exp (κ * s)) (Set.Ici 0) s := by
      have h1 : HasDerivAt (fun u ↦ Real.exp (κ * u)) (Real.exp (κ * s) * κ) s := by
        simpa using ((hasDerivAt_id s).const_mul κ).exp
      rw [mul_comm] at h1
      exact h1.hasDerivWithinAt
    have hprod := hexp.smul (he_deriv s hs)
    have hzero : Real.exp (κ * s) • (-κ • e s) + (κ * Real.exp (κ * s)) • e s = 0 := by
      module
    rwa [hzero] at hprod
  have hw_const : w t = w 0 :=
    isPreconnected_Ici.eq_of_hasDerivWithinAt_zero hw_deriv ht (le_refl 0)
  have hw0 : w 0 = p₀ - c p₀ 0 := by
    simp [w, e, hp0]
  have hwt : Real.exp (κ * t) • (p t - c (p t) t) = p₀ - c p₀ 0 := by
    simpa [w, e, hw0] using hw_const
  calc p t - c (p t) t
    _ = Real.exp (-κ * t) • (Real.exp (κ * t) • (p t - c (p t) t)) := by
          rw [smul_smul, ← Real.exp_add]
          have : -κ * t + κ * t = 0 := by ring
          rw [this, Real.exp_zero, one_smul]
    _ = Real.exp (-κ * t) • (p₀ - c p₀ 0) := by rw [hwt]

/-- Norm decay corollary for `TVD-C`: `‖p t - c (p t) t‖ = exp (-κ * t) * ‖p₀ - c p₀ 0‖`
for all `t ≥ 0`, so `‖p t - c (p t) t‖ → 0` exponentially fast as `t → ∞` whenever `κ > 0`. -/
theorem tvdC_norm_error_exp_decay {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ : ℝ} {p₀ : JointState d n} {p : ℝ → JointState d n}
    (hp : IsTvdCSolution c Jp Jt κ p₀ p)
    (hc_deriv : ∀ (γ γ' : ℝ → JointState d n) (t : ℝ),
      HasDerivWithinAt γ (γ' t) (Set.Ici 0) t →
      HasDerivWithinAt (fun s ↦ c (γ s) s)
        ((Jp (γ t) t).toEuclideanLin (γ' t) + Jt (γ t) t) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖p t - c (p t) t‖ = Real.exp (-κ * t) * ‖p₀ - c p₀ 0‖ := by
  rw [tvdC_error_eq_exp_smul hp hc_deriv ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Exponential convergence of `TVD-C` tracking error to `0` as `t → ∞` when `κ > 0`
(Theorem `th: main result`, Part 1). -/
theorem tvdC_error_tendsto_zero {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ : ℝ} {p₀ : JointState d n} {p : ℝ → JointState d n}
    (hp : IsTvdCSolution c Jp Jt κ p₀ p)
    (hc_deriv : ∀ (γ γ' : ℝ → JointState d n) (t : ℝ),
      HasDerivWithinAt γ (γ' t) (Set.Ici 0) t →
      HasDerivWithinAt (fun s ↦ c (γ s) s)
        ((Jp (γ t) t).toEuclideanLin (γ' t) + Jt (γ t) t) (Set.Ici 0) t)
    (hκ : 0 < κ) :
    Tendsto (fun t ↦ ‖p t - c (p t) t‖) atTop (𝓝 0) := by
  have hcongr : (fun t ↦ ‖p t - c (p t) t‖) =ᶠ[atTop]
      fun t ↦ Real.exp (-κ * t) * ‖p₀ - c p₀ 0‖ :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ tvdC_norm_error_exp_decay hp hc_deriv ht
  refine Tendsto.congr' hcongr.symm ?_
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-κ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  simpa using hexp.mul_const ‖p₀ - c p₀ 0‖

private lemma hasDerivWithinAt_comp_of_hasFDerivAt
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n}
    (hc_fderiv : ∀ (x : JointState d n) (t : ℝ),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t)))
        (x, t))
    (γ γ' : ℝ → JointState d n) (t : ℝ)
    (hγ : HasDerivWithinAt γ (γ' t) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ c (γ s) s)
      ((Jp (γ t) t).toEuclideanLin (γ' t) + Jt (γ t) t) (Set.Ici 0) t := by
  have hpair : HasDerivWithinAt (fun s ↦ (γ s, s)) (γ' t, (1 : ℝ)) (Set.Ici 0) t :=
    hγ.prodMk (hasDerivWithinAt_id t (Set.Ici 0))
  have hcomp := (hc_fderiv (γ t) t).comp_hasDerivWithinAt (f := fun s ↦ (γ s, s)) t hpair
  rwa [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] at hcomp

/-- Exact exponential tracking law for `TVD-C` derived from joint Fréchet differentiability of
`c : JointState d n × ℝ → JointState d n` (Theorem `th: main result`, Part 1). -/
theorem tvdC_error_eq_exp_smul_of_hasFDerivAt {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ : ℝ} {p₀ : JointState d n} {p : ℝ → JointState d n}
    (hp : IsTvdCSolution c Jp Jt κ p₀ p)
    (hc_fderiv : ∀ (x : JointState d n) (t : ℝ),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t)))
        (x, t))
    {t : ℝ} (ht : 0 ≤ t) :
    p t - c (p t) t = Real.exp (-κ * t) • (p₀ - c p₀ 0) :=
  tvdC_error_eq_exp_smul hp (hasDerivWithinAt_comp_of_hasFDerivAt hc_fderiv) ht

/-- Exponential convergence of `TVD-C` tracking error to `0` as `t → ∞` derived from joint
Fréchet differentiability of `c` (Theorem `th: main result`, Part 1). -/
theorem tvdC_error_tendsto_zero_of_hasFDerivAt {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ : ℝ} {p₀ : JointState d n} {p : ℝ → JointState d n}
    (hp : IsTvdCSolution c Jp Jt κ p₀ p)
    (hc_fderiv : ∀ (x : JointState d n) (t : ℝ),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t)))
        (x, t))
    (hκ : 0 < κ) :
    Tendsto (fun t ↦ ‖p t - c (p t) t‖) atTop (𝓝 0) :=
  tvdC_error_tendsto_zero hp (hasDerivWithinAt_comp_of_hasFDerivAt hc_fderiv) hκ

/-- Reduced `TVD-C` vector field
$h(p, t) = (I - J_p(p, t))^{-1} (-\kappa(p - c(p, t)) + J_t(p, t))$ (eq. `(14)` solved for
$\dot{p}$). -/
noncomputable def tvdCField (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ)
    (t : ℝ) (p : JointState d n) : JointState d n :=
  (1 - Jp p t)⁻¹.toEuclideanLin (-κ • (p - c p t) + Jt p t)

/-- Defining equality for `tvdCField`. -/
theorem tvdCField_def (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ) :
    tvdCField c Jp Jt κ =
      fun t p ↦ (1 - Jp p t)⁻¹.toEuclideanLin (-κ • (p - c p t) + Jt p t) := by
  rfl

/-- Evaluation lemma for `tvdCField`. -/
@[simp, grind =]
theorem tvdCField_apply (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ)
    (t : ℝ) (p : JointState d n) :
    tvdCField c Jp Jt κ t p = (1 - Jp p t)⁻¹.toEuclideanLin (-κ • (p - c p t) + Jt p t) := by
  rfl

private lemma mul_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun m ℝ).toBasis), LinearMap.comp_apply]

private lemma one_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) :
    (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private noncomputable def radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma norm_radialRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialRetract R x‖ ≤ R := by
  dsimp [radialRetract]
  split_ifs with hx
  · exact hx
  · have hx_pos : 0 < ‖x‖ := hR.trans_lt (not_le.mp hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']

private lemma norm_radialRetract_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialRetract R x‖ ≤ ‖x‖ := by
  dsimp [radialRetract]
  split_ifs with hx
  · exact le_rfl
  · have hx_pos : 0 < ‖x‖ := hR.trans_lt (not_le.mp hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
    exact (not_le.mp hx).le

private lemma norm_radialRetract_sub_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    ‖radialRetract R x - radialRetract R y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hy : ‖y‖ ≤ R
  · have hx : ‖x‖ ≤ R := hxy.trans hy
    simp only [radialRetract, hx, hy, ↓reduceIte]
    linarith [norm_nonneg (x - y)]
  · have hy_gt : R < ‖y‖ := not_le.mp hy
    have hy_pos : 0 < ‖y‖ := hR.trans_lt hy_gt
    by_cases hx : ‖x‖ ≤ R
    · simp only [radialRetract, hx, hy, ↓reduceIte]
      have hdecomp : x - (R / ‖y‖) • y = (x - y) + (1 - R / ‖y‖) • y := by module
      have h1 : 0 ≤ 1 - R / ‖y‖ := sub_nonneg.mpr (div_le_one_of_le₀ hy_gt.le hy_pos.le)
      have h2 : ‖(1 - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul,
          div_mul_cancel₀ _ hy_pos.ne', norm_sub_rev x y]
        exact (sub_le_sub_left hx ‖y‖).trans (norm_sub_norm_le y x)
      calc ‖x - (R / ‖y‖) • y‖
        _ = ‖(x - y) + (1 - R / ‖y‖) • y‖ := by rw [hdecomp]
        _ ≤ ‖x - y‖ + ‖(1 - R / ‖y‖) • y‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add le_rfl h2
        _ = 2 * ‖x - y‖ := by ring
    · have hx_gt : R < ‖x‖ := not_le.mp hx
      have hx_pos : 0 < ‖x‖ := hR.trans_lt hx_gt
      simp only [radialRetract, hx, hy, ↓reduceIte]
      have hdecomp : (R / ‖x‖) • x - (R / ‖y‖) • y =
          (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by module
      have hrx_le : R / ‖x‖ ≤ 1 := div_le_one_of_le₀ hx_gt.le hx_pos.le
      have h1 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le)]
        exact mul_le_of_le_one_left (norm_nonneg _) hrx_le
      have hsub_nn : 0 ≤ R / ‖x‖ - R / ‖y‖ :=
        sub_nonneg.mpr (div_le_div_of_nonneg_left hR hx_pos hxy)
      have h2 : ‖(R / ‖x‖ - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hsub_nn]
        have heq : (R / ‖x‖ - R / ‖y‖) * ‖y‖ = (R / ‖x‖) * (‖y‖ - ‖x‖) := by
          field_simp [hx_pos.ne', hy_pos.ne']
        rw [heq, norm_sub_rev x y]
        exact (mul_le_of_le_one_left (sub_nonneg.mpr hxy) hrx_le).trans
          (norm_sub_norm_le y x)
      calc ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖
        _ = ‖(R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y‖ := by rw [hdecomp]
        _ ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖(R / ‖x‖ - R / ‖y‖) • y‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h1 h2
        _ = 2 * ‖x - y‖ := by ring

private lemma norm_radialRetract_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x y : E) :
    ‖radialRetract R x - radialRetract R y‖ ≤ 2 * ‖x - y‖ := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact norm_radialRetract_sub_le_of_le hR hxy
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_radialRetract_sub_le_of_le hR hyx

private lemma normTangentPos_le_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) : NormedSpace.normTangentPos v w ≤ ‖w‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [ODE.normTangentPos_eq_inner_div_norm hv, div_le_iff₀ (norm_pos_iff.mpr hv), mul_comm]
    exact real_inner_le_norm v w

private lemma norm_le_exp_of_linear_growth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : ℝ → E → E} {x₀ : E} {x : ℝ → E} {A B : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hx : ODE.IsGlobalODESolutionIci g x₀ x)
    (hgrowth : ∀ t ∈ Set.Ici (0 : ℝ), ‖g t (x t)‖ ≤ A * ‖x t‖ + B)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ (‖x₀‖ + B / A) * Real.exp (A * t) := by
  let w : ℝ → ℝ := fun s ↦ ‖x s‖ + B / A
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    hx.continuousOn.norm.add continuousOn_const
  have hw_dini : ∀ s ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini w s ≤ ((-(-A) * w s : ℝ) : EReal) := by
    intro s hs
    have hsl : ∀ τ, slope w s τ = slope (fun u ↦ ‖x u‖) s τ := fun τ ↦ by
      simp [w, slope_def_field]
    have hdini_eq : Real.upperRightDini w s = Real.upperRightDini (fun u ↦ ‖x u‖) s :=
      Filter.limsup_congr (Eventually.of_forall fun τ ↦ by simp [hsl τ])
    have hsub : Set.Ioi s ⊆ Set.Ici s \ {s} := fun _ (hτ : s < _) ↦ ⟨hτ.le, ne_of_gt hτ⟩
    have hnorm_d := ODE.hasDerivWithinAt_norm (hx.hasDerivWithinAt_Ici hs)
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hnorm_d).mono_left
      (nhdsWithin_mono s hsub)
    have hdini_le : Real.upperRightDini (fun u ↦ ‖x u‖) s ≤
        ((NormedSpace.normTangentPos (x s) (g s (x s)) : ℝ) : EReal) :=
      (EReal.tendsto_coe.mpr htend).limsup_eq.le
    have hbd : NormedSpace.normTangentPos (x s) (g s (x s)) ≤ -(-A) * w s := by
      have h1 : NormedSpace.normTangentPos (x s) (g s (x s)) ≤ A * ‖x s‖ + B :=
        (normTangentPos_le_norm (x s) (g s (x s))).trans (hgrowth s hs)
      have h2 : -(-A) * w s = A * ‖x s‖ + B := by
        dsimp [w]
        field_simp [hA.ne']
      linarith
    exact hdini_eq.trans_le (hdini_le.trans (EReal.coe_le_coe_iff.mpr hbd))
  have hle := ODE.le_mul_exp_of_upperRightDini_le hw_cont hw_dini ht
  have hBA : 0 ≤ B / A := div_nonneg hB hA.le
  dsimp [w] at hle
  rw [hx.apply_zero, neg_neg] at hle
  linarith

private lemma eqOn_Icc_of_localLip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {T : ℝ}
    (hf_lip : ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ x ∈ Metric.closedBall (0 : E) R,
        ∀ y ∈ Metric.closedBall (0 : E) R,
          ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {y₁ y₂ : ℝ → E}
    (hy₁_cont : ContinuousOn y₁ (Set.Icc 0 T)) (hy₂_cont : ContinuousOn y₂ (Set.Icc 0 T))
    (hy₀ : y₁ 0 = y₂ 0)
    (hy₁_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt y₁ (f t (y₁ t)) (Set.Ici t) t)
    (hy₂_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt y₂ (f t (y₂ t)) (Set.Ici t) t) :
    Set.EqOn y₁ y₂ (Set.Icc 0 T) := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₁_cont
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₂_cont
  let R : ℝ := max (max C₁ C₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨L, hL, hLip⟩ := hf_lip R hR
  let K : ℝ≥0 := L.toNNReal
  have hK : ∀ s ∈ Set.Ico (0 : ℝ) T, LipschitzOnWith K (f s) (Metric.closedBall 0 R) := by
    intro s hs
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
    exact hLip s (Set.Ico_subset_Icc_self hs) u hu v hv
  have hy₁_mem : ∀ s ∈ Set.Ico (0 : ℝ) T, y₁ s ∈ Metric.closedBall 0 R := fun s hs ↦
    mem_closedBall_zero_iff.mpr
      ((hC₁ s (Set.Ico_subset_Icc_self hs)).trans ((le_max_left C₁ C₂).trans (le_max_left _ _)))
  have hy₂_mem : ∀ s ∈ Set.Ico (0 : ℝ) T, y₂ s ∈ Metric.closedBall 0 R := fun s hs ↦
    mem_closedBall_zero_iff.mpr
      ((hC₂ s (Set.Ico_subset_Icc_self hs)).trans ((le_max_right C₁ C₂).trans (le_max_left _ _)))
  intro t ht
  have hdist := dist_le_of_trajectories_ODE_of_mem hK hy₁_cont hy₁_deriv hy₁_mem
    hy₂_cont hy₂_deriv hy₂_mem (by rw [hy₀, dist_self]) t ht
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

/-- Global ODE existence and uniqueness on `[0, ∞)` for a time-dependent vector field
`f : ℝ → E → E` on a complete real inner product space that is continuous in time, locally
Lipschitz on bounded sets `[0, T] × closedBall 0 R`, and satisfies a linear growth bound
`‖f t x‖ ≤ a t * ‖x‖ + b t` with continuous non-negative coefficients `a, b`. -/
theorem existsUnique_isGlobalODESolutionIci_of_locallyLipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E}
    (hf_cont : ∀ x : E, ContinuousOn (fun t ↦ f t x) (Set.Ici 0))
    (hf_lip : ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ x ∈ Metric.closedBall (0 : E) R,
        ∀ y ∈ Metric.closedBall (0 : E) R,
          ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (hf_growth : ∃ a b : ℝ → ℝ,
      ContinuousOn a (Set.Ici 0) ∧ ContinuousOn b (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ a t ∧ 0 ≤ b t) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : E, ‖f t x‖ ≤ a t * ‖x‖ + b t)
    (x₀ : E) :
    ∃ x : ℝ → E,
      ODE.IsGlobalODESolutionIci f x₀ x ∧
      ∀ y : ℝ → E, ODE.IsGlobalODESolutionIci f x₀ y → Set.EqOn y x (Set.Ici 0) := by
  classical
  rcases hf_growth with ⟨a, b, ha_cont, hb_cont, _hab_nn, hgrowth⟩
  have hlocal_ex : ∀ N : ℕ, ∃ x : ℝ → E,
      ContinuousOn x (Set.Icc 0 ((N : ℝ) + 1)) ∧ x 0 = x₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) ((N : ℝ) + 1),
        HasDerivWithinAt x (f t (x t)) (Set.Icc 0 ((N : ℝ) + 1)) t := by
    intro N
    let T : ℝ := (N : ℝ) + 1
    have hT : 0 < T := by positivity
    obtain ⟨Ca, hCa⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (ha_cont.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0))
    obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hb_cont.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0))
    let A : ℝ := max Ca 1
    let B : ℝ := max Cb 0
    have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB : 0 ≤ B := le_max_right _ _
    let R : ℝ := (‖x₀‖ + B / A + 1) * Real.exp (A * T)
    have hR : 0 < R := by positivity
    obtain ⟨L, hL, hLip⟩ := hf_lip T hT.le R hR.le
    let fN : ℝ → E → E := fun t u ↦ f (min t T) (radialRetract R u)
    have hfN_cont : ∀ u : E, ContinuousOn (fun t ↦ fN t u) (Set.Ici 0) := fun u ↦
      (hf_cont (radialRetract R u)).comp (continuous_id.min continuous_const).continuousOn
        (fun t ht ↦ le_min ht hT.le)
    have hfN_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u v : E,
        ‖fN t u - fN t v‖ ≤ (2 * L) * ‖u - v‖ := by
      intro t ht u v
      have ht_mem : min t T ∈ Set.Icc (0 : ℝ) T := ⟨le_min ht hT.le, min_le_right t T⟩
      have hu_mem : radialRetract R u ∈ Metric.closedBall 0 R :=
        mem_closedBall_zero_iff.mpr (norm_radialRetract_le hR.le u)
      have hv_mem : radialRetract R v ∈ Metric.closedBall 0 R :=
        mem_closedBall_zero_iff.mpr (norm_radialRetract_le hR.le v)
      calc ‖f (min t T) (radialRetract R u) - f (min t T) (radialRetract R v)‖
        _ ≤ L * ‖radialRetract R u - radialRetract R v‖ := hLip (min t T) ht_mem _ hu_mem _ hv_mem
        _ ≤ L * (2 * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left (norm_radialRetract_sub_le hR.le u v) hL
        _ = (2 * L) * ‖u - v‖ := by ring
    obtain ⟨xN, hxN_sol, _⟩ :=
      ODE.existsUnique_isGlobalODESolutionIci (L := fun _ ↦ 2 * L) continuousOn_const
        hfN_cont hfN_lip x₀
    have hxN_growth : ∀ t ∈ Set.Ici (0 : ℝ), ‖fN t (xN t)‖ ≤ A * ‖xN t‖ + B := by
      intro t ht
      have ht_mem : min t T ∈ Set.Icc (0 : ℝ) T := ⟨le_min ht hT.le, min_le_right t T⟩
      have hCa_abs : |a (min t T)| ≤ Ca := by
        simpa [Real.norm_eq_abs] using hCa (min t T) ht_mem
      have hCb_abs : |b (min t T)| ≤ Cb := by
        simpa [Real.norm_eq_abs] using hCb (min t T) ht_mem
      have ha_le : a (min t T) ≤ A := (le_abs_self _).trans (hCa_abs.trans (le_max_left _ _))
      have hb_le : b (min t T) ≤ B := (le_abs_self _).trans (hCb_abs.trans (le_max_left _ _))
      have h1 := hgrowth (min t T) ht_mem.1 (radialRetract R (xN t))
      have h2 : a (min t T) * ‖radialRetract R (xN t)‖ ≤ A * ‖xN t‖ :=
        mul_le_mul ha_le (norm_radialRetract_le_norm hR.le (xN t)) (norm_nonneg _) hA.le
      linarith
    have hxN_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖xN t‖ ≤ R := by
      intro t ht
      have h1 := norm_le_exp_of_linear_growth hA hB hxN_sol hxN_growth ht.1
      have hexp_le : Real.exp (A * t) ≤ Real.exp (A * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA.le)
      have hcoeff_le : ‖x₀‖ + B / A ≤ ‖x₀‖ + B / A + 1 := le_add_of_nonneg_right zero_le_one
      exact h1.trans (mul_le_mul hcoeff_le hexp_le (Real.exp_pos _).le (by positivity))
    refine ⟨xN, hxN_sol.continuousOn_Icc T, hxN_sol.apply_zero, fun t ht ↦ ?_⟩
    have hd := hxN_sol.hasDerivWithinAt_Icc T ht
    have heq_t : fN t (xN t) = f t (xN t) := by
      dsimp [fN, radialRetract]
      rw [min_eq_left ht.2, ite_eq_left_iff.mpr fun h ↦ (h (hxN_bound t ht)).elim]
    rwa [heq_t] at hd
  choose xN hxN_cont hxN_zero hxN_deriv using hlocal_ex
  have hagree : ∀ {M N : ℕ}, M ≤ N → Set.EqOn (xN M) (xN N) (Set.Icc 0 ((M : ℝ) + 1)) := by
    intro M N hMN
    have hTM : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
    have hsub : Set.Icc (0 : ℝ) ((M : ℝ) + 1) ⊆ Set.Icc (0 : ℝ) ((N : ℝ) + 1) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hMN 1)
    refine eqOn_Icc_of_localLip (hf_lip ((M : ℝ) + 1) hTM)
      (hxN_cont M) ((hxN_cont N).mono hsub) (by rw [hxN_zero M, hxN_zero N]) ?_ ?_
    · intro s hs
      have hmem : Set.Icc s ((M : ℝ) + 1) ∈ 𝓝[Set.Ici s] s :=
        mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hs.2))
          fun _ hτ ↦ ⟨hτ.1, hτ.2.le⟩
      exact ((hxN_deriv M s (Set.Ico_subset_Icc_self hs)).mono
        (Set.Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hmem
    · intro s hs
      have hsN : s ∈ Set.Ico (0 : ℝ) ((N : ℝ) + 1) :=
        ⟨hs.1, hs.2.trans_le (by exact_mod_cast Nat.add_le_add_right hMN 1)⟩
      have hmem : Set.Icc s ((N : ℝ) + 1) ∈ 𝓝[Set.Ici s] s :=
        mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hsN.2))
          fun _ hτ ↦ ⟨hτ.1, hτ.2.le⟩
      exact ((hxN_deriv N s (Set.Ico_subset_Icc_self hsN)).mono
        (Set.Icc_subset_Icc_left hsN.1)).mono_of_mem_nhdsWithin hmem
  let x : ℝ → E := fun t ↦ xN ⌈max t 0⌉₊ t
  have hx_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) ((N : ℝ) + 1) → x t = xN N t := by
    intro N t ht
    let M : ℕ := ⌈max t 0⌉₊
    have htM : t ∈ Set.Icc (0 : ℝ) ((M : ℝ) + 1) :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))⟩
    rcases le_total M N with hMN | hNM
    · exact hagree hMN htM
    · exact (hagree hNM ht).symm
  have hlt_ceil : ∀ t : ℝ, t < ((⌈t⌉₊ : ℕ) : ℝ) + 1 := fun t ↦
    (Nat.le_ceil t).trans_lt (lt_add_one _)
  have hx_sol : ODE.IsGlobalODESolutionIci f x₀ x := by
    refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · let N : ℕ := ⌈t⌉₊
      have htlt : t < (N : ℝ) + 1 := hlt_ceil t
      have hmem : Set.Icc (0 : ℝ) ((N : ℝ) + 1) ∈ 𝓝[Set.Ici 0] t :=
        mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds htlt))
          fun _ hτ ↦ ⟨hτ.1, hτ.2.le⟩
      exact ((hxN_cont N t ⟨ht, htlt.le⟩).congr (fun s hs ↦ hx_eq N hs)
        (hx_eq N ⟨ht, htlt.le⟩)).mono_of_mem_nhdsWithin hmem
    · rw [hx_eq 0 ⟨le_rfl, by positivity⟩, hxN_zero 0]
    · let N : ℕ := ⌈t⌉₊
      have htlt : t < (N : ℝ) + 1 := hlt_ceil t
      have hxt : x t = xN N t := hx_eq N ⟨ht, htlt.le⟩
      have hmem : Set.Icc (0 : ℝ) ((N : ℝ) + 1) ∈ 𝓝[Set.Ici 0] t :=
        mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds htlt))
          fun _ hτ ↦ ⟨hτ.1, hτ.2.le⟩
      rw [hxt]
      exact ((hxN_deriv N t ⟨ht, htlt.le⟩).congr (fun s hs ↦ hx_eq N hs) hxt).mono_of_mem_nhdsWithin
        hmem
  refine ⟨x, hx_sol, fun y hy t ht ↦ ?_⟩
  exact eqOn_Icc_of_localLip (hf_lip t ht)
    (hy.continuousOn_Icc t) (hx_sol.continuousOn_Icc t)
    (by rw [hy.apply_zero, hx_sol.apply_zero])
    (fun s hs ↦ hy.hasDerivWithinAt_Ici hs.1)
    (fun s hs ↦ hx_sol.hasDerivWithinAt_Ici hs.1)
    ⟨ht, le_rfl⟩

private lemma isTvdCSolution_iff_isGlobalODESolutionIci
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ : ℝ}
    (hinv : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t → IsUnit (1 - Jp p t).det)
    (p₀ : JointState d n) (p : ℝ → JointState d n) :
    IsTvdCSolution c Jp Jt κ p₀ p ↔
      ODE.IsGlobalODESolutionIci (tvdCField c Jp Jt κ) p₀ p := by
  constructor
  · rintro ⟨hp_cont, hp0, p', hp_ode⟩
    refine ⟨hp_cont, hp0, fun t ht ↦ ?_⟩
    rcases hp_ode t ht with ⟨hpd, heq⟩
    have hp'_eq : p' t = tvdCField c Jp Jt κ t (p t) := by
      dsimp [tvdCField]
      rw [← heq, ← mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul _ (hinv (p t) t ht),
        one_toEuclideanLin_apply]
    rwa [← hp'_eq]
  · intro hp_sol
    refine ⟨hp_sol.continuousOn, hp_sol.apply_zero, fun t ↦ tvdCField c Jp Jt κ t (p t),
      fun t ht ↦ ⟨hp_sol.hasDerivWithinAt ht, ?_⟩⟩
    dsimp [tvdCField]
    rw [← mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ (hinv (p t) t ht),
      one_toEuclideanLin_apply]

/-- Global existence and uniqueness of `TVD-C` solutions on `[0, ∞)` (Theorem `th: main result`,
Part 1 existence) when `1 - J_p(p, t)` is invertible and `tvdCField` is continuous in `t` and
Lipschitz in `p`. -/
theorem existsUnique_tvdCSolution {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ : ℝ} (hinv : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t → IsUnit (1 - Jp p t).det)
    {L : ℝ → ℝ} (hL : ContinuousOn L (Set.Ici 0))
    (hf_cont : ∀ p : JointState d n, ContinuousOn (fun t ↦ tvdCField c Jp Jt κ t p) (Set.Ici 0))
    (hf_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ p₁ p₂ : JointState d n,
      ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ ≤ L t * ‖p₁ - p₂‖)
    (p₀ : JointState d n) :
    ∃ p : ℝ → JointState d n,
      IsTvdCSolution c Jp Jt κ p₀ p ∧
      ∀ q : ℝ → JointState d n, IsTvdCSolution c Jp Jt κ p₀ q → Set.EqOn q p (Set.Ici 0) := by
  obtain ⟨p, hp_sol, hp_uniq⟩ :=
    ODE.existsUnique_isGlobalODESolutionIci hL hf_cont hf_lip p₀
  refine ⟨p, (isTvdCSolution_iff_isGlobalODESolutionIci hinv p₀ p).mpr hp_sol,
    fun q hq ↦ hp_uniq q ((isTvdCSolution_iff_isGlobalODESolutionIci hinv p₀ q).mp hq)⟩

/-- Global existence and uniqueness of `TVD-C` solutions on `[0, ∞)` under local Lipschitz
regularity on `[0, T] × closedBall 0 R` and linear growth in `p` (Theorem `th: main result`,
Part 1). -/
theorem existsUnique_tvdCSolution_of_locallyLipschitz
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ : ℝ}
    (hinv : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t → IsUnit (1 - Jp p t).det)
    (hf_cont : ∀ p : JointState d n, ContinuousOn (fun t ↦ tvdCField c Jp Jt κ t p) (Set.Ici 0))
    (hf_lip : ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ p₁ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ p₂ ∈ Metric.closedBall (0 : JointState d n) R,
          ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ ≤ L * ‖p₁ - p₂‖)
    (hf_growth : ∃ a b : ℝ → ℝ,
      ContinuousOn a (Set.Ici 0) ∧ ContinuousOn b (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ a t ∧ 0 ≤ b t) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ p : JointState d n,
        ‖tvdCField c Jp Jt κ t p‖ ≤ a t * ‖p‖ + b t)
    (p₀ : JointState d n) :
    ∃ p : ℝ → JointState d n,
      IsTvdCSolution c Jp Jt κ p₀ p ∧
      ∀ q : ℝ → JointState d n, IsTvdCSolution c Jp Jt κ p₀ q → Set.EqOn q p (Set.Ici 0) := by
  obtain ⟨p, hp_sol, hp_uniq⟩ :=
    existsUnique_isGlobalODESolutionIci_of_locallyLipschitz hf_cont hf_lip hf_growth p₀
  refine ⟨p, (isTvdCSolution_iff_isGlobalODESolutionIci hinv p₀ p).mpr hp_sol,
    fun q hq ↦ hp_uniq q ((isTvdCSolution_iff_isGlobalODESolutionIci hinv p₀ q).mp hq)⟩

/-- Global existence and uniqueness of `TVD-C` solutions on `[0, ∞)` under local Lipschitz
regularity and a uniform norm bound on `tvdCField` over `[0, ∞)` (Theorem `th: main result`,
Part 1). -/
theorem existsUnique_tvdCSolution_of_bounded
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ : ℝ}
    (hinv : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t → IsUnit (1 - Jp p t).det)
    (hf_cont : ∀ p : JointState d n, ContinuousOn (fun t ↦ tvdCField c Jp Jt κ t p) (Set.Ici 0))
    (hf_lip : ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ p₁ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ p₂ ∈ Metric.closedBall (0 : JointState d n) R,
          ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ ≤ L * ‖p₁ - p₂‖)
    (hf_bound : ∃ B : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∀ p : JointState d n,
      ‖tvdCField c Jp Jt κ t p‖ ≤ B)
    (p₀ : JointState d n) :
    ∃ p : ℝ → JointState d n,
      IsTvdCSolution c Jp Jt κ p₀ p ∧
      ∀ q : ℝ → JointState d n, IsTvdCSolution c Jp Jt κ p₀ q → Set.EqOn q p (Set.Ici 0) := by
  rcases hf_bound with ⟨B, hB⟩
  refine existsUnique_tvdCSolution_of_locallyLipschitz hinv hf_cont hf_lip
    ⟨fun _ ↦ 0, fun _ ↦ max B 0, continuousOn_const, continuousOn_const,
      fun _ _ ↦ ⟨le_rfl, le_max_right _ _⟩, fun t ht p ↦ ?_⟩ p₀
  rw [zero_mul, zero_add]
  exact (hB t ht p).trans (le_max_left _ _)

end CentralizedDynamics

section FastLeastSquares

variable {d n : ℕ}

/-- Fast-timescale least-squares objective $F(u) = \frac{1}{2} \|M u - r\|^2$ (eq. `(15)`),
where $M = I - \frac{\partial c}{\partial p}$ and
$r = -\kappa(p - c) + \frac{\partial c}{\partial t}$. -/
noncomputable def leastSquaresObjective (M : JointMatrix d n) (r u : JointState d n) : ℝ :=
  (1 / 2 : ℝ) * ‖M.toEuclideanLin u - r‖ ^ 2

/-- Defining equality for `leastSquaresObjective`. -/
theorem leastSquaresObjective_def (M : JointMatrix d n) (r u : JointState d n) :
    leastSquaresObjective M r u = (1 / 2 : ℝ) * ‖M.toEuclideanLin u - r‖ ^ 2 := by
  rfl

/-- Gradient $\nabla F(u) = M^\top (M u - r) = (M^\top M) u - M^\top r$ of `leastSquaresObjective`
(eq. `(15)` / eq. `(18)`). -/
noncomputable def leastSquaresGrad (M : JointMatrix d n) (r u : JointState d n) : JointState d n :=
  (Mᵀ * M).toEuclideanLin u - Mᵀ.toEuclideanLin r

/-- Defining equality for `leastSquaresGrad`. -/
theorem leastSquaresGrad_def (M : JointMatrix d n) (r u : JointState d n) :
    leastSquaresGrad M r u = (Mᵀ * M).toEuclideanLin u - Mᵀ.toEuclideanLin r := by
  rfl

/-- Expansion of `leastSquaresGrad` as `Mᵀ (M u - r)`. -/
theorem leastSquaresGrad_eq_transpose_mul_sub (M : JointMatrix d n) (r u : JointState d n) :
    leastSquaresGrad M r u = Mᵀ.toEuclideanLin (M.toEuclideanLin u - r) := by
  rw [leastSquaresGrad, mul_toEuclideanLin_apply, map_sub]

/-- Fréchet derivative of `leastSquaresObjective M r` at `u` is given by the inner product with
`leastSquaresGrad M r u`. -/
theorem hasFDerivAt_leastSquaresObjective (M : JointMatrix d n) (r u : JointState d n) :
    HasFDerivAt (leastSquaresObjective M r) (innerSL ℝ (leastSquaresGrad M r u)) u := by
  let L : JointState d n →L[ℝ] JointState d n := M.toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun v : JointState d n ↦ L v - r) L u :=
    L.hasFDerivAt.sub_const r
  have h2 : HasFDerivAt (fun v : JointState d n ↦ ‖L v - r‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (L u - r)).comp L) u :=
    h1.norm_sq
  have h3 := h2.const_mul (1 / 2 : ℝ)
  refine h3.congr_fderiv ?_
  ext v
  have hadj : ⟪L u - r, L v⟫ = ⟪Mᵀ.toEuclideanLin (M.toEuclideanLin u - r), v⟫ := by
    have h1' : Mᵀ.toEuclideanLin = M.toEuclideanLin.adjoint := by
      simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
    change ⟪M.toEuclideanLin u - r, M.toEuclideanLin v⟫ = _
    rw [h1', LinearMap.adjoint_inner_left]
  rw [leastSquaresGrad_eq_transpose_mul_sub, innerSL_apply_apply,
    smul_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hadj,
    nsmul_eq_mul, smul_eq_mul]
  ring

/-- Whenever `M` is invertible (`IsUnit M.det`), the normal-equations matrix `Mᵀ * M` is
symmetric positive definite (`PosDef`). -/
theorem posDef_transpose_mul_self_of_isUnit {M : JointMatrix d n} (hM : IsUnit M.det) :
    (Mᵀ * M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · have hMx : M *ᵥ x ≠ 0 := by
      intro h0
      have : x = 0 := by
        calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
          _ = (M⁻¹ * M) *ᵥ x := by rw [Matrix.nonsing_inv_mul M hM]
          _ = M⁻¹ *ᵥ (M *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hx this
    have hdot : star x ⬝ᵥ (Mᵀ * M) *ᵥ x = ∑ i : Fin n × Fin d, ((M *ᵥ x) i) ^ 2 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [hdot]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hMx
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- When `M` is invertible, `leastSquaresGrad M r u = 0` holds iff `u = M⁻¹ r`. -/
theorem leastSquaresGrad_eq_zero_iff {M : JointMatrix d n} (hM : IsUnit M.det)
    (r u : JointState d n) :
    leastSquaresGrad M r u = 0 ↔ u = M⁻¹.toEuclideanLin r := by
  rw [leastSquaresGrad, sub_eq_zero]
  constructor
  · intro heq
    calc u = (1 : JointMatrix d n).toEuclideanLin u := (one_toEuclideanLin_apply u).symm
      _ = (M⁻¹ * M).toEuclideanLin u := by rw [Matrix.nonsing_inv_mul M hM]
      _ = M⁻¹.toEuclideanLin (M.toEuclideanLin u) := by rw [mul_toEuclideanLin_apply]
      _ = M⁻¹.toEuclideanLin ((1 : JointMatrix d n).toEuclideanLin (M.toEuclideanLin u)) := by
            rw [one_toEuclideanLin_apply]
      _ = M⁻¹.toEuclideanLin (((Mᵀ)⁻¹ * Mᵀ).toEuclideanLin (M.toEuclideanLin u)) := by
            rw [Matrix.nonsing_inv_mul Mᵀ (by rwa [Matrix.det_transpose])]
      _ = M⁻¹.toEuclideanLin ((Mᵀ)⁻¹.toEuclideanLin ((Mᵀ * M).toEuclideanLin u)) := by
            rw [mul_toEuclideanLin_apply (Mᵀ)⁻¹ Mᵀ, mul_toEuclideanLin_apply Mᵀ M]
      _ = M⁻¹.toEuclideanLin ((Mᵀ)⁻¹.toEuclideanLin (Mᵀ.toEuclideanLin r)) := by rw [heq]
      _ = M⁻¹.toEuclideanLin (((Mᵀ)⁻¹ * Mᵀ).toEuclideanLin r) := by
            rw [← mul_toEuclideanLin_apply (Mᵀ)⁻¹ Mᵀ]
      _ = M⁻¹.toEuclideanLin r := by
            rw [Matrix.nonsing_inv_mul Mᵀ (by rwa [Matrix.det_transpose]),
              one_toEuclideanLin_apply]
  · rintro rfl
    rw [mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply M M⁻¹,
      Matrix.mul_nonsing_inv M hM, one_toEuclideanLin_apply]

/-- Solution predicate for the singularly perturbed `TVD-SP_ε` two-timescale ODE system
$\dot{p} = u$, $\epsilon \dot{u} = -\nabla F(u)$ (eq. `(16)`). -/
def IsTvdSPSolution (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ ε : ℝ)
    (p₀ u₀ : JointState d n) (p u : ℝ → JointState d n) : Prop :=
  ContinuousOn p (Set.Ici 0) ∧ ContinuousOn u (Set.Ici 0) ∧ p 0 = p₀ ∧ u 0 = u₀ ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt p (u t) (Set.Ici 0) t ∧
      HasDerivWithinAt u
        (-(ε⁻¹ • leastSquaresGrad (1 - Jp (p t) t) (-κ • (p t - c (p t) t) + Jt (p t) t) (u t)))
        (Set.Ici 0) t

/-- Defining equality for `IsTvdSPSolution`. -/
theorem isTvdSPSolution_def (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ ε : ℝ)
    (p₀ u₀ : JointState d n) (p u : ℝ → JointState d n) :
    IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u =
      (ContinuousOn p (Set.Ici 0) ∧ ContinuousOn u (Set.Ici 0) ∧ p 0 = p₀ ∧ u 0 = u₀ ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt p (u t) (Set.Ici 0) t ∧
          HasDerivWithinAt u
            (-(ε⁻¹ •
              leastSquaresGrad (1 - Jp (p t) t) (-κ • (p t - c (p t) t) + Jt (p t) t) (u t)))
            (Set.Ici 0) t) := by
  rfl

/-- Characterization of `IsTvdSPSolution`. -/
@[simp, grind =]
theorem isTvdSPSolution_iff {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ ε : ℝ}
    {p₀ u₀ : JointState d n} {p u : ℝ → JointState d n} :
    IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u ↔
      ContinuousOn p (Set.Ici 0) ∧ ContinuousOn u (Set.Ici 0) ∧ p 0 = p₀ ∧ u 0 = u₀ ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt p (u t) (Set.Ici 0) t ∧
          HasDerivWithinAt u
            (-(ε⁻¹ •
              leastSquaresGrad (1 - Jp (p t) t) (-κ • (p t - c (p t) t) + Jt (p t) t) (u t)))
            (Set.Ici 0) t := by
  rfl

/-- Scaled-velocity characterization of `IsTvdSPSolution`: whenever `ε ≠ 0`, `IsTvdSPSolution`
is equivalent to the uninverted singular-perturbation form $\dot{p} = u$,
$\frac{d}{dt}(\epsilon u) = -\nabla F(u)$ (eq. `(16)`). -/
theorem isTvdSPSolution_smul_deriv_u {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ ε : ℝ} (hε : ε ≠ 0)
    {p₀ u₀ : JointState d n} {p u : ℝ → JointState d n} :
    IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u ↔
      ContinuousOn p (Set.Ici 0) ∧ ContinuousOn u (Set.Ici 0) ∧ p 0 = p₀ ∧ u 0 = u₀ ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt p (u t) (Set.Ici 0) t ∧
          HasDerivWithinAt (fun s ↦ ε • u s)
            (-leastSquaresGrad (1 - Jp (p t) t)
              (-κ • (p t - c (p t) t) + Jt (p t) t) (u t))
            (Set.Ici 0) t := by
  rw [isTvdSPSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦
      and_congr_right fun _ ↦ ?_
  let g : JointState d n :=
    leastSquaresGrad (1 - Jp (p t) t) (-κ • (p t - c (p t) t) + Jt (p t) t) (u t)
  change HasDerivWithinAt u (-(ε⁻¹ • g)) (Set.Ici 0) t ↔
    HasDerivWithinAt (fun s ↦ ε • u s) (-g) (Set.Ici 0) t
  constructor
  · intro hu
    have h1 : HasDerivWithinAt (fun s ↦ ε • u s) (ε • (-(ε⁻¹ • g))) (Set.Ici 0) t :=
      hu.const_smul ε
    rwa [smul_neg, smul_smul, mul_inv_cancel₀ hε, one_smul] at h1
  · intro hsu
    have h1 : HasDerivWithinAt (fun s ↦ ε⁻¹ • (ε • u s)) (ε⁻¹ • (-g)) (Set.Ici 0) t :=
      hsu.const_smul ε⁻¹
    have hfun : (fun s ↦ ε⁻¹ • (ε • u s)) = u := by
      ext s
      rw [smul_smul, inv_mul_cancel₀ hε, one_smul]
    rwa [hfun, smul_neg] at h1

/-- Global exponential stability of the frozen boundary-layer dynamics
$\frac{du}{d\eta} = -\nabla F(u)$ around $u_* = M^{-1} r$ for any invertible $M$ and contraction
rate $c_{\mathrm{fast}} > 0$ satisfying
$c_{\mathrm{fast}} \|v\|^2 \le \langle (M^\top M) v, v \rangle$. -/
theorem boundaryLayer_exp_stable {M : JointMatrix d n} (hM : IsUnit M.det)
    (r : JointState d n) {c_fast : ℝ} (hc_pos : 0 < c_fast)
    (hcoerc : ∀ v : JointState d n, c_fast * ‖v‖ ^ 2 ≤ ⟪(Mᵀ * M).toEuclideanLin v, v⟫)
    {u₀ : JointState d n} {u : ℝ → JointState d n}
    (hu : ODE.IsGlobalODESolutionIci (fun _ v ↦ -leastSquaresGrad M r v) u₀ u)
    {η : ℝ} (hη : 0 ≤ η) :
    ‖u η - M⁻¹.toEuclideanLin r‖ ≤ ‖u₀ - M⁻¹.toEuclideanLin r‖ * Real.exp (-c_fast * η) := by
  let uStar : JointState d n := M⁻¹.toEuclideanLin r
  have hzero : -leastSquaresGrad M r uStar = 0 := by
    rw [neg_eq_zero]
    exact (leastSquaresGrad_eq_zero_iff hM r uStar).mpr rfl
  have hcon : ODE.IsContractingOn (fun v ↦ -leastSquaresGrad M r v) Set.univ c_fast := by
    rw [ODE.isContractingOn_iff]
    refine ⟨hc_pos, fun x _ y _ ↦ ?_⟩
    have hdiff : -leastSquaresGrad M r x - -leastSquaresGrad M r y =
        -((Mᵀ * M).toEuclideanLin (x - y)) := by
      simp [leastSquaresGrad, map_sub]
    rw [hdiff, inner_neg_left]
    linarith [hcoerc (x - y)]
  simpa only [hu.apply_zero, sub_zero] using
    ODE.norm_sub_equilibrium_le_mul_exp_of_isOneSidedLipschitzOn hcon.2 hzero hu.continuousOn
      (fun s hs ↦ hu.hasDerivWithinAt_Ici hs) hη

/-- Global exponential stability of the frozen boundary-layer dynamics
$\frac{du}{d\eta} = -\nabla F(u)$ around $u_* = M^{-1} r$ derived directly from invertibility
`hM : IsUnit M.det` (Theorem `th: main result`, lines 553–574). -/
theorem boundaryLayer_exp_stable_of_isUnit {M : JointMatrix d n} (hM : IsUnit M.det) :
    ∃ c_fast > (0 : ℝ),
      ∀ (r : JointState d n) (u₀ : JointState d n) (u : ℝ → JointState d n),
        ODE.IsGlobalODESolutionIci (fun _ v ↦ -leastSquaresGrad M r v) u₀ u →
        ∀ η ≥ (0 : ℝ),
          ‖u η - M⁻¹.toEuclideanLin r‖ ≤
            ‖u₀ - M⁻¹.toEuclideanLin r‖ * Real.exp (-c_fast * η) := by
  let Linv : JointState d n →L[ℝ] JointState d n := M⁻¹.toEuclideanLin.toContinuousLinearMap
  let B : ℝ := max ‖Linv‖ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1 / B ^ 2, by positivity, fun r u₀ u hu η hη ↦ ?_⟩
  refine boundaryLayer_exp_stable hM r (by positivity) (fun v ↦ ?_) hu hη
  have hv_eq : v = Linv (M.toEuclideanLin v) := by
    change v = M⁻¹.toEuclideanLin (M.toEuclideanLin v)
    rw [← mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul M hM, one_toEuclideanLin_apply]
  have hv_norm : ‖v‖ ≤ B * ‖M.toEuclideanLin v‖ := by
    calc ‖v‖ = ‖Linv (M.toEuclideanLin v)‖ := by rw [← hv_eq]
      _ ≤ ‖Linv‖ * ‖M.toEuclideanLin v‖ := Linv.le_opNorm _
      _ ≤ B * ‖M.toEuclideanLin v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hv_sq : (1 / B ^ 2) * ‖v‖ ^ 2 ≤ ‖M.toEuclideanLin v‖ ^ 2 := by
    have hsq : ‖v‖ ^ 2 ≤ (B * ‖M.toEuclideanLin v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (sq_pos_of_pos hB_pos)]
    calc ‖v‖ ^ 2 ≤ (B * ‖M.toEuclideanLin v‖) ^ 2 := hsq
      _ = ‖M.toEuclideanLin v‖ ^ 2 * B ^ 2 := by ring
  have hinner : ⟪(Mᵀ * M).toEuclideanLin v, v⟫ = ‖M.toEuclideanLin v‖ ^ 2 := by
    have hadj : Mᵀ.toEuclideanLin = M.toEuclideanLin.adjoint := by
      simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
    rw [mul_toEuclideanLin_apply, hadj, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  linarith

end FastLeastSquares

end Papers.arxiv_2512_02163
