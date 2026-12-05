module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chi Xu, Zhenhua Wang, Nacim Meslem,
Tarek Raïssi, and Yacine Chitour, "Interval Estimation for Bounded Jacobian Nonlinear Systems by
Zonotope Analysis", arXiv:2509.16000, https://arxiv.org/abs/2509.16000. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2509.16000/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2509_16000.ZonotopeEstimator

/-!
# Nonlinear Pendulum Model and Joint Intended-Domain Verification

Formalization of Section 4 (`\label{sec4}`) of Chi Xu, Zhenhua Wang, Nacim Meslem, Tarek Raïssi,
and Yacine Chitour, *Interval Estimation for Bounded Jacobian Nonlinear Systems by Zonotope
Analysis* (`arXiv:2509.16000`), together with a concrete intended-domain joint non-vacuity
certificate establishing that all hypotheses of Theorem 1, Theorem 2, and the comprehensive
interval estimator are simultaneously satisfiable on a non-degenerate bounded-Jacobian
nonlinear system.

## Main declarations

- **Section 4 pendulum system**: `pendulumA`, `pendulumF`, `pendulumC`, `pendulumD1`, `pendulumD2`,
  `pendulumPlant`, `pendulumWBar`, `pendulumVBar`, `pendulumP0`, `pendulumX0Bar`, `pendulumXHat0`,
  `pendulumMX0`, `pendulumMW`, `pendulumMV`, `pendulumReductionOrder`,
  `pendulumJacobianInterval`, `pendulumJacobianInterval_card_vertexFinset`.
- **Pendulum Jacobian analysis**: `differentiableAt_and_jacobianMatrix_pendulumF`,
  `differentiable_pendulumF`, `jacobianMatrix_pendulumF`, `pendulumF_hasBoundedJacobianOn_univ`,
  `pendulum_theorem2_enclosure`.
- **Concrete joint non-vacuity certificate**: `witnessPlant`, `witnessTrajectory`,
  `witnessObserver`, `witness_observerFeasibleLMI`, `witness_joint_interval_enclosure`.

## Source correspondence (`ifacconf.tex`)

- Section 4 (`\label{sec4}`, lines 555–601): `pendulumA`, `pendulumF`, `pendulumC`, `pendulumD1`,
  `pendulumD2`, `pendulumPlant`, `pendulumWBar`, `pendulumVBar`, `pendulumP0`, `pendulumX0Bar`,
  `pendulumXHat0`, `pendulumJacobianInterval`, `pendulumJacobianInterval_card_vertexFinset`,
  `differentiableAt_and_jacobianMatrix_pendulumF`, `differentiable_pendulumF`,
  `jacobianMatrix_pendulumF`, `pendulumF_hasBoundedJacobianOn_univ`,
  `pendulum_theorem2_enclosure`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2509_16000

/-! ### 1. Section 4 Nonlinear Pendulum System and Global Jacobian Bounds -/

section PendulumModel

/-- State transition matrix `A = [[1, 0.065], [0, 1]]` of the discretized pendulum model. -/
def pendulumA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0.065], ![0, 1]]

/-- Nonlinear drift `f(x) = [0, -0.065 sin(x₁)]ᵀ` of the pendulum model. -/
noncomputable def pendulumF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -0.065 * Real.sin (x.ofLp 0)]

/-- Measurement matrix `C = [1, 0]` of the pendulum model. -/
def pendulumC : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]

/-- Process disturbance input matrix `D₁ = I₂` of the pendulum model. -/
def pendulumD1 : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Measurement noise input matrix `D₂ = [0.1]` of the pendulum model. -/
def pendulumD2 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![0.1]]

/-- Complete `NonlinearPlant` instance for the Section 4 pendulum system (with zero control
matrix `B = 0`). -/
noncomputable def pendulumPlant :
    NonlinearPlant (Fin 2) (Fin 1) (Fin 1) (Fin 2) (Fin 1) where
  A := pendulumA
  B := 0
  C := pendulumC
  D₁ := pendulumD1
  D₂ := pendulumD2
  f := pendulumF

/-- Process disturbance bound `w_bar = [0.006, 0.006]ᵀ`. -/
noncomputable def pendulumWBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.006, 0.006]

/-- Measurement noise bound `v_bar = [0.01]`. -/
noncomputable def pendulumVBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0.01]

/-- Initial zonotope center `p₀ = [1, 0]ᵀ`. -/
noncomputable def pendulumP0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Initial box radius `x̄₀ = [0.1, 1]ᵀ`. -/
noncomputable def pendulumX0Bar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.1, 1]

/-- Initial observer state `x̂₀ = [0.98, 0.02]ᵀ`. -/
noncomputable def pendulumXHat0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.98, 0.02]

/-- Initial zonotope generator matrix `M_{x, 0} = diag([0.1, 1])`. -/
noncomputable def pendulumMX0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal pendulumX0Bar.ofLp

/-- Disturbance zonotope generator matrix `M_w = diag(w_bar)`. -/
noncomputable def pendulumMW : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal pendulumWBar.ofLp

/-- Noise zonotope generator matrix `M_v = diag(v_bar)`. -/
noncomputable def pendulumMV : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal pendulumVBar.ofLp

/-- Zonotope size-reduction order `q = 20` used in Section 4. -/
def pendulumReductionOrder : ℕ := 20

private lemma hasFDerivAt_pendulumF_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (pendulumF y).ofLp 0) (0 : _ →L[ℝ] ℝ) x := by
  have hconst : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (pendulumF y).ofLp 0) = fun _ ↦ (0 : ℝ) := by
    ext y; simp [pendulumF]
  rw [hconst]; exact hasFDerivAt_const (0 : ℝ) x

private lemma hasFDerivAt_pendulumF_coord1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (pendulumF y).ofLp 1)
      ((-0.065 * Real.cos (x.ofLp 0)) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have hcoord : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (pendulumF y).ofLp 1) =
      fun y ↦ -0.065 * Real.sin ((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y) := by
    ext y; simp [pendulumF]
  rw [hcoord]
  have hproj : HasFDerivAt
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    ContinuousLinearMap.hasFDerivAt _
  have hsin : HasDerivAt Real.sin (Real.cos (x.ofLp 0))
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x) :=
    Real.hasDerivAt_sin (x.ofLp 0)
  simpa only [Function.comp_def, mul_smul] using
    (HasDerivAt.comp_hasFDerivAt x hsin hproj).const_mul (-0.065 : ℝ)

/-- Pointwise differentiability and exact Jacobian matrix of `pendulumF` at any `x ∈ ℝ²`:
`jacobianMatrix pendulumF x = [[0, 0], [-0.065 cos(x₁), 0]]`. -/
theorem differentiableAt_and_jacobianMatrix_pendulumF (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ pendulumF x ∧
      jacobianMatrix pendulumF x = Matrix.of ![![0, 0], ![-0.065 * Real.cos (x.ofLp 0), 0]] := by
  let g' : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ![0, (-0.065 * Real.cos (x.ofLp 0)) •
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)]
  have hg : ∀ i : Fin 2, HasFDerivAt (fun y ↦ (pendulumF y).ofLp i) (g' i) x := by
    intro i; fin_cases i
    · exact hasFDerivAt_pendulumF_coord0 x
    · exact hasFDerivAt_pendulumF_coord1 x
  obtain ⟨hf, hJ⟩ := differentiableAt_and_jacobianMatrix_of_hasFDerivAt_coord hg
  refine ⟨hf, hJ.trans ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [g', Matrix.of_apply, EuclideanSpace.single]

/-- `pendulumF` is differentiable everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiable_pendulumF : Differentiable ℝ pendulumF :=
  fun x ↦ (differentiableAt_and_jacobianMatrix_pendulumF x).1

/-- Exact Jacobian matrix formula `jacobianMatrix pendulumF x`. -/
theorem jacobianMatrix_pendulumF (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix pendulumF x = Matrix.of ![![0, 0], ![-0.065 * Real.cos (x.ofLp 0), 0]] :=
  (differentiableAt_and_jacobianMatrix_pendulumF x).2

/-- Jacobian interval matrix `[J̲, J̅]` for the Section 4 pendulum model:
`J̲ = [[0, 0], [-0.065, 0]]`, `J̅ = [[0, 0], [0.065, 0]]` (`Section 4`, lines 586–594). -/
def pendulumJacobianInterval : NumericalAnalysis.IntervalMatrix (Fin 2) (Fin 2) where
  lo := Matrix.of ![![0, 0], ![-0.065, 0]]
  hi := Matrix.of ![![0, 0], ![0.065, 0]]
  le i j := by fin_cases i <;> fin_cases j <;> norm_num

@[simp, grind =] theorem pendulumJacobianInterval_lo :
    pendulumJacobianInterval.lo = Matrix.of ![![0, 0], ![-0.065, 0]] := rfl

@[simp, grind =] theorem pendulumJacobianInterval_hi :
    pendulumJacobianInterval.hi = Matrix.of ![![0, 0], ![0.065, 0]] := rfl

/-- The Section 4 pendulum Jacobian interval has exactly `N = 2 ^ (2^2 - 3) = 2` vertex
matrices (`Section 4`, line 595, `\label{eq39}`). -/
theorem pendulumJacobianInterval_card_vertexFinset :
    (intervalMatrixVertexFinset pendulumJacobianInterval).card = 2 := by
  rw [card_intervalMatrixVertexFinset_sq]
  have heq : intervalMatrixEqualEntryCount pendulumJacobianInterval = 3 := by
    classical
    have hfilt : Finset.univ.filter
        (fun p : Fin 2 × Fin 2 ↦
          pendulumJacobianInterval.lo p.1 p.2 = pendulumJacobianInterval.hi p.1 p.2) =
        {(0, 0), (0, 1), (1, 1)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
      norm_num
    rw [show intervalMatrixEqualEntryCount pendulumJacobianInterval =
      (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦
        pendulumJacobianInterval.lo p.1 p.2 = pendulumJacobianInterval.hi p.1 p.2)).card
      from rfl, hfilt]
    decide
  rw [heq]
  norm_num

/-- Global bounded-Jacobian property for `pendulumF` on `Set.univ` with interval bounds
`pendulumJacobianInterval = [!![0, 0; -0.065, 0], !![0, 0; 0.065, 0]]`. -/
theorem pendulumF_hasBoundedJacobianOn_univ :
    HasBoundedJacobianOn pendulumF Set.univ pendulumJacobianInterval := by
  refine ⟨fun x _ ↦ differentiable_pendulumF x, fun x _ i j ↦ ?_⟩
  rw [jacobianMatrix_pendulumF]
  have hlo := Real.neg_one_le_cos (x.ofLp 0)
  have hhi := Real.cos_le_one (x.ofLp 0)
  fin_cases i <;> fin_cases j <;>
    simp; constructor <;> linarith

/-- Any trajectory of `pendulumPlant` satisfying `HasBoundedSignals` and `obs.xHat0 = p₀` is
enclosed at every step `k` by the `q = 20` reduced zonotope sequence (`Theorem 2`). -/
theorem pendulum_theorem2_enclosure
    {obs : ObserverDesign (Fin 2) (Fin 1)} {traj : PlantTrajectory pendulumPlant}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hxHat0 : obs.xHat0 = p₀)
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ pendulumX0Bar
      pendulumWBar pendulumVBar) (k : ℕ) :
    let M_k := (zonotopeGenReducedSeq pendulumPlant obs pendulumX0Bar
      pendulumWBar pendulumVBar (fun _ ↦ pendulumJacobianInterval) pendulumReductionOrder k).2
    let Z_k : Convex.CenteredZonotope (Fin 2) _ := ⟨observerState pendulumPlant obs traj k, M_k⟩
    traj.x k ∈ Z_k.toSet ∧
      traj.x k ∈ Set.Icc (zonotopeLowerBound Z_k) (zonotopeUpperBound Z_k) :=
  theorem2_zonotope_enclosure_of_global_jacobian
    pendulumF_hasBoundedJacobianOn_univ pendulumReductionOrder hxHat0 hSig k

end PendulumModel

/-! ### 2. Concrete Intended-Domain Joint Non-Vacuity Certificate -/

section JointNonVacuityWitness

/-- Concrete `2 × 2` nonlinear system using the exact pendulum nonlinearity `pendulumF`,
`A = [[0, 1/16], [0, 0]]`, `C = [1, 0]`, `D₁ = (1/8) I₂`, `D₂ = [1/8]`. -/
noncomputable def witnessPlant :
    NonlinearPlant (Fin 2) (Fin 1) (Fin 1) (Fin 2) (Fin 1) where
  A := Matrix.of ![![0, 1 / 16], ![0, 0]]
  B := 0
  C := Matrix.of ![![1, 0]]
  D₁ := (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  D₂ := Matrix.of ![![1 / 8]]
  f := pendulumF

/-- Concrete observer design `L = [1/16, 0]ᵀ`, `x̂₀ = [1, 0]ᵀ`. -/
noncomputable def witnessObserver : ObserverDesign (Fin 2) (Fin 1) where
  L := Matrix.of ![![1 / 16], ![0]]
  xHat0 := pendulumP0

private lemma witness_hy0 (e0 e1 d0 w0 v0 y0 : ℝ) :
    -(y0 ^ 2) +
      2 * y0 * (-(1 / 16) * e0 + (1 / 16) * e1 + d0 + (1 / 8) * w0 - (1 / 128) * v0) ≤
      -(1 / 2) * y0 ^ 2 + (3 / 64) * e0 ^ 2 + (3 / 64) * e1 ^ 2 +
        6 * d0 ^ 2 + (3 / 16) * w0 ^ 2 + (3 / 4096) * v0 ^ 2 := by
  let s0 := -(1 / 16) * e0 + (1 / 16) * e1 + (1 / 8) * w0 - (1 / 128) * v0
  have ha : -(y0 ^ 2) + 2 * y0 * (s0 + d0) ≤ -(1 / 2) * y0 ^ 2 + 3 * s0 ^ 2 + 6 * d0 ^ 2 := by
    nlinarith [sq_nonneg (y0 - 2 * (s0 + d0)), sq_nonneg (s0 - 2 * d0)]
  have hb : (-(1 / 16) * e0 + (1 / 16) * e1) ^ 2 ≤
      2 * (((1 / 16) * e0) ^ 2 + ((1 / 16) * e1) ^ 2) := by
    nlinarith [sq_nonneg (-(1 / 16) * e0 - (1 / 16) * e1)]
  have hc : ((1 / 8) * w0 - (1 / 128) * v0) ^ 2 ≤
      2 * (((1 / 8) * w0) ^ 2 + ((1 / 128) * v0) ^ 2) := by
    nlinarith [sq_nonneg ((1 / 8) * w0 + (1 / 128) * v0)]
  have hd : s0 ^ 2 ≤ 2 * ((-(1 / 16) * e0 + (1 / 16) * e1) ^ 2 +
      ((1 / 8) * w0 - (1 / 128) * v0) ^ 2) := by
    dsimp only [s0]
    nlinarith [sq_nonneg ((-(1 / 16) * e0 + (1 / 16) * e1) - ((1 / 8) * w0 - (1 / 128) * v0))]
  have ha' : -(y0 ^ 2) +
      2 * y0 * (-(1 / 16) * e0 + (1 / 16) * e1 + d0 + (1 / 8) * w0 - (1 / 128) * v0) ≤
      -(1 / 2) * y0 ^ 2 + 3 * s0 ^ 2 + 6 * d0 ^ 2 := by
    convert ha using 2; dsimp only [s0]; ring
  linarith

private lemma witness_quad_neg (e0 e1 d0 d1 w0 w1 v0 y0 y1 u0 u1 J10 : ℝ)
    (hJ10 : |J10| ≤ 1 / 10)
    (h_nz : e0 ≠ 0 ∨ e1 ≠ 0 ∨ d0 ≠ 0 ∨ d1 ≠ 0 ∨ w0 ≠ 0 ∨ w1 ≠ 0 ∨
      v0 ≠ 0 ∨ y0 ≠ 0 ∨ y1 ≠ 0 ∨ u0 ≠ 0 ∨ u1 ≠ 0) :
    -(1 / 2) * (e0 ^ 2 + e1 ^ 2) + (1 / 2) * J10 * e0 * e1 -
      (1 / 2) * (e0 * d0 + e1 * d1) - 8 * (d0 ^ 2 + d1 ^ 2) -
      (w0 ^ 2 + w1 ^ 2) - v0 ^ 2 - (y0 ^ 2 + y1 ^ 2) +
      2 * y0 * (-(1 / 16) * e0 + (1 / 16) * e1 + d0 + (1 / 8) * w0 - (1 / 128) * v0) +
      2 * y1 * (d1 + (1 / 8) * w1) - 2 * (u0 ^ 2 + u1 ^ 2) +
      10 * u1 * (J10 * e0) < 0 := by
  have hJe01 : (1 / 2) * J10 * e0 * e1 ≤ (1 / 20) * (e0 ^ 2 + e1 ^ 2) := by
    have h1 : |(1 / 2) * J10 * e0 * e1| = (1 / 2) * |J10| * (|e0| * |e1|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have h2 : |e0| * |e1| ≤ (e0 ^ 2 + e1 ^ 2) / 2 := by
      nlinarith [sq_nonneg (|e0| - |e1|), sq_abs e0, sq_abs e1]
    have h3 : |(1 / 2) * J10 * e0 * e1| ≤ (1 / 20) * (e0 ^ 2 + e1 ^ 2) := by
      nlinarith [mul_nonneg (abs_nonneg e0) (abs_nonneg e1)]
    exact (abs_le.mp h3).2
  have hu1J : 10 * u1 * (J10 * e0) ≤ (5 / 4) * u1 ^ 2 + (1 / 5) * e0 ^ 2 := by
    have h1 : |10 * u1 * (J10 * e0)| = 10 * |J10| * (|u1| * |e0|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; ring
    have h2 : |u1| * |e0| ≤ (5 / 4) * u1 ^ 2 + (1 / 5) * e0 ^ 2 := by
      nlinarith [sq_nonneg ((5 / 2 : ℝ) * |u1| - |e0|), sq_abs u1, sq_abs e0]
    have h3 : |10 * u1 * (J10 * e0)| ≤ (5 / 4) * u1 ^ 2 + (1 / 5) * e0 ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg u1) (abs_nonneg e0)]
    exact (abs_le.mp h3).2
  have hed : -(1 / 2) * (e0 * d0 + e1 * d1) ≤
      (1 / 8) * e0 ^ 2 + (1 / 2) * d0 ^ 2 + (1 / 8) * e1 ^ 2 + (1 / 2) * d1 ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * e0 + d0), sq_nonneg ((1 / 2 : ℝ) * e1 + d1)]
  have hy0 := witness_hy0 e0 e1 d0 w0 v0 y0
  have hy1 : -(y1 ^ 2) + 2 * y1 * (d1 + (1 / 8) * w1) ≤
      -(1 / 2) * y1 ^ 2 + 6 * d1 ^ 2 + (3 / 64) * w1 ^ 2 := by
    nlinarith [sq_nonneg (y1 - 2 * (d1 + (1 / 8) * w1)), sq_nonneg ((1 / 8) * w1 - 2 * d1)]
  have hsum_pos : 0 < e0 ^ 2 + e1 ^ 2 + d0 ^ 2 + d1 ^ 2 + w0 ^ 2 + w1 ^ 2 +
      v0 ^ 2 + y0 ^ 2 + y1 ^ 2 + u0 ^ 2 + u1 ^ 2 := by
    have hsq : ∀ t : ℝ, 0 ≤ t ^ 2 := sq_nonneg
    rcases h_nz with h | h | h | h | h | h | h | h | h | h | h
    all_goals
      have hp := sq_pos_of_ne_zero h
      linarith [hsq e0, hsq e1, hsq d0, hsq d1, hsq w0, hsq w1, hsq v0, hsq y0, hsq y1,
        hsq u0, hsq u1]
  have hcomb :
      -(1 / 2) * (e0 ^ 2 + e1 ^ 2) + ((1 / 20) * (e0 ^ 2 + e1 ^ 2)) +
      ((1 / 8) * e0 ^ 2 + (1 / 2) * d0 ^ 2 + (1 / 8) * e1 ^ 2 + (1 / 2) * d1 ^ 2) -
      8 * (d0 ^ 2 + d1 ^ 2) - (w0 ^ 2 + w1 ^ 2) - v0 ^ 2 +
      (-(1 / 2) * y0 ^ 2 + (3 / 64) * e0 ^ 2 + (3 / 64) * e1 ^ 2 +
        6 * d0 ^ 2 + (3 / 16) * w0 ^ 2 + (3 / 4096) * v0 ^ 2) +
      (-(1 / 2) * y1 ^ 2 + 6 * d1 ^ 2 + (3 / 64) * w1 ^ 2) -
      2 * (u0 ^ 2 + u1 ^ 2) + ((5 / 4) * u1 ^ 2 + (1 / 5) * e0 ^ 2) ≤
      -(1 / 64) * (e0 ^ 2 + e1 ^ 2 + d0 ^ 2 + d1 ^ 2 + w0 ^ 2 + w1 ^ 2 +
        v0 ^ 2 + y0 ^ 2 + y1 ^ 2 + u0 ^ 2 + u1 ^ 2) := by
    rw [← sub_nonpos]
    have hring :
        (-(1 / 2) * (e0 ^ 2 + e1 ^ 2) + ((1 / 20) * (e0 ^ 2 + e1 ^ 2)) +
          ((1 / 8) * e0 ^ 2 + (1 / 2) * d0 ^ 2 + (1 / 8) * e1 ^ 2 + (1 / 2) * d1 ^ 2) -
          8 * (d0 ^ 2 + d1 ^ 2) - (w0 ^ 2 + w1 ^ 2) - v0 ^ 2 +
          (-(1 / 2) * y0 ^ 2 + (3 / 64) * e0 ^ 2 + (3 / 64) * e1 ^ 2 +
            6 * d0 ^ 2 + (3 / 16) * w0 ^ 2 + (3 / 4096) * v0 ^ 2) +
          (-(1 / 2) * y1 ^ 2 + 6 * d1 ^ 2 + (3 / 64) * w1 ^ 2) -
          2 * (u0 ^ 2 + u1 ^ 2) + ((5 / 4) * u1 ^ 2 + (1 / 5) * e0 ^ 2)) -
        (-(1 / 64) * (e0 ^ 2 + e1 ^ 2 + d0 ^ 2 + d1 ^ 2 + w0 ^ 2 + w1 ^ 2 +
          v0 ^ 2 + y0 ^ 2 + y1 ^ 2 + u0 ^ 2 + u1 ^ 2)) =
        -(1 / 16) * e0 ^ 2 - (21 / 80) * e1 ^ 2 - (95 / 64) * d0 ^ 2 - (95 / 64) * d1 ^ 2 -
        (51 / 64) * w0 ^ 2 - (15 / 16) * w1 ^ 2 - (4029 / 4096) * v0 ^ 2 -
        (31 / 64) * y0 ^ 2 - (31 / 64) * y1 ^ 2 - (127 / 64) * u0 ^ 2 - (47 / 64) * u1 ^ 2 := by
      ring
    rw [hring]
    have hsub : ∀ {a c x : ℝ}, a ≤ 0 → 0 ≤ c → a - c * x ^ 2 ≤ 0 := fun ha hc ↦
      sub_nonpos.mpr (le_trans ha (mul_nonneg hc (sq_nonneg _)))
    refine hsub (hsub (hsub (hsub (hsub (hsub (hsub (hsub (hsub (hsub
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg e0))
      (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num))
      (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num))
      (by norm_num)) (by norm_num)
  linarith [hJe01, hu1J, hed, hy0, hy1]

private lemma witness_observerLMI1_vertex_negDef (v : Fin 2 → Fin 2 → Bool) :
    NegDef (observerLMI1 witnessPlant.A witnessPlant.C witnessPlant.D₁ witnessPlant.D₂
      (1 / 2) (1 / 4) 8 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of ![![1 / 16], ![0]]) ((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (intervalVertex pendulumJacobianInterval v)) := by
  let J := intervalVertex pendulumJacobianInterval v
  have hJ_entries : J 0 0 = 0 ∧ J 0 1 = 0 ∧ J 1 1 = 0 ∧ |J 1 0| ≤ 1 / 10 := by
    simp only [J, intervalVertex_apply, pendulumJacobianInterval_lo, pendulumJacobianInterval_hi]
    cases v 0 0 <;> cases v 0 1 <;> cases v 1 0 <;> cases v 1 1 <;> norm_num
  obtain ⟨hJ00, hJ01, hJ11, hJ10⟩ := hJ_entries
  refine negDef_of_dotProduct_mulVec_neg ?_ fun z hz ↦ ?_
  · ext (i | i) (j | j)
    all_goals
      simp only [observerLMI1_def, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    all_goals
      fin_cases i <;> fin_cases j <;> simp [add_comm]
  · let e0 : ℝ := z (Sum.inl (Sum.inl (Sum.inl 0)))
    let e1 : ℝ := z (Sum.inl (Sum.inl (Sum.inl 1)))
    let d0 : ℝ := z (Sum.inl (Sum.inl (Sum.inr 0)))
    let d1 : ℝ := z (Sum.inl (Sum.inl (Sum.inr 1)))
    let w0 : ℝ := z (Sum.inl (Sum.inr (Sum.inl 0)))
    let w1 : ℝ := z (Sum.inl (Sum.inr (Sum.inl 1)))
    let v0 : ℝ := z (Sum.inl (Sum.inr (Sum.inr 0)))
    let y0 : ℝ := z (Sum.inr (Sum.inl 0))
    let y1 : ℝ := z (Sum.inr (Sum.inl 1))
    let u0 : ℝ := z (Sum.inr (Sum.inr 0))
    let u1 : ℝ := z (Sum.inr (Sum.inr 1))
    have h_nz : e0 ≠ 0 ∨ e1 ≠ 0 ∨ d0 ≠ 0 ∨ d1 ≠ 0 ∨ w0 ≠ 0 ∨ w1 ≠ 0 ∨
        v0 ≠ 0 ∨ y0 ≠ 0 ∨ y1 ≠ 0 ∨ u0 ≠ 0 ∨ u1 ≠ 0 := by
      by_contra! hall
      obtain ⟨he0, he1, hd0, hd1, hw0, hw1, hv0, hy0, hy1, hu0, hu1⟩ := hall
      apply hz; ext (((i | i) | (i | i)) | (i | i)) <;> fin_cases i <;> assumption
    have hquad : z ⬝ᵥ (observerLMI1 witnessPlant.A witnessPlant.C witnessPlant.D₁
        witnessPlant.D₂ (1 / 2) (1 / 4) 8 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.of ![![1 / 16], ![0]]) ((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) J *ᵥ z) =
        -(1 / 2) * (e0 ^ 2 + e1 ^ 2) + (1 / 2) * J 1 0 * e0 * e1 -
          (1 / 2) * (e0 * d0 + e1 * d1) - 8 * (d0 ^ 2 + d1 ^ 2) -
          (w0 ^ 2 + w1 ^ 2) - v0 ^ 2 - (y0 ^ 2 + y1 ^ 2) +
          2 * y0 * (-(1 / 16) * e0 + (1 / 16) * e1 + d0 + (1 / 8) * w0 - (1 / 128) * v0) +
          2 * y1 * (d1 + (1 / 8) * w1) - 2 * (u0 ^ 2 + u1 ^ 2) +
          10 * u1 * (J 1 0 * e0) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, observerLMI1_def, witnessPlant, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.transpose_apply,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hJ00, hJ01, hJ11,
        smul_eq_mul, e0, e1, d0, d1, w0, w1, v0, y0, y1, u0, u1]
      norm_num
      ring
    rw [hquad]
    exact witness_quad_neg e0 e1 d0 d1 w0 w1 v0 y0 y1 u0 u1 (J 1 0) hJ10 h_nz

private lemma witness_observerLMI2_posDef :
    (observerLMI2 (Fin 2) (Fin 1) (1 / 2) 1 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  rw [posDef_observerLMI2_iff_schur (by norm_num : (0 : ℝ) < 2 + 2)]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;> simp
  · let x0 : ℝ := z (Sum.inl 0)
    let x1 : ℝ := z (Sum.inl 1)
    let w0 : ℝ := z (Sum.inr (Sum.inl 0))
    let w1 : ℝ := z (Sum.inr (Sum.inl 1))
    let v0 : ℝ := z (Sum.inr (Sum.inr 0))
    have hquad : z ⬝ᵥ (Matrix.fromBlocks
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (2 + 2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (Matrix.fromBlocks ((2 - 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          ((2 - 1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) *ᵥ z) =
        (1 / 4) * x0 ^ 2 + (1 / 4) * x1 ^ 2 + w0 ^ 2 + w1 ^ 2 + v0 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        x0, x1, w0, w1, v0]
      norm_num
      ring
    have h_nz : x0 ≠ 0 ∨ x1 ≠ 0 ∨ w0 ≠ 0 ∨ w1 ≠ 0 ∨ v0 ≠ 0 := by
      by_contra! hall
      obtain ⟨hx0, hx1, hw0, hw1, hv0⟩ := hall
      apply hz; ext (i | (i | i)) <;> fin_cases i <;> assumption
    simp only [star_trivial]
    rw [hquad]
    rcases h_nz with h | h | h | h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg x0, sq_nonneg x1,
        sq_nonneg w0, sq_nonneg w1, sq_nonneg v0]

/-- Joint feasibility of the Theorem 1 observer LMIs for `witnessPlant` across the entire
pendulum Jacobian interval `pendulumJacobianInterval`. -/
theorem witness_observerFeasibleLMI :
    ObserverFeasibleLMI witnessPlant pendulumJacobianInterval
      (1 / 2) (1 / 4) 8 1 2 2
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of ![![1 / 16], ![0]])
      ((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [observerFeasibleLMI_iff_intervalVertex]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, Matrix.PosDef.one,
    witness_observerLMI1_vertex_negDef, witness_observerLMI2_posDef⟩

/-- Concrete recursive plant trajectory for `witnessPlant` starting at `x₀ = [1.05, -0.5]ᵀ`
under bounded disturbances `w_k = [0.006, 0.006]ᵀ` and `v_k = [0.01]`. -/
noncomputable def witnessState : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1.05, -0.5]
  | k + 1 =>
    mulVecEuclidean witnessPlant.A (witnessState k) +
      witnessPlant.f (witnessState k) +
      mulVecEuclidean witnessPlant.D₁ pendulumWBar

/-- Complete `PlantTrajectory` witness for `witnessPlant`. -/
noncomputable def witnessTrajectory : PlantTrajectory witnessPlant where
  x := witnessState
  y k := mulVecEuclidean witnessPlant.C (witnessState k) +
    mulVecEuclidean witnessPlant.D₂ pendulumVBar
  u _ := 0
  w _ := pendulumWBar
  v _ := pendulumVBar
  state_step k := by simp [witnessState, witnessPlant]
  output_eq _ := rfl

/-- Joint intended-domain certificate: on the concrete 2D bounded-Jacobian nonlinear system
`witnessPlant` with trajectory `witnessTrajectory` and observer `witnessObserver`, all hypotheses
of `Theorem 1`, `Theorem 2`, and the comprehensive interval estimator (`Eq. (57)`) are jointly
satisfied and yield guaranteed state enclosure at every time step `k : ℕ`. -/
theorem witness_joint_interval_enclosure (k : ℕ) :
    let φ := peakErrorRadius (1 / 2) 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (estimationError witnessPlant witnessObserver witnessTrajectory 0)
      pendulumWBar pendulumVBar k
    let xLo_p :=
      offlineLowerBound (observerState witnessPlant witnessObserver witnessTrajectory k) φ
    let xHi_p :=
      offlineUpperBound (observerState witnessPlant witnessObserver witnessTrajectory k) φ
    let M_k := (zonotopeGenReducedSeq witnessPlant witnessObserver pendulumX0Bar
      pendulumWBar pendulumVBar (fun _ ↦ pendulumJacobianInterval) pendulumReductionOrder k).2
    let Z_k : Convex.CenteredZonotope (Fin 2) _ :=
      ⟨observerState witnessPlant witnessObserver witnessTrajectory k, M_k⟩
    let xLo_z := zonotopeLowerBound Z_k
    let xHi_z := zonotopeUpperBound Z_k
    witnessTrajectory.x k ∈ Set.Icc
      (comprehensiveLowerBound xLo_p xLo_z)
      (comprehensiveUpperBound xHi_p xHi_z) := by
  have hSig : HasBoundedSignals witnessTrajectory.w witnessTrajectory.v
      (witnessTrajectory.x 0) pendulumP0 pendulumX0Bar pendulumWBar pendulumVBar := by
    refine ⟨fun _ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · fin_cases i
      · change |(0.006 : ℝ)| ≤ 0.006; norm_num
      · change |(0.006 : ℝ)| ≤ 0.006; norm_num
    · fin_cases i; change |(0.01 : ℝ)| ≤ 0.01; norm_num
    · fin_cases i
      · change |(1.05 : ℝ) - 1| ≤ 0.1; norm_num
      · change |(-0.5 : ℝ) - 0| ≤ 1; norm_num
  have hL : witnessObserver.L =
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        (Matrix.of ![![1 / 16], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) := by
    simp [witnessObserver]
  have hJac_seq : ∀ m < k, HasBoundedJacobianOn witnessPlant.f
      (⟨observerState witnessPlant witnessObserver witnessTrajectory m,
        (zonotopeGenReducedSeq witnessPlant witnessObserver pendulumX0Bar
          pendulumWBar pendulumVBar (fun _ ↦ pendulumJacobianInterval)
          pendulumReductionOrder m).2⟩ :
        Convex.CenteredZonotope (Fin 2) _).toSet
      pendulumJacobianInterval := fun _ _ ↦
    ⟨fun x _ ↦ pendulumF_hasBoundedJacobianOn_univ.1 x trivial,
      fun x _ ↦ pendulumF_hasBoundedJacobianOn_univ.2 x trivial⟩
  exact mem_Icc_comprehensiveBounds (sys := witnessPlant) (obs := witnessObserver)
    (traj := witnessTrajectory) (X := Set.univ) (p₀ := pendulumP0)
    (x0_bar := pendulumX0Bar) (w_bar := pendulumWBar) (v_bar := pendulumVBar)
    (A_int := fun _ ↦ pendulumJacobianInterval) pendulumReductionOrder rfl convex_univ
    pendulumF_hasBoundedJacobianOn_univ hSig witness_observerFeasibleLMI hL k hJac_seq
    (fun _ _ ↦ ⟨trivial, trivial⟩)

end JointNonVacuityWitness

end Papers.arxiv_2509_16000
