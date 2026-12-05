module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi Xu, Zhenhua Wang, Nacim Meslem, Tarek
   Raissi, Yacine Chitour, "Interval Estimation for Bounded Jacobian Nonlinear Systems by
   Zonotope Analysis", arXiv:2509.16000, https://arxiv.org/abs/2509.16000. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16000.Defs
public import Papers.arxiv_2509_16000.MatrixInequality
public import Papers.arxiv_2509_16000.Zonotope
public import PaperLib.Optimization.Control.DiscreteISS.Basic

/-!
# Bounded-Error Luenberger Observer and Peak-to-Peak Performance Analysis

Formalization of Sections 2.2 and 3.1 of Chi Xu, Zhenhua Wang, Nacim Meslem, Tarek Raïssi, and
Yacine Chitour, *Interval Estimation for Bounded Jacobian Nonlinear Systems by Zonotope Analysis*
(`arXiv:2509.16000`): discrete-time bounded-Jacobian nonlinear systems, unknown-but-bounded
disturbances and measurement noise, Luenberger-like nonlinear observer, input-to-state stability,
zero-input asymptotic stability, peak-to-peak `ℓ²` attenuation bound, vertex LMI reduction, and
offline interval bounds.

## Main declarations

- **Boundedness assumptions**: `hasBoundedJacobianOn_def`, `hasBoundedJacobianOn_iff`,
  `hasBoundedSignals_def`, `hasBoundedSignals_iff`, `HasBoundedSignals.w_bar_nonneg`,
  `HasBoundedSignals.v_bar_nonneg`, `HasBoundedSignals.x0_bar_nonneg`,
  `HasBoundedSignals.w_mem_centeredZonotope`, `HasBoundedSignals.v_mem_centeredZonotope`,
  `HasBoundedSignals.x₀_mem_centeredZonotope`, `HasBoundedSignals.norm_w_sq_le`,
  `HasBoundedSignals.norm_v_sq_le`.
- **Error dynamics**: `estimationError_def`, `estimationError_succ`.
- **Observer LMI feasibility, Lyapunov decrease, and Theorem 1**: `observerFeasibleLMI_def`,
  `observerFeasibleLMI_iff_intervalVertex`,
  `forall_mem_interval_negDef_observerLMI1_iff_vertexFinset`,
  `observerFeasibleLMI_iff_vertexFinset`, `ObserverFeasibleLMI.posDef_P`, `mul_gain_eq_of_posDef`,
  `observerLMI28`, `observerLMI28_def`, `observerLMI29`, `observerLMI29_def`,
  `negDef_observerLMI28_of_negDef_observerLMI1`, `negDef_observerLMI28_iff_negDef_observerLMI29`,
  `lyapunovVal_def`, `lyapunovVal_nonneg`, `lyapunovVal_pos`, `exists_quad_bounds_of_posDef`,
  `lyapunovVal_succ_le`, `lyapunovVal_succ_lt_of_zero_noise`, `lyapunovVal_le_geom`,
  `disturbanceSup`, `disturbanceSup_def`, `disturbanceSup_nonneg`, `norm_le_disturbanceSup`,
  `disturbanceSup_le`, `theorem1_input_to_state_stable`, `theorem1_peak_to_peak_bound`,
  `theorem1_zero_input_tendsto_zero`, `observerAttenuationSet`, `observerOptimalAttenuation`,
  `observerOptimalAttenuation_nonneg`.
- **Offline peak-to-peak interval enclosure**: `peakErrorRadius_def`, `peakErrorRadius_nonneg`,
  `offlineLowerBound_def`, `offlineUpperBound_def`, `ofLp_offlineLowerBound`,
  `ofLp_offlineUpperBound`, `offlineLowerBound_le_offlineUpperBound`, `mem_Icc_offlineBounds`,
  `not_abs_le_of_norm_le_sq_fin2`.

## Source correspondence (`ifacconf.tex`)

- Section 2.2 (`\label{eq11}`, `\label{eq13}`, `\label{eq14}`, `\label{eq15}`):
  `hasBoundedJacobianOn_iff`, `hasBoundedSignals_iff`,
  `HasBoundedSignals.w_mem_centeredZonotope`, `HasBoundedSignals.v_mem_centeredZonotope`,
  `HasBoundedSignals.x₀_mem_centeredZonotope`.
- Section 3.1 (`\label{eq17}`–`\label{eq24}`, `\label{eq28}`–`\label{eq43}`):
  `estimationError_succ`, `observerFeasibleLMI_iff_intervalVertex`,
  `observerFeasibleLMI_iff_vertexFinset`, `observerLMI28`, `observerLMI29`,
  `negDef_observerLMI28_of_negDef_observerLMI1`, `negDef_observerLMI28_iff_negDef_observerLMI29`,
  `exists_quad_bounds_of_posDef`, `lyapunovVal_succ_le`, `lyapunovVal_succ_lt_of_zero_noise`,
  `lyapunovVal_le_geom`, `theorem1_input_to_state_stable`, `theorem1_peak_to_peak_bound`,
  `theorem1_zero_input_tendsto_zero`, `observerAttenuationSet`, `observerOptimalAttenuation`,
  `mem_Icc_offlineBounds`.

## Formalization notes

- **Peak-to-peak componentwise step in Eq. (42) (line 451)**: The compiled text writes
  `‖e_k‖₂ ≤ φ_k² ⇒ |e_k(i)| ≤ φ_k` (`not_abs_le_of_norm_le_sq_fin2` shows this implication does
  not hold as printed); Theorem 1 (`\label{eq23}`) establishes `‖e_k‖₂ ≤ φ_k`, from which
  `|e_k(i)| ≤ ‖e_k‖₂ ≤ φ_k` follows directly (`mem_Icc_offlineBounds`).
- **Vector offset notation in Eq. (43) (lines 457–458)**: The compiled text writes
  `x̂_k ± φ_k I_{n_x}` with the identity matrix `I_{n_x}`; `offlineLowerBound` and
  `offlineUpperBound` apply the scalar radius `φ_k` coordinatewise to `x̂_k`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2509_16000

/-! ### 1. Bounded Jacobian and Bounded Signals Assumptions -/

section PlantAndAssumptions

lemma hasBoundedJacobianOn_def {n_x : Type*} [DecidableEq n_x]
    (f : EuclideanSpace ℝ n_x → EuclideanSpace ℝ n_x)
    (X : Set (EuclideanSpace ℝ n_x)) (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) :
    HasBoundedJacobianOn f X J_int =
      ((∀ x ∈ X, DifferentiableAt ℝ f x) ∧ ∀ x ∈ X, J_int.mem (jacobianMatrix f x)) := rfl

@[simp, grind =] lemma hasBoundedJacobianOn_iff {n_x : Type*} [DecidableEq n_x]
    {f : EuclideanSpace ℝ n_x → EuclideanSpace ℝ n_x}
    {X : Set (EuclideanSpace ℝ n_x)} {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} :
    HasBoundedJacobianOn f X J_int ↔
      (∀ x ∈ X, DifferentiableAt ℝ f x) ∧ ∀ x ∈ X, J_int.mem (jacobianMatrix f x) := Iff.rfl

lemma hasBoundedSignals_def {n_x n_w n_v : Type*}
    (w : ℕ → EuclideanSpace ℝ n_w) (v : ℕ → EuclideanSpace ℝ n_v)
    (x₀ p₀ x0_bar : EuclideanSpace ℝ n_x)
    (w_bar : EuclideanSpace ℝ n_w) (v_bar : EuclideanSpace ℝ n_v) :
    HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar =
      ((∀ k : ℕ, |w k| ≤ w_bar ∧ |v k| ≤ v_bar) ∧ |x₀ - p₀| ≤ x0_bar) := rfl

@[simp, grind =] lemma hasBoundedSignals_iff {n_x n_w n_v : Type*}
    {w : ℕ → EuclideanSpace ℝ n_w} {v : ℕ → EuclideanSpace ℝ n_v}
    {x₀ p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v} :
    HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar ↔
      (∀ k : ℕ, |w k| ≤ w_bar ∧ |v k| ≤ v_bar) ∧ |x₀ - p₀| ≤ x0_bar := Iff.rfl

/-- Under `HasBoundedSignals`, the disturbance bound `w_bar` is entrywise nonnegative. -/
theorem HasBoundedSignals.w_bar_nonneg {n_x n_w n_v : Type*}
    {w : ℕ → EuclideanSpace ℝ n_w} {v : ℕ → EuclideanSpace ℝ n_v}
    {x₀ p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (h : HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar) : 0 ≤ w_bar :=
  fun i ↦ (abs_nonneg ((w 0).ofLp i)).trans ((h.1 0).1 i)

/-- Under `HasBoundedSignals`, the measurement noise bound `v_bar` is entrywise nonnegative. -/
theorem HasBoundedSignals.v_bar_nonneg {n_x n_w n_v : Type*}
    {w : ℕ → EuclideanSpace ℝ n_w} {v : ℕ → EuclideanSpace ℝ n_v}
    {x₀ p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (h : HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar) : 0 ≤ v_bar :=
  fun i ↦ (abs_nonneg ((v 0).ofLp i)).trans ((h.1 0).2 i)

/-- Under `HasBoundedSignals`, the initial-state box radius `x0_bar` is entrywise nonnegative. -/
theorem HasBoundedSignals.x0_bar_nonneg {n_x n_w n_v : Type*}
    {w : ℕ → EuclideanSpace ℝ n_w} {v : ℕ → EuclideanSpace ℝ n_v}
    {x₀ p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (h : HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar) : 0 ≤ x0_bar :=
  fun i ↦ (abs_nonneg ((x₀ - p₀).ofLp i)).trans (h.2 i)

private lemma norm_sq_le_of_abs_le {n : Type*} [Fintype n] {x b : EuclideanSpace ℝ n}
    (hb : 0 ≤ b) (hxb : |x| ≤ b) : ‖x‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  have h1 : ∀ i : n, x.ofLp i ^ 2 ≤ b.ofLp i ^ 2 := fun i ↦ by
    have habs : |x.ofLp i| ≤ b.ofLp i := hxb i
    have hb0 : 0 ≤ b.ofLp i := hb i
    have hsq : |x.ofLp i| ^ 2 ≤ b.ofLp i ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at hsq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct]
  exact Finset.sum_le_sum fun i _ ↦ by simpa only [sq] using h1 i

/-- Under `HasBoundedSignals`, `w k` belongs to the centered diagonal zonotope
`⟨0, diag(w_bar)⟩`. -/
theorem HasBoundedSignals.w_mem_centeredZonotope {n_x n_w n_v : Type*}
    [Fintype n_w] [DecidableEq n_w]
    {w : ℕ → EuclideanSpace ℝ n_w} {v : ℕ → EuclideanSpace ℝ n_v}
    {x₀ p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (h : HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar) (k : ℕ) :
    w k ∈ (⟨0, Matrix.diagonal w_bar.ofLp⟩ : Convex.CenteredZonotope n_w n_w).toSet :=
  (abs_le_iff_mem_centeredZonotope_zero_diagonal h.w_bar_nonneg).mp (h.1 k).1

/-- Under `HasBoundedSignals`, `v k` belongs to the centered diagonal zonotope
`⟨0, diag(v_bar)⟩`. -/
theorem HasBoundedSignals.v_mem_centeredZonotope {n_x n_w n_v : Type*}
    [Fintype n_v] [DecidableEq n_v]
    {w : ℕ → EuclideanSpace ℝ n_w} {v : ℕ → EuclideanSpace ℝ n_v}
    {x₀ p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (h : HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar) (k : ℕ) :
    v k ∈ (⟨0, Matrix.diagonal v_bar.ofLp⟩ : Convex.CenteredZonotope n_v n_v).toSet :=
  (abs_le_iff_mem_centeredZonotope_zero_diagonal h.v_bar_nonneg).mp (h.1 k).2

/-- Under `HasBoundedSignals`, the initial state `x₀` belongs to `⟨p₀, diag(x0_bar)⟩`. -/
theorem HasBoundedSignals.x₀_mem_centeredZonotope {n_x n_w n_v : Type*}
    [Fintype n_x] [DecidableEq n_x]
    {w : ℕ → EuclideanSpace ℝ n_w} {v : ℕ → EuclideanSpace ℝ n_v}
    {x₀ p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (h : HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar) :
    x₀ ∈ (⟨p₀, Matrix.diagonal x0_bar.ofLp⟩ : Convex.CenteredZonotope n_x n_x).toSet :=
  (abs_sub_le_iff_mem_centeredZonotope_diagonal h.x0_bar_nonneg).mp h.2

/-- Squared Euclidean norm bound `‖w k‖² ≤ ‖w_bar‖²` under `HasBoundedSignals`. -/
theorem HasBoundedSignals.norm_w_sq_le {n_x n_w n_v : Type*} [Fintype n_w]
    {w : ℕ → EuclideanSpace ℝ n_w} {v : ℕ → EuclideanSpace ℝ n_v}
    {x₀ p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (h : HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar) (k : ℕ) :
    ‖w k‖ ^ 2 ≤ ‖w_bar‖ ^ 2 :=
  norm_sq_le_of_abs_le h.w_bar_nonneg (h.1 k).1

/-- Squared Euclidean norm bound `‖v k‖² ≤ ‖v_bar‖²` under `HasBoundedSignals`. -/
theorem HasBoundedSignals.norm_v_sq_le {n_x n_w n_v : Type*} [Fintype n_v]
    {w : ℕ → EuclideanSpace ℝ n_w} {v : ℕ → EuclideanSpace ℝ n_v}
    {x₀ p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (h : HasBoundedSignals w v x₀ p₀ x0_bar w_bar v_bar) (k : ℕ) :
    ‖v k‖ ^ 2 ≤ ‖v_bar‖ ^ 2 :=
  norm_sq_le_of_abs_le h.v_bar_nonneg (h.1 k).2

end PlantAndAssumptions

/-! ### 2. Luenberger-Like Observer Error Dynamics -/

section ObserverDynamics

lemma estimationError_def {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (obs : ObserverDesign n_x n_y)
    (traj : PlantTrajectory sys) (k : ℕ) :
    estimationError sys obs traj k = traj.x k - observerState sys obs traj k := rfl

private lemma ofLp_mulVecEuclidean_eq {p q : Type*} [Fintype q]
    (M : Matrix p q ℝ) (ξ : EuclideanSpace ℝ q) :
    (mulVecEuclidean M ξ).ofLp = M *ᵥ ξ.ofLp :=
  funext (ofLp_mulVecEuclidean M ξ)

/-- Exact estimation error dynamics (`\label{eq19}`):
`e_{k+1} = (A - L C) e_k + (f(x_k) - f(x̂_k)) + D₁ w_k - (L D₂) v_k`. -/
theorem estimationError_succ {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (obs : ObserverDesign n_x n_y)
    (traj : PlantTrajectory sys) (k : ℕ) :
    estimationError sys obs traj (k + 1) =
      mulVecEuclidean (sys.A - obs.L * sys.C) (estimationError sys obs traj k) +
        (sys.f (traj.x k) - sys.f (observerState sys obs traj k)) +
        mulVecEuclidean sys.D₁ (traj.w k) -
        mulVecEuclidean (obs.L * sys.D₂) (traj.v k) := by
  rw [estimationError_def, traj.state_step k, observerState_succ, traj.output_eq k]
  ext i
  simp only [estimationError_def, WithLp.ofLp_sub, WithLp.ofLp_add,
    Pi.sub_apply, Pi.add_apply, ofLp_mulVecEuclidean_eq, Matrix.sub_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  ring

end ObserverDynamics

/-! ### 3. Theorem 1: Observer LMI Feasibility, ISS Stability, and Peak-to-Peak Bound -/

section Theorem1

lemma observerFeasibleLMI_def {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (J_int : NumericalAnalysis.IntervalMatrix n_x n_x)
    (lam a b γ μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ)
    (W : Matrix n_x n_y ℝ) (U : Matrix n_x n_x ℝ) :
    ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U =
      (0 < lam ∧ lam < 1 ∧ 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < μ_w ∧ 0 < μ_v ∧ P.PosDef ∧
        (∀ J : Matrix n_x n_x ℝ, J_int.mem J →
          NegDef (observerLMI1 sys.A sys.C sys.D₁ sys.D₂ lam a b γ P W U J)) ∧
        (observerLMI2 n_w n_v lam γ μ_w μ_v P).PosDef) := rfl

/-- Remark 1 vertex reduction: `ObserverFeasibleLMI` holds iff `observerLMI1 ≺ 0` at every vertex
`intervalVertex J_int v` together with `P ≻ 0`, `observerLMI2 ≻ 0`, and scalar positivity. -/
theorem observerFeasibleLMI_iff_intervalVertex {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x}
    {lam a b γ μ_w μ_v : ℝ} {P : Matrix n_x n_x ℝ}
    {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ} :
    ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U ↔
      0 < lam ∧ lam < 1 ∧ 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < μ_w ∧ 0 < μ_v ∧ P.PosDef ∧
        (∀ v : n_x → n_x → Bool,
          NegDef (observerLMI1 sys.A sys.C sys.D₁ sys.D₂ lam a b γ P W U
            (intervalVertex J_int v))) ∧
        (observerLMI2 n_w n_v lam γ μ_w μ_v P).PosDef := by
  simp only [observerFeasibleLMI_def,
    forall_mem_interval_negDef_observerLMI1_iff_intervalVertex J_int]

/-- Polytopic vertex equivalence on the `2^(n_x^2 - φ)` vertex finset `intervalMatrixVertexFinset`
(`\label{eq39}`, `\label{eq40}`). -/
theorem forall_mem_interval_negDef_observerLMI1_iff_vertexFinset
    {n_x n_y n_w n_v : Type*} [Fintype n_x] [Fintype n_y]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {A : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ}
    {D₁ : Matrix n_x n_w ℝ} {D₂ : Matrix n_y n_v ℝ}
    {lam a b γ : ℝ} {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) :
    (∀ J, J_int.mem J → NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U J)) ↔
      ∀ V ∈ intervalMatrixVertexFinset J_int,
        NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U V) := by
  refine ⟨fun h V hV ↦ h V (mem_of_mem_intervalMatrixVertexFinset hV), fun hV J hJ ↦ ?_⟩
  obtain ⟨τ, hτ, hsum, rfl⟩ :=
    intervalMatrix_mem_iff_exists_convex_combination_vertexFinset.mp hJ
  exact negDef_observerLMI1_finset_sum_smul hτ hsum hV

/-- Remark 1 vertex-finset reduction (`\label{eq39}`, `\label{eq40}`): `ObserverFeasibleLMI` holds
iff `observerLMI1 ≺ 0` at every vertex `V ∈ intervalMatrixVertexFinset J_int` (which has
cardinality `2 ^ (|n_x|^2 - φ)`), together with `P ≻ 0`, `observerLMI2 ≻ 0`, and scalar
positivity. -/
theorem observerFeasibleLMI_iff_vertexFinset {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x}
    {lam a b γ μ_w μ_v : ℝ} {P : Matrix n_x n_x ℝ}
    {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ} :
    ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U ↔
      0 < lam ∧ lam < 1 ∧ 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < μ_w ∧ 0 < μ_v ∧ P.PosDef ∧
        (∀ V ∈ intervalMatrixVertexFinset J_int,
          NegDef (observerLMI1 sys.A sys.C sys.D₁ sys.D₂ lam a b γ P W U V)) ∧
        (observerLMI2 n_w n_v lam γ μ_w μ_v P).PosDef := by
  simp only [observerFeasibleLMI_def,
    forall_mem_interval_negDef_observerLMI1_iff_vertexFinset J_int]

/-- `ObserverFeasibleLMI` implies `P.PosDef`. -/
theorem ObserverFeasibleLMI.posDef_P {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x}
    {lam a b γ μ_w μ_v : ℝ} {P : Matrix n_x n_x ℝ}
    {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U) : P.PosDef :=
  hFeas.2.2.2.2.2.2.2.1

/-- From `P.PosDef` and `L = P⁻¹ * W`, recover `W = P * L`. -/
theorem mul_gain_eq_of_posDef {n_x n_y : Type*} [Fintype n_x] [DecidableEq n_x]
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {L : Matrix n_x n_y ℝ}
    (hP : P.PosDef) (hL : L = P⁻¹ * W) : W = P * L := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [hL, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet, Matrix.one_mul]

/-- Intermediate `5 × 5` block matrix (`\label{eq28}`) obtained by applying Lemma 1
(`deOliveiraBlock`) to `observerLMI1`. -/
def observerLMI28 {n_x n_y n_w n_v : Type*} [Fintype n_x] [Fintype n_y]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (A : Matrix n_x n_x ℝ) (C : Matrix n_y n_x ℝ) (D₁ : Matrix n_x n_w ℝ)
    (D₂ : Matrix n_y n_v ℝ) (lam a b γ : ℝ) (P : Matrix n_x n_x ℝ) (W : Matrix n_x n_y ℝ)
    (J : Matrix n_x n_x ℝ) :
    Matrix (((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ⊕ n_x)
      (((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ⊕ n_x) ℝ :=
  let B₅ : Matrix n_x ((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ℝ :=
    Matrix.fromCols (Matrix.fromCols (P * A - W * C) P) (Matrix.fromCols (P * D₁) (-(W * D₂)))
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.fromBlocks (lam • P - P + a • (J + Jᵀ) + b • (Jᵀ * J)) (-(a • 1)) (-(a • 1))
        (-(b • 1)))
      0 0 (Matrix.fromBlocks (-(γ • 1)) 0 0 (-(γ • 1))))
    B₅ᵀ B₅ (-P)

lemma observerLMI28_def {n_x n_y n_w n_v : Type*} [Fintype n_x] [Fintype n_y]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (A : Matrix n_x n_x ℝ) (C : Matrix n_y n_x ℝ) (D₁ : Matrix n_x n_w ℝ)
    (D₂ : Matrix n_y n_v ℝ) (lam a b γ : ℝ) (P : Matrix n_x n_x ℝ) (W : Matrix n_x n_y ℝ)
    (J : Matrix n_x n_x ℝ) :
    observerLMI28 A C D₁ D₂ lam a b γ P W J =
      let B₅ : Matrix n_x ((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ℝ :=
        Matrix.fromCols (Matrix.fromCols (P * A - W * C) P) (Matrix.fromCols (P * D₁) (-(W * D₂)))
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.fromBlocks (lam • P - P + a • (J + Jᵀ) + b • (Jᵀ * J)) (-(a • 1)) (-(a • 1))
            (-(b • 1)))
          0 0 (Matrix.fromBlocks (-(γ • 1)) 0 0 (-(γ • 1))))
        B₅ᵀ B₅ (-P) := rfl

/-- Schur-complement `4 × 4` block matrix `Ψ + Ξ` (`\label{eq29}`). -/
def observerLMI29 {n_x n_y n_w n_v : Type*} [Fintype n_x] [Fintype n_y]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (A : Matrix n_x n_x ℝ) (C : Matrix n_y n_x ℝ) (D₁ : Matrix n_x n_w ℝ)
    (D₂ : Matrix n_y n_v ℝ) (lam a b γ : ℝ) (P : Matrix n_x n_x ℝ) (L : Matrix n_x n_y ℝ)
    (J : Matrix n_x n_x ℝ) :
    Matrix ((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ℝ :=
  let Φ₅ : Matrix n_x ((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ℝ :=
    Matrix.fromCols (Matrix.fromCols (A - L * C) 1) (Matrix.fromCols D₁ (-(L * D₂)))
  Matrix.fromBlocks
    (Matrix.fromBlocks (lam • P - P + a • (J + Jᵀ) + b • (Jᵀ * J)) (-(a • 1)) (-(a • 1))
      (-(b • 1)))
    0 0 (Matrix.fromBlocks (-(γ • 1)) 0 0 (-(γ • 1))) + Φ₅ᵀ * P * Φ₅

lemma observerLMI29_def {n_x n_y n_w n_v : Type*} [Fintype n_x] [Fintype n_y]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (A : Matrix n_x n_x ℝ) (C : Matrix n_y n_x ℝ) (D₁ : Matrix n_x n_w ℝ)
    (D₂ : Matrix n_y n_v ℝ) (lam a b γ : ℝ) (P : Matrix n_x n_x ℝ) (L : Matrix n_x n_y ℝ)
    (J : Matrix n_x n_x ℝ) :
    observerLMI29 A C D₁ D₂ lam a b γ P L J =
      let Φ₅ : Matrix n_x ((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ℝ :=
        Matrix.fromCols (Matrix.fromCols (A - L * C) 1) (Matrix.fromCols D₁ (-(L * D₂)))
      Matrix.fromBlocks
        (Matrix.fromBlocks (lam • P - P + a • (J + Jᵀ) + b • (Jᵀ * J)) (-(a • 1)) (-(a • 1))
          (-(b • 1)))
        0 0 (Matrix.fromBlocks (-(γ • 1)) 0 0 (-(γ • 1))) + Φ₅ᵀ * P * Φ₅ := rfl

/-- Applying Lemma 1 (`deOliveiraBlock`) to `observerLMI1` yields `observerLMI28 ≺ 0`
(`\label{eq28}`). -/
theorem negDef_observerLMI28_of_negDef_observerLMI1 {n_x n_y n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Finite n_w] [Finite n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {A : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ}
    {D₁ : Matrix n_x n_w ℝ} {D₂ : Matrix n_y n_v ℝ}
    {lam a b γ : ℝ} {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U J : Matrix n_x n_x ℝ}
    (h : NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U J)) :
    NegDef (observerLMI28 A C D₁ D₂ lam a b γ P W J) := by
  let α := (n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)
  let B₅ : Matrix n_x α ℝ :=
    Matrix.fromCols (Matrix.fromCols (P * A - W * C) P) (Matrix.fromCols (P * D₁) (-(W * D₂)))
  let A₄₀ : Matrix α α ℝ :=
    Matrix.fromBlocks
      (Matrix.fromBlocks (lam • P - P + a • (J + Jᵀ)) (-(a • 1)) (-(a • 1)) (-(b • 1)))
      0 0 (Matrix.fromBlocks (-(γ • 1)) 0 0 (-(γ • 1)))
  let N₅ : Matrix (α ⊕ n_x) (α ⊕ n_x) ℝ := Matrix.fromBlocks A₄₀ B₅ᵀ B₅ (-P)
  let Q : Matrix n_x (α ⊕ n_x) ℝ := Matrix.fromCols (Matrix.fromCols (Matrix.fromCols J 0) 0) 0
  let e : (α ⊕ n_x) ⊕ n_x ≃ α ⊕ (n_x ⊕ n_x) := Equiv.sumAssoc α n_x n_x
  have hQ_apply : ∀ (k : n_x) (y : α ⊕ n_x), Q k y = match y with
      | Sum.inl (Sum.inl (Sum.inl j)) => J k j
      | _ => 0 := by
    intro k y
    rcases y with (((j | j) | (j | j)) | j) <;> simp [Q]
  have hsub : NegDef ((observerLMI1 A C D₁ D₂ lam a b γ P W U J).submatrix e e) := by
    rw [negDef_iff, show -(observerLMI1 A C D₁ D₂ lam a b γ P W U J).submatrix e e =
      (-(observerLMI1 A C D₁ D₂ lam a b γ P W U J)).submatrix e e from rfl]
    exact (posDef_submatrix_equiv e).mpr h
  have hde_eq : deOliveiraBlock (b • (1 : Matrix n_x n_x ℝ)) (-N₅) Q U =
      (observerLMI1 A C D₁ D₂ lam a b γ P W U J).submatrix e e := by
    ext x y
    rcases x with (x | i) <;> rcases y with (y | j)
    · rcases x with (x | x) <;> rcases y with (y | y)
      · simp [deOliveiraBlock_def, N₅, A₄₀, B₅, observerLMI1_def, e]
      · rcases x with (x | x) <;>
          simp [deOliveiraBlock_def, N₅, B₅, observerLMI1_def, e]
      · rcases y with (y | y) <;>
          simp [deOliveiraBlock_def, N₅, B₅, observerLMI1_def, e]
      · simp [deOliveiraBlock_def, N₅, observerLMI1_def, e]
    · rcases x with ((((i | i) | (i | i)) | i)) <;>
        simp [deOliveiraBlock_def, observerLMI1_def, e, Matrix.mul_apply, hQ_apply, mul_comm]
    · rcases y with ((((j | j) | (j | j)) | j)) <;>
        simp [deOliveiraBlock_def, observerLMI1_def, e, Matrix.mul_apply, hQ_apply]
    · simp [deOliveiraBlock_def, observerLMI1_def, e]
  have hde : NegDef (deOliveiraBlock (b • (1 : Matrix n_x n_x ℝ)) (-N₅) Q U) := by
    rwa [hde_eq]
  have hquad := negDef_quad_sub_of_negDef_deOliveiraBlock hde
  have hmulQ : Qᵀ * (b • (1 : Matrix n_x n_x ℝ)) * Q =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.fromBlocks (b • (Jᵀ * J)) 0 0 0) 0 0 0) 0 0 0 := by
    rw [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    ext x y
    rcases x with (((i | i) | (i | i)) | i) <;> rcases y with (((j | j) | (j | j)) | j) <;>
      simp [Matrix.mul_apply, hQ_apply]
  have heq28 : Qᵀ * (b • (1 : Matrix n_x n_x ℝ)) * Q - (-N₅) =
      observerLMI28 A C D₁ D₂ lam a b γ P W J := by
    rw [sub_neg_eq_add, hmulQ, observerLMI28_def]
    ext x y
    rcases x with (((i | i) | (i | i)) | i) <;> rcases y with (((j | j) | (j | j)) | j) <;>
      simp [N₅, A₄₀, B₅, add_comm, add_left_comm, add_assoc]
  rwa [heq28] at hquad

/-- Schur complement equivalence between `observerLMI28` (`\label{eq28}`) and `observerLMI29`
(`\label{eq29}`) when `P.PosDef` and `W = P * L`. -/
theorem negDef_observerLMI28_iff_negDef_observerLMI29 {n_x n_y n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Finite n_w] [Finite n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {A : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ}
    {D₁ : Matrix n_x n_w ℝ} {D₂ : Matrix n_y n_v ℝ}
    {lam a b γ : ℝ} {P : Matrix n_x n_x ℝ} {W L : Matrix n_x n_y ℝ} {J : Matrix n_x n_x ℝ}
    (hP : P.PosDef) (hW : W = P * L) :
    NegDef (observerLMI28 A C D₁ D₂ lam a b γ P W J) ↔
      NegDef (observerLMI29 A C D₁ D₂ lam a b γ P L J) := by
  let α := (n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)
  let B₅ : Matrix n_x α ℝ :=
    Matrix.fromCols (Matrix.fromCols (P * A - W * C) P) (Matrix.fromCols (P * D₁) (-(W * D₂)))
  let Φ₅ : Matrix n_x α ℝ :=
    Matrix.fromCols (Matrix.fromCols (A - L * C) 1) (Matrix.fromCols D₁ (-(L * D₂)))
  let A₄ : Matrix α α ℝ :=
    Matrix.fromBlocks
      (Matrix.fromBlocks (lam • P - P + a • (J + Jᵀ) + b • (Jᵀ * J)) (-(a • 1)) (-(a • 1))
        (-(b • 1)))
      0 0 (Matrix.fromBlocks (-(γ • 1)) 0 0 (-(γ • 1)))
  have h28 : observerLMI28 A C D₁ D₂ lam a b γ P W J = Matrix.fromBlocks A₄ B₅ᵀ (B₅ᵀ)ᵀ (-P) := by
    rw [observerLMI28_def, Matrix.transpose_transpose]
  have h1 : P * A - W * C = P * (A - L * C) := by
    rw [hW, Matrix.mul_sub, Matrix.mul_assoc]
  have h2 : P = P * (1 : Matrix n_x n_x ℝ) := (Matrix.mul_one P).symm
  have h3 : -(W * D₂) = P * (-(L * D₂)) := by
    rw [hW, Matrix.mul_neg, Matrix.mul_assoc]
  have hB₅ : B₅ = P * Φ₅ := by
    ext i ((j | j) | (j | j))
    · rw [Matrix.mul_apply]
      have h1ij : (P * A - W * C) i j = (P * (A - L * C)) i j := congr_fun (congr_fun h1 i) j
      simpa [B₅, Φ₅, Matrix.mul_apply] using h1ij
    · rw [Matrix.mul_apply]
      have h2ij : P i j = (P * (1 : Matrix n_x n_x ℝ)) i j := congr_fun (congr_fun h2 i) j
      simpa [B₅, Φ₅, Matrix.mul_apply] using h2ij
    · simp [B₅, Φ₅, Matrix.mul_apply]
    · rw [Matrix.mul_apply]
      have h3ij : (-(W * D₂)) i j = (P * (-(L * D₂))) i j := congr_fun (congr_fun h3 i) j
      simpa [B₅, Φ₅, Matrix.mul_apply] using h3ij
  have hPsym : Pᵀ = P := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPinv : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  have hschur : B₅ᵀ * P⁻¹ * (B₅ᵀ)ᵀ = Φ₅ᵀ * P * Φ₅ := by
    rw [Matrix.transpose_transpose, hB₅, Matrix.transpose_mul, hPsym]
    calc
      Φ₅ᵀ * P * P⁻¹ * (P * Φ₅) = Φ₅ᵀ * P * (P⁻¹ * P) * Φ₅ := by simp only [Matrix.mul_assoc]
      _ = Φ₅ᵀ * P * Φ₅ := by rw [hPinv, Matrix.mul_one]
  rw [h28, negDef_fromBlocks₂₂_iff hP, hschur, observerLMI29_def]

lemma lyapunovVal_def {n_x : Type*} [Fintype n_x] (P : Matrix n_x n_x ℝ)
    (e : EuclideanSpace ℝ n_x) : lyapunovVal P e = e.ofLp ⬝ᵥ (P *ᵥ e.ofLp) := rfl

/-- Nonnegativity of `lyapunovVal P e` for `P.PosDef`. -/
theorem lyapunovVal_nonneg {n_x : Type*} [Fintype n_x] {P : Matrix n_x n_x ℝ}
    (hP : P.PosDef) (e : EuclideanSpace ℝ n_x) : 0 ≤ lyapunovVal P e := by
  simpa only [lyapunovVal_def, star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg e.ofLp

/-- Strict positivity of `lyapunovVal P e` for `P.PosDef` and `e ≠ 0`. -/
theorem lyapunovVal_pos {n_x : Type*} [Fintype n_x] {P : Matrix n_x n_x ℝ}
    (hP : P.PosDef) {e : EuclideanSpace ℝ n_x} (he : e ≠ 0) : 0 < lyapunovVal P e := by
  have he' : e.ofLp ≠ 0 := fun h0 ↦ he (WithLp.ofLp_injective _ h0)
  simpa only [lyapunovVal_def, star_trivial] using hP.dotProduct_mulVec_pos he'

/-- For any `P.PosDef`, `lyapunovVal P e` satisfies uniform quadratic bounds
`c₁ * ‖e‖ ^ 2 ≤ lyapunovVal P e ≤ c₂ * ‖e‖ ^ 2` with `0 < c₁ ≤ c₂`. -/
theorem exists_quad_bounds_of_posDef {n_x : Type*} [Fintype n_x]
    {P : Matrix n_x n_x ℝ} (hP : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ e : EuclideanSpace ℝ n_x,
        c₁ * ‖e‖ ^ 2 ≤ lyapunovVal P e ∧ lyapunovVal P e ≤ c₂ * ‖e‖ ^ 2 := by
  classical
  by_cases hne : IsEmpty n_x
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun e ↦ ?_⟩
    have he0 : e = 0 := by ext i; exact isEmptyElim i
    simp [he0, lyapunovVal_def]
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hne
    let S : Set (EuclideanSpace ℝ n_x) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ 1, by simp [S]⟩
    have hV_cont : Continuous (fun e : EuclideanSpace ℝ n_x ↦ lyapunovVal P e) := by
      simp only [lyapunovVal_def, dotProduct, Matrix.mulVec]
      fun_prop
    obtain ⟨u_min, hu_min, hmin⟩ := hS_comp.exists_isMinOn hS_ne hV_cont.continuousOn
    obtain ⟨u_max, hu_max, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hV_cont.continuousOn
    have humin_ne : u_min ≠ 0 := by
      intro h0
      have hmem : (0 : EuclideanSpace ℝ n_x) ∈ S := h0 ▸ hu_min
      simp [S] at hmem
    refine ⟨lyapunovVal P u_min, lyapunovVal P u_max, lyapunovVal_pos hP humin_ne,
      hmax hu_min, fun e ↦ ?_⟩
    by_cases he : e = 0
    · simp [he, lyapunovVal_def]
    · have hr : 0 < ‖e‖ := norm_pos_iff.mpr he
      let u : EuclideanSpace ℝ n_x := ‖e‖⁻¹ • e
      have hu : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hr.ne']
      have hhom : lyapunovVal P e = ‖e‖ ^ 2 * lyapunovVal P u := by
        have heu : e = ‖e‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
        conv_lhs => rw [heu]
        simp only [lyapunovVal_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul]
        ring
      rw [hhom]
      exact ⟨(mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hmin hu) (sq_nonneg _)),
        (mul_le_mul_of_nonneg_left (hmax hu) (sq_nonneg _)).trans_eq (mul_comm _ _)⟩

/-- One-step ISS Lyapunov inequality `V_{k+1} ≤ (1 - λ) V_k + γ (‖w_k‖² + ‖v_k‖²)`
(`\label{eq33}`). -/
theorem lyapunovVal_succ_le {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v} {obs : ObserverDesign n_x n_y}
    {traj : PlantTrajectory sys} {X : Set (EuclideanSpace ℝ n_x)}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {lam a b γ μ_w μ_v : ℝ}
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    (hX : Convex ℝ X) (hJac : HasBoundedJacobianOn sys.f X J_int)
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U)
    (hL : obs.L = P⁻¹ * W) {k : ℕ}
    (hxk : traj.x k ∈ X) (hxhk : observerState sys obs traj k ∈ X) :
    lyapunovVal P (estimationError sys obs traj (k + 1)) ≤
      (1 - lam) * lyapunovVal P (estimationError sys obs traj k) +
        γ * ‖traj.w k‖ ^ 2 + γ * ‖traj.v k‖ ^ 2 := by
  obtain ⟨J, hJ_mem, _, hsec, hquad, _⟩ :=
    exists_matrix_mem_interval_ofLp_sub_eq_mulVec hX hJac.1 hJac.2 hxk hxhk
  have hW : W = P * obs.L := mul_gain_eq_of_posDef hFeas.posDef_P hL
  have hstep := observerLMI1_lyapunov_step_le hFeas.2.2.1.le hFeas.2.2.2.1.le hW
    (hFeas.2.2.2.2.2.2.2.2.1 J hJ_mem) (traj.w k).ofLp (traj.v k).ofLp hsec hquad
  have herr_eq : (estimationError sys obs traj (k + 1)).ofLp =
      (sys.A - obs.L * sys.C) *ᵥ (estimationError sys obs traj k).ofLp +
        (sys.f (traj.x k) - sys.f (observerState sys obs traj k)).ofLp +
        sys.D₁ *ᵥ (traj.w k).ofLp - (obs.L * sys.D₂) *ᵥ (traj.v k).ofLp := by
    rw [estimationError_succ]; rfl
  have hw_sq : (traj.w k).ofLp ⬝ᵥ (traj.w k).ofLp = ‖traj.w k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hv_sq : (traj.v k).ofLp ⬝ᵥ (traj.v k).ofLp = ‖traj.v k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hstep' : ((sys.A - obs.L * sys.C) *ᵥ (estimationError sys obs traj k).ofLp +
        (sys.f (traj.x k) - sys.f (observerState sys obs traj k)).ofLp +
        sys.D₁ *ᵥ (traj.w k).ofLp - (obs.L * sys.D₂) *ᵥ (traj.v k).ofLp) ⬝ᵥ
      (P *ᵥ ((sys.A - obs.L * sys.C) *ᵥ (estimationError sys obs traj k).ofLp +
        (sys.f (traj.x k) - sys.f (observerState sys obs traj k)).ofLp +
        sys.D₁ *ᵥ (traj.w k).ofLp - (obs.L * sys.D₂) *ᵥ (traj.v k).ofLp)) ≤
      (1 - lam) * ((estimationError sys obs traj k).ofLp ⬝ᵥ
        (P *ᵥ (estimationError sys obs traj k).ofLp)) +
        γ * ((traj.w k).ofLp ⬝ᵥ (traj.w k).ofLp) + γ * ((traj.v k).ofLp ⬝ᵥ (traj.v k).ofLp) := hstep
  simpa only [lyapunovVal_def, herr_eq, hw_sq, hv_sq] using hstep'

/-- Strict disturbance-free Lyapunov decrease `V_{k+1} - V_k < -λ V_k` when `w_k = 0`, `v_k = 0`,
and `e_k ≠ 0` (global asymptotic stability in the noise-free case). -/
theorem lyapunovVal_succ_lt_of_zero_noise {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v} {obs : ObserverDesign n_x n_y}
    {traj : PlantTrajectory sys} {X : Set (EuclideanSpace ℝ n_x)}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {lam a b γ μ_w μ_v : ℝ}
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    (hX : Convex ℝ X) (hJac : HasBoundedJacobianOn sys.f X J_int)
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U)
    (hL : obs.L = P⁻¹ * W) {k : ℕ}
    (hxk : traj.x k ∈ X) (hxhk : observerState sys obs traj k ∈ X)
    (he : estimationError sys obs traj k ≠ 0) (hw : traj.w k = 0) (hv : traj.v k = 0) :
    lyapunovVal P (estimationError sys obs traj (k + 1)) -
      lyapunovVal P (estimationError sys obs traj k) <
        -lam * lyapunovVal P (estimationError sys obs traj k) := by
  obtain ⟨J, hJ_mem, _, hsec, hquad, _⟩ :=
    exists_matrix_mem_interval_ofLp_sub_eq_mulVec hX hJac.1 hJac.2 hxk hxhk
  have hW : W = P * obs.L := mul_gain_eq_of_posDef hFeas.posDef_P hL
  have he' : (estimationError sys obs traj k).ofLp ≠ 0 :=
    fun h0 ↦ he (WithLp.ofLp_injective _ h0)
  have hstep := observerLMI1_lyapunov_step_lt_of_zero_noise hFeas.2.2.1.le hFeas.2.2.2.1.le hW
    (hFeas.2.2.2.2.2.2.2.2.1 J hJ_mem) he' hsec hquad
  have herr_eq : (estimationError sys obs traj (k + 1)).ofLp =
      (sys.A - obs.L * sys.C) *ᵥ (estimationError sys obs traj k).ofLp +
        (sys.f (traj.x k) - sys.f (observerState sys obs traj k)).ofLp := by
    rw [estimationError_succ, hw, hv]; ext i; simp
  have hstep' : ((sys.A - obs.L * sys.C) *ᵥ (estimationError sys obs traj k).ofLp +
        (sys.f (traj.x k) - sys.f (observerState sys obs traj k)).ofLp) ⬝ᵥ
      (P *ᵥ ((sys.A - obs.L * sys.C) *ᵥ (estimationError sys obs traj k).ofLp +
        (sys.f (traj.x k) - sys.f (observerState sys obs traj k)).ofLp)) -
      (estimationError sys obs traj k).ofLp ⬝ᵥ
        (P *ᵥ (estimationError sys obs traj k).ofLp) <
      -lam * ((estimationError sys obs traj k).ofLp ⬝ᵥ
        (P *ᵥ (estimationError sys obs traj k).ofLp)) := hstep
  simpa only [lyapunovVal_def, herr_eq] using hstep'

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, r ^ i ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hsum : (∑ i ∈ Finset.range k, r ^ i) * (1 - r) = 1 - r ^ k := geom_sum_mul_neg r k
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  rw [le_div_iff₀ hpos]; linarith

/-- Geometric series upper bound `V_k ≤ (1 - λ)^k V₀ + (γ / λ) (‖w_bar‖² + ‖v_bar‖²)`
(`\label{eq35}`). -/
theorem lyapunovVal_le_geom {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v} {obs : ObserverDesign n_x n_y}
    {traj : PlantTrajectory sys} {X : Set (EuclideanSpace ℝ n_x)}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {lam a b γ μ_w μ_v : ℝ}
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    {p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (hX : Convex ℝ X) (hJac : HasBoundedJacobianOn sys.f X J_int)
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U)
    (hL : obs.L = P⁻¹ * W) (k : ℕ)
    (h_in_X : ∀ m < k, traj.x m ∈ X ∧ observerState sys obs traj m ∈ X) :
    lyapunovVal P (estimationError sys obs traj k) ≤
      (1 - lam) ^ k * lyapunovVal P (estimationError sys obs traj 0) +
        (γ / lam) * (‖w_bar‖ ^ 2 + ‖v_bar‖ ^ 2) := by
  let r : ℝ := 1 - lam
  let c : ℝ := γ * (‖w_bar‖ ^ 2 + ‖v_bar‖ ^ 2)
  have hr0 : 0 ≤ r := sub_nonneg.mpr hFeas.2.1.le
  have hr1 : r < 1 := sub_lt_self 1 hFeas.1
  have hc0 : 0 ≤ c := mul_nonneg hFeas.2.2.2.2.1.le (by positivity)
  have hrec : ∀ m ≤ k, lyapunovVal P (estimationError sys obs traj m) ≤
      r ^ m * lyapunovVal P (estimationError sys obs traj 0) +
        c * ∑ i ∈ Finset.range m, r ^ i := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hxm, hxhm⟩ := h_in_X m (Nat.lt_of_succ_le hm)
      have hstep := lyapunovVal_succ_le hX hJac hFeas hL hxm hxhm
      have hwv : γ * ‖traj.w m‖ ^ 2 + γ * ‖traj.v m‖ ^ 2 ≤ c := by
        dsimp [c]
        have h1 := mul_le_mul_of_nonneg_left (hSig.norm_w_sq_le m) hFeas.2.2.2.2.1.le
        have h2 := mul_le_mul_of_nonneg_left (hSig.norm_v_sq_le m) hFeas.2.2.2.2.1.le
        linarith
      have hih := ih (Nat.le_of_succ_le hm)
      calc
        lyapunovVal P (estimationError sys obs traj (m + 1))
          ≤ r * lyapunovVal P (estimationError sys obs traj m) + c := by linarith
        _ ≤ r * (r ^ m * lyapunovVal P (estimationError sys obs traj 0) +
              c * ∑ i ∈ Finset.range m, r ^ i) + c :=
            add_le_add_left (mul_le_mul_of_nonneg_left hih hr0) c
        _ = r ^ (m + 1) * lyapunovVal P (estimationError sys obs traj 0) +
              c * ∑ i ∈ Finset.range (m + 1), r ^ i := by
            rw [Finset.sum_range_succ']; simp_rw [pow_succ']; rw [← Finset.mul_sum]; ring
  have hgeom := geom_sum_le_inv hr0 hr1 k
  have h1r : 1 - r = lam := by dsimp [r]; ring
  rw [h1r] at hgeom
  have hbound := hrec k le_rfl
  have hmul : c * ∑ i ∈ Finset.range k, r ^ i ≤ (γ / lam) * (‖w_bar‖ ^ 2 + ‖v_bar‖ ^ 2) := by
    calc
      c * ∑ i ∈ Finset.range k, r ^ i ≤ c * (1 / lam) :=
        mul_le_mul_of_nonneg_left hgeom hc0
      _ = (γ / lam) * (‖w_bar‖ ^ 2 + ‖v_bar‖ ^ 2) := by dsimp [c]; ring
  linarith

/-- **Theorem 1** (`\label{eq23}`): Peak-to-peak `ℓ²` estimation error performance bound
`‖e_k‖₂ ≤ √(μ (λ (1 - λ)^k V₀ + μ_w ‖w_bar‖₂² + μ_v ‖v_bar‖₂²))` with `μ = μ_w + μ_v`. -/
theorem theorem1_peak_to_peak_bound {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v} {obs : ObserverDesign n_x n_y}
    {traj : PlantTrajectory sys} {X : Set (EuclideanSpace ℝ n_x)}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {lam a b γ μ_w μ_v : ℝ}
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    {p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (hX : Convex ℝ X) (hJac : HasBoundedJacobianOn sys.f X J_int)
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U)
    (hL : obs.L = P⁻¹ * W) (k : ℕ)
    (h_in_X : ∀ m < k, traj.x m ∈ X ∧ observerState sys obs traj m ∈ X) :
    ‖estimationError sys obs traj k‖ ≤
      Real.sqrt ((μ_w + μ_v) * (lam * (1 - lam) ^ k *
        lyapunovVal P (estimationError sys obs traj 0) +
        μ_w * ‖w_bar‖ ^ 2 + μ_v * ‖v_bar‖ ^ 2)) := by
  have hlam : 0 < lam := hFeas.1
  have hμw : 0 < μ_w := hFeas.2.2.2.2.2.1
  have hμv : 0 < μ_v := hFeas.2.2.2.2.2.2.1
  have hμ : 0 < μ_w + μ_v := add_pos hμw hμv
  have hLMI2 := hFeas.2.2.2.2.2.2.2.2.2
  have hstep2 := observerLMI2_norm_sq_le hμ hLMI2
    (estimationError sys obs traj k).ofLp w_bar.ofLp v_bar.ofLp
  have he_sq : (estimationError sys obs traj k).ofLp ⬝ᵥ (estimationError sys obs traj k).ofLp =
      ‖estimationError sys obs traj k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hw_sq : w_bar.ofLp ⬝ᵥ w_bar.ofLp = ‖w_bar‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hv_sq : v_bar.ofLp ⬝ᵥ v_bar.ofLp = ‖v_bar‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [he_sq, hw_sq, hv_sq, ← lyapunovVal_def] at hstep2
  have hVk := lyapunovVal_le_geom hX hJac hSig hFeas hL k h_in_X
  have hlamVk : lam * lyapunovVal P (estimationError sys obs traj k) ≤
      lam * (1 - lam) ^ k * lyapunovVal P (estimationError sys obs traj 0) +
        γ * (‖w_bar‖ ^ 2 + ‖v_bar‖ ^ 2) := by
    calc
      lam * lyapunovVal P (estimationError sys obs traj k)
        ≤ lam * ((1 - lam) ^ k * lyapunovVal P (estimationError sys obs traj 0) +
            (γ / lam) * (‖w_bar‖ ^ 2 + ‖v_bar‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hVk hlam.le
      _ = lam * (1 - lam) ^ k * lyapunovVal P (estimationError sys obs traj 0) +
            γ * (‖w_bar‖ ^ 2 + ‖v_bar‖ ^ 2) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hlam.ne']
  have hinner : lam * lyapunovVal P (estimationError sys obs traj k) +
      (μ_w - γ) * ‖w_bar‖ ^ 2 + (μ_v - γ) * ‖v_bar‖ ^ 2 ≤
      lam * (1 - lam) ^ k * lyapunovVal P (estimationError sys obs traj 0) +
        μ_w * ‖w_bar‖ ^ 2 + μ_v * ‖v_bar‖ ^ 2 := by linarith
  have hsq : ‖estimationError sys obs traj k‖ ^ 2 ≤
      (μ_w + μ_v) * (lam * (1 - lam) ^ k *
        lyapunovVal P (estimationError sys obs traj 0) +
        μ_w * ‖w_bar‖ ^ 2 + μ_v * ‖v_bar‖ ^ 2) :=
    hstep2.trans (mul_le_mul_of_nonneg_left hinner hμ.le)
  exact Real.le_sqrt_of_sq_le hsq

/-- Finite-horizon prefix disturbance supremum `sup_{τ < k} ‖w τ‖` on `[0, k - 1]`
(equal to `0` at `k = 0`). -/
noncomputable def disturbanceSup {W : Type*} [SeminormedAddCommGroup W]
    (w : ℕ → W) (k : ℕ) : ℝ :=
  (((Finset.range k).sup (fun τ ↦ ‖w τ‖₊) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `disturbanceSup`. -/
lemma disturbanceSup_def {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) (k : ℕ) :
    disturbanceSup w k = (((Finset.range k).sup (fun τ ↦ ‖w τ‖₊) : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `disturbanceSup`. -/
lemma disturbanceSup_nonneg {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) (k : ℕ) :
    0 ≤ disturbanceSup w k :=
  NNReal.coe_nonneg _

/-- Every disturbance sample `w τ` with `τ < k` has norm bounded by `disturbanceSup w k`. -/
theorem norm_le_disturbanceSup {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W)
    {τ k : ℕ} (hτ : τ < k) : ‖w τ‖ ≤ disturbanceSup w k := by
  have hle : ‖w τ‖₊ ≤ (Finset.range k).sup (fun t ↦ ‖w t‖₊) :=
    Finset.le_sup (f := fun t ↦ ‖w t‖₊) (Finset.mem_range.mpr hτ)
  exact_mod_cast hle

/-- Upper-bound characterization of `disturbanceSup w k`. -/
theorem disturbanceSup_le {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W)
    {k : ℕ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ τ < k, ‖w τ‖ ≤ M) :
    disturbanceSup w k ≤ M := by
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  have hsup : (Finset.range k).sup (fun t ↦ ‖w t‖₊) ≤ Mnn :=
    Finset.sup_le fun τ hτ ↦ by exact_mod_cast hw τ (Finset.mem_range.mp hτ)
  exact_mod_cast hsup

/-- **Theorem 1 (Input-to-state stability)** (`ifacconf.tex:270`, `\label{eq33}`): under
`ObserverFeasibleLMI`, the estimation error dynamics (`\label{eq19}`) satisfies an ISS bound with
exponentially decaying class-$\mathcal{KL}$ transient `β` and linear class-$\mathcal{K}$ gain
`γ_iss` in `disturbanceSup` of the joint disturbance `(w_i, v_i)`. -/
theorem theorem1_input_to_state_stable {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v}
    {X : Set (EuclideanSpace ℝ n_x)}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {lam a b γ μ_w μ_v : ℝ}
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    (hX : Convex ℝ X) (hJac : HasBoundedJacobianOn sys.f X J_int)
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U) :
    ∃ (β : ℝ → ℝ → ℝ) (γ_iss : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassK γ_iss ∧
      ∀ (obs : ObserverDesign n_x n_y) (traj : PlantTrajectory sys) (k : ℕ),
        obs.L = P⁻¹ * W →
        (∀ m < k, traj.x m ∈ X ∧ observerState sys obs traj m ∈ X) →
        ‖estimationError sys obs traj k‖ ≤
          β ‖estimationError sys obs traj 0‖ k +
            γ_iss (disturbanceSup
              (fun i ↦ WithLp.toLp 2 (Sum.elim (traj.w i).ofLp (traj.v i).ofLp)) k) := by
  have hlam : 0 < lam := hFeas.1
  have hlam1 : lam < 1 := hFeas.2.1
  have hγ : 0 < γ := hFeas.2.2.2.2.1
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hquad⟩ := exists_quad_bounds_of_posDef hFeas.posDef_P
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let C_β : ℝ := Real.sqrt (c₂ / c₁)
  let c_β : ℝ := lam / 2
  let C_γ : ℝ := Real.sqrt (γ / (c₁ * lam))
  have hC_β : 0 < C_β := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  have hc_β : 0 < c_β := half_pos hlam
  have hC_γ : 0 < C_γ := Real.sqrt_pos.mpr (div_pos hγ (mul_pos hc₁ hlam))
  refine ⟨fun r t ↦ C_β * r * Real.exp (-c_β * t), fun s ↦ C_γ * s,
    ODE.isClassKL_mul_exp hC_β hc_β, ODE.isClassK_mul_left hC_γ,
    fun obs traj k hL h_in_X ↦ ?_⟩
  let wJoint : ℕ → EuclideanSpace ℝ (n_w ⊕ n_v) :=
    fun i ↦ WithLp.toLp 2 (Sum.elim (traj.w i).ofLp (traj.v i).ofLp)
  let D : ℝ := disturbanceSup wJoint k
  have hD_nn : 0 ≤ D := disturbanceSup_nonneg wJoint k
  have hwJoint_sq : ∀ i : ℕ, ‖wJoint i‖ ^ 2 = ‖traj.w i‖ ^ 2 + ‖traj.v i‖ ^ 2 := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, star_trivial]
    simp [wJoint, sumElim_dotProduct_sumElim]
  let r : ℝ := 1 - lam
  have hr0 : 0 ≤ r := sub_nonneg.mpr hlam1.le
  have hr1 : r < 1 := sub_lt_self 1 hlam
  let c_step : ℝ := γ * D ^ 2
  have hc_step : 0 ≤ c_step := mul_nonneg hγ.le (sq_nonneg D)
  have hrec : ∀ m ≤ k, lyapunovVal P (estimationError sys obs traj m) ≤
      r ^ m * lyapunovVal P (estimationError sys obs traj 0) +
        c_step * ∑ i ∈ Finset.range m, r ^ i := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hxm, hxhm⟩ := h_in_X m (Nat.lt_of_succ_le hm)
      have hstep := lyapunovVal_succ_le hX hJac hFeas hL hxm hxhm
      have hw_le : ‖wJoint m‖ ≤ D := norm_le_disturbanceSup wJoint (Nat.lt_of_succ_le hm)
      have hw_sq : ‖traj.w m‖ ^ 2 + ‖traj.v m‖ ^ 2 ≤ D ^ 2 := by
        rw [← hwJoint_sq m]
        exact pow_le_pow_left₀ (norm_nonneg _) hw_le 2
      have hwv : γ * ‖traj.w m‖ ^ 2 + γ * ‖traj.v m‖ ^ 2 ≤ c_step := by
        dsimp [c_step]
        calc
          γ * ‖traj.w m‖ ^ 2 + γ * ‖traj.v m‖ ^ 2 = γ * (‖traj.w m‖ ^ 2 + ‖traj.v m‖ ^ 2) := by
            ring
          _ ≤ γ * D ^ 2 := mul_le_mul_of_nonneg_left hw_sq hγ.le
      have hih := ih (Nat.le_of_succ_le hm)
      calc
        lyapunovVal P (estimationError sys obs traj (m + 1))
          ≤ r * lyapunovVal P (estimationError sys obs traj m) + c_step := by linarith
        _ ≤ r * (r ^ m * lyapunovVal P (estimationError sys obs traj 0) +
              c_step * ∑ i ∈ Finset.range m, r ^ i) + c_step :=
            add_le_add_left (mul_le_mul_of_nonneg_left hih hr0) c_step
        _ = r ^ (m + 1) * lyapunovVal P (estimationError sys obs traj 0) +
              c_step * ∑ i ∈ Finset.range (m + 1), r ^ i := by
            rw [Finset.sum_range_succ']; simp_rw [pow_succ']; rw [← Finset.mul_sum]; ring
  have hgeom : ∑ i ∈ Finset.range k, r ^ i ≤ 1 / lam := by
    simpa [r, sub_sub_cancel] using geom_sum_le_inv hr0 hr1 k
  have hVk : lyapunovVal P (estimationError sys obs traj k) ≤
      r ^ k * lyapunovVal P (estimationError sys obs traj 0) + (γ / lam) * D ^ 2 := by
    have h1 := hrec k le_rfl
    have h2 : c_step * ∑ i ∈ Finset.range k, r ^ i ≤ (γ / lam) * D ^ 2 := by
      calc
        c_step * ∑ i ∈ Finset.range k, r ^ i ≤ c_step * (1 / lam) :=
          mul_le_mul_of_nonneg_left hgeom hc_step
        _ = (γ / lam) * D ^ 2 := by dsimp [c_step]; ring
    linarith
  have hr_exp : r ^ k ≤ Real.exp (-lam * (k : ℝ)) := by
    have h1 : r ≤ Real.exp (-lam) := by
      simpa [r, sub_eq_neg_add] using Real.add_one_le_exp (-lam)
    calc
      r ^ k ≤ (Real.exp (-lam)) ^ k := pow_le_pow_left₀ hr0 h1 k
      _ = Real.exp (-lam * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hV0_le : lyapunovVal P (estimationError sys obs traj 0) ≤
      c₂ * ‖estimationError sys obs traj 0‖ ^ 2 := (hquad _).2
  have hVk_bound : c₁ * ‖estimationError sys obs traj k‖ ^ 2 ≤
      Real.exp (-lam * (k : ℝ)) * (c₂ * ‖estimationError sys obs traj 0‖ ^ 2) +
        (γ / lam) * D ^ 2 := by
    calc
      c₁ * ‖estimationError sys obs traj k‖ ^ 2
        ≤ lyapunovVal P (estimationError sys obs traj k) := (hquad _).1
      _ ≤ r ^ k * lyapunovVal P (estimationError sys obs traj 0) + (γ / lam) * D ^ 2 := hVk
      _ ≤ Real.exp (-lam * (k : ℝ)) * (c₂ * ‖estimationError sys obs traj 0‖ ^ 2) +
            (γ / lam) * D ^ 2 := by
          gcongr
          exact lyapunovVal_nonneg hFeas.posDef_P _
  have he_sq : ‖estimationError sys obs traj k‖ ^ 2 ≤
      (C_β * ‖estimationError sys obs traj 0‖ * Real.exp (-c_β * (k : ℝ)) + C_γ * D) ^ 2 := by
    have hdiv : ‖estimationError sys obs traj k‖ ^ 2 ≤
        (c₂ / c₁) * ‖estimationError sys obs traj 0‖ ^ 2 * Real.exp (-lam * (k : ℝ)) +
          (γ / (c₁ * lam)) * D ^ 2 := by
      calc
        ‖estimationError sys obs traj k‖ ^ 2
          = (c₁ * ‖estimationError sys obs traj k‖ ^ 2) / c₁ := by
            rw [mul_div_cancel_left₀ _ hc₁.ne']
        _ ≤ (Real.exp (-lam * (k : ℝ)) * (c₂ * ‖estimationError sys obs traj 0‖ ^ 2) +
              (γ / lam) * D ^ 2) / c₁ := div_le_div_of_nonneg_right hVk_bound hc₁.le
        _ = (c₂ / c₁) * ‖estimationError sys obs traj 0‖ ^ 2 * Real.exp (-lam * (k : ℝ)) +
              (γ / (c₁ * lam)) * D ^ 2 := by ring
    have hexp2 : Real.exp (-c_β * (k : ℝ)) ^ 2 = Real.exp (-lam * (k : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; dsimp [c_β]; ring
    have hsq1 : (C_β * ‖estimationError sys obs traj 0‖ * Real.exp (-c_β * (k : ℝ))) ^ 2 =
        (c₂ / c₁) * ‖estimationError sys obs traj 0‖ ^ 2 * Real.exp (-lam * (k : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hc₂ hc₁).le, hexp2]
    have hsq2 : (C_γ * D) ^ 2 = (γ / (c₁ * lam)) * D ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_pos hγ (mul_pos hc₁ hlam)).le]
    have hcross : 0 ≤ 2 * (C_β * ‖estimationError sys obs traj 0‖ *
        Real.exp (-c_β * (k : ℝ))) * (C_γ * D) := by positivity
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using he_sq)

/-- **Theorem 1 (Zero-input global asymptotic stability)** (line 270, `\label{eq33}`): when
`w_k = 0` and `v_k = 0` at every step `k` and the plant and observer states stay in `X`,
`‖e_k‖ → 0` as `k → ∞`. -/
theorem theorem1_zero_input_tendsto_zero {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v} {obs : ObserverDesign n_x n_y}
    {traj : PlantTrajectory sys} {X : Set (EuclideanSpace ℝ n_x)}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {lam a b γ μ_w μ_v : ℝ}
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    (hX : Convex ℝ X) (hJac : HasBoundedJacobianOn sys.f X J_int)
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U)
    (hL : obs.L = P⁻¹ * W)
    (hwv : ∀ k : ℕ, traj.w k = 0 ∧ traj.v k = 0)
    (h_in_X : ∀ k : ℕ, traj.x k ∈ X ∧ observerState sys obs traj k ∈ X) :
    Filter.Tendsto (fun k ↦ ‖estimationError sys obs traj k‖) Filter.atTop (nhds 0) := by
  have hSig : HasBoundedSignals traj.w traj.v (traj.x 0) (traj.x 0) 0 0 0 :=
    ⟨fun k ↦ ⟨by simp [(hwv k).1], by simp [(hwv k).2]⟩, by simp⟩
  have hbound : ∀ k : ℕ, ‖estimationError sys obs traj k‖ ≤
      Real.sqrt ((μ_w + μ_v) * (lam * lyapunovVal P (estimationError sys obs traj 0)) *
        (1 - lam) ^ k) := by
    intro k
    have h1 := theorem1_peak_to_peak_bound hX hJac hSig hFeas hL k (fun m _ ↦ h_in_X m)
    refine h1.trans_eq ?_
    congr 1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    ring
  have hr_pow : Filter.Tendsto (fun k : ℕ ↦ (1 - lam) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hFeas.2.1.le) (sub_lt_self 1 hFeas.1)
  have hinner : Filter.Tendsto
      (fun k : ℕ ↦ (μ_w + μ_v) * (lam * lyapunovVal P (estimationError sys obs traj 0)) *
        (1 - lam) ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hr_pow.const_mul
      ((μ_w + μ_v) * (lam * lyapunovVal P (estimationError sys obs traj 0)))
  have hsqrt : Filter.Tendsto
      (fun k : ℕ ↦ Real.sqrt ((μ_w + μ_v) * (lam * lyapunovVal P (estimationError sys obs traj 0)) *
        (1 - lam) ^ k)) Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using hinner.sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
    (fun k ↦ norm_nonneg _) hbound

/-- Feasible set of peak-to-peak `ℓ²` attenuation levels `μ = μ_w + μ_v` (`\label{eq24}`). -/
def observerAttenuationSet {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v)
    (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) (lam : ℝ) : Set ℝ :=
  {μ : ℝ | ∃ (a b γ μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ)
    (W : Matrix n_x n_y ℝ) (U : Matrix n_x n_x ℝ),
    μ = μ_w + μ_v ∧ ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U}

lemma observerAttenuationSet_def {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v)
    (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) (lam : ℝ) :
    observerAttenuationSet sys J_int lam =
      {μ : ℝ | ∃ (a b γ μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ)
        (W : Matrix n_x n_y ℝ) (U : Matrix n_x n_x ℝ),
        μ = μ_w + μ_v ∧ ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U} := rfl

@[simp, grind =] lemma mem_observerAttenuationSet_iff {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {lam μ : ℝ} :
    μ ∈ observerAttenuationSet sys J_int lam ↔
      ∃ (a b γ μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ)
        (W : Matrix n_x n_y ℝ) (U : Matrix n_x n_x ℝ),
        μ = μ_w + μ_v ∧ ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U := Iff.rfl

/-- Vertex-LMI characterization of `observerAttenuationSet` (`\label{eq41}`). -/
theorem observerAttenuationSet_eq_vertexFinset {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v)
    (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) (lam : ℝ) :
    observerAttenuationSet sys J_int lam =
      {μ : ℝ | ∃ (a b γ μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ)
        (W : Matrix n_x n_y ℝ) (U : Matrix n_x n_x ℝ),
        μ = μ_w + μ_v ∧ 0 < lam ∧ lam < 1 ∧ 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < μ_w ∧ 0 < μ_v ∧
          P.PosDef ∧
          (∀ V ∈ intervalMatrixVertexFinset J_int,
            NegDef (observerLMI1 sys.A sys.C sys.D₁ sys.D₂ lam a b γ P W U V)) ∧
          (observerLMI2 n_w n_v lam γ μ_w μ_v P).PosDef} := by
  ext μ
  simp only [mem_observerAttenuationSet_iff, Set.mem_ofPred_eq,
    observerFeasibleLMI_iff_vertexFinset]

/-- `observerAttenuationSet` is bounded below by `0`. -/
theorem bddBelow_observerAttenuationSet {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v)
    (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) (lam : ℝ) :
    BddBelow (observerAttenuationSet sys J_int lam) :=
  ⟨0, fun _ ⟨_, _, _, _, _, _, _, _, hμ, hFeas⟩ ↦
    hμ ▸ (add_pos hFeas.2.2.2.2.2.1 hFeas.2.2.2.2.2.2.1).le⟩

/-- Optimal peak-to-peak `ℓ²` attenuation level `inf μ` for the LMI optimization problem
(`\label{eq24}`, `\label{eq41}`). -/
noncomputable def observerOptimalAttenuation {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v)
    (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) (lam : ℝ) : ℝ :=
  sInf (observerAttenuationSet sys J_int lam)

lemma observerOptimalAttenuation_def {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v)
    (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) (lam : ℝ) :
    observerOptimalAttenuation sys J_int lam =
      sInf (observerAttenuationSet sys J_int lam) := rfl

/-- Nonnegativity of `observerOptimalAttenuation`. -/
theorem observerOptimalAttenuation_nonneg {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v)
    (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) (lam : ℝ) :
    0 ≤ observerOptimalAttenuation sys J_int lam := by
  refine Real.sInf_nonneg fun _ hμ ↦ ?_
  obtain ⟨_, _, _, μ_w, μ_v, _, _, _, rfl, hFeas⟩ := hμ
  exact (add_pos hFeas.2.2.2.2.2.1 hFeas.2.2.2.2.2.2.1).le

/-- Any feasible observer LMI tuple bounds `observerOptimalAttenuation` from above. -/
theorem observerOptimalAttenuation_le {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {lam a b γ μ_w μ_v : ℝ}
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U) :
    observerOptimalAttenuation sys J_int lam ≤ μ_w + μ_v :=
  csInf_le (bddBelow_observerAttenuationSet sys J_int lam) ⟨a, b, γ, μ_w, μ_v, P, W, U, rfl, hFeas⟩

end Theorem1

/-! ### 4. Offline Peak-to-Peak Interval Estimation Bounds -/

section OfflineIntervalBounds

lemma peakErrorRadius_def {n_x n_w n_v : Type*}
    [Fintype n_x] [Fintype n_w] [Fintype n_v]
    (lam μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ)
    (e₀ : EuclideanSpace ℝ n_x) (w_bar : EuclideanSpace ℝ n_w) (v_bar : EuclideanSpace ℝ n_v)
    (k : ℕ) :
    peakErrorRadius lam μ_w μ_v P e₀ w_bar v_bar k =
      Real.sqrt ((μ_w + μ_v) * (lam * (1 - lam) ^ k * lyapunovVal P e₀ +
        μ_w * ‖w_bar‖ ^ 2 + μ_v * ‖v_bar‖ ^ 2)) := rfl

/-- Nonnegativity of `peakErrorRadius`. -/
theorem peakErrorRadius_nonneg {n_x n_w n_v : Type*}
    [Fintype n_x] [Fintype n_w] [Fintype n_v]
    (lam μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ)
    (e₀ : EuclideanSpace ℝ n_x) (w_bar : EuclideanSpace ℝ n_w) (v_bar : EuclideanSpace ℝ n_v)
    (k : ℕ) : 0 ≤ peakErrorRadius lam μ_w μ_v P e₀ w_bar v_bar k :=
  Real.sqrt_nonneg _

lemma offlineLowerBound_def {n_x : Type*} (xHat : EuclideanSpace ℝ n_x) (φ : ℝ) :
    offlineLowerBound xHat φ = WithLp.toLp 2 (fun i : n_x ↦ xHat.ofLp i - φ) := rfl

lemma offlineUpperBound_def {n_x : Type*} (xHat : EuclideanSpace ℝ n_x) (φ : ℝ) :
    offlineUpperBound xHat φ = WithLp.toLp 2 (fun i : n_x ↦ xHat.ofLp i + φ) := rfl

@[simp, grind =] lemma ofLp_offlineLowerBound {n_x : Type*} (xHat : EuclideanSpace ℝ n_x)
    (φ : ℝ) (i : n_x) : (offlineLowerBound xHat φ).ofLp i = xHat.ofLp i - φ := rfl

@[simp, grind =] lemma ofLp_offlineUpperBound {n_x : Type*} (xHat : EuclideanSpace ℝ n_x)
    (φ : ℝ) (i : n_x) : (offlineUpperBound xHat φ).ofLp i = xHat.ofLp i + φ := rfl

/-- When `0 ≤ φ`, `offlineLowerBound xHat φ ≤ offlineUpperBound xHat φ`. -/
theorem offlineLowerBound_le_offlineUpperBound {n_x : Type*} (xHat : EuclideanSpace ℝ n_x)
    {φ : ℝ} (hφ : 0 ≤ φ) : offlineLowerBound xHat φ ≤ offlineUpperBound xHat φ := by
  intro i
  change (offlineLowerBound xHat φ).ofLp i ≤ (offlineUpperBound xHat φ).ofLp i
  simp only [ofLp_offlineLowerBound, ofLp_offlineUpperBound]
  linarith

/-- Offline peak-to-peak interval enclosure (`\label{eq43}`): `x_k ∈ [x̲_k^p, x̅_k^p]`. -/
theorem mem_Icc_offlineBounds {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v} {obs : ObserverDesign n_x n_y}
    {traj : PlantTrajectory sys} {X : Set (EuclideanSpace ℝ n_x)}
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {lam a b γ μ_w μ_v : ℝ}
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    {p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (hX : Convex ℝ X) (hJac : HasBoundedJacobianOn sys.f X J_int)
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U)
    (hL : obs.L = P⁻¹ * W) (k : ℕ)
    (h_in_X : ∀ m < k, traj.x m ∈ X ∧ observerState sys obs traj m ∈ X) :
    let φ := peakErrorRadius lam μ_w μ_v P
      (estimationError sys obs traj 0) w_bar v_bar k
    traj.x k ∈ Set.Icc (offlineLowerBound (observerState sys obs traj k) φ)
      (offlineUpperBound (observerState sys obs traj k) φ) := by
  intro φ
  have hnorm := theorem1_peak_to_peak_bound hX hJac hSig hFeas hL k h_in_X
  rw [Set.mem_Icc]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · have hcoord : |(estimationError sys obs traj k).ofLp i| ≤
          ‖estimationError sys obs traj k‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (estimationError sys obs traj k) i
      have habs : |(traj.x k).ofLp i - (observerState sys obs traj k).ofLp i| ≤ φ :=
        hcoord.trans hnorm
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      first
      | exact show (offlineLowerBound (observerState sys obs traj k) φ).ofLp i ≤
          (traj.x k).ofLp i by simp only [ofLp_offlineLowerBound]; linarith
      | exact show (traj.x k).ofLp i ≤
          (offlineUpperBound (observerState sys obs traj k) φ).ofLp i by
          simp only [ofLp_offlineUpperBound]; linarith

/-- Witness on `EuclideanSpace ℝ (Fin 2)` showing `‖e‖ ≤ φ ^ 2` does not imply `|e 0| ≤ φ`,
explaining why `ifacconf.tex` line 451's printed `‖e_k‖₂ ≤ φ_k²` is a typographical variant of
`‖e_k‖₂ ≤ φ_k` from Eq. (23). -/
theorem not_abs_le_of_norm_le_sq_fin2 :
    ∃ (e : EuclideanSpace ℝ (Fin 2)) (φ : ℝ), 0 < φ ∧ ‖e‖ ≤ φ ^ 2 ∧ ¬ |e.ofLp 0| ≤ φ := by
  refine ⟨WithLp.toLp 2 ![3, 0], 2, by norm_num, ?_, ?_⟩
  · have hsq : ‖(WithLp.toLp 2 ![3, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ ((2 : ℝ) ^ 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two]
      norm_num
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simpa [sq] using hsq)
  · norm_num

end OfflineIntervalBounds

end Papers.arxiv_2509_16000
