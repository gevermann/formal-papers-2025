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

public import Papers.arxiv_2509_16000.BoundedErrorObserver

/-!
# Online Zonotopic State Estimation and Comprehensive Interval Fusion

Formalization of Sections 3.2 and 3.3 of Chi Xu, Zhenhua Wang, Nacim Meslem, Tarek Raïssi, and
Yacine Chitour, *Interval Estimation for Bounded Jacobian Nonlinear Systems by Zonotope Analysis*
(`arXiv:2509.16000`): one-step and recursive zonotope propagation of the state estimation error
via interval-matrix Jacobian outer approximations and Alamo's zonotope inclusion, Combastel size
reduction (`Theorem 2`), intersection-based comprehensive interval fusion (`Eq. (57)`), and
reduction of uncertain linear systems (`Remark 2`).

## Main declarations

- **One-step zonotope propagation**: `zonotopeStepGenerator`, `zonotopeStepGenerator_def`,
  `error_succ_mem_centeredZonotope_step`, `state_succ_mem_centeredZonotope_step`,
  `state_succ_mem_centeredZonotope_step_reduced`.
- **Recursive zonotope sequence and Theorem 2**: `reindexCols`, `reindexCols_def`,
  `centeredZonotope_reindexCols`, `rowL1Norm_reindexCols`, `zonotopeLowerBound_reindexCols`,
  `zonotopeUpperBound_reindexCols`, `zonotopeGenUnreducedSeq`, `zonotopeGenReducedSeq`,
  `card_col_zonotopeGenReducedSeq`, `theorem2_zonotope_enclosure_unreduced`,
  `theorem2_zonotope_enclosure_reduced`, `theorem2_zonotope_enclosure_reduced_of_Icc`,
  `theorem2_zonotope_enclosure_of_global_jacobian`.
- **Section 3.3 comprehensive interval fusion and Remark 2**: `comprehensiveLowerBound_def`,
  `comprehensiveUpperBound_def`, `ofLp_comprehensiveLowerBound`, `ofLp_comprehensiveUpperBound`,
  `comprehensiveLowerBound_le_comprehensiveUpperBound`, `comprehensive_Icc_eq_inter`,
  `mem_Icc_comprehensiveBounds`, `remark2_uncertain_linear_hasBoundedJacobianOn`,
  `remark2_uncertain_linear_plant_iss`.

## Source correspondence (`ifacconf.tex`)

- Section 3.2 (`\label{eq48}`, `\label{eq50}`–`\label{eq56}`): `zonotopeStepGenerator`,
  `error_succ_mem_centeredZonotope_step`, `state_succ_mem_centeredZonotope_step`,
  `state_succ_mem_centeredZonotope_step_reduced`, `zonotopeGenUnreducedSeq`,
  `zonotopeGenReducedSeq`, `theorem2_zonotope_enclosure_unreduced`,
  `theorem2_zonotope_enclosure_reduced`, `theorem2_zonotope_enclosure_reduced_of_Icc`.
- Section 3.3 (`\label{eq57}`, Remark 2): `comprehensiveLowerBound_def`,
  `comprehensiveUpperBound_def`, `comprehensive_Icc_eq_inter`, `mem_Icc_comprehensiveBounds`,
  `remark2_uncertain_linear_hasBoundedJacobianOn`, `remark2_uncertain_linear_plant_iss`.

## Formalization notes

- **Index typo in Eq. (50) (line 487)**: The compiled proof writes
  `(∂f/∂x)(x'_{k-1})(x_k - x̂_{k-1})` instead of `(∂f/∂x)(x'_{k-1})(x_{k-1} - x̂_{k-1})` (which
  appears in Eq. (51)), and vector-valued mean value expansion selects coordinatewise intermediate
  points `c_{k-1, i}` in the convex zonotope `𝒳_{k-1}` to form `J_{k-1} ∈ [A]_{k-1}`.
- **Coordinate indices in Eq. (48) (lines 474–475)**: `x̲_k^z(i) = x̂_k(i) - ‖M_{x,k}(i, :)‖₁` and
  `x̅_k^z(i) = x̂_k(i) + ‖M_{x,k}(i, :)‖₁` evaluate `x̂_k` at coordinate `i`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2509_16000

/-! ### 1. One-Step Zonotope Propagation for Nonlinear Error Dynamics -/

section OneStepPropagation

/-- Unreduced generator matrix `M_{x, k}` constructed from previous generator matrix `M_{prev}`
and Jacobian enclosure `A_int` on `𝒳_{k-1}` via `[Ã M_{prev}, T_{k-1}, D₁ M_w, L D₂ M_v]`, where
`[Ja]_{k-1} = intervalMatrixMulRight A_int M_{prev}` and
`T_{k-1} = [D^c_{[Ja]_{k-1}}, D^s_{[Ja]_{k-1}}]`. -/
noncomputable def zonotopeStepGenerator {n_x n_y n_u n_w n_v m : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_w] [Fintype n_v] [Fintype m]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (obs : ObserverDesign n_x n_y)
    (w_bar : EuclideanSpace ℝ n_w) (v_bar : EuclideanSpace ℝ n_v)
    (M_prev : Matrix n_x m ℝ) (A_int : NumericalAnalysis.IntervalMatrix n_x n_x) :
    Matrix n_x (((m ⊕ (m ⊕ n_x)) ⊕ (n_w ⊕ n_v))) ℝ :=
  let Ja := intervalMatrixMulRight A_int M_prev
  let T := Matrix.fromCols Ja.mid (intervalMatrixRadiusDiag Ja)
  Matrix.fromCols
    (Matrix.fromCols ((sys.A - obs.L * sys.C) * M_prev) T)
    (Matrix.fromCols
      (sys.D₁ * Matrix.diagonal w_bar.ofLp)
      ((obs.L * sys.D₂) * Matrix.diagonal v_bar.ofLp))

lemma zonotopeStepGenerator_def {n_x n_y n_u n_w n_v m : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_w] [Fintype n_v] [Fintype m]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (obs : ObserverDesign n_x n_y)
    (w_bar : EuclideanSpace ℝ n_w) (v_bar : EuclideanSpace ℝ n_v)
    (M_prev : Matrix n_x m ℝ) (A_int : NumericalAnalysis.IntervalMatrix n_x n_x) :
    zonotopeStepGenerator sys obs w_bar v_bar M_prev A_int =
      Matrix.fromCols
        (Matrix.fromCols ((sys.A - obs.L * sys.C) * M_prev)
          (Matrix.fromCols (intervalMatrixMulRight A_int M_prev).mid
            (intervalMatrixRadiusDiag (intervalMatrixMulRight A_int M_prev))))
        (Matrix.fromCols
          (sys.D₁ * Matrix.diagonal w_bar.ofLp)
          ((obs.L * sys.D₂) * Matrix.diagonal v_bar.ofLp)) := rfl

private lemma sub_mem_centeredZonotope_add_of_mem {n m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {z₁ z₂ : EuclideanSpace ℝ n} {M₁ : Matrix n m₁ ℝ} {M₂ : Matrix n m₂ ℝ}
    (hz₁ : z₁ ∈ (⟨0, M₁⟩ : Convex.CenteredZonotope n m₁).toSet)
    (hz₂ : z₂ ∈ (⟨0, M₂⟩ : Convex.CenteredZonotope n m₂).toSet) :
    z₁ - z₂ ∈ (⟨0, Matrix.fromCols M₁ M₂⟩ : Convex.CenteredZonotope n (m₁ ⊕ m₂)).toSet := by
  have hneg : -z₂ ∈ (⟨0, M₂⟩ : Convex.CenteredZonotope n m₂).toSet := by
    have hneg_eq : (⟨0, M₂⟩ : Convex.CenteredZonotope n m₂).neg = ⟨0, M₂⟩ := by
      ext <;> simp
    rw [← hneg_eq, Convex.CenteredZonotope.toSet_neg, Set.mem_neg, neg_neg]
    exact hz₂
  rw [sub_eq_add_neg, ← add_zero (0 : EuclideanSpace ℝ n),
    ← centeredZonotope_add_centeredZonotope]
  exact Set.add_mem_add hz₁ hneg

/-- One-step error zonotope propagation (`\label{eq56}`): if `x_k ∈ ⟨x̂_k, M_{prev}⟩` and `A_int`
outer-approximates the Jacobian of `f` on `⟨x̂_k, M_{prev}⟩`, then
`e_{k+1} ∈ ⟨0, zonotopeStepGenerator sys obs w_bar v_bar M_{prev} A_int⟩`. -/
theorem error_succ_mem_centeredZonotope_step {n_x n_y n_u n_w n_v m : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v] [Fintype m]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v} {obs : ObserverDesign n_x n_y}
    {traj : PlantTrajectory sys} {p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    {k : ℕ} {M_prev : Matrix n_x m ℝ} {A_int : NumericalAnalysis.IntervalMatrix n_x n_x}
    (hx_mem : traj.x k ∈
      (⟨observerState sys obs traj k, M_prev⟩ : Convex.CenteredZonotope n_x m).toSet)
    (hJac : HasBoundedJacobianOn sys.f
      (⟨observerState sys obs traj k, M_prev⟩ : Convex.CenteredZonotope n_x m).toSet A_int) :
    estimationError sys obs traj (k + 1) ∈
      (⟨0, zonotopeStepGenerator sys obs w_bar v_bar M_prev A_int⟩ :
        Convex.CenteredZonotope n_x (((m ⊕ (m ⊕ n_x)) ⊕ (n_w ⊕ n_v)))).toSet := by
  let Z_prev : Convex.CenteredZonotope n_x m := ⟨observerState sys obs traj k, M_prev⟩
  have hconv : Convex ℝ Z_prev.toSet := Z_prev.convex_toSet
  have hxh_mem : observerState sys obs traj k ∈ Z_prev.toSet := Z_prev.center_mem
  obtain ⟨J, hJ_mem, hinc, _, _, _⟩ :=
    exists_matrix_mem_interval_ofLp_sub_eq_mulVec hconv hJac.1 hJac.2 hx_mem hxh_mem
  have he_mem : estimationError sys obs traj k ∈
      (⟨0, M_prev⟩ : Convex.CenteredZonotope n_x m).toSet := by
    obtain ⟨ξ, hξ, hx_eq⟩ := Convex.CenteredZonotope.mem_toSet_iff.mp hx_mem
    refine Convex.CenteredZonotope.mem_toSet_iff.mpr ⟨ξ, hξ, ?_⟩
    rw [estimationError_def, ← hx_eq, add_sub_cancel_left, zero_add]
  have h1 : mulVecEuclidean (sys.A - obs.L * sys.C) (estimationError sys obs traj k) ∈
      (⟨0, (sys.A - obs.L * sys.C) * M_prev⟩ : Convex.CenteredZonotope n_x m).toSet := by
    have himg : mulVecEuclidean (sys.A - obs.L * sys.C) (estimationError sys obs traj k) ∈
        (fun x ↦ mulVecEuclidean (sys.A - obs.L * sys.C) x) ''
          (⟨0, M_prev⟩ : Convex.CenteredZonotope n_x m).toSet := ⟨_, he_mem, rfl⟩
    rw [image_mulVecEuclidean_centeredZonotope, map_zero] at himg
    exact himg
  have hdf_eq : sys.f (traj.x k) - sys.f (observerState sys obs traj k) =
      mulVecEuclidean J (estimationError sys obs traj k) := by
    ext i
    rw [estimationError_def, ofLp_mulVecEuclidean, hinc]
  have h2 : sys.f (traj.x k) - sys.f (observerState sys obs traj k) ∈
      (⟨0, Matrix.fromCols (intervalMatrixMulRight A_int M_prev).mid
        (intervalMatrixRadiusDiag (intervalMatrixMulRight A_int M_prev))⟩ :
        Convex.CenteredZonotope n_x (m ⊕ n_x)).toSet := by
    have hdf_mem : sys.f (traj.x k) - sys.f (observerState sys obs traj k) ∈
        (⟨0, J * M_prev⟩ : Convex.CenteredZonotope n_x m).toSet := by
      rw [hdf_eq, ← map_zero (mulVecEuclidean J),
        ← image_mulVecEuclidean_centeredZonotope J ⟨0, M_prev⟩]
      exact ⟨_, he_mem, rfl⟩
    have hfam : sys.f (traj.x k) - sys.f (observerState sys obs traj k) ∈
        intervalZonotopeFamily 0 (intervalMatrixMulRight A_int M_prev) :=
      ⟨J * M_prev, mem_intervalMatrixMulRight_of_mem hJ_mem M_prev, hdf_mem⟩
    exact intervalZonotopeFamily_subset_zonotopeInclusion 0
      (intervalMatrixMulRight A_int M_prev) hfam
  have h3 : mulVecEuclidean sys.D₁ (traj.w k) ∈
      (⟨0, sys.D₁ * Matrix.diagonal w_bar.ofLp⟩ : Convex.CenteredZonotope n_x n_w).toSet := by
    have himg : mulVecEuclidean sys.D₁ (traj.w k) ∈
        (fun x ↦ mulVecEuclidean sys.D₁ x) ''
          (⟨0, Matrix.diagonal w_bar.ofLp⟩ : Convex.CenteredZonotope n_w n_w).toSet :=
      ⟨_, hSig.w_mem_centeredZonotope k, rfl⟩
    rw [image_mulVecEuclidean_centeredZonotope, map_zero] at himg
    exact himg
  have h4 : mulVecEuclidean (obs.L * sys.D₂) (traj.v k) ∈
      (⟨0, (obs.L * sys.D₂) * Matrix.diagonal v_bar.ofLp⟩ :
        Convex.CenteredZonotope n_x n_v).toSet := by
    have himg : mulVecEuclidean (obs.L * sys.D₂) (traj.v k) ∈
        (fun x ↦ mulVecEuclidean (obs.L * sys.D₂) x) ''
          (⟨0, Matrix.diagonal v_bar.ofLp⟩ : Convex.CenteredZonotope n_v n_v).toSet :=
      ⟨_, hSig.v_mem_centeredZonotope k, rfl⟩
    rw [image_mulVecEuclidean_centeredZonotope, map_zero] at himg
    exact himg
  have h12 : mulVecEuclidean (sys.A - obs.L * sys.C) (estimationError sys obs traj k) +
      (sys.f (traj.x k) - sys.f (observerState sys obs traj k)) ∈
      (⟨0, Matrix.fromCols ((sys.A - obs.L * sys.C) * M_prev)
        (Matrix.fromCols (intervalMatrixMulRight A_int M_prev).mid
          (intervalMatrixRadiusDiag (intervalMatrixMulRight A_int M_prev)))⟩ :
        Convex.CenteredZonotope n_x (m ⊕ (m ⊕ n_x))).toSet := by
    rw [← add_zero (0 : EuclideanSpace ℝ n_x), ← centeredZonotope_add_centeredZonotope]
    exact Set.add_mem_add h1 h2
  have h34 : mulVecEuclidean sys.D₁ (traj.w k) -
      mulVecEuclidean (obs.L * sys.D₂) (traj.v k) ∈
      (⟨0, Matrix.fromCols
        (sys.D₁ * Matrix.diagonal w_bar.ofLp)
        ((obs.L * sys.D₂) * Matrix.diagonal v_bar.ofLp)⟩ :
        Convex.CenteredZonotope n_x (n_w ⊕ n_v)).toSet :=
    sub_mem_centeredZonotope_add_of_mem h3 h4
  rw [estimationError_succ, add_sub_assoc, zonotopeStepGenerator_def,
    ← add_zero (0 : EuclideanSpace ℝ n_x), ← centeredZonotope_add_centeredZonotope]
  exact Set.add_mem_add h12 h34

/-- One-step state zonotope enclosure: `x_{k+1} ∈ ⟨x̂_{k+1}, zonotopeStepGenerator ...⟩`. -/
theorem state_succ_mem_centeredZonotope_step {n_x n_y n_u n_w n_v m : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v] [Fintype m]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {sys : NonlinearPlant n_x n_y n_u n_w n_v} {obs : ObserverDesign n_x n_y}
    {traj : PlantTrajectory sys} {p₀ x0_bar : EuclideanSpace ℝ n_x}
    {w_bar : EuclideanSpace ℝ n_w} {v_bar : EuclideanSpace ℝ n_v}
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    {k : ℕ} {M_prev : Matrix n_x m ℝ} {A_int : NumericalAnalysis.IntervalMatrix n_x n_x}
    (hx_mem : traj.x k ∈
      (⟨observerState sys obs traj k, M_prev⟩ : Convex.CenteredZonotope n_x m).toSet)
    (hJac : HasBoundedJacobianOn sys.f
      (⟨observerState sys obs traj k, M_prev⟩ : Convex.CenteredZonotope n_x m).toSet A_int) :
    traj.x (k + 1) ∈
      (⟨observerState sys obs traj (k + 1),
        zonotopeStepGenerator sys obs w_bar v_bar M_prev A_int⟩ :
        Convex.CenteredZonotope n_x (((m ⊕ (m ⊕ n_x)) ⊕ (n_w ⊕ n_v)))).toSet := by
  obtain ⟨ξ, hξ, he_eq⟩ :=
    Convex.CenteredZonotope.mem_toSet_iff.mp (error_succ_mem_centeredZonotope_step hSig hx_mem hJac)
  refine Convex.CenteredZonotope.mem_toSet_iff.mpr ⟨ξ, hξ, ?_⟩
  rw [zero_add] at he_eq
  calc
    observerState sys obs traj (k + 1) +
        WithLp.toLp 2 ((zonotopeStepGenerator sys obs w_bar v_bar M_prev A_int) *ᵥ ξ)
      = observerState sys obs traj (k + 1) + estimationError sys obs traj (k + 1) := by
        rw [he_eq]
    _ = traj.x (k + 1) := by rw [estimationError_def, add_sub_cancel]

end OneStepPropagation

/-! ### 2. Column Reindexing, Recursive Zonotope Sequence, and Theorem 2 -/

section RecursiveTheorem2

/-- Reindex the columns of `M : Matrix n α ℝ` to `Fin (Fintype.card α)` via `Fintype.equivFin`. -/
noncomputable def reindexCols {n α : Type*} [Fintype α] (M : Matrix n α ℝ) :
    Matrix n (Fin (Fintype.card α)) ℝ :=
  M.submatrix id (Fintype.equivFin α).symm

lemma reindexCols_def {n α : Type*} [Fintype α] (M : Matrix n α ℝ) :
    reindexCols M = M.submatrix id (Fintype.equivFin α).symm := rfl

/-- Reindexing columns preserves the centered zonotope `⟨p, M⟩.toSet`. -/
@[simp, grind =] theorem centeredZonotope_reindexCols {n α : Type*} [Fintype α]
    (p : EuclideanSpace ℝ n) (M : Matrix n α ℝ) :
    (⟨p, reindexCols M⟩ : Convex.CenteredZonotope n (Fin (Fintype.card α))).toSet =
      (⟨p, M⟩ : Convex.CenteredZonotope n α).toSet := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  ext x
  simp only [Convex.CenteredZonotope.mem_toSet_iff, Convex.mem_unitBox_iff]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    let η : α → ℝ := fun j : α ↦ ξ (e j)
    refine ⟨η, fun j ↦ hξ (e j), ?_⟩
    ext i
    simp only [PiLp.add_apply, reindexCols_def, Matrix.submatrix_apply, id_eq, Matrix.mulVec,
      dotProduct, η, e]
    congr 1
    simpa only [Equiv.apply_symm_apply] using
      (Equiv.sum_comp (Fintype.equivFin α).symm
        (fun j : α ↦ M i j * ξ ((Fintype.equivFin α) j))).symm
  · rintro ⟨η, hη, rfl⟩
    let ξ : Fin (Fintype.card α) → ℝ := fun k : Fin (Fintype.card α) ↦ η (e.symm k)
    refine ⟨ξ, fun k ↦ hη (e.symm k), ?_⟩
    ext i
    simp only [PiLp.add_apply, reindexCols_def, Matrix.submatrix_apply, id_eq, Matrix.mulVec,
      dotProduct, ξ, e]
    congr 1
    exact Equiv.sum_comp (Fintype.equivFin α).symm (fun j : α ↦ M i j * η j)

/-- Reindexing columns preserves every row `ℓ¹` norm. -/
theorem rowL1Norm_reindexCols {n α : Type*} [Fintype α]
    (M : Matrix n α ℝ) (i : n) :
    (reindexCols M).rowL1Norm i = M.rowL1Norm i := by
  rw [rowL1Norm_real_eq_sum_abs, rowL1Norm_real_eq_sum_abs, reindexCols_def]
  exact Equiv.sum_comp (Fintype.equivFin α).symm (fun j : α ↦ |M i j|)

/-- Reindexing columns preserves `zonotopeLowerBound`. -/
@[simp, grind =] theorem zonotopeLowerBound_reindexCols {n α : Type*} [Fintype α]
    (p : EuclideanSpace ℝ n) (M : Matrix n α ℝ) :
    zonotopeLowerBound ⟨p, reindexCols M⟩ = zonotopeLowerBound ⟨p, M⟩ := by
  ext i; simp only [ofLp_zonotopeLowerBound, rowL1Norm_reindexCols]

/-- Reindexing columns preserves `zonotopeUpperBound`. -/
@[simp, grind =] theorem zonotopeUpperBound_reindexCols {n α : Type*} [Fintype α]
    (p : EuclideanSpace ℝ n) (M : Matrix n α ℝ) :
    zonotopeUpperBound ⟨p, reindexCols M⟩ = zonotopeUpperBound ⟨p, M⟩ := by
  ext i; simp only [ofLp_zonotopeUpperBound, rowL1Norm_reindexCols]

/-- One-step size-reduced state zonotope enclosure (`↓_q` applied after `zonotopeStepGenerator`). -/
theorem state_succ_mem_centeredZonotope_step_reduced {n_x n_y n_u n_w n_v m : ℕ}
    {sys : NonlinearPlant (Fin n_x) (Fin n_y) (Fin n_u) (Fin n_w) (Fin n_v)}
    {obs : ObserverDesign (Fin n_x) (Fin n_y)}
    {traj : PlantTrajectory sys} {p₀ x0_bar : EuclideanSpace ℝ (Fin n_x)}
    {w_bar : EuclideanSpace ℝ (Fin n_w)} {v_bar : EuclideanSpace ℝ (Fin n_v)}
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    {k : ℕ} {M_prev : Matrix (Fin n_x) (Fin m) ℝ}
    {A_int : NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)} (q : ℕ)
    (hx_mem : traj.x k ∈
      (⟨observerState sys obs traj k, M_prev⟩ :
        Convex.CenteredZonotope (Fin n_x) (Fin m)).toSet)
    (hJac : HasBoundedJacobianOn sys.f
      (⟨observerState sys obs traj k, M_prev⟩ :
        Convex.CenteredZonotope (Fin n_x) (Fin m)).toSet A_int) :
    let raw := reindexCols (zonotopeStepGenerator sys obs w_bar v_bar M_prev A_int)
    traj.x (k + 1) ∈
      (⟨observerState sys obs traj (k + 1), reindexCols (zonotopeReduce q raw)⟩ :
        Convex.CenteredZonotope (Fin n_x)
          (Fin (Fintype.card (Fin (q - n_x) ⊕ Fin n_x)))).toSet := by
  intro raw
  rw [centeredZonotope_reindexCols]
  refine centeredZonotope_subset_zonotopeReduce q _ _ ?_
  rw [centeredZonotope_reindexCols]
  exact state_succ_mem_centeredZonotope_step hSig hx_mem hJac

/-- Recursive sequence of unreduced zonotope generator matrices `M_{x, k}` indexed by
`(m_k, M_{x, k}) : Σ m : ℕ, Matrix (Fin n_x) (Fin m) ℝ`. -/
noncomputable def zonotopeGenUnreducedSeq {n_x n_y n_u n_w n_v : ℕ}
    (sys : NonlinearPlant (Fin n_x) (Fin n_y) (Fin n_u) (Fin n_w) (Fin n_v))
    (obs : ObserverDesign (Fin n_x) (Fin n_y))
    (x0_bar : EuclideanSpace ℝ (Fin n_x))
    (w_bar : EuclideanSpace ℝ (Fin n_w)) (v_bar : EuclideanSpace ℝ (Fin n_v))
    (A_int : ℕ → NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)) :
    ℕ → Σ m : ℕ, Matrix (Fin n_x) (Fin m) ℝ
  | 0 => ⟨n_x, Matrix.diagonal x0_bar.ofLp⟩
  | k + 1 =>
    let prev := zonotopeGenUnreducedSeq sys obs x0_bar w_bar v_bar A_int k
    let raw := zonotopeStepGenerator sys obs w_bar v_bar prev.2 (A_int k)
    ⟨_, reindexCols raw⟩

/-- Recursive sequence of `q`-reduced zonotope generator matrices `↓_q(M_{x, k})` applying
Combastel size reduction at each step `k ≥ 1`. -/
noncomputable def zonotopeGenReducedSeq {n_x n_y n_u n_w n_v : ℕ}
    (sys : NonlinearPlant (Fin n_x) (Fin n_y) (Fin n_u) (Fin n_w) (Fin n_v))
    (obs : ObserverDesign (Fin n_x) (Fin n_y))
    (x0_bar : EuclideanSpace ℝ (Fin n_x))
    (w_bar : EuclideanSpace ℝ (Fin n_w)) (v_bar : EuclideanSpace ℝ (Fin n_v))
    (A_int : ℕ → NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)) (q : ℕ) :
    ℕ → Σ m : ℕ, Matrix (Fin n_x) (Fin m) ℝ
  | 0 => ⟨n_x, Matrix.diagonal x0_bar.ofLp⟩
  | k + 1 =>
    let prev := zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q k
    let raw := reindexCols (zonotopeStepGenerator sys obs w_bar v_bar prev.2 (A_int k))
    ⟨_, reindexCols (zonotopeReduce q raw)⟩

/-- For every step `k ≥ 1` and reduction order `q ≥ n_x`, `zonotopeGenReducedSeq` maintains
exactly `q` generator columns. -/
theorem card_col_zonotopeGenReducedSeq {n_x n_y n_u n_w n_v : ℕ}
    (sys : NonlinearPlant (Fin n_x) (Fin n_y) (Fin n_u) (Fin n_w) (Fin n_v))
    (obs : ObserverDesign (Fin n_x) (Fin n_y))
    (x0_bar : EuclideanSpace ℝ (Fin n_x))
    (w_bar : EuclideanSpace ℝ (Fin n_w)) (v_bar : EuclideanSpace ℝ (Fin n_v))
    (A_int : ℕ → NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)) {q : ℕ} (hq : n_x ≤ q)
    (k : ℕ) :
    (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q (k + 1)).1 = q :=
  card_col_zonotopeReduce hq

/-- **Theorem 2 (Unreduced Recursion)** (`\label{eq48}`): For every `k : ℕ`, if `A_int m` encloses
the Jacobian of `f` on `𝒳_m` for all `m < k`, then the true state `x_k` lies inside the zonotope
`⟨x̂_k, M_{x, k}⟩` and its coordinatewise interval hull `[x̲_k^z, x̅_k^z]`. -/
theorem theorem2_zonotope_enclosure_unreduced {n_x n_y n_u n_w n_v : ℕ}
    {sys : NonlinearPlant (Fin n_x) (Fin n_y) (Fin n_u) (Fin n_w) (Fin n_v)}
    {obs : ObserverDesign (Fin n_x) (Fin n_y)}
    {traj : PlantTrajectory sys} {p₀ x0_bar : EuclideanSpace ℝ (Fin n_x)}
    {w_bar : EuclideanSpace ℝ (Fin n_w)} {v_bar : EuclideanSpace ℝ (Fin n_v)}
    {A_int : ℕ → NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)}
    (hxHat0 : obs.xHat0 = p₀)
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    (k : ℕ)
    (hJac_seq : ∀ m < k, HasBoundedJacobianOn sys.f
      (⟨observerState sys obs traj m,
        (zonotopeGenUnreducedSeq sys obs x0_bar w_bar v_bar A_int m).2⟩ :
        Convex.CenteredZonotope (Fin n_x) _).toSet
      (A_int m)) :
    let M_k := (zonotopeGenUnreducedSeq sys obs x0_bar w_bar v_bar A_int k).2
    let Z_k : Convex.CenteredZonotope (Fin n_x) _ := ⟨observerState sys obs traj k, M_k⟩
    traj.x k ∈ Z_k.toSet ∧
      traj.x k ∈ Set.Icc (zonotopeLowerBound Z_k) (zonotopeUpperBound Z_k) := by
  have hmem : ∀ j ≤ k, traj.x j ∈
      (⟨observerState sys obs traj j,
        (zonotopeGenUnreducedSeq sys obs x0_bar w_bar v_bar A_int j).2⟩ :
        Convex.CenteredZonotope (Fin n_x) _).toSet := by
    intro j hj
    induction j with
    | zero =>
      simp only [zonotopeGenUnreducedSeq, observerState_zero, hxHat0]
      exact hSig.x₀_mem_centeredZonotope
    | succ j ih =>
      have hjk : j < k := Nat.lt_of_succ_le hj
      have hre := centeredZonotope_reindexCols (observerState sys obs traj (j + 1))
        (zonotopeStepGenerator sys obs w_bar v_bar
          (zonotopeGenUnreducedSeq sys obs x0_bar w_bar v_bar A_int j).2 (A_int j))
      exact hre ▸ state_succ_mem_centeredZonotope_step hSig (ih hjk.le) (hJac_seq j hjk)
  exact ⟨hmem k le_rfl, centeredZonotope_subset_Icc _ (hmem k le_rfl)⟩

/-- **Theorem 2 (Size-Reduced Recursion)** (`\label{eq48}`): Applying Combastel size reduction
`↓_q` at each step preserves the zonotopic enclosure `x_k ∈ ⟨x̂_k, M_{x, k}⟩` and the online
interval bounds `[x̲_k^z, x̅_k^z]`. -/
theorem theorem2_zonotope_enclosure_reduced {n_x n_y n_u n_w n_v : ℕ}
    {sys : NonlinearPlant (Fin n_x) (Fin n_y) (Fin n_u) (Fin n_w) (Fin n_v)}
    {obs : ObserverDesign (Fin n_x) (Fin n_y)}
    {traj : PlantTrajectory sys} {p₀ x0_bar : EuclideanSpace ℝ (Fin n_x)}
    {w_bar : EuclideanSpace ℝ (Fin n_w)} {v_bar : EuclideanSpace ℝ (Fin n_v)}
    {A_int : ℕ → NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)} (q : ℕ)
    (hxHat0 : obs.xHat0 = p₀)
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    (k : ℕ)
    (hJac_seq : ∀ m < k, HasBoundedJacobianOn sys.f
      (⟨observerState sys obs traj m,
        (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q m).2⟩ :
        Convex.CenteredZonotope (Fin n_x) _).toSet
      (A_int m)) :
    let M_k := (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q k).2
    let Z_k : Convex.CenteredZonotope (Fin n_x) _ := ⟨observerState sys obs traj k, M_k⟩
    traj.x k ∈ Z_k.toSet ∧
      traj.x k ∈ Set.Icc (zonotopeLowerBound Z_k) (zonotopeUpperBound Z_k) := by
  have hmem : ∀ j ≤ k, traj.x j ∈
      (⟨observerState sys obs traj j,
        (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q j).2⟩ :
        Convex.CenteredZonotope (Fin n_x) _).toSet := by
    intro j hj
    induction j with
    | zero =>
      simp only [zonotopeGenReducedSeq, observerState_zero, hxHat0]
      exact hSig.x₀_mem_centeredZonotope
    | succ j ih =>
      have hjk : j < k := Nat.lt_of_succ_le hj
      exact state_succ_mem_centeredZonotope_step_reduced hSig q (ih hjk.le) (hJac_seq j hjk)
  exact ⟨hmem k le_rfl, centeredZonotope_subset_Icc _ (hmem k le_rfl)⟩

/-- **Theorem 2 (Interval-Hull Jacobian Enclosure Variant)** (`ifacconf.tex:480`, `\label{eq48}`):
since each reduced zonotope `𝒳_m = ⟨x̂_m, M_m⟩` is contained in its coordinatewise interval hull
`[x̲_m^z, x̅_m^z]`, verifying `HasBoundedJacobianOn` on `Set.Icc (zonotopeLowerBound ⟨x̂_m, M_m⟩)
(zonotopeUpperBound ⟨x̂_m, M_m⟩)` for `m < k` suffices for Theorem 2. -/
theorem theorem2_zonotope_enclosure_reduced_of_Icc {n_x n_y n_u n_w n_v : ℕ}
    {sys : NonlinearPlant (Fin n_x) (Fin n_y) (Fin n_u) (Fin n_w) (Fin n_v)}
    {obs : ObserverDesign (Fin n_x) (Fin n_y)}
    {traj : PlantTrajectory sys} {p₀ x0_bar : EuclideanSpace ℝ (Fin n_x)}
    {w_bar : EuclideanSpace ℝ (Fin n_w)} {v_bar : EuclideanSpace ℝ (Fin n_v)}
    {A_int : ℕ → NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)} (q : ℕ)
    (hxHat0 : obs.xHat0 = p₀)
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    (k : ℕ)
    (hJac_Icc : ∀ m < k,
      let M_m := (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q m).2
      let Z_m : Convex.CenteredZonotope (Fin n_x) _ := ⟨observerState sys obs traj m, M_m⟩
      HasBoundedJacobianOn sys.f
        (Set.Icc (zonotopeLowerBound Z_m) (zonotopeUpperBound Z_m))
        (A_int m)) :
    let M_k := (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q k).2
    let Z_k : Convex.CenteredZonotope (Fin n_x) _ := ⟨observerState sys obs traj k, M_k⟩
    traj.x k ∈ Z_k.toSet ∧
      traj.x k ∈ Set.Icc (zonotopeLowerBound Z_k) (zonotopeUpperBound Z_k) := by
  refine theorem2_zonotope_enclosure_reduced q hxHat0 hSig k fun m hm ↦ ?_
  have hsub := centeredZonotope_subset_Icc
    (⟨observerState sys obs traj m,
      (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q m).2⟩ :
      Convex.CenteredZonotope (Fin n_x) _)
  exact ⟨fun x hx ↦ (hJac_Icc m hm).1 x (hsub hx), fun x hx ↦ (hJac_Icc m hm).2 x (hsub hx)⟩

/-- Global bounded-Jacobian specialization of Theorem 2: when `HasBoundedJacobianOn sys.f Set.univ
J_int`, the constant interval matrix `J_int` satisfies the step Jacobian enclosure at every step. -/
theorem theorem2_zonotope_enclosure_of_global_jacobian {n_x n_y n_u n_w n_v : ℕ}
    {sys : NonlinearPlant (Fin n_x) (Fin n_y) (Fin n_u) (Fin n_w) (Fin n_v)}
    {obs : ObserverDesign (Fin n_x) (Fin n_y)}
    {traj : PlantTrajectory sys} {p₀ x0_bar : EuclideanSpace ℝ (Fin n_x)}
    {w_bar : EuclideanSpace ℝ (Fin n_w)} {v_bar : EuclideanSpace ℝ (Fin n_v)}
    {J_int : NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)}
    (hJac_univ : HasBoundedJacobianOn sys.f Set.univ J_int)
    (q : ℕ) (hxHat0 : obs.xHat0 = p₀)
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar) (k : ℕ) :
    let M_k := (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar (fun _ ↦ J_int) q k).2
    let Z_k : Convex.CenteredZonotope (Fin n_x) _ := ⟨observerState sys obs traj k, M_k⟩
    traj.x k ∈ Z_k.toSet ∧
      traj.x k ∈ Set.Icc (zonotopeLowerBound Z_k) (zonotopeUpperBound Z_k) :=
  theorem2_zonotope_enclosure_reduced q hxHat0 hSig k fun _ _ ↦
    ⟨fun x _ ↦ hJac_univ.1 x trivial, fun x _ ↦ hJac_univ.2 x trivial⟩

end RecursiveTheorem2

/-! ### 3. Section 3.3: Comprehensive Interval Fusion and Uncertain Linear Systems -/

section ComprehensiveAndRemark2

lemma comprehensiveLowerBound_def {n_x : Type*}
    (xLo_p xLo_z : EuclideanSpace ℝ n_x) :
    comprehensiveLowerBound xLo_p xLo_z =
      WithLp.toLp 2 (fun i : n_x ↦ max (xLo_p.ofLp i) (xLo_z.ofLp i)) := rfl

lemma comprehensiveUpperBound_def {n_x : Type*}
    (xHi_p xHi_z : EuclideanSpace ℝ n_x) :
    comprehensiveUpperBound xHi_p xHi_z =
      WithLp.toLp 2 (fun i : n_x ↦ min (xHi_p.ofLp i) (xHi_z.ofLp i)) := rfl

@[simp, grind =] lemma ofLp_comprehensiveLowerBound {n_x : Type*}
    (xLo_p xLo_z : EuclideanSpace ℝ n_x) (i : n_x) :
    (comprehensiveLowerBound xLo_p xLo_z).ofLp i = max (xLo_p.ofLp i) (xLo_z.ofLp i) := rfl

@[simp, grind =] lemma ofLp_comprehensiveUpperBound {n_x : Type*}
    (xHi_p xHi_z : EuclideanSpace ℝ n_x) (i : n_x) :
    (comprehensiveUpperBound xHi_p xHi_z).ofLp i = min (xHi_p.ofLp i) (xHi_z.ofLp i) := rfl

/-- When the two input interval boxes overlap (`xLo_p ≤ xHi_p`, `xLo_z ≤ xHi_z`, `xLo_p ≤ xHi_z`,
and `xLo_z ≤ xHi_p`), the comprehensive lower bound is entrywise at most the comprehensive upper
bound (`\label{eq57}`). -/
theorem comprehensiveLowerBound_le_comprehensiveUpperBound {n_x : Type*}
    {xLo_p xHi_p xLo_z xHi_z : EuclideanSpace ℝ n_x}
    (hp : xLo_p ≤ xHi_p) (hz : xLo_z ≤ xHi_z)
    (hpz : xLo_p ≤ xHi_z) (hzp : xLo_z ≤ xHi_p) :
    comprehensiveLowerBound xLo_p xLo_z ≤ comprehensiveUpperBound xHi_p xHi_z := by
  intro i
  change max (xLo_p.ofLp i) (xLo_z.ofLp i) ≤ min (xHi_p.ofLp i) (xHi_z.ofLp i)
  exact max_le (le_min (hp i) (hpz i)) (le_min (hzp i) (hz i))

/-- Exact box-intersection identity `[x̲_k, x̅_k] = [x̲_k^p, x̅_k^p] ∩ [x̲_k^z, x̅_k^z]`. -/
theorem comprehensive_Icc_eq_inter {n_x : Type*}
    (xLo_p xHi_p xLo_z xHi_z : EuclideanSpace ℝ n_x) :
    Set.Icc (comprehensiveLowerBound xLo_p xLo_z) (comprehensiveUpperBound xHi_p xHi_z) =
      Set.Icc xLo_p xHi_p ∩ Set.Icc xLo_z xHi_z := by
  ext x
  simp only [Set.mem_Icc, Set.mem_inter_iff]
  change (∀ i, max (xLo_p.ofLp i) (xLo_z.ofLp i) ≤ x.ofLp i) ∧
      (∀ i, x.ofLp i ≤ min (xHi_p.ofLp i) (xHi_z.ofLp i)) ↔
      ((∀ i, xLo_p.ofLp i ≤ x.ofLp i) ∧ (∀ i, x.ofLp i ≤ xHi_p.ofLp i)) ∧
      ((∀ i, xLo_z.ofLp i ≤ x.ofLp i) ∧ (∀ i, x.ofLp i ≤ xHi_z.ofLp i))
  simp only [max_le_iff, le_min_iff, forall_and]
  tauto

/-- **Comprehensive Interval Estimation Theorem** (`\label{eq57}`): Fusing the offline
peak-to-peak bounds (`Theorem 1`) and online zonotopic bounds (`Theorem 2`) encloses `x_k` inside
`[x̲_k, x̅_k] = [x̲_k^p, x̅_k^p] ∩ [x̲_k^z, x̅_k^z]`, strictly tighter than either bound alone. -/
theorem mem_Icc_comprehensiveBounds {n_x n_y n_u n_w n_v : ℕ}
    {sys : NonlinearPlant (Fin n_x) (Fin n_y) (Fin n_u) (Fin n_w) (Fin n_v)}
    {obs : ObserverDesign (Fin n_x) (Fin n_y)}
    {traj : PlantTrajectory sys} {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {J_int : NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)} {lam a b γ μ_w μ_v : ℝ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {W : Matrix (Fin n_x) (Fin n_y) ℝ}
    {U : Matrix (Fin n_x) (Fin n_x) ℝ}
    {p₀ x0_bar : EuclideanSpace ℝ (Fin n_x)}
    {w_bar : EuclideanSpace ℝ (Fin n_w)} {v_bar : EuclideanSpace ℝ (Fin n_v)}
    {A_int : ℕ → NumericalAnalysis.IntervalMatrix (Fin n_x) (Fin n_x)} (q : ℕ)
    (hxHat0 : obs.xHat0 = p₀)
    (hX : Convex ℝ X) (hJac : HasBoundedJacobianOn sys.f X J_int)
    (hSig : HasBoundedSignals traj.w traj.v (traj.x 0) p₀ x0_bar w_bar v_bar)
    (hFeas : ObserverFeasibleLMI sys J_int lam a b γ μ_w μ_v P W U)
    (hL : obs.L = P⁻¹ * W)
    (k : ℕ)
    (hJac_seq : ∀ m < k, HasBoundedJacobianOn sys.f
      (⟨observerState sys obs traj m,
        (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q m).2⟩ :
        Convex.CenteredZonotope (Fin n_x) _).toSet
      (A_int m))
    (h_in_X : ∀ m < k, traj.x m ∈ X ∧ observerState sys obs traj m ∈ X) :
    let φ := peakErrorRadius lam μ_w μ_v P (estimationError sys obs traj 0) w_bar v_bar k
    let xLo_p := offlineLowerBound (observerState sys obs traj k) φ
    let xHi_p := offlineUpperBound (observerState sys obs traj k) φ
    let M_k := (zonotopeGenReducedSeq sys obs x0_bar w_bar v_bar A_int q k).2
    let Z_k : Convex.CenteredZonotope (Fin n_x) _ := ⟨observerState sys obs traj k, M_k⟩
    let xLo_z := zonotopeLowerBound Z_k
    let xHi_z := zonotopeUpperBound Z_k
    traj.x k ∈ Set.Icc
      (comprehensiveLowerBound xLo_p xLo_z)
      (comprehensiveUpperBound xHi_p xHi_z) := by
  intro φ xLo_p xHi_p M_k Z_k xLo_z xHi_z
  rw [comprehensive_Icc_eq_inter]
  refine ⟨mem_Icc_offlineBounds hX hJac hSig hFeas hL k h_in_X, ?_⟩
  exact (theorem2_zonotope_enclosure_reduced q hxHat0 hSig k hJac_seq).2

/-- **Remark 2 (Jacobian enclosure for uncertain linear drift)**: An uncertain linear drift
`f(x) = ΔA x` with `J_int.mem ΔA` satisfies `HasBoundedJacobianOn f Set.univ J_int` automatically
with constant Jacobian `ΔA`. -/
theorem remark2_uncertain_linear_hasBoundedJacobianOn {n_x : Type*}
    [Fintype n_x] [DecidableEq n_x]
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {ΔA : Matrix n_x n_x ℝ}
    (hΔA : J_int.mem ΔA) :
    HasBoundedJacobianOn (fun x : EuclideanSpace ℝ n_x ↦ mulVecEuclidean ΔA x)
      Set.univ J_int := by
  refine ⟨fun x _ ↦ differentiable_linear_mulVec ΔA x, fun x _ ↦ ?_⟩
  change J_int.mem (jacobianMatrix (fun y : EuclideanSpace ℝ n_x ↦ WithLp.toLp 2 (ΔA *ᵥ y.ofLp)) x)
  rw [jacobianMatrix_linear]
  exact hΔA

/-- **Remark 2 (Input-to-state stability for uncertain linear systems)**: For an uncertain linear
plant `x_{k+1} = (A_hat + ΔA) x_k + B u_k + D₁ w_k`, `y_k = C x_k + D₂ v_k` with `J_int.mem ΔA`
written in standard form with `sys.A = A_hat` and `sys.f x = mulVecEuclidean ΔA x`, feasibility of
`ObserverFeasibleLMI` for `(A_hat, C, D₁, D₂)` over `J_int` ensures global discrete-time
input-to-state stability (`Dynamics.HasDiscreteISS errStep 0`) of the estimation error dynamics
driven by `(w_k, v_k)` for arbitrary control sequences `u_k`. -/
theorem remark2_uncertain_linear_plant_iss {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Finite n_u] [Fintype n_w] [Fintype n_v]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (A_hat : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ)
    (C : Matrix n_y n_x ℝ) (D₁ : Matrix n_x n_w ℝ) (D₂ : Matrix n_y n_v ℝ)
    {J_int : NumericalAnalysis.IntervalMatrix n_x n_x} {ΔA : Matrix n_x n_x ℝ}
    (hΔA : J_int.mem ΔA)
    {lam a b γ μ_w μ_v : ℝ} {P : Matrix n_x n_x ℝ}
    {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    (hFeas : ObserverFeasibleLMI
      ⟨A_hat, B, C, D₁, D₂, fun x ↦ mulVecEuclidean ΔA x⟩
      J_int lam a b γ μ_w μ_v P W U)
    (u : ℕ → EuclideanSpace ℝ n_u) :
    let L : Matrix n_x n_y ℝ := P⁻¹ * W
    let errStep : EuclideanSpace ℝ n_x → EuclideanSpace ℝ (n_w ⊕ n_v) →
        EuclideanSpace ℝ n_x :=
      fun e wv ↦
        mulVecEuclidean (A_hat + ΔA - L * C) e +
          mulVecEuclidean D₁ (WithLp.toLp 2 (wv.ofLp ∘ Sum.inl)) -
          mulVecEuclidean (L * D₂) (WithLp.toLp 2 (wv.ofLp ∘ Sum.inr))
    Dynamics.HasDiscreteISS errStep 0 := by
  intro L errStep
  let _ : Fintype n_u := Fintype.ofFinite n_u
  let sys : NonlinearPlant n_x n_y n_u n_w n_v :=
    ⟨A_hat, B, C, D₁, D₂, fun x ↦ mulVecEuclidean ΔA x⟩
  let obs : ObserverDesign n_x n_y := ⟨L, 0⟩
  have hJac : HasBoundedJacobianOn sys.f Set.univ J_int :=
    remark2_uncertain_linear_hasBoundedJacobianOn hΔA
  obtain ⟨β, γ_iss, hβ, hγ, hiss⟩ :=
    theorem1_input_to_state_stable convex_univ hJac hFeas
  rw [Dynamics.hasDiscreteISS_iff]
  refine ⟨β, γ_iss, ?_⟩
  rw [Dynamics.isDiscreteISSAt_iff]
  refine ⟨hβ, hγ, fun e₀ wv hbdd k ↦ ?_⟩
  let wSeq : ℕ → EuclideanSpace ℝ n_w := fun t ↦ WithLp.toLp 2 ((wv t).ofLp ∘ Sum.inl)
  let vSeq : ℕ → EuclideanSpace ℝ n_v := fun t ↦ WithLp.toLp 2 ((wv t).ofLp ∘ Sum.inr)
  let xSeq : ℕ → EuclideanSpace ℝ n_x :=
    Nat.rec e₀ fun t xt ↦
      mulVecEuclidean sys.A xt + mulVecEuclidean sys.B (u t) +
        sys.f xt + mulVecEuclidean sys.D₁ (wSeq t)
  let traj : PlantTrajectory sys :=
    { x := xSeq
      y := fun t ↦ mulVecEuclidean sys.C (xSeq t) + mulVecEuclidean sys.D₂ (vSeq t)
      u := u
      w := wSeq
      v := vSeq
      state_step := fun _ ↦ rfl
      output_eq := fun _ ↦ rfl }
  have herr_eq : ∀ t : ℕ,
      estimationError sys obs traj t =
        PaperLib.Dynamics.stateRollout (fun _ x u ↦ errStep x u) e₀ wv t := by
    intro t
    induction t with
    | zero =>
      rw [estimationError_def, observerState_zero, PaperLib.Dynamics.stateRollout_zero]
      change e₀ - 0 = e₀
      exact sub_zero e₀
    | succ t ih =>
      have hf_eq : sys.f (traj.x t) - sys.f (observerState sys obs traj t) =
          mulVecEuclidean ΔA (estimationError sys obs traj t) :=
        (map_sub (mulVecEuclidean ΔA) (traj.x t) (observerState sys obs traj t)).symm
      rw [estimationError_succ, hf_eq, PaperLib.Dynamics.stateRollout_succ, ih]
      ext i
      simp only [errStep, sys, obs, traj, wSeq, vSeq, WithLp.ofLp_sub, WithLp.ofLp_add,
        Pi.sub_apply, Pi.add_apply, ofLp_mulVecEuclidean, Matrix.sub_mulVec, Matrix.add_mulVec]
      ring
  have hwv_eq : (fun t ↦ WithLp.toLp 2 (Sum.elim (traj.w t).ofLp (traj.v t).ofLp)) = wv := by
    funext t
    ext (i | j) <;> rfl
  have hbound := hiss obs traj k rfl (fun _ _ ↦ ⟨trivial, trivial⟩)
  rw [herr_eq k, herr_eq 0, PaperLib.Dynamics.stateRollout_zero, hwv_eq] at hbound
  have hsup_nonneg : 0 ≤ sSup (Set.range fun s ↦ ‖wv s‖) :=
    (norm_nonneg (wv 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hdist_le : disturbanceSup wv k ≤ sSup (Set.range fun s ↦ ‖wv s‖) :=
    disturbanceSup_le wv hsup_nonneg fun τ _ ↦ le_csSup hbdd ⟨τ, rfl⟩
  have hγ_le : γ_iss (disturbanceSup wv k) ≤ γ_iss (sSup (Set.range fun s ↦ ‖wv s‖)) :=
    hγ.strictMonoOn.monotoneOn (disturbanceSup_nonneg wv k) hsup_nonneg hdist_le
  rw [sub_zero, sub_zero]
  exact hbound.trans (add_le_add le_rfl hγ_le)

end ComprehensiveAndRemark2

end Papers.arxiv_2509_16000

