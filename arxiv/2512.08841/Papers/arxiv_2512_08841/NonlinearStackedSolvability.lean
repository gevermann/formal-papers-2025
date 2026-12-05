module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukthesh Mahadev, Marc Gerritsma,
   "Space-time discretization for barotropic flow stemming from a multisymplectic variational
   formulation", arXiv:2512.08841 (v1), https://arxiv.org/abs/2512.08841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08841.LagrangianContinuum
public import Papers.arxiv_2512_08841.SpaceTimeBasis
public import Papers.arxiv_2512_08841.AlgebraicReduction
public import Papers.arxiv_2512_08841.NonzeroPressureSolvability
public import Papers.arxiv_2512_08841.NonlinearPressureSolvability
public import Papers.arxiv_2512_08841.ConservationLaws
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Multi-Slab Nonlinear Pressure-Coupled Solvability and Conservation

This module formalizes (under standard Lean axioms) multi-slab nonlinear pressure-coupled
`IsTimeStackedSolution` existence, uniform Jacobian determinant bounds, exact linear and angular
momentum conservation, and slab-wise uniqueness for `C^1` and small-stiffness barotropic pressure
laws from Mukthesh Mahadev and Marc Gerritsma, *"Space-time discretization for barotropic flow
stemming from a multisymplectic variational formulation"*, `arXiv:2512.08841v1` (Sections 5.3,
5.4, 6.1–6.2, and 7.1), building on single-slab Picard/Banach contraction
(`NonlinearPressureSolvability`) and inductive multi-slab conservation (`ConservationLaws`).

## Main declarations

- `exists_nonlinear_isTimeStackedSolution_local`: multi-slab nonlinear pressure-coupled
  `IsTimeStackedSolution` existence, Jacobian bounds, linear/angular momentum conservation, and
  slab-wise uniqueness for any `C^1` pressure law `P_law : (0, ∞) → ℝ`.
- `exists_nonlinear_isTimeStackedSolution_of_small_stiffness`: fixed-`ρ₀` multi-slab nonlinear
  pressure-coupled `IsTimeStackedSolution` well-posedness and conservation in the small-stiffness
  regime around `P_law 1 = 0`.
-/

namespace Papers.arxiv_2512_08841

open Matrix Set
open scoped BigOperators NNReal

public section

private lemma norm_transpose_temporalTraceFinal_mulVec_le {N Nt : ℕ}
    (φ : PrimalNodeIdx N Nt → ℝ) : ‖(temporalTraceFinal N Nt)ᵀ *ᵥ φ‖ ≤ ‖φ‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg φ)]
  rintro ⟨i, j⟩
  rw [transpose_temporalTraceFinal_mulVec]
  exact norm_le_pi_norm φ (i, j, Fin.last Nt)

private lemma det_mem_Icc_of_bound {N Nt : ℕ} (hN : 1 ≤ N) (hNt : 1 ≤ Nt)
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    {K_grad : ℝ} (hK1 : 1 ≤ K_grad)
    (hK_grad : ∀ (φx φy : PrimalNodeIdx N Nt → ℝ),
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        |(discreteGrad2DMatrix ξ η τ φx φy x y t) 0 0| ≤ K_grad * ‖φx‖ ∧
        |(discreteGrad2DMatrix ξ η τ φx φy x y t) 0 1| ≤ K_grad * ‖φx‖ ∧
        |(discreteGrad2DMatrix ξ η τ φx φy x y t) 1 0| ≤ K_grad * ‖φy‖ ∧
        |(discreteGrad2DMatrix ξ η τ φx φy x y t) 1 1| ≤ K_grad * ‖φy‖)
    {φ0_x φ0_y : SpatialNodeIdx N → ℝ} {φx φy : PrimalNodeIdx N Nt → ℝ}
    (hφx_eq : φx = constTimeTrace φ0_x + forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φx))
    (hφy_eq : φy = constTimeTrace φ0_y + forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φy))
    (hx : ‖φ0_x - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤ 1 / (12 * K_grad))
    (hy : ‖φ0_y - (fun p : SpatialNodeIdx N ↦ η p.2)‖ ≤ 1 / (12 * K_grad))
    (hVx : ‖spaceTimeEt N Nt *ᵥ φx‖ ≤ 1 / (12 * K_grad * (Nt : ℝ)))
    (hVy : ‖spaceTimeEt N Nt *ᵥ φy‖ ≤ 1 / (12 * K_grad * (Nt : ℝ))) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ η τ φx φy x y t).det ∧
      (discreteGrad2DMatrix ξ η τ φx φy x y t).det ≤ 3 / 2 := by
  have hNt_pos : (0 : ℝ) < (Nt : ℝ) := Nat.cast_pos.mpr hNt
  have hK_pos : 0 < K_grad := by linarith
  have hhalf : 1 / (12 * K_grad) + 1 / (12 * K_grad) = 1 / (6 * K_grad) := by
    field_simp [hK_pos.ne']; ring
  have hdist : ∀ (φ : PrimalNodeIdx N Nt → ℝ) (φ0 r : SpatialNodeIdx N → ℝ)
      (φ_id : PrimalNodeIdx N Nt → ℝ),
      φ = constTimeTrace φ0 + forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ) →
      (∀ i j k, φ_id (i, j, k) = r (i, j)) → ‖φ0 - r‖ ≤ 1 / (12 * K_grad) →
      ‖spaceTimeEt N Nt *ᵥ φ‖ ≤ 1 / (12 * K_grad * (Nt : ℝ)) → K_grad * ‖φ - φ_id‖ ≤ 1 / 6 := by
    intro φ φ0 r φ_id hφ hφ_id h0 hV
    have hrew : φ - φ_id =
        constTimeTrace (φ0 - r) + forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ) := by
      conv_lhs => rw [hφ]
      ext ⟨i, j, k⟩; simp [hφ_id i j k, constTimeTrace_apply]; ring
    have hNtV : (Nt : ℝ) * ‖spaceTimeEt N Nt *ᵥ φ‖ ≤ 1 / (12 * K_grad) :=
      (mul_le_mul_of_nonneg_left hV hNt_pos.le).trans_eq (by field_simp [hNt_pos.ne'])
    have hle : ‖φ - φ_id‖ ≤ 1 / (6 * K_grad) := by
      rw [hrew]
      exact (norm_add_le _ _).trans ((add_le_add ((norm_constTimeTrace_le _).trans h0)
        ((norm_forwardTimeAntideriv_le _).trans hNtV)).trans_eq hhalf)
    exact (mul_le_mul_of_nonneg_left hle hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  have hKdx := hdist φx φ0_x (fun p ↦ ξ p.1) (fun (i, _, _) ↦ ξ i) hφx_eq (fun _ _ _ ↦ rfl) hx hVx
  have hKdy := hdist φy φ0_y (fun p ↦ η p.2) (fun (_, j, _) ↦ η j) hφy_eq (fun _ _ _ ↦ rfl) hy hVy
  intro x hxI y hyI t htI
  obtain ⟨hid, _⟩ := discreteGrad2DMatrix_const_id hN hξ hη hτ x y t
  have hsub := discreteGrad2DMatrix_sub τ hξ hη φx (fun (i, _, _) ↦ ξ i) φy (fun (_, j, _) ↦ η j)
    x y t
  rw [hid] at hsub
  have hb := hK_grad (φx - (fun (i, _, _) ↦ ξ i : PrimalNodeIdx N Nt → ℝ))
    (φy - (fun (_, j, _) ↦ η j : PrimalNodeIdx N Nt → ℝ)) x hxI y hyI t htI
  rw [hsub] at hb
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 by simp,
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 by simp, sub_zero] at hb
  exact (det_near_id_bounds _ (hb.1.trans hKdx) (hb.2.1.trans hKdx)
    (hb.2.2.1.trans hKdy) (hb.2.2.2.trans hKdy)).1

private lemma single_slab_step_bounds {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) {C_pk : ℝ} (hC_pk : 0 ≤ C_pk)
    (hD_bound : ∀ (Pw : ℝ → ℝ → ℝ → ℝ) (δ : ℝ),
      (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |Pw x y t| ≤ δ) →
      ∀ u v : PrimalNodeIdx N Nt, |discretePKMatrix ξ η τ Pw u v| ≤ C_pk * δ)
    {R M_P K_φ : ℝ} (hR0 : 0 ≤ R) (hMP0 : 0 ≤ M_P) (Pw : ℝ → ℝ → ℝ → ℝ)
    (hPw : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |Pw x y t| ≤ M_P)
    {ax ay bx by_ : SpatialNodeIdx N → ℝ}
    (hKx : ‖ax - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ +
      ‖fun p : SpatialNodeIdx N ↦ ξ p.1‖ + (Nt : ℝ) * R ≤ K_φ)
    (hKy : ‖ay - (fun p : SpatialNodeIdx N ↦ η p.2)‖ +
      ‖fun p : SpatialNodeIdx N ↦ η p.2‖ + (Nt : ℝ) * R ≤ K_φ)
    {πx πy : TauEdgeIdx N Nt → ℝ} {φx φy : PrimalNodeIdx N Nt → ℝ}
    {πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hmem : (spaceTimeEt N Nt *ᵥ φx, spaceTimeEt N Nt *ᵥ φy) ∈
      Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R)
    (hsol : IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw ax ay bx by_
      πx πy φx φy πhat1_x πhat1_y) :
    let C_step : ℝ :=
      ((Nt + 1 : ℕ) : ℝ) * (Fintype.card (PrimalNodeIdx N Nt) : ℝ) * C_pk * K_φ
    ‖(temporalTraceFinal N Nt)ᵀ *ᵥ φx - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤
      ‖ax - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ + (Nt : ℝ) * R ∧
    ‖(temporalTraceFinal N Nt)ᵀ *ᵥ φy - (fun p : SpatialNodeIdx N ↦ η p.2)‖ ≤
      ‖ay - (fun p : SpatialNodeIdx N ↦ η p.2)‖ + (Nt : ℝ) * R ∧
    ‖πhat1_x‖ ≤ ‖bx‖ + C_step * M_P ∧ ‖πhat1_y‖ ≤ ‖by_‖ + C_step * M_P := by
  dsimp only
  let C_step : ℝ := ((Nt + 1 : ℕ) : ℝ) * (Fintype.card (PrimalNodeIdx N Nt) : ℝ) * C_pk * K_φ
  have hKφ0 : 0 ≤ K_φ :=
    (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) hR0)).trans hKx
  have hC_step0 : 0 ≤ C_step := by positivity
  obtain ⟨_, _, _, hφx, hφy, hπ1x, hπ1y⟩ :=
    (reducedSpaceTime_iff_isDiscreteSpaceTimeSolution hρ hξ hη hτ Pw ax ay bx by_
      πx πy φx φy πhat1_x πhat1_y).mp hsol
  have hV : ‖spaceTimeEt N Nt *ᵥ φx‖ ≤ R ∧ ‖spaceTimeEt N Nt *ᵥ φy‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using hmem
  have htr : ∀ (φ : PrimalNodeIdx N Nt → ℝ) (a r : SpatialNodeIdx N → ℝ),
      φ = constTimeTrace a + forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ) →
      ‖spaceTimeEt N Nt *ᵥ φ‖ ≤ R →
      ‖(temporalTraceFinal N Nt)ᵀ *ᵥ φ - r‖ ≤ ‖a - r‖ + (Nt : ℝ) * R := by
    intro φ a r hφ hV_le
    have hrew : (temporalTraceFinal N Nt)ᵀ *ᵥ φ - r =
        (a - r) + (temporalTraceFinal N Nt)ᵀ *ᵥ
          forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ) := by
      conv_lhs => rw [hφ, Matrix.mulVec_add, transpose_temporalTraceFinal_mulVec_constTimeTrace]
      rw [add_sub_right_comm]
    rw [hrew]
    exact (norm_add_le _ _).trans (add_le_add_right ((norm_transpose_temporalTraceFinal_mulVec_le
      _).trans ((norm_forwardTimeAntideriv_le _).trans
        (mul_le_mul_of_nonneg_left hV_le (Nat.cast_nonneg Nt)))) _)
  have hφn : ∀ (φ : PrimalNodeIdx N Nt → ℝ) (a r : SpatialNodeIdx N → ℝ),
      φ = constTimeTrace a + forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ) →
      ‖spaceTimeEt N Nt *ᵥ φ‖ ≤ R → ‖a - r‖ + ‖r‖ + (Nt : ℝ) * R ≤ K_φ → ‖φ‖ ≤ K_φ := by
    intro φ a r hφ hV_le hK
    conv_lhs => rw [hφ]
    calc ‖constTimeTrace a + forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ)‖
        ≤ ‖constTimeTrace a‖ + ‖forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ)‖ :=
          norm_add_le _ _
      _ ≤ ‖a‖ + (Nt : ℝ) * ‖spaceTimeEt N Nt *ᵥ φ‖ :=
          add_le_add (norm_constTimeTrace_le _) (norm_forwardTimeAntideriv_le _)
      _ = ‖(a - r) + r‖ + (Nt : ℝ) * ‖spaceTimeEt N Nt *ᵥ φ‖ := by simp
      _ ≤ (‖a - r‖ + ‖r‖) + (Nt : ℝ) * R :=
          add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left hV_le (Nat.cast_nonneg Nt))
      _ ≤ K_φ := hK
  have hsum_le : ∀ (φ : PrimalNodeIdx N Nt → ℝ), ‖φ‖ ≤ K_φ → ∀ idx : SpatialNodeIdx N,
      |∑ k : Fin (Nt + 1), (discretePKMatrix ξ η τ Pw *ᵥ φ) (idx.1, idx.2, k)| ≤ C_step * M_P := by
    intro φ hφ_le idx
    have hmul : ‖discretePKMatrix ξ η τ Pw *ᵥ φ‖ ≤
        (Fintype.card (PrimalNodeIdx N Nt) : ℝ) * (C_pk * M_P) * K_φ :=
      (matrix_mulVec_norm_le_of_entry _ (C_pk * M_P) (hD_bound Pw M_P hPw)
        (mul_nonneg hC_pk hMP0) φ).trans (mul_le_mul_of_nonneg_left hφ_le (by positivity))
    calc |∑ k : Fin (Nt + 1), (discretePKMatrix ξ η τ Pw *ᵥ φ) (idx.1, idx.2, k)|
        ≤ ∑ k : Fin (Nt + 1), |(discretePKMatrix ξ η τ Pw *ᵥ φ) (idx.1, idx.2, k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (Nt + 1), (Fintype.card (PrimalNodeIdx N Nt) : ℝ) * (C_pk * M_P) * K_φ :=
          Finset.sum_le_sum fun k _ ↦ ((Real.norm_eq_abs _).symm.trans_le
            (norm_le_pi_norm (discretePKMatrix ξ η τ Pw *ᵥ φ) (idx.1, idx.2, k))).trans hmul
      _ = C_step * M_P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_step]
          ring
  have hπ1x_le : ‖πhat1_x‖ ≤ ‖bx‖ + C_step * M_P := by
    rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg bx) (mul_nonneg hC_step0 hMP0))]
    intro idx; rw [hπ1x, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_
      (hsum_le φy (hφn φy ay _ hφy hV.2 hKy) idx))
    simpa [Real.norm_eq_abs] using norm_le_pi_norm bx idx
  have hπ1y_le : ‖πhat1_y‖ ≤ ‖by_‖ + C_step * M_P := by
    rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg by_) (mul_nonneg hC_step0 hMP0))]
    intro idx; rw [hπ1y, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_
      (hsum_le φx (hφn φx ax _ hφx hV.1 hKx) idx))
    simpa [Real.norm_eq_abs] using norm_le_pi_norm by_ idx
  exact ⟨htr φx ax _ hφx hV.1, htr φy ay _ hφy hV.2, hπ1x_le, hπ1y_le⟩

private lemma exists_nonlinear_isTimeStackedSolution_picard {N Nt : ℕ}
    (hN : 1 ≤ N) (hNt : 1 ≤ Nt) {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (K : ℕ) :
    ∃ R > (0 : ℝ), ∃ δ_φ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C_step ≥ (0 : ℝ),
      ∀ {ρ₀ : ℝ}, 0 < ρ₀ → ∀ (P_law : ℝ → ℝ) (M_P : ℝ) (L_P : ℝ≥0),
        (∀ J ∈ Icc (1 / 2 : ℝ) (3 / 2), |P_law J| ≤ M_P) →
        LipschitzOnWith L_P P_law (Icc (1 / 2 : ℝ) (3 / 2)) →
        ∀ (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ),
          ‖φ0_x - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤ δ_φ →
          ‖φ0_y - (fun p : SpatialNodeIdx N ↦ η p.2)‖ ≤ δ_φ →
          C₀ * (M_P + (‖πhat0_x‖ + (K : ℝ) * C_step * M_P) +
            (‖πhat0_y‖ + (K : ℝ) * C_step * M_P)) ≤ ρ₀ * R →
          C₁ * (M_P + (L_P : ℝ)) ≤ ρ₀ →
          ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
            (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
            IsTimeStackedSolution ξ η τ ρ₀
              (fun m x y t ↦ P_law (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det)
              φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y K ∧
            (∀ m : ℕ, m ≤ K →
              (spaceTimeEt N Nt *ᵥ φx m, spaceTimeEt N Nt *ᵥ φy m) ∈
                Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R ∧
              (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
                (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det ∧
                (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det ≤ 3 / 2)) ∧
            ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
              IsTimeStackedSolution ξ η τ ρ₀
                (fun m x y t ↦ P_law (discreteGrad2DMatrix ξ η τ (φx' m) (φy' m) x y t).det)
                φ0_x φ0_y πhat0_x πhat0_y πx' πy' φx' φy' πhat1_x' πhat1_y' K →
              (∀ m : ℕ, m ≤ K →
                (spaceTimeEt N Nt *ᵥ φx' m, spaceTimeEt N Nt *ᵥ φy' m) ∈
                  Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R) →
              ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧
                φy' m = φy m ∧ πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m := by
  classical
  obtain ⟨R₀, hR₀, δ_φ₀, hδφ₀, C₀, hC₀, C₁, hC₁, hpicard⟩ :=
    existsUnique_nonlinear_isDiscreteSpaceTimeSolution_picard hN hNt hξ hη hτ
  obtain ⟨K_grad, hK1, hK_grad⟩ := exists_discreteGrad2DMatrix_entry_bound τ hξ hη
  obtain ⟨C_pk, hC_pk, hD_bound⟩ := exists_discretePKMatrix_entry_bound ξ η τ
  let ξ_sp : SpatialNodeIdx N → ℝ := fun p ↦ ξ p.1
  let η_sp : SpatialNodeIdx N → ℝ := fun p ↦ η p.2
  have hNt_pos : (0 : ℝ) < (Nt : ℝ) := Nat.cast_pos.mpr hNt
  have hK_pos : 0 < K_grad := by linarith
  let δ_φ_full : ℝ := min δ_φ₀ (1 / (12 * K_grad))
  have hδ_full : 0 < δ_φ_full := lt_min hδφ₀ (by positivity)
  let δ_φ : ℝ := δ_φ_full / 2
  let R : ℝ :=
    min R₀ (min (1 / (12 * K_grad * (Nt : ℝ))) (δ_φ_full / (2 * ((K + 1 : ℕ) : ℝ) * (Nt : ℝ))))
  have hR_pos : 0 < R := lt_min hR₀ (lt_min (by positivity) (by positivity))
  have hR_R₀ : R ≤ R₀ := min_le_left _ _
  have hR_det : R ≤ 1 / (12 * K_grad * (Nt : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have ha_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) * (Nt : ℝ) := by positivity
  have haR : ((K + 1 : ℕ) : ℝ) * ((Nt : ℝ) * R) ≤ δ_φ := by
    have h1 : R ≤ δ_φ_full / (2 * (((K + 1 : ℕ) : ℝ) * (Nt : ℝ))) := by
      have h' : R ≤ δ_φ_full / (2 * ((K + 1 : ℕ) : ℝ) * (Nt : ℝ)) :=
        (min_le_right R₀ _).trans (min_le_right (1 / (12 * K_grad * (Nt : ℝ))) _)
      rwa [mul_assoc] at h'
    calc ((K + 1 : ℕ) : ℝ) * ((Nt : ℝ) * R)
        = (((K + 1 : ℕ) : ℝ) * (Nt : ℝ)) * R := by ring
      _ ≤ (((K + 1 : ℕ) : ℝ) * (Nt : ℝ)) * (δ_φ_full / (2 * (((K + 1 : ℕ) : ℝ) * (Nt : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1 ha_pos.le
      _ = δ_φ := by dsimp only [δ_φ]; field_simp [ha_pos.ne']
  let K_φ : ℝ := max ‖ξ_sp‖ ‖η_sp‖ + δ_φ_full + (Nt : ℝ) * R
  let C_step : ℝ := ((Nt + 1 : ℕ) : ℝ) * (Fintype.card (PrimalNodeIdx N Nt) : ℝ) * C_pk * K_φ
  have hKφ0 : 0 ≤ K_φ := by
    have h0 : 0 ≤ max ‖ξ_sp‖ ‖η_sp‖ := le_max_of_le_left (norm_nonneg _); positivity
  have hC_step0 : 0 ≤ C_step := by positivity
  refine ⟨R, hR_pos, δ_φ, by positivity, C₀, hC₀, C₁, hC₁, C_step, hC_step0, ?_⟩
  intro ρ₀ hρ P_law M_P L_P hMP hLipP φ0_x φ0_y πhat0_x πhat0_y hφ0x hφ0y hC0_init hC1
  have hMP0 : 0 ≤ M_P := (abs_nonneg _).trans (hMP (1 / 2) ⟨le_rfl, by norm_num⟩)
  let State := (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
    (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
    (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ)
  let cond : (SpatialNodeIdx N → ℝ) → (SpatialNodeIdx N → ℝ) →
      (SpatialNodeIdx N → ℝ) → (SpatialNodeIdx N → ℝ) → Prop := fun ax ay bx by_ ↦
    ‖ax - ξ_sp‖ ≤ δ_φ_full ∧ ‖ay - η_sp‖ ≤ δ_φ_full ∧ C₀ * (M_P + ‖bx‖ + ‖by_‖) ≤ ρ₀ * R
  let step (ax ay bx by_ : SpatialNodeIdx N → ℝ) : State :=
    if h : cond ax ay bx by_ then
      (hpicard hρ P_law M_P L_P hMP hLipP ⟨hR_pos, hR_R₀⟩ ax ay bx by_
        (h.1.trans (min_le_left _ _)) (h.2.1.trans (min_le_left _ _)) h.2.2 hC1).choose.1
    else (0, 0, 0, 0, 0, 0)
  have hstep_spec : ∀ ax ay bx by_, cond ax ay bx by_ → let s := step ax ay bx by_
      (spaceTimeEt N Nt *ᵥ s.2.2.1, spaceTimeEt N Nt *ᵥ s.2.2.2.1) ∈
        Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R ∧
      IsDiscreteSpaceTimeSolution ξ η τ ρ₀
        (fun x y t ↦ P_law (discreteGrad2DMatrix ξ η τ s.2.2.1 s.2.2.2.1 x y t).det)
        ax ay bx by_ s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ η τ s.2.2.1 s.2.2.2.1 x y t).det ∧
        (discreteGrad2DMatrix ξ η τ s.2.2.1 s.2.2.2.1 x y t).det ≤ 3 / 2) := by
    intro ax ay bx by_ h; simp only [step, h, ↓reduceDIte]
    have hsol := hpicard hρ P_law M_P L_P hMP hLipP ⟨hR_pos, hR_R₀⟩ ax ay bx by_
      (h.1.trans (min_le_left _ _)) (h.2.1.trans (min_le_left _ _)) h.2.2 hC1
    exact ⟨hsol.choose.2, hsol.choose_spec.1⟩
  have hstep_uniq : ∀ ax ay bx by_, cond ax ay bx by_ → ∀ s' : State,
      (spaceTimeEt N Nt *ᵥ s'.2.2.1, spaceTimeEt N Nt *ᵥ s'.2.2.2.1) ∈
        Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R →
      IsDiscreteSpaceTimeSolution ξ η τ ρ₀
        (fun x y t ↦ P_law (discreteGrad2DMatrix ξ η τ s'.2.2.1 s'.2.2.2.1 x y t).det)
        ax ay bx by_ s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2 →
      s' = step ax ay bx by_ := by
    intro ax ay bx by_ h s' hs'_mem hs'_sol; simp only [step, h, ↓reduceDIte]
    have hV' : ‖spaceTimeEt N Nt *ᵥ s'.2.2.1‖ ≤ R ∧ ‖spaceTimeEt N Nt *ᵥ s'.2.2.2.1‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using hs'_mem
    obtain ⟨_, _, _, hφx', hφy', _, _⟩ :=
      (reducedSpaceTime_iff_isDiscreteSpaceTimeSolution hρ hξ hη hτ _ ax ay bx by_
        s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2).mp hs'_sol
    have hdet' := det_mem_Icc_of_bound hN hNt hξ hη hτ hK1 hK_grad hφx' hφy'
      (h.1.trans (min_le_right _ _)) (h.2.1.trans (min_le_right _ _))
      (hV'.1.trans hR_det) (hV'.2.trans hR_det)
    exact congrArg Subtype.val ((hpicard hρ P_law M_P L_P hMP hLipP ⟨hR_pos, hR_R₀⟩ ax ay bx by_
      (h.1.trans (min_le_left _ _)) (h.2.1.trans (min_le_left _ _))
      h.2.2 hC1).choose_spec.2 ⟨s', hs'_mem⟩ ⟨hs'_sol, hdet'⟩)
  let seq : ℕ → State :=
    Nat.rec (step φ0_x φ0_y πhat0_x πhat0_y) fun _ prev ↦
      step ((temporalTraceFinal N Nt)ᵀ *ᵥ prev.2.2.1)
        ((temporalTraceFinal N Nt)ᵀ *ᵥ prev.2.2.2.1) prev.2.2.2.2.1 prev.2.2.2.2.2
  have hseq0 : seq 0 = step φ0_x φ0_y πhat0_x πhat0_y := rfl
  have hseq_succ : ∀ m : ℕ, seq (m + 1) = step ((temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.1)
      ((temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.2.1) (seq m).2.2.2.2.1 (seq m).2.2.2.2.2 :=
    fun _ ↦ rfl
  have hcond0 : cond φ0_x φ0_y πhat0_x πhat0_y := by
    refine ⟨hφ0x.trans (by dsimp only [δ_φ]; linarith),
      hφ0y.trans (by dsimp only [δ_φ]; linarith), ?_⟩
    have hkm : 0 ≤ (K : ℝ) * C_step * M_P := by positivity
    exact (mul_le_mul_of_nonneg_left (by linarith) hC₀.le).trans hC0_init
  have hslab_inv : ∀ ax ay bx by_ : SpatialNodeIdx N → ℝ, cond ax ay bx by_ →
      let s := step ax ay bx by_
      ‖(temporalTraceFinal N Nt)ᵀ *ᵥ s.2.2.1 - ξ_sp‖ ≤ ‖ax - ξ_sp‖ + (Nt : ℝ) * R ∧
      ‖(temporalTraceFinal N Nt)ᵀ *ᵥ s.2.2.2.1 - η_sp‖ ≤ ‖ay - η_sp‖ + (Nt : ℝ) * R ∧
      ‖s.2.2.2.2.1‖ ≤ ‖bx‖ + C_step * M_P ∧ ‖s.2.2.2.2.2‖ ≤ ‖by_‖ + C_step * M_P := by
    intro ax ay bx by_ h
    obtain ⟨hmem, hsol, hdet⟩ := hstep_spec ax ay bx by_ h
    have hPw : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        |P_law (discreteGrad2DMatrix ξ η τ (step ax ay bx by_).2.2.1
          (step ax ay bx by_).2.2.2.1 x y t).det| ≤ M_P :=
      fun x hx y hy t ht ↦ hMP _ (hdet x hx y hy t ht)
    have hKx : ‖ax - ξ_sp‖ + ‖ξ_sp‖ + (Nt : ℝ) * R ≤ K_φ := by
      have h1 := h.1; have h2 : ‖ξ_sp‖ ≤ max ‖ξ_sp‖ ‖η_sp‖ := le_max_left _ _
      dsimp only [K_φ]; linarith
    have hKy : ‖ay - η_sp‖ + ‖η_sp‖ + (Nt : ℝ) * R ≤ K_φ := by
      have h1 := h.2.1; have h2 : ‖η_sp‖ ≤ max ‖ξ_sp‖ ‖η_sp‖ := le_max_right _ _
      dsimp only [K_φ]; linarith
    exact single_slab_step_bounds hρ hξ hη hτ hC_pk hD_bound hR_pos.le hMP0 _ hPw hKx hKy
      hmem hsol
  have hcond_step : ∀ m : ℕ, m < K →
      (‖(temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.1 - ξ_sp‖ ≤
          δ_φ + ((m + 1 : ℕ) : ℝ) * ((Nt : ℝ) * R) ∧
       ‖(temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.2.1 - η_sp‖ ≤
          δ_φ + ((m + 1 : ℕ) : ℝ) * ((Nt : ℝ) * R) ∧
       ‖(seq m).2.2.2.2.1‖ ≤ ‖πhat0_x‖ + ((m + 1 : ℕ) : ℝ) * (C_step * M_P) ∧
       ‖(seq m).2.2.2.2.2‖ ≤ ‖πhat0_y‖ + ((m + 1 : ℕ) : ℝ) * (C_step * M_P)) →
      cond ((temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.1)
        ((temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.2.1)
        (seq m).2.2.2.2.1 (seq m).2.2.2.2.2 := by
    intro m hm ⟨htx_m, hty_m, hpx_m, hpy_m⟩
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ K + 1)
    have hmK : ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm
    have hnr : ((m + 1 : ℕ) : ℝ) * ((Nt : ℝ) * R) ≤ δ_φ :=
      (mul_le_mul_of_nonneg_right hm1 (mul_nonneg hNt_pos.le hR_pos.le)).trans haR
    have hKcm : ((m + 1 : ℕ) : ℝ) * (C_step * M_P) ≤ (K : ℝ) * C_step * M_P :=
      (mul_le_mul_of_nonneg_right hmK (mul_nonneg hC_step0 hMP0)).trans_eq (by ring)
    refine ⟨(htx_m.trans (add_le_add_right hnr δ_φ)).trans_eq (add_halves δ_φ_full),
      (hty_m.trans (add_le_add_right hnr δ_φ)).trans_eq (add_halves δ_φ_full),
      (mul_le_mul_of_nonneg_left (by linarith) hC₀.le).trans hC0_init⟩
  have hinv : ∀ m : ℕ, m ≤ K →
      (spaceTimeEt N Nt *ᵥ (seq m).2.2.1, spaceTimeEt N Nt *ᵥ (seq m).2.2.2.1) ∈
        Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ η τ (seq m).2.2.1 (seq m).2.2.2.1 x y t).det ∧
        (discreteGrad2DMatrix ξ η τ (seq m).2.2.1 (seq m).2.2.2.1 x y t).det ≤ 3 / 2) ∧
      ‖(temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.1 - ξ_sp‖ ≤
        δ_φ + ((m + 1 : ℕ) : ℝ) * ((Nt : ℝ) * R) ∧
      ‖(temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.2.1 - η_sp‖ ≤
        δ_φ + ((m + 1 : ℕ) : ℝ) * ((Nt : ℝ) * R) ∧
      ‖(seq m).2.2.2.2.1‖ ≤ ‖πhat0_x‖ + ((m + 1 : ℕ) : ℝ) * (C_step * M_P) ∧
      ‖(seq m).2.2.2.2.2‖ ≤ ‖πhat0_y‖ + ((m + 1 : ℕ) : ℝ) * (C_step * M_P) := by
    intro m; induction m with
    | zero =>
      intro _; obtain ⟨hmem, _, hdet⟩ := hstep_spec φ0_x φ0_y πhat0_x πhat0_y hcond0
      obtain ⟨htx, hty, hpx, hpy⟩ := hslab_inv φ0_x φ0_y πhat0_x πhat0_y hcond0
      rw [hseq0]; refine ⟨hmem, hdet, ?_, ?_, ?_, ?_⟩
      · simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
          htx.trans (add_le_add_left hφ0x ((Nt : ℝ) * R))
      · simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
          hty.trans (add_le_add_left hφ0y ((Nt : ℝ) * R))
      · simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hpx
      · simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hpy
    | succ m ih =>
      intro hm_succ
      obtain ⟨_, _, htx_m, hty_m, hpx_m, hpy_m⟩ := ih (Nat.le_of_succ_le hm_succ)
      have hcond_succ := hcond_step m hm_succ ⟨htx_m, hty_m, hpx_m, hpy_m⟩
      obtain ⟨hmem, _, hdet⟩ := hstep_spec _ _ _ _ hcond_succ
      obtain ⟨htx, hty, hpx, hpy⟩ := hslab_inv _ _ _ _ hcond_succ
      rw [hseq_succ m]
      have hc1 : (((m + 1 : ℕ) : ℝ) + 1) * ((Nt : ℝ) * R) = ((m + 2 : ℕ) : ℝ) * ((Nt : ℝ) * R) := by
        push_cast; ring
      have hc2 : (((m + 1 : ℕ) : ℝ) + 1) * (C_step * M_P) = ((m + 2 : ℕ) : ℝ) * (C_step * M_P) := by
        push_cast; ring
      exact ⟨hmem, hdet, by linarith, by linarith, by linarith, by linarith⟩
  have hcond_lt : ∀ m : ℕ, m < K → cond ((temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.1)
      ((temporalTraceFinal N Nt)ᵀ *ᵥ (seq m).2.2.2.1) (seq m).2.2.2.2.1 (seq m).2.2.2.2.2 :=
    fun m hm ↦ let ⟨_, _, htx, hty, hpx, hpy⟩ := hinv m hm.le; hcond_step m hm ⟨htx, hty, hpx, hpy⟩
  let πx : ℕ → TauEdgeIdx N Nt → ℝ := fun m ↦ (seq m).1
  let πy : ℕ → TauEdgeIdx N Nt → ℝ := fun m ↦ (seq m).2.1
  let φx : ℕ → PrimalNodeIdx N Nt → ℝ := fun m ↦ (seq m).2.2.1
  let φy : ℕ → PrimalNodeIdx N Nt → ℝ := fun m ↦ (seq m).2.2.2.1
  let πhat1_x : ℕ → SpatialNodeIdx N → ℝ := fun m ↦ (seq m).2.2.2.2.1
  let πhat1_y : ℕ → SpatialNodeIdx N → ℝ := fun m ↦ (seq m).2.2.2.2.2
  have hstack : IsTimeStackedSolution ξ η τ ρ₀
      (fun m x y t ↦ P_law (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det)
      φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y K := by
    rw [isTimeStackedSolution_iff]
    refine ⟨(hstep_spec φ0_x φ0_y πhat0_x πhat0_y hcond0).2.1, fun m hm ↦ ?_⟩
    dsimp only [πx, πy, φx, φy, πhat1_x, πhat1_y]
    rw [hseq_succ m]
    exact (hstep_spec _ _ _ _ (hcond_lt m hm)).2.1
  refine ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack,
    fun m hm ↦ ⟨(hinv m hm).1, (hinv m hm).2.1⟩, ?_⟩
  intro πx' πy' φx' φy' πhat1_x' πhat1_y' hstack' hmem'
  have hiff' := (isTimeStackedSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K).mp hstack'
  have heq_all : ∀ m : ℕ, m ≤ K →
      (πx' m, πy' m, φx' m, φy' m, πhat1_x' m, πhat1_y' m) = seq m := by
    intro m; induction m with
    | zero => intro hm; exact hstep_uniq φ0_x φ0_y πhat0_x πhat0_y hcond0 _ (hmem' 0 hm) hiff'.1
    | succ m ih =>
      intro hm; have hp := ih (Nat.le_of_succ_le hm); have hsol_m := hiff'.2 m hm
      have h1 : φx' m = (seq m).2.2.1 := congrArg (fun t ↦ t.2.2.1) hp
      have h2 : φy' m = (seq m).2.2.2.1 := congrArg (fun t ↦ t.2.2.2.1) hp
      have h3 : πhat1_x' m = (seq m).2.2.2.2.1 := congrArg (fun t ↦ t.2.2.2.2.1) hp
      have h4 : πhat1_y' m = (seq m).2.2.2.2.2 := congrArg (fun t ↦ t.2.2.2.2.2) hp
      rw [h1, h2, h3, h4] at hsol_m; rw [hseq_succ m]
      exact hstep_uniq _ _ _ _ (hcond_lt m hm) _ (hmem' (m + 1) hm) hsol_m
  intro m hm; have h := heq_all m hm
  exact ⟨congrArg (fun t ↦ t.1) h, congrArg (fun t ↦ t.2.1) h,
    congrArg (fun t ↦ t.2.2.1) h, congrArg (fun t ↦ t.2.2.2.1) h,
    congrArg (fun t ↦ t.2.2.2.2.1) h, congrArg (fun t ↦ t.2.2.2.2.2) h⟩

/-- Multi-slab local nonlinear well-posedness and exact conservation for any `C^1` barotropic
pressure law `P_law : (0, ∞) → ℝ`: for any `1 ≤ N`, `1 ≤ Nt`, injective `ξ, η, τ`, and `K : ℕ`,
there exist `R, δ, ρ_min > 0` such that for all `ρ₀ ≥ ρ_min` and initial data within `δ` of the
reference equilibrium, there exists a multi-slab `IsTimeStackedSolution` on `0, ..., K` with
velocities in `closedBall 0 R`, `1 / 2 ≤ det F_h^m ≤ 3 / 2` on `[-1, 1]^3`, exact stacked linear
and angular momentum conservation, and slab-wise uniqueness within `closedBall 0 R`. -/
theorem exists_nonlinear_isTimeStackedSolution_local {N Nt : ℕ}
    (hN : 1 ≤ N) (hNt : 1 ≤ Nt) {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (P_law : ℝ → ℝ) (hP : ContDiffOn ℝ 1 P_law (Ioi 0)) (K : ℕ) :
    ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ ρ_min > (0 : ℝ),
      ∀ {ρ₀ : ℝ}, ρ_min ≤ ρ₀ →
      ∀ (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ),
        ‖φ0_x - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤ δ →
        ‖φ0_y - (fun p : SpatialNodeIdx N ↦ η p.2)‖ ≤ δ →
        ‖πhat0_x‖ ≤ δ → ‖πhat0_y‖ ≤ δ →
        ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
          (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
          IsTimeStackedSolution ξ η τ ρ₀
            (fun m x y t ↦ P_law (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det)
            φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y K ∧
          (∀ m : ℕ, m ≤ K →
            (spaceTimeEt N Nt *ᵥ φx m, spaceTimeEt N Nt *ᵥ φy m) ∈
              Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R ∧
            (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
              (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det ∧
              (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det ≤ 3 / 2)) ∧
          (discreteTotalMomentum ξ η (πhat1_x K) = discreteTotalMomentum ξ η πhat0_x ∧
            discreteTotalMomentum ξ η (πhat1_y K) = discreteTotalMomentum ξ η πhat0_y) ∧
          discreteTotalAngularMomentum ((temporalTraceFinal N Nt)ᵀ *ᵥ φx K)
              ((temporalTraceFinal N Nt)ᵀ *ᵥ φy K) (πhat1_x K) (πhat1_y K) =
            discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y ∧
          ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
            IsTimeStackedSolution ξ η τ ρ₀
              (fun m x y t ↦ P_law (discreteGrad2DMatrix ξ η τ (φx' m) (φy' m) x y t).det)
              φ0_x φ0_y πhat0_x πhat0_y πx' πy' φx' φy' πhat1_x' πhat1_y' K →
            (∀ m : ℕ, m ≤ K →
              (spaceTimeEt N Nt *ᵥ φx' m, spaceTimeEt N Nt *ᵥ φy' m) ∈
                Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R) →
            ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧
              φy' m = φy m ∧ πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m := by
  obtain ⟨R, hR, δ_φ, hδφ, C₀, hC₀, C₁, hC₁, C_step, hC_step, hpicard⟩ :=
    exists_nonlinear_isTimeStackedSolution_picard hN hNt hξ hη hτ K
  have hsub : Icc (1 / 2 : ℝ) (3 / 2) ⊆ Ioi 0 := fun J hJ ↦ show (0 : ℝ) < J by linarith [hJ.1]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP.continuousOn.mono hsub)
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hP.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub)
  let M_P := max M₀ 0; let D_P := max D₀ 0
  have hMP0 : 0 ≤ M_P := le_max_right _ _; have hDP0 : 0 ≤ D_P := le_max_right _ _
  have hM_bound : ∀ J ∈ Icc (1 / 2 : ℝ) (3 / 2), |P_law J| ≤ M_P := fun J hJ ↦ by
    have h := hM₀ J hJ; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hD_bound : ∀ J ∈ Icc (1 / 2 : ℝ) (3 / 2), |deriv P_law J| ≤ D_P := fun J hJ ↦ by
    have h := hD₀ J hJ; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hLipP := lipschitzOn_Icc_of_contDiffOn_Ioi hDP0 hP hD_bound
  let δ := min δ_φ 1
  let ρ_min := max (C₀ * (M_P + 2 * δ + 2 * (K : ℝ) * C_step * M_P) / R) (C₁ * (M_P + D_P)) + 1
  have hδ_pos : 0 < δ := lt_min hδφ zero_lt_one
  have hC1_nn : 0 ≤ C₁ * (M_P + D_P) := mul_nonneg hC₁.le (add_nonneg hMP0 hDP0)
  have hρ_min : 0 < ρ_min := lt_of_le_of_lt (hC1_nn.trans (le_max_right _ _)) (lt_add_one _)
  refine ⟨R, hR, δ, hδ_pos, ρ_min, hρ_min,
    fun {ρ₀} hρ₀ φ0_x φ0_y πhat0_x πhat0_y hx hy hπx hπy ↦ ?_⟩
  have hρ : 0 < ρ₀ := lt_of_lt_of_le hρ_min hρ₀
  have hρ_ge : max (C₀ * (M_P + 2 * δ + 2 * (K : ℝ) * C_step * M_P) / R)
      (C₁ * (M_P + D_P)) ≤ ρ₀ := (le_add_of_nonneg_right zero_le_one).trans hρ₀
  have hc0 : C₀ * (M_P + (‖πhat0_x‖ + (K : ℝ) * C_step * M_P) +
      (‖πhat0_y‖ + (K : ℝ) * C_step * M_P)) ≤ ρ₀ * R :=
    (mul_le_mul_of_nonneg_left (by linarith) hC₀.le).trans
      ((div_le_iff₀ hR).mp ((le_max_left _ _).trans hρ_ge))
  have hc1 : C₁ * (M_P + (D_P.toNNReal : ℝ)) ≤ ρ₀ := by
    rw [Real.coe_toNNReal D_P hDP0]; exact (le_max_right _ _).trans hρ_ge
  obtain ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack, hbounds, huniq⟩ :=
    hpicard hρ P_law M_P D_P.toNNReal hM_bound hLipP φ0_x φ0_y πhat0_x πhat0_y
      (hx.trans (min_le_left _ _)) (hy.trans (min_le_left _ _)) hc0 hc1
  exact ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack, hbounds,
    discrete_linear_momentum_conservation_stacked hNt hρ hξ hη hτ hstack,
    discrete_angular_momentum_conservation_stacked hNt hρ hξ hη hτ hstack, huniq⟩

/-- Multi-slab local nonlinear well-posedness and exact conservation for fixed reference density
`0 < ρ₀` in the small-stiffness regime: for any `1 ≤ N`, `1 ≤ Nt`, injective `ξ, η, τ`,
`0 < ρ₀`, and `K : ℕ`, there exist `R, δ_φ, δ_π, δ_P > 0` such that any `C^1` pressure law
`P_law` with equilibrium gauge normalization `P_law 1 = 0` and `|deriv P_law J| ≤ δ_P` on
`[1 / 2, 3 / 2]`, together with initial data within `(δ_φ, δ_π)` of equilibrium, admits a
multi-slab `IsTimeStackedSolution` on `0, ..., K` with velocities in `closedBall 0 R`,
`1 / 2 ≤ det F_h^m ≤ 3 / 2` on `[-1, 1]^3`, exact stacked linear and angular momentum
conservation, and slab-wise uniqueness within `closedBall 0 R`. -/
theorem exists_nonlinear_isTimeStackedSolution_of_small_stiffness {N Nt : ℕ}
    (hN : 1 ≤ N) (hNt : 1 ≤ Nt)
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (K : ℕ) :
    ∃ R > (0 : ℝ), ∃ δ_φ > (0 : ℝ), ∃ δ_π > (0 : ℝ), ∃ δ_P > (0 : ℝ),
      ∀ (P_law : ℝ → ℝ), ContDiffOn ℝ 1 P_law (Ioi 0) → P_law 1 = 0 →
        (∀ J ∈ Icc (1 / 2 : ℝ) (3 / 2), |deriv P_law J| ≤ δ_P) →
        ∀ (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ),
          ‖φ0_x - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤ δ_φ →
          ‖φ0_y - (fun p : SpatialNodeIdx N ↦ η p.2)‖ ≤ δ_φ →
          ‖πhat0_x‖ ≤ δ_π → ‖πhat0_y‖ ≤ δ_π →
          ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
            (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
            IsTimeStackedSolution ξ η τ ρ₀
              (fun m x y t ↦ P_law (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det)
              φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y K ∧
            (∀ m : ℕ, m ≤ K →
              (spaceTimeEt N Nt *ᵥ φx m, spaceTimeEt N Nt *ᵥ φy m) ∈
                Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R ∧
              (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
                (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det ∧
                (discreteGrad2DMatrix ξ η τ (φx m) (φy m) x y t).det ≤ 3 / 2)) ∧
            (discreteTotalMomentum ξ η (πhat1_x K) = discreteTotalMomentum ξ η πhat0_x ∧
              discreteTotalMomentum ξ η (πhat1_y K) = discreteTotalMomentum ξ η πhat0_y) ∧
            discreteTotalAngularMomentum ((temporalTraceFinal N Nt)ᵀ *ᵥ φx K)
                ((temporalTraceFinal N Nt)ᵀ *ᵥ φy K) (πhat1_x K) (πhat1_y K) =
              discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y ∧
            ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
              IsTimeStackedSolution ξ η τ ρ₀
                (fun m x y t ↦ P_law (discreteGrad2DMatrix ξ η τ (φx' m) (φy' m) x y t).det)
                φ0_x φ0_y πhat0_x πhat0_y πx' πy' φx' φy' πhat1_x' πhat1_y' K →
              (∀ m : ℕ, m ≤ K →
                (spaceTimeEt N Nt *ᵥ φx' m, spaceTimeEt N Nt *ᵥ φy' m) ∈
                  Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R) →
              ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧
                φy' m = φy m ∧ πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m := by
  obtain ⟨R, hR, δ_φ, hδφ, C₀, hC₀, C₁, hC₁, C_step, hC_step, hpicard⟩ :=
    exists_nonlinear_isTimeStackedSolution_picard hN hNt hξ hη hτ K
  let δ_π := (ρ₀ * R) / (4 * C₀)
  let denom : ℝ := 2 * C₀ * (1 + 2 * (K : ℝ) * C_step)
  have hdenom : 0 < denom := by positivity
  let δ_P := min (ρ₀ / (2 * C₁)) ((ρ₀ * R) / denom)
  have hδπ : 0 < δ_π := by positivity
  have hδP : 0 < δ_P := lt_min (by positivity) (by positivity)
  refine ⟨R, hR, δ_φ, hδφ, δ_π, hδπ, δ_P, hδP,
    fun P_law hP hP1 hdP φ0_x φ0_y πhat0_x πhat0_y hx hy hπx hπy ↦ ?_⟩
  have hLipP := lipschitzOn_Icc_of_contDiffOn_Ioi hδP.le hP hdP
  have hM : ∀ J ∈ Icc (1 / 2 : ℝ) (3 / 2), |P_law J| ≤ δ_P := fun J hJ ↦ by
    have hd := hLipP.dist_le_mul J hJ 1 ⟨by norm_num, by norm_num⟩
    rw [Real.dist_eq, hP1, sub_zero, Real.coe_toNNReal δ_P hδP.le, Real.dist_eq] at hd
    exact hd.trans (mul_le_of_le_one_right hδP.le (abs_le.mpr ⟨by linarith [hJ.1],
      by linarith [hJ.2]⟩))
  have hc0 : C₀ * (δ_P + (‖πhat0_x‖ + (K : ℝ) * C_step * δ_P) +
      (‖πhat0_y‖ + (K : ℝ) * C_step * δ_P)) ≤ ρ₀ * R := by
    have hP_le : C₀ * (1 + 2 * (K : ℝ) * C_step) * δ_P ≤ (ρ₀ * R) / 2 := by
      have h1 : δ_P * denom ≤ ρ₀ * R := (le_div_iff₀ hdenom).mp (min_le_right _ _)
      dsimp only [denom] at h1; linarith
    have hx_le : C₀ * ‖πhat0_x‖ ≤ (ρ₀ * R) / 4 :=
      (mul_le_mul_of_nonneg_left hπx hC₀.le).trans_eq (by dsimp only [δ_π]; field_simp [hC₀.ne'])
    have hy_le : C₀ * ‖πhat0_y‖ ≤ (ρ₀ * R) / 4 :=
      (mul_le_mul_of_nonneg_left hπy hC₀.le).trans_eq (by dsimp only [δ_π]; field_simp [hC₀.ne'])
    have hrew : C₀ * (δ_P + (‖πhat0_x‖ + (K : ℝ) * C_step * δ_P) +
        (‖πhat0_y‖ + (K : ℝ) * C_step * δ_P)) =
        C₀ * (1 + 2 * (K : ℝ) * C_step) * δ_P + C₀ * ‖πhat0_x‖ + C₀ * ‖πhat0_y‖ := by ring
    rw [hrew]; linarith
  have hc1 : C₁ * (δ_P + (δ_P.toNNReal : ℝ)) ≤ ρ₀ := by
    rw [Real.coe_toNNReal δ_P hδP.le]
    have hP_le : δ_P * (2 * C₁) ≤ ρ₀ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    linarith
  obtain ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack, hbounds, huniq⟩ :=
    hpicard hρ P_law δ_P δ_P.toNNReal hM hLipP φ0_x φ0_y πhat0_x πhat0_y hx hy hc0 hc1
  exact ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack, hbounds,
    discrete_linear_momentum_conservation_stacked hNt hρ hξ hη hτ hstack,
    discrete_angular_momentum_conservation_stacked hNt hρ hξ hη hτ hstack, huniq⟩

end

end Papers.arxiv_2512_08841
