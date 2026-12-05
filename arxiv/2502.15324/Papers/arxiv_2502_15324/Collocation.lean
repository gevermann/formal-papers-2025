module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Functional equation arising
   in behavioral sciences: solvability and collocation scheme in Hölder spaces",
   arXiv:2502.15324, https://arxiv.org/abs/2502.15324, DOI:
   https://doi.org/10.1016/j.apnum.2025.02.010. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_15324.CollocationProjection
public import Papers.arxiv_2502_15324.FunctionalEquation


/-!
# Piecewise Linear Collocation Scheme and Convergence Analysis

Formalizes Section 4 of *Functional equation arising in behavioral sciences: solvability and
collocation scheme in Hölder spaces*:

1. **Collocation system and operator equivalence**: `IsCollocationApprox`,
   `isCollocationApprox_iff_affineOnCells`, `isCollocationApprox_iff_eq_projOp`, `collocationOp`,
   `collocationSolver`, `collocationApprox`, `existsUnique_collocationApprox`,
   `collocationErrorOp`, and `sub_collocationApprox_eq_add`.
2. **Hölder-norm convergence**: `norm_sub_collocationApprox_le_k0`,
   `norm_sub_collocationApprox_le_k0_self`, `norm_sub_collocationApprox_le_k1`, and
   `norm_sub_collocationApprox_le_k1_self`.
Uniform-norm shell-envelope convergence rates and witnesses are developed in
`Papers.arxiv_2502_15324.CollocationUniformRate`.

## Source correspondence & errata

Corresponds to `\label{eqn:Collocation}` and `\label{thm:Convergence}` of
`collocationHolder.tex`:
* `\label{eqn:Collocation}` prints `f_h(0) = 0, \; f_h(1) = 1`, conflicting with solving the
  homogeneous `H_0^\gamma[0, 1]` problem `\eqref{eqn:NonhomogeneousEq}` (`f(0) = f(1) = 0`), and
  writes `f_h(t_{i-1}^+) = f_h(t_i^-)` for continuity; formalized with `f_h \in H_0^\gamma[0, 1]`.
* `\label{thm:Convergence}` bounds `|f(t_i) - f_h(t)|` by `\|f - f_h\|_\gamma h^\gamma` as if
  `f(t_i) = f_h(t_i)`, whereas collocation satisfies `f_h(t_i) = T f_h(t_i) + k(t_i)`. Formalized
  here with both the `‖·‖_γ` estimates and repaired uniform estimates via
  `supNorm_le_of_shell_bound`: `(1 + \log N) N^{-\gamma}` / `(1 + \log N) N^{-(1 + \gamma)}` at
  `β = γ`, and log-free `N^{-\gamma}` / `N^{-(1 + \gamma)}` whenever `β > γ`.
-/

@[expose] public section

noncomputable section
namespace Papers.arxiv_2502_15324

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Collocation System, Operator Formulation, and Unique Solvability -/

section CollocationSystem

section SystemPredicate

variable {γ : ℝ≥0} (hγ1 : γ ≤ 1) (N : ℕ) (hN : 0 < N)
  (φ : HolderInterval γ 0 1) (φ₁ φ₂ : HolderInterval 1 0 1)
  (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
  (k f_h : HolderInterval γ 0 1)

include hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ k f_h

/-- Corrected homogeneous piecewise linear collocation condition on the uniform `N`-cell
subdivision of `[0, 1]`: (1) `f_h ∈ vanishingSubspace γ 0 1 zero_le_one` (`f_h(0) = f_h(1) = 0`),
(2) `f_h` is invariant under `projOp` (equivalently affine on each uniform grid cell), and
(3) `f_h` satisfies `f_h(t_j) = T f_h(t_j) + k(t_j)` at every interior grid node `0 < j < N`. -/
def IsCollocationApprox : Prop :=
  f_h ∈ vanishingSubspace γ 0 1 zero_le_one ∧ projOp zero_lt_one N hN hγ1 f_h = f_h ∧
    ∀ j : Fin (N + 1), 0 < j.1 → j.1 < N →
      f_h ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts j,
        (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc j⟩ =
        nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f_h ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts j,
            (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc j⟩ +
          k ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts j,
            (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc j⟩

/-- Definitional formula for `IsCollocationApprox`. -/
theorem isCollocationApprox_def :
    IsCollocationApprox hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ k f_h ↔
      f_h ∈ vanishingSubspace γ 0 1 zero_le_one ∧ projOp zero_lt_one N hN hγ1 f_h = f_h ∧
        ∀ j : Fin (N + 1), 0 < j.1 → j.1 < N →
          f_h ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts j,
            (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc j⟩ =
            nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f_h
                ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts j,
                  (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc j⟩ +
              k ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts j,
                (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc j⟩ := Iff.rfl

/-- Characterization of `IsCollocationApprox` expressing piecewise linearity explicitly via
`AffineMap.lineMap` on every uniform grid cell `[t_i, t_{i+1}]`. -/
theorem isCollocationApprox_iff_affineOnCells :
    IsCollocationApprox hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ k f_h ↔
      f_h ∈ vanishingSubspace γ 0 1 zero_le_one ∧
        (∀ i : Fin N, ∀ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ∈ Set.Icc
            ((IntervalSubdivision.uniform zero_le_one N hN).pts i.castSucc)
            ((IntervalSubdivision.uniform zero_le_one N hN).pts i.succ) →
          f_h t = AffineMap.lineMap
            (f_h ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts i.castSucc,
              (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc i.castSucc⟩)
            (f_h ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts i.succ,
              (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc i.succ⟩)
            (((t : ℝ) - (IntervalSubdivision.uniform zero_le_one N hN).pts i.castSucc) /
              ((1 - 0) / N))) ∧
        ∀ j : Fin (N + 1), 0 < j.1 → j.1 < N →
          f_h ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts j,
            (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc j⟩ =
            nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f_h
                ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts j,
                  (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc j⟩ +
              k ⟨(IntervalSubdivision.uniform zero_le_one N hN).pts j,
                (IntervalSubdivision.uniform zero_le_one N hN).pts_mem_Icc j⟩ := by
  rw [isCollocationApprox_def, projOp_eq_self_iff_affineOnCells zero_lt_one N hN hγ1 f_h]

end SystemPredicate

section CollocationOpDefs

variable {γ : ℝ≥0} (hγ1 : γ ≤ 1) (N : ℕ) (hN : 0 < N)
  (φ : HolderInterval γ 0 1) (φ₁ φ₂ : HolderInterval 1 0 1)
  (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
  (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
  (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
  (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)

include hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero

/-- The collocation operator `P_h ∘ T` on `vanishingSubspace γ 0 1 zero_le_one`. -/
def collocationOp : vanishingSubspace γ 0 1 zero_le_one →L[ℝ] vanishingSubspace γ 0 1 zero_le_one :=
  (projOpVanishing zero_lt_one N hN hγ1).comp
    (nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero)

/-- Definitional formula for `collocationOp`. -/
theorem collocationOp_def :
    collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero =
      (projOpVanishing zero_lt_one N hN hγ1).comp
        (nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero) := rfl

@[simp, grind =]
theorem collocationOp_apply (f : vanishingSubspace γ 0 1 zero_le_one) :
    (collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f : HolderInterval γ 0 1) =
      projOp zero_lt_one N hN hγ1 (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f.1) := rfl

end CollocationOpDefs

/-- The collocation contraction condition `< (1 + 2 ^ (1 - γ))⁻¹` implies `< 1`. -/
theorem contraction_lt_one_of_collocation {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1}
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) :
    2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1 :=
  hcontr.trans_le (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))

private lemma collocation_contraction_prod_lt_one {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1}
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) :
    (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))) < 1 := by
  have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) := by positivity
  simpa only [mul_inv_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_left hcontr hpos

section OperatorProperties

variable {γ : ℝ≥0} (hγ1 : γ ≤ 1) (N : ℕ) (hN : 0 < N)
  {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
  (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
  (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
  (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
  (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)

include hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero

/-- Equivalence between `IsCollocationApprox` and `f_h = P_h (T f_h + k)`. -/
theorem isCollocationApprox_iff_eq_projOp {k : HolderInterval γ 0 1}
    (hk : k ∈ vanishingSubspace γ 0 1 zero_le_one) (f_h : HolderInterval γ 0 1) :
    IsCollocationApprox hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ k f_h ↔
      f_h ∈ vanishingSubspace γ 0 1 zero_le_one ∧
        f_h = projOp zero_lt_one N hN hγ1 (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f_h + k) := by
  let P := IntervalSubdivision.uniform (zero_le_one' ℝ) N hN
  rw [isCollocationApprox_def]; constructor
  · rintro ⟨hf_van, hf_proj, hf_col⟩; refine ⟨hf_van, ?_⟩
    have hT_van := nonlocalOp_mem_vanishingSubspace hφ₁ hφ₂ hf_van hφ.1 hφ.2 hφ₁_one hφ₂_zero
    refine hf_proj.symm.trans (projOp_congr_pts zero_lt_one N hN hγ1 fun j ↦ ?_)
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hpt0 : (⟨P.pts j, P.pts_mem_Icc j⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ :=
        Subtype.ext (by rw [show j = 0 from Fin.ext hj0]; exact P.pts_zero)
      rw [hpt0, HolderInterval.add_apply, hf_van.1, hT_van.1, hk.1, add_zero]
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp j.2) with hjN | hjlt
      · have hpt1 : (⟨P.pts j, P.pts_mem_Icc j⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ :=
          Subtype.ext (by rw [show j = Fin.last N from Fin.ext hjN]; exact P.pts_last)
        rw [hpt1, HolderInterval.add_apply, hf_van.2, hT_van.2, hk.2, add_zero]
      · exact (hf_col j hjpos hjlt).trans (HolderInterval.add_apply _ _ _).symm
  · rintro ⟨hf_van, hf_eq⟩; refine ⟨hf_van, ?_, ?_⟩
    · calc
        projOp zero_lt_one N hN hγ1 f_h = ((projOp (γ := γ) zero_lt_one N hN hγ1).comp
            (projOp zero_lt_one N hN hγ1)) (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f_h + k) := by
          (conv_lhs => rw [hf_eq]); rfl
        _ = f_h := by rw [projOp_comp_self, ← hf_eq]
    · intro j _ _
      rw [DFunLike.congr_fun hf_eq ⟨P.pts j, P.pts_mem_Icc j⟩,
        projOp_apply_node zero_lt_one N hN hγ1 _ j, HolderInterval.add_apply]

/-- Operator norm bound for `collocationOp` on `vanishingSubspace γ 0 1 zero_le_one`. -/
theorem opNorm_collocationOp_le :
    ‖collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero‖ ≤
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))) := by
  have hcomp := ContinuousLinearMap.opNorm_comp_le (projOpVanishing (γ := γ) zero_lt_one N hN hγ1)
    (nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero)
  rw [← collocationOp_def] at hcomp
  exact hcomp.trans (mul_le_mul (norm_projOpVanishing_le (γ := γ) zero_lt_one N hN hγ1)
    (opNorm_nonlocalOpVanishing_le hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero) (norm_nonneg _) (by positivity))

variable (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
  (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
  (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹)

include hcontr

/-- Under the collocation contraction condition, `‖collocationOp‖ < 1`. -/
theorem opNorm_collocationOp_lt_one :
    ‖collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero‖ < 1 :=
  (opNorm_collocationOp_le hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero).trans_lt
    (collocation_contraction_prod_lt_one hcontr)

/-- Under the collocation contraction condition, `I - P_h T` on
`vanishingSubspace γ 0 1 zero_le_one` is invertible via the Neumann series (`Units.oneSub`). -/
theorem isUnit_one_sub_collocationOp :
    IsUnit (ContinuousLinearMap.id ℝ (vanishingSubspace γ 0 1 zero_le_one) -
      collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero) :=
  ⟨Units.oneSub (collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero)
    (opNorm_collocationOp_lt_one hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr), rfl⟩

/-- Continuous linear inverse `(I - P_h T)⁻¹` on `vanishingSubspace γ 0 1 zero_le_one`. -/
def collocationSolver :
    vanishingSubspace γ 0 1 zero_le_one →L[ℝ] vanishingSubspace γ 0 1 zero_le_one :=
  (Units.oneSub (collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero)
    (opNorm_collocationOp_lt_one hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr)).inv

/-- Operator norm bound `‖(I - P_h T)⁻¹‖ ≤ (1 - (1 + 2 ^ (1 - γ)) * C_T)⁻¹`. -/
theorem norm_collocationSolver_le :
    ‖collocationSolver hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr‖ ≤
      (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ := by
  set M := collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
  set C : ℝ := (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
    (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)))
  have hop := opNorm_collocationOp_le hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
  have hgeom := tsum_geometric_le_of_norm_lt_one M
    (opNorm_collocationOp_lt_one hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr)
  have hid : ‖(1 : vanishingSubspace γ 0 1 zero_le_one →L[ℝ]
      vanishingSubspace γ 0 1 zero_le_one)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hinv : (1 - ‖M‖)⁻¹ ≤ (1 - C)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr (collocation_contraction_prod_lt_one hcontr))
      (sub_le_sub_left hop 1)
  change ‖∑' n : ℕ, M ^ n‖ ≤ (1 - C)⁻¹; linarith

/-- Equivalence between `f_h = P_h T f_h + rhs` and `f_h = (I - P_h T)⁻¹ rhs`. -/
theorem eq_collocationOp_add_iff (f_h rhs : vanishingSubspace γ 0 1 zero_le_one) :
    f_h = collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f_h + rhs ↔
      f_h = collocationSolver hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr rhs := by
  set M := collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
  set u := Units.oneSub M (opNorm_collocationOp_lt_one hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr)
  change _ ↔ f_h = u.inv rhs; constructor
  · intro hf
    have huf : u.val f_h = rhs := by
      change (1 - M) f_h = rhs; rw [sub_apply, one_apply_eq_self]; exact sub_eq_iff_eq_add'.mpr hf
    have hin : (u.inv * u.val) f_h = u.inv rhs := by rw [mul_apply_eq_comp, huf]
    rwa [u.inv_val, one_apply_eq_self] at hin
  · rintro rfl
    have huf : u.val (u.inv rhs) = rhs := by rw [← mul_apply_eq_comp, u.val_inv, one_apply_eq_self]
    change (1 - M) (u.inv rhs) = rhs at huf
    rw [sub_apply, one_apply_eq_self] at huf; exact eq_add_of_sub_eq' huf

/-- Unique piecewise linear collocation solution `f_h = (I - P_h T)⁻¹ (P_h k)`. -/
def collocationApprox (k : vanishingSubspace γ 0 1 zero_le_one) :
    vanishingSubspace γ 0 1 zero_le_one :=
  collocationSolver hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr
    (projOpVanishing zero_lt_one N hN hγ1 k)

/-- Definitional formula for `collocationApprox`. -/
theorem collocationApprox_def (k : vanishingSubspace γ 0 1 zero_le_one) :
    collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k =
      collocationSolver hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr
        (projOpVanishing zero_lt_one N hN hγ1 k) := rfl

/-- Unique solvability of `IsCollocationApprox` in `vanishingSubspace γ 0 1 zero_le_one`. -/
theorem existsUnique_collocationApprox (k : vanishingSubspace γ 0 1 zero_le_one) :
    ∃! f_h : vanishingSubspace γ 0 1 zero_le_one,
      IsCollocationApprox hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ k.1 f_h.1 ∧
        f_h = collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k := by
  have heq_iff : ∀ f_h : vanishingSubspace γ 0 1 zero_le_one,
      IsCollocationApprox hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ k.1 f_h.1 ↔
        f_h = collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k := fun f_h ↦ by
    rw [isCollocationApprox_iff_eq_projOp hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero k.2 f_h.1,
      and_iff_right f_h.2]
    have hsub : f_h = collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f_h +
        projOpVanishing zero_lt_one N hN hγ1 k ↔ (f_h : HolderInterval γ 0 1) =
          projOp zero_lt_one N hN hγ1 (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f_h.1 + k.1) := by
      rw [Subtype.ext_iff, Submodule.coe_add, collocationOp_apply, projOpVanishing_apply, map_add]
    rw [← hsub, eq_collocationOp_add_iff, collocationApprox_def]
  exact ⟨collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k,
    ⟨(heq_iff _).mpr rfl, rfl⟩, fun _ hg ↦ hg.2⟩

/-- Continuous linear collocation error operator `(I - P_h T)⁻¹ (I - P_h)`. -/
def collocationErrorOp :
    vanishingSubspace γ 0 1 zero_le_one →L[ℝ] vanishingSubspace γ 0 1 zero_le_one :=
  (collocationSolver hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr).comp
    (ContinuousLinearMap.id ℝ (vanishingSubspace γ 0 1 zero_le_one) -
      projOpVanishing zero_lt_one N hN hγ1)

/-- Definitional formula for `collocationErrorOp`. -/
theorem collocationErrorOp_def :
    collocationErrorOp hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr =
      (collocationSolver hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr).comp
        (ContinuousLinearMap.id ℝ (vanishingSubspace γ 0 1 zero_le_one) -
          projOpVanishing zero_lt_one N hN hγ1) := rfl

@[simp, grind =]
theorem collocationErrorOp_apply (u : vanishingSubspace γ 0 1 zero_le_one) :
    collocationErrorOp hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr u =
      collocationSolver hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr
        (u - projOpVanishing zero_lt_one N hN hγ1 u) := rfl

/-- Exact error representation `f - f_h = collocationErrorOp f` for the solution `f` of the
nonhomogeneous equation and its collocation approximation `f_h`. -/
theorem sub_collocationApprox_eq_collocationErrorOp (k : vanishingSubspace γ 0 1 zero_le_one) :
    nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k -
      collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k =
      collocationErrorOp hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr
        (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k) := by
  let f := nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) k
  let f_h := collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k
  let P₀ := projOpVanishing (γ := γ) zero_lt_one N hN hγ1
  let M := collocationOp hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
  have hf := (eq_nonlocalOpVanishing_add_iff hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) f k).mpr rfl
  have hf_h := (eq_collocationOp_add_iff hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr f_h
    (P₀ k)).mpr rfl
  have hPk : P₀ k = P₀ f - M f := by rw [eq_sub_of_add_eq' hf.symm, map_sub]; rfl
  have hsub : f - f_h = M (f - f_h) + (f - P₀ f) := by
    rw [map_sub]; calc f - f_h = f - (M f_h + (P₀ f - M f)) := by rw [← hPk, ← hf_h]
      _ = (M f - M f_h) + (f - P₀ f) := by abel
  rw [collocationErrorOp_apply]
  exact (eq_collocationOp_add_iff hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr (f - f_h)
    (f - P₀ f)).mp hsub

/-- Residual decomposition for `collocationErrorOp`:
`(collocationErrorOp u).1 = (u.1 - P_h u.1) + P_h (T (collocationErrorOp u).1)`. -/
theorem collocationErrorOp_eq_add (u : vanishingSubspace γ 0 1 zero_le_one) :
    (collocationErrorOp hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr u : HolderInterval γ 0 1) =
      (u.1 - projOp zero_lt_one N hN hγ1 u.1) +
        projOp zero_lt_one N hN hγ1 (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂
          (collocationErrorOp hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr u :
            HolderInterval γ 0 1)) := by
  let e := collocationErrorOp hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr u
  have he := congrArg Subtype.val ((eq_collocationOp_add_iff hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    hcontr e (u - projOpVanishing zero_lt_one N hN hγ1 u)).mpr rfl)
  rw [Submodule.coe_add, Submodule.coe_sub, collocationOp_apply, projOpVanishing_apply] at he
  conv_lhs => rw [he, add_comm]

/-- Fixed-point residual decomposition:
`f.1 - f_h.1 = (f.1 - P_h f.1) + P_h (T (f.1 - f_h.1))`. -/
theorem sub_collocationApprox_eq_add (k : vanishingSubspace γ 0 1 zero_le_one) :
    (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      (collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1 =
      ((nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k).1 -
        projOp zero_lt_one N hN hγ1
          (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
            (contraction_lt_one_of_collocation hcontr) k).1) +
      projOp zero_lt_one N hN hγ1 (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂
        ((nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
            (contraction_lt_one_of_collocation hcontr) k).1 -
          (collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1)) := by
  have herr_val := congrArg Subtype.val
    (sub_collocationApprox_eq_collocationErrorOp hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k)
  rw [Submodule.coe_sub] at herr_val; rw [herr_val]
  exact collocationErrorOp_eq_add hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr _

end OperatorProperties

end CollocationSystem

/-! ### 2. Hölder-Norm Convergence Estimates -/

section HolderConvergence

private lemma norm_sub_collocationApprox_of_proj_bd {γ : ℝ≥0} (hγ1 : γ ≤ 1) (N : ℕ) (hN : 0 < N)
    {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) (k : vanishingSubspace γ 0 1 zero_le_one) {B : ℝ}
    (hP : ‖projOp zero_lt_one N hN hγ1 (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1‖ ≤ B) :
    ‖(nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      (collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1‖ ≤
      (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ * B := by
  let f := nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) k
  let f_h := collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k
  let S := collocationSolver hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr
  have herr : f - f_h = S (f - projOpVanishing zero_lt_one N hN hγ1 f) := by
    rw [sub_collocationApprox_eq_collocationErrorOp, collocationErrorOp_apply]
  have hres_norm : ‖f - projOpVanishing zero_lt_one N hN hγ1 f‖ =
      ‖projOp zero_lt_one N hN hγ1 f.1 - f.1‖ := norm_sub_rev _ _
  have hinv_nn : 0 ≤ (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (collocation_contraction_prod_lt_one hcontr).le)
  calc ‖f.1 - f_h.1‖ = ‖S (f - projOpVanishing zero_lt_one N hN hγ1 f)‖ := by
        change ‖f - f_h‖ = _; rw [herr]
    _ ≤ ‖S‖ * ‖f - projOpVanishing zero_lt_one N hN hγ1 f‖ := S.le_opNorm _
    _ ≤ _ * B := by
        rw [hres_norm]
        exact mul_le_mul (norm_collocationSolver_le hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr)
          hP (norm_nonneg _) hinv_nn

/-- `γ`-Hölder norm convergence rate `O(N ^ (-(β - γ)))` for solutions in `HolderInterval β 0 1`
with `0 < γ ≤ β ≤ 1`. -/
theorem norm_sub_collocationApprox_le_k0 {γ β : ℝ≥0} (hγ0 : 0 < γ) (hγβ : γ ≤ β) (hβ1 : β ≤ 1)
    (N : ℕ) (hN : 0 < N) {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) (k : vanishingSubspace γ 0 1 zero_le_one)
    (f_β : HolderInterval β 0 1) (hf : HolderInterval.ofExponentLe hγβ f_β =
      (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1) :
    ‖(nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      (collocationApprox (hγβ.trans hβ1) N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1‖ ≤
      (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ *
        (2 : ℝ) ^ (2 - (γ : ℝ)) * (1 / (N : ℝ)) ^ ((β : ℝ) - γ) * ‖f_β‖ := by
  have hP := norm_projOp_sub_le_k0 hγ0 hγβ hβ1 N hN f_β; rw [hf] at hP
  exact (norm_sub_collocationApprox_of_proj_bd (hγβ.trans hβ1) N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    hcontr k hP).trans_eq (by ring)

/-- Same-exponent (`β = γ`) `γ`-Hölder norm bound `‖f - f_h‖_γ ≤ C * ‖f‖_γ`. -/
theorem norm_sub_collocationApprox_le_k0_self {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (N : ℕ) (hN : 0 < N) {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) (k : vanishingSubspace γ 0 1 zero_le_one) :
    ‖(nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      (collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1‖ ≤
      (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ *
        (2 : ℝ) ^ (2 - (γ : ℝ)) * ‖(nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k).1‖ := by
  let f := nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) k
  simpa only [sub_self, Real.rpow_zero, mul_one] using
    norm_sub_collocationApprox_le_k0 hγ0 (le_refl γ) hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
      hcontr k f.1 (HolderInterval.ext fun t ↦ HolderInterval.ofExponentLe_apply le_rfl f.1 t)

/-- `γ`-Hölder norm convergence rate `O(N ^ (-(1 + β - γ)))` for differentiable solutions
`f_1 : C1HolderInterval β (zero_lt_one' ℝ)` (`0 < β`, `0 < γ ≤ 1`). -/
theorem norm_sub_collocationApprox_le_k1 {γ β : ℝ≥0} (hβ0 : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (N : ℕ) (hN : 0 < N) {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) (k : vanishingSubspace γ 0 1 zero_le_one)
    (f_1 : C1HolderInterval β (zero_lt_one' ℝ)) (hf : f_1.toHolderInterval hγ0 hγ1 =
      (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1) :
    ‖(nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      (collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1‖ ≤
      (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ *
        (2 : ℝ) ^ (1 - (γ : ℝ)) * (1 / (N : ℝ)) ^ (1 + (β : ℝ) - γ) * ‖f_1‖ := by
  have hP := norm_projOp_sub_le_k1 hβ0 hγ0 hγ1 N hN f_1; rw [hf] at hP
  exact (norm_sub_collocationApprox_of_proj_bd hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k
    hP).trans_eq (by ring)

/-- Same-exponent (`β = γ`) `γ`-Hölder norm bound `‖f - f_h‖_γ ≤ C * (1 / N) * ‖f_1‖_{1,γ}`. -/
theorem norm_sub_collocationApprox_le_k1_self {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (N : ℕ) (hN : 0 < N) {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) (k : vanishingSubspace γ 0 1 zero_le_one)
    (f_1 : C1HolderInterval γ (zero_lt_one' ℝ)) (hf : f_1.toFun =
      (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1) :
    ‖(nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      (collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1‖ ≤
      (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ *
        (2 : ℝ) ^ (1 - (γ : ℝ)) * (1 / (N : ℝ)) * ‖f_1‖ := by
  have hto : f_1.toHolderInterval hγ0 hγ1 = (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
      (contraction_lt_one_of_collocation hcontr) k).1 := by
    rwa [C1HolderInterval.toHolderInterval_self hγ0 hγ1]
  simpa only [add_sub_cancel_right, Real.rpow_one] using
    norm_sub_collocationApprox_le_k1 hγ0 hγ0 hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k
      f_1 hto

end HolderConvergence

end Papers.arxiv_2502_15324

end
