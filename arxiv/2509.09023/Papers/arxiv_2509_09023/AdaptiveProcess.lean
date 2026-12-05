module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austen J. Nelson, Panayot S. Vassilevski,
   "Characterization of the near-null error components utilized in composite adaptive AMG
   solvers", arXiv:2509.09023, https://arxiv.org/abs/2509.09023. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09023.ModularityCoarsening
public import Papers.arxiv_2509_09023.NearNullAndSmoothers

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Adaptive Composite Process, Tester Phase, and End-to-End Integration

Formalization of Section 4, Algorithm 1, the orthogonal search-direction dimension bound,
candidate-preserving
aggregation prolongation, and end-to-end integration across Sections 2–5 of `arXiv:2509.09023`
(*Characterization of the near-null error components utilized in composite adaptive AMG solvers* by
Austen J. Nelson and Panayot S. Vassilevski).

## Main declarations

- Composite error product (`E_{composite}`): `compositeErrorMatrix`,
  `compositeErrorMatrix_eq_one_sub_inv_compositeSolverList`, `energyOpNorm_compositeErrorMatrix_le`,
  `isAConvergent_compositeSolverList_of_energyOpNorm_le`,
  `compositeSolver_annihilates_of_right_annihilates`,
  `compositeSolverList_snoc_annihilates_of_right_annihilates`,
  `energyNorm_compositeSolverList_snoc_mulVec_le`, and `twoGridSolver_exactCoarse_mulVec_range_le`.
- Tester iteration and Rayleigh monotonicity (Algorithm 1): `testerIterate`,
  `testerEnergyRatio`, `testerUnitVector`, `energyNorm_testerIterate_le_pow`,
  `testerEnergyRatio_le_succ`, `testerEnergyRatio_mono`, and `nearNull_of_testerEnergyRatio_gt`.
- Candidate aggregation and orthogonal search directions: `candidateAggProlongation`,
  `candidateAggProlongation_mulVec_const_one`, `candidateAggProlongation_mulVec_injective`,
  `posDef_saCoarseMatrix_candidateAgg_zero_sixtySix`, `orthonormal_cols_injective_mulVec`,
  `linearIndependent_of_aOrthogonal`, and `card_le_of_aOrthogonal`.
- Adaptive step invariant and witness: `adaptive_step_invariant` and
  `exists_adaptiveProcess_witness_fin_four`.

## Source correspondence

- `main.tex`, Section 2 (`B_1 = B(w)` interpolation range remark),
  Section 4: finite termination at `≤ n` orthogonal
  search directions, unnumbered `E_{composite}` product formula, and Algorithm 1, plus
  Subsection 5.1 (multi-candidate modified Gram–Schmidt note and
  `ω = 2/3` / `0.66` smoothed prolongation).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_09023

open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Matrix

/-! ### 1. Composite error matrix `E_{composite}` and range annihilation -/

section CompositeErrorMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Product error propagation operator from Section 4:
`E_composite = (∏_k (1 - (B_kᵀ)⁻¹ A)) * (1 - B₀⁻¹ A) * (∏_k (1 - B_k⁻¹ A))`
with reverse ordering on the transposed left factors. -/
noncomputable def compositeErrorMatrix (A B₀ : Matrix n n ℝ) (Bs : List (Matrix n n ℝ)) :
    Matrix n n ℝ :=
  (Bs.reverse.map (fun B ↦ 1 - (Bᵀ)⁻¹ * A)).prod * (1 - B₀⁻¹ * A) *
    (Bs.map (fun B ↦ 1 - B⁻¹ * A)).prod

/-- Definitional expansion of `compositeErrorMatrix`. -/
theorem compositeErrorMatrix_def (A B₀ : Matrix n n ℝ) (Bs : List (Matrix n n ℝ)) :
    compositeErrorMatrix A B₀ Bs =
      (Bs.reverse.map (fun B ↦ 1 - (Bᵀ)⁻¹ * A)).prod * (1 - B₀⁻¹ * A) *
        (Bs.map (fun B ↦ 1 - B⁻¹ * A)).prod := by rfl

/-- Base case `compositeErrorMatrix A B₀ [] = 1 - B₀⁻¹ * A`. -/
@[simp] theorem compositeErrorMatrix_nil (A B₀ : Matrix n n ℝ) :
    compositeErrorMatrix A B₀ [] = 1 - B₀⁻¹ * A := by simp [compositeErrorMatrix_def]

/-- Cons step for `compositeErrorMatrix`. -/
theorem compositeErrorMatrix_cons (A B₀ B₁ : Matrix n n ℝ) (Bs : List (Matrix n n ℝ)) :
    compositeErrorMatrix A B₀ (B₁ :: Bs) =
      (Bs.reverse.map (fun B ↦ 1 - (Bᵀ)⁻¹ * A)).prod *
        ((1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A) * (1 - B₁⁻¹ * A)) *
        (Bs.map (fun B ↦ 1 - B⁻¹ * A)).prod := by
  simp [compositeErrorMatrix_def, Matrix.mul_assoc]

/-- Snoc step: appending `B_m` wraps the composite error matrix symmetrically on both sides. -/
theorem compositeErrorMatrix_snoc (A B₀ B_m : Matrix n n ℝ) (Bs : List (Matrix n n ℝ)) :
    compositeErrorMatrix A B₀ (Bs ++ [B_m]) =
      (1 - (B_mᵀ)⁻¹ * A) * compositeErrorMatrix A B₀ Bs * (1 - B_m⁻¹ * A) := by
  simp [compositeErrorMatrix_def, Matrix.mul_assoc]

/-- `E_{composite}` matches `1 - (compositeSolverList A B₀ Bs)⁻¹ * A` identically. -/
theorem compositeErrorMatrix_eq_one_sub_inv_compositeSolverList {A B₀ : Matrix n n ℝ}
    (hA : A.PosDef) (hB₀ : B₀.PosDef) {Bs : List (Matrix n n ℝ)}
    (hBs : ∀ B ∈ Bs, ∃ ρ, IsAConvergent A B ρ) :
    compositeErrorMatrix A B₀ Bs = 1 - (compositeSolverList A B₀ Bs)⁻¹ * A := by
  rw [compositeErrorMatrix_def, one_sub_inv_compositeSolverList_mul hA Bs hB₀ hBs]

private lemma energyOpNorm_one_le {A : Matrix n n ℝ} (hA : A.PosDef) :
    Matrix.energyOpNorm A 1 ≤ 1 := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [Subsingleton.elim (1 : Matrix n n ℝ) 0, Matrix.energyOpNorm_zero_right]
  · exact (Matrix.energyOpNorm_one hA).le

private lemma energyOpNorm_prod_le {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∀ {Ms : List (Matrix n n ℝ)} {ρs : List ℝ},
      List.Forall₂ (fun M ρ ↦ 0 ≤ ρ ∧ Matrix.energyOpNorm A M ≤ ρ) Ms ρs →
      Matrix.energyOpNorm A Ms.prod ≤ ρs.prod
  | [], [], .nil => by simpa using energyOpNorm_one_le hA
  | M :: Ms, ρ :: ρs, .cons hM hrest => by
    simp only [List.prod_cons]
    exact (Matrix.energyOpNorm_mul_le hA M Ms.prod).trans
      (mul_le_mul hM.2 (energyOpNorm_prod_le hA hrest) (Matrix.energyOpNorm_nonneg _ _) hM.1)

private lemma forall₂_prod_nonneg {α : Type*} {P : α → ℝ → Prop} :
    ∀ {xs : List α} {ρs : List ℝ}, List.Forall₂ (fun x ρ ↦ 0 ≤ ρ ∧ P x ρ) xs ρs →
      0 ≤ ρs.prod
  | [], [], .nil => by simp
  | _ :: _, _ :: _, .cons h hrest => mul_nonneg h.1 (forall₂_prod_nonneg hrest)

private lemma forall₂_append {α β : Type*} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

private lemma forall₂_reverse {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → List.Forall₂ R xs.reverse ys.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hrest => by
    rw [List.reverse_cons, List.reverse_cons]
    exact forall₂_append (forall₂_reverse hrest) (.cons h .nil)

/-- Explicit `A`-norm bound `‖E_composite‖_A ≤ ρ₀ * (∏ ρ_k) ^ 2` for `compositeErrorMatrix`. -/
theorem energyOpNorm_compositeErrorMatrix_le {A B₀ : Matrix n n ℝ} (hA : A.PosDef) {ρ₀ : ℝ}
    (hB₀ : IsAConvergent A B₀ ρ₀) {Bs : List (Matrix n n ℝ)} {ρs : List ℝ}
    (hBs : List.Forall₂ (fun B ρ ↦ IsAConvergent A B ρ) Bs ρs) :
    Matrix.energyOpNorm A (compositeErrorMatrix A B₀ Bs) ≤ ρ₀ * (ρs.prod) ^ 2 := by
  rw [isAConvergent_iff_energyOpNorm_le hA] at hB₀
  have hmap : List.Forall₂ (fun M ρ ↦ 0 ≤ ρ ∧ Matrix.energyOpNorm A M ≤ ρ)
      (Bs.map (fun B ↦ 1 - B⁻¹ * A)) ρs := by
    rw [List.forall₂_map_left_iff]
    refine hBs.imp fun {B ρ} h ↦ ?_
    have h' := (isAConvergent_iff_energyOpNorm_le hA B ρ).mp h
    exact ⟨h'.2.1, h'.2.2.2⟩
  have hrev : List.Forall₂ (fun M ρ ↦ 0 ≤ ρ ∧ Matrix.energyOpNorm A M ≤ ρ)
      (Bs.reverse.map (fun B ↦ 1 - (Bᵀ)⁻¹ * A)) ρs.reverse := by
    rw [List.forall₂_map_left_iff]
    refine (forall₂_reverse hBs).imp fun {B ρ} h ↦ ?_
    have h' := (isAConvergent_iff_energyOpNorm_le hA B ρ).mp h
    rw [energyOpNorm_one_sub_transpose_inv_mul_eq hA B]
    exact ⟨h'.2.1, h'.2.2.2⟩
  have hL := (energyOpNorm_prod_le hA hrev).trans_eq (List.prod_reverse ρs)
  have hR := energyOpNorm_prod_le hA hmap
  have hρ_nn := forall₂_prod_nonneg hmap
  rw [compositeErrorMatrix_def]
  have hn := Matrix.energyOpNorm_nonneg A
  have h1 := (Matrix.energyOpNorm_mul_le hA _ _).trans
    (mul_le_mul hL hB₀.2.2.2 (hn _) hρ_nn)
  exact ((Matrix.energyOpNorm_mul_le hA _ _).trans (mul_le_mul h1 hR (hn _)
    (mul_nonneg hρ_nn hB₀.2.1))).trans_eq (by ring)

/-- If `‖E_composite‖_A ≤ ϱ` with `0 ≤ ϱ < 1`, then `compositeSolverList A B₀ Bs` is
`A`-convergent with contraction factor `ϱ` (Section 4 convergence criterion). -/
theorem isAConvergent_compositeSolverList_of_energyOpNorm_le {A B₀ : Matrix n n ℝ} (hA : A.PosDef)
    (hB₀ : B₀.PosDef) {Bs : List (Matrix n n ℝ)} (hBs : ∀ B ∈ Bs, ∃ ρ, IsAConvergent A B ρ)
    {ϱ : ℝ} (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1)
    (hle : Matrix.energyOpNorm A (compositeErrorMatrix A B₀ Bs) ≤ ϱ) :
    IsAConvergent A (compositeSolverList A B₀ Bs) ϱ := by
  rw [isAConvergent_iff_energyOpNorm_le hA]
  refine ⟨(posDef_compositeSolverList hA Bs hB₀ hBs).isUnit, hϱ0, hϱ1, ?_⟩
  rwa [← compositeErrorMatrix_eq_one_sub_inv_compositeSolverList hA hB₀ hBs]

/-- Exact annihilation preservation: if `B₁` eliminates `w` (`(1 - B₁⁻¹ * A) *ᵥ w = 0`), then
`compositeSolver A B₀ B₁` also eliminates `w`. -/
theorem compositeSolver_annihilates_of_right_annihilates {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef)
    (hB₀ : B₀.PosDef) {ρ₁ : ℝ} (hB₁ : IsAConvergent A B₁ ρ₁) {w : n → ℝ}
    (hw : (1 - B₁⁻¹ * A) *ᵥ w = 0) :
    (1 - (compositeSolver A B₀ B₁)⁻¹ * A) *ᵥ w = 0 := by
  rw [one_sub_inv_compositeSolver_mul hA hB₀ hB₁, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]

/-- Multi-step annihilation preservation: appending a solver `B_m` that eliminates `w` causes
`compositeSolverList A B₀ (Bs ++ [B_m])` to eliminate `w`. -/
theorem compositeSolverList_snoc_annihilates_of_right_annihilates {A B₀ B_m : Matrix n n ℝ}
    (hA : A.PosDef) (hB₀ : B₀.PosDef) {Bs : List (Matrix n n ℝ)}
    (hBs : ∀ B ∈ Bs, ∃ ρ, IsAConvergent A B ρ) {ρ_m : ℝ} (hBm : IsAConvergent A B_m ρ_m)
    {w : n → ℝ} (hw : (1 - B_m⁻¹ * A) *ᵥ w = 0) :
    (1 - (compositeSolverList A B₀ (Bs ++ [B_m]))⁻¹ * A) *ᵥ w = 0 := by
  rw [compositeSolverList_snoc]
  exact compositeSolver_annihilates_of_right_annihilates hA
    (posDef_compositeSolverList hA Bs hB₀ hBs) hBm hw

/-- Quantitative damping transfer when appending `B_m`: `compositeSolverList A B₀ (Bs ++ [B_m])`
propagates `w` with `A`-energy norm at most `ρ_m * ρ_c` times the residual after `B_m`. -/
theorem energyNorm_compositeSolverList_snoc_mulVec_le {A B₀ B_m : Matrix n n ℝ} (hA : A.PosDef)
    (hB₀ : B₀.PosDef) {Bs : List (Matrix n n ℝ)} (hBs : ∀ B ∈ Bs, ∃ ρ, IsAConvergent A B ρ)
    {ρ_c ρ_m : ℝ} (hc : IsAConvergent A (compositeSolverList A B₀ Bs) ρ_c)
    (hBm : IsAConvergent A B_m ρ_m) (w : n → ℝ) :
    A.energyNorm (WithLp.toLp 2 ((1 - (compositeSolverList A B₀ (Bs ++ [B_m]))⁻¹ * A) *ᵥ w)) ≤
      ρ_m * ρ_c * A.energyNorm (WithLp.toLp 2 ((1 - B_m⁻¹ * A) *ᵥ w)) := by
  have hBmT := (isAConvergent_iff _ _ _).mp (hBm.transpose hA)
  have hc' := (isAConvergent_iff _ _ _).mp hc
  have hBm' := (isAConvergent_iff _ _ _).mp hBm
  have hcomp_pd := posDef_compositeSolverList hA Bs hB₀ hBs
  rw [compositeSolverList_snoc, one_sub_inv_compositeSolver_mul hA hcomp_pd hBm, Matrix.mul_assoc]
  have h1 := hBmT.2.2.2 (WithLp.toLp 2
    (((1 - (compositeSolverList A B₀ Bs)⁻¹ * A) * (1 - B_m⁻¹ * A)) *ᵥ w))
  have h2 := hc'.2.2.2 (WithLp.toLp 2 ((1 - B_m⁻¹ * A) *ᵥ w))
  simp only [Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec] at h1 h2 ⊢
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hBm'.2.1).trans_eq (mul_assoc _ _ _).symm)

/-- Galerkin coarse-grid error propagation `Matrix.amgErrorPropagation Pᵀ A P` annihilates every
vector `w = P *ᵥ c` in the range of an injective prolongation `P`. -/
theorem amgErrorPropagation_mulVec_prolongation {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec)
    (c : m → ℝ) :
    Matrix.amgErrorPropagation Pᵀ A P *ᵥ (P *ᵥ c) = 0 := by
  have hAc : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posDef_amgCoarseMatrix hA hP).isUnit
  rw [Matrix.mulVec_mulVec, Matrix.amgErrorPropagation_mul_prolongation hAc, Matrix.zero_mulVec]

/-- Two-grid cycle with exact Galerkin coarse solve on a prolongation `P` with `w = P *ᵥ c`:
`w` is reduced to a smoothed residual bounded by `ρ_S * ‖S⁻¹ *ᵥ (A *ᵥ w)‖_A`. -/
theorem twoGridSolver_exactCoarse_mulVec_range_le {m : Type*} [Fintype m] [DecidableEq m]
    {A S : Matrix n n ℝ} (hA : A.PosDef) {ρ_S : ℝ} (hS : IsAConvergent A S ρ_S)
    {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec) {c w : _} (hw : P *ᵥ c = w) :
    A.energyNorm (WithLp.toLp 2
      ((1 - (twoGridSolver A S P (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹)⁻¹ * A) *ᵥ w)) ≤
      ρ_S * A.energyNorm (WithLp.toLp 2 (S⁻¹ *ᵥ (A *ᵥ w))) := by
  have hS' := (isAConvergent_iff _ _ _).mp hS
  have hAc_pd : (Matrix.amgCoarseMatrix Pᵀ A P).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_amgCoarseMatrix hA hP
  have hBtg_inv := inv_twoGridSolver_eq hA hS P hAc_pd.inv.posSemidef
  have hfac := one_sub_twoGridInv_mul A S P (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ hS'.1
    (posDef_add_transpose_sub_of_isAConvergent hA hS).isUnit
  rw [← hBtg_inv] at hfac
  have hE_eq : 1 - P * (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ * Pᵀ * A =
      Matrix.amgErrorPropagation Pᵀ A P := by
    rw [Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def, Matrix.mul_assoc,
      Matrix.mul_assoc]
  have hEw : Matrix.amgErrorPropagation Pᵀ A P *ᵥ w = 0 := by
    rw [← hw]; exact amgErrorPropagation_mulVec_prolongation hA hP c
  have h1 : (1 - S⁻¹ * A) *ᵥ w = w + -(S⁻¹ *ᵥ (A *ᵥ w)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_add_neg]
  have hvec : (1 - (twoGridSolver A S P (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹)⁻¹ * A) *ᵥ w =
      (1 - (Sᵀ)⁻¹ * A) *ᵥ (Matrix.amgErrorPropagation Pᵀ A P *ᵥ (-(S⁻¹ *ᵥ (A *ᵥ w)))) := by
    rw [hfac, hE_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_add, hEw,
      zero_add]
  have hST := ((isAConvergent_iff _ _ _).mp (hS.transpose hA)).2.2.2 (WithLp.toLp 2
    (Matrix.amgErrorPropagation Pᵀ A P *ᵥ (-(S⁻¹ *ᵥ (A *ᵥ w)))))
  simp only [Matrix.toLpLin_apply] at hST
  have hproj : A.energyNorm (WithLp.toLp 2
      (Matrix.amgErrorPropagation Pᵀ A P *ᵥ (-(S⁻¹ *ᵥ (A *ᵥ w))))) ≤
      A.energyNorm (WithLp.toLp 2 (S⁻¹ *ᵥ (A *ᵥ w))) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (A.energyNorm_nonneg _) ?_
    rw [energyNorm_sq_eq_dotProduct hA.posSemidef, energyNorm_sq_eq_dotProduct hA.posSemidef]
    have hE := Matrix.amgErrorPropagation_energy_le hA hP (-(S⁻¹ *ᵥ (A *ᵥ w)))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial, Matrix.mulVec_neg,
      dotProduct_neg, neg_dotProduct, neg_neg] using hE
  rw [hvec]; exact hST.trans (mul_le_mul_of_nonneg_left hproj hS'.2.1)

end CompositeErrorMatrix

/-! ### 2. Algorithm 1 tester iterates, Rayleigh monotonicity, and stall bridge -/

section TesterAndStall

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Tester iterate `x_s = (1 - B⁻¹ * A) ^ s *ᵥ x₀` from Algorithm 1. -/
noncomputable def testerIterate (A B : Matrix n n ℝ) (x₀ : n → ℝ) (s : ℕ) : n → ℝ :=
  (1 - B⁻¹ * A) ^ s *ᵥ x₀

/-- Definitional expansion of `testerIterate`. -/
theorem testerIterate_def (A B : Matrix n n ℝ) (x₀ : n → ℝ) (s : ℕ) :
    testerIterate A B x₀ s = (1 - B⁻¹ * A) ^ s *ᵥ x₀ := by rfl

/-- Initial tester iterate `testerIterate A B x₀ 0 = x₀`. -/
@[simp] theorem testerIterate_zero (A B : Matrix n n ℝ) (x₀ : n → ℝ) :
    testerIterate A B x₀ 0 = x₀ := by simp [testerIterate_def]

/-- Successive tester iterate step matches `stationaryIterStep A B 0`. -/
theorem testerIterate_succ (A B : Matrix n n ℝ) (x₀ : n → ℝ) (s : ℕ) :
    testerIterate A B x₀ (s + 1) = stationaryIterStep A B 0 (testerIterate A B x₀ s) := by
  rw [testerIterate_def, pow_succ', ← Matrix.mulVec_mulVec, ← testerIterate_def,
    stationaryIterStep_zero_eq]

/-- Tester convergence ratio `ϱ_B = ‖x_m‖_A / ‖x_{m-1}‖_A` from Algorithm 1. -/
noncomputable def testerEnergyRatio (A B : Matrix n n ℝ) (x₀ : n → ℝ) (m : ℕ) : ℝ :=
  A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ m)) /
    A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ (m - 1)))

/-- Definitional expansion of `testerEnergyRatio`. -/
theorem testerEnergyRatio_def (A B : Matrix n n ℝ) (x₀ : n → ℝ) (m : ℕ) :
    testerEnergyRatio A B x₀ m =
      A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ m)) /
        A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ (m - 1))) := by rfl

/-- Normalized near-null candidate vector `w = x_m / ‖x_m‖` from Algorithm 1. -/
noncomputable def testerUnitVector (A B : Matrix n n ℝ) (x₀ : n → ℝ) (m : ℕ) : n → ℝ :=
  ‖WithLp.toLp 2 (testerIterate A B x₀ m)‖⁻¹ • testerIterate A B x₀ m

/-- Definitional expansion of `testerUnitVector`. -/
theorem testerUnitVector_def (A B : Matrix n n ℝ) (x₀ : n → ℝ) (m : ℕ) :
    testerUnitVector A B x₀ m =
      ‖WithLp.toLp 2 (testerIterate A B x₀ m)‖⁻¹ • testerIterate A B x₀ m := by rfl

/-- When `testerIterate A B x₀ m ≠ 0`, `testerUnitVector A B x₀ m` has Euclidean norm `1`. -/
theorem norm_testerUnitVector {A B : Matrix n n ℝ} {x₀ : n → ℝ} {m : ℕ}
    (hm : testerIterate A B x₀ m ≠ 0) :
    ‖WithLp.toLp 2 (testerUnitVector A B x₀ m)‖ = 1 := by
  have hr : ‖WithLp.toLp 2 (testerIterate A B x₀ m)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hm (congr_arg WithLp.ofLp h)
  rw [testerUnitVector_def, show WithLp.toLp 2 (‖WithLp.toLp 2 (testerIterate A B x₀ m)‖⁻¹ •
    testerIterate A B x₀ m) = ‖WithLp.toLp 2 (testerIterate A B x₀ m)‖⁻¹ •
    WithLp.toLp 2 (testerIterate A B x₀ m) by rfl, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hr]

/-- A nonzero tester vector yields a nonzero `testerUnitVector`. -/
theorem testerUnitVector_ne_zero {A B : Matrix n n ℝ} {x₀ : n → ℝ} {m : ℕ}
    (hm : testerIterate A B x₀ m ≠ 0) : testerUnitVector A B x₀ m ≠ 0 := fun h0 ↦ by
  have h1 := norm_testerUnitVector hm
  rw [show WithLp.toLp 2 (testerUnitVector A B x₀ m) = 0 from congr_arg (WithLp.toLp 2) h0,
    norm_zero] at h1
  norm_num at h1

/-- Energy-norm contraction bound for `testerIterate`: `‖x_s‖_A ≤ ρ ^ s * ‖x₀‖_A`. -/
theorem energyNorm_testerIterate_le_pow {A B : Matrix n n ℝ} {ρ : ℝ} (hB : IsAConvergent A B ρ)
    (x₀ : n → ℝ) (s : ℕ) :
    A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ s)) ≤
      ρ ^ s * A.energyNorm (WithLp.toLp 2 x₀) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [testerIterate_succ, stationaryIterStep_zero_eq, pow_succ']
    have hB' := (isAConvergent_iff A B ρ).mp hB
    have hstep := hB'.2.2.2 (WithLp.toLp 2 (testerIterate A B x₀ s))
    simp only [Matrix.toLpLin_apply] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih hB'.2.1).trans_eq (mul_assoc _ _ _).symm)

private lemma testerIterate_prev_ne_zero {A B : Matrix n n ℝ} {x₀ : n → ℝ} {m : ℕ}
    (hm1 : 1 ≤ m) (hm : testerIterate A B x₀ m ≠ 0) : testerIterate A B x₀ (m - 1) ≠ 0 := by
  intro h0
  apply hm
  rw [← Nat.sub_add_cancel hm1, testerIterate_succ, stationaryIterStep_zero_eq, h0,
    Matrix.mulVec_zero]

private lemma dotProduct_mulVec_one_sub_inv_mul_comm {A B : Matrix n n ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) (x y : n → ℝ) :
    dotProduct x (A *ᵥ ((1 - B⁻¹ * A) *ᵥ y)) = dotProduct ((1 - B⁻¹ * A) *ᵥ x) (A *ᵥ y) := by
  have hAdj := Matrix.mul_one_sub_inv_transpose_mul hA B
  rw [hB.eq] at hAdj
  rw [Matrix.mulVec_mulVec, hAdj, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- Quadratic-form log-convexity of stationary tester iterates for symmetric `B`:
`energyQuad A x_{k+1} ^ 2 ≤ energyQuad A x_k * energyQuad A x_{k+2}`. -/
theorem energyQuad_testerIterate_sq_le_mul {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm)
    (x₀ : n → ℝ) (k : ℕ) :
    Matrix.energyQuad A (testerIterate A B x₀ (k + 1)) ^ 2 ≤
      Matrix.energyQuad A (testerIterate A B x₀ k) *
        Matrix.energyQuad A (testerIterate A B x₀ (k + 2)) := by
  have hEq : Matrix.energyQuad A (testerIterate A B x₀ (k + 1)) =
      dotProduct (testerIterate A B x₀ k) (A *ᵥ testerIterate A B x₀ (k + 2)) := by
    rw [testerIterate_succ (s := k + 1), stationaryIterStep_zero_eq,
      dotProduct_mulVec_one_sub_inv_mul_comm hA.isHermitian.isSymm hB, ← stationaryIterStep_zero_eq,
      ← testerIterate_succ, Matrix.energyQuad_apply]
  rw [hEq]
  exact dotProduct_mulVec_sq_le hA.posSemidef hA.isHermitian.isSymm _ _

private lemma energyNorm_toLp_sq {A : Matrix n n ℝ} (hA : A.PosSemidef) (v : n → ℝ) :
    A.energyNorm (WithLp.toLp 2 v) ^ 2 = Matrix.energyQuad A v := by
  rw [energyNorm_sq_eq_dotProduct hA, Matrix.energyQuad_apply, WithLp.ofLp_toLp]

/-- **Rayleigh quotient monotonicity** for Algorithm 1 tester iterates when `B` is symmetric:
`testerEnergyRatio A B x₀ m ≤ testerEnergyRatio A B x₀ (m + 1)`. -/
theorem testerEnergyRatio_le_succ {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm)
    {x₀ : n → ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hm : testerIterate A B x₀ m ≠ 0) :
    testerEnergyRatio A B x₀ m ≤ testerEnergyRatio A B x₀ (m + 1) := by
  have hm_prev := testerIterate_prev_ne_zero hm1 hm
  have ha_pos : 0 < A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ (m - 1))) :=
    lt_of_le_of_ne (A.energyNorm_nonneg _) (Ne.symm
      ((A.energyNorm_eq_zero_iff hA).not.mpr fun h ↦ hm_prev (congr_arg WithLp.ofLp h)))
  have hb_pos : 0 < A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ m)) :=
    lt_of_le_of_ne (A.energyNorm_nonneg _) (Ne.symm
      ((A.energyNorm_eq_zero_iff hA).not.mpr fun h ↦ hm (congr_arg WithLp.ofLp h)))
  have hlog := energyQuad_testerIterate_sq_le_mul hA hB x₀ (m - 1)
  rw [Nat.sub_add_cancel hm1, show m - 1 + 2 = m + 1 by omega,
    ← energyNorm_toLp_sq hA.posSemidef (testerIterate A B x₀ (m - 1)),
    ← energyNorm_toLp_sq hA.posSemidef (testerIterate A B x₀ m),
    ← energyNorm_toLp_sq hA.posSemidef (testerIterate A B x₀ (m + 1))] at hlog
  have hmul : A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ m)) ^ 2 ≤
      A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ (m - 1))) *
        A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ (m + 1))) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ha_pos.le (A.energyNorm_nonneg _)) ?_
    simpa only [mul_pow] using hlog
  simp only [testerEnergyRatio_def, Nat.add_sub_cancel]
  rw [div_le_div_iff₀ ha_pos hb_pos]
  nlinarith

/-- Monotonicity of `testerEnergyRatio` for `1 ≤ m₁ ≤ m₂` whenever `testerIterate A B x₀ m₂ ≠ 0`. -/
theorem testerEnergyRatio_mono {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm)
    {x₀ : n → ℝ} {m₁ m₂ : ℕ} (hm1 : 1 ≤ m₁) (hle : m₁ ≤ m₂)
    (hm₂ : testerIterate A B x₀ m₂ ≠ 0) :
    testerEnergyRatio A B x₀ m₁ ≤ testerEnergyRatio A B x₀ m₂ := by
  induction m₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk_ne := testerIterate_prev_ne_zero (by omega) hm₂
    simp only [Nat.add_sub_cancel] at hk_ne
    exact (ih hk_ne).trans (testerEnergyRatio_le_succ hA hB (by omega) hk_ne)

/-- Upper bound `testerEnergyRatio A B x₀ m ≤ ρ` for any `A`-convergent solver `B`. -/
theorem testerEnergyRatio_le_of_isAConvergent {A B : Matrix n n ℝ} {ρ : ℝ}
    (hB : IsAConvergent A B ρ) (x₀ : n → ℝ) {m : ℕ} (hm1 : 1 ≤ m) :
    testerEnergyRatio A B x₀ m ≤ ρ := by
  rw [testerEnergyRatio_def]
  have hB' := (isAConvergent_iff A B ρ).mp hB
  have hstep := hB'.2.2.2 (WithLp.toLp 2 (testerIterate A B x₀ (m - 1)))
  simp only [Matrix.toLpLin_apply, ← stationaryIterStep_zero_eq,
    ← testerIterate_succ, Nat.sub_add_cancel hm1] at hstep
  by_cases ha0 : A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ (m - 1))) = 0
  · rw [ha0, div_zero]; exact hB'.2.1
  · have ha_pos : 0 < A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ (m - 1))) :=
      lt_of_le_of_ne (A.energyNorm_nonneg _) (Ne.symm ha0)
    exact (div_le_iff₀ ha_pos).mpr hstep

/-- **Tester-to-Theorem-1 stall bridge**: when SPD `B` satisfies `A ≤ B`, `‖B‖ ≤ c₀ * ‖A‖`, and
a tester run stalls at iteration `m ≥ 1` (`ϱ < testerEnergyRatio A B x₀ m` with `0 ≤ ϱ < 1`),
`w = testerUnitVector A B x₀ m` satisfies the Theorem 1 stall inequality with `δ = 1 - ϱ ^ 2` and
hence is a near-null component of `A`:
`‖A *ᵥ w‖² ≤ c₀ * ‖A‖ * (1 - ϱ ^ 2) * ‖w‖_A² ≤ c₀ * (1 - ϱ ^ 2) * ‖A‖²`. -/
theorem nearNull_of_testerEnergyRatio_gt {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) {c₀ ϱ : ℝ} (hnorm : ‖B‖ ≤ c₀ * ‖A‖) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1)
    {x₀ : n → ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hm_ne : testerIterate A B x₀ m ≠ 0)
    (hstall : ϱ < testerEnergyRatio A B x₀ m) :
    let w := testerUnitVector A B x₀ m
    (1 - (1 - ϱ ^ 2)) * Matrix.energyQuad A w ≤ Matrix.energyQuad A ((1 - B⁻¹ * A) *ᵥ w) ∧
      dotProduct (A *ᵥ w) (A *ᵥ w) ≤ c₀ * ‖A‖ * (1 - ϱ ^ 2) * Matrix.energyQuad A w ∧
      dotProduct (A *ᵥ w) (A *ᵥ w) ≤ c₀ * (1 - ϱ ^ 2) * ‖A‖ ^ 2 := by
  intro w
  have hmono := hstall.le.trans (testerEnergyRatio_le_succ hA hB.isHermitian.isSymm hm1 hm_ne)
  rw [testerEnergyRatio_def, Nat.add_sub_cancel] at hmono
  have hbm_pos : 0 < A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ m)) :=
    lt_of_le_of_ne (A.energyNorm_nonneg _) (Ne.symm
      ((A.energyNorm_eq_zero_iff hA).not.mpr fun h ↦ hm_ne (congr_arg WithLp.ofLp h)))
  have hratio_m : ϱ * A.energyNorm (WithLp.toLp 2 (testerIterate A B x₀ m)) ≤
      A.energyNorm (WithLp.toLp 2 ((1 - B⁻¹ * A) *ᵥ testerIterate A B x₀ m)) := by
    rw [← stationaryIterStep_zero_eq, ← testerIterate_succ]
    exact (le_div_iff₀ hbm_pos).mp hmono
  set rinv : ℝ := ‖WithLp.toLp 2 (testerIterate A B x₀ m)‖⁻¹
  have hr_nn : 0 ≤ rinv := inv_nonneg.mpr (norm_nonneg _)
  have hw_vec : (1 - B⁻¹ * A) *ᵥ w = rinv • ((1 - B⁻¹ * A) *ᵥ testerIterate A B x₀ m) := by
    rw [show w = rinv • testerIterate A B x₀ m from rfl, Matrix.mulVec_smul]
  have hsmul (v : n → ℝ) :
      A.energyNorm (WithLp.toLp 2 (rinv • v)) = rinv * A.energyNorm (WithLp.toLp 2 v) :=
    (Matrix.energyNorm_smul hA rinv (WithLp.toLp 2 v)).trans (by rw [Real.norm_of_nonneg hr_nn])
  have hnorm_w : ϱ * A.energyNorm (WithLp.toLp 2 w) ≤
      A.energyNorm (WithLp.toLp 2 ((1 - B⁻¹ * A) *ᵥ w)) := by
    rw [hw_vec, hsmul, show w = rinv • testerIterate A B x₀ m from rfl, hsmul]
    nlinarith
  have hquad_stall :
      (1 - (1 - ϱ ^ 2)) * Matrix.energyQuad A w ≤ Matrix.energyQuad A ((1 - B⁻¹ * A) *ᵥ w) := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hϱ0 (A.energyNorm_nonneg _)) hnorm_w 2
    rw [mul_pow, energyNorm_sq_eq_dotProduct hA.posSemidef,
      energyNorm_sq_eq_dotProduct hA.posSemidef] at hsq
    simpa only [sub_sub_cancel, ← Matrix.energyQuad_apply] using hsq
  have hδ : 0 ≤ 1 - ϱ ^ 2 := by nlinarith
  have hthm1 := nearNullComponent_norm_sq_le hA hB hAB hnorm hδ hquad_stall
  have hAw : Matrix.energyQuad A w ≤ ‖A‖ := by
    have hle := (loewner_le_iff_dotProduct_mulVec ((Matrix.isSymm_one.smul ‖A‖).sub
      hA.isHermitian.isSymm)).mp (posSemidef_le_l2_opNorm_smul_one hA.posSemidef) w
    have hww : dotProduct w w = 1 := by
      have hnw := norm_testerUnitVector hm_ne
      have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = dotProduct w w := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      rw [← hsq, hnw, one_pow]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hww, mul_one,
      ← Matrix.energyQuad_apply] at hle
    exact hle
  have hc₀_nn : 0 ≤ c₀ := by
    have : Nonempty n := by
      rcases Function.ne_iff.mp hm_ne with ⟨i, _⟩; exact ⟨i⟩
    exact le_trans zero_le_one (one_le_of_posDef_le_l2_opNorm hA hAB hnorm)
  refine ⟨hquad_stall, hthm1, hthm1.trans ?_⟩
  calc c₀ * ‖A‖ * (1 - ϱ ^ 2) * Matrix.energyQuad A w
    _ ≤ c₀ * ‖A‖ * (1 - ϱ ^ 2) * ‖A‖ :=
        mul_le_mul_of_nonneg_left hAw (mul_nonneg (mul_nonneg hc₀_nn (norm_nonneg A)) hδ)
    _ = c₀ * (1 - ϱ ^ 2) * ‖A‖ ^ 2 := by ring

end TesterAndStall

/-! ### 3. Candidate prolongation, SA-AMG smoothing weights, and orthogonal search bounds -/

section CandidateAndOrthogonalBounds

variable {n J : Type*}

/-- Candidate-preserving aggregation prolongation `P = diag(w) * aggProlongation G`: places a
nonzero vector `w` identically in the column range of `P` via `P *ᵥ 1 = w`. -/
def candidateAggProlongation [DecidableEq n] (G : J → Finset n) (w : n → ℝ) : Matrix n J ℝ :=
  Matrix.of fun i j ↦ if i ∈ G j then w i else 0

/-- Definitional expansion of `candidateAggProlongation`. -/
theorem candidateAggProlongation_def [DecidableEq n] (G : J → Finset n) (w : n → ℝ) :
    candidateAggProlongation G w = Matrix.of fun i j ↦ if i ∈ G j then w i else 0 := by rfl

/-- Entrywise evaluation of `candidateAggProlongation`. -/
@[simp] theorem candidateAggProlongation_apply [DecidableEq n] (G : J → Finset n) (w : n → ℝ)
    (i : n) (j : J) : candidateAggProlongation G w i j = if i ∈ G j then w i else 0 := by rfl

/-- Matrix-product characterization `candidateAggProlongation G w = diag(w) * aggProlongation G`. -/
theorem candidateAggProlongation_eq_diagonal_mul [Fintype n] [DecidableEq n] (G : J → Finset n)
    (w : n → ℝ) :
    candidateAggProlongation G w = Matrix.diagonal w * Matrix.aggProlongation G := by
  ext i j
  simp [candidateAggProlongation_apply, Matrix.diagonal_mul, Matrix.aggProlongation_apply]

private lemma candidateAggProlongation_mulVec [Fintype J] [DecidableEq n] (G : J → Finset n)
    (w : n → ℝ) (u : J → ℝ) (i : n) :
    (candidateAggProlongation G w *ᵥ u) i = w i * (Matrix.aggProlongation G *ᵥ u) i := by
  simp only [Matrix.mulVec, dotProduct, candidateAggProlongation_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ G j <;> simp [hi]

/-- For any aggregate partition `G`, `candidateAggProlongation G w` interpolates the constant
coarse vector `1` exactly to `w`. -/
theorem candidateAggProlongation_mulVec_const_one [Fintype J] [DecidableEq n]
    {G : J → Finset n} (hG : Matrix.IsAggregatePartition G) (w : n → ℝ) :
    candidateAggProlongation G w *ᵥ (fun _ ↦ 1) = w := by
  ext i
  rw [candidateAggProlongation_mulVec, hG.aggProlongation_mulVec_const_one, mul_one]

/-- When `G` is a disjoint aggregate family and `w` is nonzero on at least one node of every
aggregate, `candidateAggProlongation G w` has injective matrix-vector product. -/
theorem candidateAggProlongation_mulVec_injective [Fintype J] [DecidableEq n]
    {G : J → Finset n} (hG : Matrix.IsAggregateFamily G) {w : n → ℝ}
    (hw : ∀ j : J, ∃ i ∈ G j, w i ≠ 0) :
    Function.Injective (candidateAggProlongation G w).mulVec := by
  intro u₁ u₂ hu; ext j; rcases hw j with ⟨i, hiG, hwi⟩
  have hrow := congr_fun hu i
  rw [candidateAggProlongation_mulVec, candidateAggProlongation_mulVec,
    hG.aggProlongation_mulVec_of_mem (R := ℝ) u₁ hiG,
    hG.aggProlongation_mulVec_of_mem (R := ℝ) u₂ hiG] at hrow
  exact mul_left_cancel₀ hwi hrow

/-- Positive definiteness of the SA-AMG coarse matrix for `candidateAggProlongation` and `A ≤ D`
smoother at any smoothing weight `0 ≤ ω < 1`. -/
theorem posDef_saCoarseMatrix_candidateAgg_of_posDef_le [Fintype n] [DecidableEq n] [Finite J]
    {A D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) (hAD : A ≤ D) {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω1 : ω < 1) {G : J → Finset n} (hG : Matrix.IsAggregateFamily G) {w : n → ℝ}
    (hw : ∀ j : J, ∃ i ∈ G j, w i ≠ 0) :
    (saCoarseMatrix A D ω (candidateAggProlongation G w)).PosDef := by
  cases nonempty_fintype J
  exact posDef_saCoarseMatrix_of_posDef_le hA hD hAD hω0 hω1
    (candidateAggProlongation_mulVec_injective hG hw)

/-- Specialization of SA-AMG coarse positive definiteness to smoothing weight `0.66`
(Subsection 5.1). -/
theorem posDef_saCoarseMatrix_candidateAgg_zero_sixtySix [Fintype n] [DecidableEq n] [Finite J]
    {A D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) (hAD : A ≤ D) {G : J → Finset n}
    (hG : Matrix.IsAggregateFamily G) {w : n → ℝ} (hw : ∀ j : J, ∃ i ∈ G j, w i ≠ 0) :
    (saCoarseMatrix A D (66 / 100 : ℝ) (candidateAggProlongation G w)).PosDef :=
  posDef_saCoarseMatrix_candidateAgg_of_posDef_le hA hD hAD (by norm_num) (by norm_num) hG hw

/-- Multi-candidate SA-AMG prolongation (Subsection 5.1): orthonormal columns produced by modified
Gram–Schmidt yield an injective `mulVec` map, ensuring SPD Galerkin coarse operators. -/
theorem orthonormal_cols_injective_mulVec [Fintype n] {d : ℕ}
    {V : Matrix n (Fin d) ℝ}
    (hV : Orthonormal ℝ (fun j : Fin d ↦ WithLp.toLp 2 (fun i : n ↦ V i j))) :
    Function.Injective V.mulVec := by
  intro c₁ c₂ hc
  have hlin : LinearIndependent ℝ (fun j : Fin d ↦ WithLp.toLp 2 (fun i : n ↦ V i j)) :=
    hV.linearIndependent
  have hsum : ∑ j : Fin d, c₁ j • WithLp.toLp 2 (fun i : n ↦ V i j) =
      ∑ j : Fin d, c₂ j • WithLp.toLp 2 (fun i : n ↦ V i j) := by
    ext i; have hi := congr_fun hc i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  ext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin (c₁ - c₂) (by
    simp [sub_smul, Finset.sum_sub_distrib, hsum]) j)

/-- Any family of nonzero pairwise `A`-orthogonal vectors for SPD `A` is linearly independent. -/
theorem linearIndependent_of_aOrthogonal [Fintype n] {ι : Type*} [Finite ι] {A : Matrix n n ℝ}
    (hA : A.PosDef) {v : ι → (n → ℝ)} (hnz : ∀ i, v i ≠ 0)
    (horth : ∀ i j, i ≠ j → dotProduct (v i) (A *ᵥ v j) = 0) :
    LinearIndependent ℝ v := by
  classical
  cases nonempty_fintype ι
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have hdot : dotProduct (v j) (A *ᵥ ∑ i : ι, c i • v i) = 0 := by
    rw [hc, Matrix.mulVec_zero, dotProduct_zero]
  rw [Matrix.mulVec_sum, dotProduct_sum] at hdot
  simp_rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hdot
  have hsingle : ∑ i : ι, c i * dotProduct (v j) (A *ᵥ v i) =
      c j * dotProduct (v j) (A *ᵥ v j) :=
    Finset.sum_eq_single j (fun i _ hij ↦ by rw [horth j i hij.symm, mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)
  rw [hsingle] at hdot
  have hpos : 0 < dotProduct (v j) (A *ᵥ v j) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos (hnz j)
  exact (mul_eq_zero.mp hdot).resolve_right hpos.ne'

/-- **Finite-step orthogonal direction bound** (Section 4): for an `n × n` SPD matrix `A`, there
cannot be more than `n` nonzero pairwise `A`-orthogonal search directions. -/
theorem card_le_of_aOrthogonal [Fintype n] {ι : Type*} [Fintype ι] {A : Matrix n n ℝ}
    (hA : A.PosDef) {v : ι → (n → ℝ)} (hnz : ∀ i, v i ≠ 0)
    (horth : ∀ i j, i ≠ j → dotProduct (v i) (A *ᵥ v j) = 0) :
    Fintype.card ι ≤ Fintype.card n :=
  (linearIndependent_of_aOrthogonal hA hnz horth).fintype_card_le_finrank.trans_eq
    (Module.finrank_fintype_fun_eq_card ℝ)

end CandidateAndOrthogonalBounds

/-! ### 4. End-to-end adaptive step invariant and concrete `Fin 4` witness -/

section AdaptiveStepAndWitness

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **End-to-end adaptive step invariant (Sections 2–5)**: given SPD `A`, initial SPD `B₀` with
`A ≤ B₀` and `‖B₀‖ ≤ c₀ * ‖A‖`, and a list `Bs` of SPD solvers satisfying `A ≤ B_j` and
`‖B_j‖ ≤ c₀ * ‖A‖`, the current composite solver `B = compositeSolverList A B₀ Bs` preserves all
norm-equivalence invariants. If testing `B` stalls above `ϱ ∈ [0, 1)` at iteration `m ≥ 1`, then:
(1) `w = testerUnitVector A B x₀ m` is a near-null vector of `A` (`‖A *ᵥ w‖² ≤ c₀ (1 - ϱ²) ‖A‖²`);
(2) whenever `w` satisfies the entrywise near-null residual condition `‖(A *ᵥ w) i‖ < A i i |w i|`
with `w i ≠ 0`, the modularity Luby partition `G` of `nearNullStrengthMatrix A w` produces a
candidate prolongation `P = candidateAggProlongation G w` with `P *ᵥ 1 = w`, SPD SA-AMG coarse
matrix at `ω = 0.66` for any smoother `D ≥ A`, and an SPD exact two-grid solver `B_tg` damping `w`;
(3) appending any `A`-convergent `B_new` with `‖rightSymmSmoother A B_new‖ ≤ c₀ * ‖A‖` preserves
SPD, `A ≤ ·`, `A`-convergence, and `‖·‖ ≤ c₀ * ‖A‖`. -/
theorem adaptive_step_invariant {A B₀ : Matrix n n ℝ} (hA : A.PosDef) (hB₀ : B₀.PosDef)
    (hAB₀ : A ≤ B₀) {c₀ : ℝ} (hnorm₀ : ‖B₀‖ ≤ c₀ * ‖A‖) {Bs : List (Matrix n n ℝ)}
    (hBs : ∀ B ∈ Bs, B.PosDef ∧ A ≤ B ∧ ‖B‖ ≤ c₀ * ‖A‖)
    {ϱ : ℝ} (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) {x₀ : n → ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (hm_ne : testerIterate A (compositeSolverList A B₀ Bs) x₀ m ≠ 0)
    (hstall : ϱ < testerEnergyRatio A (compositeSolverList A B₀ Bs) x₀ m) :
    let B := compositeSolverList A B₀ Bs
    let w := testerUnitVector A B x₀ m
    B.PosDef ∧ A ≤ B ∧ (∃ ρ, IsAConvergent A B ρ) ∧ ‖B‖ ≤ c₀ * ‖A‖ ∧
      dotProduct (A *ᵥ w) (A *ᵥ w) ≤ c₀ * ‖A‖ * (1 - ϱ ^ 2) * Matrix.energyQuad A w ∧
      dotProduct (A *ᵥ w) (A *ᵥ w) ≤ c₀ * (1 - ϱ ^ 2) * ‖A‖ ^ 2 ∧
      ((∀ i : n, w i ≠ 0 ∧ ‖(A *ᵥ w) i‖ < A i i * |w i|) →
        let W := nearNullStrengthMatrix A w
        let G := lubyAggregates (modularityMatrix W)
        let P := candidateAggProlongation G w
        (∀ i : n, 0 < rowSums W i) ∧ Matrix.IsAggregatePartition G ∧
          P *ᵥ (fun _ ↦ 1) = w ∧ Function.Injective P.mulVec ∧
          ∀ {D : Matrix n n ℝ}, D.PosDef → A ≤ D →
            (saCoarseMatrix A D (66 / 100 : ℝ) P).PosDef ∧
            ∀ {S : Matrix n n ℝ} {ρ_S : ℝ}, IsAConvergent A S ρ_S →
              let B_tg := twoGridSolver A S P (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹
              B_tg.PosDef ∧ A.energyNorm (WithLp.toLp 2 ((1 - B_tg⁻¹ * A) *ᵥ w)) ≤
                ρ_S * A.energyNorm (WithLp.toLp 2 (S⁻¹ *ᵥ (A *ᵥ w)))) ∧
      ∀ {B_new : Matrix n n ℝ} {ρ_new : ℝ}, IsAConvergent A B_new ρ_new →
        ‖Matrix.rightSymmSmoother A B_new‖ ≤ c₀ * ‖A‖ →
        let B_next := compositeSolverList A B₀ (Bs ++ [B_new])
        B_next.PosDef ∧ A ≤ B_next ∧ (∃ ρ, IsAConvergent A B_next ρ) ∧
          ‖B_next‖ ≤ c₀ * ‖A‖ := by
  intro B w
  have hcomp := compositeSolverList_norm_equiv_of_posDef_le hA hB₀ hAB₀ hnorm₀ hBs
  have hnn := nearNull_of_testerEnergyRatio_gt hA hcomp.1 hcomp.2.1 hcomp.2.2.2 hϱ0 hϱ1 hm1
    hm_ne hstall
  refine ⟨hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2, hnn.2.1, hnn.2.2, ?_, ?_⟩
  · intro hres W G P
    have hrW : ∀ i : n, 0 < rowSums W i := fun i ↦
      pos_rowSums_nearNullStrengthMatrix_of_norm_lt A (hres i).1 (hres i).2
    have hpart : Matrix.IsAggregatePartition G := isAggregatePartition_lubyAggregates _
    have hw_agg : ∀ j : lubyAggregateSet (modularityMatrix W), ∃ i ∈ G j, w i ≠ 0 := fun j ↦ by
      rcases lubyAggregates_nonempty _ j with ⟨i, hi⟩; exact ⟨i, hi, (hres i).1⟩
    have hP_inj := candidateAggProlongation_mulVec_injective hpart.isAggregateFamily hw_agg
    refine ⟨hrW, hpart, candidateAggProlongation_mulVec_const_one hpart w, hP_inj, ?_⟩
    intro D hD hAD
    refine ⟨posDef_saCoarseMatrix_candidateAgg_zero_sixtySix hA hD hAD hpart.isAggregateFamily
      hw_agg, ?_⟩
    intro S ρ_S hS B_tg
    have hAc_pd : (Matrix.amgCoarseMatrix Pᵀ A P).PosDef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posDef_amgCoarseMatrix hA hP_inj
    exact ⟨posDef_twoGridSolver hA hS P hAc_pd.inv.posSemidef,
      twoGridSolver_exactCoarse_mulVec_range_le hA hS hP_inj
        (candidateAggProlongation_mulVec_const_one hpart w)⟩
  · intro B_new ρ_new hBnew hnorm_new B_next
    rw [show B_next = compositeSolver A B B_new by exact compositeSolverList_snoc A B₀ B_new Bs]
    obtain ⟨ρ_c, hc⟩ := hcomp.2.2.1
    exact ⟨posDef_compositeSolver hA hcomp.1 hBnew,
      le_compositeSolver hA hcomp.1 hcomp.2.1 hBnew,
      ⟨ρ_new ^ 2 * ρ_c, isAConvergent_compositeSolver hA hcomp.1 hc hBnew⟩,
      l2_opNorm_compositeSolver_le_mul hA hcomp.1 hBnew hnorm_new⟩

private def adaptWitStrength : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 4
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 3
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

private def adaptWitA : Matrix (Fin 4) (Fin 4) ℝ :=
  (10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - adaptWitStrength

private lemma adaptWitA_quad (v : Fin 4 → ℝ) :
    dotProduct v (adaptWitA *ᵥ v) =
      4 * (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + 3 * (v 2 - v 3) ^ 2 +
        (6 * v 0 ^ 2 + 5 * v 1 ^ 2 + 6 * v 2 ^ 2 + 7 * v 3 ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, adaptWitA, adaptWitStrength,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    Fin.isValue]
  norm_num; ring

private lemma adaptWitA_posDef : adaptWitA.PosDef := by
  have hsym : adaptWitA.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [adaptWitA, adaptWitStrength]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv ↦ ?_
  rw [star_trivial, adaptWitA_quad]; rcases Function.ne_iff.mp hv with ⟨i, hi⟩
  fin_cases i <;> dsimp at hi <;> nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (v 0),
    sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 0 - v 1),
    sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3)]

private lemma adaptWitA_le_twenty : adaptWitA ≤ (20 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [loewner_le_iff_dotProduct_mulVec
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [adaptWitA, adaptWitStrength])]
  intro v; rw [adaptWitA_quad]
  simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul, Pi.smul_apply,
    Fin.sum_univ_four, Fin.isValue]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
    sq_nonneg (v 0 + v 1), sq_nonneg (v 1 + v 2), sq_nonneg (v 2 + v 3)]

private def adaptWitB₀ : Matrix (Fin 4) (Fin 4) ℝ := (20 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

private def adaptWitX₀ : Fin 4 → ℝ := fun _ ↦ 1

/-- **Non-vacuity witness for Section 4**: concrete `Fin 4` non-diagonal SPD matrix `A`, pre-solver
`B₀ = 20 • 1`, and initial vector `x₀ = 1` jointly witnessing tester stall (`3 / 5 < ϱ_B`),
Theorem 1 near-null characterization, Section 5 Luby aggregation + SA-AMG `0.66` coarse SPD,
and composite solver update invariants. -/
theorem exists_adaptiveProcess_witness_fin_four :
    ∃ (A B₀ : Matrix (Fin 4) (Fin 4) ℝ) (x₀ : Fin 4 → ℝ) (c₀ ϱ : ℝ),
      A 0 1 ≠ 0 ∧ 1 ≤ c₀ ∧ 0 ≤ ϱ ∧ ϱ < 1 ∧ A.PosDef ∧ B₀.PosDef ∧ A ≤ B₀ ∧
        ‖B₀‖ ≤ c₀ * ‖A‖ ∧ testerIterate A B₀ x₀ 1 ≠ 0 ∧
        ϱ < testerEnergyRatio A B₀ x₀ 1 ∧
        let w := testerUnitVector A B₀ x₀ 1
        dotProduct (A *ᵥ w) (A *ᵥ w) ≤ c₀ * (1 - ϱ ^ 2) * ‖A‖ ^ 2 ∧
        (∀ i : Fin 4, w i ≠ 0 ∧ ‖(A *ᵥ w) i‖ < A i i * |w i|) ∧
        let G := lubyAggregates (modularityMatrix (nearNullStrengthMatrix A w))
        let P := candidateAggProlongation G w
        Matrix.IsAggregatePartition G ∧ P *ᵥ (fun _ ↦ 1) = w ∧
          (saCoarseMatrix A B₀ (66 / 100 : ℝ) P).PosDef := by
  have hB₀ : adaptWitB₀.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hB₀_inv : adaptWitB₀⁻¹ = (20⁻¹ : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [adaptWitB₀])
  have hnorm_B₀ : ‖adaptWitB₀‖ ≤ (2 : ℝ) * ‖adaptWitA‖ := by
    have hA10 : (10 : ℝ) ≤ ‖adaptWitA‖ := by
      simpa [adaptWitA, adaptWitStrength] using diag_le_l2_opNorm adaptWitA_posDef.posSemidef 0
    have hB20 : ‖adaptWitB₀‖ ≤ 20 := by
      rw [adaptWitB₀, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) Matrix.l2_opNorm_one_le
    linarith
  have hx1_eq :
      testerIterate adaptWitA adaptWitB₀ adaptWitX₀ 1 = ![14 / 20, 15 / 20, 14 / 20, 13 / 20] := by
    rw [testerIterate_def, pow_one, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hB₀_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [adaptWitA, adaptWitStrength, adaptWitX₀, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four] <;> norm_num
  have hx1_ne : testerIterate adaptWitA adaptWitB₀ adaptWitX₀ 1 ≠ 0 := fun h0 ↦ by
    have hval := congr_fun h0 0; rw [hx1_eq] at hval; norm_num at hval
  have hstall : (3 / 5 : ℝ) < testerEnergyRatio adaptWitA adaptWitB₀ adaptWitX₀ 1 := by
    rw [testerEnergyRatio_def, Nat.sub_self, testerIterate_zero]
    have hq0 : adaptWitA.energyNorm (WithLp.toLp 2 adaptWitX₀) ^ 2 = 24 := by
      rw [energyNorm_sq_eq_dotProduct adaptWitA_posDef.posSemidef, adaptWitA_quad]
      norm_num [adaptWitX₀]
    have hq1 :
        adaptWitA.energyNorm (WithLp.toLp 2 (testerIterate adaptWitA adaptWitB₀ adaptWitX₀ 1)) ^ 2 =
          1167 / 100 := by
      rw [energyNorm_sq_eq_dotProduct adaptWitA_posDef.posSemidef, hx1_eq, adaptWitA_quad]
      norm_num
    have hden : 0 < adaptWitA.energyNorm (WithLp.toLp 2 adaptWitX₀) :=
      lt_of_le_of_ne (adaptWitA.energyNorm_nonneg _) (Ne.symm (by
        intro h0; rw [h0, zero_pow two_ne_zero] at hq0; norm_num at hq0))
    rw [lt_div_iff₀ hden]
    refine lt_of_pow_lt_pow_left₀ 2 (adaptWitA.energyNorm_nonneg _) ?_
    rw [mul_pow, hq0, hq1]; norm_num
  have hnn := nearNull_of_testerEnergyRatio_gt adaptWitA_posDef hB₀ adaptWitA_le_twenty hnorm_B₀
    (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1) (le_refl 1) hx1_ne hstall
  have hres : ∀ i : Fin 4,
      testerUnitVector adaptWitA adaptWitB₀ adaptWitX₀ 1 i ≠ 0 ∧
        ‖(adaptWitA *ᵥ testerUnitVector adaptWitA adaptWitB₀ adaptWitX₀ 1) i‖ <
          adaptWitA i i * |testerUnitVector adaptWitA adaptWitB₀ adaptWitX₀ 1 i| := by
    have hr : 0 < ‖WithLp.toLp 2 (testerIterate adaptWitA adaptWitB₀ adaptWitX₀ 1)‖ :=
      norm_pos_iff.mpr fun h ↦ hx1_ne (congr_arg WithLp.ofLp h)
    have hr_inv : 0 < ‖WithLp.toLp 2 (testerIterate adaptWitA adaptWitB₀ adaptWitX₀ 1)‖⁻¹ :=
      inv_pos.mpr hr
    intro i; refine ⟨?_, ?_⟩
    · rw [testerUnitVector_def, Pi.smul_apply, smul_eq_mul]
      refine mul_ne_zero hr_inv.ne' ?_; rw [hx1_eq]; fin_cases i <;> norm_num
    · rw [testerUnitVector_def, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hr_inv]
      rw [mul_left_comm]
      refine mul_lt_mul_of_pos_left ?_ hr_inv
      rw [hx1_eq]
      fin_cases i <;> simp [adaptWitA, adaptWitStrength, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] <;> norm_num
  set w := testerUnitVector adaptWitA adaptWitB₀ adaptWitX₀ 1
  set G := lubyAggregates (modularityMatrix (nearNullStrengthMatrix adaptWitA w))
  have hpart : Matrix.IsAggregatePartition G := isAggregatePartition_lubyAggregates _
  have hw_agg : ∀ j, ∃ i ∈ G j, w i ≠ 0 := fun j ↦ by
    rcases lubyAggregates_nonempty _ j with ⟨i, hi⟩; exact ⟨i, hi, (hres i).1⟩
  exact ⟨adaptWitA, adaptWitB₀, adaptWitX₀, 2, 3 / 5, by simp [adaptWitA, adaptWitStrength],
    by norm_num, by norm_num, by norm_num, adaptWitA_posDef, hB₀, adaptWitA_le_twenty, hnorm_B₀,
    hx1_ne, hstall, hnn.2.2, hres, hpart, candidateAggProlongation_mulVec_const_one hpart w,
    posDef_saCoarseMatrix_candidateAgg_zero_sixtySix adaptWitA_posDef hB₀ adaptWitA_le_twenty
      hpart.isAggregateFamily hw_agg⟩

end AdaptiveStepAndWitness

end Papers.arxiv_2509_09023
