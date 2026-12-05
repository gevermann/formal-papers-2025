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
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Local Nonlinear Pressure-Coupled Solvability of the Discrete Space-Time System

This module formalizes (under standard Lean axioms) single-slab local nonlinear pressure-coupled
solvability via Picard/Banach fixed-point contraction (`ContractingWith`) for the `6 × 6` discrete
space-time variational system `IsDiscreteSpaceTimeSolution` from Mukthesh Mahadev and Marc
Gerritsma, *"Space-time discretization for barotropic flow stemming from a multisymplectic
variational formulation"*, `arXiv:2512.08841v1` (Sections 5.3, 5.4, and 7.1; see
`NonlinearStackedSolvability` for multi-slab nonlinear time-stacking).

## Main declarations

- `discreteGrad2DMatrix_const_id`: the discrete deformation gradient of the constant-in-time
  reference configuration equals the `2 × 2` identity matrix everywhere.
- `existsUnique_nonlinear_isDiscreteSpaceTimeSolution_picard`: quantitative Picard/Banach
  contraction existence and uniqueness on `Metric.closedBall 0 R` for Lipschitz pressure laws.
- `existsUnique_nonlinear_isDiscreteSpaceTimeSolution_local`: local nonlinear well-posedness for
  any `C^1` barotropic pressure law `P_law : (0, ∞) → ℝ`.
- `existsUnique_nonlinear_isDiscreteSpaceTimeSolution_of_small_stiffness`: fixed-`ρ₀` local
  nonlinear well-posedness in the small-stiffness regime around equilibrium `P_law 1 = 0`.
- `matrix_mulVec_norm_le_of_entry`, `discreteGrad2DMatrix_sub`,
  `exists_discreteGrad2DMatrix_entry_bound`, `det_near_id_bounds`, `norm_constTimeTrace_le`,
  `norm_forwardTimeAntideriv_le`, `lipschitzOn_Icc_of_contDiffOn_Ioi`: norm, Jacobian determinant,
  and local Lipschitz bounds shared with `NonlinearStackedSolvability`.
-/

namespace Papers.arxiv_2512_08841

open Matrix MeasureTheory Set
open scoped BigOperators Interval NNReal Polynomial

public section

private lemma sum_prod3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α × β × γ → ℝ) : (∑ x : α × β × γ, f x) = ∑ a : α, ∑ b : β, ∑ c : γ, f (a, b, c) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _

private lemma poly_eval_continuous (q : ℝ[X]) : Continuous fun x : ℝ ↦ q.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

private lemma continuous_basis3 (p q r : ℝ[X]) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ p.eval x.1 * q.eval x.2.1 * r.eval x.2.2 :=
  (((poly_eval_continuous p).comp continuous_fst).mul
    ((poly_eval_continuous q).comp (continuous_fst.comp continuous_snd))).mul
    ((poly_eval_continuous r).comp (continuous_snd.comp continuous_snd))

/-! ## 4. Local Nonlinear Pressure-Coupled Solvability via Picard Contraction -/

private def refCube : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)

private lemma isCompact_refCube : IsCompact refCube :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma basis3_cube_bound (p q r : ℝ[X]) :
    ∃ B ≥ (0 : ℝ), ∀ x y t : ℝ, (x, y, t) ∈ refCube →
      |p.eval x * q.eval y * r.eval t| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_refCube.exists_bound_of_continuousOn
    (continuous_basis3 p q r).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x y t hp ↦ ?_⟩
  have h := hB (x, y, t) hp
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

private lemma backwardTimeAntideriv_sub {N Nt : ℕ} (R₁ R₂ : PrimalNodeIdx N Nt → ℝ) :
    backwardTimeAntideriv (R₁ - R₂) = backwardTimeAntideriv R₁ - backwardTimeAntideriv R₂ := by
  rw [sub_eq_add_neg, backwardTimeAntideriv_add, backwardTimeAntideriv_neg, ← sub_eq_add_neg]

private lemma spaceTimeRefIntegral_eq_prodIntegral_on (f : ℝ → ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) refCube) :
    spaceTimeRefIntegral f = ∫ p : ℝ × ℝ × ℝ in refCube, f p.1 p.2.1 p.2.2 := by
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hint : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (I ×ˢ (I ×ˢ I))
      (volume.prod (volume.prod volume)) := by
    rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
    exact hf.integrableOn_compact isCompact_refCube
  change spaceTimeRefIntegral f = ∫ p : ℝ × ℝ × ℝ in I ×ˢ (I ×ˢ I), f p.1 p.2.1 p.2.2
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) hint,
    spaceTimeRefIntegral_apply, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have hfx : ContinuousOn (fun q : ℝ × ℝ ↦ f x q.1 q.2) (I ×ˢ I) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun q hq ↦ ⟨hx, hq⟩
  have hint_x : IntegrableOn (fun q : ℝ × ℝ ↦ f x q.1 q.2) (I ×ˢ I) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hfx.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [MeasureTheory.setIntegral_prod (fun q : ℝ × ℝ ↦ f x q.1 q.2) hint_x,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma spaceTimeRefIntegral_sub_on {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) refCube)
    (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) refCube) :
    spaceTimeRefIntegral (fun x y t ↦ f x y t - g x y t) =
      spaceTimeRefIntegral f - spaceTimeRefIntegral g := by
  rw [spaceTimeRefIntegral_eq_prodIntegral_on _ (hf.sub hg),
    spaceTimeRefIntegral_eq_prodIntegral_on f hf, spaceTimeRefIntegral_eq_prodIntegral_on g hg]
  exact MeasureTheory.integral_sub (hf.integrableOn_compact isCompact_refCube)
    (hg.integrableOn_compact isCompact_refCube)

private lemma velocityMassMatrix_inv_eq_smul {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) :
    (velocityMassMatrix ξ η τ ρ₀)⁻¹ = ρ₀⁻¹ • (velocityMassMatrix ξ η τ 1)⁻¹ := by
  have hM : velocityMassMatrix ξ η τ ρ₀ = ρ₀ • velocityMassMatrix ξ η τ 1 := by
    ext a b
    rw [Matrix.smul_apply, smul_eq_mul, velocityMassMatrix_apply, velocityMassMatrix_apply]
    simp_rw [mul_assoc, one_mul]
    have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
        psi1TauBasis ξ η τ a p.1 p.2.1 p.2.2 * psi1TauBasis ξ η τ b p.1 p.2.1 p.2.2) refCube := by
      simp only [psi1TauBasis_apply]
      exact ((continuous_basis3 _ _ _).mul (continuous_basis3 _ _ _)).continuousOn
    rw [spaceTimeRefIntegral_eq_prodIntegral_on _ (continuousOn_const.mul hc),
      spaceTimeRefIntegral_eq_prodIntegral_on _ hc]
    exact MeasureTheory.integral_smul ρ₀ _
  have hM1 : IsUnit (velocityMassMatrix ξ η τ 1).det :=
    (velocityMassMatrix ξ η τ 1).isUnit_iff_isUnit_det.mp
      (isUnit_velocityMassMatrix zero_lt_one hξ hη hτ)
  rw [hM]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul,
    Matrix.mul_nonsing_inv _ hM1]

private lemma matrix_mulVec_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (C : ℝ) (hC : ∀ i, ∑ j, |A i j| ≤ C) (hC0 : 0 ≤ C) (v : κ → ℝ) :
    ‖A *ᵥ v‖ ≤ C * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg v))]
  intro i; rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |A i j * v j| = ∑ j, |A i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j, |A i j| * ‖v‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hC i) (norm_nonneg v)

/-- Operator sup-norm bound `‖A *ᵥ v‖ ≤ card κ * M * ‖v‖` from entrywise bound `|A i j| ≤ M`. -/
theorem matrix_mulVec_norm_le_of_entry {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (M : ℝ) (hM : ∀ i j, |A i j| ≤ M) (hM0 : 0 ≤ M) (v : κ → ℝ) :
    ‖A *ᵥ v‖ ≤ (Fintype.card κ : ℝ) * M * ‖v‖ :=
  matrix_mulVec_norm_le A ((Fintype.card κ : ℝ) * M) (fun i ↦
    (Finset.sum_le_sum fun j _ ↦ hM i j).trans_eq (by simp [Finset.sum_const, Finset.card_univ]))
    (by positivity) v

private lemma discretePKMatrix_sub_on {N Nt : ℕ}
    (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) (Pw₁ Pw₂ : ℝ → ℝ → ℝ → ℝ)
    (h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Pw₁ p.1 p.2.1 p.2.2) refCube)
    (h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Pw₂ p.1 p.2.1 p.2.2) refCube) :
    discretePKMatrix ξ η τ Pw₁ - discretePKMatrix ξ η τ Pw₂ =
      discretePKMatrix ξ η τ (fun x y t ↦ Pw₁ x y t - Pw₂ x y t) := by
  have hP : pressureEdgeMatrix ξ η τ Pw₁ - pressureEdgeMatrix ξ η τ Pw₂ =
      pressureEdgeMatrix ξ η τ (fun x y t ↦ Pw₁ x y t - Pw₂ x y t) := by
    ext a b; simp only [Matrix.sub_apply, pressureEdgeMatrix_apply]
    have hc : ∀ (Pw : ℝ → ℝ → ℝ → ℝ),
        ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2) refCube →
        ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2 *
          psi1XiBasis ξ η τ a p.1 p.2.1 p.2.2 * psi1EtaBasis ξ η τ b p.1 p.2.1 p.2.2) refCube :=
      fun Pw hPw ↦ by
        simp only [psi1XiBasis_apply, psi1EtaBasis_apply]
        exact (hPw.mul (continuous_basis3 _ _ _).continuousOn).mul
          (continuous_basis3 _ _ _).continuousOn
    rw [← spaceTimeRefIntegral_sub_on (hc Pw₁ h1) (hc Pw₂ h2)]; congr 1; ext x y t; ring
  rw [discretePKMatrix_def, discretePKMatrix_def, discretePKMatrix_def, ← hP,
    Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

private lemma reducedPKMatrix_sub_on {N Nt : ℕ}
    (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) (Pw₁ Pw₂ : ℝ → ℝ → ℝ → ℝ)
    (h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Pw₁ p.1 p.2.1 p.2.2) refCube)
    (h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Pw₂ p.1 p.2.1 p.2.2) refCube) :
    reducedPKMatrix ξ η τ Pw₁ - reducedPKMatrix ξ η τ Pw₂ =
      reducedPKMatrix ξ η τ (fun x y t ↦ Pw₁ x y t - Pw₂ x y t) := by
  ext a b
  rw [Matrix.sub_apply, reducedPKMatrix_apply, reducedPKMatrix_apply, reducedPKMatrix_apply,
    ← discretePKMatrix_sub_on ξ η τ Pw₁ Pw₂ h1 h2]
  have hneg : ∀ x y : ℝ, -x - -y = -(x - y) := fun _ _ ↦ by ring
  rw [hneg, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  split_ifs <;> simp

/-- On the reference nodal coordinates `φx(i, j, k) = ξ i`, `φy(i, j, k) = η j` for `1 ≤ N`,
the discrete 2D spatial deformation gradient `discreteGrad2DMatrix` equals the `2 × 2` identity
matrix everywhere with unit Jacobian determinant `1`. -/
theorem discreteGrad2DMatrix_const_id {N Nt : ℕ} (hN : 1 ≤ N)
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (x y t : ℝ) :
    discreteGrad2DMatrix ξ η τ (fun (i, _, _) ↦ ξ i) (fun (_, j, _) ↦ η j) x y t = 1 ∧
    (discreteGrad2DMatrix ξ η τ (fun (i, _, _) ↦ ξ i) (fun (_, j, _) ↦ η j) x y t).det = 1 := by
  have hdeg : (Polynomial.X : ℝ[X]).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_X]
    exact_mod_cast (by omega : 1 < N + 1)
  have hrep : ∀ {p : ℕ} {nodes : Fin (p + 1) → ℝ} (hn : Function.Injective nodes)
      (q : ℝ[X]) (hq : q.degree < ((p + 1 : ℕ) : WithBot ℕ)) (s : ℝ),
      (∑ i : Fin (p + 1), q.eval (nodes i) * (FiniteElement.nodalPoly nodes i).eval s) =
        q.eval s := fun hn q hq s ↦ by
    simpa [Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval s) (FiniteElement.nodalPoly_reproduce hn q hq)
  have hsum1 : ∀ {p : ℕ} {nodes : Fin (p + 1) → ℝ} (hn : Function.Injective nodes) (s : ℝ),
      (∑ i : Fin (p + 1), (FiniteElement.nodalPoly nodes i).eval s) = 1 := fun hn s ↦ by
    simpa [Polynomial.eval_finsetSum] using congrArg (Polynomial.eval s)
      (FiniteElement.sum_nodalPoly hn)
  have hsep : ∀ (f : Fin (N + 1) → ℝ) (g : Fin (N + 1) → ℝ) (h : Fin (Nt + 1) → ℝ),
      (∑ i, ∑ j, ∑ k, f i * (g j * h k)) = (∑ i, f i) * (∑ j, g j) * (∑ k, h k) := by
    intro f g h
    calc ∑ i, ∑ j, ∑ k, f i * (g j * h k)
        = ∑ i, f i * ∑ j, g j * ∑ k, h k := by simp_rw [← Finset.mul_sum]
      _ = (∑ i, f i) * ((∑ j, g j) * (∑ k, h k)) := by simp_rw [← Finset.sum_mul]
      _ = (∑ i, f i) * (∑ j, g j) * (∑ k, h k) := by ring
  have hpsi_x : ∀ x' y' t' : ℝ, psi0Expand ξ η τ (fun (i, _, _) ↦ ξ i) x' y' t' = x' := by
    intro x' y' t'
    rw [psi0Expand_apply, sum_prod3]
    have h1 : (∑ i, ∑ j, ∑ k, ξ i * ((FiniteElement.nodalPoly ξ i).eval x' *
        (FiniteElement.nodalPoly η j).eval y' * (FiniteElement.nodalPoly τ k).eval t')) =
        (∑ i, ξ i * (FiniteElement.nodalPoly ξ i).eval x') *
        (∑ j, (FiniteElement.nodalPoly η j).eval y') *
        (∑ k, (FiniteElement.nodalPoly τ k).eval t') := by
      simpa [mul_assoc] using hsep (fun i ↦ ξ i * (FiniteElement.nodalPoly ξ i).eval x')
        (fun j ↦ (FiniteElement.nodalPoly η j).eval y')
        (fun k ↦ (FiniteElement.nodalPoly τ k).eval t')
    have hx : (∑ i, ξ i * (FiniteElement.nodalPoly ξ i).eval x') = x' := by
      simpa using hrep hξ Polynomial.X hdeg x'
    rw [h1, hx, hsum1 hη y', hsum1 hτ t', mul_one, mul_one]
  have hpsi_y : ∀ x' y' t' : ℝ, psi0Expand ξ η τ (fun (_, j, _) ↦ η j) x' y' t' = y' := by
    intro x' y' t'
    rw [psi0Expand_apply, sum_prod3]
    have h1 : (∑ i, ∑ j, ∑ k, η j * ((FiniteElement.nodalPoly ξ i).eval x' *
        (FiniteElement.nodalPoly η j).eval y' * (FiniteElement.nodalPoly τ k).eval t')) =
        (∑ i, (FiniteElement.nodalPoly ξ i).eval x') *
        (∑ j, η j * (FiniteElement.nodalPoly η j).eval y') *
        (∑ k, (FiniteElement.nodalPoly τ k).eval t') := by
      rw [← hsep]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hy : (∑ j, η j * (FiniteElement.nodalPoly η j).eval y') = y' := by
      simpa using hrep hη Polynomial.X hdeg y'
    rw [h1, hsum1 hξ x', hy, hsum1 hτ t', one_mul, mul_one]
  have hmat : discreteGrad2DMatrix ξ η τ (fun (i, _, _) ↦ ξ i) (fun (_, j, _) ↦ η j) x y t = 1 := by
    rw [discreteGrad2DMatrix_def]; simp_rw [hpsi_x, hpsi_y]
    ext r s; fin_cases r <;> fin_cases s <;> simp
  exact ⟨hmat, by rw [hmat, Matrix.det_one]⟩

/-- Linearity of `discreteGrad2DMatrix` with respect to nodal coordinate differences. -/
theorem discreteGrad2DMatrix_sub {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} (τ : Fin (Nt + 1) → ℝ)
    (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (φx₁ φx₂ φy₁ φy₂ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    discreteGrad2DMatrix ξ η τ (φx₁ - φx₂) (φy₁ - φy₂) x y t =
      discreteGrad2DMatrix ξ η τ φx₁ φy₁ x y t -
        discreteGrad2DMatrix ξ η τ φx₂ φy₂ x y t := by
  rw [discreteGrad2DMatrix_def, discreteGrad2DMatrix_def, discreteGrad2DMatrix_def]
  simp_rw [deriv_x_psi0Expand hξ, deriv_y_psi0Expand hη, ← spaceTimeEx_mulVec,
    ← spaceTimeEy_mulVec, Matrix.mulVec_sub, psi1XiExpand_apply, psi1EtaExpand_apply,
    Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ext r s; fin_cases r <;> fin_cases s <;> simp

private lemma continuous_discreteGrad2DMatrix_det {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} (τ : Fin (Nt + 1) → ℝ)
    (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (φx φy : PrimalNodeIdx N Nt → ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ ↦
      (discreteGrad2DMatrix ξ η τ φx φy p.1 p.2.1 p.2.2).det := by
  have hxi : ∀ F : XiEdgeIdx N Nt → ℝ,
      Continuous fun p : ℝ × ℝ × ℝ ↦ psi1XiExpand ξ η τ F p.1 p.2.1 p.2.2 := fun F ↦ by
    simp_rw [psi1XiExpand_apply]
    exact continuous_finsetSum Finset.univ fun _ _ ↦ continuous_const.mul (continuous_basis3 _ _ _)
  have heta : ∀ F : EtaEdgeIdx N Nt → ℝ,
      Continuous fun p : ℝ × ℝ × ℝ ↦ psi1EtaExpand ξ η τ F p.1 p.2.1 p.2.2 := fun F ↦ by
    simp_rw [psi1EtaExpand_apply]
    exact continuous_finsetSum Finset.univ fun _ _ ↦ continuous_const.mul (continuous_basis3 _ _ _)
  simp_rw [Matrix.det_fin_two, discreteGrad2DMatrix_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    deriv_x_psi0Expand hξ, deriv_y_psi0Expand hη]
  exact ((hxi _).mul (heta _)).sub ((heta _).mul (hxi _))

/-- Uniform entrywise sup-norm bound on `discreteGrad2DMatrix ξ η τ φx φy` over `[-1, 1]^3`. -/
theorem exists_discreteGrad2DMatrix_entry_bound {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} (τ : Fin (Nt + 1) → ℝ)
    (hξ : Function.Injective ξ) (hη : Function.Injective η) :
    ∃ K_grad ≥ (1 : ℝ), ∀ (φx φy : PrimalNodeIdx N Nt → ℝ),
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |(discreteGrad2DMatrix ξ η τ φx φy x y t) 0 0| ≤ K_grad * ‖φx‖ ∧
        |(discreteGrad2DMatrix ξ η τ φx φy x y t) 0 1| ≤ K_grad * ‖φx‖ ∧
        |(discreteGrad2DMatrix ξ η τ φx φy x y t) 1 0| ≤ K_grad * ‖φy‖ ∧
        |(discreteGrad2DMatrix ξ η τ φx φy x y t) 1 1| ≤ K_grad * ‖φy‖ := by
  choose Bx hBx0 hBx using fun idx : XiEdgeIdx N Nt ↦
    basis3_cube_bound (FiniteElement.edgePoly ξ idx.1) (FiniteElement.nodalPoly η idx.2.1)
      (FiniteElement.nodalPoly τ idx.2.2)
  choose By hBy0 hBy using fun idx : EtaEdgeIdx N Nt ↦
    basis3_cube_bound (FiniteElement.nodalPoly ξ idx.1) (FiniteElement.edgePoly η idx.2.1)
      (FiniteElement.nodalPoly τ idx.2.2)
  let Kx : ℝ := ∑ idx : XiEdgeIdx N Nt, (∑ u : PrimalNodeIdx N Nt,
    |spaceTimeEx N Nt idx u|) * Bx idx
  let Ky : ℝ := ∑ idx : EtaEdgeIdx N Nt, (∑ u : PrimalNodeIdx N Nt,
    |spaceTimeEy N Nt idx u|) * By idx
  let K_grad : ℝ := max 1 (max Kx Ky)
  have hrow_le : ∀ {ι : Type} [Fintype ι] (A : Matrix ι (PrimalNodeIdx N Nt) ℝ)
      (φ : PrimalNodeIdx N Nt → ℝ) (i : ι), |(A *ᵥ φ) i| ≤ (∑ u, |A i u|) * ‖φ‖ := by
    intro ι _ A φ i
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u, |A i u * φ u| = ∑ u, |A i u| * |φ u| := by simp_rw [abs_mul]
      _ ≤ ∑ u, |A i u| * ‖φ‖ :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm φ u) (abs_nonneg _)
      _ = (∑ u, |A i u|) * ‖φ‖ := (Finset.sum_mul _ _ _).symm
  have hxi : ∀ (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ), (x, y, t) ∈ refCube →
      |psi1XiExpand ξ η τ (FiniteElement.tensorGrad φ).1 x y t| ≤ K_grad * ‖φ‖ :=
        fun φ x y t hp ↦ by
    rw [psi1XiExpand_apply, ← spaceTimeEx_mulVec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ idx : XiEdgeIdx N Nt, |(spaceTimeEx N Nt *ᵥ φ) idx *
            ((FiniteElement.edgePoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
              (FiniteElement.nodalPoly τ idx.2.2).eval t)|
        = ∑ idx, |(spaceTimeEx N Nt *ᵥ φ) idx| * |(FiniteElement.edgePoly ξ idx.1).eval x *
            (FiniteElement.nodalPoly η idx.2.1).eval y *
            (FiniteElement.nodalPoly τ idx.2.2).eval t| := by simp_rw [abs_mul]
      _ ≤ ∑ idx, ((∑ u, |spaceTimeEx N Nt idx u|) * ‖φ‖) * Bx idx :=
          Finset.sum_le_sum fun idx _ ↦ mul_le_mul (hrow_le (spaceTimeEx N Nt) φ idx)
            (hBx idx x y t hp) (abs_nonneg _)
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _))
      _ = Kx * ‖φ‖ := by
        dsimp only [Kx]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ K_grad * ‖φ‖ := mul_le_mul_of_nonneg_right ((le_max_left Kx Ky).trans (le_max_right 1 _))
          (norm_nonneg _)
  have heta : ∀ (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ), (x, y, t) ∈ refCube →
      |psi1EtaExpand ξ η τ (FiniteElement.tensorGrad φ).2.1 x y t| ≤ K_grad * ‖φ‖ :=
        fun φ x y t hp ↦ by
    rw [psi1EtaExpand_apply, ← spaceTimeEy_mulVec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ idx : EtaEdgeIdx N Nt, |(spaceTimeEy N Nt *ᵥ φ) idx *
            ((FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.edgePoly η idx.2.1).eval y *
              (FiniteElement.nodalPoly τ idx.2.2).eval t)|
        = ∑ idx, |(spaceTimeEy N Nt *ᵥ φ) idx| * |(FiniteElement.nodalPoly ξ idx.1).eval x *
            (FiniteElement.edgePoly η idx.2.1).eval y *
            (FiniteElement.nodalPoly τ idx.2.2).eval t| := by simp_rw [abs_mul]
      _ ≤ ∑ idx, ((∑ u, |spaceTimeEy N Nt idx u|) * ‖φ‖) * By idx :=
          Finset.sum_le_sum fun idx _ ↦ mul_le_mul (hrow_le (spaceTimeEy N Nt) φ idx)
            (hBy idx x y t hp) (abs_nonneg _)
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _))
      _ = Ky * ‖φ‖ := by
        dsimp only [Ky]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ K_grad * ‖φ‖ := mul_le_mul_of_nonneg_right ((le_max_right Kx Ky).trans (le_max_right 1 _))
          (norm_nonneg _)
  refine ⟨K_grad, le_max_left _ _, fun φx φy x hx y hy t ht ↦ ?_⟩
  rw [discreteGrad2DMatrix_def]
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [deriv_x_psi0Expand hξ, deriv_y_psi0Expand hη,
    deriv_x_psi0Expand hξ, deriv_y_psi0Expand hη]
  exact ⟨hxi φx x y t ⟨hx, hy, ht⟩, heta φx x y t ⟨hx, hy, ht⟩,
    hxi φy x y t ⟨hx, hy, ht⟩, heta φy x y t ⟨hx, hy, ht⟩⟩

/-- Determinant and entry bounds for a `2 × 2` matrix within `1 / 6` entrywise of the identity. -/
theorem det_near_id_bounds (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : |A 0 0 - 1| ≤ 1 / 6) (h01 : |A 0 1| ≤ 1 / 6)
    (h10 : |A 1 0| ≤ 1 / 6) (h11 : |A 1 1 - 1| ≤ 1 / 6) :
    ((1 / 2 : ℝ) ≤ A.det ∧ A.det ≤ 3 / 2) ∧
      (|A 0 0| ≤ 2 ∧ |A 0 1| ≤ 2 ∧ |A 1 0| ≤ 2 ∧ |A 1 1| ≤ 2) := by
  have hrew : A.det - 1 =
    (A 0 0 - 1) + (A 1 1 - 1) + (A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0 := by
    rw [Matrix.det_fin_two]; ring
  have habs : |A.det - 1| ≤ 1 / 2 := by
    rw [hrew]
    have hmul1 : |(A 0 0 - 1) * (A 1 1 - 1)| ≤ 1 / 36 := by
      rw [abs_mul]; nlinarith [abs_nonneg (A 0 0 - 1), abs_nonneg (A 1 1 - 1)]
    have hmul2 : |A 0 1 * A 1 0| ≤ 1 / 36 := by
      rw [abs_mul]; nlinarith [abs_nonneg (A 0 1), abs_nonneg (A 1 0)]
    linarith [abs_sub ((A 0 0 - 1) + (A 1 1 - 1) + (A 0 0 - 1) * (A 1 1 - 1)) (A 0 1 * A 1 0),
      abs_add_le ((A 0 0 - 1) + (A 1 1 - 1)) ((A 0 0 - 1) * (A 1 1 - 1)),
      abs_add_le (A 0 0 - 1) (A 1 1 - 1)]
  exact ⟨⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩,
    ⟨abs_le.mpr ⟨by linarith [(abs_le.mp h00).1], by linarith [(abs_le.mp h00).2]⟩,
     h01.trans (by norm_num), h10.trans (by norm_num),
     abs_le.mpr ⟨by linarith [(abs_le.mp h11).1], by linarith [(abs_le.mp h11).2]⟩⟩⟩

private lemma det_sub_det_le_of_entry_le (A B : Matrix (Fin 2) (Fin 2) ℝ) {δ : ℝ}
    (hA00 : |A 0 0| ≤ 2) (hA01 : |A 0 1| ≤ 2) (hB10 : |B 1 0| ≤ 2) (hB11 : |B 1 1| ≤ 2)
    (d00 : |A 0 0 - B 0 0| ≤ δ) (d01 : |A 0 1 - B 0 1| ≤ δ)
    (d10 : |A 1 0 - B 1 0| ≤ δ) (d11 : |A 1 1 - B 1 1| ≤ δ) :
    |A.det - B.det| ≤ 8 * δ := by
  have hrew : A.det - B.det = (A 0 0 - B 0 0) * B 1 1 + A 0 0 * (A 1 1 - B 1 1) -
      (A 0 1 - B 0 1) * B 1 0 - A 0 1 * (A 1 0 - B 1 0) := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]; ring
  rw [hrew]
  have t1 : |(A 0 0 - B 0 0) * B 1 1| ≤ 2 * δ := by
    rw [abs_mul]; nlinarith [abs_nonneg (A 0 0 - B 0 0)]
  have t2 : |A 0 0 * (A 1 1 - B 1 1)| ≤ 2 * δ := by
    rw [abs_mul]; nlinarith [abs_nonneg (A 1 1 - B 1 1)]
  have t3 : |(A 0 1 - B 0 1) * B 1 0| ≤ 2 * δ := by
    rw [abs_mul]; nlinarith [abs_nonneg (A 0 1 - B 0 1)]
  have t4 : |A 0 1 * (A 1 0 - B 1 0)| ≤ 2 * δ := by
    rw [abs_mul]; nlinarith [abs_nonneg (A 1 0 - B 1 0)]
  linarith [abs_sub ((A 0 0 - B 0 0) * B 1 1 + A 0 0 * (A 1 1 - B 1 1) - (A 0 1 - B 0 1) * B 1 0)
    (A 0 1 * (A 1 0 - B 1 0)),
    abs_sub ((A 0 0 - B 0 0) * B 1 1 + A 0 0 * (A 1 1 - B 1 1)) ((A 0 1 - B 0 1) * B 1 0),
    abs_add_le ((A 0 0 - B 0 0) * B 1 1) (A 0 0 * (A 1 1 - B 1 1))]

/-- Sup-norm non-expansiveness of the constant-in-time temporal lifting `constTimeTrace`. -/
theorem norm_constTimeTrace_le {N Nt : ℕ} (u : SpatialNodeIdx N → ℝ) :
    ‖constTimeTrace (Nt := Nt) u‖ ≤ ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  rintro ⟨i, j, _⟩; rw [Real.norm_eq_abs, constTimeTrace_apply]; exact norm_le_pi_norm u (i, j)

/-- Sup-norm growth bound `‖forwardTimeAntideriv V‖ ≤ Nt * ‖V‖`. -/
theorem norm_forwardTimeAntideriv_le {N Nt : ℕ} (V : TauEdgeIdx N Nt → ℝ) :
    ‖forwardTimeAntideriv V‖ ≤ (Nt : ℝ) * ‖V‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg Nt) (norm_nonneg V))]
  rintro ⟨i, j, k⟩; rw [Real.norm_eq_abs, forwardTimeAntideriv_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m : Fin Nt, |if (m : ℕ) < (k : ℕ) then V (i, j, m) else 0|
      ≤ ∑ _ : Fin Nt, ‖V‖ := Finset.sum_le_sum fun m _ ↦ by
        split_ifs
        · exact norm_le_pi_norm V _
        · simp [norm_nonneg]
    _ = (Nt : ℝ) * ‖V‖ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma norm_backwardTimeAntideriv_le {N Nt : ℕ} (R : PrimalNodeIdx N Nt → ℝ) :
    ‖backwardTimeAntideriv R‖ ≤ ((Nt + 1 : ℕ) : ℝ) * ‖R‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg (Nt + 1)) (norm_nonneg R))]
  rintro ⟨i, j, m⟩; rw [Real.norm_eq_abs, backwardTimeAntideriv_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin (Nt + 1), |if (k : ℕ) ≤ (m : ℕ) then R (i, j, k) else 0|
      ≤ ∑ _ : Fin (Nt + 1), ‖R‖ := Finset.sum_le_sum fun k _ ↦ by
        split_ifs
        · exact norm_le_pi_norm R _
        · simp [norm_nonneg]
    _ = ((Nt + 1 : ℕ) : ℝ) * ‖R‖ := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Quantitative Picard fixed-point well-posedness (`ContractingWith` on `Metric.closedBall 0 R`
in the `Pi` sup norm on `(TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)`) for the nonlinear
pressure-coupled discrete space-time system with barotropic pressure law `P_law(det F_h)`:
establishes existence and uniqueness inside `closedBall 0 R` together with uniform positive
Jacobian determinant bounds `1 / 2 ≤ det F_h ≤ 3 / 2` on `[-1, 1]^3`. -/
theorem existsUnique_nonlinear_isDiscreteSpaceTimeSolution_picard {N Nt : ℕ}
    (hN : 1 ≤ N) (hNt : 1 ≤ Nt)
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ) :
    ∃ R₀ > (0 : ℝ), ∃ δ_φ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
      ∀ {ρ₀ : ℝ}, 0 < ρ₀ → ∀ (P_law : ℝ → ℝ) (M_P : ℝ) (L_P : ℝ≥0),
        (∀ J ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |P_law J| ≤ M_P) →
        LipschitzOnWith L_P P_law (Set.Icc (1 / 2 : ℝ) (3 / 2)) →
        ∀ {R : ℝ}, R ∈ Set.Ioc 0 R₀ →
        ∀ (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ),
          ‖φ0_x - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤ δ_φ →
          ‖φ0_y - (fun p : SpatialNodeIdx N ↦ η p.2)‖ ≤ δ_φ →
          C₀ * (M_P + ‖πhat0_x‖ + ‖πhat0_y‖) ≤ ρ₀ * R →
          C₁ * (M_P + (L_P : ℝ)) ≤ ρ₀ →
          ∃! sol : { s : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
              (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
              (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ) //
              (spaceTimeEt N Nt *ᵥ s.2.2.1, spaceTimeEt N Nt *ᵥ s.2.2.2.1) ∈
                Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R },
            IsDiscreteSpaceTimeSolution ξ η τ ρ₀
              (fun x y t ↦ P_law (discreteGrad2DMatrix ξ η τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det)
              φ0_x φ0_y πhat0_x πhat0_y
              sol.1.1 sol.1.2.1 sol.1.2.2.1 sol.1.2.2.2.1 sol.1.2.2.2.2.1 sol.1.2.2.2.2.2 ∧
            (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
              (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ η τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det ∧
              (discreteGrad2DMatrix ξ η τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det ≤ 3 / 2) := by
  obtain ⟨K_grad, hK1, hK_grad⟩ := exists_discreteGrad2DMatrix_entry_bound τ hξ hη
  obtain ⟨C_pk, hC_pk, hD_bound⟩ := exists_discretePKMatrix_entry_bound ξ η τ
  obtain ⟨C_entry, hC_entry, hR_bound⟩ := exists_reducedPKMatrix_entry_bound ξ η τ
  let M₁ := velocityMassMatrix ξ η τ 1
  let C_M1 : ℝ := max 1 (∑ a : TauEdgeIdx N Nt, ∑ b : TauEdgeIdx N Nt, |M₁⁻¹ a b|)
  have hCM1 : 1 ≤ C_M1 := le_max_left _ _
  let δ_φ : ℝ := 1 / (12 * K_grad)
  let R₀ : ℝ := 1 / (12 * K_grad * (Nt : ℝ))
  let φx_id : PrimalNodeIdx N Nt → ℝ := fun (i, _, _) ↦ ξ i
  let φy_id : PrimalNodeIdx N Nt → ℝ := fun (_, j, _) ↦ η j
  let ξ_sp : SpatialNodeIdx N → ℝ := fun p ↦ ξ p.1
  let η_sp : SpatialNodeIdx N → ℝ := fun p ↦ η p.2
  let K_φ : ℝ := max ‖ξ_sp‖ ‖η_sp‖ + δ_φ
  let n_p : ℝ := (Fintype.card (PrimalNodeIdx N Nt) : ℝ)
  let n_e : ℝ := (Fintype.card (TauEdgeIdx N Nt) : ℝ)
  let n_t1 : ℝ := ((Nt + 1 : ℕ) : ℝ)
  let K_rhs : ℝ := n_t1 * n_p * C_pk * K_φ
  let K_mat : ℝ := n_e * C_entry
  let C₀ : ℝ := C_M1 * max 1 (K_rhs + K_mat * R₀)
  let K_lip : ℝ := 8 * K_grad * (Nt : ℝ)
  let C₁ : ℝ := 2 * C_M1 * max 1 (max K_mat ((K_rhs + K_mat * R₀) * K_lip))
  have hNt_pos : (0 : ℝ) < (Nt : ℝ) := Nat.cast_pos.mpr hNt
  have hK_pos : 0 < K_grad := by linarith
  refine ⟨R₀, by positivity, δ_φ, by positivity, C₀, mul_pos (by linarith) (by positivity),
    C₁, mul_pos (mul_pos (by norm_num) (by linarith)) (by positivity), ?_⟩
  intro ρ₀ hρ P_law M_P L_P hMP hLipP R hR φ0_x φ0_y πhat0_x πhat0_y hφ0x hφ0y hC0 hC1
  have hMP0 : 0 ≤ M_P := (abs_nonneg _).trans (hMP (1 / 2) ⟨le_rfl, by norm_num⟩)
  have hφx_norm : ‖φ0_x‖ ≤ K_φ := by
    calc ‖φ0_x‖ = ‖(φ0_x - ξ_sp) + ξ_sp‖ := by simp
      _ ≤ ‖φ0_x - ξ_sp‖ + ‖ξ_sp‖ := norm_add_le _ _
      _ ≤ δ_φ + max ‖ξ_sp‖ ‖η_sp‖ := add_le_add hφ0x (le_max_left _ _)
      _ = K_φ := add_comm _ _
  have hφy_norm : ‖φ0_y‖ ≤ K_φ := by
    calc ‖φ0_y‖ = ‖(φ0_y - η_sp) + η_sp‖ := by simp
      _ ≤ ‖φ0_y - η_sp‖ + ‖η_sp‖ := norm_add_le _ _
      _ ≤ δ_φ + max ‖ξ_sp‖ ‖η_sp‖ := add_le_add hφ0y (le_max_right _ _)
      _ = K_φ := add_comm _ _
  let E := TauEdgeIdx N Nt → ℝ
  let φx_of : E → PrimalNodeIdx N Nt → ℝ := fun Vx ↦ constTimeTrace φ0_x + forwardTimeAntideriv Vx
  let φy_of : E → PrimalNodeIdx N Nt → ℝ := fun Vy ↦ constTimeTrace φ0_y + forwardTimeAntideriv Vy
  let Pw_of : (E × E) → ℝ → ℝ → ℝ → ℝ := fun V x y t ↦
    P_law (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t).det
  let Φ : (E × E) → (E × E) := fun V ↦
    ((velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ
      (reducedRHSX ξ η τ (Pw_of V) φ0_y πhat0_x - reducedPKMatrix ξ η τ (Pw_of V) *ᵥ V.2),
     (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ
      (reducedRHSY ξ η τ (Pw_of V) φ0_x πhat0_y + reducedPKMatrix ξ η τ (Pw_of V) *ᵥ V.1))
  have hV_le : ∀ {V : E × E}, V ∈ Metric.closedBall (0 : E × E) R → ‖V.1‖ ≤ R ∧ ‖V.2‖ ≤ R :=
    fun hV ↦
    max_le_iff.mp (by simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] using hV)
  have hdiff_id : ∀ {V : E × E}, V ∈ Metric.closedBall (0 : E × E) R →
      ‖φx_of V.1 - φx_id‖ ≤ 1 / (6 * K_grad) ∧ ‖φy_of V.2 - φy_id‖ ≤ 1 / (6 * K_grad) := by
    intro V hV
    have hNtR : (Nt : ℝ) * R ≤ 1 / (12 * K_grad) :=
      (mul_le_mul_of_nonneg_left hR.2 hNt_pos.le).trans_eq
        (by dsimp only [R₀]; field_simp [hNt_pos.ne'])
    have hx_rew : φx_of V.1 - φx_id =
        constTimeTrace (φ0_x - ξ_sp) + forwardTimeAntideriv V.1 := by
      ext ⟨i, j, k⟩; simp [φx_of, φx_id, ξ_sp, constTimeTrace_apply]; ring
    have hy_rew : φy_of V.2 - φy_id =
        constTimeTrace (φ0_y - η_sp) + forwardTimeAntideriv V.2 := by
      ext ⟨i, j, k⟩; simp [φy_of, φy_id, η_sp, constTimeTrace_apply]; ring
    have hhalf : 1 / (12 * K_grad) + 1 / (12 * K_grad) = 1 / (6 * K_grad) := by
      field_simp [hK_pos.ne']; ring
    refine ⟨?_, ?_⟩
    · rw [hx_rew]
      exact (norm_add_le _ _).trans ((add_le_add ((norm_constTimeTrace_le _).trans hφ0x)
        ((norm_forwardTimeAntideriv_le _).trans
          (mul_le_mul_of_nonneg_left (hV_le hV).1 hNt_pos.le))).trans
          (by dsimp only [δ_φ]; linarith [hNtR, hhalf]))
    · rw [hy_rew]
      exact (norm_add_le _ _).trans ((add_le_add ((norm_constTimeTrace_le _).trans hφ0y)
        ((norm_forwardTimeAntideriv_le _).trans
          (mul_le_mul_of_nonneg_left (hV_le hV).2 hNt_pos.le))).trans
          (by dsimp only [δ_φ]; linarith [hNtR, hhalf]))
  have hF_prop : ∀ {V : E × E}, V ∈ Metric.closedBall (0 : E × E) R →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        let F := discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t
        ((1 / 2 : ℝ) ≤ F.det ∧ F.det ≤ 3 / 2) ∧
          (|F 0 0| ≤ 2 ∧ |F 0 1| ≤ 2 ∧ |F 1 0| ≤ 2 ∧ |F 1 1| ≤ 2) := by
    intro V hV x hx y hy t ht
    obtain ⟨hid, _⟩ := discreteGrad2DMatrix_const_id hN hξ hη hτ x y t
    have hsub := discreteGrad2DMatrix_sub τ hξ hη (φx_of V.1) φx_id (φy_of V.2) φy_id x y t
    rw [hid] at hsub
    have hb := hK_grad (φx_of V.1 - φx_id) (φy_of V.2 - φy_id) x hx y hy t ht
    obtain ⟨hdx, hdy⟩ := hdiff_id hV
    have hKdx : K_grad * ‖φx_of V.1 - φx_id‖ ≤ 1 / 6 :=
      (mul_le_mul_of_nonneg_left hdx hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
    have hKdy : K_grad * ‖φy_of V.2 - φy_id‖ ≤ 1 / 6 :=
      (mul_le_mul_of_nonneg_left hdy hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
    have he00 : (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t - 1) 0 0 =
        (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t) 0 0 - 1 := by simp
    have he01 : (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t - 1) 0 1 =
        (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t) 0 1 := by simp
    have he10 : (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t - 1) 1 0 =
        (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t) 1 0 := by simp
    have he11 : (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t - 1) 1 1 =
        (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t) 1 1 - 1 := by simp
    rw [hsub, he00, he01, he10, he11] at hb
    exact det_near_id_bounds _ (hb.1.trans hKdx) (hb.2.1.trans hKdx)
      (hb.2.2.1.trans hKdy) (hb.2.2.2.trans hKdy)
  have hdet_mem : ∀ {V : E × E}, V ∈ Metric.closedBall (0 : E × E) R →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        (discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t).det ∈
          Set.Icc (1 / 2 : ℝ) (3 / 2) := fun hV x hx y hy t ht ↦ (hF_prop hV x hx y hy t ht).1
  have hPw_cont : ∀ {V : E × E}, V ∈ Metric.closedBall (0 : E × E) R →
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Pw_of V p.1 p.2.1 p.2.2) refCube := fun hV ↦
    hLipP.continuousOn.comp (continuous_discreteGrad2DMatrix_det τ hξ hη _ _).continuousOn
      fun p hp ↦ hdet_mem hV p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
  have hPw_bound : ∀ {V : E × E}, V ∈ Metric.closedBall (0 : E × E) R →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |Pw_of V x y t| ≤ M_P := fun hV x hx y hy t ht ↦ hMP _ (hdet_mem hV x hx y hy t ht)
  have hPw_lip : ∀ {V W : E × E}, V ∈ Metric.closedBall (0 : E × E) R →
      W ∈ Metric.closedBall (0 : E × E) R →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |Pw_of V x y t - Pw_of W x y t| ≤ (L_P : ℝ) * K_lip * ‖V - W‖ := by
    intro V W hV hW x hx y hy t ht
    let FV := discreteGrad2DMatrix ξ η τ (φx_of V.1) (φy_of V.2) x y t
    let FW := discreteGrad2DMatrix ξ η τ (φx_of W.1) (φy_of W.2) x y t
    have hFV := (hF_prop hV x hx y hy t ht).2; have hFW := (hF_prop hW x hx y hy t ht).2
    have hnx : ‖φx_of V.1 - φx_of W.1‖ ≤ (Nt : ℝ) * ‖V - W‖ := by
      have hrew : φx_of V.1 - φx_of W.1 = forwardTimeAntideriv (V.1 - W.1) := by
        ext ⟨i, j, k⟩
        simp only [φx_of, Pi.sub_apply, Pi.add_apply, forwardTimeAntideriv_apply]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by
          split_ifs
          · rfl
          · exact sub_self 0
      rw [hrew]; exact (norm_forwardTimeAntideriv_le _).trans
        (mul_le_mul_of_nonneg_left (le_max_left ‖V.1 - W.1‖ ‖V.2 - W.2‖) hNt_pos.le)
    have hny : ‖φy_of V.2 - φy_of W.2‖ ≤ (Nt : ℝ) * ‖V - W‖ := by
      have hrew : φy_of V.2 - φy_of W.2 = forwardTimeAntideriv (V.2 - W.2) := by
        ext ⟨i, j, k⟩
        simp only [φy_of, Pi.sub_apply, Pi.add_apply, forwardTimeAntideriv_apply]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by
          split_ifs
          · rfl
          · exact sub_self 0
      rw [hrew]; exact (norm_forwardTimeAntideriv_le _).trans
        (mul_le_mul_of_nonneg_left (le_max_right ‖V.1 - W.1‖ ‖V.2 - W.2‖) hNt_pos.le)
    have hsub := discreteGrad2DMatrix_sub τ hξ hη (φx_of V.1) (φx_of W.1) (φy_of V.2)
      (φy_of W.2) x y t
    have hb := hK_grad (φx_of V.1 - φx_of W.1) (φy_of V.2 - φy_of W.2) x hx y hy t ht
    rw [hsub] at hb
    have hdx : K_grad * ‖φx_of V.1 - φx_of W.1‖ ≤ K_grad * (Nt : ℝ) * ‖V - W‖ :=
      (mul_le_mul_of_nonneg_left hnx hK_pos.le).trans_eq (by ring)
    have hdy : K_grad * ‖φy_of V.2 - φy_of W.2‖ ≤ K_grad * (Nt : ℝ) * ‖V - W‖ :=
      (mul_le_mul_of_nonneg_left hny hK_pos.le).trans_eq (by ring)
    have hdet_lip : |FV.det - FW.det| ≤ K_lip * ‖V - W‖ :=
      (det_sub_det_le_of_entry_le FV FW hFV.1 hFV.2.1 hFW.2.2.1 hFW.2.2.2
        (hb.1.trans hdx) (hb.2.1.trans hdx) (hb.2.2.1.trans hdy) (hb.2.2.2.trans hdy)).trans_eq
        (by dsimp only [K_lip]; ring)
    have hd := hLipP.dist_le_mul FV.det (hdet_mem hV x hx y hy t ht)
      FW.det (hdet_mem hW x hx y hy t ht)
    rw [Real.dist_eq, Real.dist_eq] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_left hdet_lip L_P.coe_nonneg).trans_eq (by ring))
  have hM1_inv : ∀ u : E, ‖(velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ u‖ ≤ (C_M1 * ‖u‖) / ρ₀ := by
    intro u
    rw [velocityMassMatrix_inv_eq_smul hρ hξ hη hτ, Matrix.smul_mulVec, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right (matrix_mulVec_norm_le M₁⁻¹ C_M1 (fun a ↦
      (Finset.single_le_sum (f := fun a' ↦ ∑ b, |M₁⁻¹ a' b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
        (le_max_right _ _)) (by positivity) u) hρ.le
  have hrhs_norm : ∀ (Pw : ℝ → ℝ → ℝ → ℝ) (δ : ℝ),
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |Pw x y t| ≤ δ) →
      ∀ (φ0 : SpatialNodeIdx N → ℝ), ‖φ0‖ ≤ K_φ →
      ‖backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0)‖ ≤ K_rhs * δ := by
    intro Pw δ hPw φ0 hφ0
    have hδ : 0 ≤ δ := (abs_nonneg _).trans
      (hPw 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩)
    calc ‖backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0)‖
        ≤ n_t1 * ‖discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0‖ := norm_backwardTimeAntideriv_le _
      _ ≤ n_t1 * (n_p * (C_pk * δ) * ‖constTimeTrace (Nt := Nt) φ0‖) :=
          mul_le_mul_of_nonneg_left (matrix_mulVec_norm_le_of_entry _ (C_pk * δ)
            (hD_bound Pw δ hPw) (mul_nonneg hC_pk hδ) _) (Nat.cast_nonneg _)
      _ ≤ n_t1 * (n_p * (C_pk * δ) * K_φ) := by gcongr; exact (norm_constTimeTrace_le φ0).trans hφ0
      _ = K_rhs * δ := by dsimp only [K_rhs]; ring
  have hK_nonneg : 0 ≤ K_rhs + K_mat * R₀ := by positivity
  have hMaps : Set.MapsTo Φ (Metric.closedBall (0 : E × E) R) (Metric.closedBall (0 : E × E) R)
    := by
    intro V hV
    rw [Metric.mem_closedBall, dist_zero_right]
    have hr1 : ‖reducedRHSX ξ η τ (Pw_of V) φ0_y πhat0_x‖ ≤ ‖πhat0_x‖ + K_rhs * M_P := by
      have hrew : reducedRHSX ξ η τ (Pw_of V) φ0_y πhat0_x = (fun (i, j, _) ↦ πhat0_x (i, j)) +
          backwardTimeAntideriv (discretePKMatrix ξ η τ (Pw_of V) *ᵥ constTimeTrace φ0_y) := by
        ext ⟨i, j, m⟩; simp [reducedRHSX_apply]
      rw [hrew]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hrhs_norm _ M_P (hPw_bound hV) _ hφy_norm))
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg πhat0_x)]
      rintro ⟨i, j, _⟩; rw [Real.norm_eq_abs]; exact norm_le_pi_norm πhat0_x (i, j)
    have hr2 : ‖reducedRHSY ξ η τ (Pw_of V) φ0_x πhat0_y‖ ≤ ‖πhat0_y‖ + K_rhs * M_P := by
      have hrew : reducedRHSY ξ η τ (Pw_of V) φ0_x πhat0_y = (fun (i, j, _) ↦ πhat0_y (i, j)) -
          backwardTimeAntideriv (discretePKMatrix ξ η τ (Pw_of V) *ᵥ constTimeTrace φ0_x) := by
        ext ⟨i, j, m⟩; simp [reducedRHSY_apply]
      rw [hrew]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hrhs_norm _ M_P (hPw_bound hV) _ hφx_norm))
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg πhat0_y)]
      rintro ⟨i, j, _⟩; rw [Real.norm_eq_abs]; exact norm_le_pi_norm πhat0_y (i, j)
    have hkv : ∀ u : E, ‖u‖ ≤ R → ‖reducedPKMatrix ξ η τ (Pw_of V) *ᵥ u‖ ≤ K_mat * R₀ * M_P := by
      intro u hu
      calc ‖reducedPKMatrix ξ η τ (Pw_of V) *ᵥ u‖
          ≤ n_e * (C_entry * M_P) * ‖u‖ := matrix_mulVec_norm_le_of_entry _ (C_entry * M_P)
            (hR_bound _ M_P (hPw_bound hV)) (mul_nonneg hC_entry hMP0) u
        _ ≤ n_e * (C_entry * M_P) * R₀ := mul_le_mul_of_nonneg_left (hu.trans hR.2) (by positivity)
        _ = K_mat * R₀ * M_P := by dsimp only [K_mat]; ring
    have hfinish : ∀ u : E, ‖u‖ ≤ ‖πhat0_x‖ + ‖πhat0_y‖ + (K_rhs + K_mat * R₀) * M_P →
        ‖(velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ u‖ ≤ R := fun u hu ↦ by
      have hu' : ‖u‖ ≤ max 1 (K_rhs + K_mat * R₀) * (M_P + ‖πhat0_x‖ + ‖πhat0_y‖) :=
        hu.trans (by nlinarith [le_max_left (1 : ℝ) (K_rhs + K_mat * R₀),
          le_max_right (1 : ℝ) (K_rhs + K_mat * R₀),
          norm_nonneg πhat0_x, norm_nonneg πhat0_y, hMP0])
      calc ‖(velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ u‖ ≤ (C_M1 * ‖u‖) / ρ₀ := hM1_inv u
        _ ≤ (C₀ * (M_P + ‖πhat0_x‖ + ‖πhat0_y‖)) / ρ₀ :=
            div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hu' (by positivity)).trans_eq
              (by dsimp only [C₀]; ring)) hρ.le
        _ ≤ R := (div_le_iff₀ hρ).mpr (by linarith)
    rw [Prod.norm_def]
    refine max_le (hfinish _ ?_) (hfinish _ ?_)
    · exact (norm_sub_le _ _).trans (by linarith [hr1, hkv V.2 (hV_le hV).2, norm_nonneg πhat0_y])
    · exact (norm_add_le _ _).trans (by linarith [hr2, hkv V.1 (hV_le hV).1, norm_nonneg πhat0_x])
  have hContr : ContractingWith (1 / 2 : ℝ≥0)
      (Set.MapsTo.restrict Φ (Metric.closedBall (0 : E × E) R) (Metric.closedBall 0 R) hMaps) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨V, hV⟩ ⟨W, hW⟩ ↦ ?_⟩
    change ‖Φ V - Φ W‖ ≤ (1 / 2 : ℝ) * ‖V - W‖
    let ΔPw : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ Pw_of V x y t - Pw_of W x y t
    let δ_pw : ℝ := (L_P : ℝ) * K_lip * ‖V - W‖
    have hΔPw := hPw_lip hV hW
    have hδ_pw0 : 0 ≤ δ_pw := by positivity
    have hPK_sub := reducedPKMatrix_sub_on ξ η τ (Pw_of V) (Pw_of W) (hPw_cont hV) (hPw_cont hW)
    have hDPK_sub := discretePKMatrix_sub_on ξ η τ (Pw_of V) (Pw_of W) (hPw_cont hV) (hPw_cont hW)
    have hrhsX_diff : ‖reducedRHSX ξ η τ (Pw_of V) φ0_y πhat0_x -
        reducedRHSX ξ η τ (Pw_of W) φ0_y πhat0_x‖ ≤ K_rhs * δ_pw := by
      have hrew : reducedRHSX ξ η τ (Pw_of V) φ0_y πhat0_x -
          reducedRHSX ξ η τ (Pw_of W) φ0_y πhat0_x =
          backwardTimeAntideriv (discretePKMatrix ξ η τ ΔPw *ᵥ constTimeTrace φ0_y) := by
        rw [← hDPK_sub, Matrix.sub_mulVec, backwardTimeAntideriv_sub]
        ext ⟨i, j, m⟩; simp [reducedRHSX_apply]
      rw [hrew]; exact hrhs_norm ΔPw δ_pw hΔPw φ0_y hφy_norm
    have hrhsY_diff : ‖reducedRHSY ξ η τ (Pw_of V) φ0_x πhat0_y -
        reducedRHSY ξ η τ (Pw_of W) φ0_x πhat0_y‖ ≤ K_rhs * δ_pw := by
      have hrew : reducedRHSY ξ η τ (Pw_of V) φ0_x πhat0_y -
          reducedRHSY ξ η τ (Pw_of W) φ0_x πhat0_y =
          -backwardTimeAntideriv (discretePKMatrix ξ η τ ΔPw *ᵥ constTimeTrace φ0_x) := by
        rw [← hDPK_sub, Matrix.sub_mulVec, backwardTimeAntideriv_sub]
        ext ⟨i, j, m⟩; simp [reducedRHSY_apply]
      rw [hrew, norm_neg]; exact hrhs_norm ΔPw δ_pw hΔPw φ0_x hφx_norm
    have hkv_diff : ∀ u v : E, ‖u‖ ≤ R → ‖u - v‖ ≤ ‖V - W‖ →
        ‖reducedPKMatrix ξ η τ (Pw_of V) *ᵥ u - reducedPKMatrix ξ η τ (Pw_of W) *ᵥ v‖ ≤
          (K_mat * R₀ * K_lip * (L_P : ℝ) + K_mat * M_P) * ‖V - W‖ := by
      intro u v hu huv
      have hrew : reducedPKMatrix ξ η τ (Pw_of V) *ᵥ u - reducedPKMatrix ξ η τ (Pw_of W) *ᵥ v =
          reducedPKMatrix ξ η τ ΔPw *ᵥ u + reducedPKMatrix ξ η τ (Pw_of W) *ᵥ (u - v) := by
        rw [← hPK_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
      rw [hrew]
      have ht1 : ‖reducedPKMatrix ξ η τ ΔPw *ᵥ u‖ ≤ K_mat * R₀ * δ_pw :=
        (matrix_mulVec_norm_le_of_entry _ (C_entry * δ_pw) (hR_bound ΔPw δ_pw hΔPw)
          (mul_nonneg hC_entry hδ_pw0) u).trans
          ((mul_le_mul_of_nonneg_left (hu.trans hR.2) (by positivity)).trans_eq
            (by dsimp only [K_mat]; ring))
      have ht2 : ‖reducedPKMatrix ξ η τ (Pw_of W) *ᵥ (u - v)‖ ≤ K_mat * M_P * ‖V - W‖ :=
        (matrix_mulVec_norm_le_of_entry _ (C_entry * M_P) (hR_bound _ M_P (hPw_bound hW))
          (mul_nonneg hC_entry hMP0) (u - v)).trans
          ((mul_le_mul_of_nonneg_left huv (by positivity)).trans_eq (by dsimp only [K_mat]; ring))
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [δ_pw]; ring))
    let K_diff := max 1 (max K_mat ((K_rhs + K_mat * R₀) * K_lip))
    have hK_diff1 : K_mat ≤ K_diff := (le_max_left _ _).trans (le_max_right 1 _)
    have hK_diff2 : (K_rhs + K_mat * R₀) * K_lip ≤ K_diff :=
      (le_max_right _ _).trans (le_max_right 1 _)
    have hC1_bound : (C_M1 * (K_diff * (M_P + (L_P : ℝ)))) / ρ₀ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hρ (by norm_num)]; have hC1_eq : C₁ = 2 * C_M1 * K_diff := rfl; linarith
    have hfinish : ∀ u : E, ‖u‖ ≤ K_rhs * δ_pw +
        (K_mat * R₀ * K_lip * (L_P : ℝ) + K_mat * M_P) * ‖V - W‖ →
        ‖(velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ u‖ ≤ (1 / 2 : ℝ) * ‖V - W‖ := fun u hu ↦ by
      have hu' : ‖u‖ ≤ K_diff * (M_P + (L_P : ℝ)) * ‖V - W‖ := calc
        ‖u‖ ≤ K_rhs * δ_pw + (K_mat * R₀ * K_lip * (L_P : ℝ) + K_mat * M_P) * ‖V - W‖ := hu
        _ = (K_mat * M_P + (K_rhs + K_mat * R₀) * K_lip * (L_P : ℝ)) * ‖V - W‖ := by
            dsimp only [δ_pw]; ring
        _ ≤ (K_diff * M_P + K_diff * (L_P : ℝ)) * ‖V - W‖ := by gcongr
        _ = K_diff * (M_P + (L_P : ℝ)) * ‖V - W‖ := by ring
      calc ‖(velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ u‖
          ≤ (C_M1 * (K_diff * (M_P + (L_P : ℝ)) * ‖V - W‖)) / ρ₀ :=
            (hM1_inv u).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hu' (by positivity)) hρ.le)
        _ = ((C_M1 * (K_diff * (M_P + (L_P : ℝ)))) / ρ₀) * ‖V - W‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖V - W‖ := mul_le_mul_of_nonneg_right hC1_bound (norm_nonneg _)
    have h1 : ‖(Φ V - Φ W).1‖ ≤ (1 / 2 : ℝ) * ‖V - W‖ := by
      have hrew : (Φ V - Φ W).1 = (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ
          ((reducedRHSX ξ η τ (Pw_of V) φ0_y πhat0_x - reducedRHSX ξ η τ (Pw_of W) φ0_y πhat0_x) -
           (reducedPKMatrix ξ η τ (Pw_of V) *ᵥ V.2 - reducedPKMatrix ξ η τ (Pw_of W) *ᵥ W.2)) := by
        dsimp only [Φ]; rw [Prod.fst_sub, ← Matrix.mulVec_sub]; congr 1; abel
      rw [hrew]
      exact hfinish _ ((norm_sub_le _ _).trans (add_le_add hrhsX_diff
        (hkv_diff V.2 W.2 (hV_le hV).2 (le_max_right ‖V.1 - W.1‖ ‖V.2 - W.2‖))))
    have h2 : ‖(Φ V - Φ W).2‖ ≤ (1 / 2 : ℝ) * ‖V - W‖ := by
      have hrew : (Φ V - Φ W).2 = (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ
          ((reducedRHSY ξ η τ (Pw_of V) φ0_x πhat0_y - reducedRHSY ξ η τ (Pw_of W) φ0_x πhat0_y) +
           (reducedPKMatrix ξ η τ (Pw_of V) *ᵥ V.1 - reducedPKMatrix ξ η τ (Pw_of W) *ᵥ W.1)) := by
        dsimp only [Φ]; rw [Prod.snd_sub, ← Matrix.mulVec_sub]; congr 1; abel
      rw [hrew]
      exact hfinish _ ((norm_add_le _ _).trans (add_le_add hrhsY_diff
        (hkv_diff V.1 W.1 (hV_le hV).1 (le_max_left ‖V.1 - W.1‖ ‖V.2 - W.2‖))))
    rw [Prod.norm_def]; exact max_le h1 h2
  have hComplete : IsComplete (Metric.closedBall (0 : E × E) R) :=
    Metric.isClosed_closedBall.isComplete
  have h0_mem : (0 : E × E) ∈ Metric.closedBall 0 R := by simp [hR.1.le]
  let V_star :=
    ContractingWith.efixedPoint' Φ hComplete hMaps hContr 0 h0_mem (edist_ne_top 0 (Φ 0))
  have hV_mem : V_star ∈ Metric.closedBall 0 R :=
    ContractingWith.efixedPoint_mem' hComplete hMaps hContr h0_mem (edist_ne_top 0 (Φ 0))
  have hV_fix : Φ V_star = V_star :=
    ContractingWith.efixedPoint_isFixedPt' hComplete hMaps hContr h0_mem (edist_ne_top 0 (Φ 0))
  have hM_det : IsUnit (velocityMassMatrix ξ η τ ρ₀).det :=
    (velocityMassMatrix ξ η τ ρ₀).isUnit_iff_isUnit_det.mp
      (isUnit_velocityMassMatrix hρ hξ hη hτ)
  have hfix_iff : ∀ V : E × E, Φ V = V ↔
      reducedSpaceTimeMatrix ξ η τ ρ₀ (Pw_of V) *ᵥ Sum.elim V.1 V.2 =
        Sum.elim (reducedRHSX ξ η τ (Pw_of V) φ0_y πhat0_x)
          (reducedRHSY ξ η τ (Pw_of V) φ0_x πhat0_y) := by
    intro V
    let M := velocityMassMatrix ξ η τ ρ₀
    let K := reducedPKMatrix ξ η τ (Pw_of V)
    let rx := reducedRHSX ξ η τ (Pw_of V) φ0_y πhat0_x
    let ry := reducedRHSY ξ η τ (Pw_of V) φ0_x πhat0_y
    have hmul_iff : ∀ u v : E, M⁻¹ *ᵥ u = v ↔ M *ᵥ v = u := fun u v ↦
      ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_det,
        Matrix.one_mulVec],
       fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_det,
         Matrix.one_mulVec]⟩
    rw [reducedSpaceTimeMatrix_mulVec, Prod.ext_iff]
    change (M⁻¹ *ᵥ (rx - K *ᵥ V.2) = V.1 ∧ M⁻¹ *ᵥ (ry + K *ᵥ V.1) = V.2) ↔
      Sum.elim (M *ᵥ V.1 + K *ᵥ V.2) (-K *ᵥ V.1 + M *ᵥ V.2) = Sum.elim rx ry
    rw [hmul_iff, hmul_iff]
    constructor
    · rintro ⟨h1, h2⟩; ext s; rcases s with a | a
      · have ha := congrFun h1 a; simp only [Pi.sub_apply] at ha
        simp only [Sum.elim_inl, Pi.add_apply]; linarith
      · have ha := congrFun h2 a; simp only [Pi.add_apply] at ha
        simp only [Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply]; linarith
    · intro h; refine ⟨?_, ?_⟩
      · ext a; have ha := congrFun h (Sum.inl a); simp only [Sum.elim_inl, Pi.add_apply] at ha
        simp only [Pi.sub_apply]; linarith
      · ext a; have ha := congrFun h (Sum.inr a)
        simp only [Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply] at ha
        simp only [Pi.add_apply]; linarith
  let φx₀ := φx_of V_star.1
  let φy₀ := φy_of V_star.2
  let πx₀ := velocityMassMatrix ξ η τ ρ₀ *ᵥ V_star.1
  let πy₀ := velocityMassMatrix ξ η τ ρ₀ *ᵥ V_star.2
  let πhat1_x₀ : SpatialNodeIdx N → ℝ := fun idx ↦
    πhat0_x idx + ∑ k : Fin (Nt + 1),
      (discretePKMatrix ξ η τ (Pw_of V_star) *ᵥ φy₀) (idx.1, idx.2, k)
  let πhat1_y₀ : SpatialNodeIdx N → ℝ := fun idx ↦
    πhat0_y idx - ∑ k : Fin (Nt + 1),
      (discretePKMatrix ξ η τ (Pw_of V_star) *ᵥ φx₀) (idx.1, idx.2, k)
  have hVx₀ : spaceTimeEt N Nt *ᵥ φx₀ = V_star.1 := by simp [φx₀, φx_of, Matrix.mulVec_add]
  have hVy₀ : spaceTimeEt N Nt *ᵥ φy₀ = V_star.2 := by simp [φy₀, φy_of, Matrix.mulVec_add]
  let sol₀ : { s : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
      (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
      (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ) //
      (spaceTimeEt N Nt *ᵥ s.2.2.1, spaceTimeEt N Nt *ᵥ s.2.2.2.1) ∈
        Metric.closedBall (0 : E × E) R } :=
    ⟨(πx₀, πy₀, φx₀, φy₀, πhat1_x₀, πhat1_y₀), by simpa [hVx₀, hVy₀] using hV_mem⟩
  refine ⟨sol₀, ⟨?_, hdet_mem hV_mem⟩, ?_⟩
  · dsimp only [sol₀]
    rw [reducedSpaceTime_iff_isDiscreteSpaceTimeSolution hρ hξ hη hτ _
      φ0_x φ0_y πhat0_x πhat0_y πx₀ πy₀ φx₀ φy₀ πhat1_x₀ πhat1_y₀]
    dsimp only; rw [hVx₀, hVy₀]
    exact ⟨(hfix_iff V_star).mp hV_fix, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨⟨πx, πy, φx, φy, πhat1_x, πhat1_y⟩, hW_mem⟩ ⟨hsol, _⟩
    dsimp only at hsol hW_mem
    rw [reducedSpaceTime_iff_isDiscreteSpaceTimeSolution hρ hξ hη hτ _
      φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y] at hsol
    dsimp only at hsol
    rcases hsol with ⟨hred, hπx, hπy, hφx, hφy, hπhat1_x, hπhat1_y⟩
    let W : E × E := (spaceTimeEt N Nt *ᵥ φx, spaceTimeEt N Nt *ᵥ φy)
    have hφ_eq : φx = φx_of W.1 ∧ φy = φy_of W.2 := ⟨hφx, hφy⟩
    have hPw_eq : (fun x y t ↦ P_law (discreteGrad2DMatrix ξ η τ φx φy x y t).det) = Pw_of W := by
      rw [hφ_eq.1, hφ_eq.2]
    rw [hPw_eq] at hred hπhat1_x hπhat1_y
    have hW_fix : Φ W = W := (hfix_iff W).mpr hred
    have hW_eq : W = V_star := by
      have hd : dist W V_star ≤ (1 / 2 : ℝ) * dist W V_star := by
        have hd0 : dist (Φ W) (Φ V_star) ≤ (1 / 2 : ℝ) * dist W V_star := by
          simpa [Subtype.dist_eq] using hContr.2.dist_le_mul ⟨W, hW_mem⟩ ⟨V_star, hV_mem⟩
        rwa [hW_fix, hV_fix] at hd0
      exact dist_eq_zero.mp (by linarith [dist_nonneg (x := W) (y := V_star)])
    have hVx : spaceTimeEt N Nt *ᵥ φx = V_star.1 := congrArg Prod.fst hW_eq
    have hVy : spaceTimeEt N Nt *ᵥ φy = V_star.2 := congrArg Prod.snd hW_eq
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact hπx.trans (by rw [hVx])
    · exact hπy.trans (by rw [hVy])
    · exact hφx.trans (by rw [hVx])
    · exact hφy.trans (by rw [hVy])
    · exact hπhat1_x.trans (by rw [hW_eq, hφy.trans (by rw [hVy])])
    · exact hπhat1_y.trans (by rw [hW_eq, hφx.trans (by rw [hVx])])

/-- Local Lipschitz constant on `[1 / 2, 3 / 2]` from a `C^1` derivative bound on `(0, ∞)`. -/
theorem lipschitzOn_Icc_of_contDiffOn_Ioi {P_law : ℝ → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hP : ContDiffOn ℝ 1 P_law (Set.Ioi 0))
    (hD : ∀ J ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |deriv P_law J| ≤ D) :
    LipschitzOnWith D.toNNReal P_law (Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
  have hsub : Set.Icc (1 / 2 : ℝ) (3 / 2) ⊆ Set.Ioi 0 := fun J hJ ↦ show (0 : ℝ) < J by
    linarith [hJ.1]
  have hdiff : ∀ J ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), DifferentiableAt ℝ P_law J := fun J hJ ↦
    ((hP.differentiableOn one_ne_zero) J (hsub hJ)).differentiableAt
      (isOpen_Ioi.mem_nhds (hsub hJ))
  refine (convex_Icc (1 / 2 : ℝ) (3 / 2)).lipschitzOnWith_of_nnNorm_deriv_le hdiff (fun J hJ ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal D hD0]
  exact hD J hJ

/-- Local nonlinear well-posedness for any `C^1` barotropic pressure law `P_law : (0, ∞) → ℝ`:
for any `1 ≤ N`, `1 ≤ Nt`, injective `ξ, η, τ`, and `ContDiffOn ℝ 1 P_law (Set.Ioi 0)`, there
exist `R > 0`, `δ > 0`, and `ρ_min > 0` such that for all `ρ₀ ≥ ρ_min` and initial data within
`δ` of the reference configuration, the nonlinear pressure-coupled discrete system admits a
unique solution in `closedBall 0 R` with `1 / 2 ≤ det F_h ≤ 3 / 2` on `[-1, 1]^3`. -/
theorem existsUnique_nonlinear_isDiscreteSpaceTimeSolution_local {N Nt : ℕ}
    (hN : 1 ≤ N) (hNt : 1 ≤ Nt)
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (P_law : ℝ → ℝ) (hP : ContDiffOn ℝ 1 P_law (Set.Ioi 0)) :
    ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ ρ_min > (0 : ℝ),
      ∀ {ρ₀ : ℝ}, ρ_min ≤ ρ₀ →
      ∀ (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ),
        ‖φ0_x - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤ δ →
        ‖φ0_y - (fun p : SpatialNodeIdx N ↦ η p.2)‖ ≤ δ →
        ‖πhat0_x‖ ≤ δ →
        ‖πhat0_y‖ ≤ δ →
        ∃! sol : { s : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
            (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
            (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ) //
            (spaceTimeEt N Nt *ᵥ s.2.2.1, spaceTimeEt N Nt *ᵥ s.2.2.2.1) ∈
              Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R },
          IsDiscreteSpaceTimeSolution ξ η τ ρ₀
            (fun x y t ↦ P_law (discreteGrad2DMatrix ξ η τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det)
            φ0_x φ0_y πhat0_x πhat0_y
            sol.1.1 sol.1.2.1 sol.1.2.2.1 sol.1.2.2.2.1 sol.1.2.2.2.2.1 sol.1.2.2.2.2.2 ∧
          (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
            (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ η τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det ∧
            (discreteGrad2DMatrix ξ η τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det ≤ 3 / 2) := by
  obtain ⟨R₀, hR₀, δ_φ, hδφ, C₀, hC₀, C₁, hC₁, hpicard⟩ :=
    existsUnique_nonlinear_isDiscreteSpaceTimeSolution_picard hN hNt hξ hη hτ
  have hsub : Set.Icc (1 / 2 : ℝ) (3 / 2) ⊆ Set.Ioi 0 := fun J hJ ↦ show (0 : ℝ) < J by
    linarith [hJ.1]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP.continuousOn.mono hsub)
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hP.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub)
  let M_P := max M₀ 0
  let D_P := max D₀ 0
  have hM_bound : ∀ J ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |P_law J| ≤ M_P := fun J hJ ↦ by
    have h := hM₀ J hJ; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hD_bound : ∀ J ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |deriv P_law J| ≤ D_P := fun J hJ ↦ by
    have h := hD₀ J hJ; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hLipP := lipschitzOn_Icc_of_contDiffOn_Ioi (le_max_right D₀ 0) hP hD_bound
  let δ := min δ_φ 1
  let ρ_min := max (C₀ * (M_P + 2 * δ) / R₀) (C₁ * (M_P + D_P)) + 1
  have hδ_pos : 0 < δ := lt_min hδφ zero_lt_one
  have hρ_min : 0 < ρ_min := by
    have h1 : 0 ≤ max (C₀ * (M_P + 2 * δ) / R₀) (C₁ * (M_P + D_P)) :=
      le_max_of_le_right (mul_nonneg hC₁.le (add_nonneg (le_max_right _ _) (le_max_right _ _)))
    linarith
  refine ⟨R₀, hR₀, δ, hδ_pos, ρ_min, hρ_min, fun {ρ₀} hρ₀ φ0_x φ0_y πhat0_x πhat0_y
      hx hy hπx hπy ↦ ?_⟩
  have hρ : 0 < ρ₀ := lt_of_lt_of_le hρ_min hρ₀
  have hc0 : C₀ * (M_P + ‖πhat0_x‖ + ‖πhat0_y‖) ≤ ρ₀ * R₀ := by
    have h1 : C₀ * (M_P + ‖πhat0_x‖ + ‖πhat0_y‖) ≤ C₀ * (M_P + 2 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    exact h1.trans ((div_le_iff₀ hR₀).mp ((le_max_left _ _).trans (by linarith)))
  have hc1 : C₁ * (M_P + (D_P.toNNReal : ℝ)) ≤ ρ₀ := by
    rw [Real.coe_toNNReal D_P (le_max_right D₀ 0)]
    exact (le_max_right _ _).trans (by linarith)
  exact hpicard hρ P_law M_P D_P.toNNReal hM_bound hLipP ⟨hR₀, le_rfl⟩
    φ0_x φ0_y πhat0_x πhat0_y (hx.trans (min_le_left _ _)) (hy.trans (min_le_left _ _)) hc0 hc1

/-- Local nonlinear well-posedness for fixed reference density `0 < ρ₀` in the small-stiffness
regime: for any `1 ≤ N`, `1 ≤ Nt`, injective `ξ, η, τ`, and `0 < ρ₀`, there exist `R, δ_φ, δ_π,
δ_P > 0` such that any `C^1` pressure law `P_law` with equilibrium gauge normalization `P_law 1 = 0`
and derivative bounded by `δ_P` on `[1 / 2, 3 / 2]`, together with initial data within `(δ_φ,
δ_π)` of equilibrium, admits a unique solution in `closedBall 0 R` with
`1 / 2 ≤ det F_h ≤ 3 / 2` on `[-1, 1]^3`. -/
theorem existsUnique_nonlinear_isDiscreteSpaceTimeSolution_of_small_stiffness {N Nt : ℕ}
    (hN : 1 ≤ N) (hNt : 1 ≤ Nt)
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) :
    ∃ R > (0 : ℝ), ∃ δ_φ > (0 : ℝ), ∃ δ_π > (0 : ℝ), ∃ δ_P > (0 : ℝ),
      ∀ (P_law : ℝ → ℝ),
        ContDiffOn ℝ 1 P_law (Set.Ioi 0) →
        P_law 1 = 0 →
        (∀ J ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |deriv P_law J| ≤ δ_P) →
        ∀ (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ),
          ‖φ0_x - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤ δ_φ →
          ‖φ0_y - (fun p : SpatialNodeIdx N ↦ η p.2)‖ ≤ δ_φ →
          ‖πhat0_x‖ ≤ δ_π →
          ‖πhat0_y‖ ≤ δ_π →
          ∃! sol : { s : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
              (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
              (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ) //
              (spaceTimeEt N Nt *ᵥ s.2.2.1, spaceTimeEt N Nt *ᵥ s.2.2.2.1) ∈
                Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R },
            IsDiscreteSpaceTimeSolution ξ η τ ρ₀
              (fun x y t ↦ P_law (discreteGrad2DMatrix ξ η τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det)
              φ0_x φ0_y πhat0_x πhat0_y
              sol.1.1 sol.1.2.1 sol.1.2.2.1 sol.1.2.2.2.1 sol.1.2.2.2.2.1 sol.1.2.2.2.2.2 ∧
            (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
              (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ η τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det ∧
              (discreteGrad2DMatrix ξ η τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det ≤ 3 / 2) := by
  obtain ⟨R₀, hR₀, δ_φ, hδφ, C₀, hC₀, C₁, hC₁, hpicard⟩ :=
    existsUnique_nonlinear_isDiscreteSpaceTimeSolution_picard hN hNt hξ hη hτ
  let δ_π := (ρ₀ * R₀) / (4 * C₀)
  let δ_P := min (ρ₀ / (2 * C₁)) ((ρ₀ * R₀) / (2 * C₀))
  have hδπ : 0 < δ_π := by positivity
  have hδP : 0 < δ_P := lt_min (by positivity) (by positivity)
  refine ⟨R₀, hR₀, δ_φ, hδφ, δ_π, hδπ, δ_P, hδP,
    fun P_law hP hP1 hdP φ0_x φ0_y πhat0_x πhat0_y hx hy hπx hπy ↦ ?_⟩
  have hLipP := lipschitzOn_Icc_of_contDiffOn_Ioi hδP.le hP hdP
  have hM : ∀ J ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |P_law J| ≤ δ_P := fun J hJ ↦ by
    have hd := hLipP.dist_le_mul J hJ 1 ⟨by norm_num, by norm_num⟩
    rw [Real.dist_eq, hP1, sub_zero, Real.coe_toNNReal δ_P hδP.le, Real.dist_eq] at hd
    exact hd.trans (mul_le_of_le_one_right hδP.le (abs_le.mpr ⟨by linarith [hJ.1],
      by linarith [hJ.2]⟩))
  have hc0 : C₀ * (δ_P + ‖πhat0_x‖ + ‖πhat0_y‖) ≤ ρ₀ * R₀ := by
    have hP_le : C₀ * δ_P ≤ (ρ₀ * R₀) / 2 := by
      have h1 : δ_P ≤ (ρ₀ * R₀) / (2 * C₀) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have hx_le : C₀ * ‖πhat0_x‖ ≤ (ρ₀ * R₀) / 4 :=
      (mul_le_mul_of_nonneg_left hπx hC₀.le).trans_eq (by dsimp only [δ_π]; field_simp [hC₀.ne'])
    have hy_le : C₀ * ‖πhat0_y‖ ≤ (ρ₀ * R₀) / 4 :=
      (mul_le_mul_of_nonneg_left hπy hC₀.le).trans_eq (by dsimp only [δ_π]; field_simp [hC₀.ne'])
    nlinarith
  have hc1 : C₁ * (δ_P + (δ_P.toNNReal : ℝ)) ≤ ρ₀ := by
    rw [Real.coe_toNNReal δ_P hδP.le]
    have hP_le : C₁ * δ_P ≤ ρ₀ / 2 := by
      have h1 : δ_P ≤ ρ₀ / (2 * C₁) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    linarith
  exact hpicard hρ P_law δ_P δ_P.toNNReal hM hLipP ⟨hR₀, le_rfl⟩ φ0_x φ0_y πhat0_x πhat0_y
    hx hy hc0 hc1

end

end Papers.arxiv_2512_08841
