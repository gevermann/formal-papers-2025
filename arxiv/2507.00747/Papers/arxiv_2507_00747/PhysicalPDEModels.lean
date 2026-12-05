module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2507_00747.BeamPDE

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Physical PDE Semi-Discretizations: Clamped Beam and 2D Navier–Stokes

Formalization of Sections 4.2 (`\eqref{eq:beam_nd}`, `d_z = 3`) and 4.3 (`\eqref{eq:N-S}`,
`d_z = 2`) of Delgado-Cano, Kracht, Fasel, and Herrmann, *SINDy on slow manifolds*
(`arXiv:2507.00747v1`):
1. **Clamped Euler–Bernoulli / von Kármán beam (`§4.2`, `d_z = 3`)**: `beamGalerkinPoly`,
   `beamGalerkinPoly_totalDegree_le`, `beamGalerkinPoly_eval`, and `beam_galerkin_nz1_witness`.
2. **2D incompressible Navier–Stokes (`§4.3`, `d_z = 2`)** on `EuclideanSpace ℝ (Fin 2)` via
   `PaperLib.Analysis.PDE.IncompressibleFluid`: `IsDimensionalNavierStokesOn`,
   `isDimensionalNavierStokesOn_iff_isClassicalNavierStokesOn`,
   `isDimensionalNavierStokesOn_planarShearVelocity_id`, `reynoldsNumber`,
   `isClassicalDivergenceFreeOn_linearComb`, `nsGalerkinPoly`, `nsGalerkinPoly_totalDegree_le`,
   `nsGalerkinPoly_eval`, and `navierStokes_galerkin_nz2_witness`.
For Section 4.2 non-dimensionalization errata see `BeamPDE` and `BeamErratum`.
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open InnerProductSpace Laplacian MeasureTheory TauCeti.PDE
open MvPolynomial (C X)
open scoped ContDiff Gradient InnerProductSpace Interval

/-! ### Shared Multivariate Polynomial Helpers -/

private lemma totalDegree_C_mul_X_le {σ : Type*} (a : ℝ) (v : σ) :
    (C a * X v : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)
private lemma totalDegree_sum_C_mul_X_le {σ ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → σ) :
    (∑ i ∈ s, C (c i) * X (v i) : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_finsetSum s _).trans
    (Finset.sup_le fun _ _ ↦ totalDegree_C_mul_X_le _ _)
private lemma totalDegree_doubleSum_quad_le {σ ι : Type*} (s : Finset ι) (a : ι → ι → ℝ)
    (v : ι → σ) :
    (∑ k ∈ s, ∑ l ∈ s, C (a k l) * X (v k) * X (v l) : MvPolynomial σ ℝ).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_finsetSum s _).trans (Finset.sup_le fun _ _ ↦
    (MvPolynomial.totalDegree_finsetSum s _).trans (Finset.sup_le fun _ _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add (totalDegree_C_mul_X_le _ _)
        (by rw [MvPolynomial.totalDegree_X])).trans (by norm_num))))

/-! ### Part 1. Clamped Euler–Bernoulli / von Kármán Beam Cubic Semi-Discretization (`d_z = 3`) -/

private lemma iteratedDeriv_linComb {ι : Type*} (s : Finset ι) (n : ℕ) (c : ι → ℝ)
    (φ : ι → ℝ → ℝ) (hφ : ∀ k ∈ s, ContDiff ℝ n (φ k)) (x : ℝ) :
    iteratedDeriv n (fun t ↦ ∑ k ∈ s, c k * φ k t) x = ∑ k ∈ s, c k * iteratedDeriv n (φ k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : ContDiffAt ℝ n (fun t ↦ c a * φ a t) x :=
      (contDiff_const.mul (hφ a (Finset.mem_insert_self a s))).contDiffAt
    have h2 : ContDiffAt ℝ n (fun t ↦ ∑ k ∈ s, c k * φ k t) x :=
      (ContDiff.sum fun k hk ↦ contDiff_const.mul (hφ k (Finset.mem_insert_of_mem hk))).contDiffAt
    rw [show (fun t ↦ ∑ k ∈ insert a s, c k * φ k t) =
          fun t ↦ c a * φ a t + ∑ k ∈ s, c k * φ k t by ext t; exact Finset.sum_insert ha,
      iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field, Finset.sum_insert ha,
      ih fun k hk ↦ hφ k (Finset.mem_insert_of_mem hk)]

section BeamPolyDefs
variable {n_z : ℕ} (c₁ c₂ c₃ α₄ : ℝ) (φ ψ : Fin n_z → ℝ → ℝ)

/-- Cubic Petrov–Galerkin / Galerkin polynomial vector field on `Fin n_z ⊕ Fin n_z` for
`\eqref{eq:beam_nd}` projected onto spatial modes `φ` against test functions `ψ`. -/
noncomputable def beamGalerkinPoly : (Fin n_z ⊕ Fin n_z) → MvPolynomial (Fin n_z ⊕ Fin n_z) ℝ
  | Sum.inl i => ∑ k : Fin n_z, C (∫ ξ in (-1 : ℝ)..1, ψ i ξ * φ k ξ) * X (Sum.inr k)
  | Sum.inr i =>
      ∑ k : Fin n_z, C ((-c₁) * ∫ ξ in (-1 : ℝ)..1, ψ i ξ * φ k ξ) * X (Sum.inr k) +
      ∑ k : Fin n_z, C (((-α₄) * ∫ ξ in (-1 : ℝ)..1, ψ i ξ * iteratedDeriv 4 (φ k) ξ) -
        (c₂ * ∫ ξ in (-1 : ℝ)..1, ψ i ξ * iteratedDeriv 2 (φ k) ξ)) * X (Sum.inl k) +
      C c₃ * (∑ k : Fin n_z, ∑ l : Fin n_z,
        C (∫ s in (-1 : ℝ)..1, deriv (φ k) s * deriv (φ l) s) * X (Sum.inl k) * X (Sum.inl l)) *
        (∑ m : Fin n_z, C (∫ ξ in (-1 : ℝ)..1, ψ i ξ * iteratedDeriv 2 (φ m) ξ) * X (Sum.inl m))

/-- Definitional formula for the displacement component of `beamGalerkinPoly`. -/
theorem beamGalerkinPoly_inl_def (i : Fin n_z) :
    beamGalerkinPoly c₁ c₂ c₃ α₄ φ ψ (Sum.inl i) =
      ∑ k : Fin n_z, C (∫ ξ in (-1 : ℝ)..1, ψ i ξ * φ k ξ) * X (Sum.inr k) := rfl

/-- Definitional formula for the velocity component of `beamGalerkinPoly`. -/
theorem beamGalerkinPoly_inr_def (i : Fin n_z) :
    beamGalerkinPoly c₁ c₂ c₃ α₄ φ ψ (Sum.inr i) =
      ∑ k : Fin n_z, C ((-c₁) * ∫ ξ in (-1 : ℝ)..1, ψ i ξ * φ k ξ) * X (Sum.inr k) +
      ∑ k : Fin n_z, C (((-α₄) * ∫ ξ in (-1 : ℝ)..1, ψ i ξ * iteratedDeriv 4 (φ k) ξ) -
        (c₂ * ∫ ξ in (-1 : ℝ)..1, ψ i ξ * iteratedDeriv 2 (φ k) ξ)) * X (Sum.inl k) +
      C c₃ * (∑ k : Fin n_z, ∑ l : Fin n_z,
        C (∫ s in (-1 : ℝ)..1, deriv (φ k) s * deriv (φ l) s) * X (Sum.inl k) * X (Sum.inl l)) *
        (∑ m : Fin n_z,
          C (∫ ξ in (-1 : ℝ)..1, ψ i ξ * iteratedDeriv 2 (φ m) ξ) * X (Sum.inl m)) := rfl

/-- **Beam polynomial degree bound (`d_z = 3`)**: every component has total degree `≤ 3`. -/
theorem beamGalerkinPoly_totalDegree_le (j : Fin n_z ⊕ Fin n_z) :
    (beamGalerkinPoly c₁ c₂ c₃ α₄ φ ψ j).totalDegree ≤ 3 := by
  rcases j with (i | i)
  · exact (totalDegree_sum_C_mul_X_le Finset.univ _ _).trans (by decide)
  · rw [beamGalerkinPoly_inr_def]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((totalDegree_sum_C_mul_X_le Finset.univ _ _).trans (by decide))
        ((totalDegree_sum_C_mul_X_le Finset.univ _ _).trans (by decide))))
      ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add
        ((MvPolynomial.totalDegree_mul _ _).trans (by
          simp only [MvPolynomial.totalDegree_C, zero_add]
          exact totalDegree_doubleSum_quad_le Finset.univ _ Sum.inl))
        (totalDegree_sum_C_mul_X_le Finset.univ _ _))))
end BeamPolyDefs

/-- **Cubic Galerkin / Petrov–Galerkin semi-discretization (`d_z = 3`)**: for `C^4` modes `φ` and
test functions `ψ` continuous on `[-1, 1]`, evaluating `beamGalerkinPoly` at `(x, v)` matches the
projected Euler–Bernoulli / von Kármán beam PDE over `[-1, 1]`. -/
theorem beamGalerkinPoly_eval {n_z : ℕ} (c₁ c₂ c₃ α₄ : ℝ) {φ ψ : Fin n_z → ℝ → ℝ}
    (hφ : ∀ k, ContDiff ℝ 4 (φ k)) (hψ : ∀ i, ContinuousOn (ψ i) (Set.Icc (-1 : ℝ) 1))
    (x v : Fin n_z → ℝ) (i : Fin n_z) :
    let w : ℝ → ℝ := fun ξ ↦ ∑ k : Fin n_z, x k * φ k ξ
    let vel : ℝ → ℝ := fun ξ ↦ ∑ k : Fin n_z, v k * φ k ξ
    MvPolynomial.eval (Sum.elim x v) (beamGalerkinPoly c₁ c₂ c₃ α₄ φ ψ (Sum.inl i)) =
        ∫ ξ in (-1 : ℝ)..1, ψ i ξ * vel ξ ∧
      MvPolynomial.eval (Sum.elim x v) (beamGalerkinPoly c₁ c₂ c₃ α₄ φ ψ (Sum.inr i)) =
        ∫ ξ in (-1 : ℝ)..1, ψ i ξ * (-c₁ * vel ξ - α₄ * iteratedDeriv 4 w ξ -
          (c₂ - c₃ * ∫ s in (-1 : ℝ)..1, (deriv w s) ^ 2) * iteratedDeriv 2 w ξ) := by
  dsimp only; let w ξ := ∑ k : Fin n_z, x k * φ k ξ; let vel ξ := ∑ k : Fin n_z, v k * φ k ξ
  have hφ1 k : Continuous (deriv (φ k)) := by
    simpa only [iteratedDeriv_one] using (hφ k).continuous_iteratedDeriv 1 (by norm_num)
  have hInt {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
      IntervalIntegrable (fun ξ ↦ a * (ψ i ξ * g ξ)) volume (-1) 1 :=
    ((hψ i).mul hg.continuousOn).intervalIntegrable_of_Icc (by norm_num) |>.const_mul a
  refine ⟨by
    rw [show (fun ξ ↦ ψ i ξ * vel ξ) = fun ξ ↦ ∑ k : Fin n_z, v k * (ψ i ξ * φ k ξ) by
        ext ξ; simp only [vel, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun k _ ↦ hInt (hφ k).continuous (v k),
      beamGalerkinPoly_inl_def]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm], ?_⟩
  let S : ℝ := ∫ s in (-1 : ℝ)..1, (deriv w s) ^ 2
  have hS : S = ∑ k : Fin n_z, ∑ l : Fin n_z,
      (∫ s in (-1 : ℝ)..1, deriv (φ k) s * deriv (φ l) s) * x k * x l := by
    have hi k l : IntervalIntegrable (fun s ↦ (x k * x l) * (deriv (φ k) s * deriv (φ l) s))
        volume (-1) 1 := ((hφ1 k).mul (hφ1 l)).continuousOn.intervalIntegrable.const_mul _
    rw [show S = ∫ s in (-1 : ℝ)..1, ∑ k : Fin n_z, ∑ l : Fin n_z,
        (x k * x l) * (deriv (φ k) s * deriv (φ l) s) from
        congrArg (fun f ↦ ∫ s in (-1 : ℝ)..1, f s) (funext fun s ↦ by
          have hw1 := iteratedDeriv_linComb Finset.univ 1 x φ
            (fun k _ ↦ (hφ k).of_le (by norm_num)) s
          simp only [iteratedDeriv_one] at hw1
          rw [hw1, sq, Finset.sum_mul]; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring),
      intervalIntegral.integral_finsetSum fun k _ ↦ by
        rw [show (fun s ↦ ∑ l : Fin n_z, x k * x l * (deriv (φ k) s * deriv (φ l) s)) =
          ∑ l : Fin n_z, fun s ↦ x k * x l * (deriv (φ k) s * deriv (φ l) s) by ext s; simp]
        exact IntervalIntegrable.sum Finset.univ fun l _ ↦ hi k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun l _ ↦ hi k l]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  let h1 k := hInt (hφ k).continuous (-c₁ * v k)
  let h4 k := hInt ((hφ k).continuous_iteratedDeriv 4 (by norm_num)) (-α₄ * x k)
  let h2 k := hInt ((hφ k).continuous_iteratedDeriv 2 (by norm_num)) ((c₃ * S - c₂) * x k)
  rw [show (∫ ξ in (-1 : ℝ)..1, ψ i ξ * (-c₁ * vel ξ - α₄ * iteratedDeriv 4 w ξ -
      (c₂ - c₃ * ∫ s in (-1 : ℝ)..1, (deriv w s) ^ 2) * iteratedDeriv 2 w ξ)) =
      ∫ ξ in (-1 : ℝ)..1, ∑ k : Fin n_z, ((-c₁ * v k) * (ψ i ξ * φ k ξ) +
        ((-α₄ * x k) * (ψ i ξ * iteratedDeriv 4 (φ k) ξ) +
          ((c₃ * S - c₂) * x k) * (ψ i ξ * iteratedDeriv 2 (φ k) ξ))) from
      congrArg (fun f ↦ ∫ ξ in (-1 : ℝ)..1, f ξ) (funext fun ξ ↦ by
        have hw2 := iteratedDeriv_linComb Finset.univ 2 x φ
          (fun k _ ↦ (hφ k).of_le (by norm_num)) ξ
        have hw4 := iteratedDeriv_linComb Finset.univ 4 x φ (fun k _ ↦ hφ k) ξ
        dsimp only [w, vel]; rw [hw2, hw4]
        simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring),
    intervalIntegral.integral_finsetSum fun k _ ↦ (h1 k).add ((h4 k).add (h2 k))]
  simp only [beamGalerkinPoly_inr_def, map_add, map_mul, map_sum, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
  rw [← hS, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_add (h1 k) ((h4 k).add (h2 k)),
    intervalIntegral.integral_add (h4 k) (h2 k), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-- **Sharp clamped beam Galerkin witness (`n_z = 1`)**: for any `c₃ ≠ 0` (in particular
`(2, 30, 10000, 1)`), the clamped mode `φ 0 ξ = (1 - ξ^2)^2` on `[-1, 1]` yields exact degrees
`(1, 3)` and exact Galerkin evaluation agreement. -/
theorem beam_galerkin_nz1_witness (c₁ c₂ c₃ α₄ : ℝ) (hc₃ : c₃ ≠ 0) :
    let φ : Fin 1 → ℝ → ℝ := fun _ ξ ↦ (1 - ξ ^ 2) ^ 2
    let P := beamGalerkinPoly c₁ c₂ c₃ α₄ φ φ
    (∀ k, ContDiff ℝ 4 (φ k)) ∧ BeamClampedOn (-1) 1 (fun ξ _ ↦ φ 0 ξ) ∧
      (P (Sum.inl 0)).totalDegree = 1 ∧ (P (Sum.inr 0)).totalDegree = 3 ∧
      (∀ (x v : Fin 1 → ℝ),
        let w : ℝ → ℝ := fun ξ ↦ ∑ k : Fin 1, x k * φ k ξ
        let vel : ℝ → ℝ := fun ξ ↦ ∑ k : Fin 1, v k * φ k ξ
        MvPolynomial.eval (Sum.elim x v) (P (Sum.inl 0)) =
          ∫ ξ in (-1 : ℝ)..1, φ 0 ξ * vel ξ ∧
        MvPolynomial.eval (Sum.elim x v) (P (Sum.inr 0)) =
          ∫ ξ in (-1 : ℝ)..1, φ 0 ξ * (-c₁ * vel ξ - α₄ * iteratedDeriv 4 w ξ -
            (c₂ - c₃ * ∫ s in (-1 : ℝ)..1, (deriv w s) ^ 2) * iteratedDeriv 2 w ξ)) := by
  intro φ P
  have hφ : ∀ k : Fin 1, ContDiff ℝ 4 (φ k) := fun _ ↦ by
    change ContDiff ℝ 4 (fun ξ : ℝ ↦ (1 - ξ ^ 2) ^ 2); fun_prop
  have hd (ξ : ℝ) : deriv (φ 0) ξ = -4 * ξ * (1 - ξ ^ 2) :=
    (show (2 : ℕ) * (1 - ξ ^ 2) ^ (2 - 1) * (0 - (2 : ℕ) * ξ ^ (2 - 1)) =
      -4 * ξ * (1 - ξ ^ 2) by norm_num; ring) ▸
      (((hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ξ)).pow 2).deriv
  have hbc : BeamClampedOn (-1) 1 (fun ξ _ ↦ φ 0 ξ) := fun _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [φ, hd]
  have hcont_d : Continuous (deriv (φ 0)) := by
    simpa only [iteratedDeriv_one] using (hφ 0).continuous_iteratedDeriv 1 (by norm_num)
  have hM_pos : 0 < ∫ ξ in (-1 : ℝ)..1, φ 0 ξ * φ 0 ξ :=
    intervalIntegral.integral_pos (by norm_num)
      ((hφ 0).continuous.mul (hφ 0).continuous).continuousOn
      (fun _ _ ↦ mul_self_nonneg _) ⟨0, by norm_num, by simp [φ]⟩
  have hG_pos : 0 < ∫ ξ in (-1 : ℝ)..1, deriv (φ 0) ξ * deriv (φ 0) ξ :=
    intervalIntegral.integral_pos (by norm_num) (hcont_d.mul hcont_d).continuousOn
      (fun _ _ ↦ mul_self_nonneg _) ⟨1 / 2, by norm_num, by rw [hd]; norm_num⟩
  have hK_eq : (∫ ξ in (-1 : ℝ)..1, φ 0 ξ * iteratedDeriv 2 (φ 0) ξ) =
      -(∫ ξ in (-1 : ℝ)..1, deriv (φ 0) ξ * deriv (φ 0) ξ) := by
    have hc1 : IntervalIntegrable (fun ξ ↦ deriv (φ 0) ξ * deriv (φ 0) ξ) volume (-1) 1 :=
      (hcont_d.mul hcont_d).continuousOn.intervalIntegrable
    have hc2 : IntervalIntegrable (fun ξ ↦ φ 0 ξ * iteratedDeriv 2 (φ 0) ξ) volume (-1) 1 :=
      ((hφ 0).continuous.mul ((hφ 0).continuous_iteratedDeriv 2
        (by norm_num))).continuousOn.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦
      ((hφ 0).differentiable (by norm_num) ξ).hasDerivAt.mul (by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (show Differentiable ℝ (deriv (φ 0)) by
          simpa only [iteratedDeriv_one] using
            (hφ 0).differentiable_iteratedDeriv 1 (by norm_num)) ξ |>.hasDerivAt)) (hc1.add hc2)
    rw [intervalIntegral.integral_add hc1 hc2] at hftc
    simp only [φ, Pi.mul_apply] at hftc; linarith
  have hdeg_inl : (P (Sum.inl 0)).totalDegree = 1 := by
    simp only [P, beamGalerkinPoly_inl_def, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton]
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.totalDegree_monomial _ hM_pos.ne']; simp
  have hdeg_inr : (P (Sum.inr 0)).totalDegree = 3 := by
    let α₃ : Fin 1 ⊕ Fin 1 →₀ ℕ := Finsupp.single (Sum.inl (0 : Fin 1)) 3
    have hne : ∀ s : Fin 1 ⊕ Fin 1, Finsupp.single s 1 ≠ α₃ := fun s h ↦ by
      have := congrArg (· (Sum.inl (0 : Fin 1))) h
      rcases s with (k | k) <;> simp [α₃, Fin.eq_zero k] at this
    have hcoeff : (P (Sum.inr 0)).coeff α₃ ≠ 0 := by
      simp only [P, beamGalerkinPoly_inr_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton]
      rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        Finsupp.coe_add, Pi.add_apply, MvPolynomial.C_mul_X_eq_monomial,
        MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp only [hne, ite_false, zero_add, hK_eq]
      let G := ∫ s in (-1 : ℝ)..1, deriv (φ 0) s * deriv (φ 0) s
      rw [show C c₃ * (C G * X (Sum.inl (0 : Fin 1)) * X (Sum.inl 0)) * (C (-G) * X (Sum.inl 0)) =
          C (c₃ * G * (-G)) * X (Sum.inl 0) ^ 3 by simp only [map_mul]; ring,
        MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact mul_ne_zero (mul_ne_zero hc₃ hG_pos.ne') (neg_ne_zero.mpr hG_pos.ne')
    exact le_antisymm (beamGalerkinPoly_totalDegree_le _ _ _ _ _ _ _)
      (by simpa [α₃] using MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff))
  exact ⟨hφ, hbc, hdeg_inl, hdeg_inr, fun x v ↦ beamGalerkinPoly_eval c₁ c₂ c₃ α₄ hφ
    (fun _ ↦ (hφ 0).continuous.continuousOn) x v 0⟩

/-! ### Part 2. 2D Incompressible Navier–Stokes on Canonical Carriers (`d_z = 2`) -/

/-- Dimensional classical solution `(u, p)` of `\eqref{eq:N-S}`:
$\rho(\partial_t \mathbf{u} + (\mathbf{u} \cdot \nabla)\mathbf{u}) = -\nabla p +
\mu \Delta \mathbf{u}$ and $\nabla \cdot \mathbf{u} = 0$ on $I \times \Omega$. -/
def IsDimensionalNavierStokesOn (ρ μ : ℝ) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
    IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧ DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
    ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
      ρ • (deriv (fun s ↦ u (s, x)) t +
          directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x) =
        -∇ (fun y ↦ p (t, y)) x + μ • Δ (fun y ↦ u (t, y)) x

/-- Unfolding characterization of `IsDimensionalNavierStokesOn`. -/
@[grind =]
theorem isDimensionalNavierStokesOn_iff {ρ μ : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsDimensionalNavierStokesOn ρ μ I Ω u p ↔
      ∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
        IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
        DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
        ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
          ρ • (deriv (fun s ↦ u (s, x)) t +
              directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x) =
            -∇ (fun y ↦ p (t, y)) x + μ • Δ (fun y ↦ u (t, y)) x := Iff.rfl

/-- Exact equivalence between dimensional 2D Navier–Stokes `\eqref{eq:N-S}` (`ρ > 0`) and
canonical `TauCeti.PDE.IsClassicalNavierStokesOn` with viscosity `μ / ρ` and pressure `p / ρ`. -/
theorem isDimensionalNavierStokesOn_iff_isClassicalNavierStokesOn {ρ : ℝ} (hρ : 0 < ρ)
    (μ : ℝ) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsDimensionalNavierStokesOn ρ μ I Ω u p ↔
      IsClassicalNavierStokesOn (μ / ρ) 0 I Ω u (fun tx ↦ p tx / ρ) := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  rw [isDimensionalNavierStokesOn_iff, isClassicalNavierStokesOn_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ⟨fun hp ↦ by simpa [div_eq_mul_inv] using hp.mul_const ρ⁻¹,
        fun hp ↦ by simpa [div_mul_cancel₀ _ hρ0] using hp.mul_const ρ⟩
      (forall₂_congr fun x _ ↦ and_congr_right fun _ ↦ ?_)
  rw [show ∇ (fun y ↦ p (t, y) / ρ) x = ρ⁻¹ • ∇ (fun y ↦ p (t, y)) x by
      rw [show (fun y ↦ p (t, y) / ρ) = ρ⁻¹ • (fun y ↦ p (t, y)) by ext y; simp [div_eq_inv_mul],
        TauCeti.gradient_const_smul]; simp, Pi.zero_apply]
  set a := deriv (fun s ↦ u (s, x)) t +
    directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x
  have hmul : ρ • (a - (μ / ρ) • Δ (fun y ↦ u (t, y)) x + ρ⁻¹ • ∇ (fun y ↦ p (t, y)) x) =
      ρ • a - μ • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ p (t, y)) x := by
    rw [smul_add, smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hρ0, mul_inv_cancel₀ hρ0,
      one_smul]
  exact ⟨fun h ↦ (smul_eq_zero.mp (by rw [hmul, h]; abel)).resolve_left hρ0,
    fun h ↦ eq_of_sub_eq_zero (by
      have hz := hmul.symm.trans (by rw [h, smul_zero]); rw [← hz]; abel)⟩

/-- Concrete steady Couette shear solution `(t, x) ↦ (x₁, 0)` with zero pressure satisfies
`IsDimensionalNavierStokesOn` on `ℝ × ℝ²` for every `ρ > 0` and `μ ∈ ℝ`. -/
theorem isDimensionalNavierStokesOn_planarShearVelocity_id {ρ : ℝ} (hρ : 0 < ρ) (μ : ℝ) :
    IsDimensionalNavierStokesOn ρ μ Set.univ Set.univ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarShearVelocity id q.2) 0 := by
  rw [isDimensionalNavierStokesOn_iff_isClassicalNavierStokesOn hρ,
    show (fun tx : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) tx / ρ) =
      0 by ext tx; simp]
  exact isClassicalNavierStokesOn_planarShearVelocity_id (μ / ρ)

/-- Dimensionless Reynolds number $\mathrm{Re} = \rho U c / \mu$ (Section 4.3). -/
noncomputable def reynoldsNumber (ρ U c μ : ℝ) : ℝ := ρ * U * c / μ
/-- Definitional expansion of `reynoldsNumber`. -/
theorem reynoldsNumber_def (ρ U c μ : ℝ) : reynoldsNumber ρ U c μ = ρ * U * c / μ := rfl
/-- Strict positivity of `reynoldsNumber` for positive physical scales. -/
theorem reynoldsNumber_pos {ρ U c μ : ℝ} (hρ : 0 < ρ) (hU : 0 < U) (hc : 0 < c) (hμ : 0 < μ) :
    0 < reynoldsNumber ρ U c μ := div_pos (mul_pos (mul_pos hρ hU) hc) hμ
/-- Scaling invariance of `reynoldsNumber`. -/
theorem reynoldsNumber_scale_invariant (ρ U c μ : ℝ) {α β γ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) :
    reynoldsNumber (α * ρ) (β * U) (γ * c) ((α * β * γ) * μ) = reynoldsNumber ρ U c μ := by
  rw [reynoldsNumber_def, reynoldsNumber_def]; field_simp [hα, hβ, hγ]

/-- **Linear closure of classically divergence-free fields** on any open set `Ω`. -/
theorem isClassicalDivergenceFreeOn_linearComb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n_z : ℕ} {Ω : Set E} (hΩ : IsOpen Ω) (z : Fin n_z → ℝ)
    {φ : Fin n_z → E → E} (hdiv : ∀ k, IsClassicalDivergenceFreeOn Ω (φ k)) :
    IsClassicalDivergenceFreeOn Ω (fun x ↦ ∑ k : Fin n_z, z k • φ k x) := by
  refine ⟨DifferentiableOn.fun_sum fun k _ ↦ (hdiv k).differentiableOn.const_smul (z k),
    fun x hx ↦ ?_⟩
  have hdiff k := (hdiv k).differentiableOn.differentiableAt (hΩ.mem_nhds hx)
  rw [pointwiseDiv_apply, fderiv_fun_sum (fun k _ ↦ (hdiff k).fun_const_smul (z k)),
    show (∑ k : Fin n_z, fderiv ℝ (fun y ↦ z k • φ k y) x : E →L[ℝ] E) =
      ∑ k : Fin n_z, z k • fderiv ℝ (φ k) x from
      Finset.sum_congr rfl fun k _ ↦ fderiv_fun_const_smul (hdiff k) (z k),
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
      ← pointwiseDiv_apply, (hdiv k).pointwiseDiv_eq_zero hx, mul_zero]

private lemma laplacian_fun_sum {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → E → F) {x : E} (hf : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) x) :
    Δ (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, Δ (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [InnerProductSpace.laplacian_const]
  | @insert a s ha ih =>
    rw [show (fun y ↦ ∑ k ∈ insert a s, f k y) = f a + (fun y ↦ ∑ k ∈ s, f k y) by
        ext y; exact Finset.sum_insert ha,
      (hf a (Finset.mem_insert_self a s)).laplacian_add
        (ContDiffAt.sum fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      Finset.sum_insert ha, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma directionalConvection_linComb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n_z : ℕ} (z : Fin n_z → ℝ) {φ : Fin n_z → E → E} {x : E}
    (hdiff : ∀ k, DifferentiableAt ℝ (φ k) x) :
    directionalConvection (fun y ↦ ∑ k : Fin n_z, z k • φ k y)
        (fun y ↦ ∑ k : Fin n_z, z k • φ k y) x =
      ∑ k : Fin n_z, ∑ l : Fin n_z, (z k * z l) • directionalConvection (φ k) (φ l) x := by
  rw [directionalConvection_apply, fderiv_fun_sum (fun l _ ↦ (hdiff l).fun_const_smul (z l)),
    sum_apply, show (∑ l : Fin n_z,
      fderiv ℝ (fun y ↦ z l • φ l y) x (∑ k : Fin n_z, z k • φ k x)) =
      ∑ l : Fin n_z, ∑ k : Fin n_z, (z k * z l) • fderiv ℝ (φ l) x (φ k x) from
      Finset.sum_congr rfl fun l _ ↦ by
        rw [fderiv_fun_const_smul (hdiff l) (z l), smul_apply, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_smul, mul_comm],
    Finset.sum_comm]; rfl

section NSGalerkinDefs
variable {n_z : ℕ} (ρ μ : ℝ) (μ_meas : Measure (EuclideanSpace ℝ (Fin 2)))
  (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  (φ : Fin n_z → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (i : Fin n_z)

/-- Quadratic Galerkin polynomial vector field on `Fin n_z` for `\eqref{eq:N-S}` over `Ω ⊆ ℝ²`. -/
noncomputable def nsGalerkinPoly : MvPolynomial (Fin n_z) ℝ :=
  ∑ k : Fin n_z, C ((μ / ρ) * ∫ x in Ω, ⟪Δ (φ k) x, φ i x⟫_ℝ ∂μ_meas) * X k +
  ∑ k : Fin n_z, ∑ l : Fin n_z, C (-convectiveTrilinear μ_meas Ω (φ k) (φ l) (φ i)) * X k * X l

/-- Definitional formula for `nsGalerkinPoly`. -/
theorem nsGalerkinPoly_def :
    nsGalerkinPoly ρ μ μ_meas Ω φ i =
      ∑ k : Fin n_z, C ((μ / ρ) * ∫ x in Ω, ⟪Δ (φ k) x, φ i x⟫_ℝ ∂μ_meas) * X k +
      ∑ k : Fin n_z, ∑ l : Fin n_z,
        C (-convectiveTrilinear μ_meas Ω (φ k) (φ l) (φ i)) * X k * X l := rfl

/-- **Navier–Stokes polynomial degree bound (`d_z = 2`)**: every component has total degree `≤ 2`.
-/
theorem nsGalerkinPoly_totalDegree_le : (nsGalerkinPoly ρ μ μ_meas Ω φ i).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((totalDegree_sum_C_mul_X_le Finset.univ
      (fun k ↦ (μ / ρ) * ∫ x in Ω, ⟪Δ (φ k) x, φ i x⟫_ℝ ∂μ_meas) (fun k : Fin n_z ↦ k)).trans
      (by decide))
    (totalDegree_doubleSum_quad_le Finset.univ _ (fun k : Fin n_z ↦ k)))
end NSGalerkinDefs

/-- **Quadratic Galerkin semi-discretization (`d_z = 2`)**: for `ρ > 0`, open `Ω ⊆ ℝ²`, $C^2$
classically divergence-free modes `φ`, and pressure `p` with `∫_Ω ⟪∇ p, φ i⟫ = 0`, the field
`u x = ∑ k, z k • φ k x` is classically divergence-free and evaluating `nsGalerkinPoly` at `z`
matches the projected Navier–Stokes right-hand side in both kinematic and dimensional forms. -/
theorem nsGalerkinPoly_eval {n_z : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (μ : ℝ)
    (μ_meas : Measure (EuclideanSpace ℝ (Fin 2))) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {φ : Fin n_z → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ : ∀ k, ContDiffOn ℝ 2 (φ k) Ω) (hdiv : ∀ k, IsClassicalDivergenceFreeOn Ω (φ k))
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (i : Fin n_z)
    (hint_visc : ∀ k, IntegrableOn (fun x ↦ ⟪Δ (φ k) x, φ i x⟫_ℝ) Ω μ_meas)
    (hint_conv : ∀ k l, IntegrableOn
      (fun x ↦ ⟪directionalConvection (φ k) (φ l) x, φ i x⟫_ℝ) Ω μ_meas)
    (hint_pres : IntegrableOn (fun x ↦ ⟪∇ p x, φ i x⟫_ℝ) Ω μ_meas)
    (hpres : ∫ x in Ω, ⟪∇ p x, φ i x⟫_ℝ ∂μ_meas = 0) (z : Fin n_z → ℝ) :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ ∑ k : Fin n_z, z k • φ k x
    IsClassicalDivergenceFreeOn Ω u ∧
      MvPolynomial.eval z (nsGalerkinPoly ρ μ μ_meas Ω φ i) =
        ∫ x in Ω, ⟪(μ / ρ) • Δ u x - directionalConvection u u x -
          (1 / ρ) • ∇ p x, φ i x⟫_ℝ ∂μ_meas ∧
      ρ * MvPolynomial.eval z (nsGalerkinPoly ρ μ μ_meas Ω φ i) =
        ∫ x in Ω, ⟪μ • Δ u x - ρ • directionalConvection u u x -
          ∇ p x, φ i x⟫_ℝ ∂μ_meas := by
  dsimp only; let u x := ∑ k : Fin n_z, z k • φ k x
  let fv x := ∑ k : Fin n_z, ((μ / ρ) * z k) * ⟪Δ (φ k) x, φ i x⟫_ℝ
  let fc x := ∑ k : Fin n_z, ∑ l : Fin n_z,
    (z k * z l) * ⟪directionalConvection (φ k) (φ l) x, φ i x⟫_ℝ
  have hpt : Set.EqOn
      (fun x ↦ ⟪(μ / ρ) • Δ u x - directionalConvection u u x - (1 / ρ) • ∇ p x, φ i x⟫_ℝ)
      (fun x ↦ fv x - fc x - (1 / ρ) * ⟪∇ p x, φ i x⟫_ℝ) Ω := fun x hx ↦ by
    have hcd k := (hφ k x hx).contDiffAt (hΩ.mem_nhds hx)
    have hlap : Δ u x = ∑ k : Fin n_z, z k • Δ (φ k) x := by
      rw [laplacian_fun_sum Finset.univ _ fun k _ ↦ (hcd k).const_smul (z k)]
      exact Finset.sum_congr rfl fun k _ ↦ InnerProductSpace.laplacian_smul (z k) (hcd k)
    have hconv : directionalConvection u u x =
        ∑ k : Fin n_z, ∑ l : Fin n_z, (z k * z l) • directionalConvection (φ k) (φ l) x :=
      directionalConvection_linComb z fun k ↦
        (hdiv k).differentiableOn.differentiableAt (hΩ.mem_nhds hx)
    simp only [fv, fc, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hlap, hconv,
      sum_inner, Finset.mul_sum, mul_assoc]
  have hIv : IntegrableOn fv Ω μ_meas :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hint_visc k).const_mul _
  have hIc : IntegrableOn fc Ω μ_meas := integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ (hint_conv k l).const_mul _
  have heval : MvPolynomial.eval z (nsGalerkinPoly ρ μ μ_meas Ω φ i) =
      ∫ x in Ω, ⟪(μ / ρ) • Δ u x - directionalConvection u u x -
        (1 / ρ) • ∇ p x, φ i x⟫_ℝ ∂μ_meas := by
    rw [setIntegral_congr_fun hΩ.measurableSet hpt,
      integral_sub (show IntegrableOn (fun x ↦ fv x - fc x) Ω μ_meas from hIv.sub hIc)
        (hint_pres.const_mul _),
      integral_sub hIv hIc, integral_const_mul, hpres, mul_zero, sub_zero,
      integral_finsetSum Finset.univ (fun k _ ↦ (hint_visc k).const_mul _),
      integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hint_conv k l).const_mul _]
    simp_rw [integral_finsetSum Finset.univ fun l _ ↦ (hint_conv _ l).const_mul _,
      integral_const_mul]
    simp only [nsGalerkinPoly_def, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, convectiveTrilinear_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨isClassicalDivergenceFreeOn_linearComb hΩ z hdiv, heval, ?_⟩
  rw [heval, ← integral_const_mul]
  exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
    rw [← real_inner_smul_left, smul_sub, smul_sub, smul_smul, smul_smul,
      mul_div_cancel₀ _ hρ.ne', mul_one_div_cancel hρ.ne', one_smul]

/-- **Sharp 2D Navier–Stokes Galerkin witness (`n_z = 2`)** on `EuclideanSpace ℝ (Fin 2)`:
on `Ω = (-1, 1)²`, the smooth divergence-free modes `φ 0 x = (x₁ + 1, 0)` and `φ 1 x = (0, 1)`
yield nonzero `convectiveTrilinear volume Ω (φ 1) (φ 0) (φ 0)`, exact degree `2`, divergence-free
linear combinations, and exact Galerkin evaluation for every `ρ > 0`, `μ ∈ ℝ`. -/
theorem navierStokes_galerkin_nz2_witness {ρ : ℝ} (hρ : 0 < ρ) (μ : ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1}
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![planarShearVelocity (fun s ↦ s + 1), fun _ ↦ EuclideanSpace.single 1 1]
    IsOpen Ω ∧ (∀ k, ContDiffOn ℝ 2 (φ k) Ω) ∧
      (∀ k, IsClassicalDivergenceFreeOn Ω (φ k)) ∧
      convectiveTrilinear volume Ω (φ 1) (φ 0) (φ 0) ≠ 0 ∧
      (nsGalerkinPoly ρ μ volume Ω φ 0).totalDegree = 2 ∧
      (∀ z : Fin 2 → ℝ,
        let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun x ↦ ∑ k : Fin 2, z k • φ k x
        IsClassicalDivergenceFreeOn Ω u ∧
        MvPolynomial.eval z (nsGalerkinPoly ρ μ volume Ω φ 0) =
          ∫ x in Ω, ⟪(μ / ρ) • Δ u x - directionalConvection u u x, φ 0 x⟫_ℝ ∂volume) := by
  intro Ω φ
  have hΩ : IsOpen Ω :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hψ : ContDiff ℝ ∞ (fun s : ℝ ↦ s + 1) := by fun_prop
  have hφ_inf k : ContDiff ℝ ∞ (φ k) := by
    fin_cases k <;> [exact contDiff_planarShearVelocity hψ; exact contDiff_const]
  have hφ2 k : ContDiffOn ℝ 2 (φ k) Ω := ((hφ_inf k).of_le (by simp)).contDiffOn
  have hdiv k : IsClassicalDivergenceFreeOn Ω (φ k) := by
    fin_cases k <;>
      [exact isClassicalDivergenceFreeOn_planarShearVelocity hψ Ω;
       exact isClassicalDivergenceFreeOn_const Ω _]
  have hint_cont {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
      IntegrableOn g Ω volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
      nlinarith [norm_nonneg x]
  have hlap0 (x : EuclideanSpace ℝ (Fin 2)) : Δ (φ 0) x = 0 := by
    rw [show φ 0 = (fun _ ↦ EuclideanSpace.single 0 1) + planarShearVelocity id by
        ext y j; fin_cases j <;> simp [φ, planarShearVelocity_def, add_smul, add_comm],
      contDiff_const.contDiffAt.laplacian_add
        (contDiff_planarShearVelocity (n := 2) contDiff_id).contDiffAt]
    simp [InnerProductSpace.laplacian_const, laplacian_planarShearVelocity_id]
  have hlap1 (x : EuclideanSpace ℝ (Fin 2)) : Δ (φ 1) x = 0 := by
    change Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.single 1 1 :
      EuclideanSpace ℝ (Fin 2))) x = 0; simp [InnerProductSpace.laplacian_const]
  have hconv10_pos : 0 < convectiveTrilinear volume Ω (φ 1) (φ 0) (φ 0) := by
    rw [convectiveTrilinear_apply, show (fun x ↦
      ⟪directionalConvection (φ 1) (φ 0) x, φ 0 x⟫_ℝ) = fun x ↦ x 1 + 1 from funext fun x ↦ by
        change ⟪directionalConvection (fun _ ↦ EuclideanSpace.single 1 1)
          (planarShearVelocity (fun s ↦ s + 1)) x, planarShearVelocity (fun s ↦ s + 1) x⟫_ℝ = _
        rw [directionalConvection_apply,
          fderiv_planarShearVelocity (hψ.differentiable (by simp) (x 1)),
          ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply,
          planarShearVelocity_def, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp,
      setIntegral_pos_iff_support_of_nonneg_ae]
    · rw [Set.inter_eq_right.mpr fun x hx ↦ ne_of_gt (by linarith [hx.2.1])]
      exact hΩ.measure_pos volume ⟨0, by simp [Ω]⟩
    · exact ae_restrict_of_forall_mem hΩ.measurableSet fun x hx ↦ by
        change 0 ≤ x 1 + 1; linarith [hx.2.1]
    · exact hint_cont ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.add continuous_const)
  have hdeg : (nsGalerkinPoly ρ μ volume Ω φ 0).totalDegree = 2 := by
    have h00 : convectiveTrilinear volume Ω (φ 0) (φ 0) (φ 0) = 0 := by
      rw [convectiveTrilinear_apply]
      simp only [φ, Matrix.cons_val_zero,
        directionalConvection_planarShearVelocity_self (hψ.differentiable (by simp) _),
        inner_zero_left, integral_zero]
    have hcr k : convectiveTrilinear volume Ω (φ k) (φ 1) (φ 0) = 0 := by
      change ∫ x in Ω, ⟪directionalConvection (φ k)
        (fun _ ↦ EuclideanSpace.single 1 1) x, φ 0 x⟫_ℝ ∂volume = 0; simp
    rw [nsGalerkinPoly_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hlap0, hlap1, inner_zero_left, integral_zero, mul_zero, map_zero, zero_mul, add_zero,
      h00, hcr, neg_zero, zero_add]
    rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.totalDegree_monomial _ (neg_ne_zero.mpr hconv10_pos.ne')]
    simp [Finsupp.sum_add_index']
  refine ⟨hΩ, hφ2, hdiv, hconv10_pos.ne', hdeg, fun z ↦ ?_⟩
  have heval := nsGalerkinPoly_eval hρ μ volume hΩ hφ2 hdiv (p := 0) 0
    (fun k ↦ by fin_cases k <;> simp [hlap0, hlap1])
    (fun k l ↦ hint_cont ((((hφ_inf l).continuous_fderiv (by simp)).clm_apply
      (hφ_inf k).continuous).inner (hφ_inf 0).continuous))
    (by simp) (by simp) z
  exact ⟨heval.1, by simpa [gradient] using heval.2.1⟩

end Papers.arxiv_2507_00747
