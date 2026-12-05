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
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2502_15324.HolderInterval

import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Functional Equation, Contraction Analysis, and Nonhomogeneous Solvability

Formalizes the nonlocal functional equation analysis from Section 1 and Section 3 of
*Functional equation arising in behavioral sciences: solvability and collocation scheme in
Hölder spaces*:

1. **Closed-form `\alpha = 0` product solution**: `alphaZeroFactor`,
   `multipliable_alphaZeroFactor`, `alphaZeroSolution`, and the functional equation
   `alphaZeroSolution_eq` with boundary values `alphaZeroSolution_zero` and
   `alphaZeroSolution_one`.
2. **Nonlocal operator**: `nonlocalOp`, the bounded linear operator
   `(Tf)(t) = φ(t) f(φ₁(t)) + (1 - φ(t)) f(φ₂(t))` on `HolderInterval γ 0 1`, together with its
   invariant restriction `nonlocalOpVanishing` on `vanishingSubspace γ 0 1 zero_le_one` and
   self-map `nonlocalBoundaryMap` on `boundarySet γ 0 1 zero_le_one`.
3. **Invariant bounds, contraction, and fixed point**: invariance (`nonlocalOp_mem_boundarySet`,
   `nonlocalOp_mem_vanishingSubspace`), norm estimates (`norm_nonlocalOp_le_of_map_zero`,
   `norm_nonlocalOp_le_of_mem_boundarySet`, `norm_nonlocalOp_vanishing_le`,
   `opNorm_nonlocalOpVanishing_le`, `dist_nonlocalOp_le_of_mem_boundarySet`), Banach contraction
   and Picard iteration (`contractingWith_nonlocalBoundaryMap`, `nonlocalBoundaryFixedPoint`,
   `existsUnique_fixedPoint_boundarySet`).
4. **Paradise fish model**: `paradiseFishBoundaryMap`, `paradiseFish_existsUnique_of_pow_sum_lt`,
   and `paradiseFish_existsUnique_of_lt_inv_rpow`.
5. **Affine reduction and nonhomogeneous problem**: `nonlocalOp_sub_id_mem_vanishingSubspace`,
   `mem_boundarySet_fixedPoint_iff_vanishingSubspace`, `isUnit_one_sub_nonlocalOpVanishing`,
   `nonhomogeneousSolver`, `norm_nonhomogeneousSolver_le`, `existsUnique_nonhomogeneous`, and
   the concrete witness `inhabited_teo1_iv_witness`.

## Main declarations

* `Papers.arxiv_2502_15324.alphaZeroFactor`, `Papers.arxiv_2502_15324.alphaZeroSolution`,
  `Papers.arxiv_2502_15324.multipliable_alphaZeroFactor`,
  `Papers.arxiv_2502_15324.alphaZeroSolution_eq`: explicit infinite-product solution for the
  `\alpha = 0` case.
* `Papers.arxiv_2502_15324.nonlocalOp`, `Papers.arxiv_2502_15324.nonlocalOpVanishing`,
  `Papers.arxiv_2502_15324.nonlocalBoundaryMap`: the nonlocal operator and its boundary
  restrictions.
* `Papers.arxiv_2502_15324.norm_nonlocalOp_le_of_map_zero`,
  `Papers.arxiv_2502_15324.norm_nonlocalOp_le_of_mem_boundarySet`,
  `Papers.arxiv_2502_15324.norm_nonlocalOp_vanishing_le`,
  `Papers.arxiv_2502_15324.opNorm_nonlocalOpVanishing_le`,
  `Papers.arxiv_2502_15324.dist_nonlocalOp_le_of_mem_boundarySet`: anchored Hölder bounds.
* `Papers.arxiv_2502_15324.contractingWith_nonlocalBoundaryMap`,
  `Papers.arxiv_2502_15324.nonlocalBoundaryFixedPoint`,
  `Papers.arxiv_2502_15324.existsUnique_fixedPoint_boundarySet`: contraction and unique fixed
  point.
* `Papers.arxiv_2502_15324.paradiseFish_existsUnique_of_pow_sum_lt`,
  `Papers.arxiv_2502_15324.paradiseFish_existsUnique_of_lt_inv_rpow`: paradise fish corollaries.
* `Papers.arxiv_2502_15324.isUnit_one_sub_nonlocalOpVanishing`,
  `Papers.arxiv_2502_15324.nonhomogeneousSolver`,
  `Papers.arxiv_2502_15324.norm_nonhomogeneousSolver_le`,
  `Papers.arxiv_2502_15324.existsUnique_nonhomogeneous`,
  `Papers.arxiv_2502_15324.inhabited_teo1_iv_witness`: Neumann-series solvability of the
  nonhomogeneous equation and nontrivial witness.

## Source correspondence

Corresponds to Section 1 (`\eqref{ec15}`) and Section 3 (`\eqref{ec3}`,
Corollary 1, `\eqref{eqn:NonhomogeneousEq}`) of
`collocationHolder.tex`:
* Section 1 `\eqref{ec15}`: `alphaZeroFactor`, `multipliable_alphaZeroFactor`,
  `alphaZeroSolution`, `alphaZeroSolution_zero`, `alphaZeroSolution_one`,
  `alphaZeroSolution_eq`.
* Section 3 `\eqref{ec3}`: `nonlocalOp`, `nonlocalOp_def`, `nonlocalOp_apply`.
* `\label{teo1}`(i): `nonlocalOp_mem_boundarySet`, `nonlocalOp_mem_vanishingSubspace`,
  `nonlocalOpVanishing`, `nonlocalBoundaryMap`.
* `\label{teo1}`(ii): `norm_nonlocalOp_le_of_map_zero`, `norm_nonlocalOp_le_of_mem_boundarySet`.
* `\label{teo1}`(iii): `norm_nonlocalOp_vanishing_le`, `opNorm_nonlocalOpVanishing_le`,
  `dist_nonlocalOp_le_of_mem_boundarySet`.
* `\label{teo1}`(iv): `contractingWith_nonlocalBoundaryMap`, `nonlocalBoundaryFixedPoint`,
  `existsUnique_fixedPoint_boundarySet`.
* Corollary 1: `paradiseFishBoundaryMap`, `paradiseFish_existsUnique_of_pow_sum_lt`,
  `paradiseFish_existsUnique_of_lt_inv_rpow`.
* Affine reduction, `\eqref{eqn:NonhomogeneousEq}`, `\label{cor:Nohomogeneous}`:
  `nonlocalOp_sub_id_mem_vanishingSubspace`, `mem_boundarySet_fixedPoint_iff_vanishingSubspace`,
  `isUnit_one_sub_nonlocalOpVanishing`, `nonhomogeneousSolver`, `norm_nonhomogeneousSolver_le`,
  `existsUnique_nonhomogeneous`.

## Formalization Notes

* `\label{teo1}`(iv): The source text prints the part (ii) norm-bound constant
  `\|\varphi\|_\gamma (2 \|\varphi_2\|_1^\gamma + (\|\varphi_1\|_1 - \varphi_1(0))^\gamma +
    \|\varphi_1\|_1^\gamma) < 1`
  as its contraction hypothesis, which is always `\ge 1` because `\|\varphi\|_\gamma \ge 1`
  (from `\varphi(0) = 0, \varphi(1) = 1`) and `\|\varphi_1\|_1 \ge \varphi_1(1) = 1`. The proof
  invokes part (iii), whose contraction constant
  `2 \|\varphi\|_\gamma (\|\varphi_2\|_1^\gamma + (\|\varphi_1\|_1 - \varphi_1(0))^\gamma) < 1`
  is formalized here in `contractingWith_nonlocalBoundaryMap` and
  `existsUnique_fixedPoint_boundarySet`.
-/

@[expose] public section

noncomputable section
namespace Papers.arxiv_2502_15324

open Filter Topology
open scoped NNReal

/-! ### 1. Exact Product Solution for `\alpha = 0` -/

section AlphaZeroSolution

/-- The `n`-th factor `1 - β ^ n * t` in the infinite-product solution for the `\alpha = 0`
learning equation. -/
def alphaZeroFactor (β t : ℝ) (n : ℕ) : ℝ := 1 - β ^ n * t

/-- For `0 ≤ β < 1` and any `t : ℝ`, the infinite product `∏' n, (1 - β ^ n * t)` converges. -/
theorem multipliable_alphaZeroFactor {β t : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Multipliable (alphaZeroFactor β t) := by
  have hsum : Summable (fun n : ℕ ↦ -(β ^ n * t)) :=
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right t).neg
  have hmul : Multipliable fun n : ℕ ↦ 1 + -(β ^ n * t) :=
    Real.multipliable_one_add_of_summable hsum
  have heq : (fun n : ℕ ↦ 1 + -(β ^ n * t)) = alphaZeroFactor β t :=
    funext fun n ↦ by simp [alphaZeroFactor, sub_eq_add_neg]
  rwa [← heq]

/-- Explicit infinite-product solution `f(t) = 1 - ∏' n, (1 - β ^ n * t)` for the `\alpha = 0`
case of the paradise fish equation. -/
def alphaZeroSolution (β t : ℝ) : ℝ := 1 - ∏' n : ℕ, alphaZeroFactor β t n

/-- Boundary value `alphaZeroSolution β 0 = 0`. -/
@[simp] theorem alphaZeroSolution_zero (β : ℝ) : alphaZeroSolution β 0 = 0 := by
  simp [alphaZeroSolution, alphaZeroFactor]

/-- Boundary value `alphaZeroSolution β 1 = 1` for `0 ≤ β < 1`. -/
theorem alphaZeroSolution_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    alphaZeroSolution β 1 = 1 := by
  have hshift : (fun n : ℕ ↦ alphaZeroFactor β 1 (n + 1)) = alphaZeroFactor β β := by
    ext n; simp [alphaZeroFactor, pow_succ]
  have hmul : Multipliable (fun n : ℕ ↦ alphaZeroFactor β 1 (n + 1)) := by
    rw [hshift]; exact multipliable_alphaZeroFactor hβ0 hβ1
  have htprod : ∏' n : ℕ, alphaZeroFactor β 1 n =
      alphaZeroFactor β 1 0 * ∏' n : ℕ, alphaZeroFactor β 1 (n + 1) :=
    tprod_eq_zero_mul' hmul
  have h0 : alphaZeroFactor β 1 0 = 0 := by simp [alphaZeroFactor]
  rw [alphaZeroSolution, htprod, h0, zero_mul, sub_zero]

/-- Functional equation `alphaZeroSolution β t = t + (1 - t) * alphaZeroSolution β (β * t)`
for `0 ≤ β < 1` and any `t : ℝ`. -/
theorem alphaZeroSolution_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℝ) :
    alphaZeroSolution β t = t + (1 - t) * alphaZeroSolution β (β * t) := by
  have hshift : (fun n : ℕ ↦ alphaZeroFactor β t (n + 1)) = alphaZeroFactor β (β * t) := by
    ext n; simp only [alphaZeroFactor]; ring
  have hmul : Multipliable (fun n : ℕ ↦ alphaZeroFactor β t (n + 1)) := by
    rw [hshift]; exact multipliable_alphaZeroFactor hβ0 hβ1
  have htprod : ∏' n : ℕ, alphaZeroFactor β t n =
      alphaZeroFactor β t 0 * ∏' n : ℕ, alphaZeroFactor β t (n + 1) :=
    tprod_eq_zero_mul' hmul
  have h0 : alphaZeroFactor β t 0 = 1 - t := by simp [alphaZeroFactor]
  rw [alphaZeroSolution, alphaZeroSolution, htprod, h0, hshift]
  ring

end AlphaZeroSolution

/-! ### 2. The Nonlocal Operator `T` and Invariant Restrictions -/

section NonlocalOperator

private lemma norm_mul_le_two_mul {γ : ℝ≥0} (u v : HolderInterval γ 0 1) :
    ‖u * v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have ha := u.norm_mul_le_anchored zero_le_one v
  have hu0 : |u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| ≤ ‖u‖ := u.abs_apply_le_norm _
  have hus : u.supNorm ≤ ‖u‖ := u.supNorm_le_norm
  have hvs : v.supNorm ≤ ‖v‖ := v.supNorm_le_norm
  have huse : u.seminorm ≤ ‖u‖ := u.seminorm_le_norm zero_le_one
  have hvsem : ‖v‖ - |v ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| = v.seminorm := by
    rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, add_sub_cancel_left]
  have husem : ‖u‖ - |u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| = u.seminorm := by
    rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, add_sub_cancel_left]
  rw [abs_mul, hvsem, husem] at ha
  have h1 : |u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| *
      |v ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| ≤
      ‖u‖ * |v ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| :=
    mul_le_mul_of_nonneg_right hu0 (abs_nonneg _)
  have h2 : u.supNorm * v.seminorm ≤ ‖u‖ * v.seminorm :=
    mul_le_mul_of_nonneg_right hus v.seminorm_nonneg
  have h3 : v.supNorm * u.seminorm ≤ ‖v‖ * ‖u‖ :=
    mul_le_mul hvs huse u.seminorm_nonneg (norm_nonneg v)
  have hvn : |v ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| + v.seminorm = ‖v‖ :=
    (HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one v).symm
  have h12 : ‖u‖ * |v ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| + ‖u‖ * v.seminorm = ‖u‖ * ‖v‖ := by
    rw [← mul_add, hvn]
  linarith

/-- The nonlocal functional operator `(T f)(t) = φ(t) f(φ₁(t)) + (1 - φ(t)) f(φ₂(t))`
as a continuous `ℝ`-linear map on `HolderInterval γ 0 1`. -/
def nonlocalOp {γ : ℝ≥0} (φ : HolderInterval γ 0 1) (φ₁ φ₂ : HolderInterval 1 0 1)
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) :
    HolderInterval γ 0 1 →L[ℝ] HolderInterval γ 0 1 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ φ * compOp φ₁ hφ₁ f + (1 - φ) * compOp φ₂ hφ₂ f
      map_add' := fun f g ↦ by
        simp only [map_add, mul_add]
        ring
      map_smul' := fun c f ↦ by
        simp only [map_smul, Algebra.mul_smul_comm, smul_add, RingHom.id_apply] }
    (2 * ‖φ‖ * ‖compOp (γ := γ) φ₁ hφ₁‖ + 2 * ‖1 - φ‖ * ‖compOp (γ := γ) φ₂ hφ₂‖)
    fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖φ * compOp φ₁ hφ₁ f‖ ≤ 2 * ‖φ‖ * (‖compOp (γ := γ) φ₁ hφ₁‖ * ‖f‖) :=
        (norm_mul_le_two_mul φ _).trans
          (mul_le_mul_of_nonneg_left ((compOp φ₁ hφ₁).le_opNorm f) (by positivity))
      have h2 : ‖(1 - φ) * compOp φ₂ hφ₂ f‖ ≤
          2 * ‖1 - φ‖ * (‖compOp (γ := γ) φ₂ hφ₂‖ * ‖f‖) :=
        (norm_mul_le_two_mul (1 - φ) _).trans
          (mul_le_mul_of_nonneg_left ((compOp φ₂ hφ₂).le_opNorm f) (by positivity))
      calc ‖φ * compOp φ₁ hφ₁ f + (1 - φ) * compOp φ₂ hφ₂ f‖
          ≤ ‖φ * compOp φ₁ hφ₁ f‖ + ‖(1 - φ) * compOp φ₂ hφ₂ f‖ := norm_add_le _ _
        _ ≤ 2 * ‖φ‖ * (‖compOp (γ := γ) φ₁ hφ₁‖ * ‖f‖) +
              2 * ‖1 - φ‖ * (‖compOp (γ := γ) φ₂ hφ₂‖ * ‖f‖) := add_le_add h1 h2
        _ = (2 * ‖φ‖ * ‖compOp (γ := γ) φ₁ hφ₁‖ +
              2 * ‖1 - φ‖ * ‖compOp (γ := γ) φ₂ hφ₂‖) * ‖f‖ := by ring

/-- Definitional formula for `nonlocalOp`. -/
theorem nonlocalOp_def {γ : ℝ≥0} (φ : HolderInterval γ 0 1) (φ₁ φ₂ : HolderInterval 1 0 1)
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (f : HolderInterval γ 0 1) :
    nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f = φ * compOp φ₁ hφ₁ f + (1 - φ) * compOp φ₂ hφ₂ f := rfl

@[simp, grind =] theorem nonlocalOp_apply {γ : ℝ≥0} (φ : HolderInterval γ 0 1)
    (φ₁ φ₂ : HolderInterval 1 0 1) (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (f : HolderInterval γ 0 1)
    (t : Set.Icc (0 : ℝ) 1) :
    nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f t =
      φ t * f ⟨φ₁ t, hφ₁ t⟩ + (1 - φ t) * f ⟨φ₂ t, hφ₂ t⟩ := by
  rw [nonlocalOp_def]
  simp

/-- Invariance of `boundarySet γ 0 1 zero_le_one` under `nonlocalOp` when `φ ∈ boundarySet`,
`φ₁(1) = 1`, and `φ₂(0) = 0`. -/
theorem nonlocalOp_mem_boundarySet {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) {f : HolderInterval γ 0 1}
    (hf : f ∈ boundarySet γ 0 1 zero_le_one) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) :
    nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f ∈ boundarySet γ 0 1 zero_le_one := by
  rw [mem_boundarySet_iff]
  have h20 : (⟨φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, hφ₂ _⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hφ₂_zero
  have h11 : (⟨φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, hφ₁ _⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hφ₁_one
  refine ⟨?_, ?_⟩
  · rw [nonlocalOp_apply, hφ.1, zero_mul, sub_zero, one_mul, zero_add, h20, hf.1]
  · rw [nonlocalOp_apply, hφ.2, one_mul, sub_self, zero_mul, add_zero, h11, hf.2]

/-- Invariance of `vanishingSubspace γ 0 1 zero_le_one` under `nonlocalOp` when `φ(0) = 0`,
`φ(1) = 1`, `φ₁(1) = 1`, and `φ₂(0) = 0`. -/
theorem nonlocalOp_mem_vanishingSubspace {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) {f : HolderInterval γ 0 1}
    (hf : f ∈ vanishingSubspace γ 0 1 zero_le_one)
    (hφ0 : φ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hφ1 : φ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) :
    nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f ∈ vanishingSubspace γ 0 1 zero_le_one := by
  rw [mem_vanishingSubspace_iff]
  have h20 : (⟨φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, hφ₂ _⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hφ₂_zero
  have h11 : (⟨φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, hφ₁ _⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hφ₁_one
  refine ⟨?_, ?_⟩
  · rw [nonlocalOp_apply, hφ0, zero_mul, sub_zero, one_mul, zero_add, h20, hf.1]
  · rw [nonlocalOp_apply, hφ1, one_mul, sub_self, zero_mul, add_zero, h11, hf.2]

/-- Restriction of `nonlocalOp` to the closed subspace `vanishingSubspace γ 0 1 zero_le_one`. -/
def nonlocalOpVanishing {γ : ℝ≥0} (φ : HolderInterval γ 0 1) (φ₁ φ₂ : HolderInterval 1 0 1)
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) :
    vanishingSubspace γ 0 1 zero_le_one →L[ℝ] vanishingSubspace γ 0 1 zero_le_one :=
  ((nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂).comp
    (vanishingSubspace γ 0 1 zero_le_one).subtypeL).codRestrict
    (vanishingSubspace γ 0 1 zero_le_one)
    fun f ↦ nonlocalOp_mem_vanishingSubspace hφ₁ hφ₂ f.2 hφ.1 hφ.2 hφ₁_one hφ₂_zero

/-- Definitional formula for `nonlocalOpVanishing`. -/
theorem nonlocalOpVanishing_def {γ : ℝ≥0} (φ : HolderInterval γ 0 1)
    (φ₁ φ₂ : HolderInterval 1 0 1) (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) :
    nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero =
      ((nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂).comp
        (vanishingSubspace γ 0 1 zero_le_one).subtypeL).codRestrict
        (vanishingSubspace γ 0 1 zero_le_one)
        fun f ↦ nonlocalOp_mem_vanishingSubspace hφ₁ hφ₂ f.2 hφ.1 hφ.2 hφ₁_one hφ₂_zero := rfl

@[simp, grind =] theorem nonlocalOpVanishing_apply {γ : ℝ≥0} (φ : HolderInterval γ 0 1)
    (φ₁ φ₂ : HolderInterval 1 0 1) (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (f : vanishingSubspace γ 0 1 zero_le_one) :
    (nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f : HolderInterval γ 0 1) =
      nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ (f : HolderInterval γ 0 1) := rfl

/-- Self-map induced by `nonlocalOp` on the closed subset `boundarySet γ 0 1 zero_le_one`. -/
def nonlocalBoundaryMap {γ : ℝ≥0} (φ : HolderInterval γ 0 1) (φ₁ φ₂ : HolderInterval 1 0 1)
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) :
    boundarySet γ 0 1 zero_le_one → boundarySet γ 0 1 zero_le_one :=
  fun f ↦ ⟨nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f.1,
    nonlocalOp_mem_boundarySet hφ₁ hφ₂ f.2 hφ hφ₁_one hφ₂_zero⟩

@[simp, grind =] theorem nonlocalBoundaryMap_apply {γ : ℝ≥0} (φ : HolderInterval γ 0 1)
    (φ₁ φ₂ : HolderInterval 1 0 1) (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (f : boundarySet γ 0 1 zero_le_one) :
    (nonlocalBoundaryMap φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f : HolderInterval γ 0 1) =
      nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f.1 := rfl

end NonlocalOperator

/-! ### 3. Norm Estimates, Contraction, and Unique Fixed Point -/

section EstimatesAndFixedPoint

private lemma abs_comp_sub_le {γ : ℝ≥0} (f : HolderInterval γ 0 1)
    (ψ : HolderInterval 1 0 1) (hψ : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (t s : Set.Icc (0 : ℝ) 1) :
    |f ⟨ψ t, hψ t⟩ - f ⟨ψ s, hψ s⟩| ≤
      ‖f‖ * ψ.seminorm ^ (γ : ℝ) * |(t : ℝ) - s| ^ (γ : ℝ) := by
  have hf : |f ⟨ψ t, hψ t⟩ - f ⟨ψ s, hψ s⟩| ≤ f.seminorm * |ψ t - ψ s| ^ (γ : ℝ) := by
    simpa only [Real.dist_eq, Subtype.dist_eq, HolderInterval.seminorm_def] using
      f.holderWith.dist_le ⟨ψ t, hψ t⟩ ⟨ψ s, hψ s⟩
  have hpsi : |ψ t - ψ s| ≤ ψ.seminorm * |(t : ℝ) - s| := by
    simpa only [Real.dist_eq, Subtype.dist_eq, NNReal.coe_one, Real.rpow_one,
      HolderInterval.seminorm_def] using ψ.holderWith.dist_le t s
  have hpow : |ψ t - ψ s| ^ (γ : ℝ) ≤ (ψ.seminorm * |(t : ℝ) - s|) ^ (γ : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) hpsi γ.coe_nonneg
  rw [Real.mul_rpow ψ.seminorm_nonneg (abs_nonneg _)] at hpow
  have hfn : f.seminorm ≤ ‖f‖ := f.seminorm_le_norm zero_le_one
  have hpow0 : 0 ≤ ψ.seminorm ^ (γ : ℝ) * |(t : ℝ) - s| ^ (γ : ℝ) :=
    mul_nonneg (Real.rpow_nonneg ψ.seminorm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  calc |f ⟨ψ t, hψ t⟩ - f ⟨ψ s, hψ s⟩|
      ≤ f.seminorm * (ψ.seminorm ^ (γ : ℝ) * |(t : ℝ) - s| ^ (γ : ℝ)) :=
        hf.trans (mul_le_mul_of_nonneg_left hpow f.seminorm_nonneg)
    _ ≤ ‖f‖ * (ψ.seminorm ^ (γ : ℝ) * |(t : ℝ) - s| ^ (γ : ℝ)) :=
        mul_le_mul_of_nonneg_right hfn hpow0
    _ = ‖f‖ * ψ.seminorm ^ (γ : ℝ) * |(t : ℝ) - s| ^ (γ : ℝ) := by ring

private lemma seminorm_sub_left_eq {a : ℝ} (ψ : HolderInterval 1 0 1)
    (hψ0 : ψ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = a) (ha : 0 ≤ a) :
    ψ.seminorm = ‖ψ‖ - a := by
  rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, hψ0, abs_of_nonneg ha,
    add_sub_cancel_left]

private lemma seminorm_sub_left_nonneg {φ₁ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
  rw [← seminorm_sub_left_eq φ₁ rfl (hφ₁ _).1]
  exact φ₁.seminorm_nonneg

private lemma abs_nonlocalOp_sub_le {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ1 : φ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (f : HolderInterval γ 0 1) (t s : Set.Icc (0 : ℝ) 1) :
    |nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f t - nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f s| ≤
      (‖φ‖ * ‖f‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) +
        ‖φ‖ * ‖f‖ * ‖φ₂‖ ^ (γ : ℝ)) * |(t : ℝ) - s| ^ (γ : ℝ) +
        (‖φ‖ * |f ⟨φ₁ s, hφ₁ s⟩| + ‖φ‖ * |f ⟨φ₂ s, hφ₂ s⟩|) * |(t : ℝ) - s| ^ (γ : ℝ) := by
  rw [nonlocalOp_apply, nonlocalOp_apply]
  have hsplit :
      φ t * f ⟨φ₁ t, hφ₁ t⟩ + (1 - φ t) * f ⟨φ₂ t, hφ₂ t⟩ -
          (φ s * f ⟨φ₁ s, hφ₁ s⟩ + (1 - φ s) * f ⟨φ₂ s, hφ₂ s⟩) =
        φ t * (f ⟨φ₁ t, hφ₁ t⟩ - f ⟨φ₁ s, hφ₁ s⟩) +
          (1 - φ t) * (f ⟨φ₂ t, hφ₂ t⟩ - f ⟨φ₂ s, hφ₂ s⟩) +
          (φ t - φ s) * f ⟨φ₁ s, hφ₁ s⟩ - (φ t - φ s) * f ⟨φ₂ s, hφ₂ s⟩ := by ring
  have htri :
      |φ t * f ⟨φ₁ t, hφ₁ t⟩ + (1 - φ t) * f ⟨φ₂ t, hφ₂ t⟩ -
          (φ s * f ⟨φ₁ s, hφ₁ s⟩ + (1 - φ s) * f ⟨φ₂ s, hφ₂ s⟩)| ≤
        |φ t| * |f ⟨φ₁ t, hφ₁ t⟩ - f ⟨φ₁ s, hφ₁ s⟩| +
          |1 - φ t| * |f ⟨φ₂ t, hφ₂ t⟩ - f ⟨φ₂ s, hφ₂ s⟩| +
          |φ t - φ s| * |f ⟨φ₁ s, hφ₁ s⟩| +
          |φ t - φ s| * |f ⟨φ₂ s, hφ₂ s⟩| := by
    rw [hsplit]
    calc |φ t * (f ⟨φ₁ t, hφ₁ t⟩ - f ⟨φ₁ s, hφ₁ s⟩) +
            (1 - φ t) * (f ⟨φ₂ t, hφ₂ t⟩ - f ⟨φ₂ s, hφ₂ s⟩) +
            (φ t - φ s) * f ⟨φ₁ s, hφ₁ s⟩ - (φ t - φ s) * f ⟨φ₂ s, hφ₂ s⟩|
        ≤ |φ t * (f ⟨φ₁ t, hφ₁ t⟩ - f ⟨φ₁ s, hφ₁ s⟩) +
            (1 - φ t) * (f ⟨φ₂ t, hφ₂ t⟩ - f ⟨φ₂ s, hφ₂ s⟩) +
            (φ t - φ s) * f ⟨φ₁ s, hφ₁ s⟩| +
            |(φ t - φ s) * f ⟨φ₂ s, hφ₂ s⟩| := abs_sub _ _
      _ ≤ (|φ t * (f ⟨φ₁ t, hφ₁ t⟩ - f ⟨φ₁ s, hφ₁ s⟩) +
            (1 - φ t) * (f ⟨φ₂ t, hφ₂ t⟩ - f ⟨φ₂ s, hφ₂ s⟩)| +
            |(φ t - φ s) * f ⟨φ₁ s, hφ₁ s⟩|) +
            |(φ t - φ s) * f ⟨φ₂ s, hφ₂ s⟩| := by
          gcongr; exact abs_add_le _ _
      _ ≤ ((|φ t * (f ⟨φ₁ t, hφ₁ t⟩ - f ⟨φ₁ s, hφ₁ s⟩)| +
            |(1 - φ t) * (f ⟨φ₂ t, hφ₂ t⟩ - f ⟨φ₂ s, hφ₂ s⟩)|) +
            |(φ t - φ s) * f ⟨φ₁ s, hφ₁ s⟩|) +
            |(φ t - φ s) * f ⟨φ₂ s, hφ₂ s⟩| := by
          gcongr; exact abs_add_le _ _
      _ = _ := by simp only [abs_mul]
  have hφt : |φ t| ≤ ‖φ‖ := φ.abs_apply_le_norm t
  have h1φt : |1 - φ t| ≤ ‖φ‖ := by
    have hd : |φ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ - φ t| ≤
        φ.seminorm * |1 - (t : ℝ)| ^ (γ : ℝ) := by
      simpa only [Real.dist_eq, Subtype.dist_eq, HolderInterval.seminorm_def] using
        φ.holderWith.dist_le ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ t
    rw [hφ1] at hd
    have ht1 : |1 - (t : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)]; linarith [t.2.1]
    have hpow : |1 - (t : ℝ)| ^ (γ : ℝ) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) ht1 γ.coe_nonneg
    calc |1 - φ t| ≤ φ.seminorm * |1 - (t : ℝ)| ^ (γ : ℝ) := hd
      _ ≤ φ.seminorm * 1 := mul_le_mul_of_nonneg_left hpow φ.seminorm_nonneg
      _ ≤ ‖φ‖ := by rw [mul_one]; exact φ.seminorm_le_norm zero_le_one
  have hφts : |φ t - φ s| ≤ ‖φ‖ * |(t : ℝ) - s| ^ (γ : ℝ) := by
    have hd : |φ t - φ s| ≤ φ.seminorm * |(t : ℝ) - s| ^ (γ : ℝ) := by
      simpa only [Real.dist_eq, Subtype.dist_eq, HolderInterval.seminorm_def] using
        φ.holderWith.dist_le t s
    exact hd.trans (mul_le_mul_of_nonneg_right (φ.seminorm_le_norm zero_le_one)
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hc1 := abs_comp_sub_le f φ₁ hφ₁ t s
  have hc2 := abs_comp_sub_le f φ₂ hφ₂ t s
  rw [seminorm_sub_left_eq φ₁ rfl (hφ₁ _).1] at hc1
  rw [seminorm_sub_left_eq φ₂ hφ₂_zero le_rfl, sub_zero] at hc2
  have ht1 : |φ t| * |f ⟨φ₁ t, hφ₁ t⟩ - f ⟨φ₁ s, hφ₁ s⟩| ≤
      ‖φ‖ * (‖f‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) *
        |(t : ℝ) - s| ^ (γ : ℝ)) :=
    mul_le_mul hφt hc1 (abs_nonneg _) (norm_nonneg φ)
  have ht2 : |1 - φ t| * |f ⟨φ₂ t, hφ₂ t⟩ - f ⟨φ₂ s, hφ₂ s⟩| ≤
      ‖φ‖ * (‖f‖ * ‖φ₂‖ ^ (γ : ℝ) * |(t : ℝ) - s| ^ (γ : ℝ)) :=
    mul_le_mul h1φt hc2 (abs_nonneg _) (norm_nonneg φ)
  have ht3 : |φ t - φ s| * |f ⟨φ₁ s, hφ₁ s⟩| ≤
      ‖φ‖ * |(t : ℝ) - s| ^ (γ : ℝ) * |f ⟨φ₁ s, hφ₁ s⟩| :=
    mul_le_mul_of_nonneg_right hφts (abs_nonneg _)
  have ht4 : |φ t - φ s| * |f ⟨φ₂ s, hφ₂ s⟩| ≤
      ‖φ‖ * |(t : ℝ) - s| ^ (γ : ℝ) * |f ⟨φ₂ s, hφ₂ s⟩| :=
    mul_le_mul_of_nonneg_right hφts (abs_nonneg _)
  linarith

private lemma seminorm_le_of_abs_sub_le {γ : ℝ≥0} (g : HolderInterval γ 0 1) {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ t s : Set.Icc (0 : ℝ) 1, |g t - g s| ≤ C * |(t : ℝ) - s| ^ (γ : ℝ)) :
    g.seminorm ≤ C := by
  have hw : HolderWith (Real.toNNReal C) γ (g : Set.Icc (0 : ℝ) 1 → ℝ) := by
    intro t s
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Subtype.dist_eq, Real.coe_toNNReal C hC]
    exact hg t s
  have hle : (g.seminorm : ℝ) ≤ (Real.toNNReal C : ℝ) := by
    rw [HolderInterval.seminorm_def]
    exact_mod_cast hw.nnholderNorm_le
  simpa only [Real.coe_toNNReal C hC] using hle

/-- Anchored Hölder norm estimate for `nonlocalOp` acting on any function `f` satisfying
`f(0) = 0`. -/
theorem norm_nonlocalOp_le_of_map_zero {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    {f : HolderInterval γ 0 1} (hf0 : f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) :
    ‖nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f‖ ≤
      ‖φ‖ * (2 * ‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) +
        ‖φ₁‖ ^ (γ : ℝ)) * ‖f‖ := by
  set C : ℝ := ‖φ‖ * (2 * ‖φ₂‖ ^ (γ : ℝ) +
    (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) + ‖φ₁‖ ^ (γ : ℝ)) * ‖f‖
  have hC0 : 0 ≤ C := by
    have h1 := seminorm_sub_left_nonneg hφ₁
    positivity
  have hsem : (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f).seminorm ≤ C := by
    refine seminorm_le_of_abs_sub_le _ hC0 fun t s ↦ ?_
    have hsub := abs_nonlocalOp_sub_le hφ₁ hφ₂ hφ.2 hφ₂_zero f t s
    have hfs1 : |f ⟨φ₁ s, hφ₁ s⟩| ≤ ‖f‖ * ‖φ₁‖ ^ (γ : ℝ) := by
      simpa only [compOp_apply] using abs_compOp_le_of_map_zero φ₁ hφ₁ f hf0 s
    have hfs2 : |f ⟨φ₂ s, hφ₂ s⟩| ≤ ‖f‖ * ‖φ₂‖ ^ (γ : ℝ) := by
      simpa only [compOp_apply] using abs_compOp_le_of_map_zero φ₂ hφ₂ f hf0 s
    have hbd : ‖φ‖ * |f ⟨φ₁ s, hφ₁ s⟩| + ‖φ‖ * |f ⟨φ₂ s, hφ₂ s⟩| ≤
        ‖φ‖ * (‖f‖ * ‖φ₁‖ ^ (γ : ℝ)) + ‖φ‖ * (‖f‖ * ‖φ₂‖ ^ (γ : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hfs1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hfs2 (norm_nonneg _))
    calc |nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f t - nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f s|
        ≤ (‖φ‖ * ‖f‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) +
            ‖φ‖ * ‖f‖ * ‖φ₂‖ ^ (γ : ℝ)) * |(t : ℝ) - s| ^ (γ : ℝ) +
            (‖φ‖ * |f ⟨φ₁ s, hφ₁ s⟩| + ‖φ‖ * |f ⟨φ₂ s, hφ₂ s⟩|) * |(t : ℝ) - s| ^ (γ : ℝ) := hsub
      _ ≤ (‖φ‖ * ‖f‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) +
            ‖φ‖ * ‖f‖ * ‖φ₂‖ ^ (γ : ℝ)) * |(t : ℝ) - s| ^ (γ : ℝ) +
            (‖φ‖ * (‖f‖ * ‖φ₁‖ ^ (γ : ℝ)) + ‖φ‖ * (‖f‖ * ‖φ₂‖ ^ (γ : ℝ))) *
              |(t : ℝ) - s| ^ (γ : ℝ) := by gcongr
      _ = C * |(t : ℝ) - s| ^ (γ : ℝ) := by dsimp only [C]; ring
  have h0 : nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    have h20 : (⟨φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, hφ₂ _⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hφ₂_zero
    rw [nonlocalOp_apply, hφ.1, zero_mul, sub_zero, one_mul, zero_add, h20, hf0]
  rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, h0, abs_zero, zero_add]
  exact hsem

/-- Anchored Hölder norm estimate for `nonlocalOp` acting on `f ∈ boundarySet γ 0 1 zero_le_one`. -/
theorem norm_nonlocalOp_le_of_mem_boundarySet {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    {f : HolderInterval γ 0 1} (hf : f ∈ boundarySet γ 0 1 zero_le_one) :
    ‖nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f‖ ≤
      ‖φ‖ * (2 * ‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) +
        ‖φ₁‖ ^ (γ : ℝ)) * ‖f‖ :=
  norm_nonlocalOp_le_of_map_zero hφ₁ hφ₂ hφ hφ₂_zero hf.1

/-- Anchored Hölder norm estimate on `vanishingSubspace γ 0 1 zero_le_one`:
`‖T h‖ ≤ 2 * ‖φ‖ * (‖φ₂‖ ^ γ + (‖φ₁‖ - φ₁(0)) ^ γ) * ‖h‖`. -/
theorem norm_nonlocalOp_vanishing_le {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    {h : HolderInterval γ 0 1} (hh : h ∈ vanishingSubspace γ 0 1 zero_le_one) :
    ‖nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ h‖ ≤
      2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) * ‖h‖ := by
  set C : ℝ := 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
    (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) * ‖h‖
  have hC0 : 0 ≤ C := by
    have h1 := seminorm_sub_left_nonneg hφ₁
    positivity
  have hsem : (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ h).seminorm ≤ C := by
    refine seminorm_le_of_abs_sub_le _ hC0 fun t s ↦ ?_
    have hsub := abs_nonlocalOp_sub_le hφ₁ hφ₂ hφ.2 hφ₂_zero h t s
    have hhs1 : |h ⟨φ₁ s, hφ₁ s⟩| ≤
        ‖h‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) := by
      have hc := abs_comp_sub_le h φ₁ hφ₁ s ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
      have h11 : (⟨φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, hφ₁ _⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hφ₁_one
      rw [h11, hh.2, sub_zero, seminorm_sub_left_eq φ₁ rfl (hφ₁ _).1] at hc
      have hs1 : |(s : ℝ) - 1| ≤ 1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr s.2.2)]; linarith [s.2.1]
      have hpow : |(s : ℝ) - 1| ^ (γ : ℝ) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) hs1 γ.coe_nonneg
      have hnonneg : 0 ≤ ‖h‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (seminorm_sub_left_nonneg hφ₁) _)
      exact hc.trans ((mul_le_mul_of_nonneg_left hpow hnonneg).trans_eq (mul_one _))
    have hhs2 : |h ⟨φ₂ s, hφ₂ s⟩| ≤ ‖h‖ * ‖φ₂‖ ^ (γ : ℝ) := by
      simpa only [compOp_apply] using abs_compOp_le_of_map_zero φ₂ hφ₂ h hh.1 s
    have hbd : ‖φ‖ * |h ⟨φ₁ s, hφ₁ s⟩| + ‖φ‖ * |h ⟨φ₂ s, hφ₂ s⟩| ≤
        ‖φ‖ * (‖h‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) +
          ‖φ‖ * (‖h‖ * ‖φ₂‖ ^ (γ : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hhs1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hhs2 (norm_nonneg _))
    calc |nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ h t - nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ h s|
        ≤ (‖φ‖ * ‖h‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) +
            ‖φ‖ * ‖h‖ * ‖φ₂‖ ^ (γ : ℝ)) * |(t : ℝ) - s| ^ (γ : ℝ) +
            (‖φ‖ * |h ⟨φ₁ s, hφ₁ s⟩| + ‖φ‖ * |h ⟨φ₂ s, hφ₂ s⟩|) * |(t : ℝ) - s| ^ (γ : ℝ) := hsub
      _ ≤ (‖φ‖ * ‖h‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) +
            ‖φ‖ * ‖h‖ * ‖φ₂‖ ^ (γ : ℝ)) * |(t : ℝ) - s| ^ (γ : ℝ) +
            (‖φ‖ * (‖h‖ * (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) +
              ‖φ‖ * (‖h‖ * ‖φ₂‖ ^ (γ : ℝ))) * |(t : ℝ) - s| ^ (γ : ℝ) := by gcongr
      _ = C * |(t : ℝ) - s| ^ (γ : ℝ) := by dsimp only [C]; ring
  have h0 : nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    have h20 : (⟨φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, hφ₂ _⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hφ₂_zero
    rw [nonlocalOp_apply, hφ.1, zero_mul, sub_zero, one_mul, zero_add, h20, hh.1]
  rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, h0, abs_zero, zero_add]
  exact hsem

/-- Operator norm bound for `nonlocalOpVanishing` on `vanishingSubspace γ 0 1 zero_le_one`. -/
theorem opNorm_nonlocalOpVanishing_le {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) :
    ‖nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero‖ ≤
      2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun h ↦ ?_
  · have h1 := seminorm_sub_left_nonneg hφ₁
    positivity
  · change ‖(nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero h :
        HolderInterval γ 0 1)‖ ≤
      2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) *
        ‖(h : HolderInterval γ 0 1)‖
    rw [nonlocalOpVanishing_apply]
    exact norm_nonlocalOp_vanishing_le hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero h.2

/-- Lipschitz bound for `nonlocalOp` on `boundarySet γ 0 1 zero_le_one`. -/
theorem dist_nonlocalOp_le_of_mem_boundarySet {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    {f g : HolderInterval γ 0 1}
    (hf : f ∈ boundarySet γ 0 1 zero_le_one) (hg : g ∈ boundarySet γ 0 1 zero_le_one) :
    dist (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f) (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ g) ≤
      2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) * dist f g := by
  have hfg : f - g ∈ vanishingSubspace γ 0 1 zero_le_one := by
    rw [mem_vanishingSubspace_iff]
    exact ⟨by rw [HolderInterval.sub_apply, hf.1, hg.1, sub_self],
      by rw [HolderInterval.sub_apply, hf.2, hg.2, sub_self]⟩
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_nonlocalOp_vanishing_le hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hfg

/-- Under the sharp contraction condition
`2 * ‖φ‖ * (‖φ₂‖ ^ γ + (‖φ₁‖ - φ₁(0)) ^ γ) < 1`, the self-map `nonlocalBoundaryMap` on
`boundarySet γ 0 1 zero_le_one` is a contraction. (The source prints the larger norm-bound
constant from the unvanishing bound, which is always `≥ 1`; the contraction argument uses
the Lipschitz constant on `boundarySet` instead.) -/
theorem contractingWith_nonlocalBoundaryMap {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1) :
    ContractingWith
      (Real.toNNReal (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))
      (nonlocalBoundaryMap φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero) := by
  set C : ℝ := 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
    (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))
  have hC0 : 0 ≤ C := by
    have h1 := seminorm_sub_left_nonneg hφ₁
    positivity
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal C hC0, NNReal.coe_one]
    exact hcontr
  · rw [Subtype.dist_eq, nonlocalBoundaryMap_apply, nonlocalBoundaryMap_apply,
      Real.coe_toNNReal C hC0, Subtype.dist_eq]
    exact dist_nonlocalOp_le_of_mem_boundarySet hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f.2 g.2

/-- The unique fixed point of `nonlocalBoundaryMap` in `boundarySet γ 0 1 zero_le_one` under the
contraction hypothesis `2 * ‖φ‖ * (‖φ₂‖ ^ γ + (‖φ₁‖ - φ₁(0)) ^ γ) < 1`. -/
def nonlocalBoundaryFixedPoint {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1) :
    boundarySet γ 0 1 zero_le_one :=
  have _hne : Nonempty (boundarySet γ 0 1 zero_le_one) := ⟨⟨φ, hφ⟩⟩
  (contractingWith_nonlocalBoundaryMap hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr).fixedPoint _

/-- `nonlocalBoundaryFixedPoint` is a fixed point of `nonlocalBoundaryMap`. -/
theorem nonlocalBoundaryFixedPoint_isFixedPt {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1) :
    nonlocalBoundaryMap φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (nonlocalBoundaryFixedPoint hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr) =
      nonlocalBoundaryFixedPoint hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr := by
  have _hne : Nonempty (boundarySet γ 0 1 zero_le_one) := ⟨⟨φ, hφ⟩⟩
  exact (contractingWith_nonlocalBoundaryMap
    hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr).fixedPoint_isFixedPt

/-- Any fixed point of `nonlocalBoundaryMap` equals `nonlocalBoundaryFixedPoint`. -/
theorem nonlocalBoundaryFixedPoint_unique {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1)
    {g : boundarySet γ 0 1 zero_le_one}
    (hg : nonlocalBoundaryMap φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero g = g) :
    g = nonlocalBoundaryFixedPoint hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr := by
  have _hne : Nonempty (boundarySet γ 0 1 zero_le_one) := ⟨⟨φ, hφ⟩⟩
  exact (contractingWith_nonlocalBoundaryMap
    hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr).fixedPoint_unique hg

/-- Picard iterates of `nonlocalBoundaryMap` starting at any `f₀ ∈ boundarySet γ 0 1 zero_le_one`
converge to `nonlocalBoundaryFixedPoint`. -/
theorem tendsto_iterate_nonlocalBoundaryFixedPoint {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1)
    (f₀ : boundarySet γ 0 1 zero_le_one) :
    Tendsto (fun n : ℕ ↦
      (nonlocalBoundaryMap φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero)^[n] f₀)
      atTop (𝓝 (nonlocalBoundaryFixedPoint hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr)) := by
  have _hne : Nonempty (boundarySet γ 0 1 zero_le_one) := ⟨⟨φ, hφ⟩⟩
  exact (contractingWith_nonlocalBoundaryMap
    hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr).tendsto_iterate_fixedPoint f₀

/-- Existence and uniqueness of a fixed point of `nonlocalBoundaryMap` in
`boundarySet γ 0 1 zero_le_one` together with convergence of Picard iterates under the sharp
contraction hypothesis `2 * ‖φ‖ * (‖φ₂‖ ^ γ + (‖φ₁‖ - φ₁(0)) ^ γ) < 1`. (The source prints
the larger unvanishing norm-bound constant, which is always `≥ 1`, while its proof invokes the
sharp Lipschitz contraction constant used here.) -/
theorem existsUnique_fixedPoint_boundarySet {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1) :
    ∃! fstar : boundarySet γ 0 1 zero_le_one,
      nonlocalBoundaryMap φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero fstar = fstar ∧
      ∀ f₀ : boundarySet γ 0 1 zero_le_one,
        Tendsto (fun n : ℕ ↦
          (nonlocalBoundaryMap φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero)^[n] f₀)
          atTop (𝓝 fstar) :=
  ⟨nonlocalBoundaryFixedPoint hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr,
    ⟨nonlocalBoundaryFixedPoint_isFixedPt hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr,
      tendsto_iterate_nonlocalBoundaryFixedPoint hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr⟩,
    fun _ hg ↦ nonlocalBoundaryFixedPoint_unique hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr hg.1⟩

end EstimatesAndFixedPoint

/-! ### 4. Paradise Fish Functional Equation -/

section ParadiseFish

/-- Nonlocal boundary self-map for the paradise fish functional equation
`f(t) = t * f(α * t + 1 - α) + (1 - t) * f(β * t)` on `boundarySet γ 0 1 zero_le_one`. -/
def paradiseFishBoundaryMap {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {α β : ℝ}
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    boundarySet γ 0 1 zero_le_one → boundarySet γ 0 1 zero_le_one :=
  nonlocalBoundaryMap (idInterval γ hγ0 hγ1) (affineInterval α (1 - α)) (affineInterval β 0)
    (affineInterval_right_mem_Icc hα0 (hαβ.trans hβ1))
    (affineInterval_left_mem_Icc (hα0.trans hαβ) hβ1)
    (idInterval_mem_boundarySet γ hγ0 hγ1)
    (by simp [affineInterval_apply])
    (by simp [affineInterval_apply])

@[simp, grind =] theorem paradiseFishBoundaryMap_apply {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (f : boundarySet γ 0 1 zero_le_one) (t : Set.Icc (0 : ℝ) 1) :
    (paradiseFishBoundaryMap hγ0 hγ1 hα0 hαβ hβ1 f : HolderInterval γ 0 1) t =
      (t : ℝ) * f.1 ⟨α * t + (1 - α),
          by simpa only [affineInterval_apply] using
            affineInterval_right_mem_Icc hα0 (hαβ.trans hβ1) t⟩ +
        (1 - (t : ℝ)) * f.1 ⟨β * t,
          by simpa only [affineInterval_apply, add_zero] using
            affineInterval_left_mem_Icc (hα0.trans hαβ) hβ1 t⟩ := by
  simp [paradiseFishBoundaryMap]

/-- Under `0 < γ ≤ 1`, `0 < α ≤ β ≤ 1`, and `α ^ γ + β ^ γ < 1 / 2`, the paradise fish
functional equation has a unique solution `fstar` in `boundarySet γ 0 1 zero_le_one`, and
Picard iteration from any `f₀ ∈ boundarySet γ 0 1 zero_le_one` converges to `fstar`. -/
theorem paradiseFish_existsUnique_of_pow_sum_lt {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hsum : α ^ (γ : ℝ) + β ^ (γ : ℝ) < 1 / 2) :
    ∃! fstar : boundarySet γ 0 1 zero_le_one,
      (∀ t : Set.Icc (0 : ℝ) 1,
        fstar.1 t =
          (t : ℝ) * fstar.1 ⟨α * t + (1 - α), by
              simpa only [affineInterval_apply] using
                affineInterval_right_mem_Icc hα0.le (hαβ.trans hβ1) t⟩ +
            (1 - (t : ℝ)) * fstar.1 ⟨β * t, by
              simpa only [affineInterval_apply, add_zero] using
                affineInterval_left_mem_Icc (hα0.le.trans hαβ) hβ1 t⟩) ∧
      ∀ f₀ : boundarySet γ 0 1 zero_le_one,
        Tendsto (fun n : ℕ ↦
          (paradiseFishBoundaryMap hγ0 hγ1 hα0.le hαβ hβ1)^[n] f₀)
          atTop (𝓝 fstar) := by
  have hφ₁ : ∀ t, affineInterval α (1 - α) t ∈ Set.Icc (0 : ℝ) 1 :=
    affineInterval_right_mem_Icc hα0.le (hαβ.trans hβ1)
  have hφ₂ : ∀ t, affineInterval β 0 t ∈ Set.Icc (0 : ℝ) 1 :=
    affineInterval_left_mem_Icc (hα0.le.trans hαβ) hβ1
  have hφ₁_one : affineInterval α (1 - α)
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1 := by
    simp [affineInterval_apply]
  have hφ₂_zero : affineInterval β 0
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    simp [affineInterval_apply]
  have hcontr : 2 * ‖idInterval γ hγ0 hγ1‖ *
      (‖affineInterval β 0‖ ^ (γ : ℝ) +
        (‖affineInterval α (1 - α)‖ -
          affineInterval α (1 - α) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1 := by
    rw [norm_idInterval, norm_affineInterval_left (hα0.le.trans hαβ),
      norm_affineInterval_right hα0.le (hαβ.trans hβ1), affineInterval_apply]
    have h0 : (1 : ℝ) - (α * ((⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) : ℝ) +
        (1 - α)) = α := by simp
    rw [h0]
    linarith
  obtain ⟨fstar, ⟨hfstar, htend⟩, huniq⟩ := existsUnique_fixedPoint_boundarySet
    hφ₁ hφ₂ (idInterval_mem_boundarySet γ hγ0 hγ1) hφ₁_one hφ₂_zero hcontr
  have hfixed_iff : ∀ g : boundarySet γ 0 1 zero_le_one,
      nonlocalBoundaryMap (idInterval γ hγ0 hγ1) (affineInterval α (1 - α))
        (affineInterval β 0) hφ₁ hφ₂ (idInterval_mem_boundarySet γ hγ0 hγ1)
        hφ₁_one hφ₂_zero g = g ↔
        ∀ t : Set.Icc (0 : ℝ) 1,
          g.1 t = (t : ℝ) * g.1 ⟨α * t + (1 - α), by
              simpa only [affineInterval_apply] using hφ₁ t⟩ +
            (1 - (t : ℝ)) * g.1 ⟨β * t, by
              simpa only [affineInterval_apply, add_zero] using hφ₂ t⟩ := by
    intro g
    constructor
    · intro hg t
      have hpt := DFunLike.congr_fun (congrArg Subtype.val hg) t
      simpa [affineInterval_apply] using hpt.symm
    · intro hg
      refine Subtype.ext (HolderInterval.ext fun t ↦ ?_)
      simpa [affineInterval_apply] using (hg t).symm
  refine ⟨fstar, ⟨(hfixed_iff fstar).mp hfstar, htend⟩, fun g hg ↦ ?_⟩
  exact huniq g ⟨(hfixed_iff g).mpr hg.1, hg.2⟩

/-- Under `0 < γ ≤ 1`, `0 < α ≤ β ≤ 1`, and `β < 4 ^ (-1 / γ)`, the paradise fish functional
equation has a unique solution `fstar` in `boundarySet γ 0 1 zero_le_one`, and Picard
iteration from any `f₀ ∈ boundarySet γ 0 1 zero_le_one` converges to `fstar`. -/
theorem paradiseFish_existsUnique_of_lt_inv_rpow {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hβ_lt : β < (4 : ℝ) ^ (-1 / (γ : ℝ))) :
    ∃! fstar : boundarySet γ 0 1 zero_le_one,
      (∀ t : Set.Icc (0 : ℝ) 1,
        fstar.1 t =
          (t : ℝ) * fstar.1 ⟨α * t + (1 - α), by
              simpa only [affineInterval_apply] using
                affineInterval_right_mem_Icc hα0.le (hαβ.trans hβ1) t⟩ +
            (1 - (t : ℝ)) * fstar.1 ⟨β * t, by
              simpa only [affineInterval_apply, add_zero] using
                affineInterval_left_mem_Icc (hα0.le.trans hαβ) hβ1 t⟩) ∧
      ∀ f₀ : boundarySet γ 0 1 zero_le_one,
        Tendsto (fun n : ℕ ↦
          (paradiseFishBoundaryMap hγ0 hγ1 hα0.le hαβ hβ1)^[n] f₀)
          atTop (𝓝 fstar) := by
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ0
  have hα_pow : α ^ (γ : ℝ) ≤ β ^ (γ : ℝ) := Real.rpow_le_rpow hα0.le hαβ γ.coe_nonneg
  have hβ_pow : β ^ (γ : ℝ) < ((4 : ℝ) ^ (-1 / (γ : ℝ))) ^ (γ : ℝ) :=
    Real.rpow_lt_rpow (hα0.le.trans hαβ) hβ_lt hγpos
  have hfour : ((4 : ℝ) ^ (-1 / (γ : ℝ))) ^ (γ : ℝ) = 1 / 4 := by
    rw [← Real.rpow_mul (by norm_num),
      show (-1 / (γ : ℝ)) * (γ : ℝ) = -1 by field_simp, Real.rpow_neg_one]
    norm_num
  exact paradiseFish_existsUnique_of_pow_sum_lt hγ0 hγ1 hα0 hαβ hβ1 (by linarith)

end ParadiseFish

/-! ### 5. Affine Reduction and Nonhomogeneous Problem -/

section Nonhomogeneous

/-- For `0 < γ ≤ 1`, `φ ∈ boundarySet γ 0 1 zero_le_one`, `φ₁(1) = 1`, and `φ₂(0) = 0`, the
residual `T(id) - id` lies in `vanishingSubspace γ 0 1 zero_le_one`. -/
theorem nonlocalOp_sub_id_mem_vanishingSubspace {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) :
    nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ (idInterval γ hγ0 hγ1) - idInterval γ hγ0 hγ1 ∈
      vanishingSubspace γ 0 1 zero_le_one := by
  have hid := idInterval_mem_boundarySet γ hγ0 hγ1
  have hTid := nonlocalOp_mem_boundarySet hφ₁ hφ₂ hid hφ hφ₁_one hφ₂_zero
  rw [mem_vanishingSubspace_iff]
  exact ⟨by rw [HolderInterval.sub_apply, hTid.1, hid.1, sub_self],
    by rw [HolderInterval.sub_apply, hTid.2, hid.2, sub_self]⟩

/-- Affine shift equivalence between boundary-value fixed points
`f ∈ boundarySet γ 0 1 zero_le_one` of `nonlocalOp` and homogeneous-boundary solutions
`g = f - id ∈ vanishingSubspace γ 0 1 zero_le_one` of `g = T g + (T id - id)`. -/
theorem mem_boundarySet_fixedPoint_iff_vanishingSubspace {γ : ℝ≥0} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (φ : HolderInterval γ 0 1) (φ₁ φ₂ : HolderInterval 1 0 1)
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (f : HolderInterval γ 0 1) :
    (f ∈ boundarySet γ 0 1 zero_le_one ∧ nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f = f) ↔
      (f - idInterval γ hγ0 hγ1 ∈ vanishingSubspace γ 0 1 zero_le_one ∧
        f - idInterval γ hγ0 hγ1 =
          nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ (f - idInterval γ hγ0 hγ1) +
            (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ (idInterval γ hγ0 hγ1) -
              idInterval γ hγ0 hγ1)) := by
  have hid := idInterval_mem_boundarySet γ hγ0 hγ1
  rw [mem_boundarySet_iff, mem_vanishingSubspace_iff, map_sub]
  constructor
  · rintro ⟨⟨hf0, hf1⟩, hTf⟩
    refine ⟨⟨by rw [HolderInterval.sub_apply, hf0, hid.1, sub_self],
      by rw [HolderInterval.sub_apply, hf1, hid.2, sub_self]⟩, ?_⟩
    rw [hTf]; ring
  · rintro ⟨⟨hg0, hg1⟩, hTg⟩
    have hf0 : f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
      rw [HolderInterval.sub_apply, hid.1, sub_zero] at hg0
      exact hg0
    have hf1 : f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1 := by
      rw [HolderInterval.sub_apply, hid.2, sub_eq_zero] at hg1
      exact hg1
    refine ⟨⟨hf0, hf1⟩, ?_⟩
    have heq : nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ f - idInterval γ hγ0 hγ1 =
        f - idInterval γ hγ0 hγ1 := by
      linear_combination -hTg
    exact sub_left_inj.mp heq

/-- Under the contraction hypothesis, `I - T` on `vanishingSubspace γ 0 1 zero_le_one` is
invertible via the Neumann geometric series (`Units.oneSub`). -/
theorem isUnit_one_sub_nonlocalOpVanishing {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1) :
    IsUnit (ContinuousLinearMap.id ℝ (vanishingSubspace γ 0 1 zero_le_one) -
      nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero) := by
  have hnorm : ‖nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero‖ < 1 :=
    (opNorm_nonlocalOpVanishing_le hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero).trans_lt hcontr
  exact ⟨Units.oneSub (nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero) hnorm, rfl⟩

/-- Continuous linear inverse `(I - T)⁻¹` on `vanishingSubspace γ 0 1 zero_le_one` solving
`f = T f + k`. -/
def nonhomogeneousSolver {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1) :
    vanishingSubspace γ 0 1 zero_le_one →L[ℝ] vanishingSubspace γ 0 1 zero_le_one :=
  (Units.oneSub (nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero)
    ((opNorm_nonlocalOpVanishing_le hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero).trans_lt hcontr)).inv

/-- Operator norm bound `‖(I - T)⁻¹‖ ≤ (1 - C_T)⁻¹` for `nonhomogeneousSolver`. -/
theorem norm_nonhomogeneousSolver_le {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1) :
    ‖nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr‖ ≤
      (1 - 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)))⁻¹ := by
  set T₀ := nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
  set C : ℝ := 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
    (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))
  have hop : ‖T₀‖ ≤ C := opNorm_nonlocalOpVanishing_le hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
  have hnorm : ‖T₀‖ < 1 := hop.trans_lt hcontr
  have hgeom := tsum_geometric_le_of_norm_lt_one T₀ hnorm
  have hid : ‖(1 : vanishingSubspace γ 0 1 zero_le_one →L[ℝ]
      vanishingSubspace γ 0 1 zero_le_one)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hinv : (1 - ‖T₀‖)⁻¹ ≤ (1 - C)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr hcontr) (sub_le_sub_left hop 1)
  have hsol : nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr =
      ∑' n : ℕ, T₀ ^ n := rfl
  rw [hsol]
  linarith

/-- Equivalence between the nonhomogeneous equation `f = T f + k` and `f = (I - T)⁻¹ k` on
`vanishingSubspace γ 0 1 zero_le_one`. -/
theorem eq_nonlocalOpVanishing_add_iff {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1)
    (f k : vanishingSubspace γ 0 1 zero_le_one) :
    f = nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f + k ↔
      f = nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k := by
  set T₀ := nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
  set u := Units.oneSub T₀
    ((opNorm_nonlocalOpVanishing_le hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero).trans_lt hcontr)
  have hsol : nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr = u.inv := rfl
  rw [hsol]
  constructor
  · intro hf
    have huf : u.val f = k := by
      change (1 - T₀) f = k
      rw [sub_apply, one_apply_eq_self]
      exact sub_eq_iff_eq_add'.mpr hf
    have hin : (u.inv * u.val) f = u.inv k := by
      rw [mul_apply_eq_comp, huf]
    rw [u.inv_val, one_apply_eq_self] at hin
    exact hin
  · rintro rfl
    have huf : u.val (u.inv k) = k := by
      rw [← mul_apply_eq_comp, u.val_inv, one_apply_eq_self]
    change (1 - T₀) (u.inv k) = k at huf
    rw [sub_apply, one_apply_eq_self] at huf
    exact eq_add_of_sub_eq' huf

/-- Unique solvability of the nonhomogeneous equation `f = T f + k` in
`vanishingSubspace γ 0 1 zero_le_one` via `nonhomogeneousSolver`. -/
theorem existsUnique_nonhomogeneous {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1)
    (k : vanishingSubspace γ 0 1 zero_le_one) :
    ∃! f : vanishingSubspace γ 0 1 zero_le_one,
      f = nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f + k ∧
      f = nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k := by
  refine ⟨nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k, ⟨?_, rfl⟩,
    fun g hg ↦ hg.2⟩
  exact (eq_nonlocalOpVanishing_add_iff hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr _ k).mpr rfl

end Nonhomogeneous

/-! ### 6. Concrete Nontrivial Witness -/

section Witness

/-- Concrete nontrivial witness inhabiting both the contraction fixed-point theorem and
nonhomogeneous solvability on `γ = 1/2` with `φ(t) = t`, `φ₁(t) = (1/25) t + 24/25`, and
`φ₂(t) = (1/25) t` (contraction constant `4 / 5 < 1`). -/
theorem inhabited_teo1_iv_witness :
    let γ : ℝ≥0 := 1 / 2
    let hγ0 : 0 < γ := by norm_num
    let hγ1 : γ ≤ 1 := by norm_num
    let φ : HolderInterval γ 0 1 := idInterval γ hγ0 hγ1
    let φ₁ : HolderInterval 1 0 1 := affineInterval (1 / 25) (24 / 25)
    let φ₂ : HolderInterval 1 0 1 := affineInterval (1 / 25) 0
    have hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1 := by
      have h24 : (24 / 25 : ℝ) = 1 - 1 / 25 := by norm_num
      simpa only [φ₁, h24] using
        affineInterval_right_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 25)
          (by norm_num : (1 / 25 : ℝ) ≤ 1)
    have hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1 :=
      affineInterval_left_mem_Icc (by norm_num) (by norm_num)
    have hφ : φ ∈ boundarySet γ 0 1 zero_le_one := idInterval_mem_boundarySet γ hγ0 hγ1
    have hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1 := by
      simp [φ₁, affineInterval_apply]; norm_num
    have hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
      simp [φ₂, affineInterval_apply]
    (∃! fstar : boundarySet γ 0 1 zero_le_one,
      nonlocalBoundaryMap φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero fstar = fstar ∧
      ∀ f₀ : boundarySet γ 0 1 zero_le_one,
        Tendsto (fun n : ℕ ↦
          (nonlocalBoundaryMap φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero)^[n] f₀)
          atTop (𝓝 fstar)) ∧
    (∀ k : vanishingSubspace γ 0 1 zero_le_one,
      ∃! f : vanishingSubspace γ 0 1 zero_le_one,
        f = nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f + k ∧
        ∃ hcontr, f = nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k) := by
  intro γ hγ0 hγ1 φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
  have hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1 := by
    have hφ_norm : ‖φ‖ = 1 := norm_idInterval γ hγ0 hγ1
    have hφ₂_norm : ‖φ₂‖ = 1 / 25 := norm_affineInterval_left (by norm_num)
    have hφ₁_norm : ‖φ₁‖ = 1 := by
      have h24 : (24 / 25 : ℝ) = 1 - 1 / 25 := by norm_num
      simpa only [φ₁, h24] using
        norm_affineInterval_right (by norm_num : (0 : ℝ) ≤ 1 / 25)
          (by norm_num : (1 / 25 : ℝ) ≤ 1)
    have hφ₁_zero : φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 24 / 25 := by
      simp [φ₁, affineInterval_apply]
    have hsqrt : (1 / 25 : ℝ) ^ (γ : ℝ) = 1 / 5 := by
      have hγcoe : (γ : ℝ) = 1 / 2 := by norm_num [γ]
      rw [hγcoe, ← Real.sqrt_eq_rpow, show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hφ_norm, hφ₂_norm, hφ₁_norm, hφ₁_zero, show (1 : ℝ) - 24 / 25 = 1 / 25 by norm_num, hsqrt]
    norm_num
  refine ⟨existsUnique_fixedPoint_boundarySet hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr, fun k ↦ ?_⟩
  obtain ⟨f, ⟨hf1, hf2⟩, huniq⟩ :=
    existsUnique_nonhomogeneous hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k
  exact ⟨f, ⟨hf1, hcontr, hf2⟩, fun g hg ↦ huniq g ⟨hg.1, hg.2.choose_spec⟩⟩

end Witness

end Papers.arxiv_2502_15324
