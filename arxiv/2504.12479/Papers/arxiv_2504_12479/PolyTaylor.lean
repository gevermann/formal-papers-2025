module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim Gritskov, Andrey Losev,
   "Perturbations vs deformations", arXiv:2504.12479 (v1), https://arxiv.org/abs/2504.12479v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12479.PertDefRings
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Differential Forms and Cubic Taylor Expansion (`arXiv:2504.12479v1`)

This module formalizes Notations 2 & 3 from Section 2.2 of Maksim Gritskov and Andrey Losev,
*Perturbations vs. Deformations* (`arXiv:2504.12479v1`), together with the formal tangent
submodule $T_{x_\star} X$ and exact finite cubic Taylor expansions over nilpotent extensions
$\mathrm{Pert}_{n,3}(\lambda)$ and $\mathrm{Def}_{n,3}(\epsilon)$.

## Main declarations

- **Dot product & polynomial derivatives**: `dotProd`, `polyGradAlg`, `polyGrad`,
  `polyHessAlg`, `polyHess`, `polyThirdDerivAlg`, `polyThirdDeriv`,
  `polyThirdDeriv_eq_zero_of_totalDegree_le_two`, `tangentSubmodule`.
- **Exact cubic Taylor expansion**: `aeval_add_eq_cubic_taylor_alg`,
  `aeval_add_eq_cubic_taylor`, `mul_four_eq_zero_of_pow_four`,
  `pertRing_mul_four_eq_zero_of_aug_eq_zero`, `pertRing_aeval_add_eq_cubic_taylor`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Section 2.2 (lines 151–174),
  Notations 2 & 3 ($\langle r, s \rangle$ and $\partial^2 F(r)(v_1, v_2)$).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_12479

/-! ### Section 1: Dot Product, Tangent Space, and Polynomial Derivatives -/

/-- Standard coordinate dot product $\langle u, v \rangle = \sum_{i} u^i v^i$ on `Fin N → R`. -/
def dotProd {N : ℕ} {R : Type*} [CommSemiring R] (u v : Fin N → R) : R :=
  ∑ i : Fin N, u i * v i

/-- Coordinate sum formula for `dotProd`. -/
theorem dotProd_def {N : ℕ} {R : Type*} [CommSemiring R] (u v : Fin N → R) :
    dotProd u v = ∑ i : Fin N, u i * v i := rfl

/-- Commutativity of `dotProd`. -/
theorem dotProd_comm {N : ℕ} {R : Type*} [CommSemiring R] (u v : Fin N → R) :
    dotProd u v = dotProd v u := Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (v i)

@[simp] theorem dotProd_zero_left {N : ℕ} {R : Type*} [CommSemiring R] (v : Fin N → R) :
    dotProd 0 v = 0 := by simp [dotProd]

@[simp] theorem dotProd_zero_right {N : ℕ} {R : Type*} [CommSemiring R] (u : Fin N → R) :
    dotProd u 0 = 0 := by simp [dotProd]

@[simp] theorem dotProd_add_left {N : ℕ} {R : Type*} [CommSemiring R] (u₁ u₂ v : Fin N → R) :
    dotProd (u₁ + u₂) v = dotProd u₁ v + dotProd u₂ v := by
  simp [dotProd, add_mul, Finset.sum_add_distrib]

@[simp] theorem dotProd_add_right {N : ℕ} {R : Type*} [CommSemiring R] (u v₁ v₂ : Fin N → R) :
    dotProd u (v₁ + v₂) = dotProd u v₁ + dotProd u v₂ := by
  simp [dotProd, mul_add, Finset.sum_add_distrib]

@[simp] theorem dotProd_smul_left {N : ℕ} {R : Type*} [CommSemiring R] (c : R) (u v : Fin N → R) :
    dotProd (c • u) v = c * dotProd u v := by simp [dotProd, mul_assoc, Finset.mul_sum]

@[simp] theorem dotProd_smul_right {N : ℕ} {R : Type*} [CommSemiring R] (c : R) (u v : Fin N → R) :
    dotProd u (c • v) = c * dotProd u v := by rw [dotProd_comm, dotProd_smul_left, dotProd_comm]

/-- Right-linearity of `dotProd` with respect to subtraction. -/
theorem dotProd_sub_right {N : ℕ} {R : Type*} [CommRing R] (u v₁ v₂ : Fin N → R) :
    dotProd u (v₁ - v₂) = dotProd u v₁ - dotProd u v₂ := by
  simp [dotProd, mul_sub, Finset.sum_sub_distrib]

/-- Right-linearity of `dotProd` over finite sums. -/
theorem dotProd_sum_right {N : ℕ} {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (u : Fin N → R) (v : ι → Fin N → R) :
    dotProd u (∑ j ∈ s, v j) = ∑ j ∈ s, dotProd u (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, dotProd_add_right, ih]

/-- Formal gradient $\partial F(r) \in R^N$ over a $K$-algebra $R$. -/
def polyGradAlg {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) : Fin N → R :=
  fun i ↦ MvPolynomial.aeval r (MvPolynomial.pderiv i F)

/-- Coordinate evaluation of `polyGradAlg`. -/
theorem polyGradAlg_apply {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) (i : Fin N) :
    polyGradAlg F r i = MvPolynomial.aeval r (MvPolynomial.pderiv i F) := rfl

/-- Unapplied definition of `polyGradAlg`. -/
theorem polyGradAlg_def {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) :
    polyGradAlg F r = fun i ↦ MvPolynomial.aeval r (MvPolynomial.pderiv i F) := rfl

/-- Formal gradient $\partial F(r) \in K^N$ over the base ring $K$. -/
def polyGrad {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → K) : Fin N → K :=
  fun i ↦ MvPolynomial.eval r (MvPolynomial.pderiv i F)

/-- Coordinate evaluation of `polyGrad`. -/
theorem polyGrad_apply {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → K) (i : Fin N) :
    polyGrad F r i = MvPolynomial.eval r (MvPolynomial.pderiv i F) := rfl

/-- Unapplied definition of `polyGrad`. -/
theorem polyGrad_def {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → K) :
    polyGrad F r = fun i ↦ MvPolynomial.eval r (MvPolynomial.pderiv i F) := rfl

/-- Evaluation of a polynomial at base-ring coordinates commutes with `algebraMap K R`. -/
theorem aeval_comp_algebraMap {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (r : Fin N → K) (P : MvPolynomial (Fin N) K) :
    MvPolynomial.aeval (fun i ↦ algebraMap K R (r i)) P =
      algebraMap K R (MvPolynomial.eval r P) := by
  change MvPolynomial.eval₂ (algebraMap K R) (fun i ↦ algebraMap K R (r i)) P =
    algebraMap K R (MvPolynomial.eval₂ (RingHom.id K) r P)
  rw [MvPolynomial.hom_eval₂]; simp

/-- Base-point compatibility of `polyGradAlg` with `polyGrad`. -/
theorem polyGradAlg_algebraMap {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → K) (i : Fin N) :
    polyGradAlg F (fun j ↦ algebraMap K R (r j)) i = algebraMap K R (polyGrad F r i) :=
  aeval_comp_algebraMap r (MvPolynomial.pderiv i F)

/-- Hessian bilinear form $\partial^2 F(r)(v_1, v_2)$ over a $K$-algebra $R$. -/
def polyHessAlg {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ : Fin N → R) : R :=
  ∑ i₁ : Fin N, ∑ i₂ : Fin N,
    MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) * v₁ i₁ * v₂ i₂

/-- Double-sum formula for `polyHessAlg`. -/
theorem polyHessAlg_def {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ : Fin N → R) :
    polyHessAlg F r v₁ v₂ = ∑ i₁ : Fin N, ∑ i₂ : Fin N,
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) * v₁ i₁ * v₂ i₂ :=
  rfl

/-- Hessian bilinear form $\partial^2 F(r)(v_1, v_2)$ over the base ring $K$. -/
def polyHess {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ : Fin N → K) : K :=
  ∑ i₁ : Fin N, ∑ i₂ : Fin N,
    MvPolynomial.eval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) * v₁ i₁ * v₂ i₂

/-- Double-sum formula for `polyHess`. -/
theorem polyHess_def {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ : Fin N → K) :
    polyHess F r v₁ v₂ = ∑ i₁ : Fin N, ∑ i₂ : Fin N,
      MvPolynomial.eval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) * v₁ i₁ * v₂ i₂ :=
  rfl

/-- Symmetry of `polyHessAlg` in its two vector arguments. -/
theorem polyHessAlg_symm {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ : Fin N → R) :
    polyHessAlg F r v₁ v₂ = polyHessAlg F r v₂ v₁ := by
  rw [polyHessAlg, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ by
    rw [MvPolynomial.pderiv_comm]; ring

/-- Symmetry of `polyHess` in its two vector arguments. -/
theorem polyHess_symm {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ : Fin N → K) :
    polyHess F r v₁ v₂ = polyHess F r v₂ v₁ := polyHessAlg_symm F r v₁ v₂

@[simp] theorem polyHessAlg_add_left {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r u₁ u₂ v₂ : Fin N → R) :
    polyHessAlg F r (u₁ + u₂) v₂ = polyHessAlg F r u₁ v₂ + polyHessAlg F r u₂ v₂ := by
  simp only [polyHessAlg, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

@[simp] theorem polyHessAlg_add_right {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r v₁ u₁ u₂ : Fin N → R) :
    polyHessAlg F r v₁ (u₁ + u₂) = polyHessAlg F r v₁ u₁ + polyHessAlg F r v₁ u₂ := by
  rw [polyHessAlg_symm, polyHessAlg_add_left, polyHessAlg_symm F r u₁ v₁,
    polyHessAlg_symm F r u₂ v₁]

@[simp] theorem polyHessAlg_smul_left {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) (c : R) (v₁ v₂ : Fin N → R) :
    polyHessAlg F r (c • v₁) v₂ = c * polyHessAlg F r v₁ v₂ := by
  simp only [polyHessAlg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring

@[simp] theorem polyHessAlg_smul_right {N : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (r : Fin N → R) (c : R) (v₁ v₂ : Fin N → R) :
    polyHessAlg F r v₁ (c • v₂) = c * polyHessAlg F r v₁ v₂ := by
  rw [polyHessAlg_symm, polyHessAlg_smul_left, polyHessAlg_symm]

/-- Left-linearity of `polyHessAlg` over finite sums. -/
theorem polyHessAlg_sum_left {N : ℕ} {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) (s : Finset ι) (v₁ : ι → Fin N → R)
    (v₂ : Fin N → R) :
    polyHessAlg F r (∑ j ∈ s, v₁ j) v₂ = ∑ j ∈ s, polyHessAlg F r (v₁ j) v₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyHessAlg]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, polyHessAlg_add_left, ih]

/-- Right-linearity of `polyHessAlg` over finite sums. -/
theorem polyHessAlg_sum_right {N : ℕ} {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) (v₁ : Fin N → R) (s : Finset ι)
    (v₂ : ι → Fin N → R) :
    polyHessAlg F r v₁ (∑ j ∈ s, v₂ j) = ∑ j ∈ s, polyHessAlg F r v₁ (v₂ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyHessAlg]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, polyHessAlg_add_right, ih]

@[simp] theorem polyHess_add_right {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r v₁ u₁ u₂ : Fin N → K) :
    polyHess F r v₁ (u₁ + u₂) = polyHess F r v₁ u₁ + polyHess F r v₁ u₂ :=
  polyHessAlg_add_right F r v₁ u₁ u₂

@[simp] theorem polyHess_smul_right {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → K) (c : K) (v₁ v₂ : Fin N → K) :
    polyHess F r v₁ (c • v₂) = c * polyHess F r v₁ v₂ :=
  polyHessAlg_smul_right F r c v₁ v₂

/-- Right-linearity of `polyHess` over finite sums. -/
theorem polyHess_sum_right {N : ℕ} {K ι : Type*} [CommRing K] (F : MvPolynomial (Fin N) K)
    (r : Fin N → K) (v₁ : Fin N → K) (s : Finset ι) (v₂ : ι → Fin N → K) :
    polyHess F r v₁ (∑ j ∈ s, v₂ j) = ∑ j ∈ s, polyHess F r v₁ (v₂ j) :=
  polyHessAlg_sum_right F r v₁ s v₂

/-- Compatibility of `polyHessAlg` at base-point coordinates with `polyHess`. -/
theorem polyHessAlg_mul_algebraMap {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (c₁ c₂ : R) (v₁ v₂ : Fin N → K) :
    polyHessAlg F (fun i ↦ algebraMap K R (xStar i))
      (fun i ↦ c₁ * algebraMap K R (v₁ i)) (fun i ↦ c₂ * algebraMap K R (v₂ i)) =
      c₁ * c₂ * algebraMap K R (polyHess F xStar v₁ v₂) := by
  simp only [polyHessAlg, polyHess, aeval_comp_algebraMap, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring

/-- Third derivative trilinear form $\partial^3 F(r)(v_1, v_2, v_3)$ over a $K$-algebra $R$. -/
def polyThirdDerivAlg {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ v₃ : Fin N → R) : R :=
  ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
    MvPolynomial.aeval r
      (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F))) *
      v₁ i₁ * v₂ i₂ * v₃ i₃

/-- Third derivative trilinear form $\partial^3 F(r)(v_1, v_2, v_3)$ over $K$. -/
def polyThirdDeriv {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ v₃ : Fin N → K) : K :=
  ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
    MvPolynomial.eval r
      (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F))) *
      v₁ i₁ * v₂ i₂ * v₃ i₃

/-- Symmetry of `polyThirdDerivAlg` in its first two vector arguments. -/
theorem polyThirdDerivAlg_swap_12 {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ v₃ : Fin N → R) :
    polyThirdDerivAlg F r v₁ v₂ v₃ = polyThirdDerivAlg F r v₂ v₁ v₃ := by
  rw [polyThirdDerivAlg, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦
    Finset.sum_congr rfl fun i₃ _ ↦ by rw [MvPolynomial.pderiv_comm i₁ i₂]; ring

/-- Symmetry of `polyThirdDerivAlg` in its last two vector arguments. -/
theorem polyThirdDerivAlg_swap_23 {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ v₃ : Fin N → R) :
    polyThirdDerivAlg F r v₁ v₂ v₃ = polyThirdDerivAlg F r v₁ v₃ v₂ := by
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by
    rw [MvPolynomial.pderiv_comm i₂ i₃]; ring

/-- Full $\mathrm{S}_3$-symmetry of a trilinear map generated by adjacent transpositions. -/
theorem perm_fin3_symm_of_swaps {α M : Type*} (f : α → α → α → M)
    (h12 : ∀ a b c, f a b c = f b a c) (h23 : ∀ a b c, f a b c = f a c b)
    (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → α) :
    f (v (τ 0)) (v (τ 1)) (v (τ 2)) = f (v 0) (v 1) (v 2) := by
  have hmem : ∀ i : Fin 3, τ i = 0 ∨ τ i = 1 ∨ τ i = 2 := fun i ↦ by omega
  rcases hmem 0 with h0 | h0 | h0 <;> rcases hmem 1 with h1 | h1 | h1 <;>
    rcases hmem 2 with h2 | h2 | h2 <;> simp only [h0, h1, h2]
  all_goals first
    | exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
    | exact absurd (τ.injective (h0.trans h2.symm)) (by decide)
    | exact absurd (τ.injective (h1.trans h2.symm)) (by decide)
    | exact h23 _ _ _ | exact h12 _ _ _
    | exact (h12 _ _ _).trans (h23 _ _ _) | exact (h23 _ _ _).trans (h12 _ _ _)
    | exact (h12 _ _ _).trans ((h23 _ _ _).trans (h12 _ _ _))

/-- Full $\mathrm{S}_3$-symmetry of `polyThirdDerivAlg`. -/
theorem polyThirdDerivAlg_perm {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) (τ : Equiv.Perm (Fin 3))
    (v : Fin 3 → Fin N → R) :
    polyThirdDerivAlg F r (v (τ 0)) (v (τ 1)) (v (τ 2)) =
      polyThirdDerivAlg F r (v 0) (v 1) (v 2) :=
  perm_fin3_symm_of_swaps (polyThirdDerivAlg F r)
    (polyThirdDerivAlg_swap_12 F r) (polyThirdDerivAlg_swap_23 F r) τ v

/-- Full $\mathrm{S}_3$-symmetry of `polyThirdDeriv`. -/
theorem polyThirdDeriv_perm {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → K) (τ : Equiv.Perm (Fin 3))
    (v : Fin 3 → Fin N → K) :
    polyThirdDeriv F r (v (τ 0)) (v (τ 1)) (v (τ 2)) =
      polyThirdDeriv F r (v 0) (v 1) (v 2) := polyThirdDerivAlg_perm F r τ v

@[simp] theorem polyThirdDerivAlg_add_left {N : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (r u₁ u₂ v₂ v₃ : Fin N → R) :
    polyThirdDerivAlg F r (u₁ + u₂) v₂ v₃ =
      polyThirdDerivAlg F r u₁ v₂ v₃ + polyThirdDerivAlg F r u₂ v₂ v₃ := by
  simp only [polyThirdDerivAlg, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

@[simp] theorem polyThirdDerivAlg_add_mid {N : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (r v₁ u₁ u₂ v₃ : Fin N → R) :
    polyThirdDerivAlg F r v₁ (u₁ + u₂) v₃ =
      polyThirdDerivAlg F r v₁ u₁ v₃ + polyThirdDerivAlg F r v₁ u₂ v₃ := by
  rw [polyThirdDerivAlg_swap_12, polyThirdDerivAlg_add_left,
    polyThirdDerivAlg_swap_12 F r u₁ v₁ v₃, polyThirdDerivAlg_swap_12 F r u₂ v₁ v₃]

@[simp] theorem polyThirdDerivAlg_add_right {N : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (r v₁ v₂ u₁ u₂ : Fin N → R) :
    polyThirdDerivAlg F r v₁ v₂ (u₁ + u₂) =
      polyThirdDerivAlg F r v₁ v₂ u₁ + polyThirdDerivAlg F r v₁ v₂ u₂ := by
  rw [polyThirdDerivAlg_swap_23, polyThirdDerivAlg_add_mid,
    polyThirdDerivAlg_swap_23 F r v₁ u₁ v₂, polyThirdDerivAlg_swap_23 F r v₁ u₂ v₂]

/-- Left-linearity of `polyThirdDerivAlg` over finite sums. -/
theorem polyThirdDerivAlg_sum_left {N : ℕ} {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) (s : Finset ι) (v₁ : ι → Fin N → R)
    (v₂ v₃ : Fin N → R) :
    polyThirdDerivAlg F r (∑ j ∈ s, v₁ j) v₂ v₃ =
      ∑ j ∈ s, polyThirdDerivAlg F r (v₁ j) v₂ v₃ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyThirdDerivAlg]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, polyThirdDerivAlg_add_left, ih]

/-- Middle-linearity of `polyThirdDerivAlg` over finite sums. -/
theorem polyThirdDerivAlg_sum_mid {N : ℕ} {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) (v₁ : Fin N → R) (s : Finset ι)
    (v₂ : ι → Fin N → R) (v₃ : Fin N → R) :
    polyThirdDerivAlg F r v₁ (∑ j ∈ s, v₂ j) v₃ =
      ∑ j ∈ s, polyThirdDerivAlg F r v₁ (v₂ j) v₃ := by
  rw [polyThirdDerivAlg_swap_12, polyThirdDerivAlg_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ polyThirdDerivAlg_swap_12 F r (v₂ j) v₁ v₃

/-- Right-linearity of `polyThirdDerivAlg` over finite sums. -/
theorem polyThirdDerivAlg_sum_right {N : ℕ} {K R ι : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (r : Fin N → R) (v₁ v₂ : Fin N → R)
    (s : Finset ι) (v₃ : ι → Fin N → R) :
    polyThirdDerivAlg F r v₁ v₂ (∑ j ∈ s, v₃ j) =
      ∑ j ∈ s, polyThirdDerivAlg F r v₁ v₂ (v₃ j) := by
  rw [polyThirdDerivAlg_swap_23, polyThirdDerivAlg_sum_mid]
  exact Finset.sum_congr rfl fun j _ ↦ polyThirdDerivAlg_swap_23 F r v₁ (v₃ j) v₂

/-- Compatibility of `polyThirdDerivAlg` at base-point coordinates with `polyThirdDeriv`. -/
theorem polyThirdDerivAlg_mul_algebraMap {N : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (c₁ c₂ c₃ : R)
    (v₁ v₂ v₃ : Fin N → K) :
    polyThirdDerivAlg F (fun i ↦ algebraMap K R (xStar i))
      (fun i ↦ c₁ * algebraMap K R (v₁ i)) (fun i ↦ c₂ * algebraMap K R (v₂ i))
      (fun i ↦ c₃ * algebraMap K R (v₃ i)) =
      c₁ * c₂ * c₃ * algebraMap K R (polyThirdDeriv F xStar v₁ v₂ v₃) := by
  simp only [polyThirdDerivAlg, polyThirdDeriv, aeval_comp_algebraMap, map_sum, map_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun i₃ _ ↦ by ring

private theorem totalDegree_pderiv_le {σ K : Type*} [CommRing K] (i : σ) (F : MvPolynomial σ K) :
    (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (MvPolynomial.pderiv i F).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hle : (m + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ F.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index (by simp)] at hle
  omega

-- Third partial derivatives of any polynomial of total degree at most `2` vanish identically.
private theorem pderiv_third_eq_zero_of_totalDegree_le_two {σ K : Type*} [CommRing K]
    (i₁ i₂ i₃ : σ) (F : MvPolynomial σ K) (hF : F.totalDegree ≤ 2) :
    MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F)) = 0 := by
  have h1 : (MvPolynomial.pderiv i₃ F).totalDegree ≤ 1 :=
    (totalDegree_pderiv_le i₃ F).trans (by omega)
  have h2 : (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F)).totalDegree = 0 :=
    Nat.eq_zero_of_le_zero ((totalDegree_pderiv_le i₂ _).trans (by omega))
  rw [(MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp h2, MvPolynomial.pderiv_C]

/-- Vanishing of `polyThirdDerivAlg` for quadrics (`F.totalDegree ≤ 2`). -/
theorem polyThirdDerivAlg_eq_zero_of_totalDegree_le_two {N : ℕ} {K R : Type*} [CommRing K]
    [CommRing R] [Algebra K R] (F : MvPolynomial (Fin N) K) (hF : F.totalDegree ≤ 2)
    (r v₁ v₂ v₃ : Fin N → R) :
    polyThirdDerivAlg F r v₁ v₂ v₃ = 0 := by
  simp [polyThirdDerivAlg, pderiv_third_eq_zero_of_totalDegree_le_two _ _ _ F hF]

/-- Vanishing of `polyThirdDeriv` for quadrics (`F.totalDegree ≤ 2`). -/
theorem polyThirdDeriv_eq_zero_of_totalDegree_le_two {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (hF : F.totalDegree ≤ 2) (r v₁ v₂ v₃ : Fin N → K) :
    polyThirdDeriv F r v₁ v₂ v₃ = 0 :=
  polyThirdDerivAlg_eq_zero_of_totalDegree_le_two F hF r v₁ v₂ v₃

/-- Tangent space $T_{x_\star} X = \{ v \in K^N \mid \langle \partial F(x_\star), v \rangle = 0 \}$
as a $K$-submodule of $K^N$. -/
def tangentSubmodule {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) : Submodule K (Fin N → K) where
  carrier := { v : Fin N → K | dotProd (polyGrad F xStar) v = 0 }
  zero_mem' := dotProd_zero_right _
  add_mem' {u v} hu hv := by
    change dotProd (polyGrad F xStar) (u + v) = 0
    rw [dotProd_add_right, hu, hv, add_zero]
  smul_mem' c {v} hv := by
    change dotProd (polyGrad F xStar) (c • v) = 0
    rw [dotProd_smul_right, hv, mul_zero]

@[simp] theorem mem_tangentSubmodule_iff {N : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar v : Fin N → K) :
    v ∈ tangentSubmodule F xStar ↔ dotProd (polyGrad F xStar) v = 0 := Iff.rfl

/-! ### Section 2: Exact Cubic Taylor Expansion over Nilpotent Extensions -/

private theorem dotProd_polyGradAlg_mul_X {N : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (j : Fin N) (r dx : Fin N → R) :
    dotProd (polyGradAlg (F * MvPolynomial.X j) r) dx =
      dotProd (polyGradAlg F r) dx * r j + MvPolynomial.aeval r F * dx j := by
  classical
  simp only [dotProd, polyGradAlg, MvPolynomial.pderiv_mul, map_add, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, map_one, map_zero]
  have hsplit : (∑ i : Fin N,
      (if j = i then
          MvPolynomial.aeval r (MvPolynomial.pderiv i F) * r j + MvPolynomial.aeval r F * 1
        else MvPolynomial.aeval r (MvPolynomial.pderiv i F) * r j + MvPolynomial.aeval r F * 0) *
        dx i) =
      (∑ i : Fin N, MvPolynomial.aeval r (MvPolynomial.pderiv i F) * dx i * r j) +
        ∑ i : Fin N, if j = i then MvPolynomial.aeval r F * dx i else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hsplit, ← Finset.sum_mul, Finset.sum_ite_eq]; simp

private theorem polyHessAlg_mul_X {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (j : Fin N) (r dx : Fin N → R) :
    polyHessAlg (F * MvPolynomial.X j) r dx dx =
      polyHessAlg F r dx dx * r j + 2 * dotProd (polyGradAlg F r) dx * dx j := by
  classical
  have hp : ∀ i₁ i₂ : Fin N,
      MvPolynomial.aeval r
          (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ (F * MvPolynomial.X j))) =
        MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) * r j +
          MvPolynomial.aeval r (MvPolynomial.pderiv i₂ F) * (if j = i₁ then 1 else 0) +
          MvPolynomial.aeval r (MvPolynomial.pderiv i₁ F) * (if j = i₂ then 1 else 0) :=
    fun i₁ i₂ ↦ by
      simp only [MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_X, Pi.single_apply,
        map_mul, MvPolynomial.aeval_X]
      split_ifs <;> simp
  have hL : polyHessAlg (F * MvPolynomial.X j) r dx dx =
      (∑ i₁ : Fin N, ∑ i₂ : Fin N,
        MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) * r j *
          dx i₁ * dx i₂) +
      (∑ i₁ : Fin N, ∑ i₂ : Fin N,
        MvPolynomial.aeval r (MvPolynomial.pderiv i₂ F) * (if j = i₁ then (1 : R) else 0) *
          dx i₁ * dx i₂) +
      (∑ i₁ : Fin N, ∑ i₂ : Fin N,
        MvPolynomial.aeval r (MvPolynomial.pderiv i₁ F) * (if j = i₂ then (1 : R) else 0) *
          dx i₁ * dx i₂) := by
    rw [polyHessAlg]; simp_rw [hp, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ i₁ : Fin N, ∑ i₂ : Fin N,
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) * r j *
        dx i₁ * dx i₂) = polyHessAlg F r dx dx * r j := by
    rw [polyHessAlg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i₁ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
  have h2 : (∑ i₁ : Fin N, ∑ i₂ : Fin N,
      MvPolynomial.aeval r (MvPolynomial.pderiv i₂ F) * (if j = i₁ then (1 : R) else 0) *
        dx i₁ * dx i₂) = dotProd (polyGradAlg F r) dx * dx j := by
    rw [Finset.sum_eq_single j _ (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    · dsimp only [dotProd, polyGradAlg]
      simp only [↓reduceIte, mul_one, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
    · intro i₁ _ hij; simp [hij.symm]
  have h3 : (∑ i₁ : Fin N, ∑ i₂ : Fin N,
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁ F) * (if j = i₂ then (1 : R) else 0) *
        dx i₁ * dx i₂) = dotProd (polyGradAlg F r) dx * dx j := by
    dsimp only [dotProd, polyGradAlg]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single j _ (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    · simp only [↓reduceIte, mul_one]
    · intro i₂ _ hij; simp [hij.symm]
  rw [hL, h1, h2, h3]; ring

private theorem polyThirdDerivAlg_mul_X {N : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (j : Fin N) (r dx : Fin N → R) :
    polyThirdDerivAlg (F * MvPolynomial.X j) r dx dx dx =
      polyThirdDerivAlg F r dx dx dx * r j + 3 * polyHessAlg F r dx dx * dx j := by
  classical
  have hp : ∀ i₁ i₂ i₃ : Fin N,
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁
        (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ (F * MvPolynomial.X j)))) =
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁
        (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F))) * r j +
      MvPolynomial.aeval r (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F)) *
        (if j = i₁ then 1 else 0) +
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₃ F)) *
        (if j = i₂ then 1 else 0) +
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) *
        (if j = i₃ then 1 else 0) := fun i₁ i₂ i₃ ↦ by
    simp only [MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_X, Pi.single_apply,
      map_mul, MvPolynomial.aeval_X]
    split_ifs <;> simp
  have hL : polyThirdDerivAlg (F * MvPolynomial.X j) r dx dx dx =
      (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
        MvPolynomial.aeval r (MvPolynomial.pderiv i₁
          (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F))) * r j *
          dx i₁ * dx i₂ * dx i₃) +
      (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
        MvPolynomial.aeval r (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F)) *
          (if j = i₁ then (1 : R) else 0) * dx i₁ * dx i₂ * dx i₃) +
      (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
        MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₃ F)) *
          (if j = i₂ then (1 : R) else 0) * dx i₁ * dx i₂ * dx i₃) +
      (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
        MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) *
          (if j = i₃ then (1 : R) else 0) * dx i₁ * dx i₂ * dx i₃) := by
    rw [polyThirdDerivAlg]; simp_rw [hp, add_mul, Finset.sum_add_distrib]
  have t0 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁
        (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F))) * r j *
        dx i₁ * dx i₂ * dx i₃) = polyThirdDerivAlg F r dx dx dx * r j := by
    rw [polyThirdDerivAlg, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i₃ _ ↦ by ring
  have t1 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
      MvPolynomial.aeval r (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F)) *
        (if j = i₁ then (1 : R) else 0) * dx i₁ * dx i₂ * dx i₃) =
      polyHessAlg F r dx dx * dx j := by
    rw [Finset.sum_eq_single j _ (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    · simp only [↓reduceIte, mul_one, polyHessAlg, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ by ring
    · intro i₁ _ hij; simp [hij.symm]
  have t2 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₃ F)) *
        (if j = i₂ then (1 : R) else 0) * dx i₁ * dx i₂ * dx i₃) =
      polyHessAlg F r dx dx * dx j := by
    rw [polyHessAlg, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single j _ (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    · simp only [↓reduceIte, mul_one, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i₃ _ ↦ by ring
    · intro i₂ _ hij; simp [hij.symm]
  have t3 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N,
      MvPolynomial.aeval r (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F)) *
        (if j = i₃ then (1 : R) else 0) * dx i₁ * dx i₂ * dx i₃) =
      polyHessAlg F r dx dx * dx j := by
    rw [polyHessAlg, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_eq_single j _ (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    · simp only [↓reduceIte, mul_one]
    · intro i₃ _ hij; simp [hij.symm]
  rw [hL, t0, t1, t2, t3]; ring

/-- Exact finite Taylor expansion to cubic order for any polynomial $F \in K[x^0, \dots, x^{N-1}]$
over a commutative $\mathbb{Q}$-algebra $K$, evaluated at $r + \Delta x$ in any $K$-algebra $R$
whenever all $4$-fold products of $\Delta x$ vanish. -/
theorem aeval_add_eq_cubic_taylor_alg {N : ℕ} {K R : Type*} [CommRing K] [Algebra ℚ K]
    [CommRing R] [Algebra K R] (F : MvPolynomial (Fin N) K) (r dx : Fin N → R)
    (hdx : ∀ a b c d : Fin N, dx a * dx b * dx c * dx d = 0) :
    MvPolynomial.aeval (fun a ↦ r a + dx a) F =
      MvPolynomial.aeval r F + dotProd (polyGradAlg F r) dx +
        algebraMap ℚ K (1 / 2 : ℚ) • polyHessAlg F r dx dx +
        algebraMap ℚ K (1 / 6 : ℚ) • polyThirdDerivAlg F r dx dx dx := by
  have h2 : (2 : K) * algebraMap ℚ K (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num,
      map_one]
  have h3 : (3 : K) * algebraMap ℚ K (1 / 6 : ℚ) = algebraMap ℚ K (1 / 2 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ K) 3, ← map_mul, show (3 : ℚ) * (1 / 6 : ℚ) = 1 / 2 by norm_num]
  induction F using MvPolynomial.induction_on with
  | C c => simp [dotProd, polyGradAlg, polyHessAlg, polyThirdDerivAlg]
  | add P Q hP hQ =>
    have hgrad : dotProd (polyGradAlg (P + Q) r) dx =
        dotProd (polyGradAlg P r) dx + dotProd (polyGradAlg Q r) dx := by
      simp [dotProd, polyGradAlg, add_mul, Finset.sum_add_distrib]
    have hhess : polyHessAlg (P + Q) r dx dx = polyHessAlg P r dx dx + polyHessAlg Q r dx dx := by
      simp [polyHessAlg, add_mul, Finset.sum_add_distrib]
    have hthird : polyThirdDerivAlg (P + Q) r dx dx dx =
        polyThirdDerivAlg P r dx dx dx + polyThirdDerivAlg Q r dx dx dx := by
      simp [polyThirdDerivAlg, add_mul, Finset.sum_add_distrib]
    rw [map_add, hP, hQ, map_add, hgrad, hhess, hthird, smul_add, smul_add]; ring
  | mul_X P j hP =>
    have hvanish : polyThirdDerivAlg P r dx dx dx * dx j = 0 := by
      rw [polyThirdDerivAlg, Finset.sum_mul]; refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun i₃ _ ↦ ?_
      rw [show MvPolynomial.aeval r
        (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ P))) *
          dx i₁ * dx i₂ * dx i₃ * dx j =
        MvPolynomial.aeval r
          (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ P))) *
          (dx i₁ * dx i₂ * dx i₃ * dx j) by ring, hdx i₁ i₂ i₃ j, mul_zero]
    have h2R : algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ)) * 2 = 1 := by
      rw [← map_ofNat (algebraMap K R) 2, ← map_mul, mul_comm, h2, map_one]
    have h3R : algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ)) * 3 =
        algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ)) := by
      rw [← map_ofNat (algebraMap K R) 3, ← map_mul, mul_comm, h3]
    rw [map_mul, MvPolynomial.aeval_X, hP, map_mul, MvPolynomial.aeval_X,
      dotProd_polyGradAlg_mul_X, polyHessAlg_mul_X, polyThirdDerivAlg_mul_X]
    simp only [Algebra.smul_def]
    linear_combination -dotProd (polyGradAlg P r) dx * dx j * h2R -
      polyHessAlg P r dx dx * dx j * h3R +
      algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ)) * hvanish

/-- Exact finite Taylor expansion to cubic order around a base point $x_\star \in K^N$. -/
theorem aeval_add_eq_cubic_taylor {N : ℕ} {K R : Type*} [CommRing K] [Algebra ℚ K]
    [CommRing R] [Algebra K R] (F : MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (dx : Fin N → R) (hdx : ∀ a b c d : Fin N, dx a * dx b * dx c * dx d = 0) :
    MvPolynomial.aeval (fun a ↦ algebraMap K R (xStar a) + dx a) F =
      algebraMap K R (MvPolynomial.eval xStar F) +
        dotProd (polyGradAlg F (fun a ↦ algebraMap K R (xStar a))) dx +
        algebraMap ℚ K (1 / 2 : ℚ) •
          polyHessAlg F (fun a ↦ algebraMap K R (xStar a)) dx dx +
        algebraMap ℚ K (1 / 6 : ℚ) •
          polyThirdDerivAlg F (fun a ↦ algebraMap K R (xStar a)) dx dx dx := by
  rw [aeval_add_eq_cubic_taylor_alg F (fun a ↦ algebraMap K R (xStar a)) dx hdx,
    aeval_comp_algebraMap]

/-- Polarization identity showing that $4$-fold products vanish in any $\mathbb{Q}$-algebra where
fourth powers vanish on the kernel of `ε`. -/
theorem mul_four_eq_zero_of_pow_four {K R : Type*} [CommRing K] [Algebra ℚ K]
    [CommRing R] [Algebra K R] (ε : R →ₐ[K] K) (hε : ∀ y : R, ε y = 0 → y ^ 4 = 0)
    {x₀ x₁ x₂ x₃ : R} (h₀ : ε x₀ = 0) (h₁ : ε x₁ = 0) (h₂ : ε x₂ = 0) (h₃ : ε x₃ = 0) :
    x₀ * x₁ * x₂ * x₃ = 0 := by
  have h24 : (24 : K) * algebraMap ℚ K (1 / 24 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 24, ← map_mul, show (24 : ℚ) * (1 / 24 : ℚ) = 1 by norm_num,
      map_one]
  have hpol : 24 * (x₀ * x₁ * x₂ * x₃) =
      (x₀ + x₁ + x₂ + x₃) ^ 4 - (x₀ + x₁ + x₂) ^ 4 - (x₀ + x₁ + x₃) ^ 4 -
        (x₀ + x₂ + x₃) ^ 4 - (x₁ + x₂ + x₃) ^ 4 + (x₀ + x₁) ^ 4 + (x₀ + x₂) ^ 4 +
        (x₀ + x₃) ^ 4 + (x₁ + x₂) ^ 4 + (x₁ + x₃) ^ 4 + (x₂ + x₃) ^ 4 -
        x₀ ^ 4 - x₁ ^ 4 - x₂ ^ 4 - x₃ ^ 4 := by ring
  have h24z : 24 * (x₀ * x₁ * x₂ * x₃) = 0 := by
    rw [hpol, hε _ (by simp [h₀, h₁, h₂, h₃]), hε _ (by simp [h₀, h₁, h₂]),
      hε _ (by simp [h₀, h₁, h₃]), hε _ (by simp [h₀, h₂, h₃]), hε _ (by simp [h₁, h₂, h₃]),
      hε _ (by simp [h₀, h₁]), hε _ (by simp [h₀, h₂]), hε _ (by simp [h₀, h₃]),
      hε _ (by simp [h₁, h₂]), hε _ (by simp [h₁, h₃]), hε _ (by simp [h₂, h₃]),
      hε _ h₀, hε _ h₁, hε _ h₂, hε _ h₃]
    ring
  calc x₀ * x₁ * x₂ * x₃
      = algebraMap K R ((24 : K) * algebraMap ℚ K (1 / 24 : ℚ)) * (x₀ * x₁ * x₂ * x₃) := by
        rw [h24, map_one, one_mul]
    _ = algebraMap K R (algebraMap ℚ K (1 / 24 : ℚ)) * (24 * (x₀ * x₁ * x₂ * x₃)) := by
        simp only [map_mul, map_ofNat]; ring
    _ = 0 := by rw [h24z, mul_zero]

/-- Every $4$-fold product of elements in the augmentation ideal of $\mathrm{Pert}_{n,3}(\lambda)$
vanishes. -/
theorem pertRing_mul_four_eq_zero_of_aug_eq_zero {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    {x₀ x₁ x₂ x₃ : PertRing n 3 K} (h₀ : PertRing.aug x₀ = 0) (h₁ : PertRing.aug x₁ = 0)
    (h₂ : PertRing.aug x₂ = 0) (h₃ : PertRing.aug x₃ = 0) :
    x₀ * x₁ * x₂ * x₃ = 0 :=
  mul_four_eq_zero_of_pow_four PertRing.aug (fun _ h ↦ PertRing.pow_eq_zero_of_aug_eq_zero h)
    h₀ h₁ h₂ h₃

/-- Exact cubic Taylor expansion in $\mathrm{Pert}_{n,3}(\lambda)$ around $x_\star \in K^N$. -/
theorem pertRing_aeval_add_eq_cubic_taylor {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (p : Fin N → PertRing n 3 K)
    (hp : ∀ a : Fin N, PertRing.aug (p a) = xStar a) :
    MvPolynomial.aeval p F =
      algebraMap K (PertRing n 3 K) (MvPolynomial.eval xStar F) +
        dotProd (polyGradAlg F (fun a ↦ algebraMap K (PertRing n 3 K) (xStar a)))
          (fun a ↦ p a - algebraMap K (PertRing n 3 K) (xStar a)) +
        algebraMap ℚ K (1 / 2 : ℚ) •
          polyHessAlg F (fun a ↦ algebraMap K (PertRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (PertRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (PertRing n 3 K) (xStar a)) +
        algebraMap ℚ K (1 / 6 : ℚ) •
          polyThirdDerivAlg F (fun a ↦ algebraMap K (PertRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (PertRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (PertRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (PertRing n 3 K) (xStar a)) := by
  have hp_eq : p = fun a ↦ algebraMap K (PertRing n 3 K) (xStar a) +
      (p a - algebraMap K (PertRing n 3 K) (xStar a)) := by ext a; ring
  have hdx : ∀ a : Fin N, PertRing.aug (p a - algebraMap K (PertRing n 3 K) (xStar a)) = 0 :=
    fun a ↦ by simp [hp a]
  conv_lhs => rw [hp_eq]
  exact aeval_add_eq_cubic_taylor F xStar _ fun a b c d ↦
    pertRing_mul_four_eq_zero_of_aug_eq_zero (hdx a) (hdx b) (hdx c) (hdx d)

end Papers.arxiv_2504_12479
