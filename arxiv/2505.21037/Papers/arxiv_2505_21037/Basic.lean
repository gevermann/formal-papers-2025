module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian,
   "Factorization of positive definite kernels. Correspondences: $C^{*}$-algebraic and operator
   valued context vs scalar valued kernels", arXiv:2505.21037, https://arxiv.org/abs/2505.21037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.InnerProductSpace.LinearCombination

/-!
# Generalized Positive Definite Kernels and Scalar RKHS Realization

This module formalizes Definition 1 and the canonical scalar reproducing kernel Hilbert space
(RKHS) construction in Section 2 of Jorgensen and Tian,
*"Factorization of positive definite kernels. Correspondences: $C^{*}$-algebraic and operator
valued context vs scalar valued kernels"* (`arXiv:2505.21037`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_21037.IsGeneralizedPD`: generalized positive definiteness (`\eqref{eq:a1}`)
  for kernels $K : X \times X \to L(\mathfrak{A}, L(H))$ over a unital $\ast$-algebra
  $\mathfrak{A}$.
* `Papers.arxiv_2505_21037.IsAdmissibleKernel`: Hilbert-admissibility condition enabling bounded
  $\ast$-representation extension on the associated scalar RKHS.
* `Papers.arxiv_2505_21037.scalarKernel`, `Papers.arxiv_2505_21037.KernelRKHS`,
  `Papers.arxiv_2505_21037.kernelFeature`, `Papers.arxiv_2505_21037.kernelFactorV`,
  `Papers.arxiv_2505_21037.kernelRep`: the scalar kernel `\eqref{eq:2}`, its RKHS
  $H_{\tilde{K}}$, and the canonical operators $V(t)$ and $\pi(a)$ (`\eqref{eq:4}`, `\eqref{eq:5}`).
* `Papers.arxiv_2505_21037.isAdmissibleKernel_of_cstarAlgebra`,
  `Papers.arxiv_2505_21037.norm_apply_le_of_isGeneralizedPD`,
  `Papers.arxiv_2505_21037.KernelSet`: automatic admissibility and continuity on unital
  $C^*$-algebras and the cone $\mathcal{M}$.

## Source correspondence

* `gpd.tex`, Section 2:
  - `\label{def:1}`, `\eqref{eq:a1}`: `IsGeneralizedPD`, `KernelSet`.
  - `\eqref{eq:2}`, `\eqref{eq:a3}`, `\eqref{eq:a4}`: `scalarKernel`, `posSemidef_scalarKernel`,
    `KernelRKHS`, `kernelFeature`, `kernelFeature_dense`.
  - `\eqref{eq:4}`, `\eqref{eq:5}`: `kernelFactorV`, `kernelRep`,
    `kernelFactorV_adjoint_kernelFeature`, `kernelRep_apply_kernelFeature`,
    `kernelFactorV_adjoint_comp_kernelRep_comp_kernelFactorV`.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder InnerProduct NNReal

namespace Papers.arxiv_2505_21037

/-! ### Generalized positive definite kernels and admissibility -/

section GeneralizedPD

variable {X A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Generalized positive definiteness** (`\eqref{eq:a1}`): a kernel
$K : X \times X \to L(\mathfrak{A}, L(H))$ satisfies
$\sum_{i,j=1}^N \langle u_i, K(s_i, s_j)(a_i^* a_j) u_j \rangle_H \ge 0$
for all finite sequences $(s_i)$, $(a_i)$, and $(u_i)$. -/
def IsGeneralizedPD (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) : Prop :=
  ∀ (N : ℕ) (s : Fin N → X) (a : Fin N → A) (u : Fin N → H),
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, ⟪u i, K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ

/-- Definitional equality for `IsGeneralizedPD`. -/
theorem isGeneralizedPD_def (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) :
    IsGeneralizedPD K =
      (∀ (N : ℕ) (s : Fin N → X) (a : Fin N → A) (u : Fin N → H),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, ⟪u i, K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) := by
  rfl

/-- Characterization of `IsGeneralizedPD`. -/
@[simp]
theorem isGeneralizedPD_iff (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) :
    IsGeneralizedPD K ↔
      ∀ (N : ℕ) (s : Fin N → X) (a : Fin N → A) (u : Fin N → H),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, ⟪u i, K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ :=
  Iff.rfl

/-- The identically zero kernel is generalized positive definite. -/
theorem isGeneralizedPD_zero : IsGeneralizedPD (0 : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) := by
  intro N s a u
  simp

/-- Sums of generalized positive definite kernels are generalized positive definite. -/
theorem isGeneralizedPD_add {K L : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (hL : IsGeneralizedPD L) : IsGeneralizedPD (K + L) := by
  intro N s a u
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, (K + L) (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) =
      (∑ i : Fin N, ∑ j : Fin N, ⟪u i, K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) +
        (∑ i : Fin N, ∑ j : Fin N, ⟪u i, L (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) := by
    simp only [Pi.add_apply, LinearMap.add_apply, add_apply, inner_add_right,
      Finset.sum_add_distrib]
  rw [hsum]
  exact add_nonneg (hK N s a u) (hL N s a u)

/-- Nonnegative real scalar multiples of generalized positive definite kernels remain
generalized positive definite. -/
theorem isGeneralizedPD_nnreal_smul {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (c : ℝ≥0) : IsGeneralizedPD ((c : ℝ) • K) := by
  intro N s a u
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, ((c : ℝ) • K) (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) =
      ((c : ℝ) : ℂ) *
        ∑ i : Fin N, ∑ j : Fin N, ⟪u i, K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_apply, ← Complex.coe_smul,
      inner_smul_right, ← Finset.mul_sum]
  rw [hsum]
  exact mul_nonneg (Complex.zero_le_real.mpr c.2) (hK N s a u)

/-- **Hilbert-admissibility** of a kernel $K : X \times X \to L(\mathfrak{A}, L(H))$: for each
$a \in \mathfrak{A}$, left multiplication by $a$ is bounded on the pre-Hilbert space spanned by
$\tilde{K}_{(t, b, v)}$. -/
def IsAdmissibleKernel (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) : Prop :=
  ∀ a : A, ∃ R : ℝ, 0 ≤ R ∧
    ∀ (N : ℕ) (s : Fin N → X) (b : Fin N → A) (u : Fin N → H),
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re ≤
      R ^ 2 * (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re

/-- Characterization of `IsAdmissibleKernel`. -/
@[simp]
theorem isAdmissibleKernel_iff (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) :
    IsAdmissibleKernel K ↔
      ∀ a : A, ∃ R : ℝ, 0 ≤ R ∧
        ∀ (N : ℕ) (s : Fin N → X) (b : Fin N → A) (u : Fin N → H),
          (∑ i : Fin N, ∑ j : Fin N,
            ⟪u i, K (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re ≤
          R ^ 2 * (∑ i : Fin N, ∑ j : Fin N,
            ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re :=
  Iff.rfl

/-- The identically zero kernel is Hilbert-admissible. -/
theorem isAdmissibleKernel_zero :
    IsAdmissibleKernel (0 : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) := fun _ ↦
  ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Sums of admissible generalized positive definite kernels remain admissible. -/
theorem isAdmissibleKernel_add {K L : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (hL : IsGeneralizedPD L)
    (hadmK : IsAdmissibleKernel K) (hadmL : IsAdmissibleKernel L) :
    IsAdmissibleKernel (K + L) := by
  intro a
  obtain ⟨R₁, hR₁, hb₁⟩ := hadmK a
  obtain ⟨R₂, hR₂, hb₂⟩ := hadmL a
  refine ⟨max R₁ R₂, le_max_of_le_left hR₁, fun N s b u ↦ ?_⟩
  have hsq₁ : R₁ ^ 2 ≤ (max R₁ R₂) ^ 2 :=
    pow_le_pow_left₀ hR₁ (le_max_left R₁ R₂) 2
  have hsq₂ : R₂ ^ 2 ≤ (max R₁ R₂) ^ 2 :=
    pow_le_pow_left₀ hR₂ (le_max_right R₁ R₂) 2
  have hK_nn : 0 ≤ (∑ i : Fin N, ∑ j : Fin N,
      ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re := (hK N s b u).1
  have hL_nn : 0 ≤ (∑ i : Fin N, ∑ j : Fin N,
      ⟪u i, L (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re := (hL N s b u).1
  have hlhs : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, (K + L) (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re =
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re +
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, L (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re := by
    simp only [Pi.add_apply, LinearMap.add_apply, add_apply, inner_add_right,
      Finset.sum_add_distrib, Complex.add_re]
  have hrhs : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, (K + L) (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re =
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re +
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, L (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re := by
    simp only [Pi.add_apply, LinearMap.add_apply, add_apply, inner_add_right,
      Finset.sum_add_distrib, Complex.add_re]
  rw [hlhs, hrhs, mul_add]
  exact add_le_add
    ((hb₁ N s b u).trans (mul_le_mul_of_nonneg_right hsq₁ hK_nn))
    ((hb₂ N s b u).trans (mul_le_mul_of_nonneg_right hsq₂ hL_nn))

/-- Nonnegative real scalar multiples of admissible kernels remain admissible. -/
theorem isAdmissibleKernel_nnreal_smul {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hadm : IsAdmissibleKernel K) (c : ℝ≥0) : IsAdmissibleKernel ((c : ℝ) • K) := by
  intro a
  obtain ⟨R, hR, hb⟩ := hadm a
  refine ⟨R, hR, fun N s b u ↦ ?_⟩
  have h1 : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, ((c : ℝ) • K) (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re =
      (c : ℝ) * (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_apply, ← Complex.coe_smul,
      inner_smul_right, ← Finset.mul_sum]
    rw [Complex.re_ofReal_mul]
  have h2 : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, ((c : ℝ) • K) (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re =
      (c : ℝ) * (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_apply, ← Complex.coe_smul,
      inner_smul_right, ← Finset.mul_sum]
    rw [Complex.re_ofReal_mul]
  rw [h1, h2, mul_left_comm (R ^ 2)]
  exact mul_le_mul_of_nonneg_left (hb N s b u) c.2

end GeneralizedPD

/-! ### Associated scalar kernel and canonical RKHS -/

section ScalarKernel

variable {X A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The associated scalar-valued kernel `\tilde{K}` (`\eqref{eq:2}`) on `X × A × H`, defined by
`\tilde{K}((s, a, u), (t, b, v)) = \langle u, K(s, t)(a^* b) v \rangle_H`. -/
def scalarKernel (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) (p q : X × A × H) : ℂ :=
  ⟪p.2.2, K p.1 q.1 (star p.2.1 * q.2.1) q.2.2⟫_ℂ

/-- Pointwise evaluation formula for `scalarKernel`. -/
@[simp]
theorem scalarKernel_apply (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H)))
    (s t : X) (a b : A) (u v : H) :
    scalarKernel K (s, a, u) (t, b, v) = ⟪u, K s t (star a * b) v⟫_ℂ := by
  rfl

/-- Hermitian symmetry of `scalarKernel K` deduced from `IsGeneralizedPD K` by testing $N = 2$
with scalars $1$ and $i$. -/
theorem isHermitian_scalarKernel {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) : Matrix.IsHermitian (scalarKernel K) := by
  ext p q
  change star (scalarKernel K q p) = scalarKernel K p q
  rw [Complex.star_def]
  have hpp_im : (scalarKernel K p p).im = 0 := by
    simpa [scalarKernel] using (hK 1 (fun _ ↦ p.1) (fun _ ↦ p.2.1) (fun _ ↦ p.2.2)).2.symm
  have hqq_im : (scalarKernel K q q).im = 0 := by
    simpa [scalarKernel] using (hK 1 (fun _ ↦ q.1) (fun _ ↦ q.2.1) (fun _ ↦ q.2.2)).2.symm
  have h1 := hK 2 ![p.1, q.1] ![p.2.1, q.2.1] ![p.2.2, q.2.2]
  have h2 := hK 2 ![p.1, q.1] ![p.2.1, q.2.1] ![p.2.2, Complex.I • q.2.2]
  have him1 : (scalarKernel K p p + scalarKernel K p q + scalarKernel K q p +
      scalarKernel K q q).im = 0 := by
    have hs : (∑ i : Fin 2, ∑ j : Fin 2,
          ⟪(![p.2.2, q.2.2] i : H),
            K (![p.1, q.1] i) (![p.1, q.1] j)
              (star (![p.2.1, q.2.1] i) * ![p.2.1, q.2.1] j) (![p.2.2, q.2.2] j)⟫_ℂ) =
        scalarKernel K p p + scalarKernel K p q + scalarKernel K q p + scalarKernel K q q := by
      simp [Fin.sum_univ_two, scalarKernel, add_assoc]
    rw [← hs]
    exact h1.2.symm
  have him2 : (scalarKernel K p p + Complex.I * scalarKernel K p q +
      (-Complex.I) * scalarKernel K q p + scalarKernel K q q).im = 0 := by
    have hs : (∑ i : Fin 2, ∑ j : Fin 2,
          ⟪(![p.2.2, Complex.I • q.2.2] i : H),
            K (![p.1, q.1] i) (![p.1, q.1] j)
              (star (![p.2.1, q.2.1] i) * ![p.2.1, q.2.1] j)
              (![p.2.2, Complex.I • q.2.2] j)⟫_ℂ) =
        scalarKernel K p p + Complex.I * scalarKernel K p q +
          (-Complex.I) * scalarKernel K q p + scalarKernel K q q := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, scalarKernel, map_smul, inner_smul_left,
        inner_smul_right, Complex.conj_I]
      ring_nf
      simp [Complex.I_sq]
    rw [← hs]
    exact h2.2.symm
  simp only [Complex.add_im, hpp_im, hqq_im, zero_add, add_zero, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_im, zero_mul, one_mul, neg_mul] at him1 him2
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

private lemma finsuppSum_scalarKernel_eq (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H)))
    (f : (X × A × H) →₀ ℂ) :
    (f.sum fun p z ↦ f.sum fun q w ↦ star z * scalarKernel K p q * w) =
      let e := f.support.equivFin.symm
      ∑ i : Fin f.support.card, ∑ j : Fin f.support.card,
        ⟪f (e i).1 • (e i).1.2.2,
          K (e i).1.1 (e j).1.1 (star (e i).1.2.1 * (e j).1.2.1) (f (e j).1 • (e j).1.2.2)⟫_ℂ := by
  classical
  dsimp only
  let e := f.support.equivFin.symm
  have hsum : (f.sum fun p z ↦ f.sum fun q w ↦ star z * scalarKernel K p q * w) =
      ∑ p ∈ f.support, ∑ q ∈ f.support,
        ⟪f p • p.2.2, K p.1 q.1 (star p.2.1 * q.2.1) (f q • q.2.2)⟫_ℂ := by
    simp only [Finsupp.sum, scalarKernel, map_smul, inner_smul_left, inner_smul_right,
      starRingEnd_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hsum, ← Finset.sum_coe_sort f.support]
  refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Finset.sum_coe_sort f.support]
  exact (Equiv.sum_comp e _).symm

/-- For every generalized positive definite kernel $K$, the associated scalar kernel
$\tilde{K}$ is positive semidefinite as a matrix kernel on $X \times \mathfrak{A} \times H$. -/
theorem posSemidef_scalarKernel {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) : Matrix.PosSemidef (scalarKernel K) := by
  refine ⟨isHermitian_scalarKernel hK, fun f ↦ ?_⟩
  rw [finsuppSum_scalarKernel_eq]
  exact hK f.support.card (fun i ↦ (f.support.equivFin.symm i).1.1)
    (fun i ↦ (f.support.equivFin.symm i).1.2.1)
    (fun i ↦ f (f.support.equivFin.symm i).1 • (f.support.equivFin.symm i).1.2.2)

/-- The canonical scalar reproducing kernel Hilbert space $H_{\tilde{K}}$ associated with
$K$ via `TauCeti`'s Kolmogorov construction. -/
abbrev KernelRKHS {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K) :=
  (posSemidef_scalarKernel hK).KolmogorovSpace

/-- The canonical reproducing kernel vector $\tilde{K}_{(t, b, v)} \in H_{\tilde{K}}$. -/
def kernelFeature {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (t : X) (b : A) (v : H) : KernelRKHS hK :=
  let : Fact (TauCeti.positiveDefiniteKernelOperator (scalarKernel K)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_scalarKernel hK)⟩
  RKHS.kerFun (KernelRKHS hK) (t, b, v) 1

/-- Reproducing inner-product identity `\langle \tilde{K}_{(s,a,u)}, \tilde{K}_{(t,b,v)} \rangle =
\langle u, K(s,t)(a^* b) v \rangle_H`. -/
@[simp]
theorem inner_kernelFeature {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (s t : X) (a b : A) (u v : H) :
    ⟪kernelFeature hK s a u, kernelFeature hK t b v⟫_ℂ = ⟪u, K s t (star a * b) v⟫_ℂ := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator (scalarKernel K)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_scalarKernel hK)⟩
  have hsymm : conj (scalarKernel K (t, b, v) (s, a, u)) = scalarKernel K (s, a, u) (t, b, v) := by
    simpa only [starRingEnd_apply] using (isHermitian_scalarKernel hK).apply (s, a, u) (t, b, v)
  rw [kernelFeature, kernelFeature,
    ← RKHS.kernel_inner (KernelRKHS hK) (t, b, v) (s, a, u) (1 : ℂ) 1,
    RKHS.OfKernel.kernel_ofKernel]
  simp only [TauCeti.positiveDefiniteKernelOperator_apply, mul_one, RCLike.inner_apply',
    scalarKernel_apply]
  exact hsymm

/-- Pointwise function evaluation of `\tilde{K}_{(t, b, v)}` at `(s, a, u)` (`\eqref{eq:a4}`). -/
@[simp]
theorem kernelFeature_coe_apply {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (s t : X) (a b : A) (u v : H) :
    (kernelFeature hK t b v : X × A × H → ℂ) (s, a, u) = ⟪u, K s t (star a * b) v⟫_ℂ := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator (scalarKernel K)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_scalarKernel hK)⟩
  rw [kernelFeature, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
    TauCeti.positiveDefiniteKernelOperator_apply, mul_one, scalarKernel_apply]

/-- The span of `kernelFeature hK t b v` is dense in `KernelRKHS hK` (`\eqref{eq:a3}`). -/
theorem kernelFeature_dense {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K) :
    (Submodule.span ℂ {η : KernelRKHS hK |
      ∃ (t : X) (b : A) (v : H), kernelFeature hK t b v = η}).topologicalClosure = ⊤ := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator (scalarKernel K)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_scalarKernel hK)⟩
  have hspan :
      Submodule.span ℂ
          {y | ∃ (p : X × A × H) (z : ℂ), RKHS.kerFun (KernelRKHS hK) p z = y} =
        Submodule.span ℂ {η : KernelRKHS hK |
          ∃ (t : X) (b : A) (v : H), kernelFeature hK t b v = η} := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro y ⟨⟨t, b, v⟩, z, rfl⟩
      have hfeature :
          RKHS.kerFun (KernelRKHS hK) (t, b, v) z =
            z • RKHS.kerFun (KernelRKHS hK) (t, b, v) 1 := by
        rw [← map_smul]
        simp
      rw [hfeature]
      exact Submodule.smul_mem _ z (Submodule.subset_span ⟨t, b, v, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro y ⟨t, b, v, rfl⟩
      exact Submodule.subset_span ⟨(t, b, v), 1, rfl⟩
  have hdense := RKHS.kerFun_dense (H := KernelRKHS hK)
  rw [hspan] at hdense
  exact hdense

/-- Linear combinations of `kernelFeature` vectors have dense range in `KernelRKHS hK`. -/
theorem denseRange_kernelFeatureCombination {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) :
    DenseRange (Finsupp.linearCombination ℂ
      (fun p : X × A × H ↦ kernelFeature hK p.1 p.2.1 p.2.2)) := by
  have hdense : Dense ((Finsupp.linearCombination ℂ
      (fun p : X × A × H ↦ kernelFeature hK p.1 p.2.1 p.2.2)).range :
      Set (KernelRKHS hK)) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    rw [Finsupp.range_linearCombination]
    have hset : Set.range (fun p : X × A × H ↦ kernelFeature hK p.1 p.2.1 p.2.2) =
        {η : KernelRKHS hK | ∃ (t : X) (b : A) (v : H), kernelFeature hK t b v = η} := by
      ext η
      simp
    rw [hset]
    exact kernelFeature_dense hK
  exact hdense

/-- Two vectors in `KernelRKHS hK` agreeing in inner product against all `kernelFeature`
generators are equal. -/
theorem eq_of_inner_kernelFeature_eq {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) {x y : KernelRKHS hK}
    (h : ∀ s a u, ⟪kernelFeature hK s a u, x⟫_ℂ = ⟪kernelFeature hK s a u, y⟫_ℂ) : x = y := by
  have hdense : Dense (Submodule.span ℂ
      {η : KernelRKHS hK | ∃ (t : X) (b : A) (v : H), kernelFeature hK t b v = η} :
      Set (KernelRKHS hK)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (kernelFeature_dense hK)
  have heq : Set.EqOn (fun z : KernelRKHS hK ↦ ⟪z, x⟫_ℂ)
      (fun z : KernelRKHS hK ↦ ⟪z, y⟫_ℂ)
      (Submodule.span ℂ
        {η : KernelRKHS hK | ∃ (t : X) (b : A) (v : H), kernelFeature hK t b v = η}) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hp =>
      obtain ⟨s, a, u, rfl⟩ := hp
      exact h s a u
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [inner_add_left, h₁, h₂]
    | smul _ _ _ h₁ => simp [inner_smul_left, h₁]
  have hcont := Continuous.ext_on hdense
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) heq
  exact ext_inner_left ℂ (congrFun hcont)

/-- Additivity of `kernelFeature` in its Hilbert-space argument `v`. -/
theorem kernelFeature_add_right {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (t : X) (b : A) (v₁ v₂ : H) :
    kernelFeature hK t b (v₁ + v₂) = kernelFeature hK t b v₁ + kernelFeature hK t b v₂ := by
  refine eq_of_inner_kernelFeature_eq hK fun s a u ↦ ?_
  simp [inner_add_right]

/-- $\mathbb{C}$-homogeneity of `kernelFeature` in its Hilbert-space argument `v`. -/
theorem kernelFeature_smul_right {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (t : X) (b : A) (c : ℂ) (v : H) :
    kernelFeature hK t b (c • v) = c • kernelFeature hK t b v := by
  refine eq_of_inner_kernelFeature_eq hK fun s a u ↦ ?_
  simp [inner_smul_right]

/-- Additivity of `kernelFeature` in its algebra argument `b`. -/
theorem kernelFeature_add_mid {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (t : X) (b₁ b₂ : A) (v : H) :
    kernelFeature hK t (b₁ + b₂) v = kernelFeature hK t b₁ v + kernelFeature hK t b₂ v := by
  refine eq_of_inner_kernelFeature_eq hK fun s a u ↦ ?_
  simp [mul_add, inner_add_right]

/-- $\mathbb{C}$-homogeneity of `kernelFeature` in its algebra argument `b`. -/
theorem kernelFeature_smul_mid {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (t : X) (c : ℂ) (b : A) (v : H) :
    kernelFeature hK t (c • b) v = c • kernelFeature hK t b v := by
  refine eq_of_inner_kernelFeature_eq hK fun s a u ↦ ?_
  simp [inner_smul_right]

end ScalarKernel

/-! ### Canonical factorization operators `kernelFactorV` and `kernelRep` -/

section CanonicalFactorization

variable {X A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The canonical bounded operator $V(t) : H \to H_{\tilde{K}}$ sending
$v \mapsto \tilde{K}_{(t, 1, v)}$. -/
def kernelFactorV {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K) (t : X) :
    H →L[ℂ] KernelRKHS hK :=
  LinearMap.mkContinuous
    { toFun v := kernelFeature hK t 1 v
      map_add' := kernelFeature_add_right hK t 1
      map_smul' := kernelFeature_smul_right hK t 1 }
    √‖K t t 1‖
    fun v ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ)]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_kernelFeature, star_one, one_mul]
      calc (⟪v, K t t 1 v⟫_ℂ).re ≤ ‖⟪v, K t t 1 v⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖K t t 1 v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖K t t 1‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((K t t 1).le_opNorm v) (norm_nonneg v)
        _ = ‖K t t 1‖ * ‖v‖ ^ 2 := by ring

/-- Pointwise evaluation `kernelFactorV hK t v = kernelFeature hK t 1 v`. -/
@[simp]
theorem kernelFactorV_apply {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (t : X) (v : H) : kernelFactorV hK t v = kernelFeature hK t 1 v := by
  rfl

/-- Operator norm bound `‖kernelFactorV hK t‖ ≤ √‖K t t 1‖`. -/
theorem opNorm_kernelFactorV_le {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (t : X) : ‖kernelFactorV hK t‖ ≤ √‖K t t 1‖ :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

section CompleteH

variable [CompleteSpace H]

/-- Identity `\eqref{eq:4}`: `V(s)* (\tilde{K}_{(t, a, v)}) = K(s, t)(a) v`. -/
@[simp]
theorem kernelFactorV_adjoint_kernelFeature {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (s t : X) (a : A) (v : H) :
    ((kernelFactorV hK s)†) (kernelFeature hK t a v) = K s t a v := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, kernelFactorV_apply, inner_kernelFeature,
    star_one, one_mul]

/-- Evaluating `(V s)† ∘ V t` yields `K s t 1`. -/
@[simp]
theorem kernelFactorV_adjoint_comp_kernelFactorV {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (s t : X) :
    (kernelFactorV hK s)† ∘L kernelFactorV hK t = K s t 1 := by
  ext v
  simp

/-- Norm identity `‖kernelFactorV hK t‖ ^ 2 = ‖K t t 1‖`. -/
theorem norm_kernelFactorV_sq {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (t : X) : ‖kernelFactorV hK t‖ ^ 2 = ‖K t t 1‖ := by
  rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, kernelFactorV_adjoint_comp_kernelFactorV]

/-- Exact norm identity `‖kernelFactorV hK t‖ = √‖K t t 1‖`. -/
@[simp]
theorem norm_kernelFactorV {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (t : X) : ‖kernelFactorV hK t‖ = √‖K t t 1‖ := by
  have hsq : ‖kernelFactorV hK t‖ ^ 2 = √‖K t t 1‖ ^ 2 :=
    (norm_kernelFactorV_sq hK t).trans (Real.sq_sqrt (norm_nonneg (K t t 1))).symm
  exact (sq_eq_sq₀ (norm_nonneg (kernelFactorV hK t)) (Real.sqrt_nonneg ‖K t t 1‖)).mp hsq

end CompleteH

/-- Squared norm of a finite linear combination of `kernelFeature` vectors in `KernelRKHS hK`. -/
theorem norm_finsupp_kernelFeature_sq {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (f : (X × A × H) →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ
        (fun p : X × A × H ↦ kernelFeature hK p.1 p.2.1 p.2.2) f‖ ^ 2 =
      let e := f.support.equivFin.symm
      (∑ i : Fin f.support.card, ∑ j : Fin f.support.card,
        ⟪f (e i).1 • (e i).1.2.2,
          K (e i).1.1 (e j).1.1 (star (e i).1.2.1 * (e j).1.2.1)
            (f (e j).1 • (e j).1.2.2)⟫_ℂ).re := by
  classical
  dsimp only
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), Finsupp.linearCombination_apply, Finsupp.sum_inner]
  have h1 : (f.sum fun p z ↦
        ⟪z • kernelFeature hK p.1 p.2.1 p.2.2,
          f.sum fun q w ↦ w • kernelFeature hK q.1 q.2.1 q.2.2⟫_ℂ) =
      f.sum fun p z ↦ f.sum fun q w ↦ star z * scalarKernel K p q * w := by
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [Finsupp.inner_sum]
    refine Finsupp.sum_congr fun q _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_kernelFeature, scalarKernel_apply,
      starRingEnd_apply]
    ring
  rw [h1, finsuppSum_scalarKernel_eq]
  dsimp only
  rfl

private lemma norm_finsupp_leftMulFeature_sq {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (a : A) (f : (X × A × H) →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ
        (fun p : X × A × H ↦ kernelFeature hK p.1 (a * p.2.1) p.2.2) f‖ ^ 2 =
      let e := f.support.equivFin.symm
      (∑ i : Fin f.support.card, ∑ j : Fin f.support.card,
        ⟪f (e i).1 • (e i).1.2.2,
          K (e i).1.1 (e j).1.1 (star (a * (e i).1.2.1) * (a * (e j).1.2.1))
            (f (e j).1 • (e j).1.2.2)⟫_ℂ).re := by
  classical
  dsimp only
  let e := f.support.equivFin.symm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), Finsupp.linearCombination_apply, Finsupp.sum_inner]
  have h1 : (f.sum fun p z ↦
        ⟪z • kernelFeature hK p.1 (a * p.2.1) p.2.2,
          f.sum fun q w ↦ w • kernelFeature hK q.1 (a * q.2.1) q.2.2⟫_ℂ) =
      ∑ p ∈ f.support, ∑ q ∈ f.support,
        ⟪f p • p.2.2, K p.1 q.1 (star (a * p.2.1) * (a * q.2.1)) (f q • q.2.2)⟫_ℂ := by
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_kernelFeature, map_smul, inner_smul_left,
      inner_smul_right]
  rw [h1, ← Finset.sum_coe_sort f.support]
  refine congrArg Complex.re ?_
  refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Finset.sum_coe_sort f.support]
  exact (Equiv.sum_comp e _).symm

private lemma leftMulFeature_bound {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K) (a : A) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ f : (X × A × H) →₀ ℂ,
      ‖Finsupp.linearCombination ℂ
          (fun p : X × A × H ↦ kernelFeature hK p.1 (a * p.2.1) p.2.2) f‖ ≤
        R * ‖Finsupp.linearCombination ℂ
          (fun p : X × A × H ↦ kernelFeature hK p.1 p.2.1 p.2.2) f‖ := by
  obtain ⟨R, hR, hb⟩ := hadm a
  refine ⟨R, hR, fun f ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _)), mul_pow,
    norm_finsupp_leftMulFeature_sq hK a f, norm_finsupp_kernelFeature_sq hK f]
  exact hb f.support.card _ _ _

private def kernelRepOp {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (a : A) : KernelRKHS hK →L[ℂ] KernelRKHS hK :=
  (Finsupp.linearCombination ℂ
      (fun p : X × A × H ↦ kernelFeature hK p.1 (a * p.2.1) p.2.2)).extendOfNorm
    (Finsupp.linearCombination ℂ
      (fun p : X × A × H ↦ kernelFeature hK p.1 p.2.1 p.2.2))

private lemma kernelRepOp_apply_kernelFeature {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K) (a : A) (t : X) (b : A) (v : H) :
    kernelRepOp hK a (kernelFeature hK t b v) = kernelFeature hK t (a * b) v := by
  obtain ⟨R, _, hb⟩ := leftMulFeature_bound hK hadm a
  have happ := LinearMap.extendOfNorm_eq (denseRange_kernelFeatureCombination hK) ⟨R, hb⟩
    (Finsupp.single (t, b, v) 1)
  simpa only [kernelRepOp, Finsupp.linearCombination_single, one_smul] using happ

/-- The canonical unital $\ast$-representation $\pi : \mathfrak{A} \to L(H_{\tilde{K}})$
associated with an admissible generalized positive definite kernel $K$. -/
def kernelRep {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (hadm : IsAdmissibleKernel K) : A →⋆ₐ[ℂ] (KernelRKHS hK →L[ℂ] KernelRKHS hK) where
  toFun := kernelRepOp hK
  map_one' := by
    refine ContinuousLinearMap.ext fun η ↦ ?_
    refine (denseRange_kernelFeatureCombination hK).induction_on η
      (isClosed_eq (kernelRepOp hK 1).continuous continuous_id) fun f ↦ ?_
    induction f using Finsupp.induction with
    | zero => simp
    | single_add p z g hp hg ih =>
      simp only [map_add, map_smul, Finsupp.linearCombination_single, one_apply_eq_self] at ih ⊢
      rw [kernelRepOp_apply_kernelFeature hK hadm 1 p.1 p.2.1 p.2.2, one_mul, ih]
  map_mul' a b := by
    refine ContinuousLinearMap.ext fun η ↦ ?_
    refine (denseRange_kernelFeatureCombination hK).induction_on η
      (isClosed_eq (kernelRepOp hK (a * b)).continuous
        ((kernelRepOp hK a).continuous.comp (kernelRepOp hK b).continuous))
      fun f ↦ ?_
    induction f using Finsupp.induction with
    | zero => simp
    | single_add p z g hp hg ih =>
      simp only [map_add, map_smul, Finsupp.linearCombination_single, mul_apply_eq_comp] at ih ⊢
      rw [kernelRepOp_apply_kernelFeature hK hadm (a * b) p.1 p.2.1 p.2.2,
        kernelRepOp_apply_kernelFeature hK hadm b p.1 p.2.1 p.2.2,
        kernelRepOp_apply_kernelFeature hK hadm a p.1 (b * p.2.1) p.2.2, mul_assoc, ih]
  map_zero' := by
    refine ContinuousLinearMap.ext fun η ↦ ?_
    refine (denseRange_kernelFeatureCombination hK).induction_on η
      (isClosed_eq (kernelRepOp hK 0).continuous continuous_const) fun f ↦ ?_
    induction f using Finsupp.induction with
    | zero => simp
    | single_add p z g hp hg ih =>
      simp only [map_add, map_smul, Finsupp.linearCombination_single, zero_apply] at ih ⊢
      have hz : kernelFeature hK p.1 (0 * p.2.1) p.2.2 = 0 := by
        refine eq_of_inner_kernelFeature_eq hK fun s c u ↦ ?_
        simp
      rw [kernelRepOp_apply_kernelFeature hK hadm 0 p.1 p.2.1 p.2.2, hz, ih, smul_zero, add_zero]
  map_add' a b := by
    refine ContinuousLinearMap.ext fun η ↦ ?_
    refine (denseRange_kernelFeatureCombination hK).induction_on η
      (isClosed_eq (kernelRepOp hK (a + b)).continuous
        ((kernelRepOp hK a + kernelRepOp hK b).continuous)) fun f ↦ ?_
    induction f using Finsupp.induction with
    | zero => simp
    | single_add p z g hp hg ih =>
      simp only [map_add, map_smul, Finsupp.linearCombination_single, add_apply] at ih ⊢
      rw [kernelRepOp_apply_kernelFeature hK hadm (a + b) p.1 p.2.1 p.2.2,
        kernelRepOp_apply_kernelFeature hK hadm a p.1 p.2.1 p.2.2,
        kernelRepOp_apply_kernelFeature hK hadm b p.1 p.2.1 p.2.2,
        add_mul, kernelFeature_add_mid, ih, smul_add, add_add_add_comm]
  commutes' c := by
    refine ContinuousLinearMap.ext fun η ↦ ?_
    refine (denseRange_kernelFeatureCombination hK).induction_on η
      (isClosed_eq (kernelRepOp hK (algebraMap ℂ A c)).continuous
        ((algebraMap ℂ (KernelRKHS hK →L[ℂ] KernelRKHS hK) c).continuous)) fun f ↦ ?_
    induction f using Finsupp.induction with
    | zero => simp
    | single_add p z g hp hg ih =>
      simp only [map_add, map_smul, Finsupp.linearCombination_single,
        Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] at ih ⊢
      rw [kernelRepOp_apply_kernelFeature hK hadm (c • 1) p.1 p.2.1 p.2.2, smul_mul_assoc,
        one_mul, kernelFeature_smul_mid, ih]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun η₁ η₂ ↦ ?_
    refine (denseRange_kernelFeatureCombination hK).induction_on η₁
      (isClosed_eq ((continuous_id.inner continuous_const).comp
        (kernelRepOp hK (star a)).continuous)
        (continuous_id.inner continuous_const)) fun f₁ ↦ ?_
    refine (denseRange_kernelFeatureCombination hK).induction_on η₂
      (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner (kernelRepOp hK a).continuous)) fun f₂ ↦ ?_
    induction f₁ using Finsupp.induction with
    | zero => simp
    | single_add p z g hp hg ih =>
      simp only [map_add, map_smul, Finsupp.linearCombination_single, inner_add_left,
        inner_smul_left, ih]
      congr 1
      congr 1
      clear g hp hg ih
      induction f₂ using Finsupp.induction with
      | zero => simp
      | single_add q w h hq hh ih2 =>
        simp only [map_add, map_smul, Finsupp.linearCombination_single, inner_add_right,
          inner_smul_right, ih2]
        congr 1
        congr 1
        rw [kernelRepOp_apply_kernelFeature hK hadm, kernelRepOp_apply_kernelFeature hK hadm,
          inner_kernelFeature, inner_kernelFeature, star_mul, star_star, mul_assoc]

/-- Evaluating `kernelRep hK hadm a` on a generating vector (`\eqref{eq:5}`). -/
@[simp]
theorem kernelRep_apply_kernelFeature {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K) (a : A) (t : X) (b : A) (v : H) :
    kernelRep hK hadm a (kernelFeature hK t b v) = kernelFeature hK t (a * b) v :=
  kernelRepOp_apply_kernelFeature hK hadm a t b v

/-- Identity `π(a) (V(t) v) = \tilde{K}_{(t, a, v)}`. -/
theorem kernelRep_apply_kernelFactorV {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K) (a : A) (t : X) (v : H) :
    kernelRep hK hadm a (kernelFactorV hK t v) = kernelFeature hK t a v := by
  rw [kernelFactorV_apply, kernelRep_apply_kernelFeature, mul_one]

/-- Operator-norm bound for `kernelRep hK hadm a` whenever `a` has quadratic bound `R ≥ 0`. -/
theorem opNorm_kernelRep_le_of_bound {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K) (a : A) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ (N : ℕ) (s : Fin N → X) (b : Fin N → A) (u : Fin N → H),
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re ≤
      R ^ 2 * (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re) :
    ‖kernelRep hK hadm a‖ ≤ R := by
  change ‖kernelRepOp hK a‖ ≤ R
  refine LinearMap.opNorm_extendOfNorm_le (denseRange_kernelFeatureCombination hK) hR fun f ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _)), mul_pow,
    norm_finsupp_leftMulFeature_sq hK a f, norm_finsupp_kernelFeature_sq hK f]
  exact hb f.support.card _ _ _

/-- **Canonical factorization identity**: `V(s)^* \pi(a) V(t) = K(s, t)(a)`. -/
@[simp]
theorem kernelFactorV_adjoint_comp_kernelRep_comp_kernelFactorV
    {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K)
    [CompleteSpace H] (s t : X) (a : A) :
    (kernelFactorV hK s)† ∘L (kernelRep hK hadm a ∘L kernelFactorV hK t) = K s t a := by
  ext v
  simp

end CanonicalFactorization

/-! ### Automatic admissibility and continuity on unital $C^*$-algebras -/

section CStarAlgebra

variable {X A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma cstarAlgebra_admissible_bound {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (a : A) (N : ℕ) (s : Fin N → X) (b : Fin N → A) (u : Fin N → H) :
    (∑ i : Fin N, ∑ j : Fin N,
      ⟪u i, K (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re ≤
    ‖a‖ ^ 2 * (∑ i : Fin N, ∑ j : Fin N,
      ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hle : 0 ≤ algebraMap ℝ A (‖a‖ ^ 2) - star a * a :=
    sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq a)
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hle
  have hpd := (hK N s (fun i ↦ c * b i) u).1
  have hterm (i j : Fin N) :
      star (c * b i) * (c * b j) =
        ((‖a‖ ^ 2 : ℝ) : ℂ) • (star (b i) * b j) - star (a * b i) * (a * b j) := by
    calc star (c * b i) * (c * b j)
        = star (b i) * (star c * c) * b j := by simp [star_mul, mul_assoc]
      _ = star (b i) * (algebraMap ℝ A (‖a‖ ^ 2) - star a * a) * b j := by rw [← hc]
      _ = star (b i) * (algebraMap ℂ A ((‖a‖ ^ 2 : ℝ) : ℂ) - star a * a) * b j := rfl
      _ = ((‖a‖ ^ 2 : ℝ) : ℂ) • (star (b i) * b j) - star (a * b i) * (a * b j) := by
          rw [Algebra.algebraMap_eq_smul_one, mul_sub (star (b i)), sub_mul, mul_smul_comm,
            smul_mul_assoc, mul_one, star_mul]
          simp only [mul_assoc]
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (c * b i) * (c * b j)) (u j)⟫_ℂ).re =
      ‖a‖ ^ 2 * (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re -
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re := by
    simp_rw [hterm, map_sub, map_smul, sub_apply, smul_apply, inner_sub_right, inner_smul_right,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.zero_re, hsum, sub_nonneg] at hpd
  exact hpd

/-- Every generalized positive definite kernel over a unital $C^*$-algebra `A` is
automatically Hilbert-admissible with operator bound `‖a‖`. -/
theorem isAdmissibleKernel_of_cstarAlgebra {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) : IsAdmissibleKernel K := fun a ↦
  ⟨‖a‖, norm_nonneg a, cstarAlgebra_admissible_bound hK a⟩

/-- Over a unital $C^*$-algebra `A`, the canonical representation `kernelRep` is contractive. -/
theorem opNorm_kernelRep_le {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K) (a : A) :
    ‖kernelRep hK (isAdmissibleKernel_of_cstarAlgebra hK) a‖ ≤ ‖a‖ :=
  opNorm_kernelRep_le_of_bound hK (isAdmissibleKernel_of_cstarAlgebra hK) a (norm_nonneg a)
    (cstarAlgebra_admissible_bound hK a)

/-- Automatic continuity of every generalized positive definite kernel over a unital $C^*$-algebra:
`‖K s t a‖ ≤ √‖K s s 1‖ * √‖K t t 1‖ * ‖a‖`. -/
theorem norm_apply_le_of_isGeneralizedPD [CompleteSpace H]
    {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (s t : X) (a : A) :
    ‖K s t a‖ ≤ √‖K s s 1‖ * √‖K t t 1‖ * ‖a‖ := by
  have hadm := isAdmissibleKernel_of_cstarAlgebra hK
  have hfac := kernelFactorV_adjoint_comp_kernelRep_comp_kernelFactorV hK hadm s t a
  rw [← hfac]
  calc ‖(kernelFactorV hK s)† ∘L (kernelRep hK hadm a ∘L kernelFactorV hK t)‖
      ≤ ‖(kernelFactorV hK s)†‖ * ‖kernelRep hK hadm a ∘L kernelFactorV hK t‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖kernelFactorV hK s‖ * (‖kernelRep hK hadm a‖ * ‖kernelFactorV hK t‖) := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ √‖K s s 1‖ * (‖a‖ * √‖K t t 1‖) := by
      refine mul_le_mul (opNorm_kernelFactorV_le hK s)
          (mul_le_mul (opNorm_kernelRep_le hK a) (opNorm_kernelFactorV_le hK t)
            (norm_nonneg (kernelFactorV hK t)) (norm_nonneg a))
          (mul_nonneg (norm_nonneg (kernelRep hK hadm a)) (norm_nonneg (kernelFactorV hK t)))
          (Real.sqrt_nonneg _)
    _ = √‖K s s 1‖ * √‖K t t 1‖ * ‖a‖ := by ring

end CStarAlgebra

/-! ### The cone `KernelSet` (`\mathcal{M}`) over a unital $C^*$-algebra -/

section KernelSet

variable (X A H : Type*) [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Definition 1**: the class $\mathcal{M}$ of bounded generalized positive
definite kernels $K : X \times X \to L(\mathfrak{A}, L(H))$ over a unital $C^*$-algebra
$\mathfrak{A}$. -/
structure KernelSet : Type _ where
  /-- Underlying family of bounded linear maps `X → X → (A →L[ℂ] (H →L[ℂ] H))`. -/
  toFun : X → X → (A →L[ℂ] (H →L[ℂ] H))
  /-- Generalized positive definiteness (`\eqref{eq:a1}`). -/
  isGeneralizedPD' : IsGeneralizedPD fun s t ↦ (toFun s t : A →ₗ[ℂ] (H →L[ℂ] H))

variable {X A H}

namespace KernelSet

/-- Function coercion from `KernelSet X A H` to `X → X → (A →L[ℂ] (H →L[ℂ] H))`. -/
instance instCoeFun : CoeFun (KernelSet X A H) (fun _ ↦ X → X → (A →L[ℂ] (H →L[ℂ] H))) where
  coe K := K.toFun

/-- Injectivity of the function coercion on `KernelSet`. -/
theorem coe_injective :
    Function.Injective (fun K : KernelSet X A H ↦ (K : X → X → (A →L[ℂ] (H →L[ℂ] H)))) := by
  intro K L h
  cases K
  cases L
  congr

/-- Extensionality for `KernelSet`. -/
@[ext]
theorem ext {K L : KernelSet X A H} (h : ∀ s t a, K s t a = L s t a) : K = L :=
  coe_injective (funext fun s ↦ funext fun t ↦ ContinuousLinearMap.ext (h s t))

/-- Underlying family of linear maps of a `KernelSet` kernel. -/
def toLinearKernel (K : KernelSet X A H) : X → X → (A →ₗ[ℂ] (H →L[ℂ] H)) :=
  fun s t ↦ (K s t : A →ₗ[ℂ] (H →L[ℂ] H))

/-- Definitional unfolding of `KernelSet.toLinearKernel`. -/
theorem toLinearKernel_def (K : KernelSet X A H) (s t : X) :
    K.toLinearKernel s t = (K s t : A →ₗ[ℂ] (H →L[ℂ] H)) := by
  rfl

/-- Every `K : KernelSet X A H` satisfies `IsGeneralizedPD K.toLinearKernel`. -/
theorem isGeneralizedPD (K : KernelSet X A H) : IsGeneralizedPD K.toLinearKernel :=
  K.isGeneralizedPD'

/-- Lift any generalized positive definite linear kernel over a unital $C^*$-algebra `A` into
`KernelSet X A H` via automatic continuity. -/
def ofLinear [CompleteSpace H] {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K) :
    KernelSet X A H :=
  ⟨fun s t ↦ (K s t).mkContinuous (√‖K s s 1‖ * √‖K t t 1‖)
      (norm_apply_le_of_isGeneralizedPD hK s t),
    fun N s a u ↦ hK N s a u⟩

/-- Evaluation of `KernelSet.ofLinear` at `(s, t, a)`. -/
@[simp]
theorem ofLinear_apply [CompleteSpace H] {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (s t : X) (a : A) :
    ofLinear hK s t a = K s t a := by
  rfl

/-- Zero kernel in `KernelSet`. -/
instance instZero : Zero (KernelSet X A H) where
  zero := ⟨0, isGeneralizedPD_zero⟩

/-- Evaluation of the zero kernel in `KernelSet`. -/
@[simp]
theorem zero_apply (s t : X) (a : A) : (0 : KernelSet X A H) s t a = 0 := by
  rfl

/-- Sum of two kernels in `KernelSet`. -/
instance instAdd : Add (KernelSet X A H) where
  add K L := ⟨K.toFun + L.toFun, isGeneralizedPD_add K.isGeneralizedPD' L.isGeneralizedPD'⟩

/-- Evaluation of the sum of two kernels in `KernelSet`. -/
@[simp]
theorem add_apply (K L : KernelSet X A H) (s t : X) (a : A) :
    (K + L) s t a = K s t a + L s t a := by
  rfl

/-- Natural-number scalar multiplication on `KernelSet`. -/
instance instSMulNat : SMul ℕ (KernelSet X A H) where
  smul n K :=
    ⟨n • K.toFun, by
      have h : (fun s t ↦ (((n • K.toFun) s t : A →L[ℂ] (H →L[ℂ] H)) : A →ₗ[ℂ] (H →L[ℂ] H))) =
          ((n : ℝ) • K.toLinearKernel) := by
        ext s t a v
        simp only [Pi.smul_apply, LinearMap.smul_apply, toLinearKernel_def, smul_apply]
        exact (Nat.cast_smul_eq_nsmul ℝ n _).symm
      rw [h]
      exact isGeneralizedPD_nnreal_smul K.isGeneralizedPD' (n : ℝ≥0)⟩

/-- Nonnegative real scalar multiplication on `KernelSet`. -/
instance instSMulNNReal : SMul ℝ≥0 (KernelSet X A H) where
  smul c K :=
    ⟨(c : ℝ) • K.toFun, by
      have h : (fun s t ↦
            ((((c : ℝ) • K.toFun) s t : A →L[ℂ] (H →L[ℂ] H)) : A →ₗ[ℂ] (H →L[ℂ] H))) =
          ((c : ℝ) • K.toLinearKernel) :=
        rfl
      rw [h]
      exact isGeneralizedPD_nnreal_smul K.isGeneralizedPD' c⟩

/-- Operator-level evaluation of `ℝ≥0`-scalar multiplication on `KernelSet`. -/
@[simp]
theorem nnreal_smul_apply (c : ℝ≥0) (K : KernelSet X A H) (s t : X) (a : A) :
    (c • K) s t a = (c : ℝ) • K s t a := by
  rfl

/-- `KernelSet X A H` forms an additive commutative monoid. -/
instance instAddCommMonoid : AddCommMonoid (KernelSet X A H) :=
  Function.Injective.addCommMonoid (fun K : KernelSet X A H ↦ (K : X → X → (A →L[ℂ] (H →L[ℂ] H))))
    coe_injective rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `KernelSet X A H` forms a convex cone (`Module ℝ≥0`). -/
instance instModuleNNReal : Module ℝ≥0 (KernelSet X A H) :=
  Function.Injective.module ℝ≥0
    { toFun K := (K : X → X → (A →L[ℂ] (H →L[ℂ] H)))
      map_zero' := rfl
      map_add' _ _ := rfl }
    coe_injective
    fun _ _ ↦ rfl

/-- The canonical scalar RKHS $H_{\tilde{K}}$ for `K : KernelSet X A H`. -/
abbrev rkhs (K : KernelSet X A H) :=
  KernelRKHS K.isGeneralizedPD

/-- Canonical feature vector in `K.rkhs`. -/
def feature (K : KernelSet X A H) (t : X) (b : A) (v : H) : K.rkhs :=
  kernelFeature K.isGeneralizedPD t b v

/-- Definitional unfolding of `KernelSet.feature`. -/
theorem feature_def (K : KernelSet X A H) (t : X) (b : A) (v : H) :
    K.feature t b v = kernelFeature K.isGeneralizedPD t b v := by
  rfl

/-- Inner product of canonical feature vectors in `K.rkhs`. -/
@[simp]
theorem inner_feature (K : KernelSet X A H) (s t : X) (a b : A) (u v : H) :
    ⟪K.feature s a u, K.feature t b v⟫_ℂ = ⟪u, K s t (star a * b) v⟫_ℂ :=
  inner_kernelFeature K.isGeneralizedPD s t a b u v

/-- Canonical factorization operator `V_K(t) : H →L[ℂ] K.rkhs`. -/
def factorV (K : KernelSet X A H) (t : X) : H →L[ℂ] K.rkhs :=
  kernelFactorV K.isGeneralizedPD t

/-- Definitional unfolding of `KernelSet.factorV`. -/
theorem factorV_def (K : KernelSet X A H) (t : X) :
    K.factorV t = kernelFactorV K.isGeneralizedPD t := by
  rfl

/-- Evaluation `K.factorV t v = K.feature t 1 v`. -/
@[simp]
theorem factorV_apply (K : KernelSet X A H) (t : X) (v : H) :
    K.factorV t v = K.feature t 1 v := by
  rfl

/-- Canonical unital $\ast$-representation `\pi_K : A →⋆ₐ[ℂ] (K.rkhs →L[ℂ] K.rkhs)`. -/
def rep (K : KernelSet X A H) : A →⋆ₐ[ℂ] (K.rkhs →L[ℂ] K.rkhs) :=
  kernelRep K.isGeneralizedPD (isAdmissibleKernel_of_cstarAlgebra K.isGeneralizedPD)

/-- Definitional unfolding of `KernelSet.rep`. -/
theorem rep_def (K : KernelSet X A H) :
    K.rep = kernelRep K.isGeneralizedPD (isAdmissibleKernel_of_cstarAlgebra K.isGeneralizedPD) := by
  rfl

/-- Action of `K.rep a` on a feature vector `K.feature t b v`. -/
@[simp]
theorem rep_apply_feature (K : KernelSet X A H) (a : A) (t : X) (b : A) (v : H) :
    K.rep a (K.feature t b v) = K.feature t (a * b) v :=
  kernelRep_apply_kernelFeature _ _ a t b v

/-- Action of `K.rep a` on `K.factorV t v`. -/
theorem rep_apply_factorV (K : KernelSet X A H) (a : A) (t : X) (v : H) :
    K.rep a (K.factorV t v) = K.feature t a v :=
  kernelRep_apply_kernelFactorV _ _ a t v

/-- Factorization identity `(K.factorV s)† ∘L K.rep a ∘L K.factorV t = K s t a`. -/
@[simp]
theorem factorV_adjoint_comp_rep_comp_factorV [CompleteSpace H] (K : KernelSet X A H)
    (s t : X) (a : A) :
    (K.factorV s)† ∘L (K.rep a ∘L K.factorV t) = K s t a :=
  kernelFactorV_adjoint_comp_kernelRep_comp_kernelFactorV _ _ s t a

/-- Adjoint action `(K.factorV s)† (K.feature t a v) = K s t a v`. -/
@[simp]
theorem factorV_adjoint_feature [CompleteSpace H] (K : KernelSet X A H)
    (s t : X) (a : A) (v : H) :
    ((K.factorV s)†) (K.feature t a v) = K s t a v :=
  kernelFactorV_adjoint_kernelFeature K.isGeneralizedPD s t a v

/-- Span of `K.feature t b v` is dense in `K.rkhs`. -/
theorem feature_dense (K : KernelSet X A H) :
    (Submodule.span ℂ {η : K.rkhs |
      ∃ (t : X) (b : A) (v : H), K.feature t b v = η}).topologicalClosure = ⊤ :=
  kernelFeature_dense K.isGeneralizedPD

/-- Linear combinations of `K.feature` have dense range in `K.rkhs`. -/
theorem denseRange_featureCombination (K : KernelSet X A H) :
    DenseRange (Finsupp.linearCombination ℂ
      (fun p : X × A × H ↦ K.feature p.1 p.2.1 p.2.2)) :=
  denseRange_kernelFeatureCombination K.isGeneralizedPD

end KernelSet

end KernelSet

end Papers.arxiv_2505_21037

end
