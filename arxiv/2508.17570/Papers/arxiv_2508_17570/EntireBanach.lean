module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kutzschebauch, Tran Nam Son, Pham Duy
   Vinh (arXiv metadata: Pham Duy Vin), "On the injectivity of evaluation maps induced by
   polynomials on certain algebras", arXiv:2508.17570v1, https://arxiv.org/abs/2508.17570v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EntireCalculus
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Papers.arxiv_2508_17570.BaseFields
public import Papers.arxiv_2508_17570.MatrixAlgebras
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import TauCeti.Analysis.Complex.Conformal.EntireInjection

/-!
# Endomorphism Algebras, Injective Entire Functions, and Complex Banach Algebras

This module formalizes the concluding results of Section 4 of `arXiv:2508.17570v1`:

1. Block-matrix algebra isomorphisms $\mathcal{A} \simeq \mathrm{M}_2(\mathcal{A})$ for module
   endomorphism rings $\mathrm{End}_R(M)$ when $M \simeq_R M \oplus M$ and for bounded linear
   operator algebras $B(X)$ when $X \simeq X \oplus X$, instantiated on the countable-rank free
   module $\mathbb{N} \to_0 R$, arbitrary modules $X$ admitting an infinite basis
   `Module.Basis ι R X`, and arbitrary infinite-dimensional real and complex Hilbert spaces $H$ via
   $H \simeq_L H \times H$, as well as direct products of algebras and Wedderburn–Artin semisimple
   algebras (`WedderburnAlgebraPresentation`, `SplitWedderburnAlgebraPresentation`), to deduce
   non-injectivity of $\mathrm{eva}_{f,A}$ for $\deg f > 1$ whenever $A$ contains a (possibly
   non-central) real closed or algebraically closed subfield $K$.
2. The complex-analytic characterization that every injective entire function
   $f : \mathbb{C} \to \mathbb{C}$ is affine linear ($f(z) = a z + b$ with $a \ne 0$).
3. Power-series functional calculus $\mathrm{eva}_{f,\mathcal{A}}(\alpha) = \sum_{i=0}^\infty a_i
   \alpha^i$ for entire functions on unital associative complex Banach algebras $\mathcal{A}$,
   proving global absolute convergence, compatibility with `polyEval` and scalar embeddings, and
   that injectivity of $\mathrm{eva}_{f,\mathcal{A}}$ forces $f$ to be affine linear.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_17570.endRingEquivMatrixTwo`,
  `Papers.arxiv_2508_17570.endAlgEquivMatrixTwo`,
  `Papers.arxiv_2508_17570.boundedOpAlgEquivMatrixTwo`: $2 \times 2$ block-matrix ring and
  algebra equivalences $\mathrm{End}_R(M) \simeq \mathrm{M}_2(\mathrm{End}_R(M))$ for
  $M \simeq_R M \times M$ and $(X \to_L X) \simeq_\mathbb{K} \mathrm{M}_2(X \to_L X)$ for
  $X \simeq_L X \times X$.
- `Papers.arxiv_2508_17570.evenOddFinsuppLinearEquiv`,
  `Papers.arxiv_2508_17570.endFinsuppAlgEquivMatrixTwo`,
  `Papers.arxiv_2508_17570.not_polyEval_endFinsupp_injective_of_isRealClosed`,
  `Papers.arxiv_2508_17570.not_polyEval_endFinsupp_injective_of_isAlgClosed`: parity splitting on
  $\mathbb{N} \to_0 R$ and non-injectivity of polynomial evaluation on
  $\mathrm{End}_F(\mathbb{N} \to_0 F)$.
- `Papers.arxiv_2508_17570.exists_linearEquiv_prod_self_of_infinite_basis`,
  `Papers.arxiv_2508_17570.exists_endRingEquiv_matrixTwo_of_infinite_basis`,
  `Papers.arxiv_2508_17570.exists_endAlgEquiv_matrixTwo_of_infinite_basis`,
  `Papers.arxiv_2508_17570.not_polyEval_end_injective_of_infinite_basis_of_isRealClosed`,
  `Papers.arxiv_2508_17570.not_polyEval_end_injective_of_infinite_basis_of_isAlgClosed`:
  $X \simeq_R X \times X$, $\mathrm{End}_R(X) \simeq \mathrm{M}_2(\mathrm{End}_R(X))$, and
  non-injectivity of polynomial evaluation on $\mathrm{End}_F(X)$ for any module $X$ with an
  infinite basis `Module.Basis ι R X`.
- `Papers.arxiv_2508_17570.not_polyEval_pi_injective_of_exists`,
  `Papers.arxiv_2508_17570.not_polyEval_semisimple_of_wedderburn_block_of_isRealClosed`,
  `Papers.arxiv_2508_17570.not_polyEval_semisimple_of_wedderburn_block_of_isAlgClosed`,
  `Papers.arxiv_2508_17570.not_polyEval_semisimple_of_isAlgClosed`: non-injectivity of polynomial
  evaluation on direct products of algebras and Wedderburn–Artin semisimple algebras.
- `Papers.arxiv_2508_17570.exists_continuousLinearEquiv_prod_self_of_infiniteDimensional`,
  `Papers.arxiv_2508_17570.exists_algEquiv_matrixTwo_boundedOp_of_infiniteDimensional`,
  `Papers.arxiv_2508_17570.not_polyEval_boundedOp_real_injective_of_infiniteDimensional`,
  `Papers.arxiv_2508_17570.not_polyEval_boundedOp_complex_injective_of_infiniteDimensional`,
  `Papers.arxiv_2508_17570.not_polyEval_boundedOp_real_of_complex_infiniteDimensional`:
  $H \simeq_L H \times H$, $B(H) \simeq \mathrm{M}_2(B(H))$, and non-injectivity of polynomial
  evaluation on $B(H)$ for arbitrary infinite-dimensional real and complex Hilbert spaces $H$.
- `Papers.arxiv_2508_17570.exists_affine_of_differentiable_of_injective`,
  `Papers.arxiv_2508_17570.differentiable_injective_iff_exists_affine`: every injective entire
  function on $\mathbb{C}$ has the form $z \mapsto a z + b$ with $a \ne 0$.
- `Papers.arxiv_2508_17570.entireCoeff`, `Papers.arxiv_2508_17570.entireEval`,
  `Papers.arxiv_2508_17570.summable_norm_entireCoeff_smul_pow`,
  `Papers.arxiv_2508_17570.hasSum_entireEval`,
  `Papers.arxiv_2508_17570.entireEval_polynomial_eq_polyEval`,
  `Papers.arxiv_2508_17570.entireEval_algebraMap`: Taylor coefficients, entire power-series
  evaluation on unital complex Banach algebras, absolute convergence, and compatibility with
  polynomials and scalar elements.
- `Papers.arxiv_2508_17570.exists_affine_of_entireEval_injective`,
  `Papers.arxiv_2508_17570.entireEval_injective_iff_exists_affine`,
  `Papers.arxiv_2508_17570.complexTwoHilbertOp_noncommutative_banach_benchmark`,
  `Papers.arxiv_2508_17570.complexSeqHilbertOp_benchmark`,
  `Papers.arxiv_2508_17570.realSeqHilbertOp_benchmark`,
  `Papers.arxiv_2508_17570.complexSeqHilbertOp_real_noncentral_benchmark`: characterization of
  injective entire evaluation maps on nontrivial complex Banach algebras and concrete
  operator-algebra benchmarks on $\mathbb{C}^2$, $\ell^2(\mathbb{N}, \mathbb{C})$, and
  $\ell^2(\mathbb{N}, \mathbb{R})$.

## Source correspondence

- Section 4, prose following `\label{lem}` (line 425):
  `not_polyEval_injective_of_algEquiv_matrix_of_isRealClosed`,
  `not_polyEval_injective_of_algEquiv_matrix_of_isAlgClosed`, `endRingEquivMatrixTwo`,
  `endAlgEquivMatrixTwo`, `boundedOpAlgEquivMatrixTwo`, `evenOddFinsuppLinearEquiv`,
  `endFinsuppAlgEquivMatrixTwo`, `not_polyEval_endFinsupp_injective_of_isRealClosed`,
  `not_polyEval_endFinsupp_injective_of_isAlgClosed`,
  `exists_linearEquiv_prod_self_of_infinite_basis`,
  `exists_endRingEquiv_matrixTwo_of_infinite_basis`,
  `exists_endAlgEquiv_matrixTwo_of_infinite_basis`,
  `not_polyEval_end_injective_of_infinite_basis_of_isRealClosed`,
  `not_polyEval_end_injective_of_infinite_basis_of_isAlgClosed`,
  `not_polyEval_pi_injective_of_exists`,
  `not_polyEval_semisimple_of_wedderburn_block_of_isRealClosed`,
  `not_polyEval_semisimple_of_wedderburn_block_of_isAlgClosed`,
  `not_polyEval_semisimple_of_isAlgClosed`,
  `exists_continuousLinearEquiv_prod_self_of_infiniteDimensional`,
  `exists_algEquiv_matrixTwo_boundedOp_of_infiniteDimensional`,
  `not_polyEval_boundedOp_real_injective_of_infiniteDimensional`,
  `not_polyEval_boundedOp_complex_injective_of_infiniteDimensional`,
  `not_polyEval_boundedOp_real_of_complex_infiniteDimensional`.
- Section 4, entire functions on $\mathbb{C}$ (lines 454–462):
  `exists_affine_of_differentiable_of_injective`, `differentiable_injective_iff_exists_affine`.
- Section 4, entire evaluation on complex unital Banach algebras (lines 463–475):
  `entireCoeff`, `entireEval`, `norm_entireCoeff_le_of_forall_mem_sphere_norm_le`,
  `summable_norm_entireCoeff_smul_pow`, `summable_entireCoeff_smul_pow`, `hasSum_entireEval`,
  `entireEval_polynomial_eq_polyEval`, `entireEval_affine_eq`, `entireEval_affine_bijective`,
  `entireEval_complex_eq`, `entireEval_algebraMap`,
  `entireEval_complex_injective_of_entireEval_injective`, `exists_affine_of_entireEval_injective`,
  `entireEval_injective_iff_exists_affine`, `complexTwoHilbertOp_noncommutative_banach_benchmark`,
  `complexTwoHilbertOp_banach_entireEval_benchmark`, `complexSeqHilbertOp_benchmark`,
  `realSeqHilbertOp_benchmark`, `complexSeqHilbertOp_real_noncentral_benchmark`.

## Formalization notes

None (the standard nontriviality hypothesis `Nontrivial A` on the unital Banach algebra is made
explicit so that the zero algebra, where every map is trivially injective, is excluded).
-/

public section

open scoped Topology

namespace Papers.arxiv_2508_17570

/-! ### Self-square modules, operator algebras, and $\mathrm{M}_2$ block isomorphisms -/

section SelfSquareAlgebras

private def ringEquivMatrixTwoOfSplit {A : Type*} [Semiring A]
    (p q : Fin 2 → A) (hpq : ∀ i j : Fin 2, p i * q j = if i = j then 1 else 0)
    (hsum : ∑ k : Fin 2, q k * p k = 1) :
    A ≃+* Matrix (Fin 2) (Fin 2) A where
  toFun a := Matrix.of fun i j ↦ p i * a * q j
  invFun B := ∑ i : Fin 2, ∑ j : Fin 2, q i * B i j * p j
  left_inv a := by
    have h1 : (∑ i : Fin 2, ∑ j : Fin 2, q i * (p i * a * q j) * p j) =
        (∑ i : Fin 2, q i * p i) * a * (∑ j : Fin 2, q j * p j) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_assoc]
    simpa [hsum] using h1
  right_inv B := by
    ext i j
    simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · have hpi : p i * q i = 1 := by simp [hpq]
        have hpj : p j * q j = 1 := by simp [hpq]
        calc
          p i * (q i * B i j * p j) * q j = (p i * q i) * B i j * (p j * q j) := by
            simp only [mul_assoc]
          _ = B i j := by rw [hpi, hpj, one_mul, mul_one]
      · intro s _ hsj
        have hps : p s * q j = 0 := by simp [hpq, hsj]
        calc
          p i * (q i * B i s * p s) * q j = p i * (q i * B i s * (p s * q j)) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hps, mul_zero, mul_zero]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    · intro r _ hri
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hpr : p i * q r = 0 := by simp [hpq, Ne.symm hri]
      calc
        p i * (q r * B r s * p s) * q j = (p i * q r) * (B r s * p s * q j) := by
          simp only [mul_assoc]
        _ = 0 := by rw [hpr, zero_mul]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  map_mul' a b := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have hmid : ∑ k : Fin 2, (p i * a * q k) * (p k * b * q j) =
        p i * a * (∑ k : Fin 2, q k * p k) * b * q j := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_assoc]
    rw [hmid, hsum, mul_one]
    simp only [mul_assoc]
  map_add' a b := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, add_mul]

private def algEquivMatrixTwoOfSplit {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (p q : Fin 2 → A) (hpq : ∀ i j : Fin 2, p i * q j = if i = j then 1 else 0)
    (hsum : ∑ k : Fin 2, q k * p k = 1) :
    A ≃ₐ[R] Matrix (Fin 2) (Fin 2) A :=
  { ringEquivMatrixTwoOfSplit p q hpq hsum with
    commutes' := fun c ↦ by
      ext i j
      simp only [ringEquivMatrixTwoOfSplit, Equiv.toFun_as_coe, RingEquiv.toEquiv_eq_coe,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
      calc
        p i * algebraMap R A c * q j = algebraMap R A c * (p i * q j) := by
          rw [← Algebra.commutes c (p i), mul_assoc]
        _ = if i = j then algebraMap R A c else 0 := by
          rw [hpq]
          split_ifs <;> simp }

private def prodLinearProj {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    Fin 2 → (M × M →ₗ[R] M)
  | 0 => LinearMap.fst R M M
  | 1 => LinearMap.snd R M M

private def prodLinearInj {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    Fin 2 → (M →ₗ[R] M × M)
  | 0 => LinearMap.inl R M M
  | 1 => LinearMap.inr R M M

/-- Any $R$-linear isomorphism $e : M \simeq_R M \times M$ over an arbitrary (possibly
non-commutative) semiring $R$ induces a ring isomorphism
$\mathrm{End}_R(M) \simeq \mathrm{M}_2(\mathrm{End}_R(M))$. -/
def endRingEquivMatrixTwo {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] M × M) :
    Module.End R M ≃+* Matrix (Fin 2) (Fin 2) (Module.End R M) :=
  ringEquivMatrixTwoOfSplit
    (fun i ↦ (prodLinearProj i).comp e.toLinearMap)
    (fun j ↦ e.symm.toLinearMap.comp (prodLinearInj j))
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext x <;>
        simp [prodLinearProj, prodLinearInj])
    (by
      ext x
      simp only [Fin.sum_univ_two, LinearMap.add_apply, mul_apply_eq_comp,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, one_apply_eq_self, prodLinearProj,
        prodLinearInj, LinearMap.fst_apply, LinearMap.inl_apply, LinearMap.snd_apply,
        LinearMap.inr_apply]
      rw [← map_add e.symm]
      have hpair : ((e x).1, (0 : M)) + ((0 : M), (e x).2) = e x := by
        ext <;> simp
      rw [hpair, e.symm_apply_apply])

@[simp, grind =]
lemma endRingEquivMatrixTwo_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] M × M) (T : Module.End R M) (i j : Fin 2) :
    endRingEquivMatrixTwo e T i j =
      ((if i = 0 then LinearMap.fst R M M else LinearMap.snd R M M).comp e.toLinearMap) * T *
        (e.symm.toLinearMap.comp (if j = 0 then LinearMap.inl R M M else LinearMap.inr R M M)) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Any $R$-linear isomorphism $e : M \simeq_R M \times M$ induces an $R$-algebra isomorphism
$\mathrm{End}_R(M) \simeq_R \mathrm{M}_2(\mathrm{End}_R(M))$ via $2 \times 2$ block
decomposition. -/
def endAlgEquivMatrixTwo {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] M × M) :
    Module.End R M ≃ₐ[R] Matrix (Fin 2) (Fin 2) (Module.End R M) :=
  algEquivMatrixTwoOfSplit
    (fun i ↦ (prodLinearProj i).comp e.toLinearMap)
    (fun j ↦ e.symm.toLinearMap.comp (prodLinearInj j))
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext x <;>
        simp [prodLinearProj, prodLinearInj])
    (by
      ext x
      simp only [Fin.sum_univ_two, LinearMap.add_apply, mul_apply_eq_comp,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, one_apply_eq_self, prodLinearProj,
        prodLinearInj, LinearMap.fst_apply, LinearMap.inl_apply, LinearMap.snd_apply,
        LinearMap.inr_apply]
      rw [← map_add e.symm]
      have hpair : ((e x).1, (0 : M)) + ((0 : M), (e x).2) = e x := by
        ext <;> simp
      rw [hpair, e.symm_apply_apply])

@[simp, grind =]
lemma endAlgEquivMatrixTwo_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] M × M) (T : Module.End R M) (i j : Fin 2) :
    endAlgEquivMatrixTwo e T i j =
      ((if i = 0 then LinearMap.fst R M M else LinearMap.snd R M M).comp e.toLinearMap) * T *
        (e.symm.toLinearMap.comp (if j = 0 then LinearMap.inl R M M else LinearMap.inr R M M)) := by
  fin_cases i <;> fin_cases j <;> rfl

private def prodContLinearProj {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X]
    [Module 𝕜 X] : Fin 2 → (X × X →L[𝕜] X)
  | 0 => ContinuousLinearMap.fst 𝕜 X X
  | 1 => ContinuousLinearMap.snd 𝕜 X X

private def prodContLinearInj {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X]
    [Module 𝕜 X] : Fin 2 → (X →L[𝕜] X × X)
  | 0 => ContinuousLinearMap.inl 𝕜 X X
  | 1 => ContinuousLinearMap.inr 𝕜 X X

/-- Any bounded linear isomorphism $e : X \simeq_L X \times X$ on a normed space $X$ induces a
$\mathbb{K}$-algebra isomorphism $(X \to_L X) \simeq_\mathbb{K} \mathrm{M}_2(X \to_L X)$ on the
algebra of bounded linear operators. -/
def boundedOpAlgEquivMatrixTwo {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (e : X ≃L[𝕜] X × X) :
    (X →L[𝕜] X) ≃ₐ[𝕜] Matrix (Fin 2) (Fin 2) (X →L[𝕜] X) :=
  algEquivMatrixTwoOfSplit
    (fun i ↦ (prodContLinearProj i).comp e.toContinuousLinearMap)
    (fun j ↦ e.symm.toContinuousLinearMap.comp (prodContLinearInj j))
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext x <;>
        simp [prodContLinearProj, prodContLinearInj])
    (by
      ext x
      simp only [Fin.sum_univ_two, add_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, one_apply_eq_self, prodContLinearProj, prodContLinearInj,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply]
      rw [← map_add e.symm]
      have hpair : ((e x).1, (0 : X)) + ((0 : X), (e x).2) = e x := by
        ext <;> simp
      rw [hpair, e.symm_apply_apply])

@[simp, grind =]
lemma boundedOpAlgEquivMatrixTwo_apply {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (e : X ≃L[𝕜] X × X) (T : X →L[𝕜] X)
    (i j : Fin 2) :
    boundedOpAlgEquivMatrixTwo e T i j =
      ((if i = 0 then ContinuousLinearMap.fst 𝕜 X X else ContinuousLinearMap.snd 𝕜 X X).comp
        e.toContinuousLinearMap) * T *
        (e.symm.toContinuousLinearMap.comp
          (if j = 0 then ContinuousLinearMap.inl 𝕜 X X else ContinuousLinearMap.inr 𝕜 X X)) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- If a nontrivial unital $F$-algebra $A$ containing an embedded real closed $F$-subfield $K$
(not necessarily central in $A$) satisfies $A \simeq_F \mathrm{M}_n(A)$ for some $n \ge 2$, then
$\mathrm{eva}_{f,A}$ is not injective for every $f \in F[X]$ with $\deg f > 1$. -/
theorem not_polyEval_injective_of_algEquiv_matrix_of_isRealClosed {F K A : Type*} [Field F]
    [Field K] [IsRealClosed K] [Algebra F K] [Ring A] [Nontrivial A] [Algebra F A]
    (ι : K →ₐ[F] A) {n : ℕ} (hn : 2 ≤ n) (φ : A ≃ₐ[F] Matrix (Fin n) (Fin n) A)
    {f : Polynomial F} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : A → A) := by
  rw [polyEval_injective_iff_of_algEquiv φ f]
  exact not_polyEval_matrix_subalgebra_injective_of_isRealClosed ι hf hn

/-- If a nontrivial unital $F$-algebra $A$ containing an embedded algebraically closed $F$-subfield
$K$ (in arbitrary characteristic, not necessarily central in $A$) satisfies
$A \simeq_F \mathrm{M}_n(A)$ for some $n \ge 2$, then $\mathrm{eva}_{f,A}$ is not injective for
every $f \in F[X]$ with $\deg f > 1$. -/
theorem not_polyEval_injective_of_algEquiv_matrix_of_isAlgClosed {F K A : Type*} [Field F]
    [Field K] [IsAlgClosed K] [Algebra F K] [Ring A] [Nontrivial A] [Algebra F A]
    (ι : K →ₐ[F] A) {n : ℕ} (hn : 2 ≤ n) (φ : A ≃ₐ[F] Matrix (Fin n) (Fin n) A)
    {f : Polynomial F} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : A → A) := by
  rw [polyEval_injective_iff_of_algEquiv φ f]
  exact not_polyEval_matrix_subalgebra_injective_of_isAlgClosed ι hf hn

/-- Parity bijection $\mathbb{N} \simeq \mathbb{N} \oplus \mathbb{N}$ splitting natural numbers
into even indices $2k$ and odd indices $2k + 1$. -/
def natEvenOddEquiv : ℕ ≃ ℕ ⊕ ℕ where
  toFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  invFun x := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1) x
  left_inv n := by
    dsimp only
    split_ifs with h <;> simp <;> omega
  right_inv x := by
    rcases x with k | k
    · simp
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [hdiv]

/-- Explicit self-square $R$-linear isomorphism
$(\mathbb{N} \to_0 R) \simeq_R (\mathbb{N} \to_0 R) \times (\mathbb{N} \to_0 R)$ on the free module
of countably infinite rank. -/
noncomputable def evenOddFinsuppLinearEquiv (R : Type*) [Semiring R] :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) × (ℕ →₀ R) :=
  (Finsupp.mapDomain.linearEquiv R R natEvenOddEquiv).trans (Finsupp.sumFinsuppLEquivProdFinsupp R)

/-- Explicit $R$-algebra isomorphism
$\mathrm{End}_R(\mathbb{N} \to_0 R) \simeq_R \mathrm{M}_2(\mathrm{End}_R(\mathbb{N} \to_0 R))$ on
the endomorphism ring of the countable-rank free module. -/
noncomputable def endFinsuppAlgEquivMatrixTwo (R : Type*) [CommSemiring R] :
    Module.End R (ℕ →₀ R) ≃ₐ[R] Matrix (Fin 2) (Fin 2) (Module.End R (ℕ →₀ R)) :=
  endAlgEquivMatrixTwo (evenOddFinsuppLinearEquiv R)

private lemma nontrivial_endFinsupp (F : Type*) [Semiring F] [Nontrivial F] :
    Nontrivial (Module.End F (ℕ →₀ F)) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have hv := congrArg (fun T : Module.End F (ℕ →₀ F) ↦ (T (Finsupp.single 0 1)) 0) h
  simp only [one_apply_eq_self, LinearMap.zero_apply, Finsupp.single_eq_same,
    Finsupp.coe_zero, Pi.zero_apply] at hv
  exact one_ne_zero hv

/-- Over any real closed field $F$, for every polynomial $f \in F[X]$ with $\deg f > 1$, the
evaluation map $\mathrm{eva}_{f, \mathrm{End}_F(\mathbb{N} \to_0 F)}$ on the endomorphism algebra
of the countable-rank free vector space is not injective. -/
theorem not_polyEval_endFinsupp_injective_of_isRealClosed {F : Type*} [Field F] [IsRealClosed F]
    {f : Polynomial F} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : Module.End F (ℕ →₀ F) → Module.End F (ℕ →₀ F)) := by
  have _ : Nontrivial (Module.End F (ℕ →₀ F)) := nontrivial_endFinsupp F
  exact not_polyEval_injective_of_algEquiv_matrix_of_isRealClosed
    (Algebra.ofId F (Module.End F (ℕ →₀ F))) (Nat.le_refl 2) (endFinsuppAlgEquivMatrixTwo F) hf

/-- Over any algebraically closed field $F$ (in arbitrary characteristic), for every polynomial
$f \in F[X]$ with $\deg f > 1$, the evaluation map
$\mathrm{eva}_{f, \mathrm{End}_F(\mathbb{N} \to_0 F)}$ is not injective. -/
theorem not_polyEval_endFinsupp_injective_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F]
    {f : Polynomial F} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : Module.End F (ℕ →₀ F) → Module.End F (ℕ →₀ F)) := by
  have _ : Nontrivial (Module.End F (ℕ →₀ F)) := nontrivial_endFinsupp F
  exact not_polyEval_injective_of_algEquiv_matrix_of_isAlgClosed
    (Algebra.ofId F (Module.End F (ℕ →₀ F))) (Nat.le_refl 2) (endFinsuppAlgEquivMatrixTwo F) hf

/-- Any module $X$ over a semiring $R$ admitting an infinite basis indexed by $\iota$ is
$R$-linearly isomorphic to $X \times X$. -/
theorem exists_linearEquiv_prod_self_of_infinite_basis {ι R X : Type*} [Semiring R]
    [AddCommMonoid X] [Module R X] [Infinite ι] (b : Module.Basis ι R X) :
    Nonempty (X ≃ₗ[R] X × X) := by
  have hcard : Cardinal.mk (ι ⊕ ι) = Cardinal.mk ι := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk ι)]
  obtain ⟨e_idx⟩ := Cardinal.eq.mp hcard.symm
  let e_finsupp : (ι →₀ R) ≃ₗ[R] (ι →₀ R) × (ι →₀ R) :=
    (Finsupp.mapDomain.linearEquiv R R e_idx).trans (Finsupp.sumFinsuppLEquivProdFinsupp R)
  exact ⟨b.repr.trans (e_finsupp.trans (b.repr.symm.prodCongr b.repr.symm))⟩

/-- For any module $X$ over a commutative semiring $R$ admitting an infinite basis indexed by
$\iota$, the endomorphism algebra $\mathrm{End}_R(X)$ is $R$-algebra isomorphic to
$\mathrm{M}_2(\mathrm{End}_R(X))$. -/
theorem exists_endAlgEquiv_matrixTwo_of_infinite_basis {ι R X : Type*} [CommSemiring R]
    [AddCommMonoid X] [Module R X] [Infinite ι] (b : Module.Basis ι R X) :
    Nonempty (Module.End R X ≃ₐ[R] Matrix (Fin 2) (Fin 2) (Module.End R X)) := by
  obtain ⟨e⟩ := exists_linearEquiv_prod_self_of_infinite_basis b
  exact ⟨endAlgEquivMatrixTwo e⟩

/-- For any module $X$ over an arbitrary (possibly non-commutative) semiring $R$ admitting an
infinite basis indexed by $\iota$, the endomorphism ring $\mathrm{End}_R(X)$ is ring-isomorphic
to $\mathrm{M}_2(\mathrm{End}_R(X))$. -/
theorem exists_endRingEquiv_matrixTwo_of_infinite_basis {ι R X : Type*} [Semiring R]
    [AddCommMonoid X] [Module R X] [Infinite ι] (b : Module.Basis ι R X) :
    Nonempty (Module.End R X ≃+* Matrix (Fin 2) (Fin 2) (Module.End R X)) := by
  obtain ⟨e⟩ := exists_linearEquiv_prod_self_of_infinite_basis b
  exact ⟨endRingEquivMatrixTwo e⟩

private lemma nontrivial_end_of_infinite_basis {ι F X : Type*} [Semiring F] [Nontrivial F]
    [AddCommMonoid X] [Module F X] [Infinite ι] (b : Module.Basis ι F X) :
    Nontrivial (Module.End F X) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  let i₀ : ι := Classical.arbitrary ι
  have hb : (1 : Module.End F X) (b i₀) = (0 : Module.End F X) (b i₀) :=
    LinearMap.congr_fun h (b i₀)
  simp only [one_apply_eq_self, LinearMap.zero_apply] at hb
  have hrepr := congrArg (fun x ↦ b.repr x i₀) hb
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hrepr
  exact one_ne_zero hrepr

/-- Over any real closed field $F$, for any vector space $X$ with an infinite basis and any
polynomial $f \in F[X]$ with $\deg f > 1$, the evaluation map
$\mathrm{eva}_{f, \mathrm{End}_F(X)}$ is not injective. -/
theorem not_polyEval_end_injective_of_infinite_basis_of_isRealClosed {ι F X : Type*} [Field F]
    [IsRealClosed F] [AddCommGroup X] [Module F X] [Infinite ι] (b : Module.Basis ι F X)
    {f : Polynomial F} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : Module.End F X → Module.End F X) := by
  have _ : Nontrivial (Module.End F X) := nontrivial_end_of_infinite_basis b
  obtain ⟨φ⟩ := exists_endAlgEquiv_matrixTwo_of_infinite_basis b
  exact not_polyEval_injective_of_algEquiv_matrix_of_isRealClosed
    (Algebra.ofId F (Module.End F X)) (Nat.le_refl 2) φ hf

/-- Over any algebraically closed field $F$ (in arbitrary characteristic), for any vector space $X$
with an infinite basis and any polynomial $f \in F[X]$ with $\deg f > 1$, the evaluation map
$\mathrm{eva}_{f, \mathrm{End}_F(X)}$ is not injective. -/
theorem not_polyEval_end_injective_of_infinite_basis_of_isAlgClosed {ι F X : Type*} [Field F]
    [IsAlgClosed F] [AddCommGroup X] [Module F X] [Infinite ι] (b : Module.Basis ι F X)
    {f : Polynomial F} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : Module.End F X → Module.End F X) := by
  have _ : Nontrivial (Module.End F X) := nontrivial_end_of_infinite_basis b
  obtain ⟨φ⟩ := exists_endAlgEquiv_matrixTwo_of_infinite_basis b
  exact not_polyEval_injective_of_algEquiv_matrix_of_isAlgClosed
    (Algebra.ofId F (Module.End F X)) (Nat.le_refl 2) φ hf

/-- If an $F$-algebra $A$ is isomorphic to a direct product $\prod_{i \in \iota} B_i$ of
$F$-algebras and $\mathrm{eva}_{f, B_{i_0}}$ fails to be injective on at least one factor
$B_{i_0}$, then $\mathrm{eva}_{f, A}$ is not injective. -/
theorem not_polyEval_pi_injective_of_exists {F ι A : Type*} {B : ι → Type*} [Field F]
    [Ring A] [Algebra F A] [∀ i, Ring (B i)] [∀ i, Algebra F (B i)]
    (φ : A ≃ₐ[F] (∀ i : ι, B i)) {f : Polynomial F}
    (h : ∃ i₀ : ι, ¬ Function.Injective (polyEval f : B i₀ → B i₀)) :
    ¬ Function.Injective (polyEval f : A → A) := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  rw [polyEval_injective_iff_of_algEquiv φ f]
  intro hinj
  apply hi₀
  intro x y hxy
  let g : B i₀ → (∀ i : ι, B i) := fun z ↦ Function.update (fun _ ↦ (0 : B _)) i₀ z
  have hpi : ∀ (u : ∀ i : ι, B i) (i : ι), (polyEval f u) i = polyEval f (u i) := fun u i ↦
    polyEval_algHom (Pi.evalAlgHom F B i) f u
  have hgx_gy : polyEval f (g x) = polyEval f (g y) := by
    ext i
    rw [hpi (g x) i, hpi (g y) i]
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [g, Function.update_self]
      exact hxy
    · simp only [g, Function.update_of_ne hi]
  have hupdate_eq : g x = g y := hinj hgx_gy
  have hx_eq := congrFun hupdate_eq i₀
  simpa [g] using hx_eq

/-- If a semisimple $F$-algebra $A$ has a Wedderburn–Artin block of matrix size at least $2$
whose underlying division algebra contains an embedded real closed $F$-subfield $K$, then
$\mathrm{eva}_{f,A}$ is not injective for every $f \in F[X]$ with $\deg f > 1$. -/
theorem not_polyEval_semisimple_of_wedderburn_block_of_isRealClosed
    {F K A : Type*} [Field F] [Field K] [IsRealClosed K] [Algebra F K]
    [Ring A] [Algebra F A] [IsSemisimpleRing A] :
    let P := IsSemisimpleRing.wedderburnAlgebraPresentation F A
    ∀ (i₀ : Fin P.blockCount), 2 ≤ P.degree i₀ → (K →ₐ[F] P.divisionRing i₀) →
      ∀ {f : Polynomial F}, 1 < f.natDegree →
        ¬ Function.Injective (polyEval f : A → A) := by
  intro P i₀ hdeg ι f hf
  exact not_polyEval_pi_injective_of_exists P.equiv
    ⟨i₀, not_polyEval_matrix_subalgebra_injective_of_isRealClosed ι hf hdeg⟩

/-- If a semisimple $F$-algebra $A$ has a Wedderburn–Artin block of matrix size at least $2$
whose underlying division algebra contains an embedded algebraically closed $F$-subfield $K$, then
$\mathrm{eva}_{f,A}$ is not injective for every $f \in F[X]$ with $\deg f > 1$. -/
theorem not_polyEval_semisimple_of_wedderburn_block_of_isAlgClosed
    {F K A : Type*} [Field F] [Field K] [IsAlgClosed K] [Algebra F K]
    [Ring A] [Algebra F A] [IsSemisimpleRing A] :
    let P := IsSemisimpleRing.wedderburnAlgebraPresentation F A
    ∀ (i₀ : Fin P.blockCount), 2 ≤ P.degree i₀ → (K →ₐ[F] P.divisionRing i₀) →
      ∀ {f : Polynomial F}, 1 < f.natDegree →
        ¬ Function.Injective (polyEval f : A → A) := by
  intro P i₀ hdeg ι f hf
  exact not_polyEval_pi_injective_of_exists P.equiv
    ⟨i₀, not_polyEval_matrix_subalgebra_injective_of_isAlgClosed ι hf hdeg⟩

/-- Over any algebraically closed field $F$ (in arbitrary characteristic), if $A$ is a
non-commutative finite-dimensional semisimple $F$-algebra, then $\mathrm{eva}_{f,A}$ is not
injective for every polynomial $f \in F[X]$ with $\deg f > 1$. -/
theorem not_polyEval_semisimple_of_isAlgClosed
    {F A : Type*} [Field F] [IsAlgClosed F] [Ring A] [Algebra F A]
    [IsSemisimpleRing A] [FiniteDimensional F A]
    (hnc : ∃ x y : A, x * y ≠ y * x) {f : Polynomial F} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : A → A) := by
  let P := IsSemisimpleRing.splitWedderburnAlgebraPresentation F A
  have hex_deg : ∃ i₀ : Fin P.blockCount, 2 ≤ P.degree i₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨x, y, hxy⟩ := hnc
    apply hxy
    apply P.equiv.injective
    rw [map_mul, map_mul]
    ext i r c
    have hdeg1 : P.degree i = 1 := by
      have hpos : 0 < P.degree i := Nat.pos_of_ne_zero (NeZero.ne (P.degree i))
      have hlt2 : P.degree i < 2 := hlt i
      omega
    have hfin : ∀ a b : Fin (P.degree i), a = b := fun a b ↦ Fin.ext (by omega)
    simp only [Pi.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfin k r, hfin c r, mul_comm]
  obtain ⟨i₀, hi₀⟩ := hex_deg
  exact not_polyEval_pi_injective_of_exists P.equiv
    ⟨i₀, not_polyEval_matrix_injective_of_isAlgClosed hf hi₀⟩

private def lpCongrEquiv (𝕜 : Type*) [NormedField 𝕜] {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun _ : β ↦ 𝕜) 2 where
  toFun f := ⟨fun b ↦ f (e.symm b),
    memℓp_gen (((lp.memℓp f).summable (by norm_num)).comp_injective e.symm.injective)⟩
  invFun g := ⟨fun a ↦ g (e a),
    memℓp_gen (((lp.memℓp g).summable (by norm_num)).comp_injective e.injective)⟩
  left_inv f := lp.ext (funext fun a ↦ by simp)
  right_inv g := lp.ext (funext fun b ↦ by simp)
  map_add' _ _ := lp.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := lp.ext (funext fun _ ↦ rfl)
  norm_map' f := by
    have hr : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hr, lp.norm_eq_tsum_rpow hr]
    exact congrArg (· ^ (1 / (2 : ENNReal).toReal))
      (e.symm.tsum_eq fun a ↦ ‖f a‖ ^ (2 : ENNReal).toReal)

private noncomputable def lpSumContinuousLinearEquiv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (α β : Type*) :
    lp (fun _ : α ⊕ β ↦ 𝕜) 2 ≃L[𝕜] lp (fun _ : α ↦ 𝕜) 2 × lp (fun _ : β ↦ 𝕜) 2 := by
  have hr : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hzero_rpow : (0 : ℝ) ^ (2 : ENNReal).toReal = 0 := Real.zero_rpow (by norm_num)
  let fstL : lp (fun _ : α ⊕ β ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : α ↦ 𝕜) 2 :=
    { toFun := fun f ↦ ⟨fun a ↦ f (Sum.inl a),
        memℓp_gen (((lp.memℓp f).summable hr).comp_injective Sum.inl_injective)⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl) }
  let sndL : lp (fun _ : α ⊕ β ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : β ↦ 𝕜) 2 :=
    { toFun := fun f ↦ ⟨fun b ↦ f (Sum.inr b),
        memℓp_gen (((lp.memℓp f).summable hr).comp_injective Sum.inr_injective)⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl) }
  let fstCLM : lp (fun _ : α ⊕ β ↦ 𝕜) 2 →L[𝕜] lp (fun _ : α ↦ 𝕜) 2 :=
    fstL.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le hr (norm_nonneg f) fun s ↦ ?_
      have hsum_eq : ∑ a ∈ s, ‖(fstL f) a‖ ^ (2 : ENNReal).toReal =
          ∑ x ∈ s.map ⟨Sum.inl, Sum.inl_injective⟩, ‖f x‖ ^ (2 : ENNReal).toReal := by
        rw [Finset.sum_map]
        rfl
      rw [hsum_eq]
      exact lp.sum_rpow_le_norm_rpow hr f _
  let sndCLM : lp (fun _ : α ⊕ β ↦ 𝕜) 2 →L[𝕜] lp (fun _ : β ↦ 𝕜) 2 :=
    sndL.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le hr (norm_nonneg f) fun s ↦ ?_
      have hsum_eq : ∑ b ∈ s, ‖(sndL f) b‖ ^ (2 : ENNReal).toReal =
          ∑ x ∈ s.map ⟨Sum.inr, Sum.inr_injective⟩, ‖f x‖ ^ (2 : ENNReal).toReal := by
        rw [Finset.sum_map]
        rfl
      rw [hsum_eq]
      exact lp.sum_rpow_le_norm_rpow hr f _
  let toCLM : lp (fun _ : α ⊕ β ↦ 𝕜) 2 →L[𝕜]
      lp (fun _ : α ↦ 𝕜) 2 × lp (fun _ : β ↦ 𝕜) 2 :=
    fstCLM.prod sndCLM
  have hinl_eq : ∀ p : lp (fun _ : α ↦ 𝕜) 2,
      Sum.elim (⇑p) (0 : β → 𝕜) = Function.extend (Sum.inl : α → α ⊕ β) p 0 := by
    intro p
    ext x
    rcases x with a | b
    · exact (Sum.inl_injective.extend_apply p 0 a).symm
    · exact (@Function.extend_apply' α (α ⊕ β) 𝕜 Sum.inl p 0 (Sum.inr b) (by simp)).symm
  have hinr_eq : ∀ q : lp (fun _ : β ↦ 𝕜) 2,
      Sum.elim (0 : α → 𝕜) (⇑q) = Function.extend (Sum.inr : β → α ⊕ β) q 0 := by
    intro q
    ext x
    rcases x with a | b
    · exact (@Function.extend_apply' β (α ⊕ β) 𝕜 Sum.inr q 0 (Sum.inl a) (by simp)).symm
    · exact (Sum.inr_injective.extend_apply q 0 b).symm
  have hinl_mem : ∀ p : lp (fun _ : α ↦ 𝕜) 2, Memℓp (Sum.elim (⇑p) (0 : β → 𝕜)) 2 := by
    intro p
    rw [hinl_eq]
    have heq : (fun x : α ⊕ β ↦
        ‖Function.extend (Sum.inl : α → α ⊕ β) p 0 x‖ ^ (2 : ENNReal).toReal) =
        Function.extend (Sum.inl : α → α ⊕ β) (fun a ↦ ‖p a‖ ^ (2 : ENNReal).toReal) 0 := by
      ext x
      rcases x with a | b
      · rw [Sum.inl_injective.extend_apply, Sum.inl_injective.extend_apply]
      · rw [@Function.extend_apply' α (α ⊕ β) 𝕜 Sum.inl p 0 (Sum.inr b) (by simp),
          @Function.extend_apply' α (α ⊕ β) ℝ Sum.inl _ 0 (Sum.inr b) (by simp)]
        change ‖(0 : 𝕜)‖ ^ (2 : ENNReal).toReal = 0
        rw [norm_zero, hzero_rpow]
    exact memℓp_gen (heq ▸ (summable_extend_zero Sum.inl_injective).mpr ((lp.memℓp p).summable hr))
  have hinr_mem : ∀ q : lp (fun _ : β ↦ 𝕜) 2, Memℓp (Sum.elim (0 : α → 𝕜) (⇑q)) 2 := by
    intro q
    rw [hinr_eq]
    have heq : (fun x : α ⊕ β ↦
        ‖Function.extend (Sum.inr : β → α ⊕ β) q 0 x‖ ^ (2 : ENNReal).toReal) =
        Function.extend (Sum.inr : β → α ⊕ β) (fun b ↦ ‖q b‖ ^ (2 : ENNReal).toReal) 0 := by
      ext x
      rcases x with a | b
      · rw [@Function.extend_apply' β (α ⊕ β) 𝕜 Sum.inr q 0 (Sum.inl a) (by simp),
          @Function.extend_apply' β (α ⊕ β) ℝ Sum.inr _ 0 (Sum.inl a) (by simp)]
        change ‖(0 : 𝕜)‖ ^ (2 : ENNReal).toReal = 0
        rw [norm_zero, hzero_rpow]
      · rw [Sum.inr_injective.extend_apply, Sum.inr_injective.extend_apply]
    exact memℓp_gen (heq ▸ (summable_extend_zero Sum.inr_injective).mpr ((lp.memℓp q).summable hr))
  let inlL : lp (fun _ : α ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : α ⊕ β ↦ 𝕜) 2 :=
    { toFun := fun p ↦ ⟨Sum.elim (⇑p) (0 : β → 𝕜), hinl_mem p⟩
      map_add' := fun p₁ p₂ ↦ lp.ext (funext fun x ↦ by
        change Sum.elim (⇑(p₁ + p₂)) (0 : β → 𝕜) x =
          Sum.elim (⇑p₁) (0 : β → 𝕜) x + Sum.elim (⇑p₂) (0 : β → 𝕜) x
        rw [lp.coeFn_add]
        rcases x with a | b <;> simp)
      map_smul' := fun c p ↦ lp.ext (funext fun x ↦ by
        change Sum.elim (⇑(c • p)) (0 : β → 𝕜) x = c • Sum.elim (⇑p) (0 : β → 𝕜) x
        rw [lp.coeFn_smul]
        rcases x with a | b <;> simp) }
  let inrL : lp (fun _ : β ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : α ⊕ β ↦ 𝕜) 2 :=
    { toFun := fun q ↦ ⟨Sum.elim (0 : α → 𝕜) (⇑q), hinr_mem q⟩
      map_add' := fun q₁ q₂ ↦ lp.ext (funext fun x ↦ by
        change Sum.elim (0 : α → 𝕜) (⇑(q₁ + q₂)) x =
          Sum.elim (0 : α → 𝕜) (⇑q₁) x + Sum.elim (0 : α → 𝕜) (⇑q₂) x
        rw [lp.coeFn_add]
        rcases x with a | b <;> simp)
      map_smul' := fun c q ↦ lp.ext (funext fun x ↦ by
        change Sum.elim (0 : α → 𝕜) (⇑(c • q)) x = c • Sum.elim (0 : α → 𝕜) (⇑q) x
        rw [lp.coeFn_smul]
        rcases x with a | b <;> simp) }
  let inlCLM : lp (fun _ : α ↦ 𝕜) 2 →L[𝕜] lp (fun _ : α ⊕ β ↦ 𝕜) 2 :=
    inlL.mkContinuous 1 fun p ↦ by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le hr (norm_nonneg p) ?_
      have heq : (fun x : α ⊕ β ↦ ‖(inlL p) x‖ ^ (2 : ENNReal).toReal) =
          Function.extend (Sum.inl : α → α ⊕ β) (fun a ↦ ‖p a‖ ^ (2 : ENNReal).toReal) 0 := by
        ext x
        rcases x with a | b
        · rw [Sum.inl_injective.extend_apply]
          rfl
        · rw [@Function.extend_apply' α (α ⊕ β) ℝ Sum.inl _ 0 (Sum.inr b) (by simp)]
          change ‖(0 : 𝕜)‖ ^ (2 : ENNReal).toReal = 0
          rw [norm_zero, hzero_rpow]
      rw [heq, tsum_extend_zero Sum.inl_injective, lp.norm_rpow_eq_tsum hr p]
  let inrCLM : lp (fun _ : β ↦ 𝕜) 2 →L[𝕜] lp (fun _ : α ⊕ β ↦ 𝕜) 2 :=
    inrL.mkContinuous 1 fun q ↦ by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le hr (norm_nonneg q) ?_
      have heq : (fun x : α ⊕ β ↦ ‖(inrL q) x‖ ^ (2 : ENNReal).toReal) =
          Function.extend (Sum.inr : β → α ⊕ β) (fun b ↦ ‖q b‖ ^ (2 : ENNReal).toReal) 0 := by
        ext x
        rcases x with a | b
        · rw [@Function.extend_apply' β (α ⊕ β) ℝ Sum.inr _ 0 (Sum.inl a) (by simp)]
          change ‖(0 : 𝕜)‖ ^ (2 : ENNReal).toReal = 0
          rw [norm_zero, hzero_rpow]
        · rw [Sum.inr_injective.extend_apply]
          rfl
      rw [heq, tsum_extend_zero Sum.inr_injective, lp.norm_rpow_eq_tsum hr q]
  let invCLM : lp (fun _ : α ↦ 𝕜) 2 × lp (fun _ : β ↦ 𝕜) 2 →L[𝕜]
      lp (fun _ : α ⊕ β ↦ 𝕜) 2 :=
    inlCLM.comp (ContinuousLinearMap.fst 𝕜 _ _) + inrCLM.comp (ContinuousLinearMap.snd 𝕜 _ _)
  refine ContinuousLinearEquiv.equivOfInverse toCLM invCLM ?_ ?_
  · intro x
    ext i
    rcases i with a | b
    · change x (Sum.inl a) + 0 = x (Sum.inl a)
      exact add_zero _
    · change 0 + x (Sum.inr b) = x (Sum.inr b)
      exact zero_add _
  · rintro ⟨p, q⟩
    ext a
    · change p a + 0 = p a
      exact add_zero _
    · change 0 + q a = q a
      exact zero_add _

private lemma infinite_hilbertBasis_index (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (hinf : ¬ FiniteDimensional 𝕜 H)
    {w : Set H} (b : HilbertBasis w 𝕜 H) : Infinite w := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite w
  let incl : lp (fun _ : w ↦ 𝕜) 2 →ₗ[𝕜] (w → 𝕜) :=
    { toFun := fun f ↦ f
      map_add' := fun f g ↦ lp.coeFn_add f g
      map_smul' := fun c f ↦ lp.coeFn_smul c f }
  have hincl : Function.Injective incl := fun _ _ h ↦ lp.ext h
  have : FiniteDimensional 𝕜 (lp (fun _ : w ↦ 𝕜) 2) :=
    FiniteDimensional.of_injective incl hincl
  exact hinf (FiniteDimensional.of_surjective b.repr.symm.toLinearMap b.repr.symm.surjective)

private lemma nontrivial_boundedOp_of_not_finiteDimensional (𝕜 H : Type*)
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
    (hinf : ¬ FiniteDimensional 𝕜 H) :
    Nontrivial (H →L[𝕜] H) := by
  refine ⟨⟨1, 0, fun h ↦ hinf ?_⟩⟩
  have hsub : Subsingleton H := ⟨fun x y ↦ by
    have hx : x = 0 := by simpa using congrArg (fun T : H →L[𝕜] H ↦ T x) h
    have hy : y = 0 := by simpa using congrArg (fun T : H →L[𝕜] H ↦ T y) h
    rw [hx, hy]⟩
  infer_instance

/-- Every infinite-dimensional real or complex Hilbert space $H$ is linearly homeomorphic
to its direct sum $H \times H$. -/
theorem exists_continuousLinearEquiv_prod_self_of_infiniteDimensional
    (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) :
    Nonempty (H ≃L[𝕜] H × H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  have : Infinite w := infinite_hilbertBasis_index 𝕜 H hinf b
  have hcard : Cardinal.mk (w ⊕ w) = Cardinal.mk w := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk w)]
  obtain ⟨e_idx⟩ := Cardinal.eq.mp hcard.symm
  let e_lp : lp (fun _ : w ↦ 𝕜) 2 ≃L[𝕜] lp (fun _ : w ↦ 𝕜) 2 × lp (fun _ : w ↦ 𝕜) 2 :=
    (lpCongrEquiv 𝕜 e_idx).toContinuousLinearEquiv.trans (lpSumContinuousLinearEquiv 𝕜 w w)
  let eH : H ≃L[𝕜] lp (fun _ : w ↦ 𝕜) 2 := b.repr.toContinuousLinearEquiv
  exact ⟨eH.trans (e_lp.trans (eH.symm.prodCongr eH.symm))⟩

/-- For every infinite-dimensional real or complex Hilbert space $H$, the Banach algebra
$B(H)$ of bounded linear operators on $H$ is algebra-isomorphic to
$\mathrm{M}_2(B(H))$. -/
theorem exists_algEquiv_matrixTwo_boundedOp_of_infiniteDimensional
    (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) :
    Nonempty ((H →L[𝕜] H) ≃ₐ[𝕜] Matrix (Fin 2) (Fin 2) (H →L[𝕜] H)) := by
  obtain ⟨e⟩ := exists_continuousLinearEquiv_prod_self_of_infiniteDimensional 𝕜 H hinf
  exact ⟨boundedOpAlgEquivMatrixTwo e⟩

/-- For any infinite-dimensional real Hilbert space $H$ and any polynomial $f \in \mathbb{R}[X]$
with $\deg f > 1$, the evaluation map $\mathrm{eva}_{f, B(H)}$ on the real Banach algebra $B(H)$
is not injective. -/
theorem not_polyEval_boundedOp_real_injective_of_infiniteDimensional
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) {f : Polynomial ℝ} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : (H →L[ℝ] H) → (H →L[ℝ] H)) := by
  have _ : Nontrivial (H →L[ℝ] H) := nontrivial_boundedOp_of_not_finiteDimensional ℝ H hinf
  obtain ⟨φ⟩ := exists_algEquiv_matrixTwo_boundedOp_of_infiniteDimensional ℝ H hinf
  exact not_polyEval_injective_of_algEquiv_matrix_of_isRealClosed
    (Algebra.ofId ℝ (H →L[ℝ] H)) (Nat.le_refl 2) φ hf

/-- For any infinite-dimensional complex Hilbert space $H$ and any polynomial
$f \in \mathbb{C}[X]$ with $\deg f > 1$, the evaluation map $\mathrm{eva}_{f, B(H)}$ on the
complex Banach algebra $B(H)$ is not injective. -/
theorem not_polyEval_boundedOp_complex_injective_of_infiniteDimensional
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) {f : Polynomial ℂ} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : (H →L[ℂ] H) → (H →L[ℂ] H)) := by
  have _ : Nontrivial (H →L[ℂ] H) := nontrivial_boundedOp_of_not_finiteDimensional ℂ H hinf
  obtain ⟨φ⟩ := exists_algEquiv_matrixTwo_boundedOp_of_infiniteDimensional ℂ H hinf
  exact not_polyEval_injective_of_algEquiv_matrix_of_isAlgClosed
    (Algebra.ofId ℂ (H →L[ℂ] H)) (Nat.le_refl 2) φ hf

/-- For any infinite-dimensional complex Hilbert space $H$, the real Banach algebra
$B_{\mathbb{R}}(H)$ of bounded $\mathbb{R}$-linear operators on $H$ contains $\mathbb{C}$ as a
non-central $\mathbb{R}$-subalgebra and satisfies $B_{\mathbb{R}}(H) \simeq_{\mathbb{R}}
\mathrm{M}_2(B_{\mathbb{R}}(H))$, so $\mathrm{eva}_{f, B_{\mathbb{R}}(H)}$ is not injective
for every $f \in \mathbb{R}[X]$ with $\deg f > 1$. -/
theorem not_polyEval_boundedOp_real_of_complex_infiniteDimensional
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [InnerProductSpace ℂ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {f : Polynomial ℝ} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (polyEval f : (H →L[ℝ] H) → (H →L[ℝ] H)) := by
  have hinfℝ : ¬ FiniteDimensional ℝ H :=
    fun _ ↦ hinf (Module.Finite.of_restrictScalars_finite ℝ ℂ H)
  have _ : Nontrivial (H →L[ℝ] H) := nontrivial_boundedOp_of_not_finiteDimensional ℝ H hinfℝ
  obtain ⟨φ⟩ := exists_algEquiv_matrixTwo_boundedOp_of_infiniteDimensional ℝ H hinfℝ
  let ι : ℂ →ₐ[ℝ] (H →L[ℝ] H) :=
    { toFun := fun z ↦ (z • ContinuousLinearMap.id ℂ H).restrictScalars ℝ
      map_one' := by ext x; simp
      map_mul' := fun z w ↦ by ext x; simp [mul_smul]
      map_zero' := by ext x; simp
      map_add' := fun z w ↦ by ext x; simp [add_smul]
      commutes' := fun r ↦ by
        ext x
        simp only [ContinuousLinearMap.coe_restrictScalars', Algebra.algebraMap_eq_smul_one]
        change ((r • (1 : ℂ)) • ContinuousLinearMap.id ℂ H) x = r • x
        rw [smul_assoc]
        simp }
  exact not_polyEval_injective_of_algEquiv_matrix_of_isAlgClosed ι (Nat.le_refl 2) φ hf

end SelfSquareAlgebras

/-! ### Injective entire functions on $\mathbb{C}$ are affine linear -/

section InjectiveEntireFunctions

/-- Every injective entire function $f : \mathbb{C} \to \mathbb{C}$ is affine linear, i.e., there
exist $a, b \in \mathbb{C}$ with $a \ne 0$ such that $f(z) = a z + b$ for all $z \in \mathbb{C}$. -/
theorem exists_affine_of_differentiable_of_injective {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hinj : Function.Injective f) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, f z = a * z + b := by
  exact hf.exists_eq_mul_add_of_injective hinj

/-- An entire function $f : \mathbb{C} \to \mathbb{C}$ is injective if and only if it is affine
linear with nonzero slope. -/
theorem differentiable_injective_iff_exists_affine {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Function.Injective f ↔ ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, f z = a * z + b := by
  exact hf.injective_iff_exists_eq_mul_add

end InjectiveEntireFunctions

/-! ### Power-series evaluation on complex unital Banach algebras -/

section EntireBanachEvaluation

/-- The $i$-th Taylor coefficient $a_i = \frac{f^{(i)}(0)}{i!}$ of $f : \mathbb{C} \to \mathbb{C}$
at $0$. -/
noncomputable abbrev entireCoeff : (ℂ → ℂ) → ℕ → ℂ := Complex.entireCoeff

lemma entireCoeff_def (f : ℂ → ℂ) (i : ℕ) :
    entireCoeff f i = (i.factorial : ℂ)⁻¹ * iteratedDeriv i f 0 := by
  rw [entireCoeff, Complex.entireCoeff_def, div_eq_inv_mul]

@[simp, grind =]
lemma entireCoeff_zero (f : ℂ → ℂ) : entireCoeff f 0 = f 0 :=
  Complex.entireCoeff_zero_right f

@[simp, grind =]
lemma entireCoeff_one (f : ℂ → ℂ) : entireCoeff f 1 = deriv f 0 :=
  Complex.entireCoeff_one_right f

@[simp]
lemma entireCoeff_polynomial_eval (p : Polynomial ℂ) (i : ℕ) :
    entireCoeff (fun z : ℂ ↦ p.eval z) i = p.coeff i :=
  Complex.entireCoeff_polynomial_eval p i

/-- Power-series evaluation $\mathrm{eva}_{f,A}(\alpha) = \sum_{i=0}^\infty a_i \alpha^i$ of a
complex function $f : \mathbb{C} \to \mathbb{C}$ at $\alpha \in A$ in a normed unital associative
$\mathbb{C}$-algebra $A$ (absolutely convergent on every complex Banach algebra by
`summable_norm_entireCoeff_smul_pow`). -/
noncomputable def entireEval {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (f : ℂ → ℂ) (α : A) : A :=
  ∑' i : ℕ, entireCoeff f i • α ^ i

lemma entireEval_def {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (f : ℂ → ℂ) (α : A) :
    entireEval f α = ∑' i : ℕ, entireCoeff f i • α ^ i := by
  rfl

/-- Cauchy bound on the Taylor coefficients `entireCoeff f i` of an entire function bounded by $M$
on the circle of radius $R > 0$. -/
theorem norm_entireCoeff_le_of_forall_mem_sphere_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R M : ℝ} (hR : 0 < R) (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) (i : ℕ) :
    ‖entireCoeff f i‖ ≤ M / R ^ i := by
  have hcauchy :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hR hf.diffContOnCl hM
  have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr i.factorial_pos
  rw [entireCoeff_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (i.factorial : ℝ)⁻¹ * ‖iteratedDeriv i f 0‖
        ≤ (i.factorial : ℝ)⁻¹ * ((i.factorial : ℝ) * M / R ^ i) :=
      mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfac_pos.le)
    _ = M / R ^ i := by
      rw [mul_div_assoc', inv_mul_cancel_left₀ hfac_pos.ne']

private lemma norm_pow_le_const_mul {A : Type*} [NormedRing A] (α : A) (i : ℕ) :
    ‖α ^ i‖ ≤ max ‖(1 : A)‖ 1 * ‖α‖ ^ i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp only [zero_add, pow_one]
      exact le_mul_of_one_le_left (norm_nonneg α) (le_max_right _ _)
    · calc
        ‖α ^ (m + 2)‖ = ‖α ^ (m + 1) * α‖ := by rw [pow_succ]
        _ ≤ ‖α ^ (m + 1)‖ * ‖α‖ := norm_mul_le _ _
        _ ≤ (max ‖(1 : A)‖ 1 * ‖α‖ ^ (m + 1)) * ‖α‖ :=
          mul_le_mul_of_nonneg_right ih (norm_nonneg α)
        _ = max ‖(1 : A)‖ 1 * ‖α‖ ^ (m + 2) := by rw [mul_assoc, ← pow_succ]

/-- For any entire function $f : \mathbb{C} \to \mathbb{C}$ and any element $\alpha$ of a normed
unital associative $\mathbb{C}$-algebra $A$, the series $\sum_{i=0}^\infty \|a_i \alpha^i\|$
converges. -/
theorem summable_norm_entireCoeff_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (α : A) :
    Summable (fun i : ℕ ↦ ‖entireCoeff f i • α ^ i‖) := by
  let R : ℝ := max 1 (2 * ‖α‖)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_sphere (0 : ℂ) R).bddAbove_image (continuous_norm.comp hf.continuous).continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M := fun z hz ↦
    le_trans (hM₀ (Set.mem_image_of_mem _ hz)) (le_max_left _ _)
  let C₁ : ℝ := max ‖(1 : A)‖ 1
  have hC₁_nonneg : 0 ≤ C₁ := le_trans zero_le_one (le_max_right _ _)
  have hratio_nonneg : 0 ≤ ‖α‖ / R := div_nonneg (norm_nonneg α) hR_pos.le
  have hratio_le : ‖α‖ / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR_pos]
    have h2 : 2 * ‖α‖ ≤ R := le_max_right 1 (2 * ‖α‖)
    linarith
  have hgeom : Summable (fun i : ℕ ↦ (M * C₁) * (1 / 2 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (M * C₁)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hgeom
  calc
    ‖entireCoeff f i • α ^ i‖ ≤ ‖entireCoeff f i‖ * ‖α ^ i‖ := norm_smul_le _ _
    _ ≤ (M / R ^ i) * (C₁ * ‖α‖ ^ i) :=
      mul_le_mul (norm_entireCoeff_le_of_forall_mem_sphere_norm_le hf hR_pos hM_sphere i)
        (norm_pow_le_const_mul α i) (norm_nonneg _) (div_nonneg hM_nonneg (pow_nonneg hR_pos.le i))
    _ = (M * C₁) * (‖α‖ / R) ^ i := by
      rw [div_pow]
      ring
    _ ≤ (M * C₁) * (1 / 2 : ℝ) ^ i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nonneg hratio_le i)
        (mul_nonneg hM_nonneg hC₁_nonneg)

/-- In any unital associative complex Banach algebra $A$, the power series
$\sum_{i=0}^\infty a_i \alpha^i$ of an entire function $f$ is summable for every $\alpha \in A$. -/
theorem summable_entireCoeff_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {f : ℂ → ℂ} (hf : Differentiable ℂ f) (α : A) :
    Summable (fun i : ℕ ↦ entireCoeff f i • α ^ i) :=
  (summable_norm_entireCoeff_smul_pow hf α).of_norm

/-- In any unital associative complex Banach algebra $A$, $\sum_{i=0}^\infty a_i \alpha^i$ converges
to `entireEval f α` for every entire function $f$ and every $\alpha \in A$. -/
theorem hasSum_entireEval {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (α : A) :
    HasSum (fun i : ℕ ↦ entireCoeff f i • α ^ i) (entireEval f α) :=
  (summable_entireCoeff_smul_pow hf α).hasSum

/-- For any complex polynomial $p \in \mathbb{C}[X]$, entire power-series evaluation of
$z \mapsto p(z)$ coincides with `polyEval p`. -/
@[simp]
theorem entireEval_polynomial_eq_polyEval {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (p : Polynomial ℂ) (α : A) :
    entireEval (fun z : ℂ ↦ p.eval z) α = polyEval p α := by
  rw [entireEval_def, polyEval_def, Polynomial.aeval_eq_sum_range,
    tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
  · simp only [entireCoeff_polynomial_eval]
  · intro i hi
    have hgt : p.natDegree < i := by
      by_contra hle
      exact hi (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
    rw [entireCoeff_polynomial_eval, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_smul]

/-- For an affine linear function $f(z) = a z + b$, `entireEval f α` equals
$a \cdot \alpha + b \cdot 1_A$. -/
theorem entireEval_affine_eq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {f : ℂ → ℂ} {a b : ℂ} (hf : ∀ z : ℂ, f z = a * z + b) (α : A) :
    entireEval f α = a • α + algebraMap ℂ A b := by
  let p : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hfeq : f = fun z : ℂ ↦ p.eval z := funext fun z ↦ by simp [p, hf z]
  rw [hfeq, entireEval_polynomial_eq_polyEval]
  simp [p, Algebra.smul_def]

/-- When $f(z) = a z + b$ with $a \ne 0$, `entireEval f` is a bijection on $A$. -/
theorem entireEval_affine_bijective {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {f : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0) (hf : ∀ z : ℂ, f z = a * z + b) :
    Function.Bijective (entireEval f : A → A) := by
  let p : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hfeq : f = fun z : ℂ ↦ p.eval z := funext fun z ↦ by simp [p, hf z]
  have heval : (entireEval f : A → A) = polyEval p :=
    funext fun α ↦ by rw [hfeq, entireEval_polynomial_eq_polyEval]
  rw [heval]
  exact polyEval_linear_bijective ha b

/-- On $\mathbb{C}$ itself, `entireEval f` recovers $f$ for every entire function $f$. -/
theorem entireEval_complex_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    entireEval f z = f z := by
  simpa [entireEval_def, entireCoeff_def] using Complex.taylorSeries_eq_of_entire' 0 z hf

/-- Evaluating an entire function $f$ at a scalar multiple $z \cdot 1_A$ in a normed unital
associative $\mathbb{C}$-algebra $A$ yields $f(z) \cdot 1_A$. -/
theorem entireEval_algebraMap {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    entireEval f (algebraMap ℂ A z) = algebraMap ℂ A (f z) := by
  let φ : ℂ →L[ℂ] A := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (1 : A)
  have hφ : ∀ w : ℂ, φ w = algebraMap ℂ A w := fun w ↦ by
    simp [φ, Algebra.algebraMap_eq_smul_one]
  have hsum_z : HasSum (fun i : ℕ ↦ entireCoeff f i • z ^ i) (f z) := by
    rw [← entireEval_complex_eq hf z]
    exact hasSum_entireEval hf z
  have hsum_A := φ.hasSum hsum_z
  have hterm : (fun i : ℕ ↦ φ (entireCoeff f i • z ^ i)) =
      fun i : ℕ ↦ entireCoeff f i • (algebraMap ℂ A z) ^ i := by
    ext i
    rw [φ.map_smul, hφ, map_pow]
  rw [hterm, hφ] at hsum_A
  exact hsum_A.tsum_eq

/-- If `entireEval f` is injective on a nontrivial normed unital associative $\mathbb{C}$-algebra
$A$ for an entire function $f : \mathbb{C} \to \mathbb{C}$, then $f$ is injective on
$\mathbb{C}$. -/
theorem entireEval_complex_injective_of_entireEval_injective {A : Type*} [NormedRing A]
    [Nontrivial A] [NormedAlgebra ℂ A] {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hinj : Function.Injective (entireEval f : A → A)) :
    Function.Injective f := by
  intro z₁ z₂ hz
  apply (algebraMap ℂ A).injective
  apply hinj
  rw [entireEval_algebraMap hf z₁, entireEval_algebraMap hf z₂, hz]

/-- If $A$ is a nontrivial normed unital associative $\mathbb{C}$-algebra (in particular, any
nontrivial unital complex Banach algebra, where `hasSum_entireEval` guarantees power-series
convergence at every $\alpha \in A$) and $\mathrm{eva}_{f,A}$ associated with an entire function
$f : \mathbb{C} \to \mathbb{C}$ is injective, then $f$ is affine linear ($f(z) = a z + b$ with
$a \ne 0$) and $\mathrm{eva}_{f,A}$ acts as $\alpha \mapsto a \cdot \alpha + b \cdot 1_A$. -/
theorem exists_affine_of_entireEval_injective {A : Type*} [NormedRing A] [Nontrivial A]
    [NormedAlgebra ℂ A] {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hinj : Function.Injective (entireEval f : A → A)) :
    ∃ a b : ℂ, a ≠ 0 ∧ (∀ z : ℂ, f z = a * z + b) ∧
      (∀ α : A, entireEval f α = a • α + algebraMap ℂ A b) := by
  obtain ⟨a, b, ha, hfab⟩ :=
    exists_affine_of_differentiable_of_injective hf
      (entireEval_complex_injective_of_entireEval_injective hf hinj)
  exact ⟨a, b, ha, hfab, entireEval_affine_eq hfab⟩

/-- On any nontrivial normed unital associative $\mathbb{C}$-algebra $A$ (in particular, any
nontrivial unital complex Banach algebra), the evaluation map `entireEval f` of an entire function
$f : \mathbb{C} \to \mathbb{C}$ is injective if and only if $f$ is affine linear with nonzero
slope. -/
theorem entireEval_injective_iff_exists_affine {A : Type*} [NormedRing A] [Nontrivial A]
    [NormedAlgebra ℂ A] {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Function.Injective (entireEval f : A → A) ↔
      ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, f z = a * z + b := by
  refine ⟨fun hinj ↦ ?_, ?_⟩
  · obtain ⟨a, b, ha, hfab, _⟩ := exists_affine_of_entireEval_injective hf hinj
    exact ⟨a, b, ha, hfab⟩
  · rintro ⟨a, b, ha, hfab⟩
    exact (entireEval_affine_bijective ha hfab).injective

end EntireBanachEvaluation

/-! ### Non-commutative complex Hilbert-space operator algebra benchmark -/

section NoncommutativeBanachBenchmark

/-- Bounded $\mathbb{C}$-linear operators on the $2$-dimensional complex Hilbert space
$\mathbb{C}^2$, forming a canonical non-commutative unital complex Banach algebra. -/
abbrev ComplexTwoHilbertOp : Type :=
  EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

/-- Concrete intended-domain verification on the non-commutative complex Banach algebra
$A = B(\mathbb{C}^2)$: $A$ is a complete, nontrivial, non-commutative normed $\mathbb{C}$-algebra on
which `entireEval Complex.exp` fails to be injective while `entireEval (fun z ↦ 2 * z + 1)` is
bijective. -/
theorem complexTwoHilbertOp_noncommutative_banach_benchmark :
    (∃ T S : ComplexTwoHilbertOp, T * S ≠ S * T) ∧
      Differentiable ℂ Complex.exp ∧
      ¬ Function.Injective (entireEval Complex.exp : ComplexTwoHilbertOp → ComplexTwoHilbertOp) ∧
      Function.Bijective
        (entireEval (fun z : ℂ ↦ 2 * z + 1) : ComplexTwoHilbertOp → ComplexTwoHilbertOp) := by
  let p0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let T : ComplexTwoHilbertOp := ContinuousLinearMap.smulRight p1 e0
  let S : ComplexTwoHilbertOp := ContinuousLinearMap.smulRight p0 e1
  have hTS_ne : T * S ≠ S * T := by
    intro heq
    have hv := congrArg (fun L : ComplexTwoHilbertOp ↦ (L e0) 0) heq
    simp [T, S, p0, p1, e0, e1] at hv
  have hexp_not_inj : ¬ Function.Injective
      (entireEval Complex.exp : ComplexTwoHilbertOp → ComplexTwoHilbertOp) := by
    intro hinj
    have hcomplex := entireEval_complex_injective_of_entireEval_injective
      Complex.differentiable_exp hinj
    have heq : Complex.exp (2 * Real.pi * Complex.I) = Complex.exp 0 := by
      rw [Complex.exp_two_pi_mul_I, Complex.exp_zero]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact h2pi (hcomplex heq)
  have haff_bij : Function.Bijective
      (entireEval (fun z : ℂ ↦ 2 * z + 1) : ComplexTwoHilbertOp → ComplexTwoHilbertOp) :=
    entireEval_affine_bijective (a := 2) (b := 1) two_ne_zero (fun _ ↦ rfl)
  exact ⟨⟨T, S, hTS_ne⟩, Complex.differentiable_exp, hexp_not_inj, haff_bij⟩

/-- Explicit unital complex Banach algebra verification on $A = B(\mathbb{C}^2)$: $A$ is
complete and nontrivial, every entire power series converges unconditionally to `entireEval f α` on
$A$, and injectivity of `entireEval f` forces $f$ to be affine linear with nonzero slope. -/
theorem complexTwoHilbertOp_banach_entireEval_benchmark :
    CompleteSpace ComplexTwoHilbertOp ∧
      Nontrivial ComplexTwoHilbertOp ∧
      (∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ α : ComplexTwoHilbertOp,
        HasSum (fun i : ℕ ↦ entireCoeff f i • α ^ i) (entireEval f α)) ∧
      (∀ (f : ℂ → ℂ), Differentiable ℂ f →
        Function.Injective (entireEval f : ComplexTwoHilbertOp → ComplexTwoHilbertOp) →
        ∃ a b : ℂ, a ≠ 0 ∧ (∀ z : ℂ, f z = a * z + b) ∧
          (∀ α : ComplexTwoHilbertOp,
            entireEval f α = a • α + algebraMap ℂ ComplexTwoHilbertOp b)) := by
  have hnt : Nontrivial ComplexTwoHilbertOp := by
    refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
    have hv := congrArg
      (fun L : ComplexTwoHilbertOp ↦ (L (EuclideanSpace.single (0 : Fin 2) 1)) 0) h
    simp at hv
  exact ⟨inferInstance, hnt, fun _ hf α ↦ hasSum_entireEval hf α,
    fun _ hf hinj ↦ exists_affine_of_entireEval_injective hf hinj⟩

/-- The sequence Hilbert space $\ell^2(\mathbb{N}, \mathbb{K})$ is infinite-dimensional over
$\mathbb{K}$ ($\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$). -/
theorem not_finiteDimensional_lp_nat (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  intro hfin
  set d := Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)
  let v : Fin (d + 1) → lp (fun _ : ℕ ↦ 𝕜) 2 := fun i ↦ lp.single 2 (i : ℕ) (1 : 𝕜)
  have hli : LinearIndependent 𝕜 v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ f (i : ℕ)) hc
    rw [lp.coeFn_sum, Finset.sum_apply] at hcoord
    have hsingle : ∑ j : Fin (d + 1), (c j • v j) (i : ℕ) = c i := by
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hji
        have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne (Ne.symm hji)
        simp only [v, lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ hne, smul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hsingle, lp.coeFn_zero, Pi.zero_apply] at hcoord
    exact hcoord
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- Bounded $\mathbb{C}$-linear operators on the separable infinite-dimensional complex Hilbert
space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev ComplexSeqHilbertOp : Type :=
  lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2

/-- Non-vacuity and full functional-analysis benchmark on the infinite-dimensional complex Hilbert
space operator algebra $A = B(\ell^2(\mathbb{N}, \mathbb{C}))$: $\ell^2(\mathbb{N}, \mathbb{C})$
is infinite-dimensional, $A \simeq_{\mathbb{C}} \mathrm{M}_2(A)$, polynomial evaluation
$\mathrm{eva}_{f,A}$ fails to be injective for every $\deg f > 1$, and entire evaluation
$\mathrm{eva}_{f,A}$ is injective only when $f$ is affine linear with nonzero slope. -/
theorem complexSeqHilbertOp_benchmark :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      CompleteSpace ComplexSeqHilbertOp ∧
      Nontrivial ComplexSeqHilbertOp ∧
      Nonempty (ComplexSeqHilbertOp ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ComplexSeqHilbertOp) ∧
      (∀ f : Polynomial ℂ, 1 < f.natDegree →
        ¬ Function.Injective (polyEval f : ComplexSeqHilbertOp → ComplexSeqHilbertOp)) ∧
      (∀ f : ℂ → ℂ, Differentiable ℂ f →
        Function.Injective (entireEval f : ComplexSeqHilbertOp → ComplexSeqHilbertOp) →
        ∃ a b : ℂ, a ≠ 0 ∧ (∀ z : ℂ, f z = a * z + b) ∧
          (∀ α : ComplexSeqHilbertOp,
            entireEval f α = a • α + algebraMap ℂ ComplexSeqHilbertOp b)) := by
  have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := not_finiteDimensional_lp_nat ℂ
  have hnt : Nontrivial ComplexSeqHilbertOp :=
    nontrivial_boundedOp_of_not_finiteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) hinf
  refine ⟨hinf, inferInstance, hnt, ?_, ?_, ?_⟩
  · exact exists_algEquiv_matrixTwo_boundedOp_of_infiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) hinf
  · intro f hf
    exact not_polyEval_boundedOp_complex_injective_of_infiniteDimensional
      (lp (fun _ : ℕ ↦ ℂ) 2) hinf hf
  · intro f hf hinj
    exact exists_affine_of_entireEval_injective hf hinj

/-- Non-vacuity benchmark on the separable infinite-dimensional real Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R})$: $\ell^2(\mathbb{N}, \mathbb{R})$ is infinite-dimensional,
$B(\ell^2(\mathbb{N}, \mathbb{R})) \simeq_{\mathbb{R}} \mathrm{M}_2(B(\ell^2(\mathbb{N},
\mathbb{R})))$, and $\mathrm{eva}_{f, B(\ell^2(\mathbb{N}, \mathbb{R}))}$ is not injective for
every $f \in \mathbb{R}[X]$ with $\deg f > 1$. -/
theorem realSeqHilbertOp_benchmark :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      Nonempty ((lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ≃ₐ[ℝ]
        Matrix (Fin 2) (Fin 2) (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      (∀ f : Polynomial ℝ, 1 < f.natDegree →
        ¬ Function.Injective
          (polyEval f :
            (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) →
              (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))) := by
  have hinf : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := not_finiteDimensional_lp_nat ℝ
  refine ⟨hinf, exists_algEquiv_matrixTwo_boundedOp_of_infiniteDimensional ℝ _ hinf, fun f hf ↦ ?_⟩
  exact not_polyEval_boundedOp_real_injective_of_infiniteDimensional _ hinf hf

/-- Non-vacuity benchmark for the non-central intermediate-field theorem on the real Banach
algebra $B_{\mathbb{R}}(\ell^2(\mathbb{N}, \mathbb{C}))$: viewing $\ell^2(\mathbb{N}, \mathbb{C})$
as a real Hilbert space, multiplication by $i$ fails to commute with entrywise complex
conjugation (so $\mathbb{C}$ embeds as a genuinely non-central $\mathbb{R}$-subalgebra), and
$\mathrm{eva}_{f, B_{\mathbb{R}}(\ell^2(\mathbb{N}, \mathbb{C}))}$ is not injective for every
$f \in \mathbb{R}[X]$ with $\deg f > 1$. -/
theorem complexSeqHilbertOp_real_noncentral_benchmark :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let _ := InnerProductSpace.rclikeToReal ℂ H
    let _ := IsScalarTower.restrictScalars ℝ ℂ H
    (∃ T : H →L[ℝ] H,
      ((Complex.I • ContinuousLinearMap.id ℂ H).restrictScalars ℝ) * T ≠
        T * ((Complex.I • ContinuousLinearMap.id ℂ H).restrictScalars ℝ)) ∧
      (∀ f : Polynomial ℝ, 1 < f.natDegree →
        ¬ Function.Injective (polyEval f : (H →L[ℝ] H) → (H →L[ℝ] H))) := by
  intro H _ _
  have hinf : ¬ FiniteDimensional ℂ H := not_finiteDimensional_lp_nat ℂ
  let conjL : H →ₗ[ℝ] H :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x ↦ by
        change star ((r : ℂ) • x) = (r : ℂ) • star x
        rw [star_smul, Complex.star_def, Complex.conj_ofReal] }
  let conjOp : H →L[ℝ] H :=
    conjL.mkContinuous 1 fun x ↦ by
      rw [one_mul]
      exact (norm_star x).le
  have hnoncomm :
      ((Complex.I • ContinuousLinearMap.id ℂ H).restrictScalars ℝ) * conjOp ≠
        conjOp * ((Complex.I • ContinuousLinearMap.id ℂ H).restrictScalars ℝ) := by
    intro hcomm
    have hv := congrArg (fun L : H →L[ℝ] H ↦ (L (lp.single 2 0 (1 : ℂ))) 0) hcomm
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at hv
    simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply, ContinuousLinearMap.id_apply,
      conjOp, LinearMap.mkContinuous_apply, conjL, LinearMap.coe_mk, AddHom.coe_mk] at hv
    rw [lp.coeFn_smul, Pi.smul_apply, lp.star_apply, lp.star_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply_self] at hv
    simp only [smul_eq_mul, mul_one, star_one, Complex.star_def, Complex.conj_I] at hv
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination hv
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2
  refine ⟨⟨conjOp, hnoncomm⟩, fun f hf ↦ ?_⟩
  exact not_polyEval_boundedOp_real_of_complex_infiniteDimensional H hinf hf

end NoncommutativeBanachBenchmark

end Papers.arxiv_2508_17570

end
