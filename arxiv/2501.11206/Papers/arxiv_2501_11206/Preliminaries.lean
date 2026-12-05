module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel
import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Preliminaries on Positive-Definite Kernels, Parseval Frames, and the Loewner Order

Preliminary theory of complex-valued positive-definite kernels, reproducing kernel Hilbert spaces,
Parseval frames, Hadamard products, the Loewner order, and the Szegő and Bergman kernels on the
open unit disk from `arXiv:2501.11206`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_11206.IsPosDefKernel`,
  `Papers.arxiv_2501_11206.isPosDefKernel_iff_forall_fin_sum_nonneg`,
  `Papers.arxiv_2501_11206.scalarKerFun`, `Papers.arxiv_2501_11206.scalarKernel`,
  `Papers.arxiv_2501_11206.KernelRKHS`, `Papers.arxiv_2501_11206.reproducingVec`,
  `Papers.arxiv_2501_11206.rkhsEquivKernelRKHS`: complex positive-definite kernels, their finite
  Hermitian quadratic-form characterization, scalar reproducing kernel Hilbert spaces, and the
  canonical reproducing kernel Hilbert space carrier of a positive-definite kernel.
* `Papers.arxiv_2501_11206.IsParsevalFrame`,
  `Papers.arxiv_2501_11206.HilbertBasis.isParsevalFrame`,
  `Papers.arxiv_2501_11206.IsParsevalFrame.hasSum_inner_mul_inner`,
  `Papers.arxiv_2501_11206.IsParsevalFrame.hasSum_expansion`,
  `Papers.arxiv_2501_11206.isOrthonormalBasis_iff_forall_norm_eq_one`,
  `Papers.arxiv_2501_11206.isOrthonormalBasis_nat_iff_forall_norm_eq_one`: Parseval frames in
  complex Hilbert spaces, polarized inner-product and vector expansions, and the unit-norm
  orthonormal basis characterization.
* `Papers.arxiv_2501_11206.isParsevalFrame_iff_hasSum_scalarKernel`,
  `Papers.arxiv_2501_11206.IsParsevalFrame.hasSum_conj_mul_scalarKernel_symm`,
  `Papers.arxiv_2501_11206.exists_parsevalFrame_kernelRKHS_of_hasSum`,
  `Papers.arxiv_2501_11206.exists_hilbertBasis_kernelRKHS_iff_of_hasSum`: kernel expansion
  characterization of Parseval frames, `ℓ²` synthesis lifting of function families into
  `KernelRKHS`, and the sharp orthonormal basis criteria via unit norm and `ℓ²` synthesis
  injectivity.
* `Papers.arxiv_2501_11206.unitDisk`, `Papers.arxiv_2501_11206.szegoKernel`,
  `Papers.arxiv_2501_11206.bergmanKernel`, `Papers.arxiv_2501_11206.szegoMonomialBasis`,
  `Papers.arxiv_2501_11206.not_hasSum_conj_mul_szegoKernel`,
  `Papers.arxiv_2501_11206.exists_injective_parsevalFrame_not_orthonormal_szego`: Szegő and
  Bergman kernels on the open unit disk, the separable Szegő reproducing kernel Hilbert space with
  its monomial orthonormal basis, and counterexamples for the conjugate-order and distinctness
  clauses on the Szegő space.
* `Papers.arxiv_2501_11206.hadamardProd`, `Papers.arxiv_2501_11206.hadamardPow`,
  `Papers.arxiv_2501_11206.constOneKernel`,
  `Papers.arxiv_2501_11206.IsPosDefKernel.hadamardProd`,
  `Papers.arxiv_2501_11206.KernelLoewnerLe`,
  `Papers.arxiv_2501_11206.KernelLoewnerLe.hadamardPow_le_succ`,
  `Papers.arxiv_2501_11206.szegoKernel_pow_le_succ`,
  `Papers.arxiv_2501_11206.szegoKernel_le_bergmanKernel`,
  `Papers.arxiv_2501_11206.KernelLoewnerLe.hadamardProd_mono`: Hadamard products and powers of
  positive-definite kernels, the Loewner partial order, monotonicity of powers and products, and
  the Szegő–Bergman hierarchy.

## Source correspondence

* `\label{sec:2}`:
  - `\label{def:b1}`: `IsPosDefKernel`, `isPosDefKernel_iff_forall_fin_sum_nonneg`, `scalarKerFun`,
    `scalarKernel`, `KernelRKHS`, `reproducingVec`, `norm_sum_smul_reproducingVec_sq`,
    `rkhsEquivKernelRKHS`.
  - `\label{lem:b2}`: `IsParsevalFrame`,
    `isOrthonormalBasis_iff_forall_norm_eq_one`, `isOrthonormalBasis_nat_iff_forall_norm_eq_one`.
  - `\label{lem:b3}`:
    `isParsevalFrame_iff_hasSum_scalarKernel`, `IsParsevalFrame.memℓp_eval`,
    `exists_parsevalFrame_kernelRKHS_of_hasSum`, `exists_hilbertBasis_kernelRKHS_iff_of_hasSum`,
    `not_hasSum_conj_mul_szegoKernel`, `exists_injective_parsevalFrame_not_orthonormal_szego`.
  - `\label{prop:b4}`: `hadamardProd`, `IsPosDefKernel.hadamardProd`, `IsPosDefKernel.hadamardPow`.
  - `\label{def:order}` and subsequent lemma, example, and monotonicity proposition:
    `KernelLoewnerLe`, `KernelLoewnerLe.hadamardPow_le_succ`, `szegoKernel`, `bergmanKernel`,
    `constOneKernel_le_szegoKernel`, `szegoKernel_pow_le_succ`, `szegoKernel_le_bergmanKernel`,
    `KernelLoewnerLe.hadamardProd_mono`, `KernelLoewnerLe.hadamardProd_mono_of_isPosDefKernel`.

## Formalization Notes

* In `\label{lem:b3}`, under the inner-product convention of
  `\label{def:b1}` (`f x = ⟪K_x, f⟫` conjugate-linear in the first slot, so
  `K(x, y) = ⟪K_x, K_y⟫ = K_y(x)`), a Parseval frame `{f_n}` satisfies
  `K(x, y) = ∑_n f_n(x) conj(f_n(y))`, whereas `∑_n conj(f_n(x)) f_n(y)` converges to
  `conj(K(x, y)) = K(y, x)`; `not_hasSum_conj_mul_szegoKernel` witnesses the discrepancy on the
  Szegő kernel.
* In `\label{lem:b3}`, pairwise distinctness of `{f_n}` does not force a
  Parseval frame of `\mathscr{H}_K` to be an orthonormal basis (`(3/5) e_0, (4/5) e_0, e_1, e_2, …`
  in `exists_injective_parsevalFrame_not_orthonormal_szego`); the sharp conditions are `‖f_n‖ = 1`
  for all `n` or injectivity of the `ℓ²` synthesis operator
  (`exists_hilbertBasis_kernelRKHS_iff_of_hasSum`).
-/

public noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace lp ENNReal

namespace Papers.arxiv_2501_11206

/-! ### 1. Positive-definite kernels and scalar reproducing kernel Hilbert spaces -/

section PosDefKernel

/-- A complex-valued kernel `K : X → X → ℂ` is positive definite if it is positive semidefinite as
a matrix over `ℂ` (in the `ComplexOrder` sense where `0 ≤ z` means `0 ≤ z.re` and `z.im = 0`). -/
def IsPosDefKernel {X : Type*} (K : X → X → ℂ) : Prop := Matrix.PosSemidef K

/-- Definitional unfolding of `IsPosDefKernel`. -/
theorem isPosDefKernel_def {X : Type*} (K : X → X → ℂ) :
    IsPosDefKernel K = Matrix.PosSemidef K := by rfl

/-- Equivalence between `IsPosDefKernel` and `Matrix.PosSemidef`. -/
@[simp, grind =]
theorem isPosDefKernel_iff {X : Type*} {K : X → X → ℂ} :
    IsPosDefKernel K ↔ Matrix.PosSemidef K := by rfl

/-- Finite Hermitian quadratic-form characterization of positive-definite complex kernels: `K` is
positive definite if and only if every finite quadratic form
`∑ i, ∑ j, conj (c i) * c j * K (x i) (x j)` is real and nonnegative in `ℂ`. -/
theorem isPosDefKernel_iff_forall_fin_sum_nonneg {X : Type*} {K : X → X → ℂ} :
    IsPosDefKernel K ↔
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
        (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * K (x i) (x j) := by
  rw [isPosDefKernel_iff, TauCeti.posSemidef_iff_finite_sum]
  constructor
  · rintro ⟨_, hpos⟩ n x c
    refine (hpos x c).trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [RCLike.star_def]; ring
  · intro h
    have hdiag_im : ∀ a : X, (K a a).im = 0 := fun a ↦ by
      have h1 := h 1 ![a] ![1]
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul] at h1
      exact (Complex.nonneg_iff.mp h1).2.symm
    have htwo : ∀ (a b : X) (c₀ c₁ : ℂ),
        (0 : ℂ) ≤ conj c₀ * c₀ * K a a + conj c₀ * c₁ * K a b +
          conj c₁ * c₀ * K b a + conj c₁ * c₁ * K b b := fun a b c₀ c₁ ↦ by
      have h2 := h 2 ![a, b] ![c₀, c₁]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      exact h2.trans_eq (by ring)
    have hsymm : ∀ a b : X, star (K a b) = K b a := fun a b ↦ by
      have him_sum : (K a b).im + (K b a).im = 0 := by
        have h11 := (Complex.nonneg_iff.mp (htwo a b 1 1)).2
        simp only [map_one, one_mul, Complex.add_im, hdiag_im a, hdiag_im b, zero_add,
          add_zero] at h11
        linarith
      have hre_eq : (K a b).re = (K b a).re := by
        have h1I := (Complex.nonneg_iff.mp (htwo a b 1 Complex.I)).2
        simp only [map_one, Complex.conj_I, mul_one, one_mul, neg_mul, Complex.I_mul_I, neg_neg,
          Complex.add_im, Complex.neg_im, Complex.I_mul_im, hdiag_im a, hdiag_im b, zero_add,
          add_zero] at h1I
        linarith
      rw [RCLike.star_def]
      exact Complex.ext (by rw [Complex.conj_re, hre_eq]) (by rw [Complex.conj_im]; linarith)
    refine ⟨hsymm, fun {ι} _ v c ↦ ?_⟩
    classical
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine (h (Fintype.card ι) (fun i ↦ v (e i)) (fun i ↦ c (e i))).trans_eq ?_
    refine Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ ?_
    rw [RCLike.star_def]; ring

/-- Hermitian symmetry of a positive-definite kernel: `conj (K x y) = K y x`. -/
theorem IsPosDefKernel.conj_eq {X : Type*} {K : X → X → ℂ} (hK : IsPosDefKernel K) (x y : X) :
    conj (K x y) = K y x := by
  simpa only [RCLike.star_def] using hK.isHermitian.apply y x

/-- Diagonal entries of a positive-definite kernel are real and nonnegative in `ℂ`. -/
theorem IsPosDefKernel.zero_le_diag {X : Type*} {K : X → X → ℂ} (hK : IsPosDefKernel K) (x : X) :
    (0 : ℂ) ≤ K x x := by simpa using hK.diag_nonneg (i := x)

/-- Diagonal entries of a positive-definite kernel have nonnegative real part. -/
theorem IsPosDefKernel.re_diag_nonneg {X : Type*} {K : X → X → ℂ} (hK : IsPosDefKernel K)
    (x : X) : 0 ≤ (K x x).re :=
  (Complex.nonneg_iff.mp (hK.zero_le_diag x)).1

/-- Diagonal entries of a positive-definite kernel have zero imaginary part. -/
theorem IsPosDefKernel.im_diag_eq_zero {X : Type*} {K : X → X → ℂ} (hK : IsPosDefKernel K)
    (x : X) : (K x x).im = 0 :=
  (Complex.nonneg_iff.mp (hK.zero_le_diag x)).2.symm

/-- Cauchy–Schwarz inequality for a positive-definite kernel:
`‖K x y‖ ^ 2 ≤ (K x x).re * (K y y).re`. -/
theorem IsPosDefKernel.norm_sq_le_re_diag_mul {X : Type*} {K : X → X → ℂ} (hK : IsPosDefKernel K)
    (x y : X) : ‖K x y‖ ^ 2 ≤ (K x x).re * (K y y).re := by
  have h := hK.normSq_le x y
  rwa [RCLike.normSq_eq_def', RCLike.re_to_complex, RCLike.re_to_complex] at h

end PosDefKernel

section ScalarRKHS

/-- Reproducing kernel vector `K_x = RKHS.kerFun H x 1` in a scalar complex reproducing kernel
Hilbert space `H` over `X`. -/
def scalarKerFun (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (x : X) : H := RKHS.kerFun H x 1

/-- Definitional unfolding of `scalarKerFun`. -/
theorem scalarKerFun_def (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (x : X) : scalarKerFun H x = RKHS.kerFun H x 1 := by rfl

/-- Scalar reproducing kernel `K(x, y) = RKHS.kernel H x y 1` of a scalar complex reproducing
kernel Hilbert space `H` over `X`. -/
def scalarKernel (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (x y : X) : ℂ := RKHS.kernel H x y 1

/-- Definitional unfolding of `scalarKernel`. -/
theorem scalarKernel_def (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (x y : X) : scalarKernel H x y = RKHS.kernel H x y 1 := by rfl

/-- Reproducing property on the left: `⟪scalarKerFun H x, f⟫_ℂ = f x`. -/
@[simp, grind =]
theorem inner_scalarKerFun {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (x : X) (f : H) : ⟪scalarKerFun H x, f⟫_ℂ = f x := by
  rw [scalarKerFun_def, RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]

/-- Reproducing property on the right: `⟪f, scalarKerFun H x⟫_ℂ = conj (f x)`. -/
@[simp, grind =]
theorem inner_scalarKerFun_right {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (f : H) (x : X) : ⟪f, scalarKerFun H x⟫_ℂ = conj (f x) := by
  rw [← inner_conj_symm, inner_scalarKerFun]

/-- Pointwise evaluation of `scalarKerFun`: `scalarKerFun H y x = scalarKernel H x y`. -/
@[simp, grind =]
theorem scalarKerFun_apply {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (y x : X) : scalarKerFun H y x = scalarKernel H x y := by
  rw [scalarKerFun_def, scalarKernel_def, RKHS.kerFun_apply]

/-- Inner product of reproducing kernel vectors:
`⟪scalarKerFun H x, scalarKerFun H y⟫_ℂ = scalarKernel H x y`. -/
@[grind =]
theorem inner_scalarKerFun_scalarKerFun {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] (x y : X) :
    ⟪scalarKerFun H x, scalarKerFun H y⟫_ℂ = scalarKernel H x y := by
  rw [inner_scalarKerFun, scalarKerFun_apply]

/-- The scalar reproducing kernel of any scalar complex reproducing kernel Hilbert space is
positive definite. -/
theorem isPosDefKernel_scalarKernel (H : Type*) {X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] :
    IsPosDefKernel (scalarKernel H) := by
  rw [isPosDefKernel_iff, show scalarKernel H = Matrix.gram ℂ (scalarKerFun H) from
    Matrix.ext fun x y ↦ (inner_scalarKerFun_scalarKerFun x y).symm]
  exact TauCeti.posSemidef_gram ℂ (scalarKerFun H)

/-- The linear span of `{scalarKerFun H x | x : X}` is dense in `H`. -/
theorem dense_span_scalarKerFun (H : Type*) {X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] :
    (Submodule.span ℂ (Set.range (scalarKerFun H))).topologicalClosure = ⊤ := by
  have hspan : Submodule.span ℂ {RKHS.kerFun H x v | (x : X) (v : ℂ)} =
      Submodule.span ℂ (Set.range (scalarKerFun H)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, v, rfl⟩
      rw [show RKHS.kerFun H x v = v • scalarKerFun H x by
        rw [scalarKerFun_def, ← map_smul, smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
    · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, 1, rfl⟩
  have hd := RKHS.kerFun_dense H
  rwa [hspan] at hd

/-- Squared norm of a finite linear combination of reproducing kernel vectors in `H`. -/
theorem norm_sum_smul_scalarKerFun_sq {X H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] (s : Finset ι) (c : ι → ℂ)
    (x : ι → X) :
    ((‖∑ i ∈ s, c i • scalarKerFun H (x i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * scalarKernel H (x i) (x j) := by
  have hinner : ⟪∑ i ∈ s, c i • scalarKerFun H (x i), ∑ j ∈ s, c j • scalarKerFun H (x j)⟫_ℂ =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * scalarKernel H (x i) (x j) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, inner_smul_right, inner_scalarKerFun_scalarKerFun, mul_assoc]
  rw [← hinner, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

end ScalarRKHS

section KernelRKHS

/-- Canonical complex reproducing kernel Hilbert space `\mathscr{H}_K` associated to a
positive-definite kernel `K : X → X → ℂ`. -/
def KernelRKHS {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) : Type _ :=
  hK.KolmogorovSpace

/-- Normed additive commutative group structure on `KernelRKHS K hK`. -/
@[no_expose]
instance instNormedAddCommGroupKernelRKHS {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    NormedAddCommGroup (KernelRKHS K hK) :=
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  (inferInstance : NormedAddCommGroup (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)))

/-- Complex inner product space structure on `KernelRKHS K hK`. -/
@[no_expose]
instance instInnerProductSpaceKernelRKHS {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    InnerProductSpace ℂ (KernelRKHS K hK) :=
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  (inferInstance :
    InnerProductSpace ℂ (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)))

/-- Completeness of `KernelRKHS K hK`. -/
instance instCompleteSpaceKernelRKHS {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    CompleteSpace (KernelRKHS K hK) :=
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  (inferInstance :
    CompleteSpace (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)))

/-- Reproducing kernel Hilbert space structure on `KernelRKHS K hK`. -/
@[no_expose]
instance instRKHSKernelRKHS {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    RKHS ℂ (KernelRKHS K hK) X ℂ :=
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  (inferInstance : RKHS ℂ (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)) X ℂ)

/-- The scalar reproducing kernel of `KernelRKHS K hK` recovers `K`. -/
@[simp]
theorem scalarKernel_kernelRKHS {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x y : X) :
    scalarKernel (KernelRKHS K hK) x y = K x y := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  change RKHS.kernel (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)) x y 1 = K x y
  rw [RKHS.OfKernel.kernel_ofKernel]; simp

/-- Canonical reproducing kernel vector `K_x : KernelRKHS K hK` satisfying `K_x(y) = K(y, x)`. -/
def reproducingVec {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x : X) :
    KernelRKHS K hK := scalarKerFun (KernelRKHS K hK) x

/-- Definitional unfolding of `reproducingVec`. -/
theorem reproducingVec_def {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x : X) :
    reproducingVec K hK x = scalarKerFun (KernelRKHS K hK) x := by rfl

/-- Reproducing property of `reproducingVec K hK x`: `⟪reproducingVec K hK x, f⟫_ℂ = f x`. -/
@[simp, grind =]
theorem inner_reproducingVec {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x : X)
    (f : KernelRKHS K hK) : ⟪reproducingVec K hK x, f⟫_ℂ = f x :=
  inner_scalarKerFun x f

/-- Pointwise evaluation of `reproducingVec`: `reproducingVec K hK x y = K y x`. -/
@[simp, grind =]
theorem reproducingVec_apply {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x y : X) :
    reproducingVec K hK x y = K y x := by
  rw [reproducingVec_def, scalarKerFun_apply, scalarKernel_kernelRKHS]

/-- Inner product of two canonical reproducing vectors:
`⟪reproducingVec K hK x, reproducingVec K hK y⟫_ℂ = K x y`. -/
@[grind =]
theorem inner_reproducingVec_self {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x y : X) :
    ⟪reproducingVec K hK x, reproducingVec K hK y⟫_ℂ = K x y := by
  rw [inner_reproducingVec, reproducingVec_apply]

/-- Exact finite-combination squared-norm identity in `KernelRKHS K hK` matching the reproducing
kernel quadratic form `∑ i, ∑ j, conj (c i) * c j * K (x i) (x j)`. -/
theorem norm_sum_smul_reproducingVec_sq {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ) :
    ((‖∑ i : Fin n, c i • reproducingVec K hK (x i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * K (x i) (x j) := by
  simpa only [reproducingVec_def, scalarKernel_kernelRKHS] using
    norm_sum_smul_scalarKerFun_sq (H := KernelRKHS K hK) Finset.univ c x

/-- Dense linear span of `reproducingVec K hK` in `KernelRKHS K hK`. -/
theorem dense_span_reproducingVec {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    (Submodule.span ℂ (Set.range (reproducingVec K hK))).topologicalClosure = ⊤ :=
  dense_span_scalarKerFun (KernelRKHS K hK)

private lemma kernel_eq_of_scalarKernel_eq {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ X ℂ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ X ℂ]
    (h : ∀ x y, scalarKernel H₁ x y = scalarKernel H₂ x y) :
    RKHS.kernel H₁ = RKHS.kernel H₂ :=
  Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ by
    rw [show z = z • (1 : ℂ) from (mul_one z).symm, map_smul, map_smul]
    exact congrArg (z • ·) (h x y)

/-- Canonical evaluation-preserving linear isometric equivalence between any scalar reproducing
kernel Hilbert space `H` with reproducing kernel `K` and `KernelRKHS K hK`. -/
def rkhsEquivKernelRKHS {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) : H ≃ₗᵢ[ℂ] KernelRKHS K hK :=
  RKHS.equiv (kernel_eq_of_scalarKernel_eq fun x y ↦
    (hker x y).trans (scalarKernel_kernelRKHS K hK x y).symm)

/-- `rkhsEquivKernelRKHS` preserves pointwise function evaluation. -/
@[simp]
theorem rkhsEquivKernelRKHS_apply_eval {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] (K : X → X → ℂ)
    (hK : IsPosDefKernel K) (hker : ∀ x y, scalarKernel H x y = K x y) (f : H) (x : X) :
    rkhsEquivKernelRKHS K hK hker f x = f x := by
  rw [rkhsEquivKernelRKHS]; exact congrFun (RKHS.coe_equiv _ f) x

/-- `rkhsEquivKernelRKHS.symm` preserves pointwise function evaluation. -/
@[simp]
theorem rkhsEquivKernelRKHS_symm_apply_eval {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] (K : X → X → ℂ)
    (hK : IsPosDefKernel K) (hker : ∀ x y, scalarKernel H x y = K x y)
    (f : KernelRKHS K hK) (x : X) :
    (rkhsEquivKernelRKHS K hK hker).symm f x = f x := by
  simpa using (rkhsEquivKernelRKHS_apply_eval K hK hker
    ((rkhsEquivKernelRKHS K hK hker).symm f) x).symm

/-- `rkhsEquivKernelRKHS` maps `scalarKerFun H x` to `reproducingVec K hK x`. -/
@[simp]
theorem rkhsEquivKernelRKHS_scalarKerFun {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] (K : X → X → ℂ)
    (hK : IsPosDefKernel K) (hker : ∀ x y, scalarKernel H x y = K x y) (x : X) :
    rkhsEquivKernelRKHS K hK hker (scalarKerFun H x) = reproducingVec K hK x := by
  rw [rkhsEquivKernelRKHS, scalarKerFun_def, reproducingVec_def, scalarKerFun_def]
  exact RKHS.equiv_kerFun _ x 1

end KernelRKHS

/-! ### 2. Parseval frames and the unit-norm orthonormal basis criterion -/

section ParsevalFrame

/-- A family `f : ι → H` in a complex inner product space is a Parseval frame if
`∑' i, ‖⟪f i, h⟫_ℂ‖ ^ 2 = ‖h‖ ^ 2` (in the unconditional `HasSum` sense) for every `h : H`. -/
def IsParsevalFrame {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ι → H) : Prop :=
  ∀ h : H, HasSum (fun i ↦ ‖⟪f i, h⟫_ℂ‖ ^ 2) (‖h‖ ^ 2)

/-- Definitional unfolding of `IsParsevalFrame`. -/
theorem isParsevalFrame_def {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ι → H) :
    IsParsevalFrame f = ∀ h : H, HasSum (fun i ↦ ‖⟪f i, h⟫_ℂ‖ ^ 2) (‖h‖ ^ 2) := by rfl

/-- Unfolding equivalence for `IsParsevalFrame`. -/
@[simp, grind =]
theorem isParsevalFrame_iff {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ι → H} :
    IsParsevalFrame f ↔ ∀ h : H, HasSum (fun i ↦ ‖⟪f i, h⟫_ℂ‖ ^ 2) (‖h‖ ^ 2) := by rfl

/-- Every Hilbert basis is a Parseval frame. -/
theorem HilbertBasis.isParsevalFrame {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) : IsParsevalFrame b := fun h ↦ b.hasSum_norm_sq_inner h

/-- Summability of squared frame coefficients for a Parseval frame. -/
theorem IsParsevalFrame.summable_norm_inner_sq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ι → H} (hf : IsParsevalFrame f) (h : H) :
    Summable fun i ↦ ‖⟪f i, h⟫_ℂ‖ ^ 2 := (hf h).summable

/-- `tsum` form of the Parseval identity for a Parseval frame. -/
theorem IsParsevalFrame.tsum_norm_inner_sq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ι → H} (hf : IsParsevalFrame f) (h : H) :
    ∑' i, ‖⟪f i, h⟫_ℂ‖ ^ 2 = ‖h‖ ^ 2 := (hf h).tsum_eq

/-- Frame coefficients `i ↦ ⟪f i, h⟫_ℂ` of a Parseval frame belong to `ℓ²(ι, ℂ)`. -/
theorem IsParsevalFrame.memℓp_inner {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ι → H} (hf : IsParsevalFrame f) (h : H) : Memℓp (fun i ↦ ⟪f i, h⟫_ℂ) 2 :=
  memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf.summable_norm_inner_sq h)

/-- Single-term Bessel bound for a Parseval frame: `‖⟪f i, h⟫_ℂ‖ ≤ ‖h‖`. -/
theorem IsParsevalFrame.norm_inner_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ι → H} (hf : IsParsevalFrame f) (i : ι) (h : H) : ‖⟪f i, h⟫_ℂ‖ ≤ ‖h‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← hf.tsum_norm_inner_sq h]
  exact (hf.summable_norm_inner_sq h).le_tsum i fun _ _ ↦ sq_nonneg _

/-- Every element of a Parseval frame has norm at most `1`. -/
theorem IsParsevalFrame.norm_le_one {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ι → H} (hf : IsParsevalFrame f) (i : ι) : ‖f i‖ ≤ 1 := by
  by_cases h0 : f i = 0
  · simp [h0]
  · have hpos : 0 < ‖f i‖ := norm_pos_iff.mpr h0
    have hle := hf.norm_inner_le i (f i)
    rw [inner_self_eq_norm_sq_to_K, norm_pow] at hle
    have h1 : ‖(algebraMap ℝ ℂ) ‖f i‖‖ = ‖f i‖ := by simp
    rw [h1, sq] at hle
    exact le_of_mul_le_mul_right (by simpa using hle) hpos

/-- Polarized Parseval identity for a Parseval frame:
`HasSum (fun i ↦ ⟪g, f i⟫_ℂ * ⟪f i, h⟫_ℂ) ⟪g, h⟫_ℂ`. -/
theorem IsParsevalFrame.hasSum_inner_mul_inner {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ι → H} (hf : IsParsevalFrame f) (g h : H) :
    HasSum (fun i ↦ ⟪g, f i⟫_ℂ * ⟪f i, h⟫_ℂ) ⟪g, h⟫_ℂ := by
  let L : H →ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := fun u ↦ ⟨fun i ↦ ⟪f i, u⟫_ℂ, hf.memℓp_inner u⟩
      map_add' := fun u v ↦ lp.ext (funext fun i ↦ by
        rw [lp.coeFn_add, Pi.add_apply]; exact inner_add_right _ _ _)
      map_smul' := fun r u ↦ lp.ext (funext fun i ↦ by
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        exact inner_smul_right _ _ _)
      norm_map' := fun u ↦ by
        have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
          (⟨fun i ↦ ⟪f i, u⟫_ℂ, hf.memℓp_inner u⟩ : lp (fun _ : ι ↦ ℂ) 2)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, hf.tsum_norm_inner_sq u] at hlp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlp }
  rw [← L.inner_map_map g h]
  refine (lp.hasSum_inner (𝕜 := ℂ) (L g) (L h)).congr_fun fun i ↦ ?_
  simp only [L, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply,
    inner_conj_symm, mul_comm]

/-- Unconditional vector reconstruction `HasSum (fun i ↦ ⟪f i, h⟫_ℂ • f i) h` for a Parseval
frame in a complete complex Hilbert space. -/
theorem IsParsevalFrame.hasSum_expansion {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ι → H} (hf : IsParsevalFrame f) (h : H) :
    HasSum (fun i ↦ ⟪f i, h⟫_ℂ • f i) h := by
  classical
  have hsum : Summable fun i ↦ ⟪f i, h⟫_ℂ • f i := by
    rw [summable_iff_cauchySeq_finset]
    refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    have hε2 : 0 < (ε / 2) ^ 2 := by positivity
    have hss := (summable_iff_cauchySeq_finset (f := fun i ↦ ‖⟪f i, h⟫_ℂ‖ ^ 2)).mp
      (hf.summable_norm_inner_sq h)
    obtain ⟨s₀, hs₀⟩ := Metric.cauchySeq_iff'.mp hss ((ε / 2) ^ 2) hε2
    refine ⟨s₀, fun s hs ↦ ?_⟩
    rw [dist_eq_norm]
    let d : H := ∑ i ∈ s, ⟪f i, h⟫_ℂ • f i - ∑ i ∈ s₀, ⟪f i, h⟫_ℂ • f i
    change ‖d‖ < ε
    have hd_eq : d = ∑ i ∈ s \ s₀, ⟪f i, h⟫_ℂ • f i := (Finset.sum_sdiff_eq_sub hs).symm
    by_cases hd0 : d = 0
    · simpa [hd0] using hε
    · have hpair : ‖d‖ ^ 2 = RCLike.re ⟪d, ∑ i ∈ s \ s₀, ⟪f i, h⟫_ℂ • f i⟫_ℂ := by
        rw [← hd_eq, inner_self_eq_norm_sq]
      have hcs : ‖d‖ ^ 2 ≤
          √(∑ i ∈ s \ s₀, ‖⟪f i, h⟫_ℂ‖ ^ 2) * √(∑ i ∈ s \ s₀, ‖⟪f i, d⟫_ℂ‖ ^ 2) := by
        calc ‖d‖ ^ 2 = RCLike.re (∑ i ∈ s \ s₀, ⟪f i, h⟫_ℂ * ⟪d, f i⟫_ℂ) := by
              rw [hpair, inner_sum]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]
          _ ≤ ‖∑ i ∈ s \ s₀, ⟪f i, h⟫_ℂ * ⟪d, f i⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ∑ i ∈ s \ s₀, ‖⟪f i, h⟫_ℂ‖ * ‖⟪f i, d⟫_ℂ‖ :=
              (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
                rw [norm_mul, ← inner_conj_symm d (f i), Complex.norm_conj])
          _ ≤ √(∑ i ∈ s \ s₀, ‖⟪f i, h⟫_ℂ‖ ^ 2) * √(∑ i ∈ s \ s₀, ‖⟪f i, d⟫_ℂ‖ ^ 2) := by
              rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq (s \ s₀) _ _)
      have hle_d : √(∑ i ∈ s \ s₀, ‖⟪f i, d⟫_ℂ‖ ^ 2) ≤ ‖d‖ := by
        rw [← Real.sqrt_sq (norm_nonneg d)]
        refine Real.sqrt_le_sqrt ?_
        rw [← hf.tsum_norm_inner_sq d]
        exact (hf.summable_norm_inner_sq d).sum_le_tsum (s \ s₀) fun _ _ ↦ sq_nonneg _
      have hlt_h : ∑ i ∈ s \ s₀, ‖⟪f i, h⟫_ℂ‖ ^ 2 < (ε / 2) ^ 2 := by
        have hsdiff := hs₀ s hs
        rwa [Real.dist_eq, ← Finset.sum_sdiff_eq_sub hs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsdiff
      have hsqrt_lt : √(∑ i ∈ s \ s₀, ‖⟪f i, h⟫_ℂ‖ ^ 2) < ε / 2 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / 2)]
        exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hlt_h
      have hbound : ‖d‖ ^ 2 ≤ √(∑ i ∈ s \ s₀, ‖⟪f i, h⟫_ℂ‖ ^ 2) * ‖d‖ :=
        hcs.trans (mul_le_mul_of_nonneg_left hle_d (Real.sqrt_nonneg _))
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      nlinarith
  have hh := hsum.hasSum
  have heq : ∑' i, ⟪f i, h⟫_ℂ • f i = h := ext_inner_left ℂ fun g ↦
    ((innerSL ℂ g).hasSum hh).unique
      ((hf.hasSum_inner_mul_inner g h).congr_fun fun i ↦ by
        change ⟪g, ⟪f i, h⟫_ℂ • f i⟫_ℂ = _
        rw [inner_smul_right, mul_comm])
  rwa [heq] at hh

/-- **Parseval frame vs. orthonormal basis**: a Parseval frame `f : ι → H` in a complete complex
Hilbert space is an orthonormal basis (`∃ b : HilbertBasis ι ℂ H, ⇑b = f`) if and only if
`‖f i‖ = 1` for every `i : ι`. -/
theorem isOrthonormalBasis_iff_forall_norm_eq_one {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ι → H} (hf : IsParsevalFrame f) :
    (∃ b : HilbertBasis ι ℂ H, ⇑b = f) ↔ ∀ i : ι, ‖f i‖ = 1 := by
  constructor
  · rintro ⟨b, rfl⟩ i; exact b.orthonormal.1 i
  · intro hnorm
    have hortho : Orthonormal ℂ f := by
      refine ⟨hnorm, fun i j hij ↦ ?_⟩
      classical
      have hpair : ∑ k ∈ ({j, i} : Finset ι), ‖⟪f k, f j⟫_ℂ‖ ^ 2 ≤ ‖f j‖ ^ 2 := by
        rw [← hf.tsum_norm_inner_sq (f j)]
        exact (hf.summable_norm_inner_sq (f j)).sum_le_tsum {j, i} fun _ _ ↦ sq_nonneg _
      rw [Finset.sum_pair hij.symm, inner_self_eq_norm_sq_to_K, norm_pow] at hpair
      have h1 : ‖(algebraMap ℝ ℂ) ‖f j‖‖ = ‖f j‖ := by simp
      rw [h1, hnorm j] at hpair
      norm_num at hpair
      exact hpair
    have horth_bot : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro h hh
      have hzero : ∀ i, ⟪f i, h⟫_ℂ = 0 := fun i ↦
        (Submodule.mem_orthogonal _ _).mp hh (f i) (Submodule.subset_span ⟨i, rfl⟩)
      have hsq : ‖h‖ ^ 2 = 0 := by rw [← hf.tsum_norm_inner_sq h]; simp [hzero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact ⟨HilbertBasis.mkOfOrthogonalEqBot hortho horth_bot,
      HilbertBasis.coe_mkOfOrthogonalEqBot hortho horth_bot⟩

/-- Sequence-indexed (`ℕ`) specialization of `isOrthonormalBasis_iff_forall_norm_eq_one`. -/
theorem isOrthonormalBasis_nat_iff_forall_norm_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℕ → H} (hf : IsParsevalFrame f) :
    (∃ b : HilbertBasis ℕ ℂ H, ⇑b = f) ↔ ∀ n : ℕ, ‖f n‖ = 1 :=
  isOrthonormalBasis_iff_forall_norm_eq_one hf

end ParsevalFrame

/-! ### 3. Kernel representation of Parseval frames and synthesis lifting -/

section KernelParseval

/-- **Kernel expansion characterization of Parseval frames**: in a scalar complex reproducing
kernel Hilbert space `H` over `X`, a family `f : ι → H` is a Parseval frame if and only if
`HasSum (fun i ↦ f i x * conj (f i y)) (scalarKernel H x y)` holds for all `x, y : X`. -/
theorem isParsevalFrame_iff_hasSum_scalarKernel {X H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] (f : ι → H) :
    IsParsevalFrame f ↔
      ∀ x y : X, HasSum (fun i ↦ f i x * conj (f i y)) (scalarKernel H x y) := by
  constructor
  · intro hf x y
    rw [← inner_scalarKerFun_scalarKerFun x y]
    refine (hf.hasSum_inner_mul_inner (scalarKerFun H x) (scalarKerFun H y)).congr_fun fun i ↦ ?_
    rw [inner_scalarKerFun, inner_scalarKerFun_right]
  · intro hsum
    have hspan_hasSum : ∀ g ∈ Submodule.span ℂ (Set.range (scalarKerFun H)),
        HasSum (fun i ↦ ‖⟪f i, g⟫_ℂ‖ ^ 2) (‖g‖ ^ 2) := by
      intro g hg
      rw [← Finsupp.range_linearCombination ℂ (v := scalarKerFun H)] at hg
      obtain ⟨c, rfl⟩ := hg
      have hinner_i : ∀ i : ι,
          ⟪f i, Finsupp.linearCombination ℂ (scalarKerFun H) c⟫_ℂ =
            ∑ x ∈ c.support, c x * conj (f i x) := fun i ↦ by
        rw [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [inner_smul_right, inner_scalarKerFun_right]
      have hterm : ∀ i : ι,
          (((‖⟪f i, Finsupp.linearCombination ℂ (scalarKerFun H) c⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
            ∑ x ∈ c.support, ∑ y ∈ c.support,
              conj (c x) * c y * (f i x * conj (f i y)) := fun i ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, hinner_i i, map_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [map_mul, Complex.conj_conj]; ring
      have hdouble : HasSum
          (fun i ↦ ∑ x ∈ c.support, ∑ y ∈ c.support,
            conj (c x) * c y * (f i x * conj (f i y)))
          (∑ x ∈ c.support, ∑ y ∈ c.support,
            conj (c x) * c y * scalarKernel H x y) :=
        hasSum_sum fun x _ ↦ hasSum_sum fun y _ ↦ (hsum x y).mul_left (conj (c x) * c y)
      have hnorm_c : ((‖Finsupp.linearCombination ℂ (scalarKerFun H) c‖ ^ 2 : ℝ) : ℂ) =
          ∑ x ∈ c.support, ∑ y ∈ c.support, conj (c x) * c y * scalarKernel H x y := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact norm_sum_smul_scalarKerFun_sq (H := H) c.support c id
      have hC : HasSum
          (fun i ↦ ((‖⟪f i, Finsupp.linearCombination ℂ (scalarKerFun H) c⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
          ((‖Finsupp.linearCombination ℂ (scalarKerFun H) c‖ ^ 2 : ℝ) : ℂ) := by
        rw [hnorm_c]
        exact hdouble.congr_fun fun i ↦ hterm i
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hC
    let Sspan := Submodule.span ℂ (Set.range (scalarKerFun H))
    have hfin_le : ∀ (s : Finset ι) (u : H), ∑ i ∈ s, ‖⟪f i, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      intro s u
      have hclosed : IsClosed {w : H | ∑ i ∈ s, ‖⟪f i, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2} :=
        isClosed_le (by fun_prop) (continuous_norm.pow 2)
      have hmem : u ∈ closure (Sspan : Set H) := by
        have htc : u ∈ Sspan.topologicalClosure := by rw [dense_span_scalarKerFun H]; trivial
        exact htc
      refine hclosed.closure_subset_iff.mpr (fun g hg ↦ ?_) hmem
      change ∑ i ∈ s, ‖⟪f i, g⟫_ℂ‖ ^ 2 ≤ ‖g‖ ^ 2
      rw [← (hspan_hasSum g hg).tsum_eq]
      exact (hspan_hasSum g hg).summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have hsummable_all : ∀ u : H, Summable fun i ↦ ‖⟪f i, u⟫_ℂ‖ ^ 2 := fun u ↦
      summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ hfin_le s u
    let A : H →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
      LinearMap.mkContinuous
        { toFun := fun u ↦ ⟨fun i ↦ ⟪f i, u⟫_ℂ, memℓp_gen
            (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsummable_all u)⟩
          map_add' := fun u v ↦ lp.ext (funext fun i ↦ by
            rw [lp.coeFn_add, Pi.add_apply]; exact inner_add_right _ _ _)
          map_smul' := fun r u ↦ lp.ext (funext fun i ↦ by
            rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
            exact inner_smul_right _ _ _) }
        1 fun u ↦ by
          have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
            (⟨fun i ↦ ⟪f i, u⟫_ℂ, memℓp_gen
              (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsummable_all u)⟩ :
              lp (fun _ : ι ↦ ℂ) 2)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
          have hle : ‖(⟨fun i ↦ ⟪f i, u⟫_ℂ, memℓp_gen
              (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsummable_all u)⟩ :
              lp (fun _ : ι ↦ ℂ) 2)‖ ^ 2 ≤ (1 * ‖u‖) ^ 2 := by
            rw [hlp, one_mul]
            exact (hsummable_all u).tsum_le_of_sum_le fun s ↦ hfin_le s u
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle
    intro h
    have hA_norm : ‖A h‖ = ‖h‖ := by
      have hclosed : IsClosed {w : H | ‖A w‖ = ‖w‖} :=
        isClosed_eq A.continuous.norm continuous_norm
      have hmem : h ∈ closure (Sspan : Set H) := by
        have htc : h ∈ Sspan.topologicalClosure := by rw [dense_span_scalarKerFun H]; trivial
        exact htc
      refine hclosed.closure_subset_iff.mpr (fun g hg ↦ ?_) hmem
      change ‖A g‖ = ‖g‖
      have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (A g)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
      have hsq : ‖A g‖ ^ 2 = ‖g‖ ^ 2 := by
        have hAg : ∀ i, (A g : ι → ℂ) i = ⟪f i, g⟫_ℂ := fun _ ↦ rfl
        simp_rw [hAg] at hlp
        exact hlp.trans (hspan_hasSum g hg).tsum_eq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hlp := lp.hasSum_norm (p := 2) (by norm_num) (A h)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hA_norm] at hlp
    exact hlp.congr_fun fun _ ↦ rfl

/-- Pointwise `ℓ²` membership of a Parseval frame in a scalar reproducing kernel Hilbert space. -/
theorem IsParsevalFrame.memℓp_eval {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] {f : ι → H} (hf : IsParsevalFrame f) (x : X) :
    Memℓp (fun i ↦ f i x) 2 := by
  have hm := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp
    (hf.memℓp_inner (scalarKerFun H x))
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact hm.congr fun i ↦ by rw [inner_scalarKerFun_right, Complex.norm_conj]

/-- Diagonal kernel identity `HasSum (fun i ↦ ‖f i x‖ ^ 2) (scalarKernel H x x).re` for a
Parseval frame in a scalar reproducing kernel Hilbert space. -/
theorem IsParsevalFrame.hasSum_norm_eval_sq {X H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] {f : ι → H}
    (hf : IsParsevalFrame f) (x : X) :
    HasSum (fun i ↦ ‖f i x‖ ^ 2) (scalarKernel H x x).re := by
  have h := hf (scalarKerFun H x)
  rw [show ‖scalarKerFun H x‖ ^ 2 = (scalarKernel H x x).re by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_scalarKerFun_scalarKerFun, RCLike.re_to_complex]]
    at h
  exact h.congr_fun fun i ↦ by rw [inner_scalarKerFun_right, Complex.norm_conj]

/-- Reversed-conjugate sum for a Parseval frame: `∑' i, conj (f i x) * f i y` converges to
`conj (scalarKernel H x y) = scalarKernel H y x` (which equals `scalarKernel H x y` if and only if
`scalarKernel H x y` is real). -/
theorem IsParsevalFrame.hasSum_conj_mul_scalarKernel_symm {X H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] {f : ι → H}
    (hf : IsParsevalFrame f) (x y : X) :
    HasSum (fun i ↦ conj (f i x) * f i y) (conj (scalarKernel H x y)) ∧
      conj (scalarKernel H x y) = scalarKernel H y x := by
  have hxy := (isParsevalFrame_iff_hasSum_scalarKernel f).mp hf y x
  have hsymm := (isPosDefKernel_scalarKernel H).conj_eq x y
  refine ⟨?_, hsymm⟩
  rw [hsymm]; exact hxy.congr_fun fun _ ↦ mul_comm _ _

/-- Pointwise `ℓ²` membership for any function family `F : ι → X → ℂ` expanding a kernel via
`HasSum (fun i ↦ F i x * conj (F i y)) (K x y)`. -/
theorem memℓp_of_hasSum_mul_conj {X ι : Type*} {F : ι → X → ℂ} {K : X → X → ℂ}
    (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y)) (x : X) :
    Memℓp (fun i ↦ F i x) 2 := by
  have hsum : Summable fun i ↦ ‖F i x‖ ^ 2 := (Complex.reCLM.hasSum (hF x x)).summable.congr
    fun i ↦ by
      change (F i x * conj (F i x)).re = ‖F i x‖ ^ 2
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)

private def conjFeatureLp {X ι : Type*} {F : ι → X → ℂ} {K : X → X → ℂ}
    (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y)) (x : X) :
    lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨fun i ↦ conj (F i x), memℓp_gen (by
    have hm := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp
      (memℓp_of_hasSum_mul_conj hF x)
    simpa using hm)⟩

private theorem inner_conjFeatureLp {X ι : Type*} {F : ι → X → ℂ} {K : X → X → ℂ}
    (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y)) (x y : X) :
    ⟪conjFeatureLp hF x, conjFeatureLp hF y⟫_ℂ = K x y :=
  (lp.hasSum_inner (𝕜 := ℂ) (conjFeatureLp hF x) (conjFeatureLp hF y)).unique
    ((hF x y).congr_fun fun i ↦ by
      simp only [conjFeatureLp, RCLike.inner_apply, Complex.conj_conj, mul_comm])

/-- Any kernel `K : X → X → ℂ` admitting an expansion
`HasSum (fun i ↦ F i x * conj (F i y)) (K x y)` is positive definite. -/
theorem isPosDefKernel_of_hasSum_mul_conj {X ι : Type*} {F : ι → X → ℂ} {K : X → X → ℂ}
    (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y)) :
    IsPosDefKernel K := by
  rw [isPosDefKernel_iff, show K = Matrix.gram ℂ (conjFeatureLp hF) from
    Matrix.ext fun x y ↦ (inner_conjFeatureLp hF x y).symm]
  exact TauCeti.posSemidef_gram ℂ (conjFeatureLp hF)

/-- `ℓ²` synthesis map `(c : lp (fun _ : ι ↦ ℂ) 2) ↦ (x ↦ ∑' i, c i * F i x)` associated to a
function family `F : ι → X → ℂ`. -/
def l2SynthesisMap {X ι : Type*} (F : ι → X → ℂ) (c : lp (fun _ : ι ↦ ℂ) 2) (x : X) : ℂ :=
  ∑' i, c i * F i x

/-- Evaluation formula for `l2SynthesisMap`. -/
@[simp, grind =]
theorem l2SynthesisMap_apply {X ι : Type*} (F : ι → X → ℂ) (c : lp (fun _ : ι ↦ ℂ) 2) (x : X) :
    l2SynthesisMap F c x = ∑' i, c i * F i x := by rfl

private theorem denseRange_linearCombination_reproducingVec {X : Type*} (K : X → X → ℂ)
    (hK : IsPosDefKernel K) :
    DenseRange (Finsupp.linearCombination ℂ (reproducingVec K hK)) := by
  change Dense ((Finsupp.linearCombination ℂ (reproducingVec K hK)).range : Set (KernelRKHS K hK))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Finsupp.range_linearCombination]
  exact dense_span_reproducingVec K hK

private def kolmogorovAnalysisIsometry {X ι : Type*} {F : ι → X → ℂ} {K : X → X → ℂ}
    (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y)) (hK : IsPosDefKernel K) :
    KernelRKHS K hK →ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 := by
  let canonical := Finsupp.linearCombination ℂ (reproducingVec K hK)
  let target := Finsupp.linearCombination ℂ (conjFeatureLp hF)
  have hdense : DenseRange canonical := denseRange_linearCombination_reproducingVec K hK
  have hnorm : ∀ c : X →₀ ℂ, ‖target c‖ = ‖canonical c‖ := fun c ↦
    c.norm_linearCombination_eq_of_inner_eq fun x y ↦
      (inner_conjFeatureLp hF x y).trans (inner_reproducingVec_self K hK x y).symm
  have hbound : ∃ C : ℝ, ∀ c : X →₀ ℂ, ‖target c‖ ≤ C * ‖canonical c‖ :=
    ⟨1, fun c ↦ by simp [hnorm c]⟩
  exact LinearIsometry.mk (target.extendOfNorm canonical).toLinearMap fun g ↦ by
    refine hdense.induction_on g (isClosed_eq (target.extendOfNorm canonical).continuous.norm
      continuous_norm) fun c ↦ ?_
    exact calc ‖target.extendOfNorm canonical (canonical c)‖ = ‖target c‖ :=
        congrArg norm (LinearMap.extendOfNorm_eq hdense hbound c)
      _ = ‖canonical c‖ := hnorm c

private theorem kolmogorovAnalysisIsometry_reproducingVec {X ι : Type*} {F : ι → X → ℂ}
    {K : X → X → ℂ} (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y))
    (hK : IsPosDefKernel K) (x : X) :
    kolmogorovAnalysisIsometry hF hK (reproducingVec K hK x) = conjFeatureLp hF x := by
  let canonical := Finsupp.linearCombination ℂ (reproducingVec K hK)
  let target := Finsupp.linearCombination ℂ (conjFeatureLp hF)
  have hdense : DenseRange canonical := denseRange_linearCombination_reproducingVec K hK
  have hbound : ∃ C : ℝ, ∀ c : X →₀ ℂ, ‖target c‖ ≤ C * ‖canonical c‖ :=
    ⟨1, fun c ↦ by
      simpa only [one_mul] using (c.norm_linearCombination_eq_of_inner_eq fun a b ↦
        (inner_conjFeatureLp hF a b).trans (inner_reproducingVec_self K hK a b).symm).le⟩
  have happ := LinearMap.extendOfNorm_eq hdense hbound (Finsupp.single x 1)
  simpa only [kolmogorovAnalysisIsometry, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe,
    canonical, target, Finsupp.linearCombination_single, one_smul] using happ

private theorem adjoint_kolmogorovAnalysisIsometry_eval {X ι : Type*} {F : ι → X → ℂ}
    {K : X → X → ℂ} (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y))
    (hK : IsPosDefKernel K) (c : lp (fun _ : ι ↦ ℂ) 2) (x : X) :
    ((kolmogorovAnalysisIsometry hF hK).toContinuousLinearMap.adjoint c) x =
      l2SynthesisMap F c x := by
  rw [← inner_reproducingVec K hK x, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, kolmogorovAnalysisIsometry_reproducingVec hF hK x,
    l2SynthesisMap_apply, ← (lp.hasSum_inner (𝕜 := ℂ) (conjFeatureLp hF x) c).tsum_eq]
  exact tsum_congr fun i ↦ by
    simp only [conjFeatureLp, RCLike.inner_apply, Complex.conj_conj, mul_comm]

/-- **Function-family synthesis theorem**: if `F : ι → X → ℂ` satisfies
`HasSum (fun i ↦ F i x * conj (F i y)) (K x y)` for all `x, y : X`, then `K` is positive definite
and for every proof `hK : IsPosDefKernel K`, each `F i` lifts uniquely to an element
`f i : KernelRKHS K hK` with `⇑(f i) = F i` such that `f` is a Parseval frame for
`KernelRKHS K hK`. -/
theorem exists_parsevalFrame_kernelRKHS_of_hasSum {X ι : Type*} {F : ι → X → ℂ}
    {K : X → X → ℂ} (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y))
    (hK : IsPosDefKernel K := isPosDefKernel_of_hasSum_mul_conj hF) :
    (∀ x : X, Memℓp (fun i ↦ F i x) 2) ∧
      ∃! f : ι → KernelRKHS K hK, (∀ i x, f i x = F i x) ∧ IsParsevalFrame f := by
  classical
  refine ⟨memℓp_of_hasSum_mul_conj hF, ?_⟩
  let S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] KernelRKHS K hK :=
    (kolmogorovAnalysisIsometry hF hK).toContinuousLinearMap.adjoint
  let f : ι → KernelRKHS K hK := fun i ↦ S (lp.single (E := fun _ : ι ↦ ℂ) 2 i 1)
  have hf_eval : ∀ i x, f i x = F i x := fun i x ↦ by
    rw [show f i = S (lp.single (E := fun _ : ι ↦ ℂ) 2 i 1) from rfl,
      adjoint_kolmogorovAnalysisIsometry_eval hF hK, l2SynthesisMap_apply, tsum_eq_single i]
    · simp
    · intro j hji; rw [lp.single_apply, Pi.single_eq_of_ne hji, zero_mul]
  have hf_parseval : IsParsevalFrame f := by
    rw [isParsevalFrame_iff_hasSum_scalarKernel]
    intro x y
    rw [scalarKernel_kernelRKHS]
    exact (hF x y).congr_fun fun i ↦ by rw [hf_eval, hf_eval]
  refine ⟨f, ⟨hf_eval, hf_parseval⟩, fun f' ⟨hf'_eval, _⟩ ↦ ?_⟩
  funext i; exact RKHS.ext fun x ↦ (hf'_eval i x).trans (hf_eval i x).symm

/-- Canonical lifted Parseval frame `ι → KernelRKHS K hK` attached to a function family
`F : ι → X → ℂ` expanding `K`. -/
def liftedParsevalFrame {X ι : Type*} (F : ι → X → ℂ) (K : X → X → ℂ)
    (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y))
    (hK : IsPosDefKernel K := isPosDefKernel_of_hasSum_mul_conj hF) :
    ι → KernelRKHS K hK :=
  (exists_parsevalFrame_kernelRKHS_of_hasSum hF hK).2.choose

/-- Pointwise evaluation of `liftedParsevalFrame`: `liftedParsevalFrame F K hF hK i x = F i x`. -/
@[simp, grind =]
theorem liftedParsevalFrame_apply {X ι : Type*} (F : ι → X → ℂ) (K : X → X → ℂ)
    (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y))
    (hK : IsPosDefKernel K) (i : ι) (x : X) :
    liftedParsevalFrame F K hF hK i x = F i x :=
  (exists_parsevalFrame_kernelRKHS_of_hasSum hF hK).2.choose_spec.1.1 i x

/-- `liftedParsevalFrame F K hF hK` is a Parseval frame for `KernelRKHS K hK`. -/
theorem isParsevalFrame_liftedParsevalFrame {X ι : Type*} (F : ι → X → ℂ) (K : X → X → ℂ)
    (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y))
    (hK : IsPosDefKernel K) :
    IsParsevalFrame (liftedParsevalFrame F K hF hK) :=
  (exists_parsevalFrame_kernelRKHS_of_hasSum hF hK).2.choose_spec.1.2

/-- **Sharp orthonormal basis criterion for kernel-expanding function families**: for
`F : ι → X → ℂ` satisfying `HasSum (fun i ↦ F i x * conj (F i y)) (K x y)`, the following are
equivalent:
1. `KernelRKHS K hK` admits an orthonormal basis `b` whose `i`-th element evaluates to `F i`;
2. every lifted vector `liftedParsevalFrame F K hF hK i` has unit norm in `KernelRKHS K hK`;
3. the `ℓ²(ι, ℂ)` synthesis map `c ↦ (x ↦ ∑' i, c i * F i x)` is injective. -/
theorem exists_hilbertBasis_kernelRKHS_iff_of_hasSum {X ι : Type*} {F : ι → X → ℂ}
    {K : X → X → ℂ} (hF : ∀ x y : X, HasSum (fun i ↦ F i x * conj (F i y)) (K x y))
    (hK : IsPosDefKernel K) :
    ((∃ b : HilbertBasis ι ℂ (KernelRKHS K hK), ∀ i x, b i x = F i x) ↔
        ∀ i : ι, ‖liftedParsevalFrame F K hF hK i‖ = 1) ∧
      ((∃ b : HilbertBasis ι ℂ (KernelRKHS K hK), ∀ i x, b i x = F i x) ↔
        Function.Injective (l2SynthesisMap F)) := by
  classical
  let f := liftedParsevalFrame F K hF hK
  have hf_eval : ∀ i x, f i x = F i x := liftedParsevalFrame_apply F K hF hK
  have hf_pf : IsParsevalFrame f := isParsevalFrame_liftedParsevalFrame F K hF hK
  have heq_b : (∃ b : HilbertBasis ι ℂ (KernelRKHS K hK), ∀ i x, b i x = F i x) ↔
      (∃ b : HilbertBasis ι ℂ (KernelRKHS K hK), ⇑b = f) :=
    ⟨fun ⟨b, hb⟩ ↦ ⟨b, funext fun i ↦ RKHS.ext fun x ↦ (hb i x).trans (hf_eval i x).symm⟩,
      fun ⟨b, hb⟩ ↦ ⟨b, fun i x ↦ by rw [congrFun hb i, hf_eval]⟩⟩
  refine ⟨heq_b.trans (isOrthonormalBasis_iff_forall_norm_eq_one hf_pf), ?_⟩
  rw [heq_b, isOrthonormalBasis_iff_forall_norm_eq_one hf_pf]
  let V := kolmogorovAnalysisIsometry hF hK
  let S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] KernelRKHS K hK := V.toContinuousLinearMap.adjoint
  have hS_eval : ∀ (c : lp (fun _ : ι ↦ ℂ) 2) (x : X), S c x = l2SynthesisMap F c x :=
    adjoint_kolmogorovAnalysisIsometry_eval hF hK
  have hf_eq_S : ∀ i : ι, f i = S (lp.single (E := fun _ : ι ↦ ℂ) 2 i 1) := fun i ↦
    RKHS.ext fun x ↦ by
      rw [hf_eval i x, hS_eval, l2SynthesisMap_apply, tsum_eq_single i]
      · simp
      · intro j hji; rw [lp.single_apply, Pi.single_eq_of_ne hji, zero_mul]
  have hVS : ∀ g : KernelRKHS K hK, S (V g) = g := fun g ↦
    ext_inner_right ℂ fun h ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
        V.inner_map_map]
  constructor
  · intro hnorm c₁ c₂ hc
    have hSc : S (c₁ - c₂) = 0 := RKHS.ext fun x ↦ by
      rw [map_sub, RKHS.coe_sub, Pi.sub_apply, hS_eval, hS_eval, congrFun hc x, sub_self,
        RKHS.coe_zero, Pi.zero_apply]
    have hVf_single : ∀ i : ι, V (f i) = lp.single (E := fun _ : ι ↦ ℂ) 2 i 1 := fun i ↦ by
      let eᵢ : lp (fun _ : ι ↦ ℂ) 2 := lp.single (E := fun _ : ι ↦ ℂ) 2 i 1
      have heᵢ_norm : ‖eᵢ‖ = 1 := by simp [eᵢ]
      have hdiff : ‖V (f i) - eᵢ‖ ^ 2 = 0 := by
        have hinner_Vf : ⟪V (f i), eᵢ⟫_ℂ = 1 := by
          rw [← LinearIsometry.coe_toContinuousLinearMap,
            ← ContinuousLinearMap.adjoint_inner_right]
          change ⟪f i, S eᵢ⟫_ℂ = 1
          rw [← hf_eq_S i, inner_self_eq_norm_sq_to_K, hnorm i]; simp
        rw [norm_sub_sq (𝕜 := ℂ), V.norm_map, hnorm i, heᵢ_norm, hinner_Vf]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    have hd : c₁ - c₂ = 0 := lp.ext (funext fun i ↦ by
      let eᵢ : lp (fun _ : ι ↦ ℂ) 2 := lp.single (E := fun _ : ι ↦ ℂ) 2 i 1
      have hi : ⟪eᵢ, c₁ - c₂⟫_ℂ = (c₁ - c₂ : lp (fun _ : ι ↦ ℂ) 2) i := by
        rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
      have h0 : ⟪eᵢ, c₁ - c₂⟫_ℂ = 0 := by
        rw [show eᵢ = V (f i) from (hVf_single i).symm, ← LinearIsometry.coe_toContinuousLinearMap,
          ← ContinuousLinearMap.adjoint_inner_right]
        change ⟪f i, S (c₁ - c₂)⟫_ℂ = 0
        rw [hSc, inner_zero_right]
      exact (hi.symm.trans h0).trans (by rw [lp.coeFn_zero, Pi.zero_apply]))
    exact sub_eq_zero.mp hd
  · intro hinj i
    have hS_inj : Function.Injective S := fun c₁ c₂ hS ↦
      hinj (funext fun x ↦ (hS_eval c₁ x).symm.trans ((congrArg (fun g ↦ g x) hS).trans
        (hS_eval c₂ x)))
    let eᵢ : lp (fun _ : ι ↦ ℂ) 2 := lp.single (E := fun _ : ι ↦ ℂ) 2 i 1
    calc ‖f i‖ = ‖S eᵢ‖ := by rw [hf_eq_S i]
      _ = ‖V (S eᵢ)‖ := (V.norm_map (S eᵢ)).symm
      _ = ‖eᵢ‖ := congrArg norm (hS_inj (hVS (S eᵢ)))
      _ = 1 := by simp [eᵢ]

/-- Sequence-indexed (`ℕ`) specialization of `exists_hilbertBasis_kernelRKHS_iff_of_hasSum`. -/
theorem exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum {X : Type*} {F : ℕ → X → ℂ}
    {K : X → X → ℂ} (hF : ∀ x y : X, HasSum (fun n : ℕ ↦ F n x * conj (F n y)) (K x y))
    (hK : IsPosDefKernel K) :
    ((∃ b : HilbertBasis ℕ ℂ (KernelRKHS K hK), ∀ n x, b n x = F n x) ↔
        ∀ n : ℕ, ‖liftedParsevalFrame F K hF hK n‖ = 1) ∧
      ((∃ b : HilbertBasis ℕ ℂ (KernelRKHS K hK), ∀ n x, b n x = F n x) ↔
        Function.Injective (l2SynthesisMap F)) :=
  exists_hilbertBasis_kernelRKHS_iff_of_hasSum hF hK

end KernelParseval

/-! ### 4. Szegő and Bergman kernels on the unit disk and discrepancy counterexamples -/

section UnitDiskSzego

/-- Open complex unit disk `\mathbb{D} = {z ∈ ℂ : ‖z‖ < 1}`. -/
def unitDisk : Set ℂ := Metric.ball (0 : ℂ) 1

/-- Definitional unfolding of `unitDisk`. -/
theorem unitDisk_def : unitDisk = Metric.ball (0 : ℂ) 1 := by rfl

/-- Membership in `unitDisk` is equivalent to `‖z‖ < 1`. -/
@[simp, grind =]
theorem mem_unitDisk_iff {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by simp [unitDisk]

/-- Every point of `unitDisk` has norm strictly less than `1`. -/
theorem norm_coe_unitDisk_lt_one (z : unitDisk) : ‖(z : ℂ)‖ < 1 := mem_unitDisk_iff.mp z.2

/-- For `z, w : unitDisk`, `‖conj w * z‖ < 1`. -/
theorem norm_conj_mul_lt_one_unitDisk (z w : unitDisk) : ‖conj (w : ℂ) * (z : ℂ)‖ < 1 := by
  rw [norm_mul, Complex.norm_conj]
  nlinarith [norm_coe_unitDisk_lt_one z, norm_coe_unitDisk_lt_one w,
    norm_nonneg (z : ℂ), norm_nonneg (w : ℂ)]

/-- For `z, w : unitDisk`, the denominator `1 - conj w * z` is nonzero. -/
theorem one_sub_conj_mul_ne_zero_unitDisk (z w : unitDisk) :
    1 - conj (w : ℂ) * (z : ℂ) ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by simpa [← h] using norm_conj_mul_lt_one_unitDisk z w)

/-- The Szegő reproducing kernel `K(z, w) = (1 - conj w * z)⁻¹` on `unitDisk`. -/
def szegoKernel (z w : unitDisk) : ℂ := (1 - conj (w : ℂ) * (z : ℂ))⁻¹

/-- Definitional unfolding of `szegoKernel`. -/
theorem szegoKernel_def (z w : unitDisk) :
    szegoKernel z w = (1 - conj (w : ℂ) * (z : ℂ))⁻¹ := by rfl

/-- Evaluation formula for `szegoKernel`. -/
@[simp, grind =]
theorem szegoKernel_apply (z w : unitDisk) :
    szegoKernel z w = (1 - conj (w : ℂ) * (z : ℂ))⁻¹ := by rfl

/-- The Bergman reproducing kernel `K_B(z, w) = ((1 - conj w * z) ^ 2)⁻¹` on `unitDisk`. -/
def bergmanKernel (z w : unitDisk) : ℂ := ((1 - conj (w : ℂ) * (z : ℂ)) ^ 2)⁻¹

/-- Definitional unfolding of `bergmanKernel`. -/
theorem bergmanKernel_def (z w : unitDisk) :
    bergmanKernel z w = ((1 - conj (w : ℂ) * (z : ℂ)) ^ 2)⁻¹ := by rfl

/-- Evaluation formula for `bergmanKernel`. -/
@[simp, grind =]
theorem bergmanKernel_apply (z w : unitDisk) :
    bergmanKernel z w = ((1 - conj (w : ℂ) * (z : ℂ)) ^ 2)⁻¹ := by rfl

/-- Geometric-series expansion of the Szegő kernel:
`HasSum (fun n : ℕ ↦ (z : ℂ) ^ n * (conj (w : ℂ)) ^ n) (szegoKernel z w)`. -/
theorem hasSum_szegoKernel (z w : unitDisk) :
    HasSum (fun n : ℕ ↦ (z : ℂ) ^ n * (conj (w : ℂ)) ^ n) (szegoKernel z w) := by
  rw [szegoKernel_apply]
  refine (hasSum_geometric_of_norm_lt_one (norm_conj_mul_lt_one_unitDisk z w)).congr_fun fun n ↦ ?_
  rw [mul_pow, mul_comm]

private theorem hasSum_monomial_szegoKernel (z w : unitDisk) :
    HasSum (fun n : ℕ ↦ (z : ℂ) ^ n * conj ((w : ℂ) ^ n)) (szegoKernel z w) :=
  (hasSum_szegoKernel z w).congr_fun fun _ ↦ by rw [map_pow]

/-- The Szegő kernel on `unitDisk` is positive definite. -/
theorem isPosDefKernel_szegoKernel : IsPosDefKernel szegoKernel :=
  isPosDefKernel_of_hasSum_mul_conj hasSum_monomial_szegoKernel

private theorem injective_l2SynthesisMap_monomial :
    Function.Injective (l2SynthesisMap (fun (n : ℕ) (z : unitDisk) ↦ (z : ℂ) ^ n)) := by
  intro c₁ c₂ hc
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm (c₁ - c₂)
  have hx_coeff : ∀ n : ℕ,
      fourierCoeff (x : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) =
        c₁ n - c₂ n := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_sub,
      Pi.sub_apply]
  have hx_eqOn : Set.EqOn x.diskFunction 0 (Metric.ball 0 1) := fun z hz ↦ by
    let z' : unitDisk := ⟨z, hz⟩
    have hz1 := congrFun hc z'
    simp only [l2SynthesisMap_apply] at hz1
    have hs1 : Summable fun n : ℕ ↦ c₁ n * (z : ℂ) ^ n := by
      have hm := (TauCeti.hardyBasis.repr.symm c₁).summable_norm_fourierCoeff_mul_pow
        (mem_unitDisk_iff.mp hz)
      exact hm.of_norm.congr fun n ↦ by
        rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply]
    have hs2 : Summable fun n : ℕ ↦ c₂ n * (z : ℂ) ^ n := by
      have hm := (TauCeti.hardyBasis.repr.symm c₂).summable_norm_fourierCoeff_mul_pow
        (mem_unitDisk_iff.mp hz)
      exact hm.of_norm.congr fun n ↦ by
        rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply]
    change x.diskFunction z = 0
    rw [TauCeti.HardySpace.diskFunction_def]
    simp_rw [hx_coeff, sub_mul]
    rw [hs1.tsum_sub hs2, hz1, sub_self]
  have hx0 : x = 0 := x.eqOn_diskFunction_zero_iff.mp hx_eqOn
  have hc_sub : c₁ - c₂ = 0 := by simpa [x] using congrArg TauCeti.hardyBasis.repr hx0
  exact sub_eq_zero.mp hc_sub

/-- Canonical monomial orthonormal basis `{z^n}_{n ∈ ℕ}` of the Szegő reproducing kernel Hilbert
space `KernelRKHS szegoKernel isPosDefKernel_szegoKernel`. -/
def szegoMonomialBasis :
    HilbertBasis ℕ ℂ (KernelRKHS szegoKernel isPosDefKernel_szegoKernel) :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum hasSum_monomial_szegoKernel
    isPosDefKernel_szegoKernel).2.mpr injective_l2SynthesisMap_monomial).choose

/-- Pointwise evaluation of the `n`-th Szegő monomial basis element:
`szegoMonomialBasis n z = (z : ℂ) ^ n`. -/
@[simp, grind =]
theorem szegoMonomialBasis_apply (n : ℕ) (z : unitDisk) :
    szegoMonomialBasis n z = (z : ℂ) ^ n :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum hasSum_monomial_szegoKernel
    isPosDefKernel_szegoKernel).2.mpr injective_l2SynthesisMap_monomial).choose_spec n z

/-- Separability of the canonical Szegő reproducing kernel Hilbert space
`KernelRKHS szegoKernel isPosDefKernel_szegoKernel`. -/
theorem separableSpace_kernelRKHS_szegoKernel :
    TopologicalSpace.SeparableSpace (KernelRKHS szegoKernel isPosDefKernel_szegoKernel) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  exact szegoMonomialBasis.repr.symm.toHomeomorph.isQuotientMap.separableSpace

/-- **Compiled-source discrepancy counterexample 1**: on the separable Szegő reproducing kernel
Hilbert space, at `z₀ = i / 2 ∈ \mathbb{D}` and `w₀ = 1 / 2 ∈ \mathbb{D}`, the conjugate-first
series `∑_n conj (e_n z₀) * e_n w₀` for the monomial orthonormal basis `e_n = szegoMonomialBasis n`
does *not* converge to `szegoKernel z₀ w₀` (its sum has opposite nonzero imaginary part). -/
theorem not_hasSum_conj_mul_szegoKernel :
    let z₀ : unitDisk := ⟨Complex.I / 2, by rw [mem_unitDisk_iff]; simp; norm_num⟩
    let w₀ : unitDisk := ⟨1 / 2, by rw [mem_unitDisk_iff]; norm_num⟩
    ¬ HasSum
        (fun n : ℕ ↦ conj (szegoMonomialBasis n z₀) * szegoMonomialBasis n w₀)
        (szegoKernel z₀ w₀) := by
  intro z₀ w₀ hbad
  have hgood :=
    ((HilbertBasis.isParsevalFrame szegoMonomialBasis).hasSum_conj_mul_scalarKernel_symm z₀ w₀).1
  rw [scalarKernel_kernelRKHS] at hgood
  have him_zero : (szegoKernel z₀ w₀).im = 0 :=
    Complex.conj_eq_iff_im.mp (hbad.unique hgood).symm
  have hval : szegoKernel z₀ w₀ = (1 - Complex.I / 4)⁻¹ := by
    simp only [szegoKernel_apply, z₀, w₀, map_div₀, map_one, map_ofNat]; ring_nf
  have him_ne : (szegoKernel z₀ w₀).im ≠ 0 := by
    rw [hval]
    have hne : (1 - Complex.I / 4 : ℂ) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg Complex.re h0; simp at h1
    have hprod : (1 - Complex.I / 4) * (1 + Complex.I / 4) = (17 / 16 : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    have hmul : (1 - Complex.I / 4)⁻¹ * (17 / 16 : ℂ) = 1 + Complex.I / 4 := by
      rw [← hprod, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hinv : (1 - Complex.I / 4)⁻¹ = (16 / 17 : ℂ) * (1 + Complex.I / 4) := by
      calc (1 - Complex.I / 4)⁻¹
          = (1 - Complex.I / 4)⁻¹ * (17 / 16 : ℂ) * (16 / 17 : ℂ) := by ring
        _ = (16 / 17 : ℂ) * (1 + Complex.I / 4) := by rw [hmul]; ring
    rw [hinv]; simp
  exact him_ne him_zero

/-- **Compiled-source discrepancy counterexample 2**: on the separable Szegő reproducing kernel
Hilbert space, the sequence `f_0 = (3/5) e_0`, `f_1 = (4/5) e_0`, `f_{n+2} = e_{n+1}` consists of
pairwise distinct functions on `unitDisk`, forms a Parseval frame expanding `szegoKernel`, yet is
not orthonormal and satisfies `‖f_0‖ ≠ 1`. -/
theorem exists_injective_parsevalFrame_not_orthonormal_szego :
    ∃ f : ℕ → KernelRKHS szegoKernel isPosDefKernel_szegoKernel,
      Function.Injective (fun n ↦ (⇑(f n) : unitDisk → ℂ)) ∧
        IsParsevalFrame f ∧
        (∀ z w : unitDisk, HasSum (fun n ↦ f n z * conj (f n w)) (szegoKernel z w)) ∧
        ¬ Orthonormal ℂ f ∧
        ‖f 0‖ ≠ 1 := by
  let f : ℕ → KernelRKHS szegoKernel isPosDefKernel_szegoKernel := fun
    | 0 => (3 / 5 : ℂ) • szegoMonomialBasis 0
    | 1 => (4 / 5 : ℂ) • szegoMonomialBasis 0
    | n + 2 => szegoMonomialBasis (n + 1)
  have hexp : ∀ z w : unitDisk, HasSum (fun n ↦ f n z * conj (f n w)) (szegoKernel z w) := by
    intro z w
    have hbase := hasSum_monomial_szegoKernel z w
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, pow_zero, map_one, mul_one]
      at hbase
    rw [← hasSum_nat_add_iff' 2]
    have hsplit : ∑ i ∈ Finset.range 2, f i z * conj (f i w) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [f, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, szegoMonomialBasis_apply,
        pow_zero, mul_one, map_div₀, map_ofNat]
      norm_num
    rw [hsplit]; exact hbase.congr_fun fun n ↦ by simp [f]
  have hnorm0 : ‖f 0‖ = 3 / 5 := by simp [f, norm_smul, szegoMonomialBasis.orthonormal.1 0]
  refine ⟨f, ?_, ?_, hexp, fun hortho ↦ by linarith [hortho.1 0], by linarith⟩
  · let z₁ : unitDisk := ⟨1 / 2, by rw [mem_unitDisk_iff]; norm_num⟩
    have hf0 : (f 0 z₁).re = 3 / 5 := by simp [f, z₁]
    have hf1 : (f 1 z₁).re = 4 / 5 := by simp [f, z₁]
    have hfm : ∀ m : ℕ, (f (m + 2) z₁).re = (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
      rw [show f (m + 2) z₁ = (((1 / 2 : ℝ) ^ (m + 1) : ℝ) : ℂ) by simp [f, z₁], Complex.ofReal_re]
    have hpow_le : ∀ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := fun m ↦ by
      calc (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) := pow_succ _ _
        _ ≤ 1 * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1 / 2 := one_mul _
    intro a b hab
    have hre_eq : (f a z₁).re = (f b z₁).re := congrArg (fun g : unitDisk → ℂ ↦ (g z₁).re) hab
    rcases a with _ | _ | ma <;> rcases b with _ | _ | mb
    · rfl
    · rw [hf0, hf1] at hre_eq; norm_num at hre_eq
    · rw [hf0, hfm mb] at hre_eq; linarith [hpow_le mb]
    · rw [hf1, hf0] at hre_eq; norm_num at hre_eq
    · rfl
    · rw [hf1, hfm mb] at hre_eq; linarith [hpow_le mb]
    · rw [hfm ma, hf0] at hre_eq; linarith [hpow_le ma]
    · rw [hfm ma, hf1] at hre_eq; linarith [hpow_le ma]
    · rw [hfm ma, hfm mb] at hre_eq
      have hinj := pow_right_injective₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hre_eq
      omega
  · rw [isParsevalFrame_iff_hasSum_scalarKernel]
    intro z w; rw [scalarKernel_kernelRKHS]; exact hexp z w

end UnitDiskSzego

/-! ### 5. Hadamard products, Loewner order, and the Szegő–Bergman hierarchy -/

section HadamardAndLoewner

/-- Pointwise (Hadamard / Schur) product `(K * L)(x, y) = K x y * L x y` of two complex kernels. -/
def hadamardProd {X : Type*} (K L : X → X → ℂ) (x y : X) : ℂ := K x y * L x y

/-- Definitional unfolding of `hadamardProd`. -/
theorem hadamardProd_def {X : Type*} (K L : X → X → ℂ) (x y : X) :
    hadamardProd K L x y = K x y * L x y := by rfl

/-- Evaluation formula for `hadamardProd`. -/
@[simp, grind =]
theorem hadamardProd_apply {X : Type*} (K L : X → X → ℂ) (x y : X) :
    hadamardProd K L x y = K x y * L x y := by rfl

/-- Pointwise (Hadamard / Schur) power `(K^n)(x, y) = (K x y) ^ n` of a complex kernel. -/
def hadamardPow {X : Type*} (K : X → X → ℂ) (n : ℕ) (x y : X) : ℂ := (K x y) ^ n

/-- Definitional unfolding of `hadamardPow`. -/
theorem hadamardPow_def {X : Type*} (K : X → X → ℂ) (n : ℕ) (x y : X) :
    hadamardPow K n x y = (K x y) ^ n := by rfl

/-- Evaluation formula for `hadamardPow`. -/
@[simp, grind =]
theorem hadamardPow_apply {X : Type*} (K : X → X → ℂ) (n : ℕ) (x y : X) :
    hadamardPow K n x y = (K x y) ^ n := by rfl

/-- Constant-one kernel `1(x, y) = 1` on `X × X`. -/
def constOneKernel (X : Type*) (_ _ : X) : ℂ := 1

/-- Definitional unfolding of `constOneKernel`. -/
theorem constOneKernel_def (X : Type*) (x y : X) : constOneKernel X x y = 1 := by rfl

/-- Evaluation formula for `constOneKernel`. -/
@[simp, grind =]
theorem constOneKernel_apply (X : Type*) (x y : X) : constOneKernel X x y = 1 := by rfl

/-- Zeroth Hadamard power equals `constOneKernel X`. -/
@[simp]
theorem hadamardPow_zero {X : Type*} (K : X → X → ℂ) :
    hadamardPow K 0 = constOneKernel X := by ext x y; simp

/-- First Hadamard power equals `K`. -/
@[simp]
theorem hadamardPow_one {X : Type*} (K : X → X → ℂ) :
    hadamardPow K 1 = K := by ext x y; simp

/-- Successor step for Hadamard powers:
`hadamardPow K (n + 1) = hadamardProd (hadamardPow K n) K`. -/
theorem hadamardPow_succ {X : Type*} (K : X → X → ℂ) (n : ℕ) :
    hadamardPow K (n + 1) = hadamardProd (hadamardPow K n) K := by ext x y; simp [pow_succ]

/-- The constant-one kernel `constOneKernel X` is positive definite. -/
theorem isPosDefKernel_constOneKernel (X : Type*) :
    IsPosDefKernel (constOneKernel X) := TauCeti.posSemidef_const_one

/-- Sum of two positive-definite kernels is positive definite. -/
theorem IsPosDefKernel.add {X : Type*} {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) : IsPosDefKernel (K + L) := Matrix.PosSemidef.add hK hL

/-- **Schur–Hadamard product theorem for positive-definite kernels**: if `K` and `L` are positive
definite on `X × X`, then `hadamardProd K L` is positive definite on `X × X`. -/
theorem IsPosDefKernel.hadamardProd {X : Type*} {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) :
    IsPosDefKernel (Papers.arxiv_2501_11206.hadamardProd K L) := by
  have heq : Matrix.of K ⊙ Matrix.of L = Papers.arxiv_2501_11206.hadamardProd K L := by
    ext x y; rfl
  exact heq ▸ hK.hadamard hL

/-- Every Hadamard power `hadamardPow K n` of a positive-definite kernel is positive definite. -/
theorem IsPosDefKernel.hadamardPow {X : Type*} {K : X → X → ℂ} (hK : IsPosDefKernel K) (n : ℕ) :
    IsPosDefKernel (Papers.arxiv_2501_11206.hadamardPow K n) :=
  Matrix.PosSemidef.hadamard_pow hK n

/-- **Loewner order on kernels**: `KernelLoewnerLe K L` holds when `L - K` is positive definite. -/
def KernelLoewnerLe {X : Type*} (K L : X → X → ℂ) : Prop := IsPosDefKernel (L - K)

/-- Definitional unfolding of `KernelLoewnerLe`. -/
theorem kernelLoewnerLe_def {X : Type*} (K L : X → X → ℂ) :
    KernelLoewnerLe K L = IsPosDefKernel (L - K) := by rfl

/-- Unfolding equivalence for `KernelLoewnerLe`. -/
@[simp, grind =]
theorem kernelLoewnerLe_iff {X : Type*} {K L : X → X → ℂ} :
    KernelLoewnerLe K L ↔ IsPosDefKernel (L - K) := by rfl

/-- Reflexivity of `KernelLoewnerLe`. -/
@[refl]
theorem KernelLoewnerLe.refl {X : Type*} (K : X → X → ℂ) : KernelLoewnerLe K K := by
  rw [kernelLoewnerLe_iff, sub_self, isPosDefKernel_iff]; exact Matrix.PosSemidef.zero

/-- Transitivity of `KernelLoewnerLe`. -/
theorem KernelLoewnerLe.trans {X : Type*} {K L M : X → X → ℂ}
    (hKL : KernelLoewnerLe K L) (hLM : KernelLoewnerLe L M) : KernelLoewnerLe K M := by
  rw [kernelLoewnerLe_iff, show M - K = (M - L) + (L - K) by abel]; exact hLM.add hKL

/-- Antisymmetry of `KernelLoewnerLe`: if `L - K` and `K - L` are both positive definite, then
`K = L`. -/
theorem KernelLoewnerLe.antisymm {X : Type*} {K L : X → X → ℂ}
    (hKL : KernelLoewnerLe K L) (hLK : KernelLoewnerLe L K) : K = L := by
  have hdiag : ∀ x : X, (L - K) x x = 0 := fun x ↦ by
    have h1 := hKL.re_diag_nonneg x
    have h2 := hLK.re_diag_nonneg x
    simp only [Pi.sub_apply, Complex.sub_re] at h1 h2
    exact Complex.ext (by simp; linarith) (hKL.im_diag_eq_zero x)
  ext x y
  exact (sub_eq_zero.mp (hKL.eq_zero_of_apply_self_eq_zero_left (hdiag x))).symm

/-- **Monotonicity of Hadamard powers above `1`**: if `K` is positive definite and
`KernelLoewnerLe (constOneKernel X) K`, then
`KernelLoewnerLe (hadamardPow K n) (hadamardPow K (n + 1))` for all `n : ℕ`. -/
theorem KernelLoewnerLe.hadamardPow_le_succ {X : Type*} {K : X → X → ℂ}
    (hK : IsPosDefKernel K) (h1 : KernelLoewnerLe (constOneKernel X) K) (n : ℕ) :
    KernelLoewnerLe (hadamardPow K n) (hadamardPow K (n + 1)) := by
  rw [kernelLoewnerLe_iff, show hadamardPow K (n + 1) - hadamardPow K n =
    hadamardProd (hadamardPow K n) (K - constOneKernel X) by ext x y; simp [pow_succ, mul_sub]]
  exact (hK.hadamardPow n).hadamardProd h1

/-- Monotonicity of Hadamard powers `hadamardPow K m ≤ hadamardPow K n` for `m ≤ n` whenever `K`
is positive definite and dominates `constOneKernel X`. -/
theorem KernelLoewnerLe.hadamardPow_mono {X : Type*} {K : X → X → ℂ}
    (hK : IsPosDefKernel K) (h1 : KernelLoewnerLe (constOneKernel X) K) {m n : ℕ} (hmn : m ≤ n) :
    KernelLoewnerLe (hadamardPow K m) (hadamardPow K n) := by
  induction hmn with
  | refl => exact KernelLoewnerLe.refl _
  | step _ ih => exact ih.trans (KernelLoewnerLe.hadamardPow_le_succ hK h1 _)

/-- The Bergman kernel equals the second Hadamard power of the Szegő kernel. -/
theorem bergmanKernel_eq_hadamardPow_szegoKernel :
    bergmanKernel = hadamardPow szegoKernel 2 := by
  ext z w; simp [bergmanKernel_apply, szegoKernel_apply, inv_pow]

/-- The Bergman kernel on `unitDisk` is positive definite. -/
theorem isPosDefKernel_bergmanKernel : IsPosDefKernel bergmanKernel := by
  rw [bergmanKernel_eq_hadamardPow_szegoKernel]; exact isPosDefKernel_szegoKernel.hadamardPow 2

/-- The Szegő kernel dominates the constant-one kernel in the Loewner order on `unitDisk`. -/
theorem constOneKernel_le_szegoKernel :
    KernelLoewnerLe (constOneKernel unitDisk) szegoKernel := by
  rw [kernelLoewnerLe_iff]
  refine isPosDefKernel_of_hasSum_mul_conj
    (F := fun (n : ℕ) (z : unitDisk) ↦ (z : ℂ) ^ (n + 1)) fun z w ↦ ?_
  have hbase := hasSum_monomial_szegoKernel z w
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, pow_zero, map_one, mul_one] at hbase
  simpa only [Pi.sub_apply, constOneKernel_apply] using hbase

/-- Successive Hadamard powers of the Szegő kernel are Loewner-monotone:
`KernelLoewnerLe (hadamardPow szegoKernel n) (hadamardPow szegoKernel (n + 1))`. -/
theorem szegoKernel_pow_le_succ (n : ℕ) :
    KernelLoewnerLe (hadamardPow szegoKernel n) (hadamardPow szegoKernel (n + 1)) :=
  KernelLoewnerLe.hadamardPow_le_succ isPosDefKernel_szegoKernel constOneKernel_le_szegoKernel n

/-- The Szegő kernel is dominated by the Bergman kernel in the Loewner order on `unitDisk`. -/
theorem szegoKernel_le_bergmanKernel : KernelLoewnerLe szegoKernel bergmanKernel := by
  rw [bergmanKernel_eq_hadamardPow_szegoKernel]
  simpa only [hadamardPow_one] using szegoKernel_pow_le_succ 1

/-- **Monotonicity of Hadamard products in the Loewner order**: if `K₁` and `L₂` are positive
definite and `K₁ ≤ K₂`, `L₁ ≤ L₂` in the Loewner order, then
`hadamardProd K₁ L₁ ≤ hadamardProd K₂ L₂`. -/
theorem KernelLoewnerLe.hadamardProd_mono {X : Type*} {K₁ K₂ L₁ L₂ : X → X → ℂ}
    (hK₁ : IsPosDefKernel K₁) (hL₂ : IsPosDefKernel L₂)
    (hK : KernelLoewnerLe K₁ K₂) (hL : KernelLoewnerLe L₁ L₂) :
    KernelLoewnerLe (hadamardProd K₁ L₁) (hadamardProd K₂ L₂) := by
  rw [kernelLoewnerLe_iff, show hadamardProd K₂ L₂ - hadamardProd K₁ L₁ =
    hadamardProd (K₂ - K₁) L₂ + hadamardProd K₁ (L₂ - L₁) by
      ext x y; simp only [Pi.sub_apply, Pi.add_apply, hadamardProd_apply]; ring]
  exact (hK.hadamardProd hL₂).add (hK₁.hadamardProd hL)

/-- Monotonicity of Hadamard products stated with all four positive-definiteness hypotheses. -/
theorem KernelLoewnerLe.hadamardProd_mono_of_isPosDefKernel {X : Type*}
    {K₁ K₂ L₁ L₂ : X → X → ℂ}
    (hK₁ : IsPosDefKernel K₁) (_hK₂ : IsPosDefKernel K₂)
    (_hL₁ : IsPosDefKernel L₁) (hL₂ : IsPosDefKernel L₂)
    (hK : KernelLoewnerLe K₁ K₂) (hL : KernelLoewnerLe L₁ L₂) :
    KernelLoewnerLe (hadamardProd K₁ L₁) (hadamardProd K₂ L₂) :=
  KernelLoewnerLe.hadamardProd_mono hK₁ hL₂ hK hL

end HadamardAndLoewner

end Papers.arxiv_2501_11206

end
