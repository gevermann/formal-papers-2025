module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuan-Cheng Chien, Ming-Hsuan Kang,
   "Spherical 2-Designs from Finite Group Orbits", arXiv:2508.12580,
   https://arxiv.org/abs/2508.12580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Tower
import TauCeti.Algebra.CentralSimple.Real

/-!
# Frobenius–Schur Division Algebra Carriers and $D$-Valued Formalism (`arXiv:2508.12580`)

Unified division-algebra infrastructure over $D \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$ for
`arxiv-2508.12580` (*Spherical 2-Designs from Finite Group Orbits*): Frobenius' classification of
finite-dimensional real division algebras, $D$-valued inner products, block-matrix structure and
real trace of right-multiplication operators, partial conjugations $\tau_X$, and the equivalence
between real $L^2(G)$ and $D$-valued orthogonality.

## Main declarations

* `Papers.arxiv_2508_12580.FrobeniusSchurType`, `FrobeniusSchurType.dim`,
  `FrobeniusSchurType.Carrier`, `FrobeniusSchurType.rePart`, `FrobeniusSchurType.reducedTrace`,
  `FrobeniusSchurType.stdBasis`: Frobenius–Schur type index, real dimension $d \in \{1, 2, 4\}$,
  division-algebra carrier, real-part functional, reduced trace $\mathrm{Tr}_D(\lambda) =
  d \mathrm{Re}(\lambda)$, and standard real orthonormal basis $\mathcal{I}_D$.
* `Papers.arxiv_2508_12580.nonempty_algEquiv_real_or_complex_or_quaternion`,
  `Papers.arxiv_2508_12580.exists_frobeniusSchurType_algEquiv`: Frobenius' classification of
  finite-dimensional real division algebras up to $\mathbb{R}$-algebra isomorphism.
* `Papers.arxiv_2508_12580.dInner`, `Papers.arxiv_2508_12580.rightMulLinear`,
  `Papers.arxiv_2508_12580.realFiberBasis`, `Papers.arxiv_2508_12580.fiberGroupedBasis`,
  `Papers.arxiv_2508_12580.toMatrix_realFiberBasis_rightMulLinear`,
  `Papers.arxiv_2508_12580.trace_rightMulLinear`: $D$-valued inner product, block-matrix
  structure of $R_\lambda$, and real trace $\mathrm{tr}_{\mathbb{R}}(R_\lambda) =
  n \mathrm{Tr}_D(\lambda)$.
* `Papers.arxiv_2508_12580.FrobeniusSchurType.partialConj`,
  `Papers.arxiv_2508_12580.partialConjSign`,
  `Papers.arxiv_2508_12580.sum_stdBasis_mul_star_partialConj`,
  `Papers.arxiv_2508_12580.realCoord`,
  `Papers.arxiv_2508_12580.realCoord_eq_sum_partialConj`,
  `Papers.arxiv_2508_12580.groupDInner`, `Papers.arxiv_2508_12580.groupRealInner`,
  `Papers.arxiv_2508_12580.dOrthogonal_iff_realCoord_orthonormal`: partial conjugations
  $\tau_X$, orthogonality sum and inversion identities, and real/$D$-valued orthogonality.

## Source correspondence

All references are to `main.tex` (up to `\end{document}`):
* Section 2.1 (lines 120–139): `FrobeniusSchurType`, `FrobeniusSchurType.stdBasis`, `dInner`,
  `realFiberBasis`, and `exists_frobeniusSchurType_algEquiv`.
* Section 2.2 (Theorem 2.1, lines 144–153): `rightMulLinear`,
  `toMatrix_realFiberBasis_rightMulLinear`, `toMatrix_realFiberBasis_rightMulLinear_diag`,
  `exists_offDiag_block_rightMulLinear_ne_zero`,
  `toMatrix_fiberGroupedBasis_rightMulLinear_offDiag`,
  `toMatrix_fiberGroupedBasis_rightMulLinear_diag`, and `trace_rightMulLinear`.
* Section 2.4 (Lemma 2.3, lines 209–224):
  `FrobeniusSchurType.partialConj`, `partialConjSign`, `sum_stdBasis_mul_star_partialConj`,
  `realCoord`, and `realCoord_eq_sum_partialConj`.
* Section 2.4 (Theorem 2.4, lines 229–310): `groupDInner`, `groupRealInner`, and
  `dOrthogonal_iff_realCoord_orthonormal`.

## Formalization notes

* In Theorem 2.1 (Section 2.2, lines 144–153), the text states that in the real basis
  $\mathcal{B} = \{e_j^{(X)}\}$ the matrix of $R_\lambda$ is block-diagonal with $d$ identical
  $n \times n$ blocks $\mathrm{Re}(\lambda) I_n$. In fact, when grouped by basis elements
  $X \in \mathcal{I}_D$, the $(b, a)$ block of size $n \times n$ is
  $\mathrm{Re}(\overline{e_b} e_a \lambda) I_n$: the $d$ diagonal $n \times n$ blocks
  ($b = a$) equal $\mathrm{Re}(\lambda) I_n$, whereas off-diagonal blocks ($b \ne a$) can
  be nonzero for non-real $\lambda$ (`exists_offDiag_block_rightMulLinear_ne_zero`); grouping
  instead by the $n$ $D$-fibers yields $n$ identical $d \times d$ diagonal blocks
  (`toMatrix_fiberGroupedBasis_rightMulLinear_offDiag`,
  `toMatrix_fiberGroupedBasis_rightMulLinear_diag`), and `trace_rightMulLinear` holds in general.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Quaternion RealInnerProductSpace
open Matrix

namespace Papers.arxiv_2508_12580

/-! ### 1. Frobenius–Schur Division Algebra Carriers and Standard Basis -/

/-- The three Frobenius–Schur division-algebra types over $\mathbb{R}$: real ($\mathbb{R}$),
complex ($\mathbb{C}$), and quaternionic ($\mathbb{H}$). -/
inductive FrobeniusSchurType where
  /-- Real type $\mathbb{R}$ (dimension $1$). -/
  | real
  /-- Complex type $\mathbb{C}$ (dimension $2$). -/
  | complex
  /-- Quaternionic type $\mathbb{H}$ (dimension $4$). -/
  | quat
  deriving DecidableEq, Repr

instance : Fintype FrobeniusSchurType where
  elems := ⟨([.real, .complex, .quat] : List FrobeniusSchurType), by decide⟩
  complete := by rintro (_ | _ | _) <;> simp

namespace FrobeniusSchurType

/-- Real vector-space dimension $d \in \{1, 2, 4\}$ associated with a Frobenius–Schur type. -/
@[simp] def dim : FrobeniusSchurType → ℕ
  | .real => 1
  | .complex => 2
  | .quat => 4

/-- The real dimension of every Frobenius–Schur type is strictly positive. -/
theorem dim_pos (t : FrobeniusSchurType) : 0 < t.dim := by
  cases t <;> decide

theorem dim_ne_zero (t : FrobeniusSchurType) : t.dim ≠ 0 :=
  (dim_pos t).ne'

/-- Canonical $\mathbb{R}$-division-algebra carrier associated with a Frobenius–Schur type. -/
@[reducible, simp] def Carrier : FrobeniusSchurType → Type
  | .real => ℝ
  | .complex => ℂ
  | .quat => Quaternion ℝ

/-- Canonical normed division ring structure on `t.Carrier`. -/
noncomputable instance instNormedDivisionRingCarrier :
    (t : FrobeniusSchurType) → NormedDivisionRing t.Carrier
  | .real => inferInstance
  | .complex => inferInstance
  | .quat => inferInstance

/-- Canonical real inner product space structure on `t.Carrier`. -/
noncomputable instance instInnerProductSpaceCarrier :
    (t : FrobeniusSchurType) → InnerProductSpace ℝ t.Carrier
  | .real => inferInstance
  | .complex => inferInstance
  | .quat => inferInstance

/-- Canonical $\mathbb{R}$-algebra structure on `t.Carrier`, compatible with its real module
structure. -/
noncomputable instance instAlgebraCarrier (t : FrobeniusSchurType) : Algebra ℝ t.Carrier where
  algebraMap :=
    match t with
    | .real => algebraMap ℝ ℝ
    | .complex => algebraMap ℝ ℂ
    | .quat => algebraMap ℝ (Quaternion ℝ)
  commutes' r x := by cases t <;> exact Algebra.commutes r x
  smul_def' r x := by cases t <;> exact Algebra.smul_def r x

/-- Canonical involutive star-ring structure on `t.Carrier`. -/
noncomputable instance instStarRingCarrier : (t : FrobeniusSchurType) → StarRing t.Carrier
  | .real => inferInstance
  | .complex => inferInstance
  | .quat => inferInstance

/-- Compatibility of conjugation on `t.Carrier` with real scalar multiplication. -/
noncomputable instance instStarModuleCarrier (t : FrobeniusSchurType) : StarModule ℝ t.Carrier where
  star_smul := by
    cases t
    · intro r x; exact star_smul r x
    · intro r x; exact star_smul r x
    · intro r x; ext <;> simp

/-- Finite-dimensionality of `t.Carrier` over $\mathbb{R}$. -/
instance instFiniteDimensionalCarrier :
    (t : FrobeniusSchurType) → FiniteDimensional ℝ t.Carrier
  | .real => inferInstance
  | .complex => inferInstance
  | .quat => inferInstance

/-- Characteristic-zero property of `t.Carrier`. -/
instance instCharZeroCarrier (t : FrobeniusSchurType) : CharZero t.Carrier where
  cast_injective m n h := by
    cases t
    · exact Nat.cast_injective h
    · exact Nat.cast_injective h
    · exact Nat.cast_injective (congrArg QuaternionAlgebra.re h)

/-- The real vector-space dimension of `t.Carrier` equals `t.dim`. -/
theorem finrank_carrier (t : FrobeniusSchurType) : Module.finrank ℝ t.Carrier = t.dim := by
  cases t with
  | real => exact Module.finrank_self ℝ
  | complex => exact Complex.finrank_real_complex
  | quat => exact Quaternion.finrank_eq_four

/-- The $\mathbb{R}$-linear real-part projection $\mathrm{Re} : D \to \mathbb{R}$. -/
noncomputable def rePart : (t : FrobeniusSchurType) → t.Carrier →ₗ[ℝ] ℝ
  | .real => LinearMap.id
  | .complex => Complex.reLm
  | .quat => QuaternionAlgebra.reₗ (-1) 0 (-1)

@[simp] theorem rePart_real (x : ℝ) : FrobeniusSchurType.real.rePart x = x := rfl

@[simp] theorem rePart_complex (z : ℂ) : FrobeniusSchurType.complex.rePart z = z.re := rfl

@[simp] theorem rePart_quat (q : Quaternion ℝ) : FrobeniusSchurType.quat.rePart q = q.re := rfl

/-- Reduced trace $\mathrm{Tr}_D(\lambda) = d \cdot \mathrm{Re}(\lambda)$ on
`t.Carrier`. -/
noncomputable def reducedTrace (t : FrobeniusSchurType) (x : t.Carrier) : ℝ :=
  (t.dim : ℝ) * t.rePart x

/-- Definitional unfolding of `FrobeniusSchurType.reducedTrace`. -/
theorem reducedTrace_def (t : FrobeniusSchurType) (x : t.Carrier) :
    t.reducedTrace x = (t.dim : ℝ) * t.rePart x := rfl

/-- The real part of a real scalar in `t.Carrier` is that scalar itself. -/
@[simp] theorem rePart_algebraMap (t : FrobeniusSchurType) (r : ℝ) :
    t.rePart (algebraMap ℝ t.Carrier r) = r := by
  cases t with
  | real => rfl
  | complex => exact Complex.ofReal_re r
  | quat => rfl

/-- The real part of the multiplicative identity $1 \in D$ is $1$. -/
@[simp] theorem rePart_one (t : FrobeniusSchurType) : t.rePart 1 = 1 := by
  simpa using t.rePart_algebraMap 1

/-- Conjugation preserves the real part on `t.Carrier`. -/
@[simp] theorem rePart_star (t : FrobeniusSchurType) (x : t.Carrier) :
    t.rePart (star x) = t.rePart x := by
  cases t with
  | real => rfl
  | complex => exact Complex.conj_re x
  | quat => rw [rePart_quat, rePart_quat]; simp

/-- The real part is cyclic (symmetric on products) in `t.Carrier`. -/
theorem rePart_mul_comm (t : FrobeniusSchurType) (x y : t.Carrier) :
    t.rePart (x * y) = t.rePart (y * x) := by
  cases t with
  | real => exact mul_comm x y
  | complex =>
    rw [rePart_complex, rePart_complex, Complex.mul_re, Complex.mul_re]
    ring
  | quat =>
    rw [rePart_quat, rePart_quat, Quaternion.re_mul, Quaternion.re_mul]
    ring

/-- For every $x \in D$, $\mathrm{Re}(\overline{x} x) \ge 0$. -/
theorem rePart_star_mul_self (t : FrobeniusSchurType) (x : t.Carrier) :
    0 ≤ t.rePart (star x * x) := by
  cases t with
  | real => exact mul_self_nonneg x
  | complex =>
    rw [rePart_complex, Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  | quat =>
    rw [rePart_quat, Quaternion.re_mul]
    simp
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

/-- The canonical real inner product on `t.Carrier` equals $\mathrm{Re}(\overline{x} y)$. -/
theorem inner_carrier_eq_rePart (t : FrobeniusSchurType) (x y : t.Carrier) :
    ⟪x, y⟫_ℝ = t.rePart (star x * y) := by
  cases t with
  | real =>
    rw [RCLike.inner_apply, conj_trivial, rePart_real, star_trivial, mul_comm]
  | complex =>
    dsimp only [Carrier] at *
    rw [Complex.inner, rePart_complex, RCLike.star_def, Complex.mul_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  | quat =>
    rw [Quaternion.inner_def, rePart_quat, Quaternion.re_mul]
    simp

/-- Underlying standard basis vector family (`![1]`, `![1, I]`, or `![1, i, j, k]`) of
`t.Carrier`. -/
def stdVec : (t : FrobeniusSchurType) → Fin t.dim → t.Carrier
  | .real => ![1]
  | .complex => ![1, Complex.I]
  | .quat => ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

theorem stdVec_quat_zero : stdVec .quat ⟨0, by decide⟩ = 1 := rfl

theorem stdVec_quat_one : stdVec .quat ⟨1, by decide⟩ = ⟨0, 1, 0, 0⟩ := rfl

@[simp] theorem stdVec_quat_two : stdVec .quat ⟨2, by decide⟩ = ⟨0, 0, 1, 0⟩ := rfl

@[simp] theorem stdVec_quat_three : stdVec .quat ⟨3, by decide⟩ = ⟨0, 0, 0, 1⟩ := rfl

/-- Orthonormality of the standard basis vectors `stdVec t` in `t.Carrier`. -/
theorem orthonormal_stdVec (t : FrobeniusSchurType) : Orthonormal ℝ (stdVec t) := by
  rw [orthonormal_iff_ite]
  intro i j
  cases t with
  | real =>
    dsimp only [Carrier, dim] at i j ⊢
    fin_cases i; fin_cases j; simp [stdVec]
  | complex =>
    dsimp only [Carrier, dim] at i j ⊢
    fin_cases i <;> fin_cases j <;> simp [stdVec]
  | quat =>
    dsimp only [Carrier, dim] at i j ⊢
    fin_cases i <;> fin_cases j <;>
      rw [Quaternion.inner_def] <;> simp [stdVec, Fin.zero_eta, Fin.mk_one]

/-- Standard real orthonormal basis $\mathcal{I}_D$ of `t.Carrier` (`![1]`, `![1, I]`, or
`![1, i, j, k]`). -/
noncomputable def stdBasis (t : FrobeniusSchurType) :
    OrthonormalBasis (Fin t.dim) ℝ t.Carrier :=
  OrthonormalBasis.mk (orthonormal_stdVec t)
    ((orthonormal_stdVec t).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_carrier])).ge

theorem stdBasis_apply (t : FrobeniusSchurType) (a : Fin t.dim) :
    t.stdBasis a = stdVec t a := by
  rw [stdBasis, OrthonormalBasis.coe_mk]

/-- The $0$-th element of the standard basis $\mathcal{I}_D$ is $1$. -/
theorem stdBasis_zero (t : FrobeniusSchurType) :
    t.stdBasis ⟨0, t.dim_pos⟩ = 1 := by
  rw [stdBasis_apply]
  cases t <;> rfl

private lemma stdBasis_unary_cases (P : (t : FrobeniusSchurType) → t.Carrier → Fin t.dim → Prop)
    (hR : P .real 1 ⟨0, by decide⟩)
    (hC0 : P .complex 1 ⟨0, by decide⟩) (hC1 : P .complex Complex.I ⟨1, by decide⟩)
    (hH0 : P .quat 1 ⟨0, by decide⟩) (hH1 : P .quat ⟨0, 1, 0, 0⟩ ⟨1, by decide⟩)
    (hH2 : P .quat ⟨0, 0, 1, 0⟩ ⟨2, by decide⟩) (hH3 : P .quat ⟨0, 0, 0, 1⟩ ⟨3, by decide⟩)
    (t : FrobeniusSchurType) (a : Fin t.dim) :
    P t (t.stdBasis a) a := by
  rw [stdBasis_apply]
  cases t with
  | real =>
    dsimp only [Carrier, dim] at a ⊢
    fin_cases a; exact hR
  | complex =>
    dsimp only [Carrier, dim] at a ⊢
    fin_cases a
    · exact hC0
    · exact hC1
  | quat =>
    dsimp only [Carrier, dim] at a ⊢
    fin_cases a
    · exact hH0
    · exact hH1
    · exact hH2
    · exact hH3

/-- Conjugation acts on $\mathcal{I}_D$ by fixing $1$ and negating all imaginary basis units. -/
theorem star_stdBasis (t : FrobeniusSchurType) (a : Fin t.dim) :
    star (t.stdBasis a) = if a.1 = 0 then t.stdBasis a else -(t.stdBasis a) :=
  stdBasis_unary_cases (fun _ x a ↦ star x = if a.1 = 0 then x else -x)
    (by simp) (by simp) (by simp)
    (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) t a

/-- Every standard basis element satisfies $X \overline{X} = 1$. -/
theorem stdBasis_mul_star_self (t : FrobeniusSchurType) (a : Fin t.dim) :
    t.stdBasis a * star (t.stdBasis a) = 1 :=
  stdBasis_unary_cases (fun _ x _ ↦ x * star x = 1)
    (by simp) (by simp) (by simp)
    (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) t a

/-- Every standard basis element satisfies $\overline{X} X = 1$. -/
theorem star_stdBasis_mul_self (t : FrobeniusSchurType) (a : Fin t.dim) :
    star (t.stdBasis a) * t.stdBasis a = 1 :=
  stdBasis_unary_cases (fun _ x _ ↦ star x * x = 1)
    (by simp) (by simp) (by simp)
    (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) t a

theorem stdVec_quat_mul_star_self (a : Fin FrobeniusSchurType.quat.dim) :
    stdVec .quat a * star (stdVec .quat a) = 1 := by
  dsimp only [dim] at a
  fin_cases a <;> ext <;> simp [stdVec, Fin.zero_eta, Fin.mk_one]

theorem star_stdVec_quat_mul_self (a : Fin FrobeniusSchurType.quat.dim) :
    star (stdVec .quat a) * stdVec .quat a = 1 := by
  dsimp only [dim] at a
  fin_cases a <;> ext <;> simp [stdVec, Fin.zero_eta, Fin.mk_one]

private def quatMulTable (a b : Fin 4) : ℝ × Fin 4 :=
  match a.1, b.1 with
  | 0, _ => (1, b)
  | _, 0 => (1, a)
  | 1, 1 | 2, 2 | 3, 3 => (-1, 0)
  | 1, 2 => (1, 3)
  | 2, 1 => (-1, 3)
  | 2, 3 => (1, 1)
  | 3, 2 => (-1, 1)
  | 3, 1 => (1, 2)
  | 1, 3 => (-1, 2)
  | _, _ => (1, 0)

/-- The standard basis $\mathcal{I}_D$ is closed under multiplication up to sign $\pm 1$. -/
theorem stdBasis_mul_sign (t : FrobeniusSchurType) (a b : Fin t.dim) :
    ∃ s : ℝ, ∃ c : Fin t.dim,
      (s = 1 ∨ s = -1) ∧ t.stdBasis a * t.stdBasis b = s • t.stdBasis c := by
  simp only [stdBasis_apply]
  cases t with
  | real =>
    dsimp only [Carrier, dim] at a b ⊢
    fin_cases a; fin_cases b; exact ⟨1, 0, Or.inl rfl, by simp [stdVec]⟩
  | complex =>
    dsimp only [Carrier, dim] at a b ⊢
    fin_cases a <;> fin_cases b
    · exact ⟨1, 0, Or.inl rfl, by simp [stdVec]⟩
    · exact ⟨1, 1, Or.inl rfl, by simp [stdVec]⟩
    · exact ⟨1, 1, Or.inl rfl, by simp [stdVec]⟩
    · exact ⟨-1, 0, Or.inr rfl, by simp [stdVec]⟩
  | quat =>
    dsimp only [Carrier, dim] at a b ⊢
    refine ⟨(quatMulTable a b).1, (quatMulTable a b).2, ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [quatMulTable]
    · fin_cases a <;> fin_cases b <;> ext <;>
        simp [quatMulTable, stdVec, Fin.zero_eta, Fin.mk_one]

end FrobeniusSchurType

/-! ### 2. Frobenius' Classification of Finite-Dimensional Real Division Algebras -/

private theorem nonempty_algEquiv_complex_of_algebra (D : Type*) [DivisionRing D]
    [Algebra ℝ D] [Algebra ℂ D] [IsScalarTower ℝ ℂ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℂ) := by
  have : Module.Finite ℂ D := Module.Finite.right ℝ ℂ D
  have : Algebra.IsIntegral ℂ D := Algebra.IsIntegral.of_finite ℂ D
  let ψ : D ≃ₐ[ℂ] ℂ :=
    (AlgEquiv.ofBijective (Algebra.ofId ℂ D) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  exact ⟨ψ.restrictScalars ℝ⟩

private theorem nonempty_algEquiv_complex_of_center_equiv (D : Type*) [DivisionRing D]
    [Algebra ℝ D] [hfin : FiniteDimensional ℝ D] (e : Subalgebra.center ℝ D ≃ₐ[ℝ] ℂ) :
    Nonempty (D ≃ₐ[ℝ] ℂ) := by
  let φ : ℂ →+* D := (Subalgebra.center ℝ D).val.toRingHom.comp e.symm.toRingHom
  let _ : Algebra ℂ D :=
    RingHom.toAlgebra' φ fun c x ↦ (Subalgebra.mem_center_iff.mp (e.symm c).2 x).symm
  have _ : IsScalarTower ℝ ℂ D :=
    { smul_assoc := fun r c x ↦ by
        change φ (r • c) * x = r • (φ c * x)
        have hval : φ (r • c) = r • φ c := congrArg Subtype.val (map_smul e.symm r c)
        rw [hval, smul_mul_assoc] }
  have hmod_eq : (Algebra.toModule : Module ℝ D) = Module.complexToReal D :=
    Module.ext (funext fun r ↦ funext fun x ↦ by
      change r • x = φ (algebraMap ℝ ℂ r) * x
      have hmap : e.symm (algebraMap ℝ ℂ r) = algebraMap ℝ (Subalgebra.center ℝ D) r :=
        AlgHom.commutes (e.symm : ℂ →ₐ[ℝ] Subalgebra.center ℝ D) r
      rw [Algebra.smul_def,
        show φ (algebraMap ℝ ℂ r) =
          (Subalgebra.center ℝ D).val (e.symm (algebraMap ℝ ℂ r)) from rfl, hmap]
      rfl)
  have : @FiniteDimensional ℝ D _ _ (Module.complexToReal D) := hmod_eq ▸ hfin
  exact nonempty_algEquiv_complex_of_algebra D

/-- **Frobenius' theorem**: every finite-dimensional associative division algebra over $\mathbb{R}$
is $\mathbb{R}$-algebra isomorphic to $\mathbb{R}$, $\mathbb{C}$, or the Hamilton quaternions
$\mathbb{H}[\mathbb{R}]$. -/
theorem nonempty_algEquiv_real_or_complex_or_quaternion (D : Type*) [DivisionRing D]
    [Algebra ℝ D] [hfin : FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] Quaternion ℝ) := by
  let _ : Field (Subalgebra.center ℝ D) :=
    (IsField.of_isDomain_of_finite ℝ (Subalgebra.center ℝ D)).toField
  have _ : Algebra.IsAlgebraic ℝ (Subalgebra.center ℝ D) :=
    Algebra.IsAlgebraic.of_finite ℝ (Subalgebra.center ℝ D)
  rcases Real.nonempty_algEquiv_or (Subalgebra.center ℝ D) with hR | hC
  · obtain ⟨e⟩ := hR
    have _ : Algebra.IsCentral ℝ D :=
      ⟨fun x hx ↦ by
        rw [Algebra.mem_bot]
        have h1 : algebraMap ℝ (Subalgebra.center ℝ D) (e ⟨x, hx⟩) = ⟨x, hx⟩ :=
          e.injective (by simp [AlgEquiv.commutes])
        exact ⟨e ⟨x, hx⟩, congrArg Subtype.val h1⟩⟩
    rcases TauCeti.nonempty_algEquiv_real_or_quaternion D with hDR | hDH
    · exact Or.inl hDR
    · exact Or.inr (Or.inr hDH)
  · obtain ⟨e⟩ := hC
    exact Or.inr (Or.inl (nonempty_algEquiv_complex_of_center_equiv D e))

/-- Every finite-dimensional real associative division algebra is $\mathbb{R}$-algebra isomorphic
to `t.Carrier` for some `t : FrobeniusSchurType`. -/
theorem exists_frobeniusSchurType_algEquiv (D : Type*) [DivisionRing D] [Algebra ℝ D]
    [FiniteDimensional ℝ D] :
    ∃ t : FrobeniusSchurType, Nonempty (D ≃ₐ[ℝ] t.Carrier) := by
  rcases nonempty_algEquiv_real_or_complex_or_quaternion D with hR | hC | hH
  · exact ⟨.real, hR⟩
  · exact ⟨.complex, hC⟩
  · exact ⟨.quat, hH⟩

/-! ### 3. $D$-Valued Inner Product and Trace of Right Multiplication -/

/-- Canonical $D$-valued Hermitian inner product
$\langle u, v \rangle_D = \sum_j \overline{u_j} v_j$ on $D^n$. -/
noncomputable def dInner (t : FrobeniusSchurType) {n : ℕ} (u v : Fin n → t.Carrier) : t.Carrier :=
  ∑ j : Fin n, star (u j) * v j

/-- Definitional unfolding of `dInner`. -/
theorem dInner_def (t : FrobeniusSchurType) {n : ℕ} (u v : Fin n → t.Carrier) :
    dInner t u v = ∑ j : Fin n, star (u j) * v j := rfl

@[simp] theorem dInner_zero_left (t : FrobeniusSchurType) {n : ℕ} (v : Fin n → t.Carrier) :
    dInner t 0 v = 0 := by simp [dInner]

@[simp] theorem dInner_zero_right (t : FrobeniusSchurType) {n : ℕ} (u : Fin n → t.Carrier) :
    dInner t u 0 = 0 := by simp [dInner]

theorem dInner_add_left (t : FrobeniusSchurType) {n : ℕ} (u₁ u₂ v : Fin n → t.Carrier) :
    dInner t (u₁ + u₂) v = dInner t u₁ v + dInner t u₂ v := by
  simp only [dInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem dInner_add_right (t : FrobeniusSchurType) {n : ℕ} (u v₁ v₂ : Fin n → t.Carrier) :
    dInner t u (v₁ + v₂) = dInner t u v₁ + dInner t u v₂ := by
  simp only [dInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dInner_smul_left (t : FrobeniusSchurType) {n : ℕ} (r : ℝ)
    (u v : Fin n → t.Carrier) :
    dInner t (r • u) v = r • dInner t u v := by
  simp only [dInner, Pi.smul_apply, star_smul, star_trivial, smul_mul_assoc, Finset.smul_sum]

theorem dInner_smul_right (t : FrobeniusSchurType) {n : ℕ} (r : ℝ)
    (u v : Fin n → t.Carrier) :
    dInner t u (r • v) = r • dInner t u v := by
  simp only [dInner, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

theorem dInner_mul_left (t : FrobeniusSchurType) {n : ℕ} (u v : Fin n → t.Carrier)
    (c : t.Carrier) :
    dInner t (fun j ↦ u j * c) v = star c * dInner t u v := by
  simp only [dInner, star_mul, Finset.mul_sum, mul_assoc]

theorem dInner_mul_right (t : FrobeniusSchurType) {n : ℕ} (u v : Fin n → t.Carrier)
    (c : t.Carrier) :
    dInner t u (fun j ↦ v j * c) = dInner t u v * c := by
  simp only [dInner, Finset.sum_mul, mul_assoc]

/-- Conjugate symmetry $\overline{\langle u, v \rangle_D} = \langle v, u \rangle_D$. -/
theorem star_dInner (t : FrobeniusSchurType) {n : ℕ} (u v : Fin n → t.Carrier) :
    star (dInner t u v) = dInner t v u := by
  simp only [dInner, star_sum, star_mul, star_star]

/-- Nonnegativity of $\mathrm{Re}(\langle u, u \rangle_D)$. -/
theorem rePart_dInner_self_nonneg (t : FrobeniusSchurType) {n : ℕ} (u : Fin n → t.Carrier) :
    0 ≤ t.rePart (dInner t u u) := by
  rw [dInner, map_sum]
  exact Finset.sum_nonneg fun j _ ↦ t.rePart_star_mul_self (u j)

/-- The real part of $\langle u, v \rangle_D$ equals the Euclidean real inner product
$\sum_j \langle u_j, v_j \rangle_{\mathbb{R}}$. -/
theorem rePart_dInner_eq_inner (t : FrobeniusSchurType) {n : ℕ} (u v : Fin n → t.Carrier) :
    t.rePart (dInner t u v) = ∑ j : Fin n, ⟪u j, v j⟫_ℝ := by
  rw [dInner, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    (FrobeniusSchurType.inner_carrier_eq_rePart t (u j) (v j)).symm

/-- Positive-definiteness of the $D$-valued inner product: $\langle u, u \rangle_D = 0$ if and
only if $u = 0$. -/
theorem dInner_self_eq_zero_iff (t : FrobeniusSchurType) {n : ℕ} (u : Fin n → t.Carrier) :
    dInner t u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact dInner_zero_left t 0⟩
  have hsum : ∑ j : Fin n, ⟪u j, u j⟫_ℝ = 0 := by
    rw [← rePart_dInner_eq_inner, h, map_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ real_inner_self_nonneg).mp hsum
  ext j
  exact inner_self_eq_zero.mp (hall j (Finset.mem_univ j))

/-- Right multiplication $R_\lambda(v)_j = v_j \cdot \lambda$ as an $\mathbb{R}$-linear operator
on $D^n$. -/
noncomputable def rightMulLinear (t : FrobeniusSchurType) (n : ℕ) (lam : t.Carrier) :
    (Fin n → t.Carrier) →ₗ[ℝ] (Fin n → t.Carrier) where
  toFun v j := v j * lam
  map_add' u v := by ext j; exact add_mul (u j) (v j) lam
  map_smul' r v := by ext j; exact smul_mul_assoc r (v j) lam

@[simp] theorem rightMulLinear_apply (t : FrobeniusSchurType) (n : ℕ) (lam : t.Carrier)
    (v : Fin n → t.Carrier) (j : Fin n) :
    rightMulLinear t n lam v j = v j * lam := rfl

/-- Real basis $\mathcal{B} = \{e_j^{(X)} = e_j \cdot X\}$ of $D^n$, indexed by
`(a, j) : Fin t.dim × Fin n`. -/
noncomputable def realFiberBasis (t : FrobeniusSchurType) (n : ℕ) :
    Module.Basis (Fin t.dim × Fin n) ℝ (Fin n → t.Carrier) :=
  (Pi.basis fun _ : Fin n ↦ t.stdBasis.toBasis).reindex
    ((Equiv.sigmaEquivProd (Fin n) (Fin t.dim)).trans (Equiv.prodComm (Fin n) (Fin t.dim)))

theorem realFiberBasis_apply (t : FrobeniusSchurType) (n : ℕ)
    (p : Fin t.dim × Fin n) :
    realFiberBasis t n p = Pi.single p.2 (t.stdBasis p.1) := by
  rw [realFiberBasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Equiv.sigmaEquivProd_symm_apply, Prod.fst_swap,
    Prod.snd_swap, Pi.basis_apply, OrthonormalBasis.coe_toBasis]

/-- Coordinate representation of `v : Fin n → t.Carrier` in `realFiberBasis`. -/
theorem realFiberBasis_repr_apply (t : FrobeniusSchurType) (n : ℕ)
    (v : Fin n → t.Carrier) (p : Fin t.dim × Fin n) :
    (realFiberBasis t n).repr v p = ⟪t.stdBasis p.1, v p.2⟫_ℝ := by
  rw [realFiberBasis, Module.Basis.repr_reindex_apply, Equiv.symm_trans_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Equiv.sigmaEquivProd_symm_apply, Prod.fst_swap,
    Prod.snd_swap, Pi.basis_repr]
  exact OrthonormalBasis.repr_apply_apply t.stdBasis (v p.2) p.1

private theorem toMatrix_realFiberBasis_rightMulLinear_entry (t : FrobeniusSchurType) (n : ℕ)
    (lam : t.Carrier) (b a : Fin t.dim) (i j : Fin n) :
    LinearMap.toMatrix (realFiberBasis t n) (realFiberBasis t n)
      (rightMulLinear t n lam) (b, i) (a, j) =
      if i = j then t.rePart (star (t.stdBasis b) * t.stdBasis a * lam) else 0 := by
  rw [LinearMap.toMatrix_apply, realFiberBasis_repr_apply, realFiberBasis_apply,
    rightMulLinear_apply]
  dsimp only
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, ite_eq_left rfl, FrobeniusSchurType.inner_carrier_eq_rePart t, mul_assoc]
  · rw [Pi.single_eq_of_ne hij, zero_mul, inner_zero_right, ite_eq_right hij]

/-- Exact $n \times n$ block `(b, a)` of $R_\lambda$ in the real basis `realFiberBasis`:
the `(b, a)` block equals $\mathrm{Re}(\overline{e_b} e_a \lambda) \cdot I_n$. -/
theorem toMatrix_realFiberBasis_rightMulLinear (t : FrobeniusSchurType) (n : ℕ)
    (lam : t.Carrier) (b a : Fin t.dim) :
    (LinearMap.toMatrix (realFiberBasis t n) (realFiberBasis t n)
      (rightMulLinear t n lam)).submatrix (Prod.mk b) (Prod.mk a) =
      t.rePart (star (t.stdBasis b) * t.stdBasis a * lam) • 1 := by
  ext i j
  rw [Matrix.submatrix_apply, toMatrix_realFiberBasis_rightMulLinear_entry,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

/-- Each of the $d$ diagonal $n \times n$ blocks ($b = a$) of $R_\lambda$ in `realFiberBasis`
equals $\mathrm{Re}(\lambda) \cdot I_n$. -/
theorem toMatrix_realFiberBasis_rightMulLinear_diag (t : FrobeniusSchurType) (n : ℕ)
    (lam : t.Carrier) (a : Fin t.dim) :
    (LinearMap.toMatrix (realFiberBasis t n) (realFiberBasis t n)
      (rightMulLinear t n lam)).submatrix (Prod.mk a) (Prod.mk a) =
      t.rePart lam • 1 := by
  rw [toMatrix_realFiberBasis_rightMulLinear, t.star_stdBasis_mul_self, one_mul]

/-- For non-real $\lambda$, off-diagonal $n \times n$ blocks ($b \ne a$) of $R_\lambda$ in
`realFiberBasis` can be nonzero. -/
theorem exists_offDiag_block_rightMulLinear_ne_zero :
    ∃ (t : FrobeniusSchurType) (n : ℕ) (lam : t.Carrier) (b a : Fin t.dim),
      b ≠ a ∧
      (LinearMap.toMatrix (realFiberBasis t n) (realFiberBasis t n)
        (rightMulLinear t n lam)).submatrix (Prod.mk b) (Prod.mk a) ≠ 0 := by
  refine ⟨.complex, 1, Complex.I, ⟨1, by decide⟩, ⟨0, by decide⟩, by decide, ?_⟩
  rw [toMatrix_realFiberBasis_rightMulLinear, FrobeniusSchurType.stdBasis_apply,
    FrobeniusSchurType.stdBasis_apply]
  have hre : FrobeniusSchurType.complex.rePart
      (star (FrobeniusSchurType.stdVec .complex ⟨1, by decide⟩) *
        FrobeniusSchurType.stdVec .complex ⟨0, by decide⟩ * Complex.I) = 1 := by
    rw [FrobeniusSchurType.rePart_complex]
    have h1 : FrobeniusSchurType.stdVec .complex ⟨1, by decide⟩ = Complex.I := rfl
    have h0 : FrobeniusSchurType.stdVec .complex ⟨0, by decide⟩ = 1 := rfl
    rw [h1, h0]
    simp only [mul_one, RCLike.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
      Complex.one_re]
  rw [hre, one_smul]
  exact one_ne_zero

/-- Fiber-grouped real basis of $D^n$, indexed by `(j, a) : Fin n × Fin t.dim` so that each
$D$-fiber is contiguous. -/
noncomputable def fiberGroupedBasis (t : FrobeniusSchurType) (n : ℕ) :
    Module.Basis (Fin n × Fin t.dim) ℝ (Fin n → t.Carrier) :=
  (realFiberBasis t n).reindex (Equiv.prodComm (Fin t.dim) (Fin n))

private theorem toMatrix_fiberGroupedBasis_rightMulLinear_entry (t : FrobeniusSchurType) (n : ℕ)
    (lam : t.Carrier) (i j : Fin n) (b a : Fin t.dim) :
    LinearMap.toMatrix (fiberGroupedBasis t n) (fiberGroupedBasis t n)
      (rightMulLinear t n lam) (i, b) (j, a) =
      if i = j then t.rePart (star (t.stdBasis b) * t.stdBasis a * lam) else 0 := by
  rw [LinearMap.toMatrix_apply, fiberGroupedBasis, Module.Basis.reindex_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Module.Basis.repr_reindex_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply]
  dsimp only [Prod.swap]
  rw [← LinearMap.toMatrix_apply, toMatrix_realFiberBasis_rightMulLinear_entry]

/-- In the fiber-grouped basis `fiberGroupedBasis`, off-diagonal $d \times d$ fiber blocks
($i \ne j$) vanish identically. -/
theorem toMatrix_fiberGroupedBasis_rightMulLinear_offDiag (t : FrobeniusSchurType) (n : ℕ)
    (lam : t.Carrier) {i j : Fin n} (hij : i ≠ j) :
    (LinearMap.toMatrix (fiberGroupedBasis t n) (fiberGroupedBasis t n)
      (rightMulLinear t n lam)).submatrix (Prod.mk i) (Prod.mk j) = 0 := by
  ext b a
  rw [Matrix.submatrix_apply, toMatrix_fiberGroupedBasis_rightMulLinear_entry,
    ite_eq_right hij, Matrix.zero_apply]

/-- In the fiber-grouped basis `fiberGroupedBasis`, all $n$ diagonal $d \times d$ fiber blocks
($i = j$) are identical and independent of $i$. -/
theorem toMatrix_fiberGroupedBasis_rightMulLinear_diag (t : FrobeniusSchurType) (n : ℕ)
    (lam : t.Carrier) (i : Fin n) :
    (LinearMap.toMatrix (fiberGroupedBasis t n) (fiberGroupedBasis t n)
      (rightMulLinear t n lam)).submatrix (Prod.mk i) (Prod.mk i) =
      Matrix.of fun b a ↦ t.rePart (star (t.stdBasis b) * t.stdBasis a * lam) := by
  ext b a
  rw [Matrix.submatrix_apply, toMatrix_fiberGroupedBasis_rightMulLinear_entry,
    ite_eq_left rfl, Matrix.of_apply]

/-- **Real trace formula for $D$-linear right multiplication**:
$\mathrm{tr}_{\mathbb{R}}(R_\lambda) = n \cdot \mathrm{Tr}_D(\lambda)$. -/
theorem trace_rightMulLinear (t : FrobeniusSchurType) (n : ℕ) (lam : t.Carrier) :
    LinearMap.trace ℝ (Fin n → t.Carrier) (rightMulLinear t n lam) =
      (n : ℝ) * t.reducedTrace lam := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (realFiberBasis t n), Matrix.trace,
    Fintype.sum_prod_type]
  have hdiag : ∀ (a : Fin t.dim) (j : Fin n),
      (LinearMap.toMatrix (realFiberBasis t n) (realFiberBasis t n)
        (rightMulLinear t n lam)).diag (a, j) = t.rePart lam := by
    intro a j
    have h := congrFun (congrFun (toMatrix_realFiberBasis_rightMulLinear_diag t n lam a) j) j
    simpa [Matrix.diag_apply] using h
  simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    FrobeniusSchurType.reducedTrace_def]
  ring

/-! ### 4. Partial Conjugations $\tau_X$ and $D$-Valued Orthogonality -/

/-- Inner automorphism $x \mapsto q x \overline{q}$ of $\mathbb{H}[\mathbb{R}]$ determined by a
unit quaternion $q$. -/
def quatConjEquiv (q : Quaternion ℝ) (hq1 : q * star q = 1) (hq2 : star q * q = 1) :
    Quaternion ℝ ≃ₐ[ℝ] Quaternion ℝ where
  toFun x := q * x * star q
  invFun x := star q * x * q
  left_inv x := by
    calc star q * (q * x * star q) * q = (star q * q) * x * (star q * q) := by simp [mul_assoc]
      _ = x := by rw [hq2, one_mul, mul_one]
  right_inv x := by
    calc q * (star q * x * q) * star q = (q * star q) * x * (q * star q) := by simp [mul_assoc]
      _ = x := by rw [hq1, one_mul, mul_one]
  map_mul' x y := by
    calc q * (x * y) * star q = q * x * (star q * q) * y * star q := by rw [hq2]; simp [mul_assoc]
      _ = (q * x * star q) * (q * y * star q) := by simp [mul_assoc]
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' r := by
    calc q * algebraMap ℝ (Quaternion ℝ) r * star q
        = algebraMap ℝ (Quaternion ℝ) r * (q * star q) := by
            rw [← mul_assoc, Algebra.commutes, mul_assoc]
      _ = algebraMap ℝ (Quaternion ℝ) r := by rw [hq1, mul_one]

/-- Partial conjugation $\mathbb{R}$-algebra automorphism $\tau_X : D \simeq_{\mathbb{R}} D$
indexed by $a \in \mathrm{Fin}\, d$. -/
noncomputable def FrobeniusSchurType.partialConj :
    (t : FrobeniusSchurType) → Fin t.dim → t.Carrier ≃ₐ[ℝ] t.Carrier
  | .real, _ => AlgEquiv.refl
  | .complex, a => if a.1 = 0 then AlgEquiv.refl else Complex.conjAe
  | .quat, a =>
    if a.1 = 0 then AlgEquiv.refl
    else quatConjEquiv (FrobeniusSchurType.stdVec .quat a)
      (stdVec_quat_mul_star_self a)
      (star_stdVec_quat_mul_self a)

/-- Partial conjugation indexed by $0$ (corresponding to $1 \in \mathcal{I}_D$) is the identity. -/
@[simp] theorem FrobeniusSchurType.partialConj_zero (t : FrobeniusSchurType) :
    t.partialConj ⟨0, t.dim_pos⟩ = AlgEquiv.refl := by
  cases t <;> rfl

/-- Partial conjugations commute with star-conjugation on `t.Carrier`. -/
@[simp] theorem FrobeniusSchurType.partialConj_star (t : FrobeniusSchurType) (a : Fin t.dim)
    (x : t.Carrier) :
    t.partialConj a (star x) = star (t.partialConj a x) := by
  cases t with
  | real => rfl
  | complex => by_cases ha : a.1 = 0 <;> simp [FrobeniusSchurType.partialConj, ha]
  | quat =>
    dsimp only [FrobeniusSchurType.Carrier, FrobeniusSchurType.dim] at a x ⊢
    by_cases ha : a.1 = 0
    · simp [FrobeniusSchurType.partialConj, ha]
    · simp [FrobeniusSchurType.partialConj, ha, quatConjEquiv, mul_assoc]

/-- Every partial conjugation $\tau_X$ is involutive. -/
theorem FrobeniusSchurType.partialConj_involutive (t : FrobeniusSchurType) (a : Fin t.dim) :
    Function.Involutive (t.partialConj a) := by
  intro x
  cases t with
  | real => rfl
  | complex => by_cases ha : a.1 = 0 <;> simp [FrobeniusSchurType.partialConj, ha]
  | quat =>
    fin_cases a
    · rfl
    · dsimp only [FrobeniusSchurType.partialConj, quatConjEquiv]
      ext <;> simp [FrobeniusSchurType.stdVec]
    · dsimp only [FrobeniusSchurType.partialConj, quatConjEquiv]
      ext <;> simp [FrobeniusSchurType.stdVec]
    · dsimp only [FrobeniusSchurType.partialConj, quatConjEquiv]
      ext <;> simp [FrobeniusSchurType.stdVec]

@[simp] theorem FrobeniusSchurType.partialConj_partialConj (t : FrobeniusSchurType)
    (a : Fin t.dim) (x : t.Carrier) :
    t.partialConj a (t.partialConj a x) = x :=
  t.partialConj_involutive a x

/-- Sign $\epsilon(a, b) \in \{\pm 1\}$ defined by $\tau_{e_a}(e_b) = \epsilon(a, b) e_b$. -/
noncomputable def partialConjSign : (t : FrobeniusSchurType) → Fin t.dim → Fin t.dim → ℝ
  | .real, _, _ => 1
  | .complex, a, b => if a.1 = 0 ∨ b.1 = 0 then 1 else -1
  | .quat, a, b => if a.1 = 0 ∨ b.1 = 0 ∨ a = b then 1 else -1

/-- Action of $\tau_{e_a}$ on the standard basis vector $e_b$. -/
theorem partialConj_stdBasis (t : FrobeniusSchurType) (a b : Fin t.dim) :
    t.partialConj a (t.stdBasis b) = partialConjSign t a b • t.stdBasis b := by
  simp only [FrobeniusSchurType.stdBasis_apply]
  cases t with
  | real =>
    fin_cases a; fin_cases b
    simp [FrobeniusSchurType.partialConj, partialConjSign]
  | complex =>
    fin_cases a <;> fin_cases b <;>
      simp [FrobeniusSchurType.partialConj, partialConjSign, FrobeniusSchurType.stdVec,
        Fin.zero_eta, Fin.mk_one]
  | quat =>
    fin_cases a <;> fin_cases b <;>
      ext <;> simp [FrobeniusSchurType.partialConj, partialConjSign, quatConjEquiv,
        FrobeniusSchurType.stdVec, Fin.zero_eta, Fin.mk_one]

/-- Every partial-conjugation sign squares to $1$. -/
@[simp] theorem partialConjSign_sq (t : FrobeniusSchurType) (a b : Fin t.dim) :
    partialConjSign t a b ^ 2 = 1 := by
  cases t
  · rw [partialConjSign]; norm_num
  · rw [partialConjSign]
    by_cases h1 : a.1 = 0
    · rw [ite_eq_left (Or.inl h1)]; norm_num
    · by_cases h2 : b.1 = 0
      · rw [ite_eq_left (Or.inr h2)]; norm_num
      · rw [ite_eq_right (by tauto)]; norm_num
  · rw [partialConjSign]
    by_cases h1 : a.1 = 0
    · rw [ite_eq_left (Or.inl h1)]; norm_num
    · by_cases h2 : b.1 = 0
      · rw [ite_eq_left (Or.inr (Or.inl h2))]; norm_num
      · by_cases h3 : a = b
        · rw [ite_eq_left (Or.inr (Or.inr h3))]; norm_num
        · rw [ite_eq_right (by tauto)]; norm_num

/-- Symmetry of the partial-conjugation sign matrix: $\epsilon(a, b) = \epsilon(b, a)$. -/
theorem partialConjSign_comm (t : FrobeniusSchurType) (a b : Fin t.dim) :
    partialConjSign t a b = partialConjSign t b a := by
  cases t with
  | real => rfl
  | complex => simp [partialConjSign, or_comm]
  | quat =>
    simp only [partialConjSign]
    congr 1
    exact propext
      ⟨fun h ↦ by rcases h with h | h | h <;> simp only [h, eq_self, or_true, true_or],
       fun h ↦ by rcases h with h | h | h <;> simp only [h, eq_self, or_true, true_or]⟩

@[simp] theorem partialConjSign_zero_left (t : FrobeniusSchurType) (b : Fin t.dim) :
    partialConjSign t ⟨0, t.dim_pos⟩ b = 1 := by
  cases t <;> simp [partialConjSign]

@[simp] theorem partialConjSign_zero_right (t : FrobeniusSchurType) (a : Fin t.dim) :
    partialConjSign t a ⟨0, t.dim_pos⟩ = 1 := by
  rw [partialConjSign_comm, partialConjSign_zero_left]

private theorem sum_partialConjSign_mul (t : FrobeniusSchurType) (a c : Fin t.dim) :
    ∑ b : Fin t.dim, partialConjSign t a b * partialConjSign t b c =
      if a = c then (t.dim : ℝ) else 0 := by
  cases t with
  | real =>
    dsimp only [FrobeniusSchurType.dim] at a c ⊢
    change ∑ b : Fin 1, partialConjSign .real a b * partialConjSign .real b c =
      if a = c then ((1 : ℕ) : ℝ) else 0
    rw [Fin.sum_univ_one]
    fin_cases a; fin_cases c
    simp [partialConjSign]
  | complex =>
    dsimp only [FrobeniusSchurType.dim] at a c ⊢
    change ∑ b : Fin 2, partialConjSign .complex a b * partialConjSign .complex b c =
      if a = c then ((2 : ℕ) : ℝ) else 0
    rw [Fin.sum_univ_two]
    fin_cases a <;> fin_cases c <;>
      simp [partialConjSign, Fin.zero_eta, Fin.mk_one] <;> norm_num
  | quat =>
    dsimp only [FrobeniusSchurType.dim] at a c ⊢
    change ∑ b : Fin 4, partialConjSign .quat a b * partialConjSign .quat b c =
      if a = c then ((4 : ℕ) : ℝ) else 0
    rw [Fin.sum_univ_four]
    fin_cases a <;> fin_cases c <;>
      simp [partialConjSign, Fin.zero_eta, Fin.mk_one] <;> norm_num

/-- **Partial-conjugation orthogonality sum**:
$\sum_{X \in \mathcal{I}_D} X \cdot \overline{\tau_Y(X)} = d \cdot \delta_{1Y}$. -/
theorem sum_stdBasis_mul_star_partialConj (t : FrobeniusSchurType) (b : Fin t.dim) :
    ∑ a : Fin t.dim, t.stdBasis a * star (t.partialConj b (t.stdBasis a)) =
      algebraMap ℝ t.Carrier (if b.1 = 0 then (t.dim : ℝ) else 0) := by
  have hterm : ∀ a : Fin t.dim,
      t.stdBasis a * star (t.partialConj b (t.stdBasis a)) =
        algebraMap ℝ t.Carrier (partialConjSign t ⟨0, t.dim_pos⟩ a * partialConjSign t a b) := by
    intro a
    rw [partialConj_stdBasis, star_smul, star_trivial, mul_smul_comm,
      t.stdBasis_mul_star_self, partialConjSign_zero_left, one_mul, partialConjSign_comm,
      Algebra.algebraMap_eq_smul_one]
  simp_rw [hterm, ← map_sum, sum_partialConjSign_mul]
  congr 1
  by_cases hb : b.1 = 0
  · have hb0 : (⟨0, t.dim_pos⟩ : Fin t.dim) = b := Fin.ext hb.symm
    rw [ite_eq_left hb0, ite_eq_left hb]
  · have hb0 : (⟨0, t.dim_pos⟩ : Fin t.dim) ≠ b := fun h ↦ hb (congrArg Fin.val h).symm
    rw [ite_eq_right hb0, ite_eq_right hb]

/-- Real coordinate $x^{(a)} = \mathrm{Re}(\overline{e_a} x) \in \mathbb{R}$ of $x \in D$
with respect to the standard basis $\mathcal{I}_D$. -/
noncomputable def realCoord (t : FrobeniusSchurType) (a : Fin t.dim) (x : t.Carrier) : ℝ :=
  t.rePart (star (t.stdBasis a) * x)

/-- Definitional unfolding of `realCoord`. -/
theorem realCoord_def (t : FrobeniusSchurType) (a : Fin t.dim) (x : t.Carrier) :
    realCoord t a x = t.rePart (star (t.stdBasis a) * x) := rfl

private theorem quat_partialConj_stdVec (Y X : Fin 4) :
    FrobeniusSchurType.quat.partialConj Y (FrobeniusSchurType.stdVec .quat X) =
      partialConjSign .quat Y X • FrobeniusSchurType.stdVec .quat X := by
  fin_cases Y <;> fin_cases X <;>
    ext <;> simp [FrobeniusSchurType.partialConj, partialConjSign, quatConjEquiv,
      FrobeniusSchurType.stdVec, Fin.zero_eta, Fin.mk_one]

private theorem quat_partialConj_basis_sum_term (W Z Y X : Fin 4) :
    (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat W) *
      star (FrobeniusSchurType.quat.partialConj Y
        (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat Z)) =
    (partialConjSign .quat Y X * partialConjSign .quat Y Z) •
      ((FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat W) *
        star (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat Z)) := by
  have : StarModule ℝ (Quaternion ℝ) := FrobeniusSchurType.instStarModuleCarrier .quat
  rw [map_mul, quat_partialConj_stdVec, quat_partialConj_stdVec,
    smul_mul_smul_comm, star_smul, star_trivial, mul_smul_comm]

private lemma quat_partialConj_basis_sum_lhs_eq (W Z Y : Fin 4) :
    (∑ X : Fin 4,
      (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat Z))) =
    ∑ X : Fin 4, (partialConjSign .quat Y X * partialConjSign .quat Y Z) •
      ((FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat W) *
        star (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat Z)) :=
  Finset.sum_congr rfl fun X _ ↦ quat_partialConj_basis_sum_term W Z Y X

private theorem quat_partialConj_basis_sum_re (W Z Y : Fin 4) :
    QuaternionAlgebra.re (∑ X : Fin 4,
      (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat Z))) =
    QuaternionAlgebra.re ((4 * QuaternionAlgebra.re
      (star (FrobeniusSchurType.stdVec .quat Y) *
        (star (FrobeniusSchurType.stdVec .quat Z) * FrobeniusSchurType.stdVec .quat W))) •
      FrobeniusSchurType.stdVec .quat Y) := by
  rw [quat_partialConj_basis_sum_lhs_eq, Fin.sum_univ_four]
  fin_cases Y <;> fin_cases W <;> fin_cases Z <;>
    dsimp only [FrobeniusSchurType.stdVec] <;>
    simp [partialConjSign, Fin.zero_eta, Fin.mk_one] <;> norm_num

private theorem quat_partialConj_basis_sum_imI (W Z Y : Fin 4) :
    QuaternionAlgebra.imI (∑ X : Fin 4,
      (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat Z))) =
    QuaternionAlgebra.imI ((4 * QuaternionAlgebra.re
      (star (FrobeniusSchurType.stdVec .quat Y) *
        (star (FrobeniusSchurType.stdVec .quat Z) * FrobeniusSchurType.stdVec .quat W))) •
      FrobeniusSchurType.stdVec .quat Y) := by
  rw [quat_partialConj_basis_sum_lhs_eq, Fin.sum_univ_four]
  fin_cases Y <;> fin_cases W <;> fin_cases Z <;>
    dsimp only [FrobeniusSchurType.stdVec] <;>
    simp [partialConjSign, Fin.zero_eta, Fin.mk_one] <;> norm_num

private theorem quat_partialConj_basis_sum_imJ (W Z Y : Fin 4) :
    QuaternionAlgebra.imJ (∑ X : Fin 4,
      (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat Z))) =
    QuaternionAlgebra.imJ ((4 * QuaternionAlgebra.re
      (star (FrobeniusSchurType.stdVec .quat Y) *
        (star (FrobeniusSchurType.stdVec .quat Z) * FrobeniusSchurType.stdVec .quat W))) •
      FrobeniusSchurType.stdVec .quat Y) := by
  rw [quat_partialConj_basis_sum_lhs_eq, Fin.sum_univ_four]
  fin_cases Y <;> fin_cases W <;> fin_cases Z <;>
    dsimp only [FrobeniusSchurType.stdVec] <;>
    simp [partialConjSign, Fin.zero_eta, Fin.mk_one] <;> norm_num

private theorem quat_partialConj_basis_sum_imK (W Z Y : Fin 4) :
    QuaternionAlgebra.imK (∑ X : Fin 4,
      (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat Z))) =
    QuaternionAlgebra.imK ((4 * QuaternionAlgebra.re
      (star (FrobeniusSchurType.stdVec .quat Y) *
        (star (FrobeniusSchurType.stdVec .quat Z) * FrobeniusSchurType.stdVec .quat W))) •
      FrobeniusSchurType.stdVec .quat Y) := by
  rw [quat_partialConj_basis_sum_lhs_eq, Fin.sum_univ_four]
  fin_cases Y <;> fin_cases W <;> fin_cases Z <;>
    dsimp only [FrobeniusSchurType.stdVec] <;>
    simp [partialConjSign, Fin.zero_eta, Fin.mk_one] <;> norm_num

private theorem quat_partialConj_basis_sum_aux (W Z Y : Fin 4) :
    ∑ X : Fin 4,
      (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.stdVec .quat X * FrobeniusSchurType.stdVec .quat Z)) =
      (4 * QuaternionAlgebra.re
        (star (FrobeniusSchurType.stdVec .quat Y) *
          (star (FrobeniusSchurType.stdVec .quat Z) * FrobeniusSchurType.stdVec .quat W))) •
        FrobeniusSchurType.stdVec .quat Y := by
  ext
  · exact quat_partialConj_basis_sum_re W Z Y
  · exact quat_partialConj_basis_sum_imI W Z Y
  · exact quat_partialConj_basis_sum_imJ W Z Y
  · exact quat_partialConj_basis_sum_imK W Z Y

/-- Quaternionic partial-conjugation basis sum
$\sum_{X \in \mathcal{I}_{\mathbb{H}}} (X W) \overline{\tau_Y(X Z)} =
4 \mathrm{Re}(\overline{Z} W) Y$. -/
theorem quat_partialConj_basis_sum (W Z Y : Fin 4) :
    ∑ X : Fin 4,
      (FrobeniusSchurType.quat.stdBasis X * FrobeniusSchurType.quat.stdBasis W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.quat.stdBasis X * FrobeniusSchurType.quat.stdBasis Z)) =
      (4 * realCoord .quat Y
        (star (FrobeniusSchurType.quat.stdBasis Z) * FrobeniusSchurType.quat.stdBasis W)) •
        FrobeniusSchurType.quat.stdBasis Y := by
  have hstd : ∀ X : Fin 4,
      FrobeniusSchurType.quat.stdBasis X = FrobeniusSchurType.stdVec .quat X :=
    fun X ↦ FrobeniusSchurType.stdBasis_apply .quat X
  change ∑ X : Fin 4,
      (FrobeniusSchurType.quat.stdBasis X * FrobeniusSchurType.quat.stdBasis W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.quat.stdBasis X * FrobeniusSchurType.quat.stdBasis Z)) =
      (4 * QuaternionAlgebra.re
        (star (FrobeniusSchurType.quat.stdBasis Y) *
          (star (FrobeniusSchurType.quat.stdBasis Z) * FrobeniusSchurType.quat.stdBasis W))) •
        FrobeniusSchurType.quat.stdBasis Y
  simp_rw [hstd]
  exact quat_partialConj_basis_sum_aux W Z Y

theorem realCoord_stdBasis (t : FrobeniusSchurType) (a b : Fin t.dim) :
    realCoord t a (t.stdBasis b) = if a = b then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp t.stdBasis.orthonormal a b
  rw [FrobeniusSchurType.inner_carrier_eq_rePart t] at horth
  exact horth

/-- Expansion of any $x \in D$ in the standard basis $\mathcal{I}_D$. -/
theorem eq_sum_realCoord_smul_stdBasis (t : FrobeniusSchurType) (x : t.Carrier) :
    x = ∑ a : Fin t.dim, realCoord t a x • t.stdBasis a := by
  conv_lhs => rw [← t.stdBasis.sum_repr x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcoord : ⟪t.stdBasis a, x⟫_ℝ = realCoord t a x :=
    FrobeniusSchurType.inner_carrier_eq_rePart t (t.stdBasis a) x
  rw [OrthonormalBasis.repr_apply_apply, hcoord]

/-- **Partial-conjugation inversion formula**:
$x^{(a)} = d^{-1} \sum_b \epsilon(a, b) \overline{e_a} \tau_b(x)$. -/
theorem realCoord_eq_sum_partialConj (t : FrobeniusSchurType) (a : Fin t.dim) (x : t.Carrier) :
    algebraMap ℝ t.Carrier (realCoord t a x) =
      (t.dim : ℝ)⁻¹ • ∑ b : Fin t.dim,
        partialConjSign t a b • (star (t.stdBasis a) * t.partialConj b x) := by
  have hx := eq_sum_realCoord_smul_stdBasis t x
  have htau : ∀ b : Fin t.dim,
      t.partialConj b x =
        ∑ c : Fin t.dim, (realCoord t c x * partialConjSign t b c) • t.stdBasis c := by
    intro b
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsmul : t.partialConj b (realCoord t c x • t.stdBasis c) =
        realCoord t c x • t.partialConj b (t.stdBasis c) := by
      rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
    rw [hsmul, partialConj_stdBasis, smul_smul]
  have hinner : ∑ b : Fin t.dim,
      partialConjSign t a b • (star (t.stdBasis a) * t.partialConj b x) =
      ∑ c : Fin t.dim, (realCoord t c x *
        ∑ b : Fin t.dim, partialConjSign t a b * partialConjSign t b c) •
        (star (t.stdBasis a) * t.stdBasis c) := by
    simp_rw [htau, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun b _ ↦ by congr 1; ring
  rw [hinner]
  simp_rw [sum_partialConjSign_mul]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl, t.star_stdBasis_mul_self, smul_smul,
      mul_comm (realCoord t a x), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr t.dim_ne_zero), one_mul, Algebra.algebraMap_eq_smul_one]
  · intro c _ hca
    rw [ite_eq_right (Ne.symm hca), mul_zero, zero_smul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Group-averaged $D$-valued inner product
$\langle f_1, f_2 \rangle_G = |G|^{-1} \sum_{g \in G} f_1(g) \overline{f_2(g)}$. -/
noncomputable def groupDInner (t : FrobeniusSchurType) {G : Type*} [Fintype G]
    (f₁ f₂ : G → t.Carrier) : t.Carrier :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f₁ g * star (f₂ g)

/-- Definitional unfolding of `groupDInner`. -/
theorem groupDInner_def (t : FrobeniusSchurType) {G : Type*} [Fintype G]
    (f₁ f₂ : G → t.Carrier) :
    groupDInner t f₁ f₂ = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f₁ g * star (f₂ g) := rfl

/-- Group-averaged real $L^2(G)$ inner product
$\langle f_1, f_2 \rangle_G = |G|^{-1} \sum_{g \in G} f_1(g) f_2(g)$. -/
noncomputable def groupRealInner {G : Type*} [Fintype G] (f₁ f₂ : G → ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g : G, f₁ g * f₂ g

/-- Definitional unfolding of `groupRealInner`. -/
theorem groupRealInner_def {G : Type*} [Fintype G] (f₁ f₂ : G → ℝ) :
    groupRealInner f₁ f₂ = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, f₁ g * f₂ g := rfl

private theorem groupDInner_partialConj_expand (t : FrobeniusSchurType) {G : Type*} [Fintype G]
    (f₁ f₂ : G → t.Carrier) (c : Fin t.dim) :
    groupDInner t f₁ (fun g ↦ t.partialConj c (f₂ g)) =
      ∑ a : Fin t.dim, ∑ b : Fin t.dim,
        groupRealInner (fun g ↦ realCoord t a (f₁ g)) (fun g ↦ realCoord t b (f₂ g)) •
          (t.stdBasis a * star (t.partialConj c (t.stdBasis b))) := by
  have hpt : ∀ g : G,
      f₁ g * star (t.partialConj c (f₂ g)) =
        ∑ a : Fin t.dim, ∑ b : Fin t.dim,
          (realCoord t a (f₁ g) * realCoord t b (f₂ g)) •
            (t.stdBasis a * star (t.partialConj c (t.stdBasis b))) := by
    intro g
    conv_lhs =>
      rw [eq_sum_realCoord_smul_stdBasis t (f₁ g), eq_sum_realCoord_smul_stdBasis t (f₂ g),
        map_sum, star_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hsmul : t.partialConj c (realCoord t b (f₂ g) • t.stdBasis b) =
        realCoord t b (f₂ g) • t.partialConj c (t.stdBasis b) := by
      rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
    rw [hsmul, star_smul, star_trivial, mul_smul_comm, smul_smul]
  rw [groupDInner_def]
  simp_rw [hpt]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_smul, smul_smul, groupRealInner_def]

private theorem realCoord_groupDInner_algebraMap (t : FrobeniusSchurType) {G : Type*} [Fintype G]
    (a : Fin t.dim) (f₁ : G → t.Carrier) (r : G → ℝ) :
    realCoord t a (groupDInner t f₁ (fun g ↦ algebraMap ℝ t.Carrier (r g))) =
      groupRealInner (fun g ↦ realCoord t a (f₁ g)) r := by
  let L : t.Carrier →ₗ[ℝ] ℝ := t.rePart.comp (LinearMap.mulLeft ℝ (star (t.stdBasis a)))
  have hL : ∀ x : t.Carrier, L x = realCoord t a x := fun _ ↦ rfl
  have hstar : ∀ s : ℝ, star (algebraMap ℝ t.Carrier s) = algebraMap ℝ t.Carrier s := by
    intro s; rw [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]
  have hmul : ∀ g : G, f₁ g * star (algebraMap ℝ t.Carrier (r g)) = r g • f₁ g := by
    intro g; rw [hstar, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rw [← hL, groupDInner_def, map_smul, map_sum]
  simp_rw [hmul, map_smul, hL, smul_eq_mul]
  rw [groupRealInner_def]
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _

/-- **Equivalence of real and $D$-valued orthogonality**: a family $\{f_\alpha : G \to D\}$ has
orthonormal real coordinate functions in $L^2(G)$ (with squared norm $1/d$) if and only if
$\langle f_\alpha, \tau_c(f_\beta) \rangle_G = \delta_{\alpha\beta} \delta_{1, c}$ for all
$\alpha, \beta$ and $c \in \mathrm{Fin}\, d$. -/
theorem dOrthogonal_iff_realCoord_orthonormal (t : FrobeniusSchurType) {G ι : Type*}
    [Fintype G] [DecidableEq ι] (f : ι → G → t.Carrier) :
    (∀ α β : ι, ∀ a b : Fin t.dim,
      groupRealInner (fun g ↦ realCoord t a (f α g)) (fun g ↦ realCoord t b (f β g)) =
        if α = β ∧ a = b then (t.dim : ℝ)⁻¹ else 0) ↔
    (∀ α β : ι, ∀ c : Fin t.dim,
      groupDInner t (f α) (fun g ↦ t.partialConj c (f β g)) =
        if α = β ∧ c.1 = 0 then 1 else 0) := by
  constructor
  · intro hreal α β c
    rw [groupDInner_partialConj_expand]
    by_cases hαβ : α = β
    · subst hαβ
      have hdiag : ∀ a : Fin t.dim,
          (∑ b : Fin t.dim,
            groupRealInner (fun g ↦ realCoord t a (f α g)) (fun g ↦ realCoord t b (f α g)) •
              (t.stdBasis a * star (t.partialConj c (t.stdBasis b)))) =
            (t.dim : ℝ)⁻¹ • (t.stdBasis a * star (t.partialConj c (t.stdBasis a))) := by
        intro a
        rw [Finset.sum_eq_single a]
        · rw [hreal α α a a, ite_eq_left ⟨rfl, rfl⟩]
        · intro b _ hba
          rw [hreal α α a b, ite_eq_right (fun h ↦ hba h.2.symm), zero_smul]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [hdiag, ← Finset.smul_sum, sum_stdBasis_mul_star_partialConj]
      by_cases hc : c.1 = 0
      · rw [ite_eq_left hc, Algebra.algebraMap_eq_smul_one, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr t.dim_ne_zero), one_smul]
        simp [hc]
      · simp [hc]
    · have h0 : ∀ a b : Fin t.dim,
          groupRealInner (fun g ↦ realCoord t a (f α g)) (fun g ↦ realCoord t b (f β g)) = 0 :=
        fun a b ↦ (hreal α β a b).trans (ite_eq_right (fun h ↦ hαβ h.1))
      simp_rw [h0]
      simp [hαβ]
  · intro hd α β a b
    have hinv : ∀ g : G,
        star (algebraMap ℝ t.Carrier (realCoord t b (f β g))) =
          (t.dim : ℝ)⁻¹ • ∑ c : Fin t.dim,
            partialConjSign t b c • (star (t.partialConj c (f β g)) * t.stdBasis b) := by
      intro g
      rw [realCoord_eq_sum_partialConj, star_smul, star_sum]
      refine congrArg ((t.dim : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
      rw [star_smul, star_trivial, star_mul, star_star]
    have hsum : groupDInner t (f α) (fun g ↦ algebraMap ℝ t.Carrier (realCoord t b (f β g))) =
        (t.dim : ℝ)⁻¹ • ∑ c : Fin t.dim,
          partialConjSign t b c •
            (groupDInner t (f α) (fun g ↦ t.partialConj c (f β g)) * t.stdBasis b) := by
      rw [groupDInner_def]
      simp_rw [hinv, mul_smul_comm, ← Finset.smul_sum]
      have hcomm : (∑ g : G, f α g * ∑ c : Fin t.dim,
          partialConjSign t b c • (star (t.partialConj c (f β g)) * t.stdBasis b)) =
          ∑ c : Fin t.dim, partialConjSign t b c •
            ((∑ g : G, f α g * star (t.partialConj c (f β g))) * t.stdBasis b) := by
        simp_rw [Finset.mul_sum, mul_smul_comm, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.smul_sum, ← Finset.sum_mul]
      rw [hcomm, smul_smul, mul_comm (Fintype.card G : ℝ)⁻¹, ← smul_smul, Finset.smul_sum]
      refine congrArg ((t.dim : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
      rw [smul_smul, mul_comm (Fintype.card G : ℝ)⁻¹ (partialConjSign t b c), ← smul_smul,
        ← smul_mul_assoc, groupDInner_def]
    rw [← realCoord_groupDInner_algebraMap, hsum]
    by_cases hαβ : α = β
    · subst hαβ
      rw [Finset.sum_eq_single ⟨0, t.dim_pos⟩]
      · rw [hd α α ⟨0, t.dim_pos⟩, ite_eq_left ⟨rfl, rfl⟩,
          partialConjSign_zero_right, one_mul, one_smul, realCoord_def, mul_smul_comm, map_smul,
          ← realCoord_def, realCoord_stdBasis]
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left (And.intro rfl rfl), ite_eq_left rfl, smul_eq_mul, mul_one]
        · rw [ite_eq_right (fun h : α = α ∧ a = b ↦ hab h.2), ite_eq_right hab, smul_zero]
      · intro c _ hc0
        rw [hd α α c, ite_eq_right (fun h : α = α ∧ c.1 = 0 ↦ hc0 (Fin.ext h.2)),
          zero_mul, smul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · have h0 : ∀ c : Fin t.dim,
          groupDInner t (f α) (fun g ↦ t.partialConj c (f β g)) = 0 :=
        fun c ↦ (hd α β c).trans (ite_eq_right (fun h : α = β ∧ c.1 = 0 ↦ hαβ h.1))
      simp_rw [h0, zero_mul, smul_zero, Finset.sum_const_zero, smul_zero, realCoord_def,
        mul_zero, map_zero, ite_eq_right (fun h : α = β ∧ a = b ↦ hαβ h.1)]

end Papers.arxiv_2508_12580
