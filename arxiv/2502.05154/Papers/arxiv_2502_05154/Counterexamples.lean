module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Heisenberg-Robertson-Schrodinger Uncertainty Principles", arXiv:2502.05154 (v1),
   https://arxiv.org/abs/2502.05154. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Papers.arxiv_2502_05154.NoncommutativeUncertainty

/-!
# Concrete Noncommutative Models and Counterexamples

This module constructs the rank-2 free left Hilbert C*-module `TwoGenLeftModule A` over a
noncommutative unital C*-algebra `A` (`A = M_2(ℂ) = CStarMatrix (Fin 2) (Fin 2) ℂ`) together with
explicit self-adjoint module morphisms `matrixPMap a b c`, and uses them to:

1. Witness **joint non-vacuity** of the hypotheses of Theorem 2.1(i), (v)–(vii) and Corollary
   2.2(i)–(ii) on a genuinely noncommutative unital C*-algebra (`M_2(ℂ)`) with noncommuting
   self-adjoint operators `T, S` and noncommuting expectation values `⟪T x, x⟫_A, ⟪S x, x⟫_A`.
2. Exhibit a compiling counterexample (`erratum_1_theorem_2_1_i_second_counterexample`) showing
   that the second inequality `-(1/4) • (⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])^2 ≤
   (⟪Tx, Sx⟫_A - ⟪Tx, x⟫_A ⟪Sx, x⟫_A)(⟪Sx, Tx⟫_A - ⟪Sx, x⟫_A ⟪Tx, x⟫_A)` of Theorem 2.1(i)–(iv)
   in `arXiv:2502.05154v1` fails for `A = M_2(ℂ)`.
3. Exhibit a compiling counterexample (`erratum_2_and_joint_nonvacuity_witness`) showing that
   `-(⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])^2` does not equal
   `(⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])(⟪x, [T, S]x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])`
   (the second factor requires `- [⟪Tx, x⟫_A, ⟪Sx, x⟫_A]`, proved in
   `commutator_sq_eq_mul_adj`).

## Source correspondence

* `NON_HEISENBERG.tex` (`arXiv:2502.05154v1`):
  - Theorem 2.1(i)–(iv) (lines 170, 176, 181, 187, 230):
    `erratum_1_theorem_2_1_i_second_counterexample`.
  - Theorem 2.1(i)–(vii) and Corollary 2.2(i) (lines 171, 176, 182, 187, 192, 198, 203, 236,
    278): `erratum_2_and_joint_nonvacuity_witness`.
-/

@[expose] public section

open scoped ComplexOrder LinearPMap Matrix

namespace Papers.arxiv_2502_05154

section FreeRankTwoModule

/-- Free rank-2 left Hilbert `A`-module `A²` with inner product
`⟪(x₁, x₂), (y₁, y₂)⟫_A = x₁ * star y₁ + x₂ * star y₂`. -/
@[ext]
structure TwoGenLeftModule (A : Type*) where
  /-- First coordinate in `A`. -/
  fst : A
  /-- Second coordinate in `A`. -/
  snd : A

namespace TwoGenLeftModule

section AlgebraicInstances

variable {A : Type*}

instance [Zero A] : Zero (TwoGenLeftModule A) := ⟨⟨0, 0⟩⟩
instance [Add A] : Add (TwoGenLeftModule A) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance [Neg A] : Neg (TwoGenLeftModule A) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance [Sub A] : Sub (TwoGenLeftModule A) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance {R : Type*} [SMul R A] : SMul R (TwoGenLeftModule A) :=
  ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

@[simp] lemma zero_fst [Zero A] : (0 : TwoGenLeftModule A).fst = 0 := rfl
@[simp] lemma zero_snd [Zero A] : (0 : TwoGenLeftModule A).snd = 0 := rfl
@[simp] lemma add_fst [Add A] (x y : TwoGenLeftModule A) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd [Add A] (x y : TwoGenLeftModule A) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst [Neg A] (x : TwoGenLeftModule A) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd [Neg A] (x : TwoGenLeftModule A) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst [Sub A] (x y : TwoGenLeftModule A) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd [Sub A] (x y : TwoGenLeftModule A) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma smul_fst {R : Type*} [SMul R A] (r : R) (x : TwoGenLeftModule A) :
    (r • x).fst = r • x.fst := rfl
@[simp] lemma smul_snd {R : Type*} [SMul R A] (r : R) (x : TwoGenLeftModule A) :
    (r • x).snd = r • x.snd := rfl

instance instAddCommMonoid [AddCommMonoid A] : AddCommMonoid (TwoGenLeftModule A) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  add_comm a b := by ext <;> exact add_comm _ _

instance instAddCommGroup [AddCommGroup A] : AddCommGroup (TwoGenLeftModule A) where
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

instance instModule {R : Type*} [Semiring R] [AddCommMonoid A] [Module R A] :
    Module R (TwoGenLeftModule A) where
  one_smul a := by ext <;> exact one_smul R _
  mul_smul r s a := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r a b := by ext <;> exact smul_add r _ _
  add_smul r s a := by ext <;> exact add_smul r s _
  zero_smul a := by ext <;> exact zero_smul R _

noncomputable instance instNorm [NonUnitalCStarAlgebra A] : Norm (TwoGenLeftModule A) where
  norm x := √‖x.fst * star x.fst + x.snd * star x.snd‖

end AlgebraicInstances

noncomputable instance instLeftCStarModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : LeftCStarModule A (TwoGenLeftModule A) where
  inner x y := x.fst * star y.fst + x.snd * star y.snd
  inner_add_left {x y z} := by
    simp only [add_fst, add_snd, add_mul]
    abel
  inner_op_smul_left {a x y} := by
    simp only [smul_fst, smul_snd, smul_eq_mul, mul_add, mul_assoc]
  inner_smul_left_complex {z x y} := by
    simp only [smul_fst, smul_snd, smul_add, smul_mul_assoc]
  star_inner x y := by
    simp only [star_add, star_mul, star_star]
  inner_self_nonneg {x} :=
    add_nonneg (mul_star_self_nonneg x.fst) (mul_star_self_nonneg x.snd)
  inner_self {x} := by
    constructor
    · intro h
      have h1 : x.fst * star x.fst = 0 :=
        le_antisymm
          (by
            have h' := le_add_of_nonneg_right (a := x.fst * star x.fst) (mul_star_self_nonneg x.snd)
            rwa [h] at h')
          (mul_star_self_nonneg x.fst)
      have h2 : x.snd * star x.snd = 0 := by simpa [h1] using h
      ext
      · exact mul_star_self_eq_zero.mp h1
      · exact mul_star_self_eq_zero.mp h2
    · rintro rfl
      simp
  norm_eq_sqrt_norm_inner_self _ := rfl

instance instTopologicalSpace {A : Type*} [TopologicalSpace A] :
    TopologicalSpace (TwoGenLeftModule A) :=
  TopologicalSpace.induced (fun x ↦ (x.fst, x.snd)) inferInstance

@[simp]
lemma inner_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (x y : TwoGenLeftModule A) :
    inner A x y = x.fst * star y.fst + x.snd * star y.snd := rfl

/-- First standard basis vector `e₁ = (1, 0)` of `TwoGenLeftModule A`. -/
def e1 (A : Type*) [Zero A] [One A] : TwoGenLeftModule A := ⟨1, 0⟩

@[simp] lemma e1_fst (A : Type*) [Zero A] [One A] : (e1 A).fst = 1 := rfl
@[simp] lemma e1_snd (A : Type*) [Zero A] [One A] : (e1 A).snd = 0 := rfl

lemma inner_e1_e1 {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    inner A (e1 A) (e1 A) = 1 := by
  simp

/-- Self-adjoint `2 × 2` right-multiplication morphism `matrixPMap a b c` on
`TwoGenLeftModule A`, acting via `(x₁, x₂) ↦ (x₁ * a + x₂ * star c, x₁ * c + x₂ * b)` for
self-adjoint `a, b : A` and arbitrary `c : A`. -/
def matrixPMap {A : Type*} [Ring A] [StarRing A] (a b c : A) :
    TwoGenLeftModule A →ₗ.[A] TwoGenLeftModule A where
  domain := ⊤
  toFun :=
    { toFun := fun x ↦ ⟨x.1.fst * a + x.1.snd * star c, x.1.fst * c + x.1.snd * b⟩
      map_add' := fun x y ↦ by
        ext <;> simp only [Submodule.coe_add, add_fst, add_snd, add_mul] <;> abel
      map_smul' := fun r x ↦ by
        ext <;>
          simp only [SetLike.val_smul, smul_fst, smul_snd, smul_eq_mul, mul_add, mul_assoc,
            RingHom.id_apply] }

@[simp]
lemma matrixPMap_domain {A : Type*} [Ring A] [StarRing A] (a b c : A) :
    (matrixPMap a b c).domain = (⊤ : Submodule A (TwoGenLeftModule A)) := rfl

@[simp]
lemma matrixPMap_apply_fst {A : Type*} [Ring A] [StarRing A] (a b c : A)
    (x : (matrixPMap a b c).domain) :
    (matrixPMap a b c x).fst = x.1.fst * a + x.1.snd * star c := rfl

@[simp]
lemma matrixPMap_apply_snd {A : Type*} [Ring A] [StarRing A] (a b c : A)
    (x : (matrixPMap a b c).domain) :
    (matrixPMap a b c x).snd = x.1.fst * c + x.1.snd * b := rfl

/-- `matrixPMap a b c` is a self-adjoint module morphism whenever `a` and `b` are self-adjoint. -/
theorem isModuleSelfAdjoint_matrixPMap {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (c : A) :
    IsModuleSelfAdjoint A (matrixPMap a b c) where
  dense_domain := by
    rw [matrixPMap_domain, Submodule.top_coe]
    exact dense_univ
  symm x y := by
    simp only [inner_apply, matrixPMap_apply_fst, matrixPMap_apply_snd, star_add, star_mul,
      star_star, ha.star_eq, hb.star_eq, add_mul, mul_add, mul_assoc]
    abel
  adjoint_le y z hyz := by
    refine ⟨Submodule.mem_top, ?_⟩
    have h1 := hyz ⟨⟨1, 0⟩, Submodule.mem_top⟩
    have h2 := hyz ⟨⟨0, 1⟩, Submodule.mem_top⟩
    simp only [inner_apply, matrixPMap_apply_fst, matrixPMap_apply_snd, one_mul, zero_mul,
      add_zero, zero_add] at h1 h2
    have h1' := congrArg star h1
    have h2' := congrArg star h2
    simp only [star_add, star_mul, star_star, ha.star_eq, hb.star_eq] at h1' h2'
    ext
    · exact h1'
    · exact h2'

end TwoGenLeftModule

end FreeRankTwoModule

section MatrixCounterexamples

/-- The `2 × 2` complex matrix C*-algebra `M_2(ℂ)`. -/
abbrev M2 := CStarMatrix (Fin 2) (Fin 2) ℂ

/-- Witness matrix `c₁ = [[1, -i], [-i, 0]] ∈ M_2(ℂ)` for Erratum 1. -/
noncomputable def witnessMatrixC1 : M2 :=
  CStarMatrix.ofMatrix !![1, -Complex.I; -Complex.I, 0]

/-- Hermitian matrix `a₀ = [[1, 0], [0, 0]] ∈ M_2(ℂ)` for Erratum 2 and joint non-vacuity. -/
noncomputable def witnessMatrixA0 : M2 :=
  CStarMatrix.ofMatrix !![1, 0; 0, 0]

/-- Hermitian matrix `b₀ = [[0, 1], [1, 0]] ∈ M_2(ℂ)` for Erratum 2 and joint non-vacuity. -/
noncomputable def witnessMatrixB0 : M2 :=
  CStarMatrix.ofMatrix !![0, 1; 1, 0]

private lemma cstarMatrix_mul_apply {n A : Type*} [Fintype n] [NonUnitalNonAssocSemiring A]
    (M N : CStarMatrix n n A) (i j : n) :
    (M * N) i j = ∑ k : n, M i k * N k j :=
  Matrix.mul_apply

lemma isSelfAdjoint_witnessMatrixA0 : IsSelfAdjoint witnessMatrixA0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessMatrixA0, CStarMatrix.star_apply, Matrix.of_apply]

lemma isSelfAdjoint_witnessMatrixB0 : IsSelfAdjoint witnessMatrixB0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessMatrixB0, CStarMatrix.star_apply, Matrix.of_apply]

lemma witnessMatrixC1_mul_star_add_quarter_sub_sq :
    witnessMatrixC1 * star witnessMatrixC1 +
        (1 / 4 : ℝ) • (witnessMatrixC1 - star witnessMatrixC1) ^ 2 =
      CStarMatrix.ofMatrix !![1, Complex.I; -Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [witnessMatrixC1, CStarMatrix.add_apply, CStarMatrix.smul_apply, sq,
        cstarMatrix_mul_apply, CStarMatrix.sub_apply, CStarMatrix.star_apply,
        CStarMatrix.ofMatrix_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, Complex.real_smul]
      apply Complex.ext <;>
        simp only [zero_mul, add_zero, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im] <;>
        norm_num

/-- **Erratum 1 Counterexample (`arXiv:2502.05154v1`, Theorem 2.1(i)–(iv), lines 170, 176,
181, 187, 230)**: on the left Hilbert `M_2(ℂ)`-module `TwoGenLeftModule M2` at unit vector
`e₁ = (1, 0)`, with self-adjoint operators `T = matrixPMap 0 0 c₁` and `S = matrixPMap 0 0 1`,
the second inequality `-(1/4) • (⟪[T, S]e₁, e₁⟫ + [⟪Te₁, e₁⟫, ⟪Se₁, e₁⟫])^2 ≤
(⟪Te₁, Se₁⟫ - ⟪Te₁, e₁⟫ ⟪Se₁, e₁⟫)(⟪Se₁, Te₁⟫ - ⟪Se₁, e₁⟫ ⟪Te₁, e₁⟫)` fails in `M_2(ℂ)`. -/
theorem erratum_1_theorem_2_1_i_second_counterexample :
    let T := TwoGenLeftModule.matrixPMap (0 : M2) 0 witnessMatrixC1
    let S := TwoGenLeftModule.matrixPMap (0 : M2) 0 1
    let x := TwoGenLeftModule.e1 M2
    have hx : x ∈ (opComm T S).domain :=
      ⟨⟨Submodule.mem_top, Submodule.mem_top⟩, ⟨Submodule.mem_top, Submodule.mem_top⟩⟩
    IsModuleSelfAdjoint M2 T ∧
      IsModuleSelfAdjoint M2 S ∧
      inner M2 x x = 1 ∧
      ¬ (-(1 / 4 : ℝ) •
          (inner M2 (opComm T S ⟨x, hx⟩) x +
            ringComm (inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x)
              (inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x)) ^ 2 ≤
        (inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩)
            (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) -
          inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x *
            inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x) *
        (inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩)
            (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) -
          inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x *
            inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x)) := by
  intro T S x hx
  refine ⟨TwoGenLeftModule.isModuleSelfAdjoint_matrixPMap (IsSelfAdjoint.zero _)
      (IsSelfAdjoint.zero _) _,
    TwoGenLeftModule.isModuleSelfAdjoint_matrixPMap (IsSelfAdjoint.zero _)
      (IsSelfAdjoint.zero _) _,
    TwoGenLeftModule.inner_e1_e1, ?_⟩
  intro hle
  have hlhs :
      -(1 / 4 : ℝ) •
          (inner M2 (opComm T S ⟨x, hx⟩) x +
            ringComm (inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x)
              (inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x)) ^ 2 =
        -(1 / 4 : ℝ) • (witnessMatrixC1 - star witnessMatrixC1) ^ 2 := by
    have hcomm_op : inner M2 (opComm T S ⟨x, hx⟩) x = star witnessMatrixC1 - witnessMatrixC1 := by
      dsimp only [T, S, x]
      simp [opComm_apply, TwoGenLeftModule.matrixPMap]
    have hTx : inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x = 0 := by
      dsimp only [T, x]
      simp [TwoGenLeftModule.matrixPMap]
    have hSx : inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x = 0 := by
      dsimp only [S, x]
      simp [TwoGenLeftModule.matrixPMap]
    rw [hcomm_op, hTx, hSx, ringComm_def]
    simp only [mul_zero, sub_self, add_zero]
    have hneg : star witnessMatrixC1 - witnessMatrixC1 =
        -(witnessMatrixC1 - star witnessMatrixC1) := by abel
    rw [hneg, neg_sq]
  have hrhs :
      (inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩)
          (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) -
        inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x *
          inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x) *
      (inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩)
          (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) -
        inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x *
          inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x) =
      witnessMatrixC1 * star witnessMatrixC1 := by
    dsimp only [T, S, x]
    simp [TwoGenLeftModule.matrixPMap]
  rw [hlhs, hrhs] at hle
  have hnonneg :
      0 ≤ witnessMatrixC1 * star witnessMatrixC1 +
        (1 / 4 : ℝ) • (witnessMatrixC1 - star witnessMatrixC1) ^ 2 := by
    have h1 := sub_nonneg.mpr hle
    rwa [neg_smul, sub_neg_eq_add] at h1
  rw [witnessMatrixC1_mul_star_add_quarter_sub_sq] at hnonneg
  let v : Fin 2 → ℂ := ![1, 2 * Complex.I]
  have hquad_of_nonneg : ∀ M : M2, 0 ≤ M →
      0 ≤ (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * (M i j * v j)).re := by
    intro M hM
    rw [StarOrderedRing.nonneg_iff] at hM
    induction hM using AddSubmonoid.closure_induction with
    | mem m hm =>
      obtain ⟨b, rfl⟩ := hm
      have hsum_eq :
          ∑ i : Fin 2, ∑ j : Fin 2, star (v i) * ((star b * b) i j * v j) =
            ∑ k : Fin 2, star (∑ i : Fin 2, b k i * v i) * (∑ j : Fin 2, b k j * v j) := by
        simp only [Fin.sum_univ_two, cstarMatrix_mul_apply, CStarMatrix.star_apply, star_add,
          star_mul]
        ring
      rw [hsum_eq, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      set w : ℂ := ∑ j : Fin 2, b k j * v j
      have hw : (star w * w).re = w.re ^ 2 + w.im ^ 2 := by
        simp [sq]
      rw [hw]
      positivity
    | zero => simp
    | add m₁ m₂ _ _ hm₁ hm₂ =>
      simp only [CStarMatrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib,
        Complex.add_re] at hm₁ hm₂ ⊢
      linarith
  have hquad_nonneg := hquad_of_nonneg _ hnonneg
  have hquad_neg :
      (∑ i : Fin 2, ∑ j : Fin 2,
        star (v i) * ((CStarMatrix.ofMatrix !![1, Complex.I; -Complex.I, 0] : M2) i j * v j)).re =
        -3 := by
    simp only [v, Fin.sum_univ_two, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
    simp
    norm_num
  linarith

/-- Off-diagonal matrix unit `d₀ = [[0, 1], [0, 0]] ∈ M_2(ℂ)` for Erratum 2. -/
noncomputable def witnessMatrixD0 : M2 :=
  CStarMatrix.ofMatrix !![0, 1; 0, 0]

/-- **Erratum 2 Counterexample and Joint Non-Vacuity Witness (`arXiv:2502.05154v1`, Theorem 2.1
and Corollary 2.2(i), lines 171, 176, 182, 187, 192, 198, 203, 236, 278)**:
on `TwoGenLeftModule M2` at unit vector `x = ((3/5) • 1, (4/5) • 1)` with noncommuting
self-adjoint operators `T = matrixPMap 0 0 a₀` and `S = matrixPMap 0 0 d₀`, the commutator
expectation values do not commute (`[⟪Tx, x⟫, ⟪Sx, x⟫] ≠ 0`), Theorem 2.1(v)–(vii) and
Corollary 2.2(i)–(ii) hold non-trivially, and the paper's rewritten commutator product with
`+ [⟪Tx, x⟫, ⟪Sx, x⟫]` in the second factor differs from
`-(⟪[T, S]x, x⟫ + [⟪Tx, x⟫, ⟪Sx, x⟫])^2`. -/
theorem erratum_2_and_joint_nonvacuity_witness :
    let T := TwoGenLeftModule.matrixPMap (0 : M2) 0 witnessMatrixA0
    let S := TwoGenLeftModule.matrixPMap (0 : M2) 0 witnessMatrixD0
    let x : TwoGenLeftModule M2 := ⟨(3 / 5 : ℂ) • 1, (4 / 5 : ℂ) • 1⟩
    have hx : x ∈ (opComm T S).domain :=
      ⟨⟨Submodule.mem_top, Submodule.mem_top⟩, ⟨Submodule.mem_top, Submodule.mem_top⟩⟩
    IsModuleSelfAdjoint M2 T ∧
      IsModuleSelfAdjoint M2 S ∧
      inner M2 x x = 1 ∧
      ringComm (inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x)
        (inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x) ≠ 0 ∧
      -(inner M2 (opComm T S ⟨x, hx⟩) x +
          ringComm (inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x)
            (inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x)) ^ 2 ≠
        (inner M2 (opComm T S ⟨x, hx⟩) x +
            ringComm (inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x)
              (inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x)) *
          (inner M2 x (opComm T S ⟨x, hx⟩) +
            ringComm (inner M2 (T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩) x)
              (inner M2 (S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩) x)) := by
  intro T S x hx
  refine ⟨TwoGenLeftModule.isModuleSelfAdjoint_matrixPMap (IsSelfAdjoint.zero _)
      (IsSelfAdjoint.zero _) _,
    TwoGenLeftModule.isModuleSelfAdjoint_matrixPMap (IsSelfAdjoint.zero _)
      (IsSelfAdjoint.zero _) _, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [x] <;> norm_num
  · intro hzero
    have h01 := congrArg (fun M : M2 ↦ M 0 1) hzero
    dsimp only [T, S, x] at h01
    simp [TwoGenLeftModule.matrixPMap, ringComm_def, witnessMatrixA0,
      witnessMatrixD0, cstarMatrix_mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · intro heq
    have h00 := congrArg (fun M : M2 ↦ M 0 0) heq
    dsimp only [T, S, x] at h00
    simp [opComm_apply, TwoGenLeftModule.matrixPMap, ringComm_def, sq, witnessMatrixA0,
      witnessMatrixD0, cstarMatrix_mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two] at h00
    norm_num at h00

end MatrixCounterexamples

end Papers.arxiv_2502_05154
