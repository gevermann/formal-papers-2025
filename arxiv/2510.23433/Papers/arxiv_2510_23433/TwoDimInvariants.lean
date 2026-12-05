module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anti Maria Aader, Viktor Abramov, Olga
   Liivapuu, "Associative ternary algebras and ternary Lie algebras at cube roots of unity",
   arXiv:2510.23433, https://arxiv.org/abs/2510.23433v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2510_23433.OmegaCommutator
public import Papers.arxiv_2510_23433.StructureConstants

/-!
# Characteristic Invariants and Counterexample for 2-Dimensional Ternary `ω`-Lie Algebras

Formalization of the `GL(2, ℂ)` characteristic-matrix invariants, the counterexample
`TwoDimModel ω 1 0 0 0` to the unqualified 4-type claim of Theorem 2 (`arXiv:2510.23433v1`,
Section 5A, lines 523–546), and the pairwise non-isomorphism of Types I–IV under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers:

- Characteristic `(1, 1)`-matrix `twoDimCharMatrix b` of a 2-dimensional ternary bracket and its
  `GL(2, ℂ)` twisted similarity law `M ↦ (det A) • (A⁻¹ * M * A)`.
- Isomorphism invariants: vanishing trace, vanishing determinant, vanishing matrix, scalar-matrix
  locus `ℂ · I₂`, and the projective invariant `det M / (trace M) ^ 2`.
- Genuine `TernarEquiv` counterexample `TwoDimModel ω 1 0 0 0` disproving the unqualified 4-type
  classification claim of Theorem 2, bracket surjectivity in Types II and IV, and pairwise
  non-isomorphism of `TwoDimTypeI ω` through `TwoDimTypeIV ω`.

## Main declarations

- `Papers.arxiv_2510_23433.twoDimCharMatrix`,
  `Papers.arxiv_2510_23433.twoDimCharMatrix_basisChangeComplex`,
  `Papers.arxiv_2510_23433.twoDimCharMatrix_equiv`
- `Papers.arxiv_2510_23433.twoDimCharMatrix_trace_eq_zero_iff_of_equiv`,
  `Papers.arxiv_2510_23433.twoDimCharMatrix_det_eq_zero_iff_of_equiv`,
  `Papers.arxiv_2510_23433.twoDimCharMatrix_eq_zero_iff_of_equiv`,
  `Papers.arxiv_2510_23433.twoDimCharMatrix_exists_smul_one_iff_of_equiv`,
  `Papers.arxiv_2510_23433.twoDimCharMatrix_det_div_trace_sq_of_equiv`
- `Papers.arxiv_2510_23433.twoDimCounterexample_disproves_typesI_to_IV`,
  `Papers.arxiv_2510_23433.twoDimTypeII_br_surjective`,
  `Papers.arxiv_2510_23433.twoDimTypeIV_br_surjective`,
  `Papers.arxiv_2510_23433.twoDimTypesI_to_IV_pairwise_non_equiv`

## Source correspondence & errata

`preprint.tex` (`arXiv:2510.23433v1`), Section 5A, lines 523–546.
See `README.md#formalization-notes` for Theorem 2 (`TwoDimModel ω 1 0 0 0` counterexample and
sharp `sl₂(ℂ) ∪ ℂ · I₂` / `TwoDimTypeV` repair).
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Part 1: Characteristic `(1, 1)`-Matrix and `GL(2, ℂ)` Invariants -/

/-- Characteristic `(1, 1)`-matrix `[[C⁰₀₁₀, -C⁰₁₀₁], [C¹₀₁₀, -C¹₁₀₁]]` of a 2-dimensional
complex vector space `L` with a ternary bracket in basis `b : Module.Basis (Fin 2) ℂ L`. -/
noncomputable def twoDimCharMatrix {L : Type*} [AddCommGroup L] [Module ℂ L] [Ternar L]
    (b : Module.Basis (Fin 2) ℂ L) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => structureConstants b 0 1 0 0
    | 0, 1 => -structureConstants b 1 0 1 0
    | 1, 0 => structureConstants b 0 1 0 1
    | 1, 1 => -structureConstants b 1 0 1 1

/-- Unapplied definitional form of `twoDimCharMatrix`. -/
theorem twoDimCharMatrix_def {L : Type*} [AddCommGroup L] [Module ℂ L] [Ternar L]
    (b : Module.Basis (Fin 2) ℂ L) :
    twoDimCharMatrix b = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => structureConstants b 0 1 0 0
      | 0, 1 => -structureConstants b 1 0 1 0
      | 1, 0 => structureConstants b 0 1 0 1
      | 1, 1 => -structureConstants b 1 0 1 1 := by rfl

@[simp] theorem twoDimCharMatrix_apply_zero_zero {L : Type*} [AddCommGroup L] [Module ℂ L]
    [Ternar L] (b : Module.Basis (Fin 2) ℂ L) :
    twoDimCharMatrix b 0 0 = structureConstants b 0 1 0 0 := by rfl

@[simp] theorem twoDimCharMatrix_apply_zero_one {L : Type*} [AddCommGroup L] [Module ℂ L]
    [Ternar L] (b : Module.Basis (Fin 2) ℂ L) :
    twoDimCharMatrix b 0 1 = -structureConstants b 1 0 1 0 := by rfl

@[simp] theorem twoDimCharMatrix_apply_one_zero {L : Type*} [AddCommGroup L] [Module ℂ L]
    [Ternar L] (b : Module.Basis (Fin 2) ℂ L) :
    twoDimCharMatrix b 1 0 = structureConstants b 0 1 0 1 := by rfl

@[simp] theorem twoDimCharMatrix_apply_one_one {L : Type*} [AddCommGroup L] [Module ℂ L]
    [Ternar L] (b : Module.Basis (Fin 2) ℂ L) :
    twoDimCharMatrix b 1 1 = -structureConstants b 1 0 1 1 := by rfl

@[simp] theorem twoDimCharMatrix_twoDimBasis (ω a b c d : ℂ) :
    twoDimCharMatrix (twoDimBasis ω a b c d) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a
        | 0, 1 => -c
        | 1, 0 => b
        | 1, 1 => -d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `GL(2, ℂ)` transformation law `twoDimCharMatrix (basisChangeComplex b A) =
A.det • (A⁻¹ * twoDimCharMatrix b * A)` for a 2-dimensional `ComplexTernaryOmegaLieAlgebra`. -/
theorem twoDimCharMatrix_basisChangeComplex {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    twoDimCharMatrix (basisChangeComplex b A) =
      (A : Matrix (Fin 2) (Fin 2) ℂ).det •
        ((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * twoDimCharMatrix b *
          (A : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hω := TernaryOmegaLieAlgebra.isPrimitiveRoot_omega (ω := ω) (L := L)
  have hstar : star ω = -1 - ω := by linear_combination one_add_cubeRoot_add_star hω
  let b' := basisChangeComplex b A
  let P : Matrix (Fin 2) (Fin 2) ℂ := A
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : _)
  have hPinv : Pinv = P⁻¹ := Matrix.GeneralLinearGroup.coe_inv A
  have hrepr : ∀ j i : Fin 2, b.repr (b' j) i = P i j := fun j i ↦ by
    rw [basisChangeComplex_apply, map_sum, Fin.sum_univ_two]
    fin_cases i <;> simp [Module.Basis.repr_self, P]
  have hbr0 : ∀ q : Fin 2,
      b.repr (Ternar.br (b' 0) (b' 1) (b' 0)) q =
        P.det * (twoDimCharMatrix b q 0 * P 0 0 + twoDimCharMatrix b q 1 * P 1 0) := by
    intro q
    rw [br_eq_fin2_basis_comb b (b' 0) (b' 1) (b' 0)]
    simp only [hrepr, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ← structureConstants_apply, Matrix.det_fin_two, hstar]
    fin_cases q
    · dsimp
      rw [twoDimCharMatrix_apply_zero_zero, twoDimCharMatrix_apply_zero_one]
      ring
    · dsimp
      rw [twoDimCharMatrix_apply_one_zero, twoDimCharMatrix_apply_one_one]
      ring
  have hbr1 : ∀ q : Fin 2,
      -b.repr (Ternar.br (b' 1) (b' 0) (b' 1)) q =
        P.det * (twoDimCharMatrix b q 0 * P 0 1 + twoDimCharMatrix b q 1 * P 1 1) := by
    intro q
    rw [br_eq_fin2_basis_comb b (b' 1) (b' 0) (b' 1)]
    simp only [hrepr, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ← structureConstants_apply, Matrix.det_fin_two, hstar]
    fin_cases q
    · dsimp
      rw [twoDimCharMatrix_apply_zero_zero, twoDimCharMatrix_apply_zero_one]
      ring
    · dsimp
      rw [twoDimCharMatrix_apply_one_zero, twoDimCharMatrix_apply_one_one]
      ring
  have hb' : ∀ m j : Fin 2, b'.repr (b j) m = Pinv m j :=
    fun m j ↦ basisChangeComplex_repr_basis b A j m
  have hcoord : ∀ x : L, ∀ m : Fin 2,
      b'.repr x m = Pinv m 0 * b.repr x 0 + Pinv m 1 * b.repr x 1 := by
    intro x m
    have hx : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 :=
      (b.sum_repr x).symm.trans (Fin.sum_univ_two _)
    conv_lhs => rw [hx, map_add, map_smul, map_smul]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb']
    ring
  rw [← hPinv]
  ext m k
  fin_cases k <;> dsimp
  · have hm : twoDimCharMatrix (basisChangeComplex b A) m 0 =
        structureConstants b' 0 1 0 m := by
      fin_cases m <;> rfl
    rw [hm, structureConstants_apply, hcoord _ m, hbr0 0, hbr0 1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · have hm : twoDimCharMatrix (basisChangeComplex b A) m 1 =
        -structureConstants b' 1 0 1 m := by
      fin_cases m <;> rfl
    rw [hm, structureConstants_apply, hcoord _ m]
    have hneg : -(Pinv m 0 * b.repr (Ternar.br (b' 1) (b' 0) (b' 1)) 0 +
        Pinv m 1 * b.repr (Ternar.br (b' 1) (b' 0) (b' 1)) 1) =
        Pinv m 0 * (-b.repr (Ternar.br (b' 1) (b' 0) (b' 1)) 0) +
        Pinv m 1 * (-b.repr (Ternar.br (b' 1) (b' 0) (b' 1)) 1) := by ring
    rw [hneg, hbr1 0, hbr1 1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma det_ne_zero_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A * B = 1) : A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

/-- Under any `ComplexTernaryOmegaLieEquiv e : L₁ ≃ L₂`, the characteristic matrices in bases
`b₁` and `b₂` are related by `M₂ = A.det • (A⁻¹ * M₁ * A)` where
`A = b₁.toMatrix (e.symm ∘ b₂)`. -/
theorem twoDimCharMatrix_equiv {ω : ℂ} {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℂ L₁]
    [ComplexTernaryOmegaLieAlgebra ω L₁] [AddCommGroup L₂] [Module ℂ L₂]
    [ComplexTernaryOmegaLieAlgebra ω L₂] (e : ComplexTernaryOmegaLieEquiv L₁ L₂)
    (b₁ : Module.Basis (Fin 2) ℂ L₁) (b₂ : Module.Basis (Fin 2) ℂ L₂) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      (A : Matrix (Fin 2) (Fin 2) ℂ) = b₁.toMatrix (e.symm ∘ b₂) ∧
      twoDimCharMatrix b₂ =
        (A : Matrix (Fin 2) (Fin 2) ℂ).det •
          ((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * twoDimCharMatrix b₁ *
            (A : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let b₁e : Module.Basis (Fin 2) ℂ L₂ := b₁.map e.toLinearEquiv
  have hesymm : ∀ y : L₂, e.toLinearEquiv.symm y = e.symm y := fun y ↦ by
    apply e.toLinearEquiv.injective
    simp only [LinearEquiv.apply_symm_apply, ComplexTernaryOmegaLieEquiv.coe_toLinearEquiv,
      ComplexTernaryOmegaLieEquiv.apply_symm_apply]
  have hmul : b₁e.toMatrix b₂ * b₂.toMatrix b₁e = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip b₁e b₂
  have hdet : (b₁e.toMatrix b₂).det ≠ 0 := det_ne_zero_of_mul_eq_one hmul
  let A : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (b₁e.toMatrix b₂) hdet
  have hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = b₁.toMatrix (e.symm ∘ b₂) := by
    have hmap : b₁e.toMatrix b₂ = b₁.toMatrix (e.toLinearEquiv.symm ∘ b₂) :=
      Module.Basis.toMatrix_map b₁ e.toLinearEquiv b₂
    have hfn : (e.toLinearEquiv.symm ∘ b₂ : Fin 2 → L₁) = e.symm ∘ b₂ :=
      funext fun i ↦ hesymm _
    exact hmap.trans (congrArg b₁.toMatrix hfn)
  have hb₂ : basisChangeComplex b₁e A = b₂ := by
    ext j
    rw [basisChangeComplex_apply]
    change ∑ i, (b₁e.toMatrix b₂) i j • b₁e i = b₂ j
    simp only [Module.Basis.toMatrix_apply, Module.Basis.sum_repr]
  have hchar : twoDimCharMatrix b₁e = twoDimCharMatrix b₁ := by
    have hsc : ∀ i j k m : Fin 2,
        structureConstants b₁e i j k m = structureConstants b₁ i j k m := by
      intro i j k m
      simp only [structureConstants_apply, b₁e, Module.Basis.map_apply, Module.Basis.map_repr,
        LinearEquiv.trans_apply, ComplexTernaryOmegaLieEquiv.coe_toLinearEquiv, hesymm]
      rw [← ComplexTernaryOmegaLieEquiv.map_br e, ComplexTernaryOmegaLieEquiv.symm_apply_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;> simp only [twoDimCharMatrix_apply_zero_zero,
      twoDimCharMatrix_apply_zero_one, twoDimCharMatrix_apply_one_zero,
      twoDimCharMatrix_apply_one_one, hsc]
  refine ⟨A, hA, ?_⟩
  rw [← hb₂, twoDimCharMatrix_basisChangeComplex b₁e A, hchar]

private lemma gl_det_inv_mul_det {A : Matrix.GeneralLinearGroup (Fin 2) ℂ} :
    ((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹).det * (A : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [← Matrix.det_mul, ← Matrix.GeneralLinearGroup.coe_inv, ← Matrix.GeneralLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]

private lemma gl_det_ne_zero (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    (A : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
  intro h0
  have h := gl_det_inv_mul_det (A := A)
  rw [h0, mul_zero] at h
  exact zero_ne_one h

private lemma trace_twisted_sim (A : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((A : Matrix (Fin 2) (Fin 2) ℂ).det •
      ((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * M * (A : Matrix (Fin 2) (Fin 2) ℂ))).trace =
      (A : Matrix (Fin 2) (Fin 2) ℂ).det * M.trace := by
  rw [Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_inv,
    ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_mul]

private lemma det_twisted_sim (A : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((A : Matrix (Fin 2) (Fin 2) ℂ).det •
      ((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * M * (A : Matrix (Fin 2) (Fin 2) ℂ))).det =
      (A : Matrix (Fin 2) (Fin 2) ℂ).det ^ 2 * M.det := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul]
  calc
    (A : Matrix (Fin 2) (Fin 2) ℂ).det ^ 2 *
        (((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹).det * M.det * (A : Matrix (Fin 2) (Fin 2) ℂ).det)
      = (A : Matrix (Fin 2) (Fin 2) ℂ).det ^ 2 *
          ((((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹).det * (A : Matrix (Fin 2) (Fin 2) ℂ).det) *
            M.det) := by ring
    _ = (A : Matrix (Fin 2) (Fin 2) ℂ).det ^ 2 * M.det := by rw [gl_det_inv_mul_det, one_mul]

/-- Invariance of `(twoDimCharMatrix b).trace = 0` under `ComplexTernaryOmegaLieEquiv`. -/
theorem twoDimCharMatrix_trace_eq_zero_iff_of_equiv {ω : ℂ} {L₁ L₂ : Type*}
    [AddCommGroup L₁] [Module ℂ L₁] [ComplexTernaryOmegaLieAlgebra ω L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [ComplexTernaryOmegaLieAlgebra ω L₂]
    (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (b₁ : Module.Basis (Fin 2) ℂ L₁)
    (b₂ : Module.Basis (Fin 2) ℂ L₂) :
    (twoDimCharMatrix b₁).trace = 0 ↔ (twoDimCharMatrix b₂).trace = 0 := by
  obtain ⟨A, _, hM⟩ := twoDimCharMatrix_equiv e b₁ b₂
  rw [hM, trace_twisted_sim, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (gl_det_ne_zero A)⟩

/-- Invariance of `(twoDimCharMatrix b).det = 0` under `ComplexTernaryOmegaLieEquiv`. -/
theorem twoDimCharMatrix_det_eq_zero_iff_of_equiv {ω : ℂ} {L₁ L₂ : Type*}
    [AddCommGroup L₁] [Module ℂ L₁] [ComplexTernaryOmegaLieAlgebra ω L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [ComplexTernaryOmegaLieAlgebra ω L₂]
    (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (b₁ : Module.Basis (Fin 2) ℂ L₁)
    (b₂ : Module.Basis (Fin 2) ℂ L₂) :
    (twoDimCharMatrix b₁).det = 0 ↔ (twoDimCharMatrix b₂).det = 0 := by
  obtain ⟨A, _, hM⟩ := twoDimCharMatrix_equiv e b₁ b₂
  rw [hM, det_twisted_sim, mul_eq_zero, sq_eq_zero_iff]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (gl_det_ne_zero A)⟩

/-- Invariance of `twoDimCharMatrix b = 0` under `ComplexTernaryOmegaLieEquiv`. -/
theorem twoDimCharMatrix_eq_zero_iff_of_equiv {ω : ℂ} {L₁ L₂ : Type*}
    [AddCommGroup L₁] [Module ℂ L₁] [ComplexTernaryOmegaLieAlgebra ω L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [ComplexTernaryOmegaLieAlgebra ω L₂]
    (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (b₁ : Module.Basis (Fin 2) ℂ L₁)
    (b₂ : Module.Basis (Fin 2) ℂ L₂) :
    twoDimCharMatrix b₁ = 0 ↔ twoDimCharMatrix b₂ = 0 := by
  obtain ⟨A, _, hM⟩ := twoDimCharMatrix_equiv e b₁ b₂
  rw [hM, smul_eq_zero]
  constructor
  · intro h
    right
    simp [h]
  · rintro (hd | hconj)
    · exact absurd hd (gl_det_ne_zero A)
    · have h1 : (A : Matrix (Fin 2) (Fin 2) ℂ) *
          ((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * twoDimCharMatrix b₁ *
            (A : Matrix (Fin 2) (Fin 2) ℂ)) *
          (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 0 := by
        rw [hconj, Matrix.mul_zero, Matrix.zero_mul]
      have hmul : (A : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_inv, ← Matrix.GeneralLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
      have h2 : (A : Matrix (Fin 2) (Fin 2) ℂ) * ((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
          twoDimCharMatrix b₁ * (A : Matrix (Fin 2) (Fin 2) ℂ)) *
          (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = twoDimCharMatrix b₁ := by
        calc
          (A : Matrix (Fin 2) (Fin 2) ℂ) * ((A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
              twoDimCharMatrix b₁ * (A : Matrix (Fin 2) (Fin 2) ℂ)) *
              (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
            = (((A : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *
                twoDimCharMatrix b₁) *
                ((A : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = twoDimCharMatrix b₁ := by rw [hmul, Matrix.one_mul, Matrix.mul_one]
      rwa [h2] at h1

private lemma twoDimCharMatrix_exists_smul_one_of_equiv {ω : ℂ} {L₁ L₂ : Type*}
    [AddCommGroup L₁] [Module ℂ L₁] [ComplexTernaryOmegaLieAlgebra ω L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [ComplexTernaryOmegaLieAlgebra ω L₂]
    (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (b₁ : Module.Basis (Fin 2) ℂ L₁)
    (b₂ : Module.Basis (Fin 2) ℂ L₂)
    (h : ∃ μ : ℂ, twoDimCharMatrix b₁ = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ μ : ℂ, twoDimCharMatrix b₂ = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨A, _, hM⟩ := twoDimCharMatrix_equiv e b₁ b₂
  refine ⟨(A : Matrix (Fin 2) (Fin 2) ℂ).det * μ, ?_⟩
  have hinv : (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_inv, ← Matrix.GeneralLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  rw [hM, hμ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hinv, smul_smul]

/-- Invariance of the scalar-matrix property `∃ μ, twoDimCharMatrix b = μ • 1` under
`ComplexTernaryOmegaLieEquiv`. -/
theorem twoDimCharMatrix_exists_smul_one_iff_of_equiv {ω : ℂ} {L₁ L₂ : Type*}
    [AddCommGroup L₁] [Module ℂ L₁] [ComplexTernaryOmegaLieAlgebra ω L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [ComplexTernaryOmegaLieAlgebra ω L₂]
    (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (b₁ : Module.Basis (Fin 2) ℂ L₁)
    (b₂ : Module.Basis (Fin 2) ℂ L₂) :
    (∃ μ : ℂ, twoDimCharMatrix b₁ = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      (∃ μ : ℂ, twoDimCharMatrix b₂ = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨twoDimCharMatrix_exists_smul_one_of_equiv e b₁ b₂,
    twoDimCharMatrix_exists_smul_one_of_equiv e.symm b₂ b₁⟩

/-- Invariance of the projective invariant `det M / (trace M) ^ 2` when `trace M ≠ 0`. -/
theorem twoDimCharMatrix_det_div_trace_sq_of_equiv {ω : ℂ} {L₁ L₂ : Type*}
    [AddCommGroup L₁] [Module ℂ L₁] [ComplexTernaryOmegaLieAlgebra ω L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [ComplexTernaryOmegaLieAlgebra ω L₂]
    (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (b₁ : Module.Basis (Fin 2) ℂ L₁)
    (b₂ : Module.Basis (Fin 2) ℂ L₂) (htr : (twoDimCharMatrix b₁).trace ≠ 0) :
    (twoDimCharMatrix b₂).trace ≠ 0 ∧
      (twoDimCharMatrix b₂).det / (twoDimCharMatrix b₂).trace ^ 2 =
        (twoDimCharMatrix b₁).det / (twoDimCharMatrix b₁).trace ^ 2 := by
  have htr2 : (twoDimCharMatrix b₂).trace ≠ 0 :=
    mt (twoDimCharMatrix_trace_eq_zero_iff_of_equiv e b₁ b₂).mpr htr
  obtain ⟨A, _, hM⟩ := twoDimCharMatrix_equiv e b₁ b₂
  refine ⟨htr2, ?_⟩
  rw [hM, det_twisted_sim, trace_twisted_sim, mul_pow]
  have hd : (A : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := gl_det_ne_zero A
  field_simp [hd, htr]

/-! ### Part 2: Counterexample `TwoDimModel ω 1 0 0 0` and Pairwise Non-Isomorphisms -/

/-- `ComplexTernaryOmegaLieAlgebra` structure on `TwoDimModel ω a b c d` whose underlying
`Ternar` agrees pointwise with `instTernarTwoDimModel ω a b c d`. -/
@[instance_reducible]
noncomputable def twoDimModelOmegaLie {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c d : ℂ) :
    ComplexTernaryOmegaLieAlgebra ω (TwoDimModel ω a b c d) :=
  have hstar : star ω = -1 - ω := by linear_combination one_add_cubeRoot_add_star hω
  have hsq : ω ^ 2 = -1 - ω := by rw [← star_cubeRoot_eq_sq hω, hstar]
  have hsmul₁ : ∀ (α : ℂ) (u v w : TwoDimModel ω a b c d),
      Ternar.br (α • u) v w = α • Ternar.br u v w := fun α u v w ↦ by
    ext i
    fin_cases i <;> · simp; ring
  have hsmul₂ : ∀ (α : ℂ) (u v w : TwoDimModel ω a b c d),
      Ternar.br u (α • v) w = α • Ternar.br u v w := fun α u v w ↦ by
    ext i
    fin_cases i <;> · simp; ring
  have hsmul₃ : ∀ (α : ℂ) (u v w : TwoDimModel ω a b c d),
      Ternar.br u v (α • w) = α • Ternar.br u v w := fun α u v w ↦ by
    ext i
    fin_cases i <;> · simp; ring
  { br := Ternar.br
    isPrimitiveRoot_omega := hω
    br_add_left := fun u₁ u₂ v w ↦ by
      ext i
      fin_cases i <;> · simp; ring
    br_add_mid := fun u v₁ v₂ w ↦ by
      ext i
      fin_cases i <;> · simp; ring
    br_add_right := fun u v w₁ w₂ ↦ by
      ext i
      fin_cases i <;> · simp; ring
    br_real_smul_left := fun r ↦ hsmul₁ (r : ℂ)
    br_real_smul_mid := fun r ↦ hsmul₂ (r : ℂ)
    br_real_smul_right := fun r ↦ hsmul₃ (r : ℂ)
    br_omega_symm := fun u v w ↦ by
      ext i
      fin_cases i <;> dsimp
      · change toFin2 (Ternar.br u v w) 0 = ω * toFin2 (Ternar.br v w u) 0
        rw [toFin2_br_zero, toFin2_br_zero, hstar]
        ring_nf
        rw [hsq]
        ring
      · change toFin2 (Ternar.br u v w) 1 = ω * toFin2 (Ternar.br v w u) 1
        rw [toFin2_br_one, toFin2_br_one, hstar]
        ring_nf
        rw [hsq]
        ring
    br_omega_conj_symm := fun u v w ↦ by
      ext i
      fin_cases i <;> dsimp
      · change toFin2 (Ternar.br u v w) 0 = star ω * toFin2 (Ternar.br w u v) 0
        rw [toFin2_br_zero, toFin2_br_zero, hstar]
        ring_nf
        rw [hsq]
        ring
      · change toFin2 (Ternar.br u v w) 1 = star ω * toFin2 (Ternar.br w u v) 1
        rw [toFin2_br_one, toFin2_br_one, hstar]
        ring_nf
        rw [hsq]
        ring
    ga15_identity := fun u v w x y ↦ by
      ext i
      fin_cases i <;> dsimp
      · change toFin2 (ga15Sum Ternar.br u v w x y) 0 = 0
        simp only [ga15Sum_apply, ga15FourSum_apply, map_add, Pi.add_apply, toFin2_br_zero,
          toFin2_br_one, hstar]
        ring_nf
      · change toFin2 (ga15Sum Ternar.br u v w x y) 1 = 0
        simp only [ga15Sum_apply, ga15FourSum_apply, map_add, Pi.add_apply, toFin2_br_zero,
          toFin2_br_one, hstar]
        ring_nf
    br_smul_left := hsmul₁
    br_smul_mid := hsmul₂
    br_smul_right := hsmul₃ }

/-- The underlying `Ternar` of `twoDimModelOmegaLie hω a b c d` equals
`instTernarTwoDimModel ω a b c d`. -/
theorem twoDimModelOmegaLie_toTernar {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c d : ℂ) :
    (twoDimModelOmegaLie hω a b c d).toTernar = instTernarTwoDimModel ω a b c d :=
  Ternar.ext fun _ _ _ ↦ rfl

/-- `TwoDimModel ω 1 0 0 0` is not `TernarEquiv` to `TwoDimTypeI ω` (since Type I is abelian
while `[e₀, e₁, e₀] = e₀ ≠ 0` in `TwoDimModel ω 1 0 0 0`). -/
theorem twoDimCounterexample_not_ternarEquiv_typeI (ω : ℂ) :
    ¬ Nonempty (TernarEquiv (TwoDimModel ω 1 0 0 0) (TwoDimTypeI ω)) := by
  rintro ⟨e⟩
  have h1 : Ternar.br (twoDimBasis ω 1 0 0 0 0) (twoDimBasis ω 1 0 0 0 1)
      (twoDimBasis ω 1 0 0 0 0) = twoDimBasis ω 1 0 0 0 0 := by simp
  have h2 : Ternar.br (e (twoDimBasis ω 1 0 0 0 0)) (e (twoDimBasis ω 1 0 0 0 1))
      (e (twoDimBasis ω 1 0 0 0 0)) = 0 := by
    ext i
    fin_cases i <;> simp
  have h3 : Ternar.br (e (2 • twoDimBasis ω 1 0 0 0 0)) (e (twoDimBasis ω 1 0 0 0 1))
      (e (twoDimBasis ω 1 0 0 0 0)) = 0 := by
    ext i
    fin_cases i <;> simp
  have h1a := congrArg e h1
  rw [e.map_br, h2] at h1a
  have h1b : Ternar.br (2 • twoDimBasis ω 1 0 0 0 0) (twoDimBasis ω 1 0 0 0 1)
      (twoDimBasis ω 1 0 0 0 0) = 2 • twoDimBasis ω 1 0 0 0 0 := by
    ext i
    fin_cases i <;> simp
  have h1c := congrArg e h1b
  rw [e.map_br, h3] at h1c
  have h4 : twoDimBasis ω 1 0 0 0 0 = 2 • twoDimBasis ω 1 0 0 0 0 :=
    e.injective (h1a.symm.trans h1c)
  have h0 := congrArg (fun x ↦ toFin2 x 0) h4
  simp at h0

private theorem twoDimModel_br_surjective_aux {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (a b c d : ℂ) (p₁ p₂ : ℂ) :
    ∃ u v w : TwoDimModel ω a b c d,
      Ternar.br u v w = toFin2.symm ![p₁ * a + p₂ * c, p₁ * b + p₂ * d] := by
  have hω0 : ω ≠ 0 := cubeRoot_ne_zero hω
  let y : ℂ := ω⁻¹ * p₂
  let x : ℂ := p₁ - star ω * y
  refine ⟨toFin2.symm ![x, y], toFin2.symm ![1, 1], toFin2.symm ![1, 0], ?_⟩
  ext i
  fin_cases i
  · simp [x, y, hω0]
  · simp [x, y, hω0]

/-- In `TwoDimTypeII ω`, every vector lies in the range of `Ternar.br`. -/
theorem twoDimTypeII_br_surjective {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (z : TwoDimTypeII ω) :
    ∃ u v w : TwoDimTypeII ω, Ternar.br u v w = z := by
  obtain ⟨u, v, w, h⟩ := twoDimModel_br_surjective_aux hω 0 1 1 0 (toFin2 z 1) (toFin2 z 0)
  refine ⟨u, v, w, h.trans ?_⟩
  ext i
  fin_cases i <;> simp

/-- In `TwoDimTypeIV ω`, every vector lies in the range of `Ternar.br`. -/
theorem twoDimTypeIV_br_surjective {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (z : TwoDimTypeIV ω) :
    ∃ u v w : TwoDimTypeIV ω, Ternar.br u v w = z := by
  obtain ⟨u, v, w, h⟩ :=
    twoDimModel_br_surjective_aux hω 1 0 0 (-1) (toFin2 z 0) (-toFin2 z 1)
  refine ⟨u, v, w, h.trans ?_⟩
  ext i
  fin_cases i <;> simp

private lemma twoDimCounterexample_not_surjective (ω : ℂ) :
    ¬ (∀ z : TwoDimModel ω 1 0 0 0, ∃ u v w : TwoDimModel ω 1 0 0 0, Ternar.br u v w = z) := by
  intro h
  obtain ⟨u, v, w, hw⟩ := h (twoDimBasis ω 1 0 0 0 1)
  have h0 := congrArg (fun x ↦ toFin2 x 1) hw
  simp at h0

private lemma not_ternarEquiv_of_surj {L₁ L₂ : Type*} [Ternar L₁] [Ternar L₂]
    (h1 : ¬ ∀ z : L₁, ∃ u v w : L₁, Ternar.br u v w = z)
    (h2 : ∀ z : L₂, ∃ u v w : L₂, Ternar.br u v w = z) : ¬ Nonempty (TernarEquiv L₁ L₂) := by
  rintro ⟨e⟩
  apply h1
  intro z
  obtain ⟨u', v', w', hw⟩ := h2 (e z)
  refine ⟨e.symm u', e.symm v', e.symm w', e.injective ?_⟩
  simp [hw]

/-- `TwoDimModel ω 1 0 0 0` is not `TernarEquiv` to `TwoDimTypeII ω`. -/
theorem twoDimCounterexample_not_ternarEquiv_typeII {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (TernarEquiv (TwoDimModel ω 1 0 0 0) (TwoDimTypeII ω)) :=
  not_ternarEquiv_of_surj (twoDimCounterexample_not_surjective ω) (twoDimTypeII_br_surjective hω)

/-- `TwoDimModel ω 1 0 0 0` is not `TernarEquiv` to `TwoDimTypeIV ω`. -/
theorem twoDimCounterexample_not_ternarEquiv_typeIV {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (TernarEquiv (TwoDimModel ω 1 0 0 0) (TwoDimTypeIV ω)) :=
  not_ternarEquiv_of_surj (twoDimCounterexample_not_surjective ω) (twoDimTypeIV_br_surjective hω)

private lemma twoDimTypeIII_double_br_eq_zero (ω : ℂ) (u v w x : TwoDimTypeIII ω) :
    Ternar.br (Ternar.br u v w) x (Ternar.br u v w) = 0 := by
  ext i
  fin_cases i <;> simp

/-- `TwoDimModel ω 1 0 0 0` is not `TernarEquiv` to `TwoDimTypeIII ω` (in Type III,
`[[u, v, w], x, [u, v, w]] = 0` identically, whereas in `TwoDimModel ω 1 0 0 0`
`[[e₀, e₁, e₀], e₁, [e₀, e₁, e₀]] = e₀ ≠ 0`). -/
theorem twoDimCounterexample_not_ternarEquiv_typeIII (ω : ℂ) :
    ¬ Nonempty (TernarEquiv (TwoDimModel ω 1 0 0 0) (TwoDimTypeIII ω)) := by
  rintro ⟨e⟩
  let e₀ := twoDimBasis ω 1 0 0 0 0
  let e₁ := twoDimBasis ω 1 0 0 0 1
  have h1 : Ternar.br (Ternar.br e₀ e₁ e₀) e₁ (Ternar.br e₀ e₁ e₀) = e₀ := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have h2 : Ternar.br (Ternar.br (2 • e₀) ((2 : ℂ)⁻¹ • e₁) (2 • e₀)) ((2 : ℂ)⁻¹ • e₁)
      (Ternar.br (2 • e₀) ((2 : ℂ)⁻¹ • e₁) (2 • e₀)) = 2 • e₀ := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have h1' := congrArg e h1
  rw [e.map_br, e.map_br, twoDimTypeIII_double_br_eq_zero] at h1'
  have h2' := congrArg e h2
  rw [e.map_br, e.map_br, twoDimTypeIII_double_br_eq_zero] at h2'
  have heq : e₀ = 2 • e₀ := e.injective (h1'.symm.trans h2')
  have hc := congrArg (fun x ↦ toFin2 x 0) heq
  simp [e₀] at hc

/-- Unqualified Theorem 2 counterexample: for every primitive cube root of unity `ω`,
`TwoDimModel ω 1 0 0 0` is a 2-dimensional `ComplexTernaryOmegaLieAlgebra` not `TernarEquiv`
to any of `TwoDimTypeI ω`, `TwoDimTypeII ω`, `TwoDimTypeIII ω`, or `TwoDimTypeIV ω`. -/
theorem twoDimCounterexample_disproves_typesI_to_IV {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (∃ inst : ComplexTernaryOmegaLieAlgebra ω (TwoDimModel ω 1 0 0 0),
      inst.toTernar = instTernarTwoDimModel ω 1 0 0 0) ∧
      Module.finrank ℂ (TwoDimModel ω 1 0 0 0) = 2 ∧
      ¬ Nonempty (TernarEquiv (TwoDimModel ω 1 0 0 0) (TwoDimTypeI ω)) ∧
      ¬ Nonempty (TernarEquiv (TwoDimModel ω 1 0 0 0) (TwoDimTypeII ω)) ∧
      ¬ Nonempty (TernarEquiv (TwoDimModel ω 1 0 0 0) (TwoDimTypeIII ω)) ∧
      ¬ Nonempty (TernarEquiv (TwoDimModel ω 1 0 0 0) (TwoDimTypeIV ω)) :=
  ⟨⟨twoDimModelOmegaLie hω 1 0 0 0, twoDimModelOmegaLie_toTernar hω 1 0 0 0⟩,
    finrank_twoDimModel ω 1 0 0 0,
    twoDimCounterexample_not_ternarEquiv_typeI ω,
    twoDimCounterexample_not_ternarEquiv_typeII hω,
    twoDimCounterexample_not_ternarEquiv_typeIII ω,
    twoDimCounterexample_not_ternarEquiv_typeIV hω⟩

/-- Transports a `ComplexTernaryOmegaLieEquiv` along propositional equalities of `Ternar`
instances. -/
noncomputable def equivCastTernar {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℂ L₁]
    [AddCommGroup L₂] [Module ℂ L₂] {t₁ t₁' : Ternar L₁} {t₂ t₂' : Ternar L₂}
    (h₁ : t₁ = t₁') (h₂ : t₂ = t₂')
    (e : @ComplexTernaryOmegaLieEquiv L₁ L₂ _ _ t₁ _ _ t₂) :
    @ComplexTernaryOmegaLieEquiv L₁ L₂ _ _ t₁' _ _ t₂' := by
  subst h₁ h₂
  exact e

/-- `twoDimCharMatrix` is invariant under propositional equality of `Ternar` instances. -/
lemma twoDimCharMatrix_castTernar {L : Type*} [AddCommGroup L] [Module ℂ L]
    {t₁ t₂ : Ternar L} (h : t₁ = t₂) (b : Module.Basis (Fin 2) ℂ L) :
    @twoDimCharMatrix L _ _ t₁ b = @twoDimCharMatrix L _ _ t₂ b := by
  subst h
  rfl

/-- Transports a `ComplexTernaryOmegaLieEquiv` between `TwoDimModel` algebras to the `Ternar`
instances induced by `twoDimModelOmegaLie`. -/
noncomputable def modelOmegaEquiv {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (e : ComplexTernaryOmegaLieEquiv (TwoDimModel ω a₁ b₁ c₁ d₁) (TwoDimModel ω a₂ b₂ c₂ d₂)) :
    @ComplexTernaryOmegaLieEquiv (TwoDimModel ω a₁ b₁ c₁ d₁) (TwoDimModel ω a₂ b₂ c₂ d₂)
      _ _ (twoDimModelOmegaLie hω a₁ b₁ c₁ d₁).toTernar
      _ _ (twoDimModelOmegaLie hω a₂ b₂ c₂ d₂).toTernar :=
  equivCastTernar (twoDimModelOmegaLie_toTernar hω a₁ b₁ c₁ d₁).symm
    (twoDimModelOmegaLie_toTernar hω a₂ b₂ c₂ d₂).symm e

/-- `twoDimCharMatrix` computed with `(twoDimModelOmegaLie hω a b₁ c d).toTernar` agrees with
`twoDimCharMatrix (twoDimBasis ω a b₁ c d)`. -/
lemma twoDimCharMatrix_model_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b₁ c d : ℂ) :
    @twoDimCharMatrix (TwoDimModel ω a b₁ c d) _ _
      (twoDimModelOmegaLie hω a b₁ c d).toTernar (twoDimBasis ω a b₁ c d) =
      twoDimCharMatrix (twoDimBasis ω a b₁ c d) :=
  twoDimCharMatrix_castTernar (twoDimModelOmegaLie_toTernar hω a b₁ c d) _

private lemma typeI_not_equiv_typeII (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeI ω) (TwoDimTypeII ω)) := by
  rintro ⟨e⟩
  have h := (@twoDimCharMatrix_eq_zero_iff_of_equiv ω (TwoDimTypeI ω) (TwoDimTypeII ω)
    _ _ (twoDimModelOmegaLie hω 0 0 0 0) _ _ (twoDimModelOmegaLie hω 0 1 1 0)
    (modelOmegaEquiv hω e) (twoDimBasis ω 0 0 0 0) (twoDimBasis ω 0 1 1 0)).mp
    (by rw [twoDimCharMatrix_model_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [twoDimCharMatrix_model_eq] at h
  have h10 := congrFun (congrFun h 1) 0
  simp at h10

private lemma typeI_not_equiv_typeIII (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeI ω) (TwoDimTypeIII ω)) := by
  rintro ⟨e⟩
  have h := (@twoDimCharMatrix_eq_zero_iff_of_equiv ω (TwoDimTypeI ω) (TwoDimTypeIII ω)
    _ _ (twoDimModelOmegaLie hω 0 0 0 0) _ _ (twoDimModelOmegaLie hω 0 1 0 0)
    (modelOmegaEquiv hω e) (twoDimBasis ω 0 0 0 0) (twoDimBasis ω 0 1 0 0)).mp
    (by rw [twoDimCharMatrix_model_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [twoDimCharMatrix_model_eq] at h
  have h10 := congrFun (congrFun h 1) 0
  simp at h10

private lemma typeI_not_equiv_typeIV (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeI ω) (TwoDimTypeIV ω)) := by
  rintro ⟨e⟩
  have h := (@twoDimCharMatrix_eq_zero_iff_of_equiv ω (TwoDimTypeI ω) (TwoDimTypeIV ω)
    _ _ (twoDimModelOmegaLie hω 0 0 0 0) _ _ (twoDimModelOmegaLie hω 1 0 0 (-1))
    (modelOmegaEquiv hω e) (twoDimBasis ω 0 0 0 0) (twoDimBasis ω 1 0 0 (-1))).mp
    (by rw [twoDimCharMatrix_model_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [twoDimCharMatrix_model_eq] at h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

private lemma typeII_not_equiv_typeIII (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeII ω) (TwoDimTypeIII ω)) := by
  rintro ⟨e⟩
  have h := (@twoDimCharMatrix_det_eq_zero_iff_of_equiv ω (TwoDimTypeII ω) (TwoDimTypeIII ω)
    _ _ (twoDimModelOmegaLie hω 0 1 1 0) _ _ (twoDimModelOmegaLie hω 0 1 0 0)
    (modelOmegaEquiv hω e) (twoDimBasis ω 0 1 1 0) (twoDimBasis ω 0 1 0 0)).mpr
    (by rw [twoDimCharMatrix_model_eq]; simp [Matrix.det_fin_two])
  rw [twoDimCharMatrix_model_eq] at h
  simp [Matrix.det_fin_two] at h

private lemma typeII_not_equiv_typeIV (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeII ω) (TwoDimTypeIV ω)) := by
  rintro ⟨e⟩
  have h := (@twoDimCharMatrix_trace_eq_zero_iff_of_equiv ω (TwoDimTypeII ω) (TwoDimTypeIV ω)
    _ _ (twoDimModelOmegaLie hω 0 1 1 0) _ _ (twoDimModelOmegaLie hω 1 0 0 (-1))
    (modelOmegaEquiv hω e) (twoDimBasis ω 0 1 1 0) (twoDimBasis ω 1 0 0 (-1))).mp
    (by rw [twoDimCharMatrix_model_eq]; simp [Matrix.trace_fin_two])
  rw [twoDimCharMatrix_model_eq] at h
  simp [Matrix.trace_fin_two] at h

private lemma typeIII_not_equiv_typeIV (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeIII ω) (TwoDimTypeIV ω)) := by
  rintro ⟨e⟩
  have h := (@twoDimCharMatrix_trace_eq_zero_iff_of_equiv ω (TwoDimTypeIII ω) (TwoDimTypeIV ω)
    _ _ (twoDimModelOmegaLie hω 0 1 0 0) _ _ (twoDimModelOmegaLie hω 1 0 0 (-1))
    (modelOmegaEquiv hω e) (twoDimBasis ω 0 1 0 0) (twoDimBasis ω 1 0 0 (-1))).mp
    (by rw [twoDimCharMatrix_model_eq]; simp [Matrix.trace_fin_two])
  rw [twoDimCharMatrix_model_eq] at h
  simp [Matrix.trace_fin_two] at h

/-- `TwoDimTypeI ω`, `TwoDimTypeII ω`, `TwoDimTypeIII ω`, and `TwoDimTypeIV ω` are pairwise
non-isomorphic as `ComplexTernaryOmegaLieAlgebra`s for any `hω : IsPrimitiveRoot ω 3`. -/
theorem twoDimTypesI_to_IV_pairwise_non_equiv {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeI ω) (TwoDimTypeII ω)) ∧
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeI ω) (TwoDimTypeIII ω)) ∧
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeI ω) (TwoDimTypeIV ω)) ∧
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeII ω) (TwoDimTypeIII ω)) ∧
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeII ω) (TwoDimTypeIV ω)) ∧
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeIII ω) (TwoDimTypeIV ω)) :=
  ⟨typeI_not_equiv_typeII ω hω, typeI_not_equiv_typeIII ω hω, typeI_not_equiv_typeIV ω hω,
    typeII_not_equiv_typeIII ω hω, typeII_not_equiv_typeIV ω hω, typeIII_not_equiv_typeIV ω hω⟩

end Papers.arxiv_2510_23433
