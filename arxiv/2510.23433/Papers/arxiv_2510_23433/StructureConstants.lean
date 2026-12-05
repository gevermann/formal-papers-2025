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

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2510_23433.Defs

/-!
# Structure Constants, `GA(1, 5)`-System, `GL(n)` Representation, and 2D Model Algebras

Formalization of the structure-constant theory of finite-dimensional ternary `ω`-Lie algebras
(`arXiv:2510.23433v1`, Section 2, lines 209-236) together with the canonical 2-dimensional model
carriers and basis-isomorphism constructors used in Section 5 (`arXiv:2510.23433v1`, lines
523-546), proved under standard Lean axioms on `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Structure constants `structureConstants b i j k m` (`C^m_{ijk}`) of a ternary bracket on a
  complex vector space `L` with respect to a `ℂ`-basis `b : Module.Basis ι ℂ L`, basis bracket
  expansion, cyclic `ω`- and `ω̄`-symmetry, and the `ℂ`-subspace `OmegaSymmTensor13 ω ι` of
  `ω`-symmetric `(1, 3)`-tensors inside `Tensor13 ι`.
- The `GA(1, 5)`-system of quadratic equations `IsGA15StructureTensor` (`ga15TensorFourSum`,
  `ga15TensorSum`), necessity for the structure constants of any `ComplexTernaryOmegaLieAlgebra`,
  and converse reconstruction `complexTernaryOmegaLieOfStructureTensor` recovering `C` as its
  structure constants.
- Change-of-basis tensor transformation law `tensor13ChangeBasis` under complex invertible
  matrices (`basisChangeComplex`, `structureConstants_basisChangeComplex`) and real invertible
  matrices on general `ℝ`-trilinear ternary `ω`-Lie algebras (`basisChangeReal`,
  `structureConstants_basisChangeReal`), contravariant multiplicativity, and the induced left
  `GL(ι, ℂ)` linear representation `glTensor13Rep` preserving `OmegaSymmTensor13 ω ι`
  (`glOmegaSymmTensor13Rep`) and `IsGA15StructureTensor`.
- Canonical 2-dimensional complex model space `TwoDimModel ω a b c d`, standard basis
  `twoDimBasis`, universal `ComplexTernaryOmegaLieAlgebra` structure `twoDimComplexTernaryOmegaLie`
  for arbitrary `(a, b, c, d) ∈ ℂ⁴`, model types `TwoDimTypeI..V`, and isomorphism constructors
  `equivTwoDimModelOfBasis`, `equivTwoDimTypeIOfAbelian`, `equivTwoDimTypeIIOfBasis`, and
  `equivTwoDimTypeIIOfNegBasis`.

## Main declarations

- `Papers.arxiv_2510_23433.Tensor13`, `Papers.arxiv_2510_23433.structureConstants`,
  `Papers.arxiv_2510_23433.br_basis_eq_sum_structureConstants`
- `Papers.arxiv_2510_23433.OmegaSymmTensor13`,
  `Papers.arxiv_2510_23433.structureConstants_omega_symm`,
  `Papers.arxiv_2510_23433.mem_omegaSymmTensor13_structureConstants`
- `Papers.arxiv_2510_23433.ga15TensorFourSum`, `Papers.arxiv_2510_23433.ga15TensorSum`,
  `Papers.arxiv_2510_23433.IsGA15StructureTensor`,
  `Papers.arxiv_2510_23433.isGA15StructureTensor_structureConstants`,
  `Papers.arxiv_2510_23433.complexTernaryOmegaLieOfStructureTensor`
- `Papers.arxiv_2510_23433.tensor13ChangeBasis`, `Papers.arxiv_2510_23433.basisChangeComplex`,
  `Papers.arxiv_2510_23433.structureConstants_basisChangeComplex`,
  `Papers.arxiv_2510_23433.basisChangeReal`,
  `Papers.arxiv_2510_23433.structureConstants_basisChangeReal`,
  `Papers.arxiv_2510_23433.glTensor13Rep`, `Papers.arxiv_2510_23433.glOmegaSymmTensor13Rep`
- `Papers.arxiv_2510_23433.TwoDimModel`, `Papers.arxiv_2510_23433.twoDimBasis`,
  `Papers.arxiv_2510_23433.twoDimComplexTernaryOmegaLie`,
  `Papers.arxiv_2510_23433.TwoDimTypeI`, `Papers.arxiv_2510_23433.TwoDimTypeII`,
  `Papers.arxiv_2510_23433.TwoDimTypeIII`, `Papers.arxiv_2510_23433.TwoDimTypeIV`,
  `Papers.arxiv_2510_23433.TwoDimTypeV`, `Papers.arxiv_2510_23433.equivTwoDimModelOfBasis`,
  `Papers.arxiv_2510_23433.equivTwoDimTypeIOfAbelian`,
  `Papers.arxiv_2510_23433.equivTwoDimTypeIIOfBasis`,
  `Papers.arxiv_2510_23433.equivTwoDimTypeIIOfNegBasis`

## Source correspondence

`preprint.tex` (`arXiv:2510.23433v1`):
- Section 2, lines 209-212: `Tensor13`, `structureConstants`, `br_basis_eq_sum_structureConstants`.
- Section 2, lines 213-219: `tensor13ChangeBasis`, `basisChangeComplex`,
  `structureConstants_basisChangeComplex`, `basisChangeReal`, `structureConstants_basisChangeReal`.
- Section 2, lines 220-235:
  `structureConstants_omega_symm`, `structureConstants_omega_conj_symm`, `OmegaSymmTensor13`,
  `ga15TensorFourSum`, `ga15TensorSum`, `IsGA15StructureTensor`,
  `isGA15StructureTensor_structureConstants`, `complexTernaryOmegaLieOfStructureTensor`,
  `structureConstants_complexTernaryOmegaLieOfStructureTensor`.
- Section 2, line 236: `tensor13ChangeBasis_mul`, `glTensor13Rep`,
  `glTensor13Rep_mem_omegaSymmTensor13`, `glOmegaSymmTensor13Rep`,
  `isGA15StructureTensor_glTensor13Rep`.
- Section 5, lines 523-546: `TwoDimModel`, `twoDimBasis`,
  `twoDimComplexTernaryOmegaLie`, `TwoDimTypeI`, `TwoDimTypeII`, `TwoDimTypeIII`, `TwoDimTypeIV`,
  `TwoDimTypeV`, `equivTwoDimModelOfBasis`, `equivTwoDimTypeIOfAbelian`,
  `equivTwoDimTypeIIOfBasis`, `equivTwoDimTypeIIOfNegBasis`.

## Formalization Notes

None in Section 2. See `README.md#formalization-notes` for Section 5 classification notes.
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Section 1A: Structure Constants and `ω`-Symmetric `(1, 3)`-Tensors -/

/-- Space of complex-valued `(1, 3)`-tensors on an index type `ι`, where `C i j k m` represents
the component `C^m_{ijk}` in `[e_i, e_j, e_k] = ∑_m C^m_{ijk} • e_m`. -/
abbrev Tensor13 (ι : Type*) : Type _ :=
  ι → ι → ι → ι → ℂ

/-- Structure constants `C^m_{ijk}` of a ternary bracket `Ternar.br` on `L` relative to a
`ℂ`-basis `b : Module.Basis ι ℂ L`. -/
noncomputable def structureConstants {ι L : Type*} [AddCommGroup L] [Module ℂ L] [Ternar L]
    (b : Module.Basis ι ℂ L) (i j k m : ι) : ℂ :=
  b.repr (Ternar.br (b i) (b j) (b k)) m

/-- Unapplied definitional form of `structureConstants`. -/
theorem structureConstants_def {ι L : Type*} [AddCommGroup L] [Module ℂ L] [Ternar L]
    (b : Module.Basis ι ℂ L) :
    structureConstants b = fun i j k m ↦ b.repr (Ternar.br (b i) (b j) (b k)) m := by rfl

@[simp] theorem structureConstants_apply {ι L : Type*} [AddCommGroup L] [Module ℂ L] [Ternar L]
    (b : Module.Basis ι ℂ L) (i j k m : ι) :
    structureConstants b i j k m = b.repr (Ternar.br (b i) (b j) (b k)) m := by rfl

/-- Expansion `[b_i, b_j, b_k] = ∑_m C^m_{ijk} • b_m` of the ternary bracket of basis vectors in
terms of its structure constants. -/
theorem br_basis_eq_sum_structureConstants {ι L : Type*} [Fintype ι] [AddCommGroup L]
    [Module ℂ L] [Ternar L] (b : Module.Basis ι ℂ L) (i j k : ι) :
    Ternar.br (b i) (b j) (b k) = ∑ m, structureConstants b i j k m • b m :=
  (b.sum_repr (Ternar.br (b i) (b j) (b k))).symm

/-- Uniqueness of structure constants from a basis expansion `[b_i, b_j, b_k] = ∑_m c_m • b_m`. -/
theorem structureConstants_eq_of_br_eq_sum {ι L : Type*} [Fintype ι] [AddCommGroup L]
    [Module ℂ L] [Ternar L] (b : Module.Basis ι ℂ L) (i j k : ι) (c : ι → ℂ)
    (h : Ternar.br (b i) (b j) (b k) = ∑ m, c m • b m) (m : ι) :
    structureConstants b i j k m = c m := by
  classical
  change b.coord m (Ternar.br (b i) (b j) (b k)) = c m
  rw [h, map_sum]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- Cyclic `ω`-symmetry `C^m_{ijk} = ω * C^m_{jki}` of the structure constants of a ternary
`ω`-Lie algebra. -/
theorem structureConstants_omega_symm {ω : ℂ} {ι L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryOmegaLieAlgebra ω L] (b : Module.Basis ι ℂ L) (i j k m : ι) :
    structureConstants b i j k m = ω * structureConstants b j k i m := by
  rw [structureConstants_apply, TernaryOmegaLieAlgebra.br_omega_symm (ω := ω), map_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, structureConstants_apply]

/-- Conjugate cyclic `ω̄`-symmetry `C^m_{ijk} = star ω * C^m_{kij}` of the structure constants of
a ternary `ω`-Lie algebra. -/
theorem structureConstants_omega_conj_symm {ω : ℂ} {ι L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryOmegaLieAlgebra ω L] (b : Module.Basis ι ℂ L) (i j k m : ι) :
    structureConstants b i j k m = star ω * structureConstants b k i j m := by
  rw [structureConstants_apply, TernaryOmegaLieAlgebra.br_omega_conj_symm (ω := ω), map_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, structureConstants_apply]

/-- Cyclic sum vanishing `C^m_{ijk} + C^m_{jki} + C^m_{kij} = 0` of structure constants. -/
theorem structureConstants_cyclic_sum_eq_zero {ω : ℂ} {ι L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryOmegaLieAlgebra ω L] (b : Module.Basis ι ℂ L) (i j k m : ι) :
    structureConstants b i j k m + structureConstants b j k i m +
      structureConstants b k i j m = 0 := by
  simp only [structureConstants_apply]
  have h := congrArg (fun x ↦ b.repr x m) (br_cyclic_sum_eq_zero (ω := ω) (b i) (b j) (b k))
  simpa [add_assoc] using h

/-- Diagonal vanishing `C^m_{iii} = 0` of structure constants when all three lower indices
coincide. -/
theorem structureConstants_self_self_eq_zero {ω : ℂ} {ι L : Type*} [AddCommGroup L]
    [Module ℂ L] [TernaryOmegaLieAlgebra ω L] (b : Module.Basis ι ℂ L) (i m : ι) :
    structureConstants b i i i m = 0 := by
  rw [structureConstants_apply, br_self_self_eq_zero (ω := ω), map_zero, Finsupp.coe_zero,
    Pi.zero_apply]

/-- The `ℂ`-subspace `𝓣^{1,3}_ω` of `ω`-symmetric `(1, 3)`-tensors satisfying
`C^m_{ijk} = ω * C^m_{jki}` for all `i, j, k, m : ι`. -/
def OmegaSymmTensor13 (ω : ℂ) (ι : Type*) : Submodule ℂ (Tensor13 ι) where
  carrier := {C : Tensor13 ι | ∀ i j k m : ι, C i j k m = ω * C j k i m}
  zero_mem' i j k m := by simp
  add_mem' {C₁ C₂} h₁ h₂ i j k m := by
    change C₁ i j k m + C₂ i j k m = ω * (C₁ j k i m + C₂ j k i m)
    rw [h₁ i j k m, h₂ i j k m, mul_add]
  smul_mem' c {C} hC i j k m := by
    change c * C i j k m = ω * (c * C j k i m)
    rw [hC i j k m, mul_left_comm]

@[simp] theorem mem_omegaSymmTensor13_iff {ω : ℂ} {ι : Type*} {C : Tensor13 ι} :
    C ∈ OmegaSymmTensor13 ω ι ↔ ∀ i j k m : ι, C i j k m = ω * C j k i m :=
  Iff.rfl

/-- Any tensor in `OmegaSymmTensor13 ω ι` for a primitive cube root of unity `ω` also satisfies
`C^m_{ijk} = star ω * C^m_{kij}`. -/
theorem omegaSymmTensor13_conj_symm {ω : ℂ} {ι : Type*} (hω : IsPrimitiveRoot ω 3)
    {C : Tensor13 ι} (hC : C ∈ OmegaSymmTensor13 ω ι) (i j k m : ι) :
    C i j k m = star ω * C k i j m := by
  rw [mem_omegaSymmTensor13_iff.mp hC i j k m, mem_omegaSymmTensor13_iff.mp hC j k i m,
    ← mul_assoc, ← pow_two, ← star_cubeRoot_eq_sq hω]

/-- The structure constants of any ternary `ω`-Lie algebra belong to `OmegaSymmTensor13 ω ι`. -/
theorem mem_omegaSymmTensor13_structureConstants {ω : ℂ} {ι L : Type*} [AddCommGroup L]
    [Module ℂ L] [TernaryOmegaLieAlgebra ω L] (b : Module.Basis ι ℂ L) :
    structureConstants b ∈ OmegaSymmTensor13 ω ι :=
  fun i j k m ↦ structureConstants_omega_symm b i j k m

/-! ### Section 1B: The `GA(1, 5)`-System of Equations and Converse Reconstruction -/

/-- Four-term inner contraction sum for `(1, 3)`-tensors corresponding to a single `τ`-orbit in
the `GA(1, 5)`-system of equations. -/
def ga15TensorFourSum {ι : Type*} [Fintype ι] (C : Tensor13 ι) (i k l r s p : ι) : ℂ :=
  ∑ m, (C i k l m * C m r s p + C i r k m * C m s l p +
    C i s r m * C m l k p + C i l s m * C m k r p)

/-- Unapplied definitional form of `ga15TensorFourSum`. -/
theorem ga15TensorFourSum_def {ι : Type*} [Fintype ι] (C : Tensor13 ι) :
    ga15TensorFourSum C = fun i k l r s p ↦
      ∑ m, (C i k l m * C m r s p + C i r k m * C m s l p +
        C i s r m * C m l k p + C i l s m * C m k r p) := by rfl

@[simp] theorem ga15TensorFourSum_apply {ι : Type*} [Fintype ι] (C : Tensor13 ι)
    (i k l r s p : ι) :
    ga15TensorFourSum C i k l r s p =
      ∑ m, (C i k l m * C m r s p + C i r k m * C m s l p +
        C i s r m * C m l k p + C i l s m * C m k r p) := by rfl

/-- Full 20-term cyclic `GA(1, 5)` quadratic tensor sum over the five cyclic permutations of
`(i, k, l, r, s)`. -/
def ga15TensorSum {ι : Type*} [Fintype ι] (C : Tensor13 ι) (i k l r s p : ι) : ℂ :=
  ga15TensorFourSum C i k l r s p + ga15TensorFourSum C k l r s i p +
    ga15TensorFourSum C l r s i k p + ga15TensorFourSum C r s i k l p +
    ga15TensorFourSum C s i k l r p

/-- Unapplied definitional form of `ga15TensorSum`. -/
theorem ga15TensorSum_def {ι : Type*} [Fintype ι] (C : Tensor13 ι) :
    ga15TensorSum C = fun i k l r s p ↦
      ga15TensorFourSum C i k l r s p + ga15TensorFourSum C k l r s i p +
        ga15TensorFourSum C l r s i k p + ga15TensorFourSum C r s i k l p +
        ga15TensorFourSum C s i k l r p := by rfl

@[simp] theorem ga15TensorSum_apply {ι : Type*} [Fintype ι] (C : Tensor13 ι) (i k l r s p : ι) :
    ga15TensorSum C i k l r s p =
      ga15TensorFourSum C i k l r s p + ga15TensorFourSum C k l r s i p +
        ga15TensorFourSum C l r s i k p + ga15TensorFourSum C r s i k l p +
        ga15TensorFourSum C s i k l r p := by rfl

/-- Predicate that a `(1, 3)`-tensor `C` satisfies the `GA(1, 5)`-system of quadratic equations
`ga15TensorSum C i k l r s p = 0` for all `i, k, l, r, s, p : ι`. -/
def IsGA15StructureTensor {ι : Type*} [Fintype ι] (C : Tensor13 ι) : Prop :=
  ∀ i k l r s p : ι, ga15TensorSum C i k l r s p = 0

@[simp] theorem isGA15StructureTensor_iff {ι : Type*} [Fintype ι] (C : Tensor13 ι) :
    IsGA15StructureTensor C ↔ ∀ i k l r s p : ι, ga15TensorSum C i k l r s p = 0 :=
  Iff.rfl

private theorem ga15Sum_rotate {L : Type*} [AddCommGroup L] (f : L → L → L → L)
    (u v w x y : L) :
    ga15Sum f u v w x y = ga15Sum f v w x y u := by
  simp only [ga15Sum_apply]
  abel

private def ga15SumFirstLinear {L : Type*} [AddCommGroup L] [Module ℂ L]
    (T : L →ₗ[ℂ] L →ₗ[ℂ] L →ₗ[ℂ] L) (v w x y : L) : L →ₗ[ℂ] L where
  toFun u := ga15Sum (fun a b c ↦ T a b c) u v w x y
  map_add' u₁ u₂ := by
    simp only [ga15Sum_apply, ga15FourSum_apply, map_add, LinearMap.add_apply]
    abel
  map_smul' c u := by
    simp only [ga15Sum_apply, ga15FourSum_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_add]

private theorem ga15Sum_eq_zero_of_basis {ι L : Type*} [AddCommGroup L] [Module ℂ L]
    (b : Module.Basis ι ℂ L) (T : L →ₗ[ℂ] L →ₗ[ℂ] L →ₗ[ℂ] L)
    (h : ∀ i k l r s : ι, ga15Sum (fun a b c ↦ T a b c) (b i) (b k) (b l) (b r) (b s) = 0)
    (u v w x y : L) :
    ga15Sum (fun a b c ↦ T a b c) u v w x y = 0 := by
  have step : ∀ {v' w' x' y' : L},
      (∀ i : ι, ga15Sum (fun a b c ↦ T a b c) (b i) v' w' x' y' = 0) →
      ∀ u' : L, ga15Sum (fun a b c ↦ T a b c) u' v' w' x' y' = 0 := by
    intro v' w' x' y' hi
    have hlin : ga15SumFirstLinear T v' w' x' y' = 0 := b.ext fun i ↦ hi i
    intro u'
    exact LinearMap.congr_fun hlin u'
  have h1 : ∀ u' k l r s, ga15Sum (fun a b c ↦ T a b c) u' (b k) (b l) (b r) (b s) = 0 :=
    fun u' k l r s ↦ step (fun i ↦ h i k l r s) u'
  have h2 : ∀ u' v' l r s, ga15Sum (fun a b c ↦ T a b c) u' v' (b l) (b r) (b s) = 0 := by
    intro u' v' l r s
    rw [ga15Sum_rotate]
    exact step (fun k ↦ by rw [← ga15Sum_rotate]; exact h1 u' k l r s) v'
  have h3 : ∀ u' v' w' r s, ga15Sum (fun a b c ↦ T a b c) u' v' w' (b r) (b s) = 0 := by
    intro u' v' w' r s
    rw [ga15Sum_rotate, ga15Sum_rotate]
    exact step (fun l ↦ by rw [← ga15Sum_rotate, ← ga15Sum_rotate]; exact h2 u' v' l r s) w'
  have h4 : ∀ u' v' w' x' s, ga15Sum (fun a b c ↦ T a b c) u' v' w' x' (b s) = 0 := by
    intro u' v' w' x' s
    rw [ga15Sum_rotate, ga15Sum_rotate, ga15Sum_rotate]
    exact step (fun r ↦ by
      rw [← ga15Sum_rotate, ← ga15Sum_rotate, ← ga15Sum_rotate]
      exact h3 u' v' w' r s) x'
  rw [ga15Sum_rotate, ga15Sum_rotate, ga15Sum_rotate, ga15Sum_rotate]
  exact step (fun s ↦ by
    rw [← ga15Sum_rotate, ← ga15Sum_rotate, ← ga15Sum_rotate, ← ga15Sum_rotate]
    exact h4 u v w x s) y

private def trilinearOfComplexTernaryAlgebra {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryAlgebra L] : L →ₗ[ℂ] L →ₗ[ℂ] L →ₗ[ℂ] L where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ Ternar.br u v w
          map_add' := ComplexTernaryAlgebra.mul_add_right u v
          map_smul' := fun c w ↦ ComplexTernaryAlgebra.mul_smul_right c u v w }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ ComplexTernaryAlgebra.mul_add_mid u v₁ v₂ w
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ ComplexTernaryAlgebra.mul_smul_mid c u v w }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦
    ComplexTernaryAlgebra.mul_add_left u₁ u₂ v w
  map_smul' c u := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦
    ComplexTernaryAlgebra.mul_smul_left c u v w

@[instance_reducible]
private noncomputable def toComplexTernaryAlgebraOfOmegaLie {ω : ℂ} {L : Type*} [AddCommGroup L]
    [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L] : ComplexTernaryAlgebra L where
  mul_add_left := TernaryOmegaLieAlgebra.br_add_left (ω := ω)
  mul_add_mid := TernaryOmegaLieAlgebra.br_add_mid (ω := ω)
  mul_add_right := TernaryOmegaLieAlgebra.br_add_right (ω := ω)
  mul_smul_left := ComplexTernaryOmegaLieAlgebra.br_smul_left (ω := ω)
  mul_smul_mid := ComplexTernaryOmegaLieAlgebra.br_smul_mid (ω := ω)
  mul_smul_right := ComplexTernaryOmegaLieAlgebra.br_smul_right (ω := ω)

private theorem repr_double_br_trilinear {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryAlgebra L] (b : Module.Basis ι ℂ L) (i k l r s p : ι) :
    b.repr (Ternar.br (Ternar.br (b i) (b k) (b l)) (b r) (b s)) p =
      ∑ m, structureConstants b i k l m * structureConstants b m r s p := by
  let T := trilinearOfComplexTernaryAlgebra (L := L)
  change b.coord p (T (Ternar.br (b i) (b k) (b l)) (b r) (b s)) = _
  rw [br_basis_eq_sum_structureConstants b i k l, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [T, trilinearOfComplexTernaryAlgebra, Module.Basis.coord_apply, structureConstants_apply]

private theorem repr_ga15FourSum_trilinear {ι L : Type*} [Fintype ι] [AddCommGroup L]
    [Module ℂ L] [ComplexTernaryAlgebra L] (b : Module.Basis ι ℂ L) (i k l r s p : ι) :
    b.repr (ga15FourSum Ternar.br (b i) (b k) (b l) (b r) (b s)) p =
      ga15TensorFourSum (structureConstants b) i k l r s p := by
  simp only [ga15FourSum_apply, map_add, Finsupp.coe_add, Pi.add_apply,
    repr_double_br_trilinear, ga15TensorFourSum_apply, Finset.sum_add_distrib]

private theorem repr_ga15Sum_trilinear {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryAlgebra L] (b : Module.Basis ι ℂ L) (i k l r s p : ι) :
    b.repr (ga15Sum Ternar.br (b i) (b k) (b l) (b r) (b s)) p =
      ga15TensorSum (structureConstants b) i k l r s p := by
  simp only [ga15Sum_apply, map_add, Finsupp.coe_add, Pi.add_apply,
    repr_ga15FourSum_trilinear, ga15TensorSum_apply]

/-- Coordinate representation of `ga15FourSum` on basis vectors of a
`ComplexTernaryOmegaLieAlgebra` via `ga15TensorFourSum`. -/
theorem repr_ga15FourSum_basis {ω : ℂ} {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis ι ℂ L) (i k l r s p : ι) :
    b.repr (ga15FourSum Ternar.br (b i) (b k) (b l) (b r) (b s)) p =
      ga15TensorFourSum (structureConstants b) i k l r s p := by
  let _ : ComplexTernaryAlgebra L := toComplexTernaryAlgebraOfOmegaLie (ω := ω)
  exact repr_ga15FourSum_trilinear b i k l r s p

/-- Coordinate representation of `ga15Sum` on basis vectors of a `ComplexTernaryOmegaLieAlgebra`
via `ga15TensorSum`. -/
theorem repr_ga15Sum_basis {ω : ℂ} {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis ι ℂ L) (i k l r s p : ι) :
    b.repr (ga15Sum Ternar.br (b i) (b k) (b l) (b r) (b s)) p =
      ga15TensorSum (structureConstants b) i k l r s p := by
  let _ : ComplexTernaryAlgebra L := toComplexTernaryAlgebraOfOmegaLie (ω := ω)
  exact repr_ga15Sum_trilinear b i k l r s p

/-- The structure constants of any `ComplexTernaryOmegaLieAlgebra` satisfy the `GA(1, 5)`-system
of equations. -/
theorem isGA15StructureTensor_structureConstants {ω : ℂ} {ι L : Type*} [Fintype ι]
    [AddCommGroup L] [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L]
    (b : Module.Basis ι ℂ L) :
    IsGA15StructureTensor (structureConstants b) := by
  intro i k l r s p
  rw [← repr_ga15Sum_basis (ω := ω), TernaryOmegaLieAlgebra.ga15_identity (ω := ω), map_zero,
    Finsupp.coe_zero, Pi.zero_apply]

/-- `ℂ`-trilinear ternary operation on `L` reconstructed from a basis `b : Module.Basis ι ℂ L` and
a `(1, 3)`-tensor `C : Tensor13 ι`. -/
noncomputable def bracketOfStructureTensor {ι L : Type*} [Fintype ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (C : Tensor13 ι) (u v w : L) : L :=
  ∑ m, (∑ i, ∑ j, ∑ k, b.repr u i * b.repr v j * b.repr w k * C i j k m) • b m

/-- Unapplied definitional form of `bracketOfStructureTensor`. -/
theorem bracketOfStructureTensor_def {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℂ L]
    (b : Module.Basis ι ℂ L) (C : Tensor13 ι) :
    bracketOfStructureTensor b C = fun u v w ↦
      ∑ m, (∑ i, ∑ j, ∑ k, b.repr u i * b.repr v j * b.repr w k * C i j k m) • b m := by rfl

/-- Coordinates of `bracketOfStructureTensor b C u v w` with respect to `b`. -/
@[simp] theorem repr_bracketOfStructureTensor {ι L : Type*} [Fintype ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (C : Tensor13 ι) (u v w : L) (p : ι) :
    b.repr (bracketOfStructureTensor b C u v w) p =
      ∑ i, ∑ j, ∑ k, b.repr u i * b.repr v j * b.repr w k * C i j k p := by
  classical
  change b.coord p (bracketOfStructureTensor b C u v w) = _
  rw [bracketOfStructureTensor, map_sum]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

@[instance_reducible]
private noncomputable def complexTernaryAlgebraOfStructureTensor {ι L : Type*} [Fintype ι]
    [AddCommGroup L] [Module ℂ L] (b : Module.Basis ι ℂ L) (C : Tensor13 ι) :
    ComplexTernaryAlgebra L where
  br := bracketOfStructureTensor b C
  mul_add_left u₁ u₂ v w := b.repr.injective <| Finsupp.ext fun p ↦ by
    simp only [repr_bracketOfStructureTensor, map_add, Finsupp.coe_add, Pi.add_apply]
    simp_rw [add_mul, Finset.sum_add_distrib]
  mul_add_mid u v₁ v₂ w := b.repr.injective <| Finsupp.ext fun p ↦ by
    simp only [repr_bracketOfStructureTensor, map_add, Finsupp.coe_add, Pi.add_apply]
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  mul_add_right u v w₁ w₂ := b.repr.injective <| Finsupp.ext fun p ↦ by
    simp only [repr_bracketOfStructureTensor, map_add, Finsupp.coe_add, Pi.add_apply]
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  mul_smul_left c u v w := b.repr.injective <| Finsupp.ext fun p ↦ by
    simp only [repr_bracketOfStructureTensor, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  mul_smul_mid c u v w := b.repr.injective <| Finsupp.ext fun p ↦ by
    simp only [repr_bracketOfStructureTensor, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  mul_smul_right c u v w := b.repr.injective <| Finsupp.ext fun p ↦ by
    simp only [repr_bracketOfStructureTensor, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring

private theorem structureConstants_of_structureTensor {ι L : Type*} [Fintype ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (C : Tensor13 ι) :
    @structureConstants ι L _ _
      (complexTernaryAlgebraOfStructureTensor b C).toTernar b = C := by
  classical
  ext i j k m
  change b.repr (bracketOfStructureTensor b C (b i) (b j) (b k)) m = C i j k m
  rw [repr_bracketOfStructureTensor]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

/-- Converse reconstruction: any tensor `C ∈ OmegaSymmTensor13 ω ι` satisfying
`IsGA15StructureTensor C` defines a `ComplexTernaryOmegaLieAlgebra ω L` relative to a finite
basis `b : Module.Basis ι ℂ L`. -/
@[instance_reducible]
noncomputable def complexTernaryOmegaLieOfStructureTensor {ι L : Type*} [Fintype ι]
    [AddCommGroup L] [Module ℂ L] {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (b : Module.Basis ι ℂ L)
    (C : Tensor13 ι) (hCω : C ∈ OmegaSymmTensor13 ω ι) (hCga : IsGA15StructureTensor C) :
    ComplexTernaryOmegaLieAlgebra ω L :=
  let instA : ComplexTernaryAlgebra L := complexTernaryAlgebraOfStructureTensor b C
  have hsymm : ∀ u v w : L,
      bracketOfStructureTensor b C u v w = ω • bracketOfStructureTensor b C v w u :=
    fun u v w ↦ b.repr.injective <| Finsupp.ext fun p ↦ by
      simp only [repr_bracketOfStructureTensor, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext i; arg 2; ext j; arg 2; ext k
        rw [mem_omegaSymmTensor13_iff.mp hCω i j k p]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  { br := bracketOfStructureTensor b C
    isPrimitiveRoot_omega := hω
    br_add_left := instA.mul_add_left
    br_add_mid := instA.mul_add_mid
    br_add_right := instA.mul_add_right
    br_real_smul_left := fun r ↦ instA.mul_smul_left (r : ℂ)
    br_real_smul_mid := fun r ↦ instA.mul_smul_mid (r : ℂ)
    br_real_smul_right := fun r ↦ instA.mul_smul_right (r : ℂ)
    br_omega_symm := hsymm
    br_omega_conj_symm := fun u v w ↦ by
      rw [hsymm u v w, hsymm v w u, smul_smul, ← pow_two, ← star_cubeRoot_eq_sq hω]
    ga15_identity := fun u v w x y ↦ by
      let T := @trilinearOfComplexTernaryAlgebra L _ _ instA
      refine ga15Sum_eq_zero_of_basis b T (fun i k l r s ↦ ?_) u v w x y
      apply b.repr.injective
      ext p
      have hrepr := @repr_ga15Sum_trilinear ι L _ _ _ instA b i k l r s p
      change b.repr (ga15Sum (bracketOfStructureTensor b C) (b i) (b k) (b l) (b r) (b s)) p =
        b.repr (0 : L) p
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      calc
        b.repr (ga15Sum (bracketOfStructureTensor b C) (b i) (b k) (b l) (b r) (b s)) p
          = ga15TensorSum (@structureConstants ι L _ _ instA.toTernar b) i k l r s p := hrepr
        _ = ga15TensorSum C i k l r s p := by rw [structureConstants_of_structureTensor b C]
        _ = 0 := hCga i k l r s p
    br_smul_left := instA.mul_smul_left
    br_smul_mid := instA.mul_smul_mid
    br_smul_right := instA.mul_smul_right }

/-- The structure constants of `complexTernaryOmegaLieOfStructureTensor hω b C hCω hCga` with
respect to `b` recover `C`. -/
theorem structureConstants_complexTernaryOmegaLieOfStructureTensor {ι L : Type*} [Fintype ι]
    [AddCommGroup L] [Module ℂ L] {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (b : Module.Basis ι ℂ L)
    (C : Tensor13 ι) (hCω : C ∈ OmegaSymmTensor13 ω ι) (hCga : IsGA15StructureTensor C) :
    @structureConstants ι L _ _
      (complexTernaryOmegaLieOfStructureTensor hω b C hCω hCga).toTernar b = C :=
  structureConstants_of_structureTensor b C

/-! ### Section 1C: Basis Transformation Law and `GL(ι, ℂ)` Representation -/

/-- Change-of-basis transformation `(1, 3)`-tensor law
`C̃^m_{ijk} = ∑_{p,r,s,q} A^p_i A^r_j A^s_k (A⁻¹)^m_q C^q_{prs}` under `A ∈ GL(ι, ℂ)`. -/
def tensor13ChangeBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℂ) (C : Tensor13 ι) : Tensor13 ι :=
  fun i j k m ↦
    ∑ p, ∑ r, ∑ s, ∑ q,
      (A : Matrix ι ι ℂ) p i * (A : Matrix ι ι ℂ) r j * (A : Matrix ι ι ℂ) s k *
        ((A⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) m q * C p r s q

/-- Unapplied definitional form of `tensor13ChangeBasis`. -/
theorem tensor13ChangeBasis_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℂ) (C : Tensor13 ι) :
    tensor13ChangeBasis A C = fun i j k m ↦
      ∑ p, ∑ r, ∑ s, ∑ q,
        (A : Matrix ι ι ℂ) p i * (A : Matrix ι ι ℂ) r j * (A : Matrix ι ι ℂ) s k *
          ((A⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) m q * C p r s q := by rfl

@[simp] theorem tensor13ChangeBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℂ) (C : Tensor13 ι) (i j k m : ι) :
    tensor13ChangeBasis A C i j k m =
      ∑ p, ∑ r, ∑ s, ∑ q,
        (A : Matrix ι ι ℂ) p i * (A : Matrix ι ι ℂ) r j * (A : Matrix ι ι ℂ) s k *
          ((A⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) m q * C p r s q := by rfl

private noncomputable def basisChangeEquiv {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup L] [Module ℂ L] (b : Module.Basis ι ℂ L)
    (A : Matrix.GeneralLinearGroup ι ℂ) : L ≃ₗ[ℂ] L :=
  LinearEquiv.ofLinearMap (Matrix.toLin b b (A : Matrix ι ι ℂ))
    (Matrix.toLin b b ((A⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ))
    (by rw [← Matrix.toLin_mul b b b, Units.mul_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul b b b, Units.inv_mul, Matrix.toLin_one])

/-- Complex transformed basis `b̃_i = ∑_j A^j_i • b_j` induced by `A ∈ GL(ι, ℂ)`. -/
noncomputable def basisChangeComplex {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (A : Matrix.GeneralLinearGroup ι ℂ) :
    Module.Basis ι ℂ L :=
  b.map (basisChangeEquiv b A)

/-- Explicit expansion `basisChangeComplex b A i = ∑_j A^j_i • b_j` of the transformed basis. -/
theorem basisChangeComplex_apply {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (A : Matrix.GeneralLinearGroup ι ℂ) (i : ι) :
    basisChangeComplex b A i = ∑ j, (A : Matrix ι ι ℂ) j i • b j := by
  rw [basisChangeComplex, Module.Basis.map_apply, basisChangeEquiv, LinearEquiv.coe_ofLinearMap,
    Matrix.toLin_self]

/-- Coordinates of original basis vectors `b q` in the transformed basis `basisChangeComplex b A`
are given by the inverse matrix `(A⁻¹)^m_q`. -/
theorem basisChangeComplex_repr_basis {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (A : Matrix.GeneralLinearGroup ι ℂ) (q m : ι) :
    (basisChangeComplex b A).repr (b q) m =
      ((A⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) m q := by
  change b.coord m ((basisChangeEquiv b A).symm (b q)) = _
  rw [basisChangeEquiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    Matrix.toLin_self, map_sum]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private theorem structureConstants_basisChangeComplex_trilinear {ι L : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommGroup L] [Module ℂ L] [ComplexTernaryAlgebra L]
    (b : Module.Basis ι ℂ L) (A : Matrix.GeneralLinearGroup ι ℂ) :
    structureConstants (basisChangeComplex b A) =
      tensor13ChangeBasis A (structureConstants b) := by
  let T := trilinearOfComplexTernaryAlgebra (L := L)
  let b' := basisChangeComplex b A
  ext i j k m
  rw [structureConstants_apply, tensor13ChangeBasis_apply]
  change b'.coord m (T (b' i) (b' j) (b' k)) = _
  rw [basisChangeComplex_apply b A i, map_sum]
  simp_rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    basisChangeComplex_apply b A j, map_sum, LinearMap.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
    basisChangeComplex_apply b A k, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul]
  change (A : Matrix ι ι ℂ) p i * ((A : Matrix ι ι ℂ) r j * ((A : Matrix ι ι ℂ) s k *
    b'.coord m (Ternar.br (b p) (b r) (b s)))) = _
  rw [br_basis_eq_sum_structureConstants b p r s, map_sum]
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, b', basisChangeComplex_repr_basis,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Tensor transformation law for the structure constants of a `ComplexTernaryOmegaLieAlgebra`
under a complex change of basis `A ∈ GL(ι, ℂ)`. -/
theorem structureConstants_basisChangeComplex {ω : ℂ} {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup L] [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L]
    (b : Module.Basis ι ℂ L) (A : Matrix.GeneralLinearGroup ι ℂ) :
    structureConstants (basisChangeComplex b A) =
      tensor13ChangeBasis A (structureConstants b) := by
  let _ : ComplexTernaryAlgebra L := toComplexTernaryAlgebraOfOmegaLie (ω := ω)
  exact structureConstants_basisChangeComplex_trilinear b A

/-- Real transformed basis `b̃_i = ∑_j (A^j_i : ℂ) • b_j` of a complex vector space `L` induced by
a real invertible matrix `A ∈ GL(ι, ℝ)`. -/
noncomputable def basisChangeReal {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (A : Matrix.GeneralLinearGroup ι ℝ) :
    Module.Basis ι ℂ L :=
  basisChangeComplex b (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) A)

/-- Explicit expansion `basisChangeReal b A i = ∑_j (A^j_i : ℂ) • b_j` of a real basis change. -/
theorem basisChangeReal_apply {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (A : Matrix.GeneralLinearGroup ι ℝ) (i : ι) :
    basisChangeReal b A i = ∑ j, ((A : Matrix ι ι ℝ) j i : ℂ) • b j := by
  rw [basisChangeReal, basisChangeComplex_apply]
  rfl

/-- Inverse coordinate formula for `basisChangeReal b A`. -/
theorem basisChangeReal_repr_basis {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (A : Matrix.GeneralLinearGroup ι ℝ) (q m : ι) :
    (basisChangeReal b A).repr (b q) m =
      (((A⁻¹ : Matrix.GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ) m q : ℂ) := by
  rw [basisChangeReal, basisChangeComplex_repr_basis, ← map_inv]
  rfl

private theorem br_sum_left_real {ω : ℂ} {α L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryOmegaLieAlgebra ω L] (s : Finset α) (f : α → L) (v w : L) :
    Ternar.br (∑ a ∈ s, f a) v w = ∑ a ∈ s, Ternar.br (f a) v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_left (ω := ω)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, TernaryOmegaLieAlgebra.br_add_left (ω := ω), ih,
      Finset.sum_insert ha]

private theorem br_sum_mid_real {ω : ℂ} {α L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryOmegaLieAlgebra ω L] (u : L) (s : Finset α) (f : α → L) (w : L) :
    Ternar.br u (∑ a ∈ s, f a) w = ∑ a ∈ s, Ternar.br u (f a) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_mid (ω := ω)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, TernaryOmegaLieAlgebra.br_add_mid (ω := ω), ih,
      Finset.sum_insert ha]

private theorem br_sum_right_real {ω : ℂ} {α L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryOmegaLieAlgebra ω L] (u v : L) (s : Finset α) (f : α → L) :
    Ternar.br u v (∑ a ∈ s, f a) = ∑ a ∈ s, Ternar.br u v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_right (ω := ω)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, TernaryOmegaLieAlgebra.br_add_right (ω := ω), ih,
      Finset.sum_insert ha]

/-- Real basis transformation law for the structure constants of any (possibly only `ℝ`-trilinear)
`TernaryOmegaLieAlgebra ω L` under `A ∈ GL(ι, ℝ)`. -/
theorem structureConstants_basisChangeReal {ω : ℂ} {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup L] [Module ℂ L] [TernaryOmegaLieAlgebra ω L]
    (b : Module.Basis ι ℂ L) (A : Matrix.GeneralLinearGroup ι ℝ) :
    structureConstants (basisChangeReal b A) =
      tensor13ChangeBasis (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) A)
        (structureConstants b) := by
  let b' := basisChangeReal b A
  ext i j k m
  change b'.coord m (Ternar.br (b' i) (b' j) (b' k)) = _
  rw [tensor13ChangeBasis_apply, basisChangeReal_apply b A i, br_sum_left_real (ω := ω), map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [TernaryOmegaLieAlgebra.br_real_smul_left (ω := ω), map_smul, smul_eq_mul,
    basisChangeReal_apply b A j, br_sum_mid_real (ω := ω), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [TernaryOmegaLieAlgebra.br_real_smul_mid (ω := ω), map_smul, smul_eq_mul,
    basisChangeReal_apply b A k, br_sum_right_real (ω := ω), map_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [TernaryOmegaLieAlgebra.br_real_smul_right (ω := ω), map_smul, smul_eq_mul]
  change ((A : Matrix ι ι ℝ) p i : ℂ) * (((A : Matrix ι ι ℝ) r j : ℂ) *
    (((A : Matrix ι ι ℝ) s k : ℂ) * b'.coord m (Ternar.br (b p) (b r) (b s)))) = _
  rw [br_basis_eq_sum_structureConstants b p r s, map_sum]
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, b', basisChangeReal_repr_basis,
    Finset.mul_sum, ← map_inv]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  change ((A : Matrix ι ι ℝ) p i : ℂ) * (((A : Matrix ι ι ℝ) r j : ℂ) *
    (((A : Matrix ι ι ℝ) s k : ℂ) *
      (structureConstants b p r s q *
        (((A⁻¹ : Matrix.GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ) m q : ℂ)))) =
    ((A : Matrix ι ι ℝ) p i : ℂ) * ((A : Matrix ι ι ℝ) r j : ℂ) *
      ((A : Matrix ι ι ℝ) s k : ℂ) *
      (((A⁻¹ : Matrix.GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ) m q : ℂ) *
      structureConstants b p r s q
  ring

private theorem basisChangeComplex_one {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) :
    basisChangeComplex b 1 = b := by
  ext i
  rw [basisChangeComplex_apply]
  simp [Matrix.one_apply]

private theorem basisChangeComplex_mul {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L]
    [Module ℂ L] (b : Module.Basis ι ℂ L) (A B : Matrix.GeneralLinearGroup ι ℂ) :
    basisChangeComplex b (A * B) = basisChangeComplex (basisChangeComplex b A) B := by
  ext i
  simp only [basisChangeComplex_apply, Units.val_mul, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_comm]

/-- Identity action `tensor13ChangeBasis 1 C = C` of the identity matrix. -/
@[simp] theorem tensor13ChangeBasis_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Tensor13 ι) :
    tensor13ChangeBasis 1 C = C := by
  let b₀ : Module.Basis ι ℂ (ι → ℂ) := Pi.basisFun ℂ ι
  let instA : ComplexTernaryAlgebra (ι → ℂ) := complexTernaryAlgebraOfStructureTensor b₀ C
  calc
    tensor13ChangeBasis 1 C
      = tensor13ChangeBasis 1 (@structureConstants ι (ι → ℂ) _ _ instA.toTernar b₀) := by
        rw [structureConstants_of_structureTensor b₀ C]
    _ = @structureConstants ι (ι → ℂ) _ _ instA.toTernar (basisChangeComplex b₀ 1) :=
        (@structureConstants_basisChangeComplex_trilinear ι (ι → ℂ) _ _ _ _ instA b₀ 1).symm
    _ = C := by rw [basisChangeComplex_one, structureConstants_of_structureTensor b₀ C]

/-- Contravariant composition `tensor13ChangeBasis (A * B) C =
tensor13ChangeBasis B (tensor13ChangeBasis A C)` of change-of-basis tensor transformations. -/
theorem tensor13ChangeBasis_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix.GeneralLinearGroup ι ℂ) (C : Tensor13 ι) :
    tensor13ChangeBasis (A * B) C = tensor13ChangeBasis B (tensor13ChangeBasis A C) := by
  let b₀ : Module.Basis ι ℂ (ι → ℂ) := Pi.basisFun ℂ ι
  let instA : ComplexTernaryAlgebra (ι → ℂ) := complexTernaryAlgebraOfStructureTensor b₀ C
  calc
    tensor13ChangeBasis (A * B) C
      = tensor13ChangeBasis (A * B) (@structureConstants ι (ι → ℂ) _ _ instA.toTernar b₀) := by
        rw [structureConstants_of_structureTensor b₀ C]
    _ = @structureConstants ι (ι → ℂ) _ _ instA.toTernar (basisChangeComplex b₀ (A * B)) :=
        (@structureConstants_basisChangeComplex_trilinear ι (ι → ℂ) _ _ _ _ instA b₀ (A * B)).symm
    _ = @structureConstants ι (ι → ℂ) _ _ instA.toTernar
          (basisChangeComplex (basisChangeComplex b₀ A) B) := by
        rw [basisChangeComplex_mul]
    _ = tensor13ChangeBasis B
          (@structureConstants ι (ι → ℂ) _ _ instA.toTernar (basisChangeComplex b₀ A)) :=
        @structureConstants_basisChangeComplex_trilinear ι (ι → ℂ) _ _ _ _ instA
          (basisChangeComplex b₀ A) B
    _ = tensor13ChangeBasis B (tensor13ChangeBasis A C) := by
        rw [@structureConstants_basisChangeComplex_trilinear ι (ι → ℂ) _ _ _ _ instA b₀ A,
          structureConstants_of_structureTensor b₀ C]

/-- `tensor13ChangeBasis A` bundled as a `ℂ`-linear endomorphism of `Tensor13 ι`. -/
def tensor13ChangeBasisLinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℂ) : Tensor13 ι →ₗ[ℂ] Tensor13 ι where
  toFun := tensor13ChangeBasis A
  map_add' C₁ C₂ := by
    ext i j k m
    simp only [tensor13ChangeBasis_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c C := by
    ext i j k m
    simp only [tensor13ChangeBasis_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring

@[simp] theorem tensor13ChangeBasisLinear_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℂ) (C : Tensor13 ι) :
    tensor13ChangeBasisLinear A C = tensor13ChangeBasis A C := by rfl

/-- Left `GL(ι, ℂ)` linear representation `g ↦ tensor13ChangeBasis g⁻¹` on `Tensor13 ι`. -/
def glTensor13Rep {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix.GeneralLinearGroup ι ℂ →* (Tensor13 ι →ₗ[ℂ] Tensor13 ι) where
  toFun g := tensor13ChangeBasisLinear g⁻¹
  map_one' := by
    apply LinearMap.ext
    intro C
    simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro C
    change tensor13ChangeBasis (g₁ * g₂)⁻¹ C =
      tensor13ChangeBasis g₁⁻¹ (tensor13ChangeBasis g₂⁻¹ C)
    rw [mul_inv_rev, tensor13ChangeBasis_mul]

@[simp] theorem glTensor13Rep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.GeneralLinearGroup ι ℂ) (C : Tensor13 ι) :
    glTensor13Rep g C = tensor13ChangeBasis g⁻¹ C := by rfl

/-- Invariance of the `ω`-symmetric tensor subspace `OmegaSymmTensor13 ω ι` under
`tensor13ChangeBasis A`. -/
theorem tensor13ChangeBasis_mem_omegaSymmTensor13 {ω : ℂ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℂ) {C : Tensor13 ι}
    (hC : C ∈ OmegaSymmTensor13 ω ι) :
    tensor13ChangeBasis A C ∈ OmegaSymmTensor13 ω ι := by
  intro i j k m
  simp only [tensor13ChangeBasis_apply, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext p; arg 2; ext r; arg 2; ext s; arg 2; ext q
    rw [mem_omegaSymmTensor13_iff.mp hC p r s q]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- `glTensor13Rep g` preserves the `ω`-symmetric tensor subspace `OmegaSymmTensor13 ω ι`. -/
theorem glTensor13Rep_mem_omegaSymmTensor13 {ω : ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.GeneralLinearGroup ι ℂ) {C : Tensor13 ι} (hC : C ∈ OmegaSymmTensor13 ω ι) :
    glTensor13Rep g C ∈ OmegaSymmTensor13 ω ι :=
  tensor13ChangeBasis_mem_omegaSymmTensor13 g⁻¹ hC

/-- Induced left `GL(ι, ℂ)` linear subrepresentation on `OmegaSymmTensor13 ω ι` (`𝓣^{1,3}_ω`). -/
def glOmegaSymmTensor13Rep {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ℂ) :
    Matrix.GeneralLinearGroup ι ℂ →* (OmegaSymmTensor13 ω ι →ₗ[ℂ] OmegaSymmTensor13 ω ι) where
  toFun g := (glTensor13Rep g).restrict fun _ hC ↦ glTensor13Rep_mem_omegaSymmTensor13 g hC
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change glTensor13Rep 1 x.1 = x.1
    simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change glTensor13Rep (g₁ * g₂) x.1 = glTensor13Rep g₁ (glTensor13Rep g₂ x.1)
    rw [map_mul]
    rfl

@[simp] theorem coe_glOmegaSymmTensor13Rep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : ℂ) (g : Matrix.GeneralLinearGroup ι ℂ) (x : OmegaSymmTensor13 ω ι) :
    ((glOmegaSymmTensor13Rep ω g x : OmegaSymmTensor13 ω ι) : Tensor13 ι) =
      glTensor13Rep g (x : Tensor13 ι) := by rfl

/-- `tensor13ChangeBasis A` preserves solutions of the `GA(1, 5)`-system of equations. -/
theorem isGA15StructureTensor_tensor13ChangeBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℂ) {C : Tensor13 ι} (hC : IsGA15StructureTensor C) :
    IsGA15StructureTensor (tensor13ChangeBasis A C) := by
  let b₀ : Module.Basis ι ℂ (ι → ℂ) := Pi.basisFun ℂ ι
  let instA : ComplexTernaryAlgebra (ι → ℂ) := complexTernaryAlgebraOfStructureTensor b₀ C
  let T := @trilinearOfComplexTernaryAlgebra (ι → ℂ) _ _ instA
  have hgaAll : ∀ u v w x y : ι → ℂ,
      ga15Sum (bracketOfStructureTensor b₀ C) u v w x y = 0 := by
    refine ga15Sum_eq_zero_of_basis b₀ T fun i k l r s ↦ ?_
    apply b₀.repr.injective
    ext p
    have hrepr := @repr_ga15Sum_trilinear ι (ι → ℂ) _ _ _ instA b₀ i k l r s p
    change b₀.repr (ga15Sum (bracketOfStructureTensor b₀ C) (b₀ i) (b₀ k) (b₀ l) (b₀ r) (b₀ s))
      p = b₀.repr (0 : ι → ℂ) p
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    calc
      b₀.repr (ga15Sum (bracketOfStructureTensor b₀ C) (b₀ i) (b₀ k) (b₀ l) (b₀ r) (b₀ s)) p
        = ga15TensorSum (@structureConstants ι (ι → ℂ) _ _ instA.toTernar b₀) i k l r s p := hrepr
      _ = ga15TensorSum C i k l r s p := by rw [structureConstants_of_structureTensor b₀ C]
      _ = 0 := hC i k l r s p
  let b' := basisChangeComplex b₀ A
  have hb' : tensor13ChangeBasis A C = @structureConstants ι (ι → ℂ) _ _ instA.toTernar b' := by
    rw [@structureConstants_basisChangeComplex_trilinear ι (ι → ℂ) _ _ _ _ instA b₀ A,
      structureConstants_of_structureTensor b₀ C]
  rw [hb']
  intro i k l r s p
  rw [← @repr_ga15Sum_trilinear ι (ι → ℂ) _ _ _ instA b' i k l r s p]
  change b'.repr (ga15Sum (bracketOfStructureTensor b₀ C) (b' i) (b' k) (b' l) (b' r) (b' s)) p =
    0
  rw [hgaAll, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- `glTensor13Rep g` preserves solutions of the `GA(1, 5)`-system of equations. -/
theorem isGA15StructureTensor_glTensor13Rep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.GeneralLinearGroup ι ℂ) {C : Tensor13 ι} (hC : IsGA15StructureTensor C) :
    IsGA15StructureTensor (glTensor13Rep g C) :=
  isGA15StructureTensor_tensor13ChangeBasis g⁻¹ hC

/-! ### Part 2: Shared 2-Dimensional Model Carriers (`TwoDimModel` and `TwoDimTypeI..V`) -/

/-- Canonical 2-dimensional complex model space `ℂ²` parameterized by `(ω, a, b, c, d)` with
basis structure constants `C⁰_{010} = a`, `C¹_{010} = b`, `C⁰_{101} = c`, `C¹_{101} = d`. -/
@[expose] def TwoDimModel (_ω _a _b _c _d : ℂ) : Type :=
  Fin 2 → ℂ

/-- Additive abelian group structure on `TwoDimModel ω a b c d`. -/
instance instAddCommGroupTwoDimModel (ω a b c d : ℂ) :
    AddCommGroup (TwoDimModel ω a b c d) :=
  inferInstanceAs (AddCommGroup (Fin 2 → ℂ))

/-- Complex vector space structure on `TwoDimModel ω a b c d`. -/
noncomputable instance instModuleTwoDimModel (ω a b c d : ℂ) :
    Module ℂ (TwoDimModel ω a b c d) :=
  inferInstanceAs (Module ℂ (Fin 2 → ℂ))

/-- Finite-dimensionality of `TwoDimModel ω a b c d` over `ℂ`. -/
noncomputable instance instFiniteDimensionalTwoDimModel (ω a b c d : ℂ) :
    FiniteDimensional ℂ (TwoDimModel ω a b c d) :=
  inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))

/-- Canonical `ℂ`-linear coordinate equivalence `TwoDimModel ω a b c d ≃ₗ[ℂ] (Fin 2 → ℂ)`. -/
@[expose] def toFin2 {ω a b c d : ℂ} : TwoDimModel ω a b c d ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.refl ℂ (Fin 2 → ℂ)

/-- Unapplied definitional form of `toFin2`. -/
theorem toFin2_def {ω a b c d : ℂ} :
    (toFin2 : TwoDimModel ω a b c d ≃ₗ[ℂ] (Fin 2 → ℂ)) =
      LinearEquiv.refl ℂ (Fin 2 → ℂ) := by rfl

@[ext] theorem TwoDimModel.ext {ω a b c d : ℂ} {u v : TwoDimModel ω a b c d}
    (h : ∀ i : Fin 2, toFin2 u i = toFin2 v i) : u = v :=
  toFin2.injective (funext h)

/-- Standard `ℂ`-basis `(e₀, e₁)` of `TwoDimModel ω a b c d`. -/
noncomputable def twoDimBasis (ω a b c d : ℂ) :
    Module.Basis (Fin 2) ℂ (TwoDimModel ω a b c d) :=
  (Pi.basisFun ℂ (Fin 2)).map toFin2.symm

/-- Explicit expression `twoDimBasis ω a b c d i = toFin2.symm (Pi.single i 1)`. -/
theorem twoDimBasis_apply (ω a b c d : ℂ) (i : Fin 2) :
    twoDimBasis ω a b c d i = toFin2.symm (Pi.single i 1) := by
  rw [twoDimBasis, Module.Basis.map_apply, Pi.basisFun_apply]

@[simp] theorem toFin2_twoDimBasis (ω a b c d : ℂ) (i : Fin 2) :
    toFin2 (twoDimBasis ω a b c d i) = Pi.single i 1 := by
  rw [twoDimBasis_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem twoDimBasis_repr_apply (ω a b c d : ℂ) (u : TwoDimModel ω a b c d) (i : Fin 2) :
    (twoDimBasis ω a b c d).repr u i = toFin2 u i := by
  rw [twoDimBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Pi.basisFun_repr]

@[simp] theorem twoDimBasis_equivFun_apply (ω a b c d : ℂ) (u : TwoDimModel ω a b c d)
    (i : Fin 2) :
    (twoDimBasis ω a b c d).equivFun u i = toFin2 u i := by
  rw [Module.Basis.equivFun_apply, twoDimBasis_repr_apply]

/-- `TwoDimModel ω a b c d` has complex dimension `2`. -/
@[simp] theorem finrank_twoDimModel (ω a b c d : ℂ) :
    Module.finrank ℂ (TwoDimModel ω a b c d) = 2 := by
  rw [LinearEquiv.finrank_eq (toFin2 (ω := ω) (a := a) (b := b) (c := c) (d := d)),
    Module.finrank_fin_fun]

/-- Ternary bracket on `TwoDimModel ω a b c d` generated by `[e₀, e₁, e₀] = (a, b)` and
`[e₁, e₀, e₁] = (c, d)` with `ω`-symmetric coordinate polynomials `p₁` and `p₂`. -/
noncomputable instance instTernarTwoDimModel (ω a b c d : ℂ) :
    Ternar (TwoDimModel ω a b c d) where
  br u v w :=
    let u' := toFin2 u
    let v' := toFin2 v
    let w' := toFin2 w
    let p₁ := u' 0 * v' 1 * w' 0 + star ω * (u' 1 * v' 0 * w' 0) + ω * (u' 0 * v' 0 * w' 1)
    let p₂ := u' 1 * v' 0 * w' 1 + star ω * (u' 0 * v' 1 * w' 1) + ω * (u' 1 * v' 1 * w' 0)
    toFin2.symm ![p₁ * a + p₂ * c, p₁ * b + p₂ * d]

@[simp] theorem toFin2_br_zero {ω a b c d : ℂ} (u v w : TwoDimModel ω a b c d) :
    toFin2 (Ternar.br u v w) 0 =
      (toFin2 u 0 * toFin2 v 1 * toFin2 w 0 +
        star ω * (toFin2 u 1 * toFin2 v 0 * toFin2 w 0) +
        ω * (toFin2 u 0 * toFin2 v 0 * toFin2 w 1)) * a +
      (toFin2 u 1 * toFin2 v 0 * toFin2 w 1 +
        star ω * (toFin2 u 0 * toFin2 v 1 * toFin2 w 1) +
        ω * (toFin2 u 1 * toFin2 v 1 * toFin2 w 0)) * c := by
  rfl

@[simp] theorem toFin2_br_one {ω a b c d : ℂ} (u v w : TwoDimModel ω a b c d) :
    toFin2 (Ternar.br u v w) 1 =
      (toFin2 u 0 * toFin2 v 1 * toFin2 w 0 +
        star ω * (toFin2 u 1 * toFin2 v 0 * toFin2 w 0) +
        ω * (toFin2 u 0 * toFin2 v 0 * toFin2 w 1)) * b +
      (toFin2 u 1 * toFin2 v 0 * toFin2 w 1 +
        star ω * (toFin2 u 0 * toFin2 v 1 * toFin2 w 1) +
        ω * (toFin2 u 1 * toFin2 v 1 * toFin2 w 0)) * d := by
  rfl

@[simp] theorem twoDimBasis_br_000 (ω a b c d : ℂ) :
    Ternar.br (twoDimBasis ω a b c d 0) (twoDimBasis ω a b c d 0) (twoDimBasis ω a b c d 0) =
      0 := by
  ext i
  fin_cases i <;> simp

@[simp] theorem twoDimBasis_br_111 (ω a b c d : ℂ) :
    Ternar.br (twoDimBasis ω a b c d 1) (twoDimBasis ω a b c d 1) (twoDimBasis ω a b c d 1) =
      0 := by
  ext i
  fin_cases i <;> simp

@[simp] theorem twoDimBasis_br_010 (ω a b c d : ℂ) :
    Ternar.br (twoDimBasis ω a b c d 0) (twoDimBasis ω a b c d 1) (twoDimBasis ω a b c d 0) =
      a • twoDimBasis ω a b c d 0 + b • twoDimBasis ω a b c d 1 := by
  ext i
  fin_cases i <;> simp

@[simp] theorem twoDimBasis_br_101 (ω a b c d : ℂ) :
    Ternar.br (twoDimBasis ω a b c d 1) (twoDimBasis ω a b c d 0) (twoDimBasis ω a b c d 1) =
      c • twoDimBasis ω a b c d 0 + d • twoDimBasis ω a b c d 1 := by
  ext i
  fin_cases i <;> simp

@[simp] theorem twoDimBasis_br_100 (ω a b c d : ℂ) :
    Ternar.br (twoDimBasis ω a b c d 1) (twoDimBasis ω a b c d 0) (twoDimBasis ω a b c d 0) =
      star ω • (a • twoDimBasis ω a b c d 0 + b • twoDimBasis ω a b c d 1) := by
  ext i
  fin_cases i <;> simp

@[simp] theorem twoDimBasis_br_001 (ω a b c d : ℂ) :
    Ternar.br (twoDimBasis ω a b c d 0) (twoDimBasis ω a b c d 0) (twoDimBasis ω a b c d 1) =
      ω • (a • twoDimBasis ω a b c d 0 + b • twoDimBasis ω a b c d 1) := by
  ext i
  fin_cases i <;> simp

@[simp] theorem twoDimBasis_br_011 (ω a b c d : ℂ) :
    Ternar.br (twoDimBasis ω a b c d 0) (twoDimBasis ω a b c d 1) (twoDimBasis ω a b c d 1) =
      star ω • (c • twoDimBasis ω a b c d 0 + d • twoDimBasis ω a b c d 1) := by
  ext i
  fin_cases i <;> simp

@[simp] theorem twoDimBasis_br_110 (ω a b c d : ℂ) :
    Ternar.br (twoDimBasis ω a b c d 1) (twoDimBasis ω a b c d 1) (twoDimBasis ω a b c d 0) =
      ω • (c • twoDimBasis ω a b c d 0 + d • twoDimBasis ω a b c d 1) := by
  ext i
  fin_cases i <;> simp

/-- Structure constant `C⁰_{010} = a` of `TwoDimModel ω a b c d` in `twoDimBasis`. -/
theorem structureConstants_twoDimBasis_010_0 (ω a b c d : ℂ) :
    structureConstants (twoDimBasis ω a b c d) 0 1 0 0 = a := by
  simp

/-- Structure constant `C¹_{010} = b` of `TwoDimModel ω a b c d` in `twoDimBasis`. -/
theorem structureConstants_twoDimBasis_010_1 (ω a b c d : ℂ) :
    structureConstants (twoDimBasis ω a b c d) 0 1 0 1 = b := by
  simp

/-- Structure constant `C⁰_{101} = c` of `TwoDimModel ω a b c d` in `twoDimBasis`. -/
theorem structureConstants_twoDimBasis_101_0 (ω a b c d : ℂ) :
    structureConstants (twoDimBasis ω a b c d) 1 0 1 0 = c := by
  simp

/-- Structure constant `C¹_{101} = d` of `TwoDimModel ω a b c d` in `twoDimBasis`. -/
theorem structureConstants_twoDimBasis_101_1 (ω a b c d : ℂ) :
    structureConstants (twoDimBasis ω a b c d) 1 0 1 1 = d := by
  simp

@[instance_reducible]
private noncomputable def instComplexTernaryAlgebraTwoDim (ω a b c d : ℂ) :
    ComplexTernaryAlgebra (TwoDimModel ω a b c d) where
  mul_add_left u₁ u₂ v w := by
    ext i
    fin_cases i <;> · simp; ring
  mul_add_mid u v₁ v₂ w := by
    ext i
    fin_cases i <;> · simp; ring
  mul_add_right u v w₁ w₂ := by
    ext i
    fin_cases i <;> · simp; ring
  mul_smul_left α u v w := by
    ext i
    fin_cases i <;> · simp; ring
  mul_smul_mid α u v w := by
    ext i
    fin_cases i <;> · simp; ring
  mul_smul_right α u v w := by
    ext i
    fin_cases i <;> · simp; ring

/-- For any primitive cube root of unity `ω` and arbitrary parameters `(a, b, c, d) ∈ ℂ⁴`,
`TwoDimModel ω a b c d` is a `ComplexTernaryOmegaLieAlgebra ω`. -/
@[instance_reducible]
noncomputable def twoDimComplexTernaryOmegaLie {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (a b c d : ℂ) : ComplexTernaryOmegaLieAlgebra ω (TwoDimModel ω a b c d) := by
  let instA := instComplexTernaryAlgebraTwoDim ω a b c d
  have hstar : star ω = -1 - ω := by linear_combination one_add_cubeRoot_add_star hω
  have hsq : ω ^ 2 = -1 - ω := by rw [← star_cubeRoot_eq_sq hω, hstar]
  refine ComplexTernaryOmegaLieAlgebra.ofComplexLinear hω Ternar.br
    instA.mul_add_left instA.mul_add_mid instA.mul_add_right
    instA.mul_smul_left instA.mul_smul_mid instA.mul_smul_right
    (fun u v w ↦ by
      ext i
      fin_cases i
      · change toFin2 (Ternar.br u v w) 0 = ω * toFin2 (Ternar.br v w u) 0
        rw [toFin2_br_zero, toFin2_br_zero, hstar]
        ring_nf
        rw [hsq]
        ring
      · change toFin2 (Ternar.br u v w) 1 = ω * toFin2 (Ternar.br v w u) 1
        rw [toFin2_br_one, toFin2_br_one, hstar]
        ring_nf
        rw [hsq]
        ring)
    (fun u v w x y ↦ by
      ext i
      fin_cases i
      · change toFin2 (ga15Sum Ternar.br u v w x y) 0 = 0
        simp only [ga15Sum_apply, ga15FourSum_apply, map_add, Pi.add_apply, toFin2_br_zero,
          toFin2_br_one, hstar]
        ring_nf
      · change toFin2 (ga15Sum Ternar.br u v w x y) 1 = 0
        simp only [ga15Sum_apply, ga15FourSum_apply, map_add, Pi.add_apply, toFin2_br_zero,
          toFin2_br_one, hstar]
        ring_nf)

/-- Canonical `ComplexTernaryOmegaLieAlgebra` instance on `TwoDimModel stdCubeRoot a b c d`. -/
noncomputable instance instComplexTernaryOmegaLieTwoDimStd (a b c d : ℂ) :
    ComplexTernaryOmegaLieAlgebra stdCubeRoot (TwoDimModel stdCubeRoot a b c d) :=
  twoDimComplexTernaryOmegaLie isPrimitiveRoot_stdCubeRoot a b c d

/-- 2-dimensional ternary `ω`-Lie algebra of Type I (abelian: `(0, 0, 0, 0)`). -/
abbrev TwoDimTypeI (ω : ℂ) : Type :=
  TwoDimModel ω 0 0 0 0

/-- 2-dimensional ternary `ω`-Lie algebra of Type II (`(0, 1, 1, 0)`). -/
abbrev TwoDimTypeII (ω : ℂ) : Type :=
  TwoDimModel ω 0 1 1 0

/-- 2-dimensional ternary `ω`-Lie algebra of Type III (`(0, 1, 0, 0)`). -/
abbrev TwoDimTypeIII (ω : ℂ) : Type :=
  TwoDimModel ω 0 1 0 0

/-- 2-dimensional ternary `ω`-Lie algebra of Type IV (`(1, 0, 0, -1)`). -/
abbrev TwoDimTypeIV (ω : ℂ) : Type :=
  TwoDimModel ω 1 0 0 (-1)

/-- 2-dimensional ternary `ω`-Lie algebra family of Type V (`(1, 1, κ, 0)`). -/
abbrev TwoDimTypeV (ω κ : ℂ) : Type :=
  TwoDimModel ω 1 1 κ 0

/-! ### Section 2B: Basis Expansion and Isomorphism Constructors for 2D Algebras -/

/-- Expansion of any ternary bracket `[u, v, w]` in a 2-dimensional
`ComplexTernaryOmegaLieAlgebra ω L` in terms of `[b₀, b₁, b₀]` and `[b₁, b₀, b₁]`. -/
theorem br_eq_fin2_basis_comb {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L) (u v w : L) :
    Ternar.br u v w =
      (b.repr u 0 * b.repr v 1 * b.repr w 0 +
        star ω * (b.repr u 1 * b.repr v 0 * b.repr w 0) +
        ω * (b.repr u 0 * b.repr v 0 * b.repr w 1)) • Ternar.br (b 0) (b 1) (b 0) +
      (b.repr u 1 * b.repr v 0 * b.repr w 1 +
        star ω * (b.repr u 0 * b.repr v 1 * b.repr w 1) +
        ω * (b.repr u 1 * b.repr v 1 * b.repr w 0)) • Ternar.br (b 1) (b 0) (b 1) := by
  have hu : u = b.repr u 0 • b 0 + b.repr u 1 • b 1 :=
    (b.sum_repr u).symm.trans (Fin.sum_univ_two _)
  have hv : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 :=
    (b.sum_repr v).symm.trans (Fin.sum_univ_two _)
  have hw : w = b.repr w 0 • b 0 + b.repr w 1 • b 1 :=
    (b.sum_repr w).symm.trans (Fin.sum_univ_two _)
  conv_lhs => rw [hu, hv, hw]
  simp only [TernaryOmegaLieAlgebra.br_add_left (ω := ω),
    TernaryOmegaLieAlgebra.br_add_mid (ω := ω),
    TernaryOmegaLieAlgebra.br_add_right (ω := ω),
    ComplexTernaryOmegaLieAlgebra.br_smul_left (ω := ω),
    ComplexTernaryOmegaLieAlgebra.br_smul_mid (ω := ω),
    ComplexTernaryOmegaLieAlgebra.br_smul_right (ω := ω),
    br_self_self_eq_zero (ω := ω), smul_zero, add_zero, zero_add]
  rw [br_cyclic_shift_one (ω := ω) (b 0) (b 1) (b 0),
    br_cyclic_shift_two (ω := ω) (b 0) (b 1) (b 0),
    br_cyclic_shift_one (ω := ω) (b 1) (b 0) (b 1),
    br_cyclic_shift_two (ω := ω) (b 1) (b 0) (b 1)]
  module

/-- Isomorphism from a 2-dimensional `ComplexTernaryOmegaLieAlgebra ω L` with basis `b` satisfying
`[b₀, b₁, b₀] = a • b₀ + b₁' • b₁` and `[b₁, b₀, b₁] = c • b₀ + d • b₁` to
`TwoDimModel ω a b₁' c d`. -/
noncomputable def equivTwoDimModelOfBr {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L) {a b₁ c d : ℂ}
    (h010 : Ternar.br (b 0) (b 1) (b 0) = a • b 0 + b₁ • b 1)
    (h101 : Ternar.br (b 1) (b 0) (b 1) = c • b 0 + d • b 1) :
    ComplexTernaryOmegaLieEquiv L (TwoDimModel ω a b₁ c d) :=
  { b.equivFun.trans toFin2.symm with
    map_br' := fun u v w ↦ by
      ext i
      change b.repr (Ternar.br u v w) i =
        toFin2 (Ternar.br (toFin2.symm (b.equivFun u) : TwoDimModel ω a b₁ c d)
          (toFin2.symm (b.equivFun v)) (toFin2.symm (b.equivFun w))) i
      rw [br_eq_fin2_basis_comb b u v w, h010, h101]
      fin_cases i
      · simp [Module.Basis.equivFun_apply, Module.Basis.repr_self]
      · simp [Module.Basis.equivFun_apply, Module.Basis.repr_self] }

/-- Canonical isomorphism from any 2-dimensional `ComplexTernaryOmegaLieAlgebra ω L` with basis
`b : Module.Basis (Fin 2) ℂ L` to `TwoDimModel` with its four basis structure constants. -/
noncomputable def equivTwoDimModelOfBasis {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L) :
    ComplexTernaryOmegaLieEquiv L
      (TwoDimModel ω (structureConstants b 0 1 0 0) (structureConstants b 0 1 0 1)
        (structureConstants b 1 0 1 0) (structureConstants b 1 0 1 1)) :=
  equivTwoDimModelOfBr b
    ((br_basis_eq_sum_structureConstants b 0 1 0).trans (Fin.sum_univ_two _))
    ((br_basis_eq_sum_structureConstants b 1 0 1).trans (Fin.sum_univ_two _))

@[simp] theorem toFin2_equivTwoDimModelOfBasis_apply {ω : ℂ} {L : Type*} [AddCommGroup L]
    [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L) (x : L)
    (i : Fin 2) :
    toFin2 (equivTwoDimModelOfBasis (ω := ω) b x) i = b.repr x i := by
  rfl

/-- Isomorphism from any 2-dimensional abelian `ComplexTernaryOmegaLieAlgebra ω L` to
`TwoDimTypeI ω`. -/
noncomputable def equivTwoDimTypeIOfAbelian {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (hab : ∀ x y z : L, Ternar.br x y z = 0) :
    ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω) :=
  equivTwoDimModelOfBr b (by simp [hab]) (by simp [hab])

@[simp] theorem toFin2_equivTwoDimTypeIOfAbelian_apply {ω : ℂ} {L : Type*} [AddCommGroup L]
    [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (hab : ∀ x y z : L, Ternar.br x y z = 0) (x : L) (i : Fin 2) :
    toFin2 (equivTwoDimTypeIOfAbelian (ω := ω) b hab x) i = b.repr x i := by
  rfl

/-- Isomorphism from a 2-dimensional `ComplexTernaryOmegaLieAlgebra ω L` with basis satisfying
`[b₀, b₁, b₀] = b₁` and `[b₁, b₀, b₁] = b₀` to `TwoDimTypeII ω`. -/
noncomputable def equivTwoDimTypeIIOfBasis {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (h010 : Ternar.br (b 0) (b 1) (b 0) = b 1)
    (h101 : Ternar.br (b 1) (b 0) (b 1) = b 0) :
    ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω) :=
  equivTwoDimModelOfBr b (by simp [h010]) (by simp [h101])

@[simp] theorem toFin2_equivTwoDimTypeIIOfBasis_apply {ω : ℂ} {L : Type*} [AddCommGroup L]
    [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (h010 : Ternar.br (b 0) (b 1) (b 0) = b 1)
    (h101 : Ternar.br (b 1) (b 0) (b 1) = b 0) (x : L) (i : Fin 2) :
    toFin2 (equivTwoDimTypeIIOfBasis (ω := ω) b h010 h101 x) i = b.repr x i := by
  rfl

/-- Isomorphism from a 2-dimensional `ComplexTernaryOmegaLieAlgebra ω L` with basis satisfying
`[b₀, b₁, b₀] = b₁` and `[b₁, b₀, b₁] = -b₀` to `TwoDimTypeII ω`, obtained by rescaling `b₁` to
`Complex.I • b₁`. -/
noncomputable def equivTwoDimTypeIIOfNegBasis {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (h010 : Ternar.br (b 0) (b 1) (b 0) = b 1)
    (h101 : Ternar.br (b 1) (b 0) (b 1) = -b 0) :
    ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω) := by
  let w : Fin 2 → ℂˣ := ![1, Units.mk0 Complex.I Complex.I_ne_zero]
  let b' : Module.Basis (Fin 2) ℂ L := b.unitsSMul w
  have hb'0 : b' 0 = b 0 := by simp [b', w, Module.Basis.unitsSMul_apply]
  have hb'1 : b' 1 = Complex.I • b 1 := by
    simp [b', w, Module.Basis.unitsSMul_apply, Units.smul_def]
  refine equivTwoDimTypeIIOfBasis b' ?_ ?_
  · rw [hb'0, hb'1, ComplexTernaryOmegaLieAlgebra.br_smul_mid (ω := ω), h010]
  · rw [hb'0, hb'1, ComplexTernaryOmegaLieAlgebra.br_smul_left (ω := ω),
      ComplexTernaryOmegaLieAlgebra.br_smul_right (ω := ω), h101, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_neg]

end Papers.arxiv_2510_23433
