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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2510_23433.OmegaCommutator
public import Papers.arxiv_2510_23433.SemiheapConstructions
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Trace Structure, Basis, and Subalgebra Chain of Cubic Matrix Ternary `ω`-Lie Algebras

Formalization of the first half of Section 5B of `arXiv:2510.23433v1` (lines 588–877) under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:
- Diamond-free ternary `ω`-Lie algebra `CubicOmegaLie ω r` (`𝔐ᶜ_r`) on `CubicMatrix r`,
  equivalence `toCubicMatrix`, `ComplexTernaryOmegaLieAlgebra`, and dimension `r ^ 3` (`8` at
  `r = 2`).
- Partial traces `cubicTrace12`, `cubicTrace13`, `cubicTrace23`, Proposition 4
  (`cubicTraceless12Subalgebra`), and Proposition 5 (`cubicAllTracelessSubmodule`): `{0, 1, -1}`
  counterexamples for every `r ≥ 3`, closure for `r ≤ 2`, and the sharp iff `r ≤ 2`.
- Order-`2` constructor `mkCube2`, `cubicF1`, `cubicF2`, adapted basis `cubicG` / `cubicGBasis` with
  explicit coordinates, and subalgebra chain `cubicT1 ω < cubicT0 ω < ⊤` (`𝔗₁ ⊂ 𝔗₀ ⊂ 𝔐ᶜ₂`) of
  dimensions `2, 6, 8`.

## Source correspondence & errata
`preprint.tex` (`arXiv:2510.23433v1`), Section 5B, lines 588–877:
- Lines 588–605 (Prop 4): `CubicOmegaLie`, `cubicTrace{12,13,23}`, `cubicTraceless12Subalgebra`.
- Lines 606–611 (Prop 5 erratum): `cubicAllTracelessSubmodule`, `prop5Counterexample{X,Y}`,
  `isTernarySubalgebra_cubicAllTracelessSubmodule_iff` (`r ≤ 2` vs unstated `r` in preprint).
- Lines 613–877: `mkCube2`, `cubicF{1,2}`, `cubicG`, `cubicGBasis`, `cubicT{0,1}`,
  `finrank_cubicT{0,1}`.
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Part 1: Ternary `ω`-Lie Algebra Carrier `CubicOmegaLie ω r` (`𝔐ᶜ_r`) -/

/-- The ternary `ω`-Lie algebra carrier `𝔐ᶜ_r` of complex cubic matrices of order `r`, equipped
with the ternary `ω`-commutator of `cubicMul` without `Ternar` diamond on `CubicMatrix r`. -/
structure CubicOmegaLie (ω : ℂ) (r : ℕ) : Type where
  /-- Wraps a complex cubic matrix into `CubicOmegaLie ω r`. -/
  ofCubicMatrix ::
  /-- Underlying cubic matrix `Fin r → Fin r → Fin r → ℂ`. -/
  raw : CubicMatrix r

/-- Coordinate function coercion `(X : CubicOmegaLie ω r) : Fin r → Fin r → Fin r → ℂ`. -/
instance instCoeFunCubicOmegaLie (ω : ℂ) (r : ℕ) :
    CoeFun (CubicOmegaLie ω r) (fun _ ↦ Fin r → Fin r → Fin r → ℂ) where
  coe X := X.raw

namespace CubicOmegaLie
variable {ω : ℂ} {r : ℕ}

/-- Explicit `(i, j, k)`-entry accessor on `CubicOmegaLie ω r`. -/
def entry (X : CubicOmegaLie ω r) (i j k : Fin r) : ℂ := X i j k

theorem entry_def (X : CubicOmegaLie ω r) : X.entry = fun i j k ↦ X i j k := by rfl
@[simp] theorem entry_apply (X : CubicOmegaLie ω r) (i j k : Fin r) :
    X.entry i j k = X i j k := by rfl
@[simp] theorem ofCubicMatrix_apply (M : CubicMatrix r) (i j k : Fin r) :
    (ofCubicMatrix M : CubicOmegaLie ω r) i j k = M i j k := by rfl
@[ext] theorem ext {X Y : CubicOmegaLie ω r} (h : ∀ i j k, X i j k = Y i j k) : X = Y := by
  rcases X with ⟨X⟩; rcases Y with ⟨Y⟩; congr; funext i j k; exact h i j k

/-- Additive abelian group structure on `CubicOmegaLie ω r`. -/
instance instAddCommGroup : AddCommGroup (CubicOmegaLie ω r) where
  add X Y := ⟨X.raw + Y.raw⟩
  zero := ⟨0⟩
  neg X := ⟨-X.raw⟩
  sub X Y := ⟨X.raw - Y.raw⟩
  nsmul n X := ⟨n • X.raw⟩
  zsmul n X := ⟨n • X.raw⟩
  add_assoc _ _ _ := congrArg ofCubicMatrix (add_assoc _ _ _)
  zero_add _ := congrArg ofCubicMatrix (zero_add _)
  add_zero _ := congrArg ofCubicMatrix (add_zero _)
  nsmul_zero _ := congrArg ofCubicMatrix (zero_nsmul _)
  nsmul_succ _ _ := congrArg ofCubicMatrix (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg ofCubicMatrix (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofCubicMatrix (zero_zsmul _)
  zsmul_succ' _ _ := congrArg ofCubicMatrix (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg ofCubicMatrix (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg ofCubicMatrix (neg_add_cancel _)
  add_comm _ _ := congrArg ofCubicMatrix (add_comm _ _)

/-- Complex vector space structure on `CubicOmegaLie ω r`. -/
instance instModuleComplex : Module ℂ (CubicOmegaLie ω r) where
  smul c X := ⟨c • X.raw⟩
  one_smul _ := congrArg ofCubicMatrix (one_smul _ _)
  mul_smul _ _ _ := congrArg ofCubicMatrix (mul_assoc _ _ _)
  smul_zero _ := congrArg ofCubicMatrix (smul_zero _)
  smul_add _ _ _ := congrArg ofCubicMatrix (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofCubicMatrix (add_smul _ _ _)
  zero_smul _ := congrArg ofCubicMatrix (zero_smul _ _)

@[simp] theorem zero_apply (i j k : Fin r) : (0 : CubicOmegaLie ω r) i j k = 0 := by rfl
@[simp] theorem add_apply (X Y : CubicOmegaLie ω r) (i j k : Fin r) :
    (X + Y) i j k = X i j k + Y i j k := by rfl
@[simp] theorem neg_apply (X : CubicOmegaLie ω r) (i j k : Fin r) :
    (-X) i j k = -X i j k := by rfl
@[simp] theorem sub_apply (X Y : CubicOmegaLie ω r) (i j k : Fin r) :
    (X - Y) i j k = X i j k - Y i j k := by rfl
@[simp] theorem smul_apply (c : ℂ) (X : CubicOmegaLie ω r) (i j k : Fin r) :
    (c • X) i j k = c * X i j k := by rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → CubicOmegaLie ω r)
    (i j k : Fin r) : (∑ a ∈ s, f a) i j k = ∑ a ∈ s, f a i j k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

end CubicOmegaLie

/-- Canonical `ℂ`-linear equivalence between `CubicOmegaLie ω r` and `CubicMatrix r`. -/
def toCubicMatrix (ω : ℂ) (r : ℕ) : CubicOmegaLie ω r ≃ₗ[ℂ] CubicMatrix r where
  toFun X := fun i j k ↦ X i j k
  invFun M := CubicOmegaLie.ofCubicMatrix M
  map_add' _ _ := rfl
  map_smul' c X := funext fun i ↦ funext fun j ↦ funext fun k ↦ (smul_eq_mul c (X i j k)).symm
  left_inv _ := CubicOmegaLie.ext fun _ _ _ ↦ rfl
  right_inv _ := rfl

@[simp] theorem toCubicMatrix_apply (ω : ℂ) (r : ℕ) (X : CubicOmegaLie ω r) (i j k : Fin r) :
    toCubicMatrix ω r X i j k = X i j k := by simp [toCubicMatrix]

@[simp] theorem toCubicMatrix_symm_apply (ω : ℂ) (r : ℕ) (M : CubicMatrix r) (i j k : Fin r) :
    (toCubicMatrix ω r).symm M i j k = M i j k := by simp [toCubicMatrix]

/-- Finite-dimensionality of `CubicOmegaLie ω r` over `ℂ`. -/
instance instFiniteDimensionalCubicOmegaLie (ω : ℂ) (r : ℕ) :
    FiniteDimensional ℂ (CubicOmegaLie ω r) :=
  Module.Finite.equiv (toCubicMatrix ω r).symm

/-- Ternary `ω`-commutator bracket on `CubicOmegaLie ω r` induced by `cubicMul`. -/
instance instTernarCubicOmegaLie (ω : ℂ) (r : ℕ) : Ternar (CubicOmegaLie ω r) where
  br X Y Z := (toCubicMatrix ω r).symm
    (@omegaCommutator (CubicMatrix r) _ _ (cubicMulTernar r) ω
      (toCubicMatrix ω r X) (toCubicMatrix ω r Y) (toCubicMatrix ω r Z))

@[simp] theorem toCubicMatrix_br (ω : ℂ) (r : ℕ) (X Y Z : CubicOmegaLie ω r) :
    toCubicMatrix ω r (Ternar.br X Y Z) =
      @omegaCommutator (CubicMatrix r) _ _ (cubicMulTernar r) ω
        (toCubicMatrix ω r X) (toCubicMatrix ω r Y) (toCubicMatrix ω r Z) :=
  (toCubicMatrix ω r).apply_symm_apply _

/-- Coordinate evaluation of the ternary `ω`-commutator on `CubicOmegaLie ω r`. -/
theorem CubicOmegaLie.br_apply {ω : ℂ} {r : ℕ} (X Y Z : CubicOmegaLie ω r) (i j k : Fin r) :
    Ternar.br X Y Z i j k =
      @omegaCommutator (CubicMatrix r) _ _ (cubicMulTernar r) ω
        (toCubicMatrix ω r X) (toCubicMatrix ω r Y) (toCubicMatrix ω r Z)
        i j k := by
  rw [← toCubicMatrix_apply, toCubicMatrix_br]

section UnconditionalTrilinearity
variable {ω : ℂ} {r : ℕ}

theorem CubicOmegaLie.br_add_left (X₁ X₂ Y Z : CubicOmegaLie ω r) :
    Ternar.br (X₁ + X₂) Y Z = Ternar.br X₁ Y Z + Ternar.br X₂ Y Z :=
  (toCubicMatrix ω r).injective <| by
    let _ := cubicMulComplexTernaryAlgebra r
    simp only [toCubicMatrix_br, map_add, omegaCommutator_add_left]
theorem CubicOmegaLie.br_add_mid (X Y₁ Y₂ Z : CubicOmegaLie ω r) :
    Ternar.br X (Y₁ + Y₂) Z = Ternar.br X Y₁ Z + Ternar.br X Y₂ Z :=
  (toCubicMatrix ω r).injective <| by
    let _ := cubicMulComplexTernaryAlgebra r
    simp only [toCubicMatrix_br, map_add, omegaCommutator_add_mid]
theorem CubicOmegaLie.br_add_right (X Y Z₁ Z₂ : CubicOmegaLie ω r) :
    Ternar.br X Y (Z₁ + Z₂) = Ternar.br X Y Z₁ + Ternar.br X Y Z₂ :=
  (toCubicMatrix ω r).injective <| by
    let _ := cubicMulComplexTernaryAlgebra r
    simp only [toCubicMatrix_br, map_add, omegaCommutator_add_right]
theorem CubicOmegaLie.br_smul_left (c : ℂ) (X Y Z : CubicOmegaLie ω r) :
    Ternar.br (c • X) Y Z = c • Ternar.br X Y Z :=
  (toCubicMatrix ω r).injective <| by
    let _ := cubicMulComplexTernaryAlgebra r
    simp only [toCubicMatrix_br, map_smul, omegaCommutator_smul_left]
theorem CubicOmegaLie.br_smul_mid (c : ℂ) (X Y Z : CubicOmegaLie ω r) :
    Ternar.br X (c • Y) Z = c • Ternar.br X Y Z :=
  (toCubicMatrix ω r).injective <| by
    let _ := cubicMulComplexTernaryAlgebra r
    simp only [toCubicMatrix_br, map_smul, omegaCommutator_smul_mid]
theorem CubicOmegaLie.br_smul_right (c : ℂ) (X Y Z : CubicOmegaLie ω r) :
    Ternar.br X Y (c • Z) = c • Ternar.br X Y Z :=
  (toCubicMatrix ω r).injective <| by
    let _ := cubicMulComplexTernaryAlgebra r
    simp only [toCubicMatrix_br, map_smul, omegaCommutator_smul_right]

end UnconditionalTrilinearity

private theorem toCubicMatrix_ga15Sum (ω : ℂ) (r : ℕ) (U V W X Y : CubicOmegaLie ω r) :
    toCubicMatrix ω r (ga15Sum Ternar.br U V W X Y) =
      ga15Sum (@omegaCommutator (CubicMatrix r) _ _ (cubicMulTernar r) ω)
        (toCubicMatrix ω r U) (toCubicMatrix ω r V)
        (toCubicMatrix ω r W) (toCubicMatrix ω r X) (toCubicMatrix ω r Y) := by
  simp only [ga15Sum_apply, ga15FourSum_apply, map_add, toCubicMatrix_br]

/-- `ComplexTernaryOmegaLieAlgebra` structure on `CubicOmegaLie ω r` induced from second-kind
associativity of `cubicMul` on `CubicMatrix r`. -/
@[instance_reducible]
def cubicOmegaLieAlgebra {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (r : ℕ) :
    ComplexTernaryOmegaLieAlgebra ω (CubicOmegaLie ω r) where
  isPrimitiveRoot_omega := hω
  br_add_left := CubicOmegaLie.br_add_left
  br_add_mid := CubicOmegaLie.br_add_mid
  br_add_right := CubicOmegaLie.br_add_right
  br_real_smul_left c := CubicOmegaLie.br_smul_left (c : ℂ)
  br_real_smul_mid c := CubicOmegaLie.br_smul_mid (c : ℂ)
  br_real_smul_right c := CubicOmegaLie.br_smul_right (c : ℂ)
  br_omega_symm X Y Z := (toCubicMatrix ω r).injective <| by
    let _ := cubicMulTernar r
    rw [toCubicMatrix_br, map_smul, toCubicMatrix_br]
    exact omegaCommutator_omega_symm hω _ _ _
  br_omega_conj_symm X Y Z := (toCubicMatrix ω r).injective <| by
    let _ := cubicMulTernar r
    rw [toCubicMatrix_br, map_smul, toCubicMatrix_br]
    exact omegaCommutator_omega_conj_symm hω _ _ _
  ga15_identity U V W X Y := (toCubicMatrix ω r).injective <| by
    let _ := cubicMulComplexTernaryAlgebra r
    let _ := cubicMulSemiheap r
    rw [toCubicMatrix_ga15Sum, map_zero]
    exact ga15Sum_omegaCommutator_eq_zero_of_isSecondKindAssoc hω _ _ _ _ _
  br_smul_left := CubicOmegaLie.br_smul_left
  br_smul_mid := CubicOmegaLie.br_smul_mid
  br_smul_right := CubicOmegaLie.br_smul_right

/-- Canonical `ComplexTernaryOmegaLieAlgebra` instance on `CubicOmegaLie stdCubeRoot r`. -/
noncomputable instance instComplexTernaryOmegaLieCubicStd (r : ℕ) :
    ComplexTernaryOmegaLieAlgebra stdCubeRoot (CubicOmegaLie stdCubeRoot r) :=
  cubicOmegaLieAlgebra isPrimitiveRoot_stdCubeRoot r

/-- The complex vector space `CubicOmegaLie ω r` has dimension `r ^ 3`. -/
theorem finrank_cubicOmegaLie (ω : ℂ) (r : ℕ) : Module.finrank ℂ (CubicOmegaLie ω r) = r ^ 3 := by
  rw [LinearEquiv.finrank_eq (toCubicMatrix ω r), Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- The ternary `ω`-Lie algebra `CubicOmegaLie ω 2` of second-order cubic matrices has dimension
`8`. -/
theorem finrank_cubicOmegaLie_two (ω : ℂ) : Module.finrank ℂ (CubicOmegaLie ω 2) = 8 := by
  rw [finrank_cubicOmegaLie]; norm_num

/-! ### Part 2: Partial Traces and Propositions 4 and 5 -/

/-- Partial trace `Tr_{1,2} : CubicOmegaLie ω r →ₗ[ℂ] (Fin r → ℂ)` contracting the first two
indices (`Tr_{1,2}(X)_k = ∑_i X_{iik}`). -/
def cubicTrace12 {ω : ℂ} {r : ℕ} : CubicOmegaLie ω r →ₗ[ℂ] (Fin r → ℂ) where
  toFun X k := ∑ i : Fin r, X i i k
  map_add' _ _ := funext fun _ ↦ by simp [Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum]

@[simp] theorem cubicTrace12_apply {ω : ℂ} {r : ℕ} (X : CubicOmegaLie ω r) (k : Fin r) :
    cubicTrace12 X k = ∑ i : Fin r, X i i k := by rfl

/-- `cubicTrace12 X k` agrees with the matrix trace of the `k`th square matrix slice `X_{(k)}`. -/
theorem cubicTrace12_apply_cubicSlice {ω : ℂ} {r : ℕ} (X : CubicOmegaLie ω r) (k : Fin r) :
    cubicTrace12 X k = (cubicSlice (toCubicMatrix ω r X) k).trace := by
  simp [Matrix.trace, Matrix.diag]

/-- At order `r = 2`, `cubicTrace12 X = ![X 0 0 0 + X 1 1 0, X 0 0 1 + X 1 1 1]`. -/
theorem cubicTrace12_two_eq {ω : ℂ} (X : CubicOmegaLie ω 2) :
    cubicTrace12 X = ![X 0 0 0 + X 1 1 0, X 0 0 1 + X 1 1 1] := by
  funext k; fin_cases k <;> simp [Fin.sum_univ_two]

/-- Partial trace `Tr_{1,3} : CubicOmegaLie ω r →ₗ[ℂ] (Fin r → ℂ)` contracting the first and
third indices (`Tr_{1,3}(X)_j = ∑_i X_{iji}`). -/
def cubicTrace13 {ω : ℂ} {r : ℕ} : CubicOmegaLie ω r →ₗ[ℂ] (Fin r → ℂ) where
  toFun X j := ∑ i : Fin r, X i j i
  map_add' _ _ := funext fun _ ↦ by simp [Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum]

@[simp] theorem cubicTrace13_apply {ω : ℂ} {r : ℕ} (X : CubicOmegaLie ω r) (j : Fin r) :
    cubicTrace13 X j = ∑ i : Fin r, X i j i := by rfl

/-- Partial trace `Tr_{2,3} : CubicOmegaLie ω r →ₗ[ℂ] (Fin r → ℂ)` contracting the last two
indices (`Tr_{2,3}(X)_i = ∑_j X_{ijj}`). -/
def cubicTrace23 {ω : ℂ} {r : ℕ} : CubicOmegaLie ω r →ₗ[ℂ] (Fin r → ℂ) where
  toFun X i := ∑ j : Fin r, X i j j
  map_add' _ _ := funext fun _ ↦ by simp [Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum]

@[simp] theorem cubicTrace23_apply {ω : ℂ} {r : ℕ} (X : CubicOmegaLie ω r) (i : Fin r) :
    cubicTrace23 X i = ∑ j : Fin r, X i j j := by rfl

/-- If `X` has vanishing `(1, 2)`-trace in every slice, then so does `cubicMul X Y Z`. -/
theorem cubicTrace12_cubicMul_eq_zero {r : ℕ} (X Y Z : CubicMatrix r)
    (hX : ∀ p : Fin r, ∑ i : Fin r, X i i p = 0) (k : Fin r) :
    ∑ i : Fin r, cubicMul X Y Z i i k = 0 := by
  simp_rw [cubicMul_eq_rightAction, cubicRightAction_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [← Finset.sum_mul, hX p, zero_mul]

/-- If `X, Y, Z : CubicOmegaLie ω r` each have vanishing `(1, 2)`-trace, then their ternary
`ω`-commutator `Ternar.br X Y Z` also has vanishing `(1, 2)`-trace. -/
theorem cubicTrace12_br_eq_zero {ω : ℂ} {r : ℕ} (X Y Z : CubicOmegaLie ω r)
    (hX : cubicTrace12 X = 0) (hY : cubicTrace12 Y = 0) (hZ : cubicTrace12 Z = 0) :
    cubicTrace12 (Ternar.br X Y Z) = 0 := by
  have hX' : ∀ p, ∑ i, toCubicMatrix ω r X i i p = 0 := fun p ↦ by simpa using congrFun hX p
  have hY' : ∀ p, ∑ i, toCubicMatrix ω r Y i i p = 0 := fun p ↦ by simpa using congrFun hY p
  have hZ' : ∀ p, ∑ i, toCubicMatrix ω r Z i i p = 0 := fun p ↦ by simpa using congrFun hZ p
  funext k
  simp only [cubicTrace12_apply, CubicOmegaLie.br_apply, omegaCommutator_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, cubicMulTernar_br, Finset.sum_add_distrib, ← Finset.mul_sum,
    cubicTrace12_cubicMul_eq_zero _ _ _ hX' k, cubicTrace12_cubicMul_eq_zero _ _ _ hY' k,
    cubicTrace12_cubicMul_eq_zero _ _ _ hZ' k, mul_zero, add_zero, Pi.zero_apply]

/-- The subalgebra of `CubicOmegaLie ω r` consisting of cubic matrices with zero trace with
respect to the first two indices (`ker cubicTrace12`). -/
def cubicTraceless12Subalgebra (ω : ℂ) (r : ℕ) :
    TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω r) :=
  TernaryOmegaLieSubalgebra.ofSubmodule (LinearMap.ker (cubicTrace12 (ω := ω) (r := r)))
    ((isTernarySubalgebra_iff _).mpr fun _ _ _ hX hY hZ ↦ LinearMap.mem_ker.mpr <|
      cubicTrace12_br_eq_zero _ _ _ (LinearMap.mem_ker.mp hX) (LinearMap.mem_ker.mp hY)
        (LinearMap.mem_ker.mp hZ))

@[simp] theorem toSubmodule_cubicTraceless12Subalgebra (ω : ℂ) (r : ℕ) :
    (cubicTraceless12Subalgebra ω r).toSubmodule =
      LinearMap.ker (cubicTrace12 (ω := ω) (r := r)) := by simp [cubicTraceless12Subalgebra]

@[simp] theorem mem_cubicTraceless12Subalgebra_iff {ω : ℂ} {r : ℕ} {X : CubicOmegaLie ω r} :
    X ∈ cubicTraceless12Subalgebra ω r ↔ cubicTrace12 X = 0 := by
  rw [cubicTraceless12Subalgebra, TernaryOmegaLieSubalgebra.mem_ofSubmodule, LinearMap.mem_ker]

/-- The subspace of `CubicOmegaLie ω r` of matrices whose three partial traces all vanish. -/
def cubicAllTracelessSubmodule (ω : ℂ) (r : ℕ) : Submodule ℂ (CubicOmegaLie ω r) :=
  LinearMap.ker cubicTrace12 ⊓ LinearMap.ker cubicTrace13 ⊓ LinearMap.ker cubicTrace23

theorem cubicAllTracelessSubmodule_def (ω : ℂ) (r : ℕ) :
    cubicAllTracelessSubmodule ω r =
      LinearMap.ker cubicTrace12 ⊓ LinearMap.ker cubicTrace13 ⊓ LinearMap.ker cubicTrace23 := by
  rfl

@[simp] theorem mem_cubicAllTracelessSubmodule_iff {ω : ℂ} {r : ℕ} {X : CubicOmegaLie ω r} :
    X ∈ cubicAllTracelessSubmodule ω r ↔
      cubicTrace12 X = 0 ∧ cubicTrace13 X = 0 ∧ cubicTrace23 X = 0 := by
  simp [cubicAllTracelessSubmodule, and_assoc]

section Prop5Counterexample

/-- First `{0, 1}`-valued all-pair traceless cubic matrix for `r ≥ 3`, with `1` at `(0, 1, 2)`. -/
def prop5CounterexampleX (ω : ℂ) (r : ℕ) (hr : 3 ≤ r) : CubicOmegaLie ω r :=
  (toCubicMatrix ω r).symm fun i j k ↦
    if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ ∧ k = ⟨2, by omega⟩ then 1 else 0

@[simp] theorem prop5CounterexampleX_apply (ω : ℂ) (r : ℕ) (hr : 3 ≤ r) (i j k : Fin r) :
    prop5CounterexampleX ω r hr i j k =
      if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ ∧ k = ⟨2, by omega⟩ then 1 else 0 := by
  simp [prop5CounterexampleX]

/-- Second `{0, 1, -1}`-valued all-pair traceless cubic matrix for `r ≥ 3`, supported on
`(0, 0, 0) ↦ -1` and `(1, 1, 0), (0, 1, 1), (1, 0, 1) ↦ 1`. -/
def prop5CounterexampleY (ω : ℂ) (r : ℕ) (hr : 3 ≤ r) : CubicOmegaLie ω r :=
  (toCubicMatrix ω r).symm fun i j k ↦
    if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ ∧ k = ⟨0, by omega⟩ then -1
    else if (i = ⟨1, by omega⟩ ∧ j = ⟨1, by omega⟩ ∧ k = ⟨0, by omega⟩) ∨
        (i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ ∧ k = ⟨1, by omega⟩) ∨
        (i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩ ∧ k = ⟨1, by omega⟩) then 1
    else 0

@[simp] theorem prop5CounterexampleY_apply (ω : ℂ) (r : ℕ) (hr : 3 ≤ r) (i j k : Fin r) :
    prop5CounterexampleY ω r hr i j k =
      if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ ∧ k = ⟨0, by omega⟩ then -1
      else if (i = ⟨1, by omega⟩ ∧ j = ⟨1, by omega⟩ ∧ k = ⟨0, by omega⟩) ∨
          (i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ ∧ k = ⟨1, by omega⟩) ∨
          (i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩ ∧ k = ⟨1, by omega⟩) then 1
      else 0 := by
  simp [prop5CounterexampleY]

private theorem fin_mk_ne {r a b : ℕ} (ha : a < r) (hb : b < r) (hne : a ≠ b) :
    (⟨a, ha⟩ : Fin r) ≠ ⟨b, hb⟩ := fun h ↦ hne (congrArg Fin.val h)

/-- `prop5CounterexampleX ω r hr` belongs to `cubicAllTracelessSubmodule ω r`. -/
theorem prop5CounterexampleX_mem (ω : ℂ) (r : ℕ) (hr : 3 ≤ r) :
    prop5CounterexampleX ω r hr ∈ cubicAllTracelessSubmodule ω r := by
  rw [mem_cubicAllTracelessSubmodule_iff]
  refine ⟨funext fun k ↦ ?_, funext fun j ↦ ?_, funext fun i ↦ ?_⟩
  · rw [cubicTrace12_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [prop5CounterexampleX_apply, ite_eq_right_iff]
    rintro ⟨rfl, h, _⟩; exact absurd h (fin_mk_ne _ _ (by decide))
  · rw [cubicTrace13_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [prop5CounterexampleX_apply, ite_eq_right_iff]
    rintro ⟨rfl, _, h⟩; exact absurd h (fin_mk_ne _ _ (by decide))
  · rw [cubicTrace23_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [prop5CounterexampleX_apply, ite_eq_right_iff]
    rintro ⟨_, rfl, h⟩; exact absurd h (fin_mk_ne _ _ (by decide))

private theorem sum_pair_zero_one {r : ℕ} (hr : 3 ≤ r) (f : Fin r → ℂ)
    (hf : ∀ x : Fin r, x ≠ ⟨0, by omega⟩ → x ≠ ⟨1, by omega⟩ → f x = 0) :
    (∑ x : Fin r, f x) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin r))),
    Finset.sum_pair (fin_mk_ne _ _ (by decide))]
  intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact hf x hx.1 hx.2

/-- `prop5CounterexampleY ω r hr` belongs to `cubicAllTracelessSubmodule ω r`. -/
theorem prop5CounterexampleY_mem (ω : ℂ) (r : ℕ) (hr : 3 ≤ r) :
    prop5CounterexampleY ω r hr ∈ cubicAllTracelessSubmodule ω r := by
  let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fin_mk_ne _ _ (by decide)
  rw [mem_cubicAllTracelessSubmodule_iff]
  refine ⟨funext fun k ↦ ?_, funext fun j ↦ ?_, funext fun i ↦ ?_⟩
  · rw [cubicTrace12_apply, Pi.zero_apply, sum_pair_zero_one hr _
      (fun x hx0 hx1 ↦ by simp [prop5CounterexampleY_apply, hx0, hx1])]
    by_cases hk : k = i0 <;> simp [prop5CounterexampleY_apply, i0, i1, h01, h01.symm, hk]
  · rw [cubicTrace13_apply, Pi.zero_apply, sum_pair_zero_one hr _
      (fun x hx0 hx1 ↦ by simp [prop5CounterexampleY_apply, hx0, hx1])]
    by_cases hj : j = i0 <;> simp [prop5CounterexampleY_apply, i0, i1, h01, h01.symm, hj]
  · rw [cubicTrace23_apply, Pi.zero_apply, sum_pair_zero_one hr _
      (fun x hx0 hx1 ↦ by simp [prop5CounterexampleY_apply, hx0, hx1])]
    by_cases hi : i = i0 <;> simp [prop5CounterexampleY_apply, i0, i1, h01, h01.symm, hi]

private theorem cubicMul_XYX_eq_zero (ω : ℂ) (r : ℕ) (hr : 3 ≤ r) :
    cubicMul (toCubicMatrix ω r (prop5CounterexampleX ω r hr))
      (toCubicMatrix ω r (prop5CounterexampleY ω r hr))
      (toCubicMatrix ω r (prop5CounterexampleX ω r hr)) = 0 := by
  let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩; let i2 : Fin r := ⟨2, by omega⟩
  have h20 : i2 ≠ i0 := fin_mk_ne _ _ (by decide); have h21 : i2 ≠ i1 := fin_mk_ne _ _ (by decide)
  funext i j k; simp only [cubicMul_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
  by_cases hp : p = i2 <;>
    simp [prop5CounterexampleX_apply, prop5CounterexampleY_apply, hp, i0, i1, i2, h20, h21]

private theorem cubicMul_YXX_eq_zero (ω : ℂ) (r : ℕ) (hr : 3 ≤ r) :
    cubicMul (toCubicMatrix ω r (prop5CounterexampleY ω r hr))
      (toCubicMatrix ω r (prop5CounterexampleX ω r hr))
      (toCubicMatrix ω r (prop5CounterexampleX ω r hr)) = 0 := by
  let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩; let i2 : Fin r := ⟨2, by omega⟩
  have h10 : i1 ≠ i0 := fin_mk_ne _ _ (by decide)
  funext i j k; simp only [cubicMul_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases ha : a = i0 ∧ b = i1 ∧ p = i2
  · rcases ha with ⟨rfl, rfl, rfl⟩; simp [prop5CounterexampleX_apply, i0, i1, h10]
  · simp [prop5CounterexampleX_apply, i0, i1, i2, ha]

private theorem cubicMul_XXY_apply (ω : ℂ) (r : ℕ) (hr : 3 ≤ r) (i j k : Fin r) :
    cubicMul (toCubicMatrix ω r (prop5CounterexampleX ω r hr))
      (toCubicMatrix ω r (prop5CounterexampleX ω r hr))
      (toCubicMatrix ω r (prop5CounterexampleY ω r hr)) i j k =
      if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ ∧ k = ⟨1, by omega⟩ then 1 else 0 := by
  let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩; let i2 : Fin r := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fin_mk_ne _ _ (by decide)
  rw [cubicMul_apply, Finset.sum_eq_single i2, Finset.sum_eq_single i0, Finset.sum_eq_single i1]
  · simp only [toCubicMatrix_apply, prop5CounterexampleX_apply, prop5CounterexampleY_apply,
      i0, i1, i2, h01, h01.symm, and_self, false_and, and_false, false_or, ite_true, ite_false,
      mul_one]
    by_cases hk : k = i1 <;> simp [i1, hk]
  all_goals try exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro b _ hb; simp [i1, hb]
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [i0, ha]
  · intro p _ hp; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [i2, hp]

/-- For any primitive cube root of unity `ω` and any `r ≥ 3`, the `(2, 3)`-partial trace of
`[X, Y, X]` at index `0` equals `-1`. -/
theorem cubicTrace23_br_prop5Counterexample {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (r : ℕ)
    (hr : 3 ≤ r) :
    cubicTrace23
      (Ternar.br (prop5CounterexampleX ω r hr) (prop5CounterexampleY ω r hr)
        (prop5CounterexampleX ω r hr)) ⟨0, by omega⟩ = -1 := by
  let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩
  have hbr : ∀ j : Fin r, Ternar.br (prop5CounterexampleX ω r hr) (prop5CounterexampleY ω r hr)
      (prop5CounterexampleX ω r hr) i0 j j = if j = i1 then -1 else 0 := fun j ↦ by
    let _ := cubicMulTernar r
    rw [CubicOmegaLie.br_apply, omegaCommutator_apply]
    simp only [cubicMulTernar_br, cubicMul_XYX_eq_zero, cubicMul_YXX_eq_zero, smul_zero, zero_add,
      add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cubicMul_XXY_apply, i0, i1, true_and,
      and_self]
    rw [← add_mul, add_comm (star ω) ω, cubeRoot_add_star_eq_neg_one hω]
    by_cases hj : j = i1 <;> simp [hj]
  rw [cubicTrace23_apply, Finset.sum_congr rfl fun j _ ↦ hbr j, Finset.sum_eq_single i1]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · intro j _ hj; simp [hj]
  · exact fun h ↦ absurd (Finset.mem_univ i1) h

/-- The bracket `[prop5CounterexampleX, prop5CounterexampleY, prop5CounterexampleX]` lies outside
`cubicAllTracelessSubmodule ω r` for every `r ≥ 3`. -/
theorem br_prop5Counterexample_not_mem {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (r : ℕ) (hr : 3 ≤ r) :
    Ternar.br (prop5CounterexampleX ω r hr) (prop5CounterexampleY ω r hr)
      (prop5CounterexampleX ω r hr) ∉ cubicAllTracelessSubmodule ω r := by
  intro hmem
  have h0 : cubicTrace23 (Ternar.br (prop5CounterexampleX ω r hr) (prop5CounterexampleY ω r hr)
      (prop5CounterexampleX ω r hr)) ⟨0, by omega⟩ = 0 := by
    simpa using congrFun (mem_cubicAllTracelessSubmodule_iff.mp hmem).2.2 ⟨0, by omega⟩
  rw [cubicTrace23_br_prop5Counterexample hω r hr] at h0; norm_num at h0

/-- For every `r ≥ 3`, `cubicAllTracelessSubmodule ω r` is not closed under `Ternar.br`. -/
theorem not_isTernarySubalgebra_cubicAllTracelessSubmodule_of_three_le {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) {r : ℕ} (hr : 3 ≤ r) :
    ¬ IsTernarySubalgebra (cubicAllTracelessSubmodule ω r) := fun hsub ↦
  br_prop5Counterexample_not_mem hω r hr <|
    (isTernarySubalgebra_iff _).mp hsub (prop5CounterexampleX_mem ω r hr)
      (prop5CounterexampleY_mem ω r hr) (prop5CounterexampleX_mem ω r hr)

end Prop5Counterexample

/-! ### Part 3: Order-`2` Basis `F₁, F₂, G₁, …, G₈`, Sharp `r ≤ 2` Closure, and `𝔗₁ ⊂ 𝔗₀ ⊂ 𝔐ᶜ₂` -/

/-- Constructs an order-`2` cubic matrix in `CubicOmegaLie ω 2` from its front face (`k = 0`:
`a1, a2, a3, a4`) and back face (`k = 1`: `a5, a6, a7, a8`). -/
def mkCube2 (ω : ℂ) (a1 a2 a3 a4 a5 a6 a7 a8 : ℂ) : CubicOmegaLie ω 2 :=
  (toCubicMatrix ω 2).symm fun i j k ↦
    if k = 0 then if i = 0 then (if j = 0 then a1 else a2) else (if j = 0 then a3 else a4)
    else if i = 0 then (if j = 0 then a5 else a6) else (if j = 0 then a7 else a8)

@[simp] theorem mkCube2_000 (ω a1 a2 a3 a4 a5 a6 a7 a8 : ℂ) :
    mkCube2 ω a1 a2 a3 a4 a5 a6 a7 a8 0 0 0 = a1 := by simp [mkCube2]
@[simp] theorem mkCube2_010 (ω a1 a2 a3 a4 a5 a6 a7 a8 : ℂ) :
    mkCube2 ω a1 a2 a3 a4 a5 a6 a7 a8 0 1 0 = a2 := by simp [mkCube2]
@[simp] theorem mkCube2_100 (ω a1 a2 a3 a4 a5 a6 a7 a8 : ℂ) :
    mkCube2 ω a1 a2 a3 a4 a5 a6 a7 a8 1 0 0 = a3 := by simp [mkCube2]
@[simp] theorem mkCube2_110 (ω a1 a2 a3 a4 a5 a6 a7 a8 : ℂ) :
    mkCube2 ω a1 a2 a3 a4 a5 a6 a7 a8 1 1 0 = a4 := by simp [mkCube2]
@[simp] theorem mkCube2_001 (ω a1 a2 a3 a4 a5 a6 a7 a8 : ℂ) :
    mkCube2 ω a1 a2 a3 a4 a5 a6 a7 a8 0 0 1 = a5 := by simp [mkCube2]
@[simp] theorem mkCube2_011 (ω a1 a2 a3 a4 a5 a6 a7 a8 : ℂ) :
    mkCube2 ω a1 a2 a3 a4 a5 a6 a7 a8 0 1 1 = a6 := by simp [mkCube2]
@[simp] theorem mkCube2_101 (ω a1 a2 a3 a4 a5 a6 a7 a8 : ℂ) :
    mkCube2 ω a1 a2 a3 a4 a5 a6 a7 a8 1 0 1 = a7 := by simp [mkCube2]
@[simp] theorem mkCube2_111 (ω a1 a2 a3 a4 a5 a6 a7 a8 : ℂ) :
    mkCube2 ω a1 a2 a3 a4 a5 a6 a7 a8 1 1 1 = a8 := by simp [mkCube2]

/-- Every element of `CubicOmegaLie ω 2` is reconstructed by `mkCube2` from its 8 entries. -/
theorem eq_mkCube2 {ω : ℂ} (X : CubicOmegaLie ω 2) :
    X = mkCube2 ω (X 0 0 0) (X 0 1 0) (X 1 0 0) (X 1 1 0)
      (X 0 0 1) (X 0 1 1) (X 1 0 1) (X 1 1 1) := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- First unnormalized all-pair traceless cubic matrix `F₁` of order `2`. -/
def cubicF1 (ω : ℂ) : CubicOmegaLie ω 2 := mkCube2 ω 1 0 0 (-1) 0 (-1) (-1) 0
theorem cubicF1_def (ω : ℂ) : cubicF1 ω = mkCube2 ω 1 0 0 (-1) 0 (-1) (-1) 0 := by rfl
@[simp] theorem cubicF1_apply (ω : ℂ) (i j k : Fin 2) :
    cubicF1 ω i j k = mkCube2 ω 1 0 0 (-1) 0 (-1) (-1) 0 i j k := by rfl

/-- Second unnormalized all-pair traceless cubic matrix `F₂` of order `2`. -/
def cubicF2 (ω : ℂ) : CubicOmegaLie ω 2 := mkCube2 ω 0 (-1) (-1) 0 (-1) 0 0 1
theorem cubicF2_def (ω : ℂ) : cubicF2 ω = mkCube2 ω 0 (-1) (-1) 0 (-1) 0 0 1 := by rfl
@[simp] theorem cubicF2_apply (ω : ℂ) (i j k : Fin 2) :
    cubicF2 ω i j k = mkCube2 ω 0 (-1) (-1) 0 (-1) 0 0 1 i j k := by rfl

/-- Characterization of `cubicAllTracelessSubmodule ω 2` as `span {cubicF1 ω, cubicF2 ω}`. -/
theorem mem_cubicAllTracelessSubmodule_two_iff {ω : ℂ} {X : CubicOmegaLie ω 2} :
    X ∈ cubicAllTracelessSubmodule ω 2 ↔ X = X 0 0 0 • cubicF1 ω + X 1 1 1 • cubicF2 ω := by
  rw [mem_cubicAllTracelessSubmodule_iff]
  constructor
  · rintro ⟨h12, h13, h23⟩
    have e110 : X 1 1 0 = -X 0 0 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [Fin.sum_univ_two] using congrFun h12 0)
    have e001 : X 0 0 1 = -X 1 1 1 :=
      eq_neg_of_add_eq_zero_left (by simpa [Fin.sum_univ_two] using congrFun h12 1)
    have e101 : X 1 0 1 = -X 0 0 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [Fin.sum_univ_two] using congrFun h13 0)
    have e010 : X 0 1 0 = -X 1 1 1 :=
      eq_neg_of_add_eq_zero_left (by simpa [Fin.sum_univ_two] using congrFun h13 1)
    have e011 : X 0 1 1 = -X 0 0 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [Fin.sum_univ_two] using congrFun h23 0)
    have e100 : X 1 0 0 = -X 1 1 1 :=
      eq_neg_of_add_eq_zero_left (by simpa [Fin.sum_univ_two] using congrFun h23 1)
    ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [e110, e001, e101, e010, e011, e100]
  · intro hX
    refine ⟨funext fun k ↦ ?_, funext fun j ↦ ?_, funext fun i ↦ ?_⟩
    · fin_cases k <;> (rw [cubicTrace12_apply, Fin.sum_univ_two, hX]; simp)
    · fin_cases j <;> (rw [cubicTrace13_apply, Fin.sum_univ_two, hX]; simp)
    · fin_cases i <;> (rw [cubicTrace23_apply, Fin.sum_univ_two, hX]; simp)

private theorem cubicMul_mem_allTraceless_two (ω : ℂ) {X Y Z : CubicOmegaLie ω 2}
    (hX : X ∈ cubicAllTracelessSubmodule ω 2) (hY : Y ∈ cubicAllTracelessSubmodule ω 2)
    (hZ : Z ∈ cubicAllTracelessSubmodule ω 2) :
    (toCubicMatrix ω 2).symm
      (cubicMul (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 Y) (toCubicMatrix ω 2 Z)) ∈
      cubicAllTracelessSubmodule ω 2 := by
  have eX := mem_cubicAllTracelessSubmodule_two_iff.mp hX
  have eY := mem_cubicAllTracelessSubmodule_two_iff.mp hY
  have eZ := mem_cubicAllTracelessSubmodule_two_iff.mp hZ
  rw [mem_cubicAllTracelessSubmodule_iff]
  refine ⟨funext fun k ↦ ?_, funext fun j ↦ ?_, funext fun i ↦ ?_⟩ <;>
  · first | fin_cases k | fin_cases j | fin_cases i
    all_goals
      simp only [cubicTrace12_apply, cubicTrace13_apply, cubicTrace23_apply,
        toCubicMatrix_symm_apply, cubicMul_apply, Fin.sum_univ_two, toCubicMatrix_apply,
        Pi.zero_apply]
      conv_lhs => rw [eX, eY, eZ]; simp; ring

/-- For every `r ≤ 2` and any `ω : ℂ`, `cubicAllTracelessSubmodule ω r` is closed under
`Ternar.br`. -/
theorem isTernarySubalgebra_cubicAllTracelessSubmodule_of_le_two (ω : ℂ) {r : ℕ} (hr : r ≤ 2) :
    IsTernarySubalgebra (cubicAllTracelessSubmodule ω r) := by
  rw [isTernarySubalgebra_iff]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · intro X Y Z _ _ _
    have h0 : Ternar.br X Y Z = 0 := CubicOmegaLie.ext fun i ↦ Fin.elim0 i
    rw [h0]; exact Submodule.zero_mem _
  · intro X Y Z hX _ _
    have hX0 : X = 0 := by
      have h12 := (mem_cubicAllTracelessSubmodule_iff.mp hX).1
      ext i j k; fin_cases i; fin_cases j; fin_cases k; simpa using congrFun h12 0
    have hbr0 : Ternar.br (0 : CubicOmegaLie ω 1) Y Z = 0 := by
      simpa using CubicOmegaLie.br_smul_left 0 (0 : CubicOmegaLie ω 1) Y Z
    rw [hX0, hbr0]; exact Submodule.zero_mem _
  · intro X Y Z hX hY hZ
    let M (A B C : CubicOmegaLie ω 2) : CubicOmegaLie ω 2 :=
      (toCubicMatrix ω 2).symm (cubicMul (toCubicMatrix ω 2 A) (toCubicMatrix ω 2 B)
        (toCubicMatrix ω 2 C))
    have hbr : Ternar.br X Y Z =
        M X Y Z + ω • M Y Z X + star ω • M Z X Y + M Z Y X + ω • M X Z Y + star ω • M Y X Z :=
      (toCubicMatrix ω 2).injective <| by
        let _ := cubicMulTernar 2
        simp [M, omegaCommutator_apply, cubicMulTernar_br]; abel
    rw [hbr]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (cubicMul_mem_allTraceless_two ω hX hY hZ)
        (Submodule.smul_mem _ _ (cubicMul_mem_allTraceless_two ω hY hZ hX)))
        (Submodule.smul_mem _ _ (cubicMul_mem_allTraceless_two ω hZ hX hY)))
      (cubicMul_mem_allTraceless_two ω hZ hY hX))
      (Submodule.smul_mem _ _ (cubicMul_mem_allTraceless_two ω hX hZ hY)))
      (Submodule.smul_mem _ _ (cubicMul_mem_allTraceless_two ω hY hX hZ))

/-- Sharp characterization of Proposition 5: for a primitive cube root of unity `ω : ℂ`,
`cubicAllTracelessSubmodule ω r` is a ternary `ω`-Lie subalgebra iff `r ≤ 2`. -/
theorem isTernarySubalgebra_cubicAllTracelessSubmodule_iff {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (r : ℕ) : IsTernarySubalgebra (cubicAllTracelessSubmodule ω r) ↔ r ≤ 2 :=
  ⟨fun h ↦ by_contra fun hle ↦
    not_isTernarySubalgebra_cubicAllTracelessSubmodule_of_three_le hω (by omega) h,
   isTernarySubalgebra_cubicAllTracelessSubmodule_of_le_two ω⟩

/-- The adapted 8-element basis `G₁, …, G₈` (0-indexed `0..7`) of `CubicOmegaLie ω 2`. -/
noncomputable def cubicG (ω : ℂ) : Fin 8 → CubicOmegaLie ω 2
  | 0 => -(Complex.I * (Real.sqrt 2 : ℂ) / 4) • cubicF1 ω
  | 1 => -(Complex.I * (Real.sqrt 2 : ℂ) / 4) • cubicF2 ω
  | 2 => mkCube2 ω 0 (-Complex.I) (-Complex.I / 2) 0 0 0 0 0
  | 3 => mkCube2 ω 0 (-1) (1 / 2) 0 0 0 0 0
  | 4 => mkCube2 ω 0 0 0 0 0 (-Complex.I) (-Complex.I / 2) 0
  | 5 => mkCube2 ω 0 0 0 0 0 (-1) (1 / 2) 0
  | 6 => mkCube2 ω 1 0 0 0 0 0 0 0
  | 7 => mkCube2 ω 0 0 0 0 0 0 0 1

theorem cubicG_zero (ω : ℂ) :
    cubicG ω 0 = -(Complex.I * (Real.sqrt 2 : ℂ) / 4) • cubicF1 ω := by rfl
theorem cubicG_one (ω : ℂ) :
    cubicG ω 1 = -(Complex.I * (Real.sqrt 2 : ℂ) / 4) • cubicF2 ω := by rfl
theorem cubicG_two (ω : ℂ) :
    cubicG ω 2 = mkCube2 ω 0 (-Complex.I) (-Complex.I / 2) 0 0 0 0 0 := by rfl
theorem cubicG_three (ω : ℂ) : cubicG ω 3 = mkCube2 ω 0 (-1) (1 / 2) 0 0 0 0 0 := by rfl
theorem cubicG_four (ω : ℂ) :
    cubicG ω 4 = mkCube2 ω 0 0 0 0 0 (-Complex.I) (-Complex.I / 2) 0 := by rfl
theorem cubicG_five (ω : ℂ) : cubicG ω 5 = mkCube2 ω 0 0 0 0 0 (-1) (1 / 2) 0 := by rfl
theorem cubicG_six (ω : ℂ) : cubicG ω 6 = mkCube2 ω 1 0 0 0 0 0 0 0 := by rfl
theorem cubicG_seven (ω : ℂ) : cubicG ω 7 = mkCube2 ω 0 0 0 0 0 0 0 1 := by rfl

@[simp] theorem cubicG_apply_zero (ω : ℂ) (i j k : Fin 2) :
    cubicG ω 0 i j k = -(Complex.I * (Real.sqrt 2 : ℂ) / 4) * cubicF1 ω i j k := by rfl
@[simp] theorem cubicG_apply_one (ω : ℂ) (i j k : Fin 2) :
    cubicG ω 1 i j k = -(Complex.I * (Real.sqrt 2 : ℂ) / 4) * cubicF2 ω i j k := by rfl
@[simp] theorem cubicG_apply_two (ω : ℂ) (i j k : Fin 2) :
    cubicG ω 2 i j k = mkCube2 ω 0 (-Complex.I) (-Complex.I / 2) 0 0 0 0 0 i j k := by rfl
@[simp] theorem cubicG_apply_three (ω : ℂ) (i j k : Fin 2) :
    cubicG ω 3 i j k = mkCube2 ω 0 (-1) (1 / 2) 0 0 0 0 0 i j k := by rfl
@[simp] theorem cubicG_apply_four (ω : ℂ) (i j k : Fin 2) :
    cubicG ω 4 i j k = mkCube2 ω 0 0 0 0 0 (-Complex.I) (-Complex.I / 2) 0 i j k := by rfl
@[simp] theorem cubicG_apply_five (ω : ℂ) (i j k : Fin 2) :
    cubicG ω 5 i j k = mkCube2 ω 0 0 0 0 0 (-1) (1 / 2) 0 i j k := by rfl
@[simp] theorem cubicG_apply_six (ω : ℂ) (i j k : Fin 2) :
    cubicG ω 6 i j k = mkCube2 ω 1 0 0 0 0 0 0 0 i j k := by rfl
@[simp] theorem cubicG_apply_seven (ω : ℂ) (i j k : Fin 2) :
    cubicG ω 7 i j k = mkCube2 ω 0 0 0 0 0 0 0 1 i j k := by rfl

private theorem csqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [sq]; norm_cast; exact Real.mul_self_sqrt (by norm_num)

private noncomputable def cubicGCoordsFun (ω : ℂ) (X : CubicOmegaLie ω 2) : Fin 8 → ℂ
  | 0 => -2 * Complex.I * (Real.sqrt 2 : ℂ) * X 1 1 0
  | 1 => -2 * Complex.I * (Real.sqrt 2 : ℂ) * X 0 0 1
  | 2 => (Complex.I / 2) * (X 0 1 0 + 2 * X 1 0 0 - 3 * X 0 0 1)
  | 3 => (1 / 2 : ℂ) * (-X 0 1 0 + 2 * X 1 0 0 - X 0 0 1)
  | 4 => (Complex.I / 2) * (X 0 1 1 + 2 * X 1 0 1 - 3 * X 1 1 0)
  | 5 => (1 / 2 : ℂ) * (-X 0 1 1 + 2 * X 1 0 1 - X 1 1 0)
  | 6 => X 0 0 0 + X 1 1 0
  | 7 => X 0 0 1 + X 1 1 1

private noncomputable def cubicGLinearEquivFun (ω : ℂ) : CubicOmegaLie ω 2 ≃ₗ[ℂ] (Fin 8 → ℂ) where
  toFun := cubicGCoordsFun ω
  invFun c := ∑ m : Fin 8, c m • cubicG ω m
  map_add' _ _ := by funext m; fin_cases m <;> (simp [cubicGCoordsFun]; ring)
  map_smul' _ _ := by funext m; fin_cases m <;> (simp [cubicGCoordsFun]; ring)
  left_inv X := by
    ext i j k; rw [CubicOmegaLie.sum_apply, Fin.sum_univ_eight]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      · simp [cubicGCoordsFun]; ring_nf; simp only [Complex.I_sq, csqrt2_sq]; ring
  right_inv c := by
    funext m; fin_cases m
    all_goals simp [Fin.sum_univ_eight, cubicGCoordsFun]
    all_goals ring_nf
    all_goals simp only [Complex.I_sq, csqrt2_sq]
    all_goals ring

/-- The `Module.Basis (Fin 8) ℂ (CubicOmegaLie ω 2)` formed by `G₁, …, G₈` (`cubicG ω 0..7`). -/
noncomputable def cubicGBasis (ω : ℂ) : Module.Basis (Fin 8) ℂ (CubicOmegaLie ω 2) :=
  Module.Basis.ofRepr
    ((cubicGLinearEquivFun ω).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 8)).symm)

private theorem coe_ofRepr_single {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (e : V ≃ₗ[ℂ] (Fin n → ℂ)) (v : Fin n → V)
    (he : ⇑e.symm = fun c ↦ ∑ j : Fin n, c j • v j) (i : Fin n) :
    Module.Basis.ofRepr (e.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).symm) i = v i := by
  rw [Module.Basis.coe_ofRepr]
  change e.symm (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n) (Finsupp.single i 1)) = v i
  rw [he]; dsimp only; rw [Finset.sum_eq_single i]
  · simp [Finsupp.linearEquivFunOnFinite_apply]
  · intro j _ hji; simp [Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_eq_of_ne hji]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

@[simp] theorem cubicGBasis_apply (ω : ℂ) (m : Fin 8) : cubicGBasis ω m = cubicG ω m :=
  coe_ofRepr_single (cubicGLinearEquivFun ω) (cubicG ω) rfl m

private theorem cubicGBasis_repr_eq (ω : ℂ) (X : CubicOmegaLie ω 2) (m : Fin 8) :
    (cubicGBasis ω).repr X m = cubicGCoordsFun ω X m := by
  change ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 8)).symm (cubicGLinearEquivFun ω X)) m = _
  rw [Finsupp.linearEquivFunOnFinite_symm_apply]; rfl

@[simp] theorem cubicGBasis_repr_zero (ω : ℂ) (X : CubicOmegaLie ω 2) :
    (cubicGBasis ω).repr X 0 = -2 * Complex.I * (Real.sqrt 2 : ℂ) * X 1 1 0 :=
  cubicGBasis_repr_eq ω X 0
@[simp] theorem cubicGBasis_repr_one (ω : ℂ) (X : CubicOmegaLie ω 2) :
    (cubicGBasis ω).repr X 1 = -2 * Complex.I * (Real.sqrt 2 : ℂ) * X 0 0 1 :=
  cubicGBasis_repr_eq ω X 1
@[simp] theorem cubicGBasis_repr_two (ω : ℂ) (X : CubicOmegaLie ω 2) :
    (cubicGBasis ω).repr X 2 = (Complex.I / 2) * (X 0 1 0 + 2 * X 1 0 0 - 3 * X 0 0 1) :=
  cubicGBasis_repr_eq ω X 2
@[simp] theorem cubicGBasis_repr_three (ω : ℂ) (X : CubicOmegaLie ω 2) :
    (cubicGBasis ω).repr X 3 = (1 / 2 : ℂ) * (-X 0 1 0 + 2 * X 1 0 0 - X 0 0 1) :=
  cubicGBasis_repr_eq ω X 3
@[simp] theorem cubicGBasis_repr_four (ω : ℂ) (X : CubicOmegaLie ω 2) :
    (cubicGBasis ω).repr X 4 = (Complex.I / 2) * (X 0 1 1 + 2 * X 1 0 1 - 3 * X 1 1 0) :=
  cubicGBasis_repr_eq ω X 4
@[simp] theorem cubicGBasis_repr_five (ω : ℂ) (X : CubicOmegaLie ω 2) :
    (cubicGBasis ω).repr X 5 = (1 / 2 : ℂ) * (-X 0 1 1 + 2 * X 1 0 1 - X 1 1 0) :=
  cubicGBasis_repr_eq ω X 5
@[simp] theorem cubicGBasis_repr_six (ω : ℂ) (X : CubicOmegaLie ω 2) :
    (cubicGBasis ω).repr X 6 = X 0 0 0 + X 1 1 0 := cubicGBasis_repr_eq ω X 6
@[simp] theorem cubicGBasis_repr_seven (ω : ℂ) (X : CubicOmegaLie ω 2) :
    (cubicGBasis ω).repr X 7 = X 0 0 1 + X 1 1 1 := cubicGBasis_repr_eq ω X 7

/-- The 6-dimensional subalgebra `𝔗₀` of order-`2` cubic matrices with zero `(1, 2)`-trace. -/
abbrev cubicT0 (ω : ℂ) : TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2) :=
  cubicTraceless12Subalgebra ω 2

/-- The 2-dimensional subalgebra `𝔗₁` of order-`2` cubic matrices with zero trace with respect to
every pair of indices. -/
def cubicT1 (ω : ℂ) : TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2) :=
  TernaryOmegaLieSubalgebra.ofSubmodule (cubicAllTracelessSubmodule ω 2)
    (isTernarySubalgebra_cubicAllTracelessSubmodule_of_le_two ω (by decide))

@[simp] theorem toSubmodule_cubicT1 (ω : ℂ) :
    (cubicT1 ω).toSubmodule = cubicAllTracelessSubmodule ω 2 := by simp [cubicT1]

@[simp] theorem mem_cubicT1_iff {ω : ℂ} {X : CubicOmegaLie ω 2} :
    X ∈ cubicT1 ω ↔ cubicTrace12 X = 0 ∧ cubicTrace13 X = 0 ∧ cubicTrace23 X = 0 := by
  rw [cubicT1, TernaryOmegaLieSubalgebra.mem_ofSubmodule, mem_cubicAllTracelessSubmodule_iff]

/-- Subalgebra inclusion `𝔗₁ ⊆ 𝔗₀` (`cubicT1 ω ≤ cubicT0 ω`). -/
theorem cubicT1_le_cubicT0 (ω : ℂ) : (cubicT1 ω).toSubmodule ≤ (cubicT0 ω).toSubmodule :=
  fun _ hX ↦ by
    rw [TernaryOmegaLieSubalgebra.mem_toSubmodule] at hX ⊢
    exact mem_cubicTraceless12Subalgebra_iff.mpr (mem_cubicT1_iff.mp hX).1

/-- Membership in `cubicT0 ω` is equivalent to vanishing of the `G₇` and `G₈` coordinates. -/
theorem mem_cubicT0_iff_repr {ω : ℂ} {X : CubicOmegaLie ω 2} :
    X ∈ cubicT0 ω ↔ (cubicGBasis ω).repr X 6 = 0 ∧ (cubicGBasis ω).repr X 7 = 0 := by
  rw [mem_cubicTraceless12Subalgebra_iff, cubicTrace12_two_eq]
  refine ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩, ?_⟩
  rintro ⟨h6, h7⟩; funext k; fin_cases k
  · simpa using h6
  · simpa using h7

private theorem toSubmodule_eq_span_prefix {k : ℕ} (ω : ℂ)
    (S : TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2))
    (hmem : ∀ X : CubicOmegaLie ω 2, X ∈ S ↔ ∀ m : Fin 8, k ≤ m.val → (cubicGBasis ω).repr X m = 0)
    (T : Set (Fin 8)) (hT : T = {m : Fin 8 | m.val < k}) :
    S.toSubmodule = Submodule.span ℂ (cubicG ω '' T) := by
  subst hT; apply le_antisymm
  · intro X hX
    have hm := (hmem X).mp (TernaryOmegaLieSubalgebra.mem_toSubmodule.mp hX)
    rw [← (cubicGBasis ω).sum_repr X]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hlt : m.val < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hlt, (cubicGBasis_apply ω m).symm⟩)
    · rw [hm m (by omega), zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨m, hm : m.val < k, rfl⟩
    rw [SetLike.mem_coe, TernaryOmegaLieSubalgebra.mem_toSubmodule, hmem]
    intro n hn; rw [← cubicGBasis_apply, Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne (fun heq ↦ by omega)

private theorem mem_cubicT0_iff_forall_repr (ω : ℂ) (X : CubicOmegaLie ω 2) :
    X ∈ cubicT0 ω ↔ ∀ m : Fin 8, 6 ≤ m.val → (cubicGBasis ω).repr X m = 0 := by
  rw [mem_cubicT0_iff_repr]
  exact ⟨fun ⟨h6, h7⟩ m hm ↦ by rcases (by omega : m = 6 ∨ m = 7) with rfl | rfl <;> assumption,
    fun h ↦ ⟨h 6 (by decide), h 7 (by decide)⟩⟩

/-- The underlying subspace of `cubicT0 ω` (`𝔗₀`) is spanned by `G₁, …, G₆` (`0..5`). -/
theorem toSubmodule_cubicT0_eq_span (ω : ℂ) :
    (cubicT0 ω).toSubmodule =
      Submodule.span ℂ (cubicG ω '' ({0, 1, 2, 3, 4, 5} : Set (Fin 8))) :=
  toSubmodule_eq_span_prefix ω (cubicT0 ω) (mem_cubicT0_iff_forall_repr ω) _
    (Set.ext fun m ↦ by fin_cases m <;> decide)

/-- Membership in `cubicT1 ω` is equivalent to vanishing of coordinates `2..7` in `cubicGBasis`. -/
theorem mem_cubicT1_iff_repr {ω : ℂ} {X : CubicOmegaLie ω 2} :
    X ∈ cubicT1 ω ↔ ∀ m : Fin 8, 2 ≤ m.val → (cubicGBasis ω).repr X m = 0 := by
  rw [mem_cubicT1_iff, ← mem_cubicAllTracelessSubmodule_iff, mem_cubicAllTracelessSubmodule_two_iff]
  constructor
  · intro hX m hm
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> (conv_lhs => rw [hX]; simp; ring)
  · intro hm
    have hsum := (cubicGBasis ω).sum_repr X
    rw [Fin.sum_univ_eight, hm 2 (by decide), hm 3 (by decide), hm 4 (by decide),
      hm 5 (by decide), hm 6 (by decide), hm 7 (by decide)] at hsum
    simp only [zero_smul, add_zero, cubicGBasis_apply, cubicG_zero, cubicG_one, smul_smul] at hsum
    have e110 : X 1 1 0 = -X 0 0 0 := eq_neg_of_add_eq_zero_right (by simpa using hm 6 (by decide))
    have e001 : X 0 0 1 = -X 1 1 1 := eq_neg_of_add_eq_zero_left (by simpa using hm 7 (by decide))
    have h0 : (-2 * Complex.I * (Real.sqrt 2 : ℂ) * X 1 1 0) *
        -(Complex.I * (Real.sqrt 2 : ℂ) / 4) = X 0 0 0 := by
      rw [e110]; ring_nf; rw [Complex.I_sq, csqrt2_sq]; ring
    have h1 : (-2 * Complex.I * (Real.sqrt 2 : ℂ) * X 0 0 1) *
        -(Complex.I * (Real.sqrt 2 : ℂ) / 4) = X 1 1 1 := by
      rw [e001]; ring_nf; rw [Complex.I_sq, csqrt2_sq]; ring
    rw [cubicGBasis_repr_zero, cubicGBasis_repr_one, h0, h1] at hsum; exact hsum.symm

/-- The underlying subspace of `cubicT1 ω` (`𝔗₁`) is spanned by `G₁, G₂` (`cubicG ω 0` and
`cubicG ω 1`). -/
theorem toSubmodule_cubicT1_eq_span (ω : ℂ) :
    (cubicT1 ω).toSubmodule = Submodule.span ℂ {cubicG ω 0, cubicG ω 1} := by
  have himg : {cubicG ω 0, cubicG ω 1} = cubicG ω '' ({0, 1} : Set (Fin 8)) := by
    ext x; simp
  rw [himg]
  exact toSubmodule_eq_span_prefix ω (cubicT1 ω) (fun _ ↦ mem_cubicT1_iff_repr) _
    (Set.ext fun m ↦ by fin_cases m <;> decide)

@[simp] private theorem subalg_coe_add {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [Ternar L] (S : TernaryOmegaLieSubalgebra ω L) (x y : S) :
    ((x + y : S) : L) = (x : L) + (y : L) := by rfl
@[simp] private theorem subalg_coe_smul {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [Ternar L] (S : TernaryOmegaLieSubalgebra ω L) (c : ℂ) (x : S) :
    ((c • x : S) : L) = c • (x : L) := by rfl

private theorem repr_sum_cubicG {k : ℕ} (hk : k ≤ 8) (ω : ℂ) (c : Fin k → ℂ) (m : Fin 8) :
    (cubicGBasis ω).repr (∑ i : Fin k, c i • cubicG ω (Fin.castLE hk i)) m =
      ∑ i : Fin k, c i * Finsupp.single (Fin.castLE hk i) (1 : ℂ) m := by
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
    simp [← cubicGBasis_apply, Module.Basis.repr_self]

private noncomputable def cubicSubalgEquivFun {k : ℕ} (hk : k ≤ 8)
    (S : (ω : ℂ) → TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2))
    (hmem : ∀ (ω : ℂ) (X : CubicOmegaLie ω 2),
      X ∈ S ω ↔ ∀ m : Fin 8, k ≤ m.val → (cubicGBasis ω).repr X m = 0)
    (ω : ℂ) : S ω ≃ₗ[ℂ] (Fin k → ℂ) where
  toFun X i := (cubicGBasis ω).repr X.1 (Fin.castLE hk i)
  invFun c := ⟨∑ i : Fin k, c i • cubicG ω (Fin.castLE hk i), (hmem ω _).mpr fun m hm ↦ by
    rw [repr_sum_cubicG hk ω c m]
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [Finsupp.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega),
        mul_zero]⟩
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp
  left_inv := fun ⟨X, hX⟩ ↦ Subtype.ext <| by
    have hm := (hmem ω X).mp hX
    change (∑ i : Fin k, (cubicGBasis ω).repr X (Fin.castLE hk i) • cubicG ω (Fin.castLE hk i)) =
      X
    calc
      (∑ i : Fin k, (cubicGBasis ω).repr X (Fin.castLE hk i) • cubicG ω (Fin.castLE hk i)) =
          ∑ m ∈ Finset.image (Fin.castLE hk) Finset.univ,
            (cubicGBasis ω).repr X m • cubicGBasis ω m := by
        rw [Finset.sum_image fun a _ b _ h ↦ Fin.castLE_injective hk h]; simp
      _ = ∑ m : Fin 8, (cubicGBasis ω).repr X m • cubicGBasis ω m := by
        refine Finset.sum_subset (Finset.subset_univ _) fun m _ hnm ↦ ?_
        by_cases hlt : m.val < k
        · exact absurd (Finset.mem_image.mpr ⟨(⟨m.val, hlt⟩ : Fin k), Finset.mem_univ _, rfl⟩) hnm
        · rw [hm m (by omega), zero_smul]
      _ = X := (cubicGBasis ω).sum_repr X
  right_inv c := funext fun i ↦ by
    change (cubicGBasis ω).repr (∑ j : Fin k, c j • cubicG ω (Fin.castLE hk j))
      (Fin.castLE hk i) = c i
    rw [repr_sum_cubicG hk ω c (Fin.castLE hk i), Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Finsupp.single_eq_of_ne (fun h ↦ hji.symm (Fin.castLE_injective hk h)), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Explicit `Fin 6`-indexed basis `G₁, …, G₆` of the subalgebra `cubicT0 ω` (`𝔗₀`). -/
noncomputable def cubicT0Basis (ω : ℂ) : Module.Basis (Fin 6) ℂ (cubicT0 ω) :=
  Module.Basis.ofRepr ((cubicSubalgEquivFun (by decide) cubicT0 mem_cubicT0_iff_forall_repr ω).trans
    (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 6)).symm)

@[simp] theorem coe_cubicT0Basis (ω : ℂ) (i : Fin 6) :
    ((cubicT0Basis ω i : cubicT0 ω) : CubicOmegaLie ω 2) = cubicG ω (Fin.castLE (by decide) i) :=
  congrArg Subtype.val (coe_ofRepr_single
    (cubicSubalgEquivFun (by decide) cubicT0 mem_cubicT0_iff_forall_repr ω)
    (fun j ↦ ⟨cubicG ω (Fin.castLE (by decide) j), by
      rw [mem_cubicT0_iff_forall_repr]
      intro m hm; rw [← cubicGBasis_apply, Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)⟩)
    rfl i)

/-- The subalgebra `cubicT0 ω` (`𝔗₀`) has dimension `6`. -/
theorem finrank_cubicT0 (ω : ℂ) : Module.finrank ℂ (cubicT0 ω) = 6 := by
  rw [Module.finrank_eq_card_basis (cubicT0Basis ω), Fintype.card_fin]

/-- Explicit `Fin 2`-indexed basis `G₁, G₂` of the subalgebra `cubicT1 ω` (`𝔗₁`). -/
noncomputable def cubicT1Basis (ω : ℂ) : Module.Basis (Fin 2) ℂ (cubicT1 ω) :=
  Module.Basis.ofRepr
    ((cubicSubalgEquivFun (by decide) cubicT1 (fun _ _ ↦ mem_cubicT1_iff_repr) ω).trans
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 2)).symm)

@[simp] theorem coe_cubicT1Basis (ω : ℂ) (i : Fin 2) :
    ((cubicT1Basis ω i : cubicT1 ω) : CubicOmegaLie ω 2) = cubicG ω (Fin.castLE (by decide) i) :=
  congrArg Subtype.val (coe_ofRepr_single
    (cubicSubalgEquivFun (by decide) cubicT1 (fun _ _ ↦ mem_cubicT1_iff_repr) ω)
    (fun j ↦ ⟨cubicG ω (Fin.castLE (by decide) j), by
      rw [mem_cubicT1_iff_repr]
      intro m hm; rw [← cubicGBasis_apply, Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)⟩)
    rfl i)

/-- The subalgebra `cubicT1 ω` (`𝔗₁`) has dimension `2`. -/
theorem finrank_cubicT1 (ω : ℂ) : Module.finrank ℂ (cubicT1 ω) = 2 := by
  rw [Module.finrank_eq_card_basis (cubicT1Basis ω), Fintype.card_fin]

/-- Strict subalgebra chain `𝔗₁ < 𝔗₀ < 𝔐ᶜ₂` on `CubicOmegaLie ω 2`. -/
theorem cubicT1_lt_cubicT0_lt_top (ω : ℂ) :
    (cubicT1 ω).toSubmodule < (cubicT0 ω).toSubmodule ∧ (cubicT0 ω).toSubmodule < ⊤ := by
  have hdim0 : Module.finrank ℂ (cubicT0 ω).toSubmodule = 6 := finrank_cubicT0 ω
  have hdim1 : Module.finrank ℂ (cubicT1 ω).toSubmodule = 2 := finrank_cubicT1 ω
  refine ⟨lt_of_le_of_ne (cubicT1_le_cubicT0 ω) fun h ↦ ?_, lt_of_le_of_ne le_top fun h ↦ ?_⟩
  · have heq := congrArg (fun M : Submodule ℂ (CubicOmegaLie ω 2) ↦ Module.finrank ℂ M) h
    rw [hdim1, hdim0] at heq; omega
  · have heq := congrArg (fun M : Submodule ℂ (CubicOmegaLie ω 2) ↦ Module.finrank ℂ M) h
    rw [hdim0, finrank_top, finrank_cubicOmegaLie_two] at heq; omega

end Papers.arxiv_2510_23433
