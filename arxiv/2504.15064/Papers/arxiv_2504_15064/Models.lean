module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Bouzid Mosbahi, "Matrix
   Representations of Derivations for Low-Dimensional Mock-Lie Algebras", arXiv:2504.15064,
   https://arxiv.org/abs/2504.15064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2504_15064.Preliminaries

open scoped NonUnitalAlgEquiv

/-!
# Table 1 Low-Dimensional Mock-Lie Algebra Models and Invariants

Formalizes the explicit Mock-Lie algebras of dimension `≤ 4` listed in Table 1 of
`arXiv:2504.15064` via canonical `LinearMap.BilinAlg` carriers on `Fin n → R`:

- Abelian algebras `AbelianMockLie R n` (`A_{0,1}`, `A_{0,1} ⊕ A_{0,1}`,
  `A_{0,1} ⊕ A_{0,1} ⊕ A_{0,1}`, `A_{0,1}^4` for `n = 1, 2, 3, 4`);
- Dimension `2`: `AlgA12 R` (`e₁ * e₁ = e₂`);
- Dimension `3`: `AlgA12AddA01 R` (`e₁ * e₁ = e₂`) and `AlgA13 R` (`e₁ * e₁ = e₂, e₃ * e₃ = e₂`);
- Dimension `4`: `AlgA12AddA01Sq R` (`e₁ * e₁ = e₂`), `AlgA13AddA01 R`
  (`e₁ * e₁ = e₂, e₃ * e₃ = e₂`), `AlgA12AddA12 R` (`e₁ * e₁ = e₂, e₃ * e₃ = e₄`), `AlgA14 R`
  (`e₁ * e₁ = e₂, e₁ * e₃ = e₃ * e₁ = e₄`), and `AlgA24 R`
  (`e₁ * e₁ = e₂, e₃ * e₄ = e₄ * e₃ = e₂`).

Proves that every model is a two-step nilpotent Mock-Lie algebra over any commutative ring `R`,
establishes standard bases and `Module.finrank` formulas, and proves pairwise non-isomorphism of
the distinct Table 1 models in each dimension over any field `F`.

## Main declarations

- `Papers.arxiv_2504_15064.stdBasis`, `Papers.arxiv_2504_15064.equivBilinAlgOfBasis`: standard
  ordered basis on `LinearMap.BilinAlg mul` and algebra-equivalence builder from structure
  constants.
- `Papers.arxiv_2504_15064.AbelianMockLie`, `AlgA12`, `AlgA12AddA01`, `AlgA13`,
  `AlgA12AddA01Sq`, `AlgA13AddA01`, `AlgA12AddA12`, `AlgA14`, `AlgA24`: explicit Table 1
  Mock-Lie algebras, their `isMockLieAlg_*` theorems, and pairwise `not_equiv_*` results.

## Source correspondence

- `main.tex`: Table 1 (`main.tex:243-263`) and exclusion of
  zero-product algebras (`main.tex:265`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15064

section StandardBasis

/-- The canonical ordered `R`-basis `{e_0, ..., e_{n-1}}` of `LinearMap.BilinAlg mul` induced
from `Pi.basisFun R (Fin n)`. -/
noncomputable def stdBasis (R : Type*) [CommRing R] {n : ℕ}
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) :
    Module.Basis (Fin n) R (LinearMap.BilinAlg mul) :=
  (Pi.basisFun R (Fin n)).map (LinearMap.toBilinAlg mul)

@[simp] theorem stdBasis_val (R : Type*) [CommRing R] {n : ℕ}
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) (i : Fin n) :
    (stdBasis R mul i).val = Pi.single i (1 : R) := by
  simp only [stdBasis, Module.Basis.map_apply, Pi.basisFun_apply, LinearMap.toBilinAlg_val]

@[simp] theorem stdBasis_repr_apply (R : Type*) [CommRing R] {n : ℕ}
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
    (x : LinearMap.BilinAlg mul) (i : Fin n) :
    (stdBasis R mul).repr x i = x.val i := by
  simp only [stdBasis, Module.Basis.map_repr, LinearEquiv.trans_apply]
  exact Pi.basisFun_repr R (Fin n) ((LinearMap.toBilinAlg mul).symm x) i

/-- Dimension of `LinearMap.BilinAlg mul` over any field `F` is `n`. -/
theorem finrank_bilinAlg (F : Type*) [Field F] {n : ℕ}
    (mul : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) :
    Module.finrank F (LinearMap.BilinAlg mul) = n := by
  rw [Module.finrank_eq_card_basis (stdBasis F mul), Fintype.card_fin]

/-- Construct a non-unital `R`-algebra equivalence `L ≃ₙₐ[R] LinearMap.BilinAlg mul` from a basis
`b` of `L` whose structure constants match `mul`. -/
noncomputable def equivBilinAlgOfBasis {R L : Type*} [CommRing R] [NonUnitalNonAssocRing L]
    [Module R L] [IsScalarTower R L L] [SMulCommClass R L L] {n : ℕ}
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
    (b : Module.Basis (Fin n) R L)
    (hmul : ∀ i j k : Fin n, b.repr (b i * b j) k = mul (Pi.single i 1) (Pi.single j 1) k) :
    L ≃ₙₐ[R] LinearMap.BilinAlg mul :=
  nonUnitalAlgEquivOfLinearEquiv (b.equiv (stdBasis R mul) (Equiv.refl (Fin n))) fun x y ↦ by
    let e := b.equiv (stdBasis R mul) (Equiv.refl (Fin n))
    let f₁ : L →ₗ[R] L →ₗ[R] LinearMap.BilinAlg mul :=
      { toFun := fun u ↦
          { toFun := fun v ↦ e (u * v)
            map_add' := fun v₁ v₂ ↦ by rw [mul_add, map_add]
            map_smul' := fun r v ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
        map_add' := fun u₁ u₂ ↦ by
          ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, map_add]
        map_smul' := fun r u ↦ by
          ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_mul_assoc,
            map_smul, RingHom.id_apply] }
    let f₂ : L →ₗ[R] L →ₗ[R] LinearMap.BilinAlg mul :=
      { toFun := fun u ↦
          { toFun := fun v ↦ e u * e v
            map_add' := fun v₁ v₂ ↦ by rw [map_add, mul_add]
            map_smul' := fun r v ↦ by rw [map_smul, mul_smul_comm, RingHom.id_apply] }
        map_add' := fun u₁ u₂ ↦ by
          ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]
        map_smul' := fun r u ↦ by
          ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            smul_mul_assoc, RingHom.id_apply] }
    have hf : f₁ = f₂ := b.ext fun i ↦ b.ext fun j ↦ by
      ext k
      change (e (b i * b j)).val k = (e (b i) * e (b j)).val k
      have he_bij : (e (b i * b j)).val k = b.repr (b i * b j) k := by
        rw [← stdBasis_repr_apply R mul]
        have hm := Module.Basis.map_equiv b (stdBasis R mul) (Equiv.refl (Fin n))
        have hr : (stdBasis R mul).repr (e (b i * b j)) =
            (b.map e).repr (e (b i * b j)) := by
          rw [hm, Equiv.refl_symm, Module.Basis.reindex_refl]
        rw [hr, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      have he_rhs : (e (b i) * e (b j)).val k = mul (Pi.single i 1) (Pi.single j 1) k := by
        simp [e, Module.Basis.equiv_apply, LinearMap.BilinAlg.mul_val]
      rw [he_bij, he_rhs]
      exact hmul i j k
    exact congrArg (fun g : L →ₗ[R] L →ₗ[R] LinearMap.BilinAlg mul ↦ g x y) hf

private lemma bilinAlg_sum_val {R ι : Type*} [CommRing R] {n : ℕ}
    {mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (s : Finset ι) (f : ι → LinearMap.BilinAlg mul) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  simpa only [LinearMap.ofBilinAlg_apply] using map_sum (LinearMap.ofBilinAlg mul) f s

/-- Coordinate evaluation of `Matrix.toLin (stdBasis R mul) (stdBasis R mul) M x`. -/
theorem toLin_stdBasis_val {R : Type*} [CommRing R] {n : ℕ}
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
    (M : Matrix (Fin n) (Fin n) R) (x : LinearMap.BilinAlg mul) (k : Fin n) :
    (Matrix.toLin (stdBasis R mul) (stdBasis R mul) M x).val k =
      ∑ j : Fin n, M k j * x.val j := by
  rw [Matrix.toLin_apply, bilinAlg_sum_val, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [Matrix.mulVec, dotProduct]
  · intro i _ hik
    simp [hik.symm]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Explicit coordinate criterion for `M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R mul)`
on `LinearMap.BilinAlg mul`. -/
theorem mem_derivationMatrixSubmodule_stdBasis_iff {R : Type*} [CommRing R] {n : ℕ}
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R mul) ↔
      ∀ i j k : Fin n,
        (∑ t : Fin n, M k t * mul (Pi.single i 1) (Pi.single j 1) t) =
          mul (fun t ↦ M t i) (Pi.single j 1) k + mul (Pi.single i 1) (fun t ↦ M t j) k := by
  rw [mem_derivationMatrixSubmodule_iff_basis_coords]
  have hcol : ∀ t : Fin n, (∑ r : Fin n, M r t • stdBasis R mul r).val = fun s ↦ M s t := by
    intro t
    ext s
    rw [bilinAlg_sum_val, Finset.sum_apply, Finset.sum_eq_single s]
    · simp
    · intro r _ hrs; simp [hrs.symm]
    · intro hs; exact (hs (Finset.mem_univ s)).elim
  refine forall₂_congr fun i j ↦ ?_
  rw [LinearMap.BilinAlg.ext_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [toLin_stdBasis_val]
  simp only [LinearMap.BilinAlg.mul_val, LinearMap.BilinAlg.add_val, Pi.add_apply,
    stdBasis_val, hcol i, hcol j]

end StandardBasis

section Table1Definitions

/-- Zero bilinear multiplication on `Fin n → R` modeling the abelian Mock-Lie algebras
`A_{0,1}^n`. -/
def abelianMul (R : Type*) [CommRing R] (n : ℕ) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) := 0

@[simp] theorem abelianMul_apply (R : Type*) [CommRing R] (n : ℕ) (x y : Fin n → R) (i : Fin n) :
    abelianMul R n x y i = 0 := (rfl)

/-- Abelian `n`-dimensional Mock-Lie algebra (`A_{0,1}`, `A_{0,1}^2`, `A_{0,1}^3`, `A_{0,1}^4`). -/
abbrev AbelianMockLie (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  LinearMap.BilinAlg (abelianMul R n)

/-- Bilinear multiplication on `Fin 2 → R` for `A_{1,2}` (`e₁ * e₁ = e₂`). -/
def a12Mul (R : Type*) [CommRing R] :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp; ring

@[simp] theorem a12Mul_apply (R : Type*) [CommRing R] (x y : Fin 2 → R) (i : Fin 2) :
    a12Mul R x y i = match i with | 0 => 0 | 1 => x 0 * y 0 := (rfl)

/-- Two-dimensional Mock-Lie algebra `A_{1,2}` (`e₁ * e₁ = e₂`). -/
abbrev AlgA12 (R : Type*) [CommRing R] : Type _ := LinearMap.BilinAlg (a12Mul R)

/-- Bilinear multiplication on `Fin 3 → R` for `A_{1,2} ⊕ A_{0,1}` (`e₁ * e₁ = e₂`). -/
def a12AddA01Mul (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp; ring

@[simp] theorem a12AddA01Mul_apply (R : Type*) [CommRing R] (x y : Fin 3 → R) (i : Fin 3) :
    a12AddA01Mul R x y i = match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 := (rfl)

/-- Three-dimensional Mock-Lie algebra `A_{1,2} ⊕ A_{0,1}` (`e₁ * e₁ = e₂`). -/
abbrev AlgA12AddA01 (R : Type*) [CommRing R] : Type _ :=
  LinearMap.BilinAlg (a12AddA01Mul R)

/-- Bilinear multiplication on `Fin 3 → R` for `A_{1,3}` (`e₁ * e₁ = e₂`, `e₃ * e₃ = e₂`). -/
def a13Mul (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 + x 2 * y 2 | 2 => 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp; ring

@[simp] theorem a13Mul_apply (R : Type*) [CommRing R] (x y : Fin 3 → R) (i : Fin 3) :
    a13Mul R x y i = match i with | 0 => 0 | 1 => x 0 * y 0 + x 2 * y 2 | 2 => 0 := (rfl)

/-- Three-dimensional Mock-Lie algebra `A_{1,3}` (`e₁ * e₁ = e₂`, `e₃ * e₃ = e₂`). -/
abbrev AlgA13 (R : Type*) [CommRing R] : Type _ := LinearMap.BilinAlg (a13Mul R)

/-- Bilinear multiplication on `Fin 4 → R` for `A_{1,2} ⊕ A_{0,1}^2` (`e₁ * e₁ = e₂`). -/
def a12AddA01SqMul (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp; ring

@[simp] theorem a12AddA01SqMul_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) (i : Fin 4) :
    a12AddA01SqMul R x y i = match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => 0 := (rfl)

/-- Four-dimensional Mock-Lie algebra `A_{1,2} ⊕ A_{0,1}^2` (`e₁ * e₁ = e₂`). -/
abbrev AlgA12AddA01Sq (R : Type*) [CommRing R] : Type _ :=
  LinearMap.BilinAlg (a12AddA01SqMul R)

/-- Bilinear multiplication on `Fin 4 → R` for `A_{1,3} ⊕ A_{0,1}`
(`e₁ * e₁ = e₂`, `e₃ * e₃ = e₂`). -/
def a13AddA01Mul (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 + x 2 * y 2 | 2 => 0 | 3 => 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp; ring

@[simp] theorem a13AddA01Mul_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) (i : Fin 4) :
    a13AddA01Mul R x y i =
      match i with | 0 => 0 | 1 => x 0 * y 0 + x 2 * y 2 | 2 => 0 | 3 => 0 := (rfl)

/-- Four-dimensional Mock-Lie algebra `A_{1,3} ⊕ A_{0,1}` (`e₁ * e₁ = e₂`, `e₃ * e₃ = e₂`). -/
abbrev AlgA13AddA01 (R : Type*) [CommRing R] : Type _ :=
  LinearMap.BilinAlg (a13AddA01Mul R)

/-- Bilinear multiplication on `Fin 4 → R` for `A_{1,2} ⊕ A_{1,2}`
(`e₁ * e₁ = e₂`, `e₃ * e₃ = e₄`). -/
def a12AddA12Mul (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => x 2 * y 2
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring

@[simp] theorem a12AddA12Mul_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) (i : Fin 4) :
    a12AddA12Mul R x y i =
      match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => x 2 * y 2 := (rfl)

/-- Four-dimensional Mock-Lie algebra `A_{1,2} ⊕ A_{1,2}` (`e₁ * e₁ = e₂`, `e₃ * e₃ = e₄`). -/
abbrev AlgA12AddA12 (R : Type*) [CommRing R] : Type _ :=
  LinearMap.BilinAlg (a12AddA12Mul R)

/-- Bilinear multiplication on `Fin 4 → R` for `A_{1,4}`
(`e₁ * e₁ = e₂`, `e₁ * e₃ = e₃ * e₁ = e₄`). -/
def a14Mul (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun x :=
    { toFun := fun y i ↦
        match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => x 0 * y 2 + x 2 * y 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring

@[simp] theorem a14Mul_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) (i : Fin 4) :
    a14Mul R x y i =
      match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => x 0 * y 2 + x 2 * y 0 := (rfl)

/-- Four-dimensional Mock-Lie algebra `A_{1,4}` (`e₁ * e₁ = e₂`, `e₁ * e₃ = e₃ * e₁ = e₄`). -/
abbrev AlgA14 (R : Type*) [CommRing R] : Type _ := LinearMap.BilinAlg (a14Mul R)

/-- Bilinear multiplication on `Fin 4 → R` for `A_{2,4}`
(`e₁ * e₁ = e₂`, `e₃ * e₄ = e₄ * e₃ = e₂`). -/
def a24Mul (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun x :=
    { toFun := fun y i ↦
        match i with | 0 => 0 | 1 => x 0 * y 0 + x 2 * y 3 + x 3 * y 2 | 2 => 0 | 3 => 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp; ring

@[simp] theorem a24Mul_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) (i : Fin 4) :
    a24Mul R x y i =
      match i with | 0 => 0 | 1 => x 0 * y 0 + x 2 * y 3 + x 3 * y 2 | 2 => 0 | 3 => 0 := (rfl)

/-- Four-dimensional Mock-Lie algebra `A_{2,4}` (`e₁ * e₁ = e₂`, `e₃ * e₄ = e₄ * e₃ = e₂`). -/
abbrev AlgA24 (R : Type*) [CommRing R] : Type _ := LinearMap.BilinAlg (a24Mul R)

end Table1Definitions

section MockLieAndNonAbelian

variable (R : Type*) [CommRing R]

/-- `AbelianMockLie R n` has zero product. -/
theorem abelianMockLie_mul_eq_zero (n : ℕ) (x y : AbelianMockLie R n) : x * y = 0 := by
  ext i; simp

/-- `AbelianMockLie R n` is two-step nilpotent. -/
theorem isTwoStepNilpotentAlg_abelianMockLie (n : ℕ) :
    NonAssocAlg.IsTwoStepNilpotentAlg (AbelianMockLie R n) := fun x y z ↦ by
  simp [abelianMockLie_mul_eq_zero]

/-- `AbelianMockLie R n` is a Mock-Lie algebra. -/
theorem isMockLieAlg_abelianMockLie (n : ℕ) :
    NonAssocAlg.IsMockLieAlg (AbelianMockLie R n) :=
  isMockLieAlg_of_isTwoStepNilpotent (fun x y ↦ by simp [abelianMockLie_mul_eq_zero])
    fun x y z ↦ by simp [abelianMockLie_mul_eq_zero]

/-- `AlgA12 R` is two-step nilpotent. -/
theorem isTwoStepNilpotentAlg_algA12 : NonAssocAlg.IsTwoStepNilpotentAlg (AlgA12 R) :=
  fun x y z ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- `AlgA12 R` is a Mock-Lie algebra. -/
theorem isMockLieAlg_algA12 : NonAssocAlg.IsMockLieAlg (AlgA12 R) :=
  isMockLieAlg_of_isTwoStepNilpotent
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    fun x y z ↦ (isTwoStepNilpotentAlg_algA12 R x y z).1

/-- `AlgA12AddA01 R` is two-step nilpotent. -/
theorem isTwoStepNilpotentAlg_algA12AddA01 :
    NonAssocAlg.IsTwoStepNilpotentAlg (AlgA12AddA01 R) :=
  fun x y z ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- `AlgA12AddA01 R` is a Mock-Lie algebra. -/
theorem isMockLieAlg_algA12AddA01 : NonAssocAlg.IsMockLieAlg (AlgA12AddA01 R) :=
  isMockLieAlg_of_isTwoStepNilpotent
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    fun x y z ↦ (isTwoStepNilpotentAlg_algA12AddA01 R x y z).1

/-- `AlgA13 R` is two-step nilpotent. -/
theorem isTwoStepNilpotentAlg_algA13 : NonAssocAlg.IsTwoStepNilpotentAlg (AlgA13 R) :=
  fun x y z ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- `AlgA13 R` is a Mock-Lie algebra. -/
theorem isMockLieAlg_algA13 : NonAssocAlg.IsMockLieAlg (AlgA13 R) :=
  isMockLieAlg_of_isTwoStepNilpotent
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    fun x y z ↦ (isTwoStepNilpotentAlg_algA13 R x y z).1

/-- `AlgA12AddA01Sq R` is two-step nilpotent. -/
theorem isTwoStepNilpotentAlg_algA12AddA01Sq :
    NonAssocAlg.IsTwoStepNilpotentAlg (AlgA12AddA01Sq R) :=
  fun x y z ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- `AlgA12AddA01Sq R` is a Mock-Lie algebra. -/
theorem isMockLieAlg_algA12AddA01Sq : NonAssocAlg.IsMockLieAlg (AlgA12AddA01Sq R) :=
  isMockLieAlg_of_isTwoStepNilpotent
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    fun x y z ↦ (isTwoStepNilpotentAlg_algA12AddA01Sq R x y z).1

/-- `AlgA13AddA01 R` is two-step nilpotent. -/
theorem isTwoStepNilpotentAlg_algA13AddA01 :
    NonAssocAlg.IsTwoStepNilpotentAlg (AlgA13AddA01 R) :=
  fun x y z ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- `AlgA13AddA01 R` is a Mock-Lie algebra. -/
theorem isMockLieAlg_algA13AddA01 : NonAssocAlg.IsMockLieAlg (AlgA13AddA01 R) :=
  isMockLieAlg_of_isTwoStepNilpotent
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    fun x y z ↦ (isTwoStepNilpotentAlg_algA13AddA01 R x y z).1

/-- `AlgA12AddA12 R` is two-step nilpotent. -/
theorem isTwoStepNilpotentAlg_algA12AddA12 :
    NonAssocAlg.IsTwoStepNilpotentAlg (AlgA12AddA12 R) :=
  fun x y z ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- `AlgA12AddA12 R` is a Mock-Lie algebra. -/
theorem isMockLieAlg_algA12AddA12 : NonAssocAlg.IsMockLieAlg (AlgA12AddA12 R) :=
  isMockLieAlg_of_isTwoStepNilpotent
    (fun x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    fun x y z ↦ (isTwoStepNilpotentAlg_algA12AddA12 R x y z).1

/-- `AlgA14 R` is two-step nilpotent. -/
theorem isTwoStepNilpotentAlg_algA14 : NonAssocAlg.IsTwoStepNilpotentAlg (AlgA14 R) :=
  fun x y z ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- `AlgA14 R` is a Mock-Lie algebra. -/
theorem isMockLieAlg_algA14 : NonAssocAlg.IsMockLieAlg (AlgA14 R) :=
  isMockLieAlg_of_isTwoStepNilpotent
    (fun x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    fun x y z ↦ (isTwoStepNilpotentAlg_algA14 R x y z).1

/-- `AlgA24 R` is two-step nilpotent. -/
theorem isTwoStepNilpotentAlg_algA24 : NonAssocAlg.IsTwoStepNilpotentAlg (AlgA24 R) :=
  fun x y z ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- `AlgA24 R` is a Mock-Lie algebra. -/
theorem isMockLieAlg_algA24 : NonAssocAlg.IsMockLieAlg (AlgA24 R) :=
  isMockLieAlg_of_isTwoStepNilpotent
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    fun x y z ↦ (isTwoStepNilpotentAlg_algA24 R x y z).1

section NonAbelian

private lemma basis_sq_ne_zero {n : ℕ} [NeZero n]
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) (k : Fin n)
    (h : mul (Pi.single 0 1) (Pi.single 0 1) k ≠ 0) :
    ∃ x y : LinearMap.BilinAlg mul, x * y ≠ 0 := by
  refine ⟨stdBasis R mul 0, stdBasis R mul 0, fun heq ↦ h ?_⟩
  have hk := congrArg (fun z : LinearMap.BilinAlg mul ↦ z.val k) heq
  simpa using hk

variable [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, `AlgA12 R` is non-abelian. -/
theorem exists_mul_ne_zero_algA12 : ∃ x y : AlgA12 R, x * y ≠ 0 :=
  basis_sq_ne_zero R (a12Mul R) 1 (by simp)

/-- Over any nontrivial commutative ring `R`, `AlgA12AddA01 R` is non-abelian. -/
theorem exists_mul_ne_zero_algA12AddA01 : ∃ x y : AlgA12AddA01 R, x * y ≠ 0 :=
  basis_sq_ne_zero R (a12AddA01Mul R) 1 (by simp)

/-- Over any nontrivial commutative ring `R`, `AlgA13 R` is non-abelian. -/
theorem exists_mul_ne_zero_algA13 : ∃ x y : AlgA13 R, x * y ≠ 0 :=
  basis_sq_ne_zero R (a13Mul R) 1 (by simp)

/-- Over any nontrivial commutative ring `R`, `AlgA12AddA01Sq R` is non-abelian. -/
theorem exists_mul_ne_zero_algA12AddA01Sq : ∃ x y : AlgA12AddA01Sq R, x * y ≠ 0 :=
  basis_sq_ne_zero R (a12AddA01SqMul R) 1 (by simp)

/-- Over any nontrivial commutative ring `R`, `AlgA13AddA01 R` is non-abelian. -/
theorem exists_mul_ne_zero_algA13AddA01 : ∃ x y : AlgA13AddA01 R, x * y ≠ 0 :=
  basis_sq_ne_zero R (a13AddA01Mul R) 1 (by simp)

/-- Over any nontrivial commutative ring `R`, `AlgA12AddA12 R` is non-abelian. -/
theorem exists_mul_ne_zero_algA12AddA12 : ∃ x y : AlgA12AddA12 R, x * y ≠ 0 :=
  basis_sq_ne_zero R (a12AddA12Mul R) 1 (by simp)

/-- Over any nontrivial commutative ring `R`, `AlgA14 R` is non-abelian. -/
theorem exists_mul_ne_zero_algA14 : ∃ x y : AlgA14 R, x * y ≠ 0 :=
  basis_sq_ne_zero R (a14Mul R) 1 (by simp)

/-- Over any nontrivial commutative ring `R`, `AlgA24 R` is non-abelian. -/
theorem exists_mul_ne_zero_algA24 : ∃ x y : AlgA24 R, x * y ≠ 0 :=
  basis_sq_ne_zero R (a24Mul R) 1 (by simp)

end NonAbelian

end MockLieAndNonAbelian

end Papers.arxiv_2504_15064
