module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Maria P. Balmaceda, Dom Vito A.
   Briones, Joris Buloron, "Association Scheme on Triples from the Unitary Group",
   arXiv:2511.01604, https://arxiv.org/abs/2511.01604. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.Geometry.Building.UnitaryTree
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Standard Hermitian Form, Witt Index $1$, and the Unitary Group $U(3, q^2)$

This module formalizes the Hermitian space and unitary group setup for the three-dimensional
unitary group $U(3, q^2)$ and its projective quotient $PGU(3, q^2)$ under standard Lean axioms:

1. **Quadratic field involution and fixed subfield**:
   for a field $F$ with endomorphism $\sigma : F \to+* F$, `fixedSubfield F σ` defines the fixed
   subfield $F_0 = \{r \in F : \sigma(r) = r\}$ of cardinality `qParam F σ` ($q$). When $F$ is
   finite and $\sigma$ is a quadratic involution (`FiniteField.IsQuadraticInvolution σ`),
   $|F| = q^2$ and $\sigma(x) = x^q$, with prime-power realizations via `GaloisField p (2 * k)`.
   Alongside this, `inF0Units σ` characterizes membership in $F_0^\times$ and `sameF0Coset σ`
   defines the multiplicative $F_0^\times$-coset equivalence relation on $F$.
2. **Standard Hermitian form and Witt index $1$**:
   `gramQ F` defines the $3 \times 3$ Gram matrix $Q$ of the Hermitian form
   $B(x, y) = x_0 \sigma(y_1) + x_1 \sigma(y_0) + x_2 \sigma(y_2)$ on $V = F^3$ (`Fin 3 → F`) in
   the hyperbolic-plus-unit basis $\{u, v, w\}$ (`vecU`, `vecV`, `vecW`), satisfying
   sesquilinearity, Hermitian symmetry $B(y, x) = \sigma(B(x, y))$, nondegeneracy
   (`hermitianForm_nondegenerate`), and Witt index $1$ (`finrank_le_one_of_totallyIsotropic`).
3. **Unitary group $U(3, q^2)$ and projective unitary group $PGU(3, q^2)$**:
   `UnitaryGroup3 F σ` aliases `BruhatTits.unitaryGroup σ (gramQ F)`, the subgroup of $GL(3, F)$
   satisfying $\sigma(g)^T Q g = Q$ (`mem_unitaryGroup3_iff_matrix`), equivalently preserving $B$
   (`mem_unitaryGroup3_iff`). `unitaryOfMatrix` constructs unitary elements directly from
   Gram-preserving matrices, and `ProjectiveUnitaryGroup3 F σ` is the quotient
   $U(3, q^2) / Z(U(3, q^2))$.

## Main declarations

* `fixedSubfield`, `qParam`, `one_lt_qParam`, `qParam_pos`, `natCard_eq_qParam_sq`,
  `apply_eq_pow_qParam`, `exists_isQuadraticInvolution_of_isPrimePow`: fixed subfield $F_0$,
  order parameter $q = |F_0|$, Frobenius identity, and prime-power realization on `GaloisField`.
* `inF0Units`, `sameF0Coset`, `sameF0Coset_iff_div`: unit group $F_0^\times$ and multiplicative
  $F_0^\times$-coset equivalence relation.
* `gramQ`, `det_gramQ`, `hermitianForm`, `hermitianForm_eq_dotProduct_mulVec`,
  `hermitianForm_eq_bruhatTits`, `hermitianForm_swap`, `hermitianForm_nondegenerate`, `vecU`,
  `vecV`, `vecW`, `finrank_le_one_of_totallyIsotropic`: Gram matrix, standard Hermitian form $B$,
  hyperbolic basis $\{u, v, w\}$, nondegeneracy, and Witt index $1$.
* `UnitaryGroup3`, `mem_unitaryGroup3_iff`, `mem_unitaryGroup3_iff_matrix`, `unitaryOfMatrix`,
  `ProjectiveUnitaryGroup3`: unitary group $U(3, q^2)$ (`BruhatTits.unitaryGroup σ (gramQ F)`)
  and projective unitary group $PGU(3, q^2)$.
-/

@[expose] public section

namespace Papers.arxiv_2511_01604

open scoped Matrix

/-! ### 1. Fixed Subfield, Parameter $q = |F_0|$, $F_0^\times$-Units, and Cosets -/

section FixedSubfield

/-- The fixed subfield $F_0 = \{r \in F : \sigma(r) = r\}$ of a field endomorphism
`σ : F →+* F`. -/
def fixedSubfield (F : Type*) [Field F] (σ : F →+* F) : Subfield F :=
  σ.eqLocusField (RingHom.id F)

/-- Definitional characterization of `fixedSubfield`. -/
theorem fixedSubfield_def (F : Type*) [Field F] (σ : F →+* F) :
    fixedSubfield F σ = σ.eqLocusField (RingHom.id F) := rfl

/-- Membership in `fixedSubfield F σ` holds iff `σ x = x`. -/
@[simp, grind =]
theorem mem_fixedSubfield_iff {F : Type*} [Field F] {σ : F →+* F} {x : F} :
    x ∈ fixedSubfield F σ ↔ σ x = x :=
  RingHom.mem_eqLocusField

/-- The cardinality parameter `q = |F₀|` of the fixed subfield `fixedSubfield F σ`. -/
noncomputable def qParam (F : Type*) [Field F] (σ : F →+* F) : ℕ :=
  Nat.card (fixedSubfield F σ)

/-- Definitional formula for `qParam`. -/
theorem qParam_def (F : Type*) [Field F] (σ : F →+* F) :
    qParam F σ = Nat.card (fixedSubfield F σ) := rfl

section FiniteInvolution

variable {F : Type*} [Field F] [Finite F] {σ : F →+* F} [FiniteField.IsQuadraticInvolution σ]

omit [FiniteField.IsQuadraticInvolution σ] in
/-- The fixed subfield order `qParam F σ` is strictly greater than `1`. -/
theorem one_lt_qParam : 1 < qParam F σ :=
  FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)

omit [FiniteField.IsQuadraticInvolution σ] in
/-- The fixed subfield order `qParam F σ` is positive. -/
theorem qParam_pos : 0 < qParam F σ :=
  lt_trans Nat.zero_lt_one (one_lt_qParam (σ := σ))

/-- The ambient field has cardinality `qParam F σ ^ 2`. -/
theorem natCard_eq_qParam_sq : Nat.card F = qParam F σ ^ 2 :=
  FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)

/-- A quadratic involution acts as the `qParam F σ`-th power Frobenius map `x ↦ x ^ q`. -/
theorem apply_eq_pow_qParam (x : F) : σ x = x ^ qParam F σ :=
  FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := σ) x

end FiniteInvolution

/-- Canonical quadratic Frobenius involution `x ↦ x ^ (p ^ k)` on `GaloisField p (2 * k)`. -/
noncomputable def frobeniusInvolution (p k : ℕ) [Fact p.Prime] :
    GaloisField p (2 * k) →+* GaloisField p (2 * k) :=
  iterateFrobenius (GaloisField p (2 * k)) p k

/-- `frobeniusInvolution p k` is a quadratic involution whenever `k ≠ 0`. -/
instance instIsQuadraticInvolution_frobeniusInvolution (p k : ℕ) [Fact p.Prime] [NeZero k] :
    FiniteField.IsQuadraticInvolution (frobeniusInvolution p k) :=
  FiniteField.isQuadraticInvolution_iterateFrobenius <| by
    rw [GaloisField.card p (2 * k) (mul_ne_zero two_ne_zero (NeZero.ne k)), mul_comm]

/-- On `GaloisField p (2 * k)`, the fixed-subfield parameter `qParam` equals `p ^ k`. -/
theorem qParam_frobeniusInvolution (p k : ℕ) [Fact p.Prime] [NeZero k] :
    qParam (GaloisField p (2 * k)) (frobeniusInvolution p k) = p ^ k := by
  have h1 : Nat.card (GaloisField p (2 * k)) =
      qParam (GaloisField p (2 * k)) (frobeniusInvolution p k) ^ 2 :=
    natCard_eq_qParam_sq (σ := frobeniusInvolution p k)
  have h2 : Nat.card (GaloisField p (2 * k)) = (p ^ k) ^ 2 := by
    rw [GaloisField.card p (2 * k) (mul_ne_zero two_ne_zero (NeZero.ne k)), mul_comm, pow_mul]
  exact Nat.pow_left_injective two_ne_zero (h1.symm.trans h2)

/-- Every prime power `q` arises as `qParam F σ` for a finite field `F` equipped with a quadratic
involution `σ`. -/
theorem exists_isQuadraticInvolution_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (σ : F →+* F)
      (_ : FiniteField.IsQuadraticInvolution σ), qParam F σ = q := by
  rcases hq with ⟨p, k, hp, hk, rfl⟩
  let _ : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  exact ⟨GaloisField p (2 * k), inferInstance, inferInstance, frobeniusInvolution p k,
    inferInstance, qParam_frobeniusInvolution p k⟩

/-- Predicate expressing that `x : F` belongs to the unit group $F_0^\times$ of the fixed
subfield. -/
def inF0Units {F : Type*} [Field F] (σ : F →+* F) (x : F) : Prop :=
  x ≠ 0 ∧ σ x = x

/-- Definitional characterization of `inF0Units`. -/
theorem inF0Units_def {F : Type*} [Field F] (σ : F →+* F) (x : F) :
    inF0Units σ x ↔ x ≠ 0 ∧ σ x = x := Iff.rfl

/-- Unfolding lemma for `inF0Units`. -/
@[simp, grind =]
theorem inF0Units_iff {F : Type*} [Field F] {σ : F →+* F} {x : F} :
    inF0Units σ x ↔ x ≠ 0 ∧ σ x = x := Iff.rfl

/-- An element of $F_0^\times$ is nonzero. -/
theorem inF0Units.ne_zero {F : Type*} [Field F] {σ : F →+* F} {x : F} (h : inF0Units σ x) :
    x ≠ 0 := h.1

/-- An element of $F_0^\times$ is fixed by `σ`. -/
theorem inF0Units.map_eq {F : Type*} [Field F] {σ : F →+* F} {x : F} (h : inF0Units σ x) :
    σ x = x := h.2

/-- A nonzero element of `fixedSubfield F σ` lies in $F_0^\times$. -/
theorem inF0Units_of_mem_fixedSubfield {F : Type*} [Field F] {σ : F →+* F} {x : F}
    (hx : x ∈ fixedSubfield F σ) (hx0 : x ≠ 0) : inF0Units σ x :=
  ⟨hx0, mem_fixedSubfield_iff.mp hx⟩

/-- An element of $F_0^\times$ lies in `fixedSubfield F σ`. -/
theorem mem_fixedSubfield_of_inF0Units {F : Type*} [Field F] {σ : F →+* F} {x : F}
    (hx : inF0Units σ x) : x ∈ fixedSubfield F σ :=
  mem_fixedSubfield_iff.mpr hx.2

/-- `1` belongs to $F_0^\times$. -/
theorem inF0Units_one {F : Type*} [Field F] (σ : F →+* F) : inF0Units σ 1 :=
  ⟨one_ne_zero, map_one σ⟩

/-- `inF0Units σ` is closed under multiplication. -/
theorem inF0Units_mul {F : Type*} [Field F] {σ : F →+* F} {x y : F}
    (hx : inF0Units σ x) (hy : inF0Units σ y) : inF0Units σ (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, by rw [map_mul, hx.2, hy.2]⟩

/-- Dot-notation alias for `inF0Units_mul`. -/
theorem inF0Units.mul {F : Type*} [Field F] {σ : F →+* F} {x y : F}
    (hx : inF0Units σ x) (hy : inF0Units σ y) : inF0Units σ (x * y) :=
  inF0Units_mul hx hy

/-- `inF0Units σ` is closed under inversion. -/
theorem inF0Units_inv {F : Type*} [Field F] {σ : F →+* F} {x : F} (hx : inF0Units σ x) :
    inF0Units σ x⁻¹ :=
  ⟨inv_ne_zero hx.1, by rw [map_inv₀, hx.2]⟩

/-- Dot-notation alias for `inF0Units_inv`. -/
theorem inF0Units.inv {F : Type*} [Field F] {σ : F →+* F} {x : F} (hx : inF0Units σ x) :
    inF0Units σ x⁻¹ :=
  inF0Units_inv hx

/-- `inF0Units σ` is closed under division. -/
theorem inF0Units_div {F : Type*} [Field F] {σ : F →+* F} {x y : F}
    (hx : inF0Units σ x) (hy : inF0Units σ y) : inF0Units σ (x / y) := by
  rw [div_eq_mul_inv]
  exact inF0Units_mul hx (inF0Units_inv hy)

/-- Dot-notation alias for `inF0Units_div`. -/
theorem inF0Units.div {F : Type*} [Field F] {σ : F →+* F} {x y : F}
    (hx : inF0Units σ x) (hy : inF0Units σ y) : inF0Units σ (x / y) :=
  inF0Units_div hx hy

/-- `inF0Units σ` is preserved under applying `σ`. -/
theorem inF0Units_apply {F : Type*} [Field F] {σ : F →+* F} {x : F} (hx : inF0Units σ x) :
    inF0Units σ (σ x) := by
  rwa [hx.2]

/-- `inF0Units σ x` holds iff `x` is the coercion of a unit of `fixedSubfield F σ`. -/
theorem inF0Units_iff_exists_unit {F : Type*} [Field F] (σ : F →+* F) (x : F) :
    inF0Units σ x ↔ ∃ u : (fixedSubfield F σ)ˣ, ((u : fixedSubfield F σ) : F) = x := by
  refine ⟨fun ⟨hx0, hσx⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmem : x ∈ fixedSubfield F σ := mem_fixedSubfield_iff.mpr hσx
    refine ⟨Units.mk0 ⟨x, hmem⟩ (fun h0 ↦ hx0 (congrArg Subtype.val h0)), rfl⟩
  · subst hu
    exact ⟨fun h0 ↦ u.ne_zero (Subtype.ext h0), mem_fixedSubfield_iff.mp u.1.2⟩

/-- For an involutive `σ` and nonzero `z : F`, the relative norm `z * σ z` lies in $F_0^\times$. -/
theorem relNorm_mem_inF0Units {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) {z : F} (hz : z ≠ 0) :
    inF0Units σ (z * σ z) :=
  ⟨mul_ne_zero hz ((map_ne_zero_iff σ σ.injective).mpr hz),
    by rw [map_mul, hσ z, mul_comm]⟩

/-- Over a finite field with quadratic involution `σ`, `r ∈ F₀ˣ` iff `r = s * σ s` for some
nonzero `s : F`. -/
theorem inF0Units_iff_exists_mul_map {F : Type*} [Field F] [Finite F] {σ : F →+* F}
    [hσ : FiniteField.IsQuadraticInvolution σ] {r : F} :
    inF0Units σ r ↔ ∃ s : F, s ≠ 0 ∧ r = s * σ s := by
  refine ⟨fun hr ↦ ?_, fun ⟨s, hs, hEq⟩ ↦ hEq ▸ relNorm_mem_inF0Units hσ.involutive hs⟩
  obtain ⟨s, hs⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := σ)
    ⟨r, RingHom.mem_eqLocusField.mpr hr.2⟩
  have hval : s * σ s = r := congrArg Subtype.val hs
  refine ⟨s, fun hs0 ↦ hr.1 ?_, hval.symm⟩
  rw [← hval, hs0, zero_mul]

/-- Equivalence relation of lying in the same multiplicative $F_0^\times$-coset
(`x ∈ F₀ˣ · y`). -/
def sameF0Coset {F : Type*} [Field F] (σ : F →+* F) (x y : F) : Prop :=
  ∃ r : F, inF0Units σ r ∧ x = r * y

/-- Definitional characterization of `sameF0Coset`. -/
theorem sameF0Coset_def {F : Type*} [Field F] (σ : F →+* F) (x y : F) :
    sameF0Coset σ x y ↔ ∃ r : F, inF0Units σ r ∧ x = r * y := Iff.rfl

/-- `sameF0Coset σ` is reflexive. -/
@[simp]
theorem sameF0Coset_refl {F : Type*} [Field F] (σ : F →+* F) (x : F) :
    sameF0Coset σ x x :=
  ⟨1, inF0Units_one σ, (one_mul x).symm⟩

/-- `sameF0Coset σ` is symmetric. -/
theorem sameF0Coset_symm {F : Type*} [Field F] {σ : F →+* F} {x y : F}
    (h : sameF0Coset σ x y) : sameF0Coset σ y x := by
  rcases h with ⟨r, hr, rfl⟩
  exact ⟨r⁻¹, inF0Units_inv hr, by rw [← mul_assoc, inv_mul_cancel₀ hr.1, one_mul]⟩

/-- `sameF0Coset σ` is transitive. -/
theorem sameF0Coset_trans {F : Type*} [Field F] {σ : F →+* F} {x y z : F}
    (h1 : sameF0Coset σ x y) (h2 : sameF0Coset σ y z) : sameF0Coset σ x z := by
  rcases h1 with ⟨r₁, hr₁, rfl⟩
  rcases h2 with ⟨r₂, hr₂, rfl⟩
  exact ⟨r₁ * r₂, inF0Units_mul hr₁ hr₂, (mul_assoc r₁ r₂ z).symm⟩

/-- `sameF0Coset σ` is an equivalence relation on `F`. -/
theorem sameF0Coset_equivalence {F : Type*} [Field F] (σ : F →+* F) :
    Equivalence (sameF0Coset σ) where
  refl := sameF0Coset_refl σ
  symm := sameF0Coset_symm
  trans := sameF0Coset_trans

/-- For nonzero `y`, `sameF0Coset σ x y` holds iff `x / y ∈ F₀ˣ`. -/
theorem sameF0Coset_iff_div {F : Type*} [Field F] {σ : F →+* F} {x y : F} (hy : y ≠ 0) :
    sameF0Coset σ x y ↔ inF0Units σ (x / y) := by
  refine ⟨fun ⟨r, hr, hEq⟩ ↦ ?_, fun hdiv ↦ ⟨x / y, hdiv, (div_mul_cancel₀ x hy).symm⟩⟩
  rw [hEq, mul_div_cancel_right₀ r hy]
  exact hr

end FixedSubfield

/-! ### 2. Standard Hermitian Form, Basis $\{u, v, w\}$, Nondegeneracy, and Witt Index 1 -/

section HermitianForm

/-- The $3 \times 3$ Gram matrix `Q` of the standard Hermitian form in the basis `{u, v, w}`. -/
def gramQ (F : Type*) [Zero F] [One F] : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]

/-- Definitional matrix formula for `gramQ`. -/
theorem gramQ_def (F : Type*) [Zero F] [One F] :
    gramQ F = Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] := rfl

/-- Entrywise characterization of `gramQ F`. -/
@[simp]
theorem gramQ_apply (F : Type*) [Zero F] [One F] (i j : Fin 3) :
    gramQ F i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `gramQ F` is symmetric (`Qᵀ = Q`). -/
@[simp]
theorem gramQ_transpose (F : Type*) [Zero F] [One F] : (gramQ F)ᵀ = gramQ F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `gramQ F` has entries in `{0, 1}` and is fixed by any ring endomorphism `σ`. -/
@[simp]
theorem gramQ_map {F : Type*} [Semiring F] (σ : F →+* F) : (gramQ F).map σ = gramQ F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `gramQ F` is an involution (`Q * Q = 1`). -/
@[simp]
theorem gramQ_mul_self (F : Type*) [Semiring F] : gramQ F * gramQ F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Over any commutative ring, `gramQ F` has determinant `-1`. -/
@[simp]
theorem det_gramQ (F : Type*) [CommRing F] : (gramQ F).det = -1 := by
  simp [Matrix.det_fin_three]

/-- Over any nontrivial commutative ring, `gramQ F` has nonzero determinant. -/
theorem gramQ_det_ne_zero (F : Type*) [CommRing F] [Nontrivial F] :
    (gramQ F).det ≠ 0 := by
  simp

/-- The standard Hermitian form `B(x, y) = x₀ σ(y₁) + x₁ σ(y₀) + x₂ σ(y₂)` on `Fin 3 → F`. -/
def hermitianForm {F : Type*} [CommRing F] (σ : F →+* F) (x y : Fin 3 → F) : F :=
  x 0 * σ (y 1) + x 1 * σ (y 0) + x 2 * σ (y 2)

/-- Definitional formula for `hermitianForm`. -/
theorem hermitianForm_def {F : Type*} [CommRing F] (σ : F →+* F) (x y : Fin 3 → F) :
    hermitianForm σ x y = x 0 * σ (y 1) + x 1 * σ (y 0) + x 2 * σ (y 2) := rfl

/-- Matrix-vector expression `B(x, y) = (σ ∘ y) ⬝ᵥ (gramQ F *ᵥ x)`. -/
theorem hermitianForm_eq_dotProduct_mulVec {F : Type*} [CommRing F] (σ : F →+* F)
    (x y : Fin 3 → F) :
    hermitianForm σ x y = (σ ∘ y) ⬝ᵥ (gramQ F *ᵥ x) := by
  simp only [hermitianForm, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Function.comp_apply,
    gramQ_apply]
  norm_num
  ring

/-- Identification of `hermitianForm σ x y` with `BruhatTits.hermitianPairing σ (gramQ F) y x`. -/
theorem hermitianForm_eq_bruhatTits {F : Type*} [CommRing F] (σ : F →+* F)
    (x y : Fin 3 → F) :
    hermitianForm σ x y = BruhatTits.hermitianPairing σ (gramQ F) y x :=
  (hermitianForm_eq_dotProduct_mulVec σ x y).trans
    (BruhatTits.hermitianPairing_def σ (gramQ F) y x).symm

section HermitianAlgebra

variable {F : Type*} [CommRing F] (σ : F →+* F)

/-- `hermitianForm σ` vanishes when the first argument is zero. -/
@[simp]
theorem hermitianForm_zero_left (y : Fin 3 → F) : hermitianForm σ 0 y = 0 := by
  simp [hermitianForm]

/-- `hermitianForm σ` vanishes when the second argument is zero. -/
@[simp]
theorem hermitianForm_zero_right (x : Fin 3 → F) : hermitianForm σ x 0 = 0 := by
  simp [hermitianForm]

/-- `hermitianForm σ` is additive in its first argument. -/
theorem hermitianForm_add_left (x₁ x₂ y : Fin 3 → F) :
    hermitianForm σ (x₁ + x₂) y = hermitianForm σ x₁ y + hermitianForm σ x₂ y := by
  simp only [hermitianForm, Pi.add_apply]
  ring

/-- `hermitianForm σ` is `F`-homogeneous in its first argument. -/
theorem hermitianForm_smul_left (a : F) (x y : Fin 3 → F) :
    hermitianForm σ (a • x) y = a * hermitianForm σ x y := by
  simp only [hermitianForm, Pi.smul_apply, smul_eq_mul]
  ring

/-- `hermitianForm σ` is additive in its second argument. -/
theorem hermitianForm_add_right (x y₁ y₂ : Fin 3 → F) :
    hermitianForm σ x (y₁ + y₂) = hermitianForm σ x y₁ + hermitianForm σ x y₂ := by
  simp only [hermitianForm, Pi.add_apply, map_add]
  ring

/-- `hermitianForm σ` is `σ`-semilinear in its second argument. -/
theorem hermitianForm_smul_right (a : F) (x y : Fin 3 → F) :
    hermitianForm σ x (a • y) = σ a * hermitianForm σ x y := by
  simp only [hermitianForm, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- Hermitian symmetry `σ(B(x, y)) = B(y, x)` for involutive `σ`. -/
theorem hermitianForm_symm {σ : F →+* F} (hσ : Function.Involutive σ) (x y : Fin 3 → F) :
    σ (hermitianForm σ x y) = hermitianForm σ y x := by
  simp only [hermitianForm, map_add, map_mul, hσ _]
  ring

/-- Swapping arguments conjugates `hermitianForm`: `B(y, x) = σ(B(x, y))`. -/
theorem hermitianForm_swap {σ : F →+* F} (hσ : Function.Involutive σ) (x y : Fin 3 → F) :
    hermitianForm σ y x = σ (hermitianForm σ x y) :=
  (hermitianForm_symm hσ x y).symm

/-- Polarization expansion `B(u + c • x, u + c • x)` when `x` is isotropic. -/
theorem hermitianForm_add_smul_self {σ : F →+* F} (hσ : Function.Involutive σ)
    {x : Fin 3 → F} (hx : hermitianForm σ x x = 0) (u : Fin 3 → F) (c : F) :
    hermitianForm σ (u + c • x) (u + c • x) =
      hermitianForm σ u u + σ c * hermitianForm σ u x + σ (σ c * hermitianForm σ u x) := by
  rw [hermitianForm_add_left, hermitianForm_add_right, hermitianForm_add_right,
    hermitianForm_smul_left, hermitianForm_smul_left, hermitianForm_smul_right,
    hermitianForm_smul_right, hx, mul_zero, mul_zero, add_zero,
    hermitianForm_swap hσ u x, map_mul, hσ c]

end HermitianAlgebra

/-- First standard isotropic basis vector `u = (1, 0, 0)`. -/
def vecU (F : Type*) [Zero F] [One F] : Fin 3 → F := ![1, 0, 0]

/-- Second standard isotropic basis vector `v = (0, 1, 0)`. -/
def vecV (F : Type*) [Zero F] [One F] : Fin 3 → F := ![0, 1, 0]

/-- Third standard unit-norm basis vector `w = (0, 0, 1)`. -/
def vecW (F : Type*) [Zero F] [One F] : Fin 3 → F := ![0, 0, 1]

@[simp] theorem vecU_zero (F : Type*) [Zero F] [One F] : vecU F 0 = 1 := rfl
@[simp] theorem vecU_one (F : Type*) [Zero F] [One F] : vecU F 1 = 0 := rfl
@[simp] theorem vecU_two (F : Type*) [Zero F] [One F] : vecU F 2 = 0 := rfl
@[simp] theorem vecV_zero (F : Type*) [Zero F] [One F] : vecV F 0 = 0 := rfl
@[simp] theorem vecV_one (F : Type*) [Zero F] [One F] : vecV F 1 = 1 := rfl
@[simp] theorem vecV_two (F : Type*) [Zero F] [One F] : vecV F 2 = 0 := rfl
@[simp] theorem vecW_zero (F : Type*) [Zero F] [One F] : vecW F 0 = 0 := rfl
@[simp] theorem vecW_one (F : Type*) [Zero F] [One F] : vecW F 1 = 0 := rfl
@[simp] theorem vecW_two (F : Type*) [Zero F] [One F] : vecW F 2 = 1 := rfl

/-- `vecU F` is nonzero over any nontrivial semiring. -/
theorem vecU_ne_zero (F : Type*) [Semiring F] [Nontrivial F] : vecU F ≠ 0 := by
  intro h; exact one_ne_zero (congrFun h 0)

/-- `vecV F` is nonzero over any nontrivial semiring. -/
theorem vecV_ne_zero (F : Type*) [Semiring F] [Nontrivial F] : vecV F ≠ 0 := by
  intro h; exact one_ne_zero (congrFun h 1)

/-- `vecW F` is nonzero over any nontrivial semiring. -/
theorem vecW_ne_zero (F : Type*) [Semiring F] [Nontrivial F] : vecW F ≠ 0 := by
  intro h; exact one_ne_zero (congrFun h 2)

/-- Coordinate expansion `x = x₀ u + x₁ v + x₂ w` in `Fin 3 → F`. -/
theorem vec_eq_coords {F : Type*} [Semiring F] (x : Fin 3 → F) :
    x = x 0 • vecU F + x 1 • vecV F + x 2 • vecW F := by
  ext i
  fin_cases i <;> simp [vecU, vecV, vecW]

/-- The standard vectors `{u, v, w}` are linearly independent over any commutative ring. -/
theorem linearIndependent_vecUVW (F : Type*) [CommRing F] :
    LinearIndependent F ![vecU F, vecV F, vecW F] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc i
  fin_cases i <;> simpa [Fin.sum_univ_three, vecU, vecV, vecW] using hi

@[simp]
theorem hermitianForm_vecU_vecU {F : Type*} [CommRing F] (σ : F →+* F) :
    hermitianForm σ (vecU F) (vecU F) = 0 := by
  simp [hermitianForm, vecU]

@[simp]
theorem hermitianForm_vecV_vecV {F : Type*} [CommRing F] (σ : F →+* F) :
    hermitianForm σ (vecV F) (vecV F) = 0 := by
  simp [hermitianForm, vecV]

@[simp]
theorem hermitianForm_vecW_vecW {F : Type*} [CommRing F] (σ : F →+* F) :
    hermitianForm σ (vecW F) (vecW F) = 1 := by
  simp [hermitianForm, vecW]

@[simp]
theorem hermitianForm_vecU_vecV {F : Type*} [CommRing F] (σ : F →+* F) :
    hermitianForm σ (vecU F) (vecV F) = 1 := by
  simp [hermitianForm, vecU, vecV]

@[simp]
theorem hermitianForm_vecV_vecU {F : Type*} [CommRing F] (σ : F →+* F) :
    hermitianForm σ (vecV F) (vecU F) = 1 := by
  simp [hermitianForm, vecU, vecV]

@[simp]
theorem hermitianForm_vecU_vecW {F : Type*} [CommRing F] (σ : F →+* F) :
    hermitianForm σ (vecU F) (vecW F) = 0 := by
  simp [hermitianForm, vecU, vecW]

@[simp]
theorem hermitianForm_vecW_vecU {F : Type*} [CommRing F] (σ : F →+* F) :
    hermitianForm σ (vecW F) (vecU F) = 0 := by
  simp [hermitianForm, vecU, vecW]

@[simp]
theorem hermitianForm_vecV_vecW {F : Type*} [CommRing F] (σ : F →+* F) :
    hermitianForm σ (vecV F) (vecW F) = 0 := by
  simp [hermitianForm, vecV, vecW]

@[simp]
theorem hermitianForm_vecW_vecV {F : Type*} [CommRing F] (σ : F →+* F) :
    hermitianForm σ (vecW F) (vecV F) = 0 := by
  simp [hermitianForm, vecV, vecW]

/-- `hermitianForm σ` is nondegenerate: if `B(x, y) = 0` for all `y`, then `x = 0`. -/
theorem hermitianForm_nondegenerate {F : Type*} [Field F] (σ : F →+* F)
    {x : Fin 3 → F} (hx : ∀ y : Fin 3 → F, hermitianForm σ x y = 0) : x = 0 := by
  ext i
  fin_cases i
  · simpa [hermitianForm, vecV] using hx (vecV F)
  · simpa [hermitianForm, vecU] using hx (vecU F)
  · simpa [hermitianForm, vecW] using hx (vecW F)

/-- Equivalence form of left nondegeneracy of `hermitianForm σ`. -/
theorem hermitianForm_nondegenerate_iff {F : Type*} [Field F] (σ : F →+* F) (x : Fin 3 → F) :
    (∀ y : Fin 3 → F, hermitianForm σ x y = 0) ↔ x = 0 :=
  ⟨hermitianForm_nondegenerate σ, fun h y ↦ by subst h; exact hermitianForm_zero_left σ y⟩

/-- Right nondegeneracy of `hermitianForm σ`: if `B(x, y) = 0` for all `x`, then `y = 0`. -/
theorem hermitianForm_nondegenerate_right {F : Type*} [Field F] (σ : F →+* F)
    {y : Fin 3 → F} (hy : ∀ x : Fin 3 → F, hermitianForm σ x y = 0) : y = 0 := by
  ext i
  fin_cases i
  · have h := hy (vecV F)
    simp only [hermitianForm, vecV_zero, vecV_one, vecV_two, zero_mul, one_mul, zero_add,
      add_zero] at h
    exact (map_eq_zero σ).mp h
  · have h := hy (vecU F)
    simp only [hermitianForm, vecU_zero, vecU_one, vecU_two, zero_mul, one_mul, add_zero] at h
    exact (map_eq_zero σ).mp h
  · have h := hy (vecW F)
    simp only [hermitianForm, vecW_zero, vecW_one, vecW_two, zero_mul, one_mul, zero_add] at h
    exact (map_eq_zero σ).mp h

private lemma totallyIsotropic_ortho {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id F)
    {W : Submodule F (Fin 3 → F)} (hW : ∀ x ∈ W, hermitianForm σ x x = 0)
    {x y : Fin 3 → F} (hx : x ∈ W) (hy : y ∈ W) :
    hermitianForm σ x y = 0 := by
  have hall (c : F) : σ c * hermitianForm σ x y + σ (σ c * hermitianForm σ x y) = 0 := by
    have h0 := hW (x + c • y) (W.add_mem hx (W.smul_mem c hy))
    rw [hermitianForm_add_smul_self hσ (hW y hy) x c, hW x hx, zero_add] at h0
    exact h0
  have h1 : σ (hermitianForm σ x y) = -hermitianForm σ x y := by
    have h := hall 1
    rw [map_one, one_mul] at h
    exact eq_neg_of_add_eq_zero_right h
  obtain ⟨θ, hθ⟩ := RingHom.exists_notMem_eqLocusField hne
  have hθ_ne : θ - σ θ ≠ 0 := sub_ne_zero.mpr fun heq ↦
    hθ (RingHom.mem_eqLocusField.mpr heq.symm)
  have hθ0 := hall (σ θ)
  rw [hσ θ, map_mul, h1] at hθ0
  have hmul : (θ - σ θ) * hermitianForm σ x y = 0 := by linear_combination hθ0
  exact (mul_eq_zero.mp hmul).resolve_left hθ_ne

/-- Witt index $1$: every totally isotropic subspace of `Fin 3 → F` has dimension at most `1`. -/
theorem finrank_le_one_of_totallyIsotropic {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id F)
    {W : Submodule F (Fin 3 → F)} (hW : ∀ x ∈ W, hermitianForm σ x x = 0) :
    Module.finrank F W ≤ 1 := by
  by_cases hbot : W = ⊥
  · subst hbot
    simp
  obtain ⟨x₀, hx₀W, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hortho {x y : Fin 3 → F} (hx : x ∈ W) (hy : y ∈ W) : hermitianForm σ x y = 0 :=
    totallyIsotropic_ortho hσ hne hW hx hy
  have hle : W ≤ Submodule.span F {x₀} := by
    intro y hyW
    rw [Submodule.mem_span_singleton]
    by_cases hx₀0 : x₀ 0 = 0
    · have hx₀_iso : x₀ 2 = 0 := by
        have h := hW x₀ hx₀W
        simp only [hermitianForm, hx₀0, map_zero, zero_mul, mul_zero, zero_add, mul_eq_zero,
          map_eq_zero_iff σ σ.injective, or_self] at h
        exact h
      have hx₀1 : x₀ 1 ≠ 0 := by
        intro h1
        apply hx₀
        ext i; fin_cases i <;> simp [hx₀0, h1, hx₀_iso]
      have hy0 : y 0 = 0 := by
        have h := hortho hyW hx₀W
        simp only [hermitianForm, hx₀0, hx₀_iso, map_zero, mul_zero, add_zero, mul_eq_zero,
          map_eq_zero_iff σ σ.injective, hx₀1, or_false] at h
        exact h
      have hy2 : y 2 = 0 := by
        have h := hW y hyW
        simp only [hermitianForm, hy0, map_zero, zero_mul, mul_zero, zero_add, mul_eq_zero,
          map_eq_zero_iff σ σ.injective, or_self] at h
        exact h
      refine ⟨y 1 / x₀ 1, ?_⟩
      ext i; fin_cases i
      · simp [hy0, hx₀0]
      · simp [div_mul_cancel₀ _ hx₀1]
      · simp [hy2, hx₀_iso]
    · let z : Fin 3 → F := y - (y 0 / x₀ 0) • x₀
      have hzW : z ∈ W := W.sub_mem hyW (W.smul_mem _ hx₀W)
      have hz0 : z 0 = 0 := by simp [z, div_mul_cancel₀ _ hx₀0]
      have hz2 : z 2 = 0 := by
        have h := hW z hzW
        simp only [hermitianForm, hz0, map_zero, zero_mul, mul_zero, zero_add, mul_eq_zero,
          map_eq_zero_iff σ σ.injective, or_self] at h
        exact h
      have hz1 : z 1 = 0 := by
        have h := hortho hx₀W hzW
        simp only [hermitianForm, hz0, hz2, map_zero, mul_zero, add_zero, mul_eq_zero,
          hx₀0, map_eq_zero_iff σ σ.injective, false_or] at h
        exact h
      have hz_eq : z = 0 := by
        ext i; fin_cases i <;> simp [hz0, hz1, hz2]
      exact ⟨y 0 / x₀ 0, (eq_of_sub_eq_zero hz_eq).symm⟩
  calc Module.finrank F W ≤ Module.finrank F ↥(Submodule.span F {x₀}) :=
        Submodule.finrank_mono hle
    _ ≤ 1 := le_of_eq (finrank_span_singleton hx₀)

/-- `Submodule.span F {vecU F}` is a totally isotropic subspace of dimension `1`, witnessing
exactness of Witt index `1`. -/
theorem exists_totallyIsotropic_finrank_eq_one (F : Type*) [Field F] (σ : F →+* F) :
    ∃ W : Submodule F (Fin 3 → F), (∀ x ∈ W, hermitianForm σ x x = 0) ∧ Module.finrank F W = 1 := by
  refine ⟨Submodule.span F {vecU F}, fun x hx ↦ ?_, finrank_span_singleton (vecU_ne_zero F)⟩
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  simp [hermitianForm_smul_left, hermitianForm_smul_right]

end HermitianForm

/-! ### 3. Unitary Group $U(3, q^2)$ and Projective Unitary Group $PGU(3, q^2)$ -/

section UnitaryGroup

/-- The $3 \times 3$ unitary group $U(3, q^2)$ as the canonical `BruhatTits.unitaryGroup`
associated with the involutive automorphism `σ` and Gram matrix `gramQ F`. -/
abbrev UnitaryGroup3 (F : Type*) [Field F] (σ : F →+* F) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) :=
  BruhatTits.unitaryGroup σ (gramQ F)

/-- Matrix characterization of `UnitaryGroup3 F σ`: `g ∈ U(3, q²)` iff `σ(g)ᵀ Q g = Q`. -/
theorem mem_unitaryGroup3_iff_matrix {F : Type*} [Field F] {σ : F →+* F}
    {g : Matrix.GeneralLinearGroup (Fin 3) F} :
    g ∈ UnitaryGroup3 F σ ↔ (g.1.map σ)ᵀ * gramQ F * g.1 = gramQ F :=
  BruhatTits.mem_unitaryGroup_iff

/-- Membership in `UnitaryGroup3 F σ` by preservation of `hermitianForm σ`. -/
theorem mem_unitaryGroup3_iff {F : Type*} [Field F] {σ : F →+* F}
    {g : Matrix.GeneralLinearGroup (Fin 3) F} :
    g ∈ UnitaryGroup3 F σ ↔
      ∀ x y : Fin 3 → F, hermitianForm σ (g.1 *ᵥ x) (g.1 *ᵥ y) = hermitianForm σ x y := by
  rw [mem_unitaryGroup3_iff_matrix]
  refine ⟨fun hmat x y ↦ ?_, fun hg ↦ ?_⟩
  · rw [hermitianForm_eq_dotProduct_mulVec, hermitianForm_eq_dotProduct_mulVec]
    exact Matrix.comp_mulVec_dotProduct_mulVec_mulVec hmat y x
  · ext i j
    have hij := hg (Pi.single j 1) (Pi.single i 1)
    rw [hermitianForm_eq_dotProduct_mulVec, hermitianForm_eq_dotProduct_mulVec] at hij
    have hcomp : σ ∘ (g.1 *ᵥ Pi.single i (1 : F)) = (g.1.map σ) *ᵥ Pi.single i 1 := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hsingle : σ ∘ Pi.single i (1 : F) = Pi.single i 1 := by
      ext k
      simp [Pi.single_apply, apply_ite σ]
    rw [hcomp, hsingle, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul] at hij
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hij

/-- Construct an element of `UnitaryGroup3 F σ` from a $3 \times 3$ matrix `M` satisfying
`σ(M)ᵀ Q M = Q` (invertibility follows automatically from taking determinants). -/
def unitaryOfMatrix {F : Type*} [Field F] {σ : F →+* F} (M : Matrix (Fin 3) (Fin 3) F)
    (hM : (M.map σ)ᵀ * gramQ F * M = gramQ F) : UnitaryGroup3 F σ :=
  have hdet : M.det ≠ 0 := by
    intro hd
    have h := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_mul, hd, mul_zero] at h
    exact gramQ_det_ne_zero F h.symm
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, mem_unitaryGroup3_iff_matrix.mpr hM⟩

/-- Underlying matrix of `unitaryOfMatrix M hM` is `M`. -/
@[simp]
theorem unitaryOfMatrix_val {F : Type*} [Field F] {σ : F →+* F} (M : Matrix (Fin 3) (Fin 3) F)
    (hM : (M.map σ)ᵀ * gramQ F * M = gramQ F) :
    ((unitaryOfMatrix M hM : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = M :=
  rfl

/-- The projective unitary group $PGU(3, q^2) = U(3, q^2) / Z(U(3, q^2))$. -/
abbrev ProjectiveUnitaryGroup3 (F : Type*) [Field F] (σ : F →+* F) :=
  UnitaryGroup3 F σ ⧸ Subgroup.center (UnitaryGroup3 F σ)

/-- Canonical quotient homomorphism from `UnitaryGroup3 F σ` to `ProjectiveUnitaryGroup3 F σ`. -/
def projMk (F : Type*) [Field F] (σ : F →+* F) :
    UnitaryGroup3 F σ →* ProjectiveUnitaryGroup3 F σ :=
  QuotientGroup.mk' (Subgroup.center (UnitaryGroup3 F σ))

/-- The canonical projection `projMk F σ : U(3, q²) →* PGU(3, q²)` is surjective. -/
theorem projMk_surjective (F : Type*) [Field F] (σ : F →+* F) :
    Function.Surjective (projMk F σ) :=
  Quotient.mk_surjective

end UnitaryGroup

end Papers.arxiv_2511_01604
