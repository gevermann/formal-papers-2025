module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne Aitken, Kimberly Ayers, and Hanson Smith,
"General Boyd--Lawton Theorems with Multivariable Limits", arXiv:2508.05910 (v1),
https://arxiv.org/abs/2508.05910v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.NumberTheory.MahlerMeasure.Equidist
public import Papers.arxiv_2508_05910.AppendixLifting
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Boyd Heights of Continuous Torus Homomorphisms and Integer Matrices

This file formalizes Section 3 and the row-$1$ Boyd-height surjectivity lemma needed in Section 5
of Aitken, Ayers, and Smith (*General Boyd--Lawton Theorems with Multivariable Limits*,
`arXiv:2508.05910v1`). Inside `Papers.arxiv_2508_05910`, we define the $\ell^\infty$ character
norm `charSupNorm`, the homomorphism Boyd height `boydHeight`, and the integer-matrix $\ell^\infty$
norm `intSupNorm` and Boyd height `matrixBoydHeight`, proving their agreement on `torusHom A` and
`torusCochar r`. We establish geometric base-$b$ height formulas and bounds, the equivalence of
infinite Boyd height, full row rank, and surjectivity, composition lower bounds, and the row-$1$
dichotomy.

## Main declarations

* `charSupNorm`, `boydHeight`, `intSupNorm`, `matrixBoydHeight`: character and matrix $\ell^\infty$
  norms and Boyd heights, bridged by `boydHeight_torusHom`, `boydHeight_torusCochar`, and
  `matrixBoydHeight_col`.
* `geomBoydMatrix`, `le_boydHeight_geomBoydMatrix`, `boydHeight_geomBoydMatrix_eq`,
  `matrixBoydHeight_geomBoydMatrix_eq`, `exists_torusHom_le_boydHeight`,
  `not_bddAbove_boydHeight_nat`, `boydHeight_geomBoydMatrix_one_eq_top`,
  `boydHeight_geomBoydMatrix_one_two_ne`, `bddAbove_boydHeight_nat_fin_one`: geometric base-$b$
  matrices, unboundedness for $n \ge 2$, and boundedness of finite heights at $n = 1$.
* `rank_map_intCast`, `boydHeight_eq_top_iff_rank_eq`, `matrixBoydHeight_eq_top_iff_rank_eq`,
  `rank_eq_iff_surjective_torusHom`, `boydHeight_torusHom_eq_top_iff_surjective`,
  `boydHeight_eq_top_iff_surjective`, `boydHeight_infinite_tfae`, `le_of_matrixBoydHeight_eq_top`,
  `le_of_boydHeight_eq_top`: rank base-change invariance and characterization of infinite height.
* `ofReal_le_enat_iff`, `coe_real_le_coe_enat_iff`, `intVecSupNorm_vecMul_le`,
  `le_boydHeight_torusHom_comp_of_ereal`, `le_boydHeight_torusHom_comp_of_real`,
  `le_matrixBoydHeight_comp_of_nat`, `le_boydHeight_torusHom_comp_of_nat`,
  `le_boydHeight_torusHom_comp_torusCochar_of_nat`,
  `le_boydHeight_torusHom_comp_torusCochar_of_ereal`,
  `le_boydHeight_torusHom_comp_torusCochar_of_real`: lower bounds for Boyd heights of compositions.
* `boydHeight_eq_top_of_two_le`, `surjective_of_two_le_boydHeight`: row-$1$ surjectivity criterion.

## Source correspondence

* Section 3 (`\label{height_section}`, lines 765--822) & Definition 3.1
  (`\label{boyd_height_definition}`, lines 810--821): `charSupNorm`, `boydHeight`, `intSupNorm`,
  `matrixBoydHeight`, `boydHeight_torusHom`, `boydHeight_torusCochar`, `matrixBoydHeight_col`.
* Proposition 3.2 (`\label{unbounded_lemma}`, lines 828--857): `geomBoydMatrix`,
  `le_boydHeight_geomBoydMatrix`, `boydHeight_geomBoydMatrix_eq`,
  `matrixBoydHeight_geomBoydMatrix_eq`, `exists_torusHom_le_boydHeight`,
  `exists_torusHom_ofReal_le_boydHeight`, `exists_torusCochar_le_boydHeight`,
  `not_bddAbove_boydHeight_nat`, `boydHeight_geomBoydMatrix_one_eq_top`,
  `boydHeight_geomBoydMatrix_one_two_ne`, `bddAbove_boydHeight_nat_fin_one`.
* Proposition 3.4 (`\label{infinite_height_lemma}`, lines 870--895): `rank_map_intCast`,
  `boydHeight_eq_top_iff_rank_eq`, `matrixBoydHeight_eq_top_iff_rank_eq`,
  `rank_eq_iff_surjective_torusHom`, `boydHeight_torusHom_eq_top_iff_surjective`,
  `boydHeight_eq_top_iff_surjective`, `boydHeight_infinite_tfae`,
  `le_of_matrixBoydHeight_eq_top`, `le_of_boydHeight_eq_top`.
* Proposition 3.5 (`\label{TP_prop}`, lines 903--947): `ofReal_le_enat_iff`,
  `coe_real_le_coe_enat_iff`, `intVecSupNorm_vecMul_le`, `le_boydHeight_torusHom_comp_of_ereal`,
  `le_boydHeight_torusHom_comp_of_real`, `le_matrixBoydHeight_comp_of_nat`,
  `le_boydHeight_torusHom_comp_of_nat`, `le_boydHeight_torusHom_comp_torusCochar_of_nat`,
  `le_boydHeight_torusHom_comp_torusCochar_of_ereal`,
  `le_boydHeight_torusHom_comp_torusCochar_of_real`.
* Theorem 5.1 $n = 1$ proof step (lines 1548--1550): `boydHeight_eq_top_of_two_le`,
  `surjective_of_two_le_boydHeight`.

## Formalization Notes

* **Proposition 3.2 (`\label{unbounded_lemma}`, lines 828--857) at the boundary case $n = 1$
  (`arXiv:2508.05910v1`)**: Proposition 3.2 is stated for arbitrary positive integers $m, n, b$,
  asserting that the $n \times m$ matrix $A$ with $(i, j)$-entry $b^{i - 1}$ satisfies
  $\mu(q_A) = b$ and that the values of $\mu$ on $\mathrm{Hom}(\mathbb{T}^m, \mathbb{T}^n)$ are
  unbounded. When $n = 1$ and $m \ge 1$, the matrix $A = [1, \dots, 1] \in M_{1, m}(\mathbb{Z})$
  has no nonzero row vector $v \in \mathbb{Z}^1$ satisfying $v \cdot A = 0$ (the upper-bound
  witness $v = (-b, 1, 0, \dots, 0)$ in line 847 requires $n \ge 2$), so Definition 3.1 gives
  $\mu(q_A) = \infty$ (`boydHeight_geomBoydMatrix_one_eq_top`), and for $n = 1, m = 1, b = 2$ one
  has $\mu(q_A) \neq 2$ (`boydHeight_geomBoydMatrix_one_two_ne`); moreover, finite Boyd-height
  values on $\mathrm{Hom}(\mathbb{T}^m, \mathbb{T}^1)$ are bounded above by $1$
  (`bddAbove_boydHeight_nat_fin_one`). Meanwhile, $\mu(q_A) \ge b$ (`le_boydHeight_geomBoydMatrix`)
  and existence of homomorphisms with $\mu(\varphi) \ge b$ in $\mathbb{N}_\infty$
  (`exists_torusHom_le_boydHeight`) hold for all $m \ge 1$ and $n \ge 0$ (sufficing for Section 5,
  line 1512), while $\mu(q_A) = b$ (`boydHeight_geomBoydMatrix_eq`) and unboundedness of finite
  Boyd heights (`not_bddAbove_boydHeight_nat`) hold for all $n \ge 2$, $m \ge 1$, and $b \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2508_05910

open scoped BigOperators ENNReal NNReal Matrix

/-! ### Character Supremum Norm and Homomorphism Boyd Height -/

/-- The $\ell^\infty$ weight norm $\lVert \chi \rVert = \lVert v \rVert_\infty$ of a continuous
character `χ : (Fin n → Circle) →ₜ* Circle` corresponding to `v : Fin n → ℤ`. -/
noncomputable def charSupNorm {n : ℕ} (χ : (Fin n → Circle) →ₜ* Circle) : ℕ :=
  MvPolynomial.intVecSupNorm
    (TauCeti.finiteProductCircleCharacters.symm (χ : PontryaginDual (Fin n → Circle))).toAdd

theorem charSupNorm_def {n : ℕ} (χ : (Fin n → Circle) →ₜ* Circle) :
    charSupNorm χ = MvPolynomial.intVecSupNorm
      (TauCeti.finiteProductCircleCharacters.symm (χ : PontryaginDual (Fin n → Circle))).toAdd :=
  rfl

@[simp, grind =] theorem charSupNorm_circleProductCharacter {n : ℕ} (v : Fin n → ℤ) :
    charSupNorm (TauCeti.circleProductCharacter v : (Fin n → Circle) →ₜ* Circle) =
      MvPolynomial.intVecSupNorm v := by
  change MvPolynomial.intVecSupNorm
    (TauCeti.finiteProductCircleCharacters.symm (TauCeti.circleProductCharacter v)).toAdd = _
  rw [TauCeti.finiteProductCircleCharacters_symm_circleProductCharacter]

@[simp, grind =] theorem charSupNorm_one {n : ℕ} :
    charSupNorm (1 : (Fin n → Circle) →ₜ* Circle) = 0 := by
  have h1 : (1 : (Fin n → Circle) →ₜ* Circle) =
      (TauCeti.circleProductCharacter (0 : Fin n → ℤ) : (Fin n → Circle) →ₜ* Circle) :=
    TauCeti.circleProductCharacter_zero.symm
  rw [h1, charSupNorm_circleProductCharacter, MvPolynomial.intVecSupNorm_zero]

@[simp, grind =] theorem charSupNorm_inv {n : ℕ} (χ : (Fin n → Circle) →ₜ* Circle) :
    charSupNorm χ⁻¹ = charSupNorm χ := by
  let ψ : PontryaginDual (Fin n → Circle) := χ
  change MvPolynomial.intVecSupNorm (TauCeti.finiteProductCircleCharacters.symm ψ⁻¹).toAdd =
    MvPolynomial.intVecSupNorm (TauCeti.finiteProductCircleCharacters.symm ψ).toAdd
  rw [map_inv, toAdd_inv, MvPolynomial.intVecSupNorm_neg]

@[simp, grind =] theorem charSupNorm_eq_zero_iff {n : ℕ} {χ : (Fin n → Circle) →ₜ* Circle} :
    charSupNorm χ = 0 ↔ χ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ charSupNorm_one⟩
  rw [charSupNorm_def, MvPolynomial.intVecSupNorm_eq_zero_iff] at h
  have h' : TauCeti.circleProductCharacter
      (TauCeti.finiteProductCircleCharacters.symm (χ : PontryaginDual (Fin n → Circle))).toAdd =
        (1 : PontryaginDual (Fin n → Circle)) := by rw [h, TauCeti.circleProductCharacter_zero]
  exact (TauCeti.circleProductCharacter_finiteProductCircleCharacters_symm χ).symm.trans h'

/-- Every nontrivial character `χ : (Fin n → Circle) →ₜ* Circle` has norm at least `1`. -/
theorem one_le_charSupNorm_of_ne_one {n : ℕ} {χ : (Fin n → Circle) →ₜ* Circle} (hχ : χ ≠ 1) :
    1 ≤ charSupNorm χ :=
  Nat.one_le_iff_ne_zero.mpr (mt charSupNorm_eq_zero_iff.mp hχ)

/-- The Boyd height $\mu(\varphi) \in \mathbb{N}_\infty$ of a continuous homomorphism
`φ : G →ₜ* (Fin n → Circle)`, defined as the infimum of `charSupNorm χ` over all nontrivial
continuous characters `χ : (Fin n → Circle) →ₜ* Circle` annihilating `φ` (with `⊤` if none
exist). -/
noncomputable def boydHeight {G : Type*} [TopologicalSpace G] [Monoid G] {n : ℕ}
    (φ : G →ₜ* (Fin n → Circle)) : ℕ∞ :=
  sInf { (charSupNorm χ : ℕ∞) |
    (χ : (Fin n → Circle) →ₜ* Circle) (_ : χ ≠ 1) (_ : χ.comp φ = 1) }

theorem boydHeight_def {G : Type*} [TopologicalSpace G] [Monoid G] {n : ℕ}
    (φ : G →ₜ* (Fin n → Circle)) :
    boydHeight φ = sInf { (charSupNorm χ : ℕ∞) |
      (χ : (Fin n → Circle) →ₜ* Circle) (_ : χ ≠ 1) (_ : χ.comp φ = 1) } := rfl

/-- Any nontrivial character `χ` annihilating `φ` bounds `boydHeight φ` above by `charSupNorm χ`. -/
theorem boydHeight_le_of_comp_eq_one {G : Type*} [TopologicalSpace G] [Monoid G] {n : ℕ}
    {φ : G →ₜ* (Fin n → Circle)} {χ : (Fin n → Circle) →ₜ* Circle}
    (hχ : χ ≠ 1) (hcomp : χ.comp φ = 1) : boydHeight φ ≤ charSupNorm χ :=
  sInf_le ⟨χ, hχ, hcomp, rfl⟩

theorem le_boydHeight_iff {G : Type*} [TopologicalSpace G] [Monoid G] {n : ℕ}
    {φ : G →ₜ* (Fin n → Circle)} {a : ℕ∞} :
    a ≤ boydHeight φ ↔
      ∀ χ : (Fin n → Circle) →ₜ* Circle, χ ≠ 1 → χ.comp φ = 1 → a ≤ (charSupNorm χ : ℕ∞) := by
  rw [boydHeight_def, le_sInf_iff]
  refine ⟨fun h χ hχ hcomp ↦ h _ ⟨χ, hχ, hcomp, rfl⟩, ?_⟩
  rintro h _ ⟨χ, hχ, hcomp, rfl⟩; exact h χ hχ hcomp

theorem natCast_le_boydHeight_iff {G : Type*} [TopologicalSpace G] [Monoid G] {n : ℕ}
    {φ : G →ₜ* (Fin n → Circle)} {N : ℕ} :
    (N : ℕ∞) ≤ boydHeight φ ↔
      ∀ χ : (Fin n → Circle) →ₜ* Circle, χ ≠ 1 → χ.comp φ = 1 → N ≤ charSupNorm χ := by
  simp [le_boydHeight_iff]

/-- The Boyd height of every continuous homomorphism into `Fin n → Circle` is at least `1`. -/
theorem one_le_boydHeight {G : Type*} [TopologicalSpace G] [Monoid G] {n : ℕ}
    (φ : G →ₜ* (Fin n → Circle)) : 1 ≤ boydHeight φ :=
  le_boydHeight_iff.mpr fun _ hχ _ ↦ by exact_mod_cast one_le_charSupNorm_of_ne_one hχ

/-- Precomposing with any continuous homomorphism can only decrease or preserve Boyd height. -/
theorem boydHeight_comp_le {H G : Type*} [TopologicalSpace H] [Monoid H] [TopologicalSpace G]
    [Monoid G] {n : ℕ} (φ : G →ₜ* (Fin n → Circle)) (ψ : H →ₜ* G) :
    boydHeight (φ.comp ψ) ≤ boydHeight φ :=
  le_boydHeight_iff.mpr fun _ hχ hcomp ↦ boydHeight_le_of_comp_eq_one hχ
    (ContinuousMonoidHom.ext fun h ↦ by simpa using DFunLike.congr_fun hcomp (ψ h))

/-- Precomposing with a surjective continuous homomorphism preserves Boyd height. -/
theorem boydHeight_comp_of_surjective {H G : Type*} [TopologicalSpace H] [Monoid H]
    [TopologicalSpace G] [Monoid G] {n : ℕ} (φ : G →ₜ* (Fin n → Circle)) {ψ : H →ₜ* G}
    (hψ : Function.Surjective ψ) : boydHeight (φ.comp ψ) = boydHeight φ := by
  refine le_antisymm (boydHeight_comp_le φ ψ) (le_boydHeight_iff.mpr fun χ hχ hcomp ↦ ?_)
  refine boydHeight_le_of_comp_eq_one hχ (ContinuousMonoidHom.ext fun g ↦ ?_)
  obtain ⟨h, rfl⟩ := hψ g
  exact DFunLike.congr_fun hcomp h

/-- Every surjective continuous homomorphism into `Fin n → Circle` has infinite Boyd height. -/
theorem boydHeight_eq_top_of_surjective {G : Type*} [TopologicalSpace G] [Monoid G] {n : ℕ}
    {φ : G →ₜ* (Fin n → Circle)} (hφ : Function.Surjective φ) : boydHeight φ = ⊤ := by
  rw [eq_top_iff, le_boydHeight_iff]
  intro χ hχ hcomp
  refine False.elim (hχ (ContinuousMonoidHom.ext fun z ↦ ?_))
  obtain ⟨g, rfl⟩ := hφ z
  exact DFunLike.congr_fun hcomp g

@[simp] theorem boydHeight_id {n : ℕ} : boydHeight (ContinuousMonoidHom.id (Fin n → Circle)) = ⊤ :=
  boydHeight_eq_top_of_surjective Function.surjective_id

@[simp] theorem boydHeight_one_of_pos {G : Type*} [TopologicalSpace G] [Monoid G] {n : ℕ}
    (hn : 1 ≤ n) : boydHeight (1 : G →ₜ* (Fin n → Circle)) = 1 := by
  refine le_antisymm ?_ (one_le_boydHeight _)
  let i₀ : Fin n := ⟨0, hn⟩
  let v : Fin n → ℤ := Pi.single i₀ 1
  let χ : (Fin n → Circle) →ₜ* Circle := TauCeti.circleProductCharacter v
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h i₀
  have hχ : χ ≠ 1 := by
    rw [ne_eq, ← charSupNorm_eq_zero_iff]
    change charSupNorm (TauCeti.circleProductCharacter v : (Fin n → Circle) →ₜ* Circle) ≠ 0
    rwa [charSupNorm_circleProductCharacter, ne_eq, MvPolynomial.intVecSupNorm_eq_zero_iff]
  have hcomp : χ.comp (1 : G →ₜ* (Fin n → Circle)) = 1 :=
    ContinuousMonoidHom.ext fun _ ↦ map_one χ
  have hnorm : charSupNorm χ ≤ 1 := by
    change charSupNorm (TauCeti.circleProductCharacter v : (Fin n → Circle) →ₜ* Circle) ≤ 1
    rw [charSupNorm_circleProductCharacter]
    exact MvPolynomial.intVecSupNorm_le_iff.mpr fun j ↦ by by_cases hj : j = i₀ <;> simp [v, hj]
  exact (boydHeight_le_of_comp_eq_one hχ hcomp).trans (by exact_mod_cast hnorm)

@[simp] theorem boydHeight_fin_zero {G : Type*} [TopologicalSpace G] [Monoid G]
    (φ : G →ₜ* (Fin 0 → Circle)) : boydHeight φ = ⊤ :=
  boydHeight_eq_top_of_surjective fun z ↦ ⟨1, Subsingleton.elim _ z⟩

/-! ### Matrix Supremum Norm, Matrix Boyd Height, and Equivalence Bridges -/

/-- Entrywise $\ell^\infty$ norm $\max_{i, j} \lvert A_{i, j} \rvert$ of an integer matrix `A`. -/
def intSupNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : ℕ :=
  Finset.univ.sup fun ij : Fin n × Fin m ↦ (A ij.1 ij.2).natAbs

theorem intSupNorm_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    intSupNorm A = Finset.univ.sup fun ij : Fin n × Fin m ↦ (A ij.1 ij.2).natAbs := rfl

theorem intSupNorm_le_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ} {N : ℕ} :
    intSupNorm A ≤ N ↔ ∀ i j, (A i j).natAbs ≤ N :=
  Finset.sup_le_iff.trans
    ⟨fun h i j ↦ h (i, j) (Finset.mem_univ (i, j)), fun h ij _ ↦ h ij.1 ij.2⟩

/-- Every entry's `natAbs` is bounded above by `intSupNorm A`. -/
theorem natAbs_le_intSupNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) :
    (A i j).natAbs ≤ intSupNorm A :=
  Finset.le_sup (f := fun ij : Fin n × Fin m ↦ (A ij.1 ij.2).natAbs) (Finset.mem_univ (i, j))

/-- Every entry's absolute value `|A i j|` is bounded above by `(intSupNorm A : ℤ)`. -/
theorem abs_le_intSupNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) :
    |A i j| ≤ (intSupNorm A : ℤ) :=
  (Int.natCast_natAbs (A i j)).symm.trans_le (Nat.cast_le.mpr (natAbs_le_intSupNorm A i j))

@[simp, grind =] theorem intSupNorm_zero {n m : ℕ} :
    intSupNorm (0 : Matrix (Fin n) (Fin m) ℤ) = 0 := by simp [intSupNorm_def]

@[simp, grind =] theorem intSupNorm_neg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    intSupNorm (-A) = intSupNorm A := by simp [intSupNorm_def]

@[simp, grind =] theorem intSupNorm_eq_zero_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ} :
    intSupNorm A = 0 ↔ A = 0 := by
  rw [← Nat.le_zero, intSupNorm_le_iff]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h i j)),
    fun h ↦ by simp [h]⟩

/-- The Boyd height $\mu(A) \in \mathbb{N}_\infty$ of `A : Matrix (Fin n) (Fin m) ℤ`, defined as
the infimum of $\lVert v \rVert_\infty$ over all nonzero row vectors $v \in \mathbb{Z}^n$ with
`Matrix.vecMul v A = 0` (and `⊤` if no such vector exists). -/
noncomputable def matrixBoydHeight {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : ℕ∞ :=
  sInf { (MvPolynomial.intVecSupNorm v : ℕ∞) |
    (v : Fin n → ℤ) (_ : v ≠ 0) (_ : Matrix.vecMul v A = 0) }

theorem matrixBoydHeight_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    matrixBoydHeight A = sInf { (MvPolynomial.intVecSupNorm v : ℕ∞) |
      (v : Fin n → ℤ) (_ : v ≠ 0) (_ : Matrix.vecMul v A = 0) } := rfl

/-- Any nonzero row vector `v` in the left kernel of `A` bounds `matrixBoydHeight A` above by
`MvPolynomial.intVecSupNorm v`. -/
theorem matrixBoydHeight_le_of_vecMul_eq_zero {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {v : Fin n → ℤ} (hv : v ≠ 0) (hvec : Matrix.vecMul v A = 0) :
    matrixBoydHeight A ≤ MvPolynomial.intVecSupNorm v :=
  sInf_le ⟨v, hv, hvec, rfl⟩

theorem le_matrixBoydHeight_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ} {a : ℕ∞} :
    a ≤ matrixBoydHeight A ↔
      ∀ v : Fin n → ℤ, v ≠ 0 → Matrix.vecMul v A = 0 → a ≤ (MvPolynomial.intVecSupNorm v : ℕ∞) := by
  rw [matrixBoydHeight_def, le_sInf_iff]
  refine ⟨fun h v hv hvec ↦ h _ ⟨v, hv, hvec, rfl⟩, ?_⟩
  rintro h _ ⟨v, hv, hvec, rfl⟩; exact h v hv hvec

theorem natCast_le_matrixBoydHeight_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ} {N : ℕ} :
    (N : ℕ∞) ≤ matrixBoydHeight A ↔
      ∀ v : Fin n → ℤ, v ≠ 0 → Matrix.vecMul v A = 0 → N ≤ MvPolynomial.intVecSupNorm v := by
  simp [le_matrixBoydHeight_iff]

/-- The Boyd height of every integer matrix is at least `1`. -/
theorem one_le_matrixBoydHeight {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    1 ≤ matrixBoydHeight A :=
  le_matrixBoydHeight_iff.mpr fun _ hv _ ↦ by
    exact_mod_cast MvPolynomial.one_le_intVecSupNorm_of_ne_zero hv

/-- Homomorphism Boyd height of `torusHom A` equals matrix Boyd height `matrixBoydHeight A`. -/
@[simp, grind =] theorem boydHeight_torusHom {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    boydHeight (torusHom A) = matrixBoydHeight A := by
  rw [boydHeight_def, matrixBoydHeight_def]
  congr 1; ext x; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨χ, hχ, hcomp, rfl⟩
    let v : Fin n → ℤ :=
      (TauCeti.finiteProductCircleCharacters.symm (χ : PontryaginDual (Fin n → Circle))).toAdd
    have hχv : (TauCeti.circleProductCharacter v : (Fin n → Circle) →ₜ* Circle) = χ :=
      TauCeti.circleProductCharacter_finiteProductCircleCharacters_symm χ
    refine ⟨v, fun hv ↦ hχ (by rw [← hχv, hv]; exact TauCeti.circleProductCharacter_zero), ?_, rfl⟩
    apply TauCeti.circleProductCharacter_injective
    rw [TauCeti.circleProductCharacter_zero]
    have hcomp' : (TauCeti.circleProductCharacter v :
        (Fin n → Circle) →ₜ* Circle).comp (torusHom A) = 1 := by rwa [hχv]
    exact (circleProductCharacter_comp_torusHom v A).symm.trans hcomp'
  · rintro ⟨v, hv, hvec, rfl⟩
    refine ⟨TauCeti.circleProductCharacter v, fun hχ ↦ hv (TauCeti.circleProductCharacter_injective
      (hχ.trans TauCeti.circleProductCharacter_zero.symm)), ?_,
      congrArg Nat.cast (charSupNorm_circleProductCharacter v)⟩
    rw [circleProductCharacter_comp_torusHom, hvec]
    exact TauCeti.circleProductCharacter_zero

/-- The Boyd height of an `n × 1` column matrix with entries `r` agrees with
`MvPolynomial.boydHeight r`. -/
@[simp] theorem matrixBoydHeight_col {n : ℕ} (r : Fin n → ℤ) :
    matrixBoydHeight (Matrix.of fun i (_ : Fin 1) ↦ r i) = MvPolynomial.boydHeight r := by
  rw [matrixBoydHeight_def, MvPolynomial.boydHeight_def]
  congr 1; ext x; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun v ↦ exists_congr fun _ ↦ ?_
  have hiff : Matrix.vecMul v (Matrix.of fun i (_ : Fin 1) ↦ r i) = 0 ↔
      ∑ i : Fin n, v i * r i = 0 :=
    ⟨fun h ↦ by simpa [Matrix.vecMul, dotProduct] using congrFun h 0,
      fun h ↦ funext fun j ↦ by
        rw [Subsingleton.elim j 0]; simpa [Matrix.vecMul, dotProduct] using h⟩
  rw [hiff]

/-- Homomorphism Boyd height of `torusCochar r` agrees with `MvPolynomial.boydHeight r`. -/
@[simp, grind =] theorem boydHeight_torusCochar {n : ℕ} (r : Fin n → ℤ) :
    boydHeight (torusCochar r) = MvPolynomial.boydHeight r := by
  rw [← torusHom_comp_equivFinOne r, boydHeight_comp_of_surjective _ equivFinOne.surjective,
    boydHeight_torusHom, matrixBoydHeight_col]

/-! ### Geometric Base-$b$ Matrices, Unboundedness, and the $n = 1$ Boundary Case -/

/-- The `n × m` integer matrix whose `(i, j)`-entry is `b ^ (i : ℕ)`, repeating the geometric
column `(1, b, b^2, ..., b^{n - 1})` across all `m` columns. -/
def geomBoydMatrix (n m b : ℕ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun (i : Fin n) (_ : Fin m) ↦ (b : ℤ) ^ (i : ℕ)

theorem geomBoydMatrix_def (n m b : ℕ) :
    geomBoydMatrix n m b = Matrix.of fun (i : Fin n) (_ : Fin m) ↦ (b : ℤ) ^ (i : ℕ) := rfl

@[simp, grind =] theorem geomBoydMatrix_apply (n m b : ℕ) (i : Fin n) (j : Fin m) :
    geomBoydMatrix n m b i j = (b : ℤ) ^ (i : ℕ) := rfl

private theorem matrixBoydHeight_geomBoydMatrix_eq_boydHeight_geomIntVec {n m : ℕ} (hm : 1 ≤ m)
    (b : ℕ) : matrixBoydHeight (geomBoydMatrix n m b) =
      MvPolynomial.boydHeight (MvPolynomial.geomIntVec n b) := by
  rw [matrixBoydHeight_def, MvPolynomial.boydHeight_def]
  congr 1; ext x; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun v ↦ exists_congr fun _ ↦ ?_
  have hiff : Matrix.vecMul v (geomBoydMatrix n m b) = 0 ↔
      ∑ i : Fin n, v i * MvPolynomial.geomIntVec n b i = 0 :=
    ⟨fun h ↦ by simpa [Matrix.vecMul, dotProduct] using congrFun h ⟨0, hm⟩,
      fun h ↦ funext fun _ ↦ by simpa [Matrix.vecMul, dotProduct] using h⟩
  rw [hiff]

/-- For `1 ≤ m`, `1 ≤ b`, and any `n : ℕ`, the homomorphism Boyd height of `geomBoydMatrix n m b`
is at least `b`. -/
theorem le_boydHeight_geomBoydMatrix {n m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) :
    (b : ℕ∞) ≤ boydHeight (torusHom (geomBoydMatrix n m b)) := by
  rw [boydHeight_torusHom, matrixBoydHeight_geomBoydMatrix_eq_boydHeight_geomIntVec hm]
  exact MvPolynomial.le_boydHeight_geomIntVec hb

/-- For `2 ≤ n`, `1 ≤ m`, and `1 ≤ b`, the homomorphism Boyd height of `geomBoydMatrix n m b`
equals `b`. -/
theorem boydHeight_geomBoydMatrix_eq {n m b : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hb : 1 ≤ b) :
    boydHeight (torusHom (geomBoydMatrix n m b)) = (b : ℕ∞) := by
  rw [boydHeight_torusHom, matrixBoydHeight_geomBoydMatrix_eq_boydHeight_geomIntVec hm,
    MvPolynomial.boydHeight_geomIntVec_eq hn hb]

/-- Matrix-level form of `boydHeight_geomBoydMatrix_eq` for `2 ≤ n`, `1 ≤ m`, and `1 ≤ b`. -/
theorem matrixBoydHeight_geomBoydMatrix_eq {n m b : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hb : 1 ≤ b) :
    matrixBoydHeight (geomBoydMatrix n m b) = (b : ℕ∞) := by
  rw [← boydHeight_torusHom, boydHeight_geomBoydMatrix_eq hn hm hb]

/-- At boundary dimension `n = 1` with `1 ≤ m`, `geomBoydMatrix 1 m b` has infinite Boyd height. -/
theorem boydHeight_geomBoydMatrix_one_eq_top {m : ℕ} (hm : 1 ≤ m) (b : ℕ) :
    boydHeight (torusHom (geomBoydMatrix 1 m b)) = ⊤ := by
  rw [boydHeight_torusHom, eq_top_iff, le_matrixBoydHeight_iff]
  intro v hv hvec
  refine False.elim (hv (funext fun i ↦ ?_))
  rw [Subsingleton.elim i 0]
  simpa [Matrix.vecMul, dotProduct] using congrFun hvec ⟨0, hm⟩

/-- Counterexample witnessing that for `n = 1`, `m = 1`, `b = 2`, the Boyd height of
`geomBoydMatrix 1 1 2` is `⊤` rather than `2`. -/
theorem boydHeight_geomBoydMatrix_one_two_ne :
    boydHeight (torusHom (geomBoydMatrix 1 1 2)) ≠ (2 : ℕ∞) := by
  rw [boydHeight_geomBoydMatrix_one_eq_top le_rfl 2]; simp

/-- A real bound `b : ℝ` satisfies `ENNReal.ofReal b ≤ (μ : ℝ≥0∞)` iff `(⌈b⌉₊ : ℕ∞) ≤ μ`. -/
theorem ofReal_le_enat_iff {b : ℝ} {μ : ℕ∞} :
    ENNReal.ofReal b ≤ (μ : ℝ≥0∞) ↔ (⌈b⌉₊ : ℕ∞) ≤ μ := by
  cases μ with
  | top => simp
  | coe k =>
    change ENNReal.ofReal b ≤ (k : ℝ≥0∞) ↔ (⌈b⌉₊ : ℕ∞) ≤ (k : ℕ∞)
    rw [Nat.cast_le, Nat.ceil_le]
    refine ⟨fun h ↦ ?_, fun h ↦ (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_natCast k)⟩
    rcases le_or_gt b 0 with hb | hb
    · exact hb.trans (Nat.cast_nonneg k)
    · simpa [ENNReal.toReal_ofReal hb.le] using ENNReal.toReal_mono (ENNReal.natCast_ne_top k) h

/-- For `1 ≤ m` and any `n, b : ℕ`, there exists `φ : (Fin m → Circle) →ₜ* (Fin n → Circle)` with
`(b : ℕ∞) ≤ boydHeight φ`. -/
theorem exists_torusHom_le_boydHeight {m n : ℕ} (hm : 1 ≤ m) (b : ℕ) :
    ∃ φ : (Fin m → Circle) →ₜ* (Fin n → Circle), (b : ℕ∞) ≤ boydHeight φ :=
  ⟨torusHom (geomBoydMatrix n m (max b 1)),
    (Nat.cast_le.mpr (le_max_left b 1)).trans (le_boydHeight_geomBoydMatrix hm (le_max_right b 1))⟩

/-- Real-bound form of `exists_torusHom_le_boydHeight` for `1 ≤ m` and any `n : ℕ` and `b : ℝ`. -/
theorem exists_torusHom_ofReal_le_boydHeight {m n : ℕ} (hm : 1 ≤ m) (b : ℝ) :
    ∃ φ : (Fin m → Circle) →ₜ* (Fin n → Circle), ENNReal.ofReal b ≤ (boydHeight φ : ℝ≥0∞) :=
  let ⟨φ, hφ⟩ := exists_torusHom_le_boydHeight (n := n) hm ⌈b⌉₊
  ⟨φ, ofReal_le_enat_iff.mpr hφ⟩

/-- For any `n, b : ℕ`, there exists `r : Fin n → ℤ` satisfying
`(b : ℕ∞) ≤ boydHeight (torusCochar r)`. -/
theorem exists_torusCochar_le_boydHeight (n b : ℕ) :
    ∃ r : Fin n → ℤ, (b : ℕ∞) ≤ boydHeight (torusCochar r) :=
  ⟨MvPolynomial.geomIntVec n (max b 1), by
    rw [boydHeight_torusCochar]
    exact (Nat.cast_le.mpr (le_max_left b 1)).trans
      (MvPolynomial.le_boydHeight_geomIntVec (le_max_right b 1))⟩

/-- For `2 ≤ n` and `1 ≤ m`, the set of finite natural-number values attained by `boydHeight` on
`(Fin m → Circle) →ₜ* (Fin n → Circle)` is not bounded above. -/
theorem not_bddAbove_boydHeight_nat {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ¬ BddAbove
      { k : ℕ | ∃ φ : (Fin m → Circle) →ₜ* (Fin n → Circle), boydHeight φ = (k : ℕ∞) } := by
  rintro ⟨B, hB⟩
  have hk := hB ⟨torusHom (geomBoydMatrix n m (B + 1)),
    boydHeight_geomBoydMatrix_eq hn hm (Nat.succ_pos B)⟩
  omega

/-! ### Rank Base-Change Invariance and Characterization of Infinite Boyd Height -/

/-- Extending scalars from `ℤ` to any characteristic-zero field `K` preserves matrix rank. -/
theorem rank_map_intCast {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) : (A.map (Int.castRingHom K)).rank = A.rank := by
  let N : Submodule ℤ (Fin n → ℤ) := LinearMap.range A.mulVecLin
  obtain ⟨r, bN⟩ := N.basisOfPid (Pi.basisFun ℤ (Fin n))
  have hrankA : A.rank = r := by
    change Module.finrank ℤ N = r
    rw [Module.finrank_eq_card_basis bN, Fintype.card_fin]
  let v : Fin r → Fin n → ℤ := fun k ↦ (bN k : Fin n → ℤ)
  have hv_li : LinearIndependent ℤ v := bN.linearIndependent.map' N.subtype N.ker_subtype
  have hfaith : FaithfulSMul ℤ K :=
    ⟨fun h ↦ Int.cast_injective (α := K) (by simpa [zsmul_one] using h (1 : K))⟩
  let vK : Fin r → Fin n → K := fun k ↦ algebraMap ℤ K ∘ v k
  have hvK_li : LinearIndependent K vK :=
    (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := K) (v := v)).mpr hv_li
  let AK : Matrix (Fin n) (Fin m) K := A.map (Int.castRingHom K)
  have hspan_eq : LinearMap.range AK.mulVecLin = Submodule.span K (Set.range vK) := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hcol : A.col j ∈ N := ⟨Pi.single j 1, by simp⟩
      have hrepr : A.col j = ∑ k : Fin r, bN.repr ⟨A.col j, hcol⟩ k • v k := by
        simpa only [Submodule.coe_subtype, map_sum, map_smul, v] using
          congrArg N.subtype (bN.sum_repr ⟨A.col j, hcol⟩).symm
      have hcolK : AK.col j = ∑ k : Fin r, (bN.repr ⟨A.col j, hcol⟩ k : K) • vK k := by
        funext i
        have hi := congrFun hrepr i
        simp only [AK, Matrix.col_apply, Matrix.map_apply, eq_intCast, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, vK, Function.comp_apply, zsmul_eq_mul] at hi ⊢
        exact_mod_cast hi
      rw [hcolK]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨x, hx⟩ := (bN k).2
      refine ⟨fun j ↦ (x j : K), funext fun i ↦ ?_⟩
      have hi := congrFun hx i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, AK, Matrix.map_apply,
        eq_intCast, vK, Function.comp_apply, v] at hi ⊢
      exact_mod_cast hi
  calc
    AK.rank = Module.finrank K (LinearMap.range AK.mulVecLin) := rfl
    _ = Module.finrank K (Submodule.span K (Set.range vK)) := by rw [hspan_eq]
    _ = r := by rw [Module.finrank_eq_card_basis (Module.Basis.span hvK_li), Fintype.card_fin]
    _ = A.rank := hrankA.symm

private lemma rank_eq_of_matrixBoydHeight_eq_top {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hA : matrixBoydHeight A = ⊤) : A.rank = n := by
  by_contra hne
  have hlt : A.rank < n := lt_of_le_of_ne A.rank_le_height hne
  let AQ : Matrix (Fin n) (Fin m) ℚ := A.map (Int.castRingHom ℚ)
  have hrankQ : AQᵀ.rank < n := by rw [Matrix.rank_transpose, rank_map_intCast A]; exact hlt
  have hrn := LinearMap.finrank_range_add_finrank_ker AQᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change AQᵀ.rank + Module.finrank ℚ (LinearMap.ker AQᵀ.mulVecLin) = n at hrn
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker AQᵀ.mulVecLin) := by omega
  have hker_ne : LinearMap.ker AQᵀ.mulVecLin ≠ ⊥ := fun hbot ↦
    lt_irrefl 0 (by rwa [hbot, finrank_bot] at hker_pos)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_vec : AQ.vecMul w = 0 := by
    simpa [Matrix.mulVec_transpose] using LinearMap.mem_ker.mp hw_mem
  let D : ℕ := ∏ i : Fin n, (w i).den
  have hDQ_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ (w i).den_pos).ne'
  let v : Fin n → ℤ := fun i ↦ (w i).num * ∏ k ∈ Finset.univ.erase i, ((w k).den : ℤ)
  have hvQ (i : Fin n) : (v i : ℚ) = w i * (D : ℚ) := by
    have hprod : ((w i).den : ℚ) * (∏ k ∈ Finset.univ.erase i, ((w k).den : ℚ)) = (D : ℚ) := by
      simpa [D] using
        Finset.mul_prod_erase Finset.univ (fun k : Fin n ↦ ((w k).den : ℚ)) (Finset.mem_univ i)
    calc
      (v i : ℚ) = ((w i).num : ℚ) * ∏ k ∈ Finset.univ.erase i, ((w k).den : ℚ) := by simp [v]
      _ = (w i * ((w i).den : ℚ)) * ∏ k ∈ Finset.univ.erase i, ((w k).den : ℚ) := by
        rw [Rat.mul_den_eq_num]
      _ = w i * (D : ℚ) := by rw [mul_assoc, hprod]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne <| funext fun i ↦ by
    have hi : (v i : ℚ) = 0 := by simp [hv0]
    exact (mul_eq_zero.mp (hvQ i ▸ hi)).resolve_right hDQ_ne
  have hv_vec : Matrix.vecMul v A = 0 := funext fun j ↦ Int.cast_injective (α := ℚ) <| by
    have hj : AQ.vecMul w j = 0 := congrFun hw_vec j
    calc
      ((Matrix.vecMul v A j : ℤ) : ℚ) = ∑ i : Fin n, (v i : ℚ) * (A i j : ℚ) := by
        simp [Matrix.vecMul, dotProduct]
      _ = (∑ i : Fin n, w i * AQ i j) * (D : ℚ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hvQ i]; simp [AQ]; ring
      _ = ((0 : ℤ) : ℚ) := by simpa [Matrix.vecMul, dotProduct] using congrArg (· * (D : ℚ)) hj
  exact ((matrixBoydHeight_le_of_vecMul_eq_zero hv_ne hv_vec).trans_lt (ENat.natCast_lt_top _)).ne
    hA

private lemma surjective_torusHom_of_rank_eq {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hA : A.rank = n) : Function.Surjective (torusHom A) := by
  apply torusHom_surjective_of_mulVecLin_surjective
  change Function.Surjective (A.map (Int.castRingHom ℝ)).mulVec
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, rank_map_intCast A, Fintype.card_fin]
  exact hA

/-- For `A : Matrix (Fin n) (Fin m) ℤ`, `torusHom A` has infinite Boyd height iff `A.rank = n`. -/
theorem boydHeight_eq_top_iff_rank_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    boydHeight (torusHom A) = ⊤ ↔ A.rank = n :=
  ⟨fun h ↦ rank_eq_of_matrixBoydHeight_eq_top (by rwa [← boydHeight_torusHom]),
    fun h ↦ boydHeight_eq_top_of_surjective (surjective_torusHom_of_rank_eq h)⟩

/-- Matrix-level form of `boydHeight_eq_top_iff_rank_eq`: `matrixBoydHeight A = ⊤ ↔ A.rank = n`. -/
theorem matrixBoydHeight_eq_top_iff_rank_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    matrixBoydHeight A = ⊤ ↔ A.rank = n := by
  rw [← boydHeight_torusHom, boydHeight_eq_top_iff_rank_eq]

/-- `A : Matrix (Fin n) (Fin m) ℤ` has rank `n` if and only if `torusHom A` is surjective. -/
theorem rank_eq_iff_surjective_torusHom {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    A.rank = n ↔ Function.Surjective (torusHom A) :=
  ⟨surjective_torusHom_of_rank_eq, fun h ↦
    (boydHeight_eq_top_iff_rank_eq A).mp (boydHeight_eq_top_of_surjective h)⟩

/-- `torusHom A` has infinite Boyd height if and only if `torusHom A` is surjective. -/
theorem boydHeight_torusHom_eq_top_iff_surjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    boydHeight (torusHom A) = ⊤ ↔ Function.Surjective (torusHom A) :=
  (boydHeight_eq_top_iff_rank_eq A).trans (rank_eq_iff_surjective_torusHom A)

/-- A continuous torus homomorphism `φ : (Fin m → Circle) →ₜ* (Fin n → Circle)` has infinite Boyd
height if and only if `φ` is surjective. -/
theorem boydHeight_eq_top_iff_surjective {m n : ℕ} (φ : (Fin m → Circle) →ₜ* (Fin n → Circle)) :
    boydHeight φ = ⊤ ↔ Function.Surjective φ := by
  obtain ⟨A, rfl, -⟩ := existsUnique_torusHom φ
  exact boydHeight_torusHom_eq_top_iff_surjective A

/-- For `A : Matrix (Fin n) (Fin m) ℤ`, infinite Boyd height of `torusHom A`, full row rank
`A.rank = n`, and surjectivity of `torusHom A` are mutually equivalent. -/
theorem boydHeight_infinite_tfae {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    List.TFAE [boydHeight (torusHom A) = ⊤, A.rank = n, Function.Surjective (torusHom A)] :=
  List.tfae_cons_cons.mpr ⟨boydHeight_eq_top_iff_rank_eq A,
    List.tfae_cons_cons.mpr ⟨rank_eq_iff_surjective_torusHom A,
      List.tfae_iff_pairwise.mpr (List.pairwise_singleton _ _)⟩⟩

/-- If `A : Matrix (Fin n) (Fin m) ℤ` has infinite matrix Boyd height, then `n ≤ m`. -/
theorem le_of_matrixBoydHeight_eq_top {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hA : matrixBoydHeight A = ⊤) : n ≤ m := by
  rw [← (matrixBoydHeight_eq_top_iff_rank_eq A).mp hA]; exact A.rank_le_width

/-- If `φ : (Fin m → Circle) →ₜ* (Fin n → Circle)` has infinite Boyd height, then `n ≤ m`. -/
theorem le_of_boydHeight_eq_top {m n : ℕ} {φ : (Fin m → Circle) →ₜ* (Fin n → Circle)}
    (hφ : boydHeight φ = ⊤) : n ≤ m := by
  obtain ⟨A, rfl, -⟩ := existsUnique_torusHom φ
  exact le_of_matrixBoydHeight_eq_top (by rwa [← boydHeight_torusHom])

/-! ### Composition Lower Bounds for Boyd Heights -/

/-- Submultiplicative $\ell^\infty$ bound for vector-matrix multiplication:
`intVecSupNorm (vecMul v B) ≤ l * intSupNorm B * intVecSupNorm v`. -/
theorem intVecSupNorm_vecMul_le {l m : ℕ} (v : Fin l → ℤ) (B : Matrix (Fin l) (Fin m) ℤ) :
    MvPolynomial.intVecSupNorm (Matrix.vecMul v B) ≤
      l * intSupNorm B * MvPolynomial.intVecSupNorm v := by
  refine MvPolynomial.intVecSupNorm_le_iff.mpr fun j ↦ ?_
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  calc
    |Matrix.vecMul v B j| = |∑ i : Fin l, v i * B i j| := rfl
    _ ≤ ∑ i : Fin l, |v i * B i j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin l, |v i| * |B i j| := Finset.sum_congr rfl fun i _ ↦ abs_mul (v i) (B i j)
    _ ≤ ∑ _i : Fin l, (MvPolynomial.intVecSupNorm v : ℤ) * (intSupNorm B : ℤ) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul (MvPolynomial.abs_le_intVecSupNorm v i)
        (abs_le_intSupNorm B i j) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = ((l * intSupNorm B * MvPolynomial.intVecSupNorm v : ℕ) : ℤ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring

/-- Real-bound composition lower bound for Boyd heights: if `A : Matrix (Fin m) (Fin n) ℤ`,
`B : Matrix (Fin l) (Fin m) ℤ`, and `b : ℝ` satisfy `μ(q_A) ≥ l ‖B‖_∞ b` and `μ(q_B) ≥ b`, then
`μ(q_B ∘ q_A) ≥ b`. -/
theorem le_boydHeight_torusHom_comp_of_real {l m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin l) (Fin m) ℤ) {b : ℝ}
    (hA : ENNReal.ofReal ((l : ℝ) * (intSupNorm B : ℝ) * b) ≤ (boydHeight (torusHom A) : ℝ≥0∞))
    (hB : ENNReal.ofReal b ≤ (boydHeight (torusHom B) : ℝ≥0∞)) :
    ENNReal.ofReal b ≤ (boydHeight ((torusHom B).comp (torusHom A)) : ℝ≥0∞) := by
  rcases le_or_gt b 0 with hb0 | hb0
  · simp [ENNReal.ofReal_eq_zero.mpr hb0]
  rw [torusHom_comp, boydHeight_torusHom, ofReal_le_enat_iff, natCast_le_matrixBoydHeight_iff]
  rw [boydHeight_torusHom, ofReal_le_enat_iff] at hA hB
  intro v hv hvec
  let w : Fin m → ℤ := Matrix.vecMul v B
  by_cases hw : w = 0
  · exact natCast_le_matrixBoydHeight_iff.mp hB v hv hw
  · have hwA : Matrix.vecMul w A = 0 := by simpa only [w, Matrix.vecMul_vecMul] using hvec
    have hreal_w : (l : ℝ) * (intSupNorm B : ℝ) * b ≤ (MvPolynomial.intVecSupNorm w : ℝ) :=
      Nat.ceil_le.mp (natCast_le_matrixBoydHeight_iff.mp hA w hw hwA)
    have hsub : (MvPolynomial.intVecSupNorm w : ℝ) ≤
        (l : ℝ) * (intSupNorm B : ℝ) * (MvPolynomial.intVecSupNorm v : ℝ) := by
      exact_mod_cast intVecSupNorm_vecMul_le v B
    have hl_pos : 0 < l := by
      by_contra hl0; obtain rfl : l = 0 := by omega
      exact hv (Subsingleton.elim v 0)
    have hB_pos : 0 < intSupNorm B := Nat.pos_of_ne_zero fun hB0 ↦ hw <| by
      dsimp only [w]; rw [intSupNorm_eq_zero_iff.mp hB0]; simp
    have hcoef_pos : 0 < (l : ℝ) * (intSupNorm B : ℝ) := by positivity
    exact Nat.ceil_le.mpr (le_of_mul_le_mul_left (hreal_w.trans hsub) hcoef_pos)

/-- Natural-number composition lower bound for matrix Boyd heights: if
`l * intSupNorm B * b ≤ matrixBoydHeight A` and `b ≤ matrixBoydHeight B`, then
`b ≤ matrixBoydHeight (B * A)`. -/
theorem le_matrixBoydHeight_comp_of_nat {l m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin l) (Fin m) ℤ) {b : ℕ}
    (hA : ((l * intSupNorm B * b : ℕ) : ℕ∞) ≤ matrixBoydHeight A)
    (hB : (b : ℕ∞) ≤ matrixBoydHeight B) : (b : ℕ∞) ≤ matrixBoydHeight (B * A) := by
  have hcast : (l : ℝ) * (intSupNorm B : ℝ) * (b : ℝ) = ((l * intSupNorm B * b : ℕ) : ℝ) := by
    push_cast; rfl
  have hreal := le_boydHeight_torusHom_comp_of_real A B (b := (b : ℝ))
    (by rw [boydHeight_torusHom, ofReal_le_enat_iff, hcast, Nat.ceil_natCast]; exact hA)
    (by rw [boydHeight_torusHom, ofReal_le_enat_iff, Nat.ceil_natCast]; exact hB)
  rwa [torusHom_comp, boydHeight_torusHom, ofReal_le_enat_iff, Nat.ceil_natCast] at hreal

/-- Homomorphism form of `le_matrixBoydHeight_comp_of_nat` for `b : ℕ`. -/
theorem le_boydHeight_torusHom_comp_of_nat {l m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin l) (Fin m) ℤ) {b : ℕ}
    (hA : ((l * intSupNorm B * b : ℕ) : ℕ∞) ≤ boydHeight (torusHom A))
    (hB : (b : ℕ∞) ≤ boydHeight (torusHom B)) :
    (b : ℕ∞) ≤ boydHeight ((torusHom B).comp (torusHom A)) := by
  rw [torusHom_comp, boydHeight_torusHom]
  rw [boydHeight_torusHom] at hA hB
  exact le_matrixBoydHeight_comp_of_nat A B hA hB

private lemma boydHeight_torusHom_comp_torusCochar_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (r : Fin m → ℤ) :
    boydHeight ((torusHom A).comp (torusCochar r)) =
      boydHeight ((torusHom A).comp (torusHom (Matrix.of fun j (_ : Fin 1) ↦ r j))) := by
  have hassoc : (torusHom A).comp (torusCochar r) =
      ((torusHom A).comp (torusHom (Matrix.of fun j (_ : Fin 1) ↦ r j))).comp
        (equivFinOne : Circle →ₜ* (Fin 1 → Circle)) := by
    rw [← torusHom_comp_equivFinOne r]; exact ContinuousMonoidHom.ext fun _ ↦ rfl
  rw [hassoc, boydHeight_comp_of_surjective _ equivFinOne.surjective]

/-- Cocharacter composition lower bound (`ℕ` form): if `n * intSupNorm A * b ≤ μ(q_r)` and
`b ≤ μ(q_A)`, then `b ≤ μ(q_A ∘ q_r)`. -/
theorem le_boydHeight_torusHom_comp_torusCochar_of_nat {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (r : Fin m → ℤ) {b : ℕ}
    (hr : ((n * intSupNorm A * b : ℕ) : ℕ∞) ≤ boydHeight (torusCochar r))
    (hA : (b : ℕ∞) ≤ boydHeight (torusHom A)) :
    (b : ℕ∞) ≤ boydHeight ((torusHom A).comp (torusCochar r)) := by
  rw [boydHeight_torusHom_comp_torusCochar_eq]
  refine le_boydHeight_torusHom_comp_of_nat (Matrix.of fun j (_ : Fin 1) ↦ r j) A ?_ hA
  rwa [boydHeight_torusHom, matrixBoydHeight_col, ← boydHeight_torusCochar]

/-- Cocharacter composition lower bound (`ℝ` form): if `μ(q_r) ≥ n ‖A‖_∞ b` and `μ(q_A) ≥ b`, then
`μ(q_A ∘ q_r) ≥ b`. -/
theorem le_boydHeight_torusHom_comp_torusCochar_of_real {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (r : Fin m → ℤ) {b : ℝ}
    (hr : ENNReal.ofReal ((n : ℝ) * (intSupNorm A : ℝ) * b) ≤
      (boydHeight (torusCochar r) : ℝ≥0∞))
    (hA : ENNReal.ofReal b ≤ (boydHeight (torusHom A) : ℝ≥0∞)) :
    ENNReal.ofReal b ≤ (boydHeight ((torusHom A).comp (torusCochar r)) : ℝ≥0∞) := by
  rw [boydHeight_torusHom_comp_torusCochar_eq]
  refine le_boydHeight_torusHom_comp_of_real (Matrix.of fun j (_ : Fin 1) ↦ r j) A ?_ hA
  rwa [boydHeight_torusHom, matrixBoydHeight_col, ← boydHeight_torusCochar]

/-- An extended-real bound `(b : EReal)` (without zero-truncation) satisfies
`(b : EReal) ≤ ((μ : ℝ≥0∞) : EReal)` if and only if `(⌈b⌉₊ : ℕ∞) ≤ μ`. -/
theorem coe_real_le_coe_enat_iff {b : ℝ} {μ : ℕ∞} :
    (b : EReal) ≤ ((μ : ℝ≥0∞) : EReal) ↔ (⌈b⌉₊ : ℕ∞) ≤ μ := by
  rw [← ofReal_le_enat_iff, ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb]
  · rw [max_eq_right hb]
    exact ⟨fun _ ↦ EReal.coe_ennreal_nonneg _,
      fun h ↦ (EReal.coe_le_coe_iff.mpr hb).trans h⟩

/-- Extended-real composition lower bound for Boyd heights (without negative-bound truncation): if
`A : Matrix (Fin m) (Fin n) ℤ`, `B : Matrix (Fin l) (Fin m) ℤ`, and `b : ℝ` satisfy
`((l * intSupNorm B * b : ℝ) : EReal) ≤ ((boydHeight (torusHom A) : ℝ≥0∞) : EReal)` and
`(b : EReal) ≤ ((boydHeight (torusHom B) : ℝ≥0∞) : EReal)`, then
`(b : EReal) ≤ ((boydHeight ((torusHom B).comp (torusHom A)) : ℝ≥0∞) : EReal)`. -/
theorem le_boydHeight_torusHom_comp_of_ereal {l m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin l) (Fin m) ℤ) {b : ℝ}
    (hA : (((l : ℝ) * (intSupNorm B : ℝ) * b : ℝ) : EReal) ≤
      ((boydHeight (torusHom A) : ℝ≥0∞) : EReal))
    (hB : (b : EReal) ≤ ((boydHeight (torusHom B) : ℝ≥0∞) : EReal)) :
    (b : EReal) ≤ ((boydHeight ((torusHom B).comp (torusHom A)) : ℝ≥0∞) : EReal) := by
  rw [coe_real_le_coe_enat_iff, ← ofReal_le_enat_iff] at hA hB ⊢
  exact le_boydHeight_torusHom_comp_of_real A B hA hB

/-- Cocharacter composition lower bound (`EReal` form): if `μ(q_r) ≥ n ‖A‖_∞ b` and `μ(q_A) ≥ b`
in `EReal`, then `μ(q_A ∘ q_r) ≥ b` in `EReal`. -/
theorem le_boydHeight_torusHom_comp_torusCochar_of_ereal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (r : Fin m → ℤ) {b : ℝ}
    (hr : (((n : ℝ) * (intSupNorm A : ℝ) * b : ℝ) : EReal) ≤
      ((boydHeight (torusCochar r) : ℝ≥0∞) : EReal))
    (hA : (b : EReal) ≤ ((boydHeight (torusHom A) : ℝ≥0∞) : EReal)) :
    (b : EReal) ≤ ((boydHeight ((torusHom A).comp (torusCochar r)) : ℝ≥0∞) : EReal) := by
  rw [coe_real_le_coe_enat_iff, ← ofReal_le_enat_iff] at hr hA ⊢
  exact le_boydHeight_torusHom_comp_torusCochar_of_real A r hr hA

/-! ### Row-$1$ Boyd-Height Dichotomy, Boundedness, and Surjectivity -/

/-- Any continuous torus homomorphism `φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)` with Boyd height
at least `2` has infinite Boyd height. -/
theorem boydHeight_eq_top_of_two_le {m : ℕ} {φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)}
    (hφ : 2 ≤ boydHeight φ) : boydHeight φ = ⊤ := by
  have hne_one : φ ≠ 1 := fun h1 ↦ absurd (h1 ▸ hφ : (2 : ℕ∞) ≤ _) (by
    rw [boydHeight_one_of_pos le_rfl]; decide)
  obtain ⟨A, rfl, -⟩ := existsUnique_torusHom φ
  have hA_ne : A ≠ 0 := fun hA0 ↦ hne_one (by simp [hA0])
  have hex : ∃ j : Fin m, A 0 j ≠ 0 := by
    by_contra! hall
    exact hA_ne (Matrix.ext fun i j ↦ by rw [Subsingleton.elim i 0]; exact hall j)
  obtain ⟨j, hj⟩ := hex
  rw [boydHeight_torusHom, eq_top_iff, le_matrixBoydHeight_iff]
  intro v hv hvec
  refine False.elim (hv (funext fun i ↦ ?_))
  rw [Subsingleton.elim i 0]
  have h0 : v 0 * A 0 j = 0 := by simpa [Matrix.vecMul, dotProduct] using congrFun hvec j
  exact (mul_eq_zero.mp h0).resolve_right hj

/-- Any continuous torus homomorphism `φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)` with Boyd height
at least `2` is surjective. -/
theorem surjective_of_two_le_boydHeight {m : ℕ} {φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)}
    (hφ : 2 ≤ boydHeight φ) : Function.Surjective φ :=
  (boydHeight_eq_top_iff_surjective φ).mp (boydHeight_eq_top_of_two_le hφ)

/-- At target dimension `n = 1`, the set of finite natural-number Boyd heights attained on
`(Fin m → Circle) →ₜ* (Fin 1 → Circle)` is bounded above by `1`. -/
theorem bddAbove_boydHeight_nat_fin_one (m : ℕ) :
    BddAbove
      { k : ℕ | ∃ φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle), boydHeight φ = (k : ℕ∞) } := by
  refine ⟨1, fun k ⟨φ, hφ⟩ ↦ ?_⟩
  by_contra hk
  have htop : boydHeight φ = ⊤ :=
    boydHeight_eq_top_of_two_le (hφ ▸ Nat.cast_le.mpr (by omega : 2 ≤ k))
  exact ENat.natCast_ne_top k (hφ ▸ htop)

end Papers.arxiv_2508_05910
