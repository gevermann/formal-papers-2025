module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "Codes over Finite Ring $\mathbb{Z}_k$, MacWilliams Identity and Theta Function",
   arXiv:2504.12604 (v1), https://arxiv.org/abs/2504.12604v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12604.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Algebra.Group.AddChar
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Complete Weight Enumerators and MacWilliams Identity in Genus $g$

Formalization of the genus-$g$ complete weight enumerators, discrete Fourier transform on
$(\mathbb{Z}_k^n)^g$, finite Poisson summation over $C^g$ and $(C^{\bot})^g$, and the
genus-$g$ complete weight enumerator MacWilliams identity over $\mathbb{Z}_k$ for arbitrary
positive integer $k$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_12604.genusGWeight`: column-tuple frequency $w_a(c_1, \dots, c_g)$.
- `Papers.arxiv_2504_12604.completeWeightEnumGenusG`: genus-$g$ complete weight enumerator
  $\mathfrak{C}_{C, g}(z)$.
- `Papers.arxiv_2504_12604.matrixAct`: linear substitution action $(M f)(x) = f(M x)$.
- `Papers.arxiv_2504_12604.psiChar`: standard additive character
  $\psi(x) = \exp(2\pi i x / k)$ on $\mathbb{Z}_k$, linked to `AddChar.zmod` and
  `AddChar.zmodAddEquiv`.
- `Papers.arxiv_2504_12604.macWilliamsMatrixGenusG`: transformation matrix
  $T_{a, b} = \eta^{a \cdot b}$ on $\mathbb{Z}_k^g$.
- `Papers.arxiv_2504_12604.genusGFourier`, `Papers.arxiv_2504_12604.genusGFourier_eq`:
  discrete Fourier transform on $(\mathbb{Z}_k^n)^g$ and evaluation on monomial weights.
- `Papers.arxiv_2504_12604.finite_poisson_summation_genusG`: finite Poisson summation formula
  relating sums over $(C^{\bot})^g$ and Fourier transforms summed over $C^g$.
- `Papers.arxiv_2504_12604.theorem3_completeWeightEnumGenusG_macWilliams`: genus-$g$
  MacWilliams identity $\mathfrak{C}_{C^{\bot}, g}(z) = |C|^{-g} T \mathfrak{C}_{C, g}(z)$.

## Source correspondence

- `arXiv:2504.12604v1`, Section IV, Definition 8 (`main.tex:609-617`): `genusGWeight`,
  `completeWeightEnumGenusG`.
- `arXiv:2504.12604v1`, Section IV (`main.tex:619-628`): `matrixAct`, `psiChar`,
  `macWilliamsMatrixGenusG`.
- `arXiv:2504.12604v1`, Section I & Section IV, Theorem 3 (`main.tex:124-128, 625-673`):
  `genusGFourier`, `genusGFourier_eq`, `finite_poisson_summation_genusG`,
  `theorem3_completeWeightEnumGenusG_macWilliams`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12604

open scoped BigOperators Matrix
open Finset

section GenusGWeightAndEnumerator

/-- The genus-`g` coordinate frequency `w_a(c_1, ..., c_g) = #{i : Fin n | (r ↦ c r i) = a}`
of a tuple `a : Fin g → ZMod k` across the columns of `c : Fin g → Fin n → ZMod k`. -/
def genusGWeight {k n g : ℕ} (a : Fin g → ZMod k) (c : Fin g → Fin n → ZMod k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (fun r ↦ c r i) = a).card

theorem genusGWeight_def {k n g : ℕ} (a : Fin g → ZMod k) (c : Fin g → Fin n → ZMod k) :
    genusGWeight a c = (Finset.univ.filter fun i : Fin n ↦ (fun r ↦ c r i) = a).card := by
  rfl

/-- Summing the genus-`g` coordinate frequencies over all `a : Fin g → ZMod k` gives the code
length `n`. -/
theorem sum_genusGWeight_eq_length {k n g : ℕ} [NeZero k] (c : Fin g → Fin n → ZMod k) :
    ∑ a : Fin g → ZMod k, genusGWeight a c = n := by
  simp only [genusGWeight]
  rw [← Finset.card_biUnion]
  · have huniv :
        Finset.univ.biUnion
            (fun a : Fin g → ZMod k ↦ Finset.univ.filter (fun i : Fin n ↦ (fun r ↦ c r i) = a)) =
          Finset.univ := by
      ext i
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)

/-- Rewriting the genus-`g` weight monomial `∏ a, z a ^ genusGWeight a c` as a coordinatewise
product over columns `i : Fin n`. -/
theorem prod_pow_genusGWeight {k n g : ℕ} [NeZero k] {R : Type*} [CommMonoid R]
    (z : (Fin g → ZMod k) → R) (c : Fin g → Fin n → ZMod k) :
    ∏ a : Fin g → ZMod k, z a ^ genusGWeight a c = ∏ i : Fin n, z (fun r ↦ c r i) := by
  symm
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun i : Fin n ↦ (fun r ↦ c r i)) (f := fun i ↦ z (fun r ↦ c r i))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hconst :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (fun r ↦ c r i) = a), z (fun r ↦ c r i) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ (fun r ↦ c r i) = a), z a := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [hconst, Finset.prod_const, genusGWeight_def]

/-- The complete weight enumerator in genus `g` of a `k`-ary linear code `C ⊆ (ZMod k)^n`,
defined by summing `∏ a, z a ^ genusGWeight a c` over all `g`-tuples of codewords in `C`. -/
noncomputable def completeWeightEnumGenusG {k n g : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : (Fin g → ZMod k) → R) : R :=
  ∑ c ∈ Fintype.piFinset (fun _ : Fin g ↦ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset),
    ∏ a : Fin g → ZMod k, z a ^ genusGWeight a c

theorem completeWeightEnumGenusG_def {k n g : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : (Fin g → ZMod k) → R) :
    completeWeightEnumGenusG C z =
      ∑ c ∈
          Fintype.piFinset
            (fun _ : Fin g ↦ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset),
        ∏ a : Fin g → ZMod k, z a ^ genusGWeight a c := by
  rfl

/-- Expressing `completeWeightEnumGenusG` via the coordinatewise column-product monomials. -/
theorem completeWeightEnumGenusG_eq_prod {k n g : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : (Fin g → ZMod k) → R) :
    completeWeightEnumGenusG C z =
      ∑ c ∈
          Fintype.piFinset
            (fun _ : Fin g ↦ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset),
        ∏ i : Fin n, z (fun r ↦ c r i) := by
  rw [completeWeightEnumGenusG_def]
  refine Finset.sum_congr rfl fun c _ ↦ prod_pow_genusGWeight z c

/-- Expressing `completeWeightEnumGenusG` as a `Fintype` sum over `Fin g → C`. -/
theorem completeWeightEnumGenusG_eq_sum {k n g : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) [Fintype C] (z : (Fin g → ZMod k) → R) :
    completeWeightEnumGenusG C z =
      ∑ c : Fin g → C,
        ∏ a : Fin g → ZMod k, z a ^ genusGWeight a (fun r ↦ (c r : Fin n → ZMod k)) := by
  rw [completeWeightEnumGenusG_def]
  symm
  refine Finset.sum_bij (fun c _ r ↦ (c r : Fin n → ZMod k)) ?_ ?_ ?_ ?_
  · intro c _
    exact Fintype.mem_piFinset.mpr fun r ↦ (Set.Finite.mem_toFinset _).mpr (c r).2
  · intro c₁ _ c₂ _ h
    ext r i
    exact congr_fun (congr_fun h r) i
  · intro c hc
    refine ⟨fun r ↦ ⟨c r, (Set.Finite.mem_toFinset _).mp (Fintype.mem_piFinset.mp hc r)⟩,
      Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- Homogeneity of degree `n` for the genus-`g` complete weight enumerator. -/
theorem completeWeightEnumGenusG_homog {k n g : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (r : R) (z : (Fin g → ZMod k) → R) :
    completeWeightEnumGenusG C (fun a ↦ r * z a) = r ^ n * completeWeightEnumGenusG C z := by
  simp only [completeWeightEnumGenusG_def, mul_pow, Finset.prod_mul_distrib]
  simp only [Finset.prod_pow_eq_pow_sum, sum_genusGWeight_eq_length, Finset.mul_sum]

end GenusGWeightAndEnumerator

section MatrixActionAndCharacters

/-- Left action of a square matrix `M` on a function `F : (α → R) → S` given by linear variable
substitution `(M f)(x) = f(M x)`. -/
def matrixAct {α R S : Type*} [Fintype α] [NonUnitalNonAssocSemiring R]
    (M : Matrix α α R) (F : (α → R) → S) (x : α → R) : S :=
  F (M *ᵥ x)

theorem matrixAct_def {α R S : Type*} [Fintype α] [NonUnitalNonAssocSemiring R]
    (M : Matrix α α R) (F : (α → R) → S) :
    matrixAct M F = fun x ↦ F (M *ᵥ x) := by
  rfl

@[simp]
theorem matrixAct_apply {α R S : Type*} [Fintype α] [NonUnitalNonAssocSemiring R]
    (M : Matrix α α R) (F : (α → R) → S) (x : α → R) :
    matrixAct M F x = F (M *ᵥ x) := by
  rfl

theorem matrixAct_apply_sum {α R S : Type*} [Fintype α] [NonUnitalNonAssocSemiring R]
    (M : Matrix α α R) (F : (α → R) → S) (x : α → R) :
    matrixAct M F x = F (fun i ↦ ∑ j : α, M i j * x j) := by
  rw [matrixAct_apply]
  congr 1

/-- The standard additive character `ψ(x) = exp(2π i x / k)` on `ZMod k`, constructed as
`AddChar.zmodAddEquiv 1`. -/
noncomputable def psiChar (k : ℕ) [NeZero k] : AddChar (ZMod k) ℂ :=
  AddChar.zmodAddEquiv (1 : ZMod k)

theorem psiChar_eq_zmodAddEquiv (k : ℕ) [NeZero k] :
    psiChar k = AddChar.zmodAddEquiv (1 : ZMod k) := by
  rfl

theorem psiChar_apply_eq_zmod (k : ℕ) [NeZero k] (x : ZMod k) :
    psiChar k x = ((AddChar.zmod k (1 : ZMod k) x : Circle) : ℂ) := by
  rfl

theorem psiChar_apply_intCast (k : ℕ) [NeZero k] (m : ℤ) :
    psiChar k (m : ZMod k) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) := by
  rw [psiChar_apply_eq_zmod]
  have h1 : (1 : ZMod k) = ((1 : ℤ) : ZMod k) := by norm_num
  rw [h1, AddChar.zmod_intCast, Circle.coe_exp]
  push_cast
  congr 1
  ring

theorem psiChar_apply_natCast (k : ℕ) [NeZero k] (m : ℕ) :
    psiChar k (m : ZMod k) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) := by
  simpa using psiChar_apply_intCast k (m : ℤ)

theorem psiChar_apply (k : ℕ) [NeZero k] (x : ZMod k) :
    psiChar k x =
      Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (k : ℂ)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact psiChar_apply_natCast k x.val

/-- Additivity of the complex exponential phase under `ZMod.val` addition. -/
theorem cexp_two_pi_I_mul_zmod_val_add (k : ℕ) [NeZero k] (x y : ZMod k) :
    Complex.exp (2 * Real.pi * Complex.I * (((x + y).val : ℕ) : ℂ) / (k : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (k : ℂ)) := by
  have h := (psiChar k).map_add_eq_mul x y
  rw [psiChar_apply, psiChar_apply, psiChar_apply, ← Complex.exp_add] at h
  rw [h]
  congr 1
  ring

private theorem psiChar_eq_stdAddChar (k : ℕ) [NeZero k] :
    psiChar k = ZMod.stdAddChar := by
  ext x
  rw [psiChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- The additive character `psiChar k` on `ZMod k` is primitive. -/
theorem psiChar_isPrimitive (k : ℕ) [NeZero k] : (psiChar k).IsPrimitive := by
  rw [psiChar_eq_stdAddChar]
  exact ZMod.isPrimitive_stdAddChar k

/-- Character orthogonality for `psiChar k` on `ZMod k`. -/
theorem sum_psiChar_mul (k : ℕ) [NeZero k] (y : ZMod k) :
    ∑ x : ZMod k, psiChar k (x * y) = if y = 0 then (k : ℂ) else 0 := by
  simpa [ZMod.card] using AddChar.sum_mulShift y (psiChar_isPrimitive k)

/-- Character orthogonality for `psiChar k` over a `k`-ary linear code `C` and its Euclidean
dual `dualCode C`. -/
theorem sum_psiChar_codeInner {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) [DecidablePred (· ∈ dualCode C)]
    (y : Fin n → ZMod k) :
    ∑ c ∈ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset, psiChar k (codeInner c y) =
      if y ∈ dualCode C then (Nat.card C : ℂ) else 0 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [Finset.sum_subtype (F := ‹Fintype C›) _ fun _ ↦ Set.Finite.mem_toFinset _]
  have h := Submodule.sum_addChar_dotProduct (C := C) (psiChar_isPrimitive k) y
  simp only [dotProduct] at h
  simpa [codeInner_def, Nat.card_eq_fintype_card] using h

/-- The genus-`g` MacWilliams transformation matrix `T_{a, b} = exp(2π i (a · b) / k)` indexed
by `a, b : Fin g → ZMod k`. -/
noncomputable def macWilliamsMatrixGenusG (k g : ℕ) :
    Matrix (Fin g → ZMod k) (Fin g → ZMod k) ℂ :=
  Matrix.of fun a b ↦
    Complex.exp (2 * Real.pi * Complex.I * (((a ⬝ᵥ b).val : ℕ) : ℂ) / (k : ℂ))

theorem macWilliamsMatrixGenusG_apply (k g : ℕ) (a b : Fin g → ZMod k) :
    macWilliamsMatrixGenusG k g a b =
      Complex.exp (2 * Real.pi * Complex.I * (((a ⬝ᵥ b).val : ℕ) : ℂ) / (k : ℂ)) := by
  rfl

theorem macWilliamsMatrixGenusG_eq_eta_pow (k g : ℕ) (a b : Fin g → ZMod k) :
    macWilliamsMatrixGenusG k g a b =
      Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ (a ⬝ᵥ b).val := by
  rw [macWilliamsMatrixGenusG_apply, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem macWilliamsMatrixGenusG_eq_psiChar (k g : ℕ) [NeZero k] (a b : Fin g → ZMod k) :
    macWilliamsMatrixGenusG k g a b = psiChar k (a ⬝ᵥ b) := by
  rw [macWilliamsMatrixGenusG_apply, psiChar_apply]

theorem macWilliamsMatrixGenusG_eq_cexp_sum (k g : ℕ) [NeZero k] (a b : Fin g → ZMod k) :
    macWilliamsMatrixGenusG k g a b =
      Complex.exp
        (2 * Real.pi * Complex.I * ((∑ r : Fin g, (a r * b r).val : ℕ) : ℂ) / (k : ℂ)) := by
  rw [macWilliamsMatrixGenusG_eq_psiChar, ← psiChar_apply_natCast]
  congr 1
  simp [dotProduct]

theorem macWilliamsMatrixGenusG_transpose (k g : ℕ) :
    (macWilliamsMatrixGenusG k g)ᵀ = macWilliamsMatrixGenusG k g := by
  ext a b
  simp [macWilliamsMatrixGenusG_apply, dotProduct_comm]

end MatrixActionAndCharacters

section FourierAndPoissonSummation

/-- The trace `Tr(cᵀ ξ)` of `g × n` matrices over `ZMod k` equals both the sum of row inner
products `∑ r, codeInner (c r) (ξ r)` and the sum of column inner products
`∑ i, (r ↦ c r i) ⬝ᵥ (r ↦ ξ r i)`. -/
theorem trace_transpose_mul_eq_sum_codeInner {k n g : ℕ}
    (c ξ : Fin g → Fin n → ZMod k) :
    Matrix.trace ((Matrix.of c)ᵀ * Matrix.of ξ) = ∑ r : Fin g, codeInner (c r) (ξ r) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, codeInner_def]
  exact Finset.sum_comm

theorem sum_codeInner_eq_sum_col_dotProduct {k n g : ℕ}
    (c ξ : Fin g → Fin n → ZMod k) :
    ∑ r : Fin g, codeInner (c r) (ξ r) =
      ∑ i : Fin n, (fun r ↦ c r i) ⬝ᵥ (fun r ↦ ξ r i) := by
  simp only [codeInner_def, dotProduct]
  exact Finset.sum_comm

/-- The discrete Fourier transform of `f : (Fin g → Fin n → ZMod k) → ℂ` on `g`-tuples of
length-`n` words over `ZMod k`, with pairing `<c, ξ> = ∑ r, codeInner (c r) (ξ r)`. -/
noncomputable def genusGFourier {k n g : ℕ} [NeZero k]
    (f : (Fin g → Fin n → ZMod k) → ℂ) (c : Fin g → Fin n → ZMod k) : ℂ :=
  ∑ ξ : Fin g → Fin n → ZMod k,
    f ξ * psiChar k (∑ r : Fin g, codeInner (c r) (ξ r))

theorem genusGFourier_def {k n g : ℕ} [NeZero k]
    (f : (Fin g → Fin n → ZMod k) → ℂ) :
    genusGFourier f = fun c ↦
      ∑ ξ : Fin g → Fin n → ZMod k,
        f ξ * psiChar k (∑ r : Fin g, codeInner (c r) (ξ r)) := by
  rfl

theorem genusGFourier_apply {k n g : ℕ} [NeZero k]
    (f : (Fin g → Fin n → ZMod k) → ℂ) (c : Fin g → Fin n → ZMod k) :
    genusGFourier f c =
      ∑ ξ : Fin g → Fin n → ZMod k,
        f ξ * psiChar k (∑ r : Fin g, codeInner (c r) (ξ r)) := by
  rfl

/-- Evaluation of `genusGFourier` on a genus-`g` weight monomial as a product over symbols
`b : Fin g → ZMod k`. -/
theorem genusGFourier_prod {k n g : ℕ} [NeZero k]
    (z : (Fin g → ZMod k) → ℂ) (c : Fin g → Fin n → ZMod k) :
    genusGFourier (fun ξ ↦ ∏ a : Fin g → ZMod k, z a ^ genusGWeight a ξ) c =
      ∏ b : Fin g → ZMod k,
        (∑ a : Fin g → ZMod k, macWilliamsMatrixGenusG k g b a * z a) ^ genusGWeight b c := by
  rw [genusGFourier_apply]
  have hterm (ξ : Fin g → Fin n → ZMod k) :
      (∏ a : Fin g → ZMod k, z a ^ genusGWeight a ξ) *
          psiChar k (∑ r : Fin g, codeInner (c r) (ξ r)) =
        ∏ i : Fin n, psiChar k ((fun r ↦ c r i) ⬝ᵥ (fun r ↦ ξ r i)) * z (fun r ↦ ξ r i) := by
    rw [prod_pow_genusGWeight, sum_codeInner_eq_sum_col_dotProduct,
      AddChar.map_sum_eq_prod (psiChar k) Finset.univ
        (fun i ↦ (fun r ↦ c r i) ⬝ᵥ (fun r ↦ ξ r i)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  simp_rw [hterm]
  rw [← (Equiv.piComm (fun _ _ ↦ ZMod k)).symm.sum_comp]
  have hcol :
      (∑ y : Fin n → Fin g → ZMod k,
          ∏ i : Fin n,
            psiChar k ((fun r ↦ c r i) ⬝ᵥ (fun r ↦ (Equiv.piComm _).symm y r i)) *
              z (fun r ↦ (Equiv.piComm _).symm y r i)) =
        ∑ y : Fin n → Fin g → ZMod k,
          ∏ i : Fin n, psiChar k ((fun r ↦ c r i) ⬝ᵥ y i) * z (y i) := by
    rfl
  rw [hcol, ← Fintype.prod_sum
    (fun i a ↦ psiChar k ((fun r ↦ c r i) ⬝ᵥ a) * z a)]
  let w : (Fin g → ZMod k) → ℂ := fun b ↦
    ∑ a : Fin g → ZMod k, macWilliamsMatrixGenusG k g b a * z a
  have hswap :
      (∏ i : Fin n, ∑ a : Fin g → ZMod k, psiChar k ((fun r ↦ c r i) ⬝ᵥ a) * z a) =
        ∏ i : Fin n, w (fun r ↦ c r i) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [macWilliamsMatrixGenusG_eq_psiChar]
  rw [hswap, ← prod_pow_genusGWeight w c]

/-- Evaluation of `genusGFourier` on a genus-`g` weight monomial via `matrixAct`. -/
theorem genusGFourier_eq {k n g : ℕ} [NeZero k]
    (z : (Fin g → ZMod k) → ℂ) (c : Fin g → Fin n → ZMod k) :
    genusGFourier (fun ξ ↦ ∏ a : Fin g → ZMod k, z a ^ genusGWeight a ξ) c =
      matrixAct (macWilliamsMatrixGenusG k g)
        (fun w ↦ ∏ b : Fin g → ZMod k, w b ^ genusGWeight b c) z := by
  rw [genusGFourier_prod, matrixAct_apply]
  rfl

/-- Character orthogonality on `g`-tuples of codewords from `C ⊆ (ZMod k)^n`. -/
theorem sum_psiChar_codeInner_genusG {k n g : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) [DecidablePred (· ∈ dualCode C)]
    (ξ : Fin g → Fin n → ZMod k) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin g ↦ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset),
        psiChar k (∑ r : Fin g, codeInner (c r) (ξ r)) =
      if ∀ r : Fin g, ξ r ∈ dualCode C then (Nat.card C : ℂ) ^ g else 0 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hsum :
      (∑ c ∈
          Fintype.piFinset
            (fun _ : Fin g ↦ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset),
          psiChar k (∑ r : Fin g, codeInner (c r) (ξ r))) =
        ∑ c : Fin g → C, ∏ r : Fin g, psiChar k (codeInner (c r : Fin n → ZMod k) (ξ r)) := by
    symm
    refine Finset.sum_bij (fun c _ r ↦ (c r : Fin n → ZMod k)) ?_ ?_ ?_ ?_
    · intro c _
      exact Fintype.mem_piFinset.mpr fun r ↦ (Set.Finite.mem_toFinset _).mpr (c r).2
    · intro c₁ _ c₂ _ h
      ext r i
      exact congr_fun (congr_fun h r) i
    · intro c hc
      refine ⟨fun r ↦ ⟨c r, (Set.Finite.mem_toFinset _).mp (Fintype.mem_piFinset.mp hc r)⟩,
        Finset.mem_univ _, rfl⟩
    · intro c _
      exact (AddChar.map_sum_eq_prod (psiChar k) Finset.univ
        (fun r ↦ codeInner (c r : Fin n → ZMod k) (ξ r))).symm
  rw [hsum, ← Fintype.prod_sum
    (fun r (x : C) ↦ psiChar k (codeInner (x : Fin n → ZMod k) (ξ r)))]
  have hrow (r : Fin g) :
      (∑ x : C, psiChar k (codeInner (x : Fin n → ZMod k) (ξ r))) =
        if ξ r ∈ dualCode C then (Nat.card C : ℂ) else 0 := by
    have h := Submodule.sum_addChar_dotProduct (C := C) (psiChar_isPrimitive k) (ξ r)
    simp only [dotProduct] at h
    simpa [codeInner_def, Nat.card_eq_fintype_card] using h
  simp_rw [hrow]
  by_cases hdual : ∀ r : Fin g, ξ r ∈ dualCode C
  · simp [hdual]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hdual h))]
    obtain ⟨r₀, hr₀⟩ := not_forall.mp hdual
    exact Finset.prod_eq_zero (Finset.mem_univ r₀)
      (ite_eq_right_iff.mpr fun h ↦ False.elim (hr₀ h))

/-- Finite Poisson summation formula on `g`-tuples of codewords in `C ⊆ (ZMod k)^n` and its
Euclidean dual `dualCode C`. -/
theorem finite_poisson_summation_genusG {k n g : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (f : (Fin g → Fin n → ZMod k) → ℂ) :
    ∑ c ∈
        Fintype.piFinset
          (fun _ : Fin g ↦ (Set.toFinite (dualCode C : Set (Fin n → ZMod k))).toFinset),
        f c =
      ((Nat.card C : ℂ) ^ g)⁻¹ *
        ∑ c ∈
          Fintype.piFinset (fun _ : Fin g ↦ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset),
          genusGFourier f c := by
  classical
  let sC := (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset
  let sDual := (Set.toFinite (dualCode C : Set (Fin n → ZMod k))).toFinset
  have hswap :
      (∑ c ∈ Fintype.piFinset (fun _ : Fin g ↦ sC), genusGFourier f c) =
        ∑ ξ : Fin g → Fin n → ZMod k,
          f ξ * ∑ c ∈ Fintype.piFinset (fun _ : Fin g ↦ sC),
            psiChar k (∑ r : Fin g, codeInner (c r) (ξ r)) := by
    simp only [genusGFourier_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hswap]
  simp_rw [sC, sum_psiChar_codeInner_genusG C]
  have hfilter :
      (∑ ξ : Fin g → Fin n → ZMod k,
          f ξ * if ∀ r : Fin g, ξ r ∈ dualCode C then (Nat.card C : ℂ) ^ g else 0) =
        (Nat.card C : ℂ) ^ g * ∑ c ∈ Fintype.piFinset (fun _ : Fin g ↦ sDual), f c := by
    have hsplit (ξ : Fin g → Fin n → ZMod k) :
        (f ξ * if ∀ r : Fin g, ξ r ∈ dualCode C then (Nat.card C : ℂ) ^ g else 0) =
          if ξ ∈ Fintype.piFinset (fun _ : Fin g ↦ sDual) then
            (Nat.card C : ℂ) ^ g * f ξ
          else 0 := by
      have hmem :
          ξ ∈ Fintype.piFinset (fun _ : Fin g ↦ sDual) ↔ ∀ r : Fin g, ξ r ∈ dualCode C := by
        simp [sDual, Fintype.mem_piFinset]
      by_cases h : ∀ r : Fin g, ξ r ∈ dualCode C
      · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (hmem.mpr h))), mul_comm]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h hp)),
          ite_eq_right_iff.mpr (fun hp ↦ False.elim (h (hmem.mp hp))), mul_zero]
    simp_rw [hsplit, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.mul_sum]
  rw [hfilter]
  have hpos : 0 < Nat.card C := by
    let _ : Fintype C := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨⟨0, C.zero_mem⟩⟩
  have hne : ((Nat.card C : ℂ) ^ g) ≠ 0 := pow_ne_zero g (Nat.cast_ne_zero.mpr hpos.ne')
  exact (inv_mul_cancel_left₀ hne _).symm

end FourierAndPoissonSummation

section MacWilliamsGenusG

/-- The genus-`g` complete weight enumerator MacWilliams identity over `ZMod k` for any positive
integer `k`: `C_{C^⊥, g}(z) = |C|^{-g} * (T * C_{C, g})(z)` where
`T_{a, b} = exp(2π i (a · b) / k)`. -/
theorem theorem3_completeWeightEnumGenusG_macWilliams {k n g : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : (Fin g → ZMod k) → ℂ) :
    completeWeightEnumGenusG (dualCode C) z =
      ((Nat.card C : ℂ) ^ g)⁻¹ *
        matrixAct (macWilliamsMatrixGenusG k g) (completeWeightEnumGenusG C) z := by
  rw [completeWeightEnumGenusG_def,
    finite_poisson_summation_genusG C (fun ξ ↦ ∏ a : Fin g → ZMod k, z a ^ genusGWeight a ξ)]
  congr 1
  rw [matrixAct_apply, completeWeightEnumGenusG_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [genusGFourier_prod]
  rfl

/-- Matrix-vector form of the genus-`g` complete weight enumerator MacWilliams identity. -/
theorem completeWeightEnumGenusG_dualCode {k n g : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : (Fin g → ZMod k) → ℂ) :
    completeWeightEnumGenusG (dualCode C) z =
      ((Nat.card C : ℂ) ^ g)⁻¹ *
        completeWeightEnumGenusG C (macWilliamsMatrixGenusG k g *ᵥ z) := by
  simpa [matrixAct_apply] using theorem3_completeWeightEnumGenusG_macWilliams C z

end MacWilliamsGenusG

end Papers.arxiv_2504_12604
