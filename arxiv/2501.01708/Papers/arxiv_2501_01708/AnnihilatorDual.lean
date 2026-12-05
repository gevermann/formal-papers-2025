
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha, Anuj Kumar Bhagat, Ritumoni
   Sarma, "$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their
   applications in the construction of quantum codes", arXiv:2501.01708,
   https://arxiv.org/abs/2501.01708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01708.EuclideanDualCyclic
public import Papers.arxiv_2501_01708.QuantumCSS
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import TauCeti.FieldTheory.Finite.Four
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Annihilator Duals of Constacyclic Codes and Gram Reduction

Formalization of Subsubsection 6.1.1 (lines 571–636) of Akanksha, Bhagat, and Sarma
(`arXiv:2501.01708v1`): Equation (6.3) (`annihilatorPairing`), Gram matrix `annihilatorGramMatrix`
(lines 629–635), repaired Lemma 6.9 (`nondegenerate_annihilatorBilinForm`,
`nondegenerate_annihilatorQuotPairing`; counterexamples for `δ ≠ 0` or `θ ≠ id` in `Examples.lean`),
Remark 6.10 candidate duals and the `𝔽₄[x; σ₂, 0] / ⟨x^6 - 1⟩` non-invariance example (lines
596–598), Theorem 6.11 (`annihilatorDual_le_iff_rightDvd`), and classical Euclidean-CSS reductions
for Theorems 6.12 and 6.13.
-/

public section

namespace Papers.arxiv_2501_01708

open TauCeti TauCeti.OreExtension

/-- Equation (6.3) (`\label{equation 6.3}`): constant term `(f * g mod (X^n - C α))_0`. -/
noncomputable def annihilatorPairing {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : R)
    (f g : OreExtension θ δ) : R :=
  coeff (modByUnit (f * g)
    ((monic_X_pow_sub_C' (k := k) (R := R) (θ := θ) (δ := δ)
      (NeZero.pos n) α).isUnit_leadingCoeff)) 0

theorem annihilatorPairing_def {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : R)
    (f g : OreExtension θ δ) :
    annihilatorPairing θ δ (n := n) α f g =
      coeff (modByUnit (f * g)
        ((monic_X_pow_sub_C' (k := k) (R := R) (θ := θ) (δ := δ)
          (NeZero.pos n) α).isUnit_leadingCoeff)) 0 := by
  rw [annihilatorPairing]

private lemma modByUnit_eq_of_sub_mem {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {q p₁ p₂ : OreExtension θ δ}
    (hq : IsUnit q.leadingCoeff) (hmem : p₁ - p₂ ∈ Ideal.span ({q} : Set (OreExtension θ δ))) :
    modByUnit p₁ hq = modByUnit p₂ hq := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  refine (eq_divByUnit_and_modByUnit_of_eq hq (s := u + divByUnit p₂ hq) ?_
    (modByUnit_eq_zero_or_natDegree_lt p₂ hq)).2.symm
  rw [add_mul, hu, add_assoc, divByUnit_mul_add_modByUnit, sub_add_cancel]

private lemma iterate_algHom_id {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    (t : ℕ) (x : R) : ((AlgHom.id k R : R →ₐ[k] R) : R → R)^[t] x = x := by
  induction t with
  | zero => rfl
  | succ t iht => rw [Function.iterate_succ_apply', AlgHom.id_apply, iht]

/-- Convolution formula for multiplication in `OreExtension (AlgHom.id k R) 0`. -/
theorem coeff_mul_id_zero {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (f g : OreExtension (AlgHom.id k R) 0) (m : ℕ) :
    coeff (f * g) m = ∑ ab ∈ Finset.antidiagonal m, coeff f ab.1 * coeff g ab.2 := by
  rw [coeff_mul_zero_derivation]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [iterate_algHom_id]

/-- Multiplication in `OreExtension (AlgHom.id k R) 0` over a commutative ring `R` is
commutative. -/
theorem oreExtension_id_zero_mul_comm {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (f g : OreExtension (AlgHom.id k R) 0) : f * g = g * f := by
  ext m; rw [coeff_mul_id_zero, coeff_mul_id_zero, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Right and left divisibility coincide in `OreExtension (AlgHom.id k R) 0`. -/
theorem rightDvd_iff_leftDvd_id_zero {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (d f : OreExtension (AlgHom.id k R) 0) :
    OreExtension.RightDvd d f ↔ OreExtension.LeftDvd d f :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq.trans (oreExtension_id_zero_mul_comm q d)⟩,
   fun ⟨q, hq⟩ ↦ ⟨q, hq.trans (oreExtension_id_zero_mul_comm d q)⟩⟩

/-- Well-definedness of `annihilatorPairing` modulo `Ideal.span {X ^ n - C α}` when
`θ = AlgHom.id k R` and `δ = 0`. -/
theorem annihilatorPairing_mod_eq {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    [Nontrivial R] {n : ℕ} [NeZero n] (α : R) {f₁ f₂ g₁ g₂ : OreExtension (AlgHom.id k R) 0}
    (hf : f₁ - f₂ ∈ Ideal.span ({X ^ n - C α} : Set (OreExtension (AlgHom.id k R) 0)))
    (hg : g₁ - g₂ ∈ Ideal.span ({X ^ n - C α} : Set (OreExtension (AlgHom.id k R) 0))) :
    annihilatorPairing (AlgHom.id k R) 0 (n := n) α f₁ g₁ =
      annihilatorPairing (AlgHom.id k R) 0 (n := n) α f₂ g₂ := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hf
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hg
  unfold annihilatorPairing
  refine congrArg (fun p ↦ coeff p 0) (modByUnit_eq_of_sub_mem _
    (Ideal.mem_span_singleton'.mpr ⟨u * g₁ + f₂ * v, ?_⟩))
  rw [add_mul, mul_assoc, mul_assoc, oreExtension_id_zero_mul_comm g₁ (X ^ n - C α), ← mul_assoc,
    hu, hv, sub_mul, mul_sub, sub_add_sub_cancel]

/-- Gram matrix `A` of the annihilator inner product (`main.tex` lines 629–635). -/
def annihilatorGramMatrix {R : Type*} [Semiring R] (n : ℕ) (α : R) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else if (i : ℕ) + (j : ℕ) = n then α else 0

theorem annihilatorGramMatrix_apply {R : Type*} [Semiring R] (n : ℕ) (α : R) (i j : Fin n) :
    annihilatorGramMatrix n α i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else if (i : ℕ) + (j : ℕ) = n then α else 0 := by
  rw [annihilatorGramMatrix]

@[simp]
theorem annihilatorGramMatrix_transpose {R : Type*} [Semiring R] (n : ℕ) (α : R) :
    (annihilatorGramMatrix n α).transpose = annihilatorGramMatrix n α := by
  ext i j; simp only [Matrix.transpose_apply, annihilatorGramMatrix, and_comm, add_comm]

theorem vecMul_annihilatorGramMatrix_apply {R : Type*} [Semiring R] {n : ℕ} (α : R)
    (c : Fin n → R) (j : Fin n) :
    Matrix.vecMul c (annihilatorGramMatrix n α) j =
      if hj : (j : ℕ) = 0 then c j else c ⟨n - (j : ℕ), by omega⟩ * α := by
  simp only [Matrix.vecMul, dotProduct, annihilatorGramMatrix]
  by_cases hj : (j : ℕ) = 0
  · simp only [hj, ↓reduceDIte]
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) fun hm ↦ absurd (Finset.mem_univ j) hm).trans
      (by simp [hj])
    simp [show (i : ℕ) ≠ 0 from fun hi ↦ hij (Fin.ext (hi.trans hj.symm)), Nat.ne_of_lt i.isLt]
  · simp only [hj, ↓reduceDIte]
    refine (Finset.sum_eq_single ⟨n - (j : ℕ), by omega⟩ (fun i _ hij ↦ ?_)
      fun hm ↦ absurd (Finset.mem_univ _) hm).trans (by simp [Nat.sub_add_cancel j.isLt.le])
    simp [show (i : ℕ) + (j : ℕ) ≠ n from fun h ↦ hij (Fin.ext (by dsimp; omega))]

theorem annihilatorGramMatrix_mul_of_mul_eq_one {R : Type*} [Semiring R] (n : ℕ) {α β : R}
    (h : α * β = 1) : annihilatorGramMatrix n α * annihilatorGramMatrix n β = 1 := by
  ext i k
  have hv := congrFun (Matrix.vecMul_vecMul (Pi.single i (1 : R)) (annihilatorGramMatrix n α)
    (annihilatorGramMatrix n β)).symm k
  rw [Matrix.single_vecMul, one_smul] at hv
  change (annihilatorGramMatrix n α * annihilatorGramMatrix n β).row i k = _
  rw [hv, vecMul_annihilatorGramMatrix_apply]
  by_cases hk : (k : ℕ) = 0
  · simp only [hk, ↓reduceDIte, vecMul_annihilatorGramMatrix_apply, Pi.single_apply,
      Matrix.one_apply, eq_comm]
  · have hn0 : n - (k : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt k.isLt
    have hnk : (⟨n - (n - (k : ℕ)), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    simp only [hk, ↓reduceDIte, vecMul_annihilatorGramMatrix_apply, hn0, hnk, mul_assoc, h, mul_one,
      Pi.single_apply, Matrix.one_apply, eq_comm]

theorem annihilatorGramMatrix_mul_inv {F : Type*} [DivisionRing F] (n : ℕ) {α : F} (hα : α ≠ 0) :
    annihilatorGramMatrix n α * annihilatorGramMatrix n α⁻¹ = 1 :=
  annihilatorGramMatrix_mul_of_mul_eq_one n (mul_inv_cancel₀ hα)

theorem inv_mul_annihilatorGramMatrix {F : Type*} [DivisionRing F] (n : ℕ) {α : F} (hα : α ≠ 0) :
    annihilatorGramMatrix n α⁻¹ * annihilatorGramMatrix n α = 1 :=
  annihilatorGramMatrix_mul_of_mul_eq_one n (inv_mul_cancel₀ hα)

theorem isUnit_annihilatorGramMatrix {F : Type*} [DivisionRing F] (n : ℕ) {α : F} (hα : α ≠ 0) :
    IsUnit (annihilatorGramMatrix n α) :=
  ⟨⟨annihilatorGramMatrix n α, annihilatorGramMatrix n α⁻¹,
    annihilatorGramMatrix_mul_inv n hα, inv_mul_annihilatorGramMatrix n hα⟩, rfl⟩

/-- The `F`-linear automorphism `c ↦ c ᵥ* annihilatorGramMatrix n α` (`α ≠ 0`). -/
def mulGramEquiv {F : Type*} [Field F] (n : ℕ) {α : F} (hα : α ≠ 0) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun c := Matrix.vecMul c (annihilatorGramMatrix n α)
  invFun c := Matrix.vecMul c (annihilatorGramMatrix n α⁻¹)
  left_inv c := by
    dsimp only; rw [Matrix.vecMul_vecMul, annihilatorGramMatrix_mul_inv n hα, Matrix.vecMul_one]
  right_inv c := by
    dsimp only; rw [Matrix.vecMul_vecMul, inv_mul_annihilatorGramMatrix n hα, Matrix.vecMul_one]
  map_add' c₁ c₂ := Matrix.add_vecMul (annihilatorGramMatrix n α) c₁ c₂
  map_smul' _ _ := by simp [Matrix.smul_vecMul]

@[simp]
theorem mulGramEquiv_apply {F : Type*} [Field F] (n : ℕ) {α : F} (hα : α ≠ 0) (c : Fin n → F) :
    mulGramEquiv n hα c = Matrix.vecMul c (annihilatorGramMatrix n α) := by
  rw [mulGramEquiv]; rfl

@[simp]
theorem mulGramEquiv_symm_apply {F : Type*} [Field F] (n : ℕ) {α : F} (hα : α ≠ 0)
    (c : Fin n → F) :
    (mulGramEquiv n hα).symm c = Matrix.vecMul c (annihilatorGramMatrix n α⁻¹) := by
  rw [mulGramEquiv]; rfl

private lemma monomial_mul_monomial_zero {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (θ : R →ₐ[k] R) (i j : ℕ) (a b : R) :
    monomial (σ := θ) (δ := 0) i a * monomial j b =
      monomial (i + j) (a * (θ : R → R)^[i] b) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc,
    ← mul_assoc (X ^ i), X_pow_mul_C_zero, mul_assoc, ← pow_add, ← mul_assoc,
    ← C_mul, C_mul_X_pow_eq_monomial]

/-- Coordinate evaluation of `annihilatorPairing θ 0 α (wordToOre c) (wordToOre d)` for `δ = 0`. -/
theorem annihilatorPairing_wordToOre_zero_deriv {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] [Nontrivial R] (θ : R →ₐ[k] R) {n : ℕ} [NeZero n] (α : R) (c d : Fin n → R) :
    annihilatorPairing θ 0 (n := n) α (wordToOre c) (wordToOre d) =
      ∑ ij : Fin n × Fin n,
        if (ij.1 : ℕ) = 0 ∧ (ij.2 : ℕ) = 0 then c ij.1 * d ij.2
        else if (ij.1 : ℕ) + (ij.2 : ℕ) = n then c ij.1 * (θ : R → R)^[(ij.1 : ℕ)] (d ij.2) * α
        else 0 := by
  have hmu := (monic_X_pow_sub_C' (k := k) (R := R) (θ := θ) (δ := 0)
    (NeZero.pos n) α).isUnit_leadingCoeff
  let s : OreExtension θ 0 := ∑ ij : Fin n × Fin n,
    if n ≤ (ij.1 : ℕ) + (ij.2 : ℕ) then
      monomial ((ij.1 : ℕ) + (ij.2 : ℕ) - n) (c ij.1 * (θ : R → R)^[(ij.1 : ℕ)] (d ij.2)) else 0
  let r : OreExtension θ 0 := ∑ ij : Fin n × Fin n,
    if (ij.1 : ℕ) + (ij.2 : ℕ) < n then
      monomial ((ij.1 : ℕ) + (ij.2 : ℕ)) (c ij.1 * (θ : R → R)^[(ij.1 : ℕ)] (d ij.2))
    else monomial ((ij.1 : ℕ) + (ij.2 : ℕ) - n)
      (c ij.1 * (θ : R → R)^[(ij.1 : ℕ)] (d ij.2) * (θ : R → R)^[(ij.1 : ℕ) + (ij.2 : ℕ) - n] α)
  have hwo : ∀ x : Fin n → R,
      wordToOre (θ := θ) (δ := 0) x = ∑ i : Fin n, monomial (i : ℕ) (x i) := fun x ↦ by
    ext k; rw [coeff_wordToOre, finsetSum_coeff]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
      · simp [coeff_monomial]
      · intro b _ hb; simp [coeff_monomial, show (b : ℕ) ≠ k from fun h ↦ hb (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hk, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun b _ ↦ by
        simp [coeff_monomial, show (b : ℕ) ≠ k from fun h ↦ hk (h ▸ b.isLt)]).symm
  have hprod : wordToOre (θ := θ) (δ := 0) c * wordToOre d = s * (X ^ n - C α) + r := by
    rw [hwo c, hwo d, Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial_zero]
    rw [← Fintype.sum_prod_type']; simp only [s, r, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases hlt : (ij.1 : ℕ) + (ij.2 : ℕ) < n
    · simp [hlt, show ¬ n ≤ (ij.1 : ℕ) + (ij.2 : ℕ) by omega]
    · have hle : n ≤ (ij.1 : ℕ) + (ij.2 : ℕ) := by omega
      simp only [hlt, hle, ↓reduceIte]
      have hCα : (C α : OreExtension θ 0) = monomial 0 α := by
        rw [← C_mul_X_pow_eq_monomial, pow_zero, mul_one]
      rw [mul_sub, X_pow_eq_monomial, hCα, monomial_mul_monomial_zero, monomial_mul_monomial_zero,
        iterate_map_one, mul_one, add_zero, sub_add_cancel, Nat.sub_add_cancel hle]
  have hr_deg : r = 0 ∨ r.natDegree < (X (σ := θ) (δ := 0) ^ n - C α).natDegree := Or.inr <| by
    rw [natDegree_X_pow_sub_C' (NeZero.pos n) α]
    refine lt_of_le_of_lt (natDegree_le_iff.mpr fun k hk ↦ ?_) (Nat.sub_lt (NeZero.pos n) one_pos)
    rw [finsetSum_coeff]; refine Finset.sum_eq_zero fun ij _ ↦ ?_
    by_cases hlt : (ij.1 : ℕ) + (ij.2 : ℕ) < n
    · simp [hlt, show (ij.1 : ℕ) + (ij.2 : ℕ) ≠ k by omega]
    · simp [hlt, show (ij.1 : ℕ) + (ij.2 : ℕ) - n ≠ k by
        have := ij.1.isLt; have := ij.2.isLt; omega]
  unfold annihilatorPairing
  rw [(eq_divByUnit_and_modByUnit_of_eq hmu hprod hr_deg).2.symm, finsetSum_coeff]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  by_cases h0 : (ij.1 : ℕ) = 0 ∧ (ij.2 : ℕ) = 0
  · simp only [h0, and_self, add_zero, NeZero.pos n, ↓reduceIte, Function.iterate_zero_apply,
      coeff_monomial]
  · by_cases hsum : (ij.1 : ℕ) + (ij.2 : ℕ) = n
    · simp only [h0, hsum, lt_irrefl n, Nat.sub_self, Function.iterate_zero_apply, ↓reduceIte,
        coeff_monomial]
    · by_cases hlt : (ij.1 : ℕ) + (ij.2 : ℕ) < n
      · simp only [h0, hsum, hlt, show (ij.1 : ℕ) + (ij.2 : ℕ) ≠ 0 by omega, ↓reduceIte,
          coeff_monomial]
      · simp only [h0, hsum, hlt, show (ij.1 : ℕ) + (ij.2 : ℕ) - n ≠ 0 by omega, ↓reduceIte,
          coeff_monomial]

/-- Gram-matrix identity `⟨c(X) | d(X)⟩ = (c ᵥ* annihilatorGramMatrix n α) ⬝ᵥ d`. -/
theorem annihilatorPairing_wordToOre_eq_dotProduct {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] [Nontrivial R] {n : ℕ} [NeZero n] (α : R) (c d : Fin n → R) :
    annihilatorPairing (AlgHom.id k R) 0 (n := n) α (wordToOre c) (wordToOre d) =
      Matrix.vecMul c (annihilatorGramMatrix n α) ⬝ᵥ d := by
  rw [annihilatorPairing_wordToOre_zero_deriv]
  simp only [dotProduct, Matrix.vecMul, annihilatorGramMatrix, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [iterate_algHom_id]
  by_cases h0 : (ij.1 : ℕ) = 0 ∧ (ij.2 : ℕ) = 0
  · simp [h0]
  · by_cases hsum : (ij.1 : ℕ) + (ij.2 : ℕ) = n
    · simp only [h0, hsum, ↓reduceIte]; ring
    · simp [hsum]

theorem vecMul_annihilatorGramMatrix_dotProduct_eq {R : Type*} [CommRing R] {n : ℕ} (α : R)
    (c d : Fin n → R) :
    Matrix.vecMul c (annihilatorGramMatrix n α) ⬝ᵥ d =
      c ⬝ᵥ Matrix.vecMul d (annihilatorGramMatrix n α) := by
  rw [← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, annihilatorGramMatrix_transpose]

theorem vecMul_annihilatorGramMatrix_dotProduct_comm {R : Type*} [CommRing R] {n : ℕ} (α : R)
    (c d : Fin n → R) :
    Matrix.vecMul c (annihilatorGramMatrix n α) ⬝ᵥ d =
      Matrix.vecMul d (annihilatorGramMatrix n α) ⬝ᵥ c := by
  rw [vecMul_annihilatorGramMatrix_dotProduct_eq, dotProduct_comm]

/-- The `R`-bilinear form `(c, d) ↦ (c ᵥ* annihilatorGramMatrix n α) ⬝ᵥ d` on `Fin n → R`. -/
def annihilatorBilinForm {R : Type*} [CommRing R] (n : ℕ) (α : R) :
    LinearMap.BilinForm R (Fin n → R) :=
  LinearMap.mk₂ R (fun c d ↦ Matrix.vecMul c (annihilatorGramMatrix n α) ⬝ᵥ d)
    (fun c₁ c₂ d ↦ by rw [Matrix.add_vecMul, add_dotProduct])
    (fun a c d ↦ by simp [Matrix.smul_vecMul, smul_dotProduct])
    (fun c d₁ d₂ ↦ dotProduct_add _ _ _) (fun a c d ↦ by simp [dotProduct_smul])

@[simp]
theorem annihilatorBilinForm_apply {R : Type*} [CommRing R] (n : ℕ) (α : R) (c d : Fin n → R) :
    annihilatorBilinForm n α c d = Matrix.vecMul c (annihilatorGramMatrix n α) ⬝ᵥ d := by
  rw [annihilatorBilinForm]; rfl

theorem isSymm_annihilatorBilinForm {R : Type*} [CommRing R] (n : ℕ) (α : R) :
    (annihilatorBilinForm n α).IsSymm :=
  ⟨fun c d ↦ vecMul_annihilatorGramMatrix_dotProduct_comm α c d⟩

/-- Descended `R`-bilinear pairing on `OreModBinomial (AlgHom.id k R) 0 n α` from Equation (6.3). -/
noncomputable def annihilatorQuotPairing {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    [Nontrivial R] {n : ℕ} [NeZero n] (α : R) :
    LinearMap.BilinForm R (OreModBinomial (AlgHom.id k R) 0 n α) :=
  LinearMap.BilinForm.congr (wordToOreQuot (AlgHom.id k R) 0 (n := n) α) (annihilatorBilinForm n α)

theorem annihilatorQuotPairing_wordToOreQuot {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] [Nontrivial R] {n : ℕ} [NeZero n] (α : R) (c d : Fin n → R) :
    annihilatorQuotPairing α (wordToOreQuot (AlgHom.id k R) 0 (n := n) α c)
        (wordToOreQuot (AlgHom.id k R) 0 (n := n) α d) =
      Matrix.vecMul c (annihilatorGramMatrix n α) ⬝ᵥ d := by
  simp only [annihilatorQuotPairing, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply,
    annihilatorBilinForm_apply]

@[simp]
theorem annihilatorQuotPairing_mk {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    [Nontrivial R] {n : ℕ} [NeZero n] (α : R) (f g : OreExtension (AlgHom.id k R) 0) :
    annihilatorQuotPairing (n := n) α
        (Submodule.Quotient.mk f : OreModBinomial (AlgHom.id k R) 0 n α)
        (Submodule.Quotient.mk g : OreModBinomial (AlgHom.id k R) 0 n α) =
      annihilatorPairing (AlgHom.id k R) 0 (n := n) α f g := by
  let e := wordToOreQuot (AlgHom.id k R) 0 (n := n) α
  have hc := (Submodule.Quotient.eq _).mp (e.apply_symm_apply (Submodule.Quotient.mk f))
  have hd := (Submodule.Quotient.eq _).mp (e.apply_symm_apply (Submodule.Quotient.mk g))
  change annihilatorBilinForm n α (e.symm _) (e.symm _) = _
  rw [annihilatorBilinForm_apply, ← annihilatorPairing_wordToOre_eq_dotProduct (k := k),
    annihilatorPairing_mod_eq α hc hd]

/-- Repaired Lemma 6.9 (`main.tex` lines 579–581, coordinate version): for `α ≠ 0`,
`annihilatorBilinForm n α` is nondegenerate (counterexamples for `δ ≠ 0` or `θ ≠ id` are in
`Examples.lean`). -/
theorem nondegenerate_annihilatorBilinForm {F : Type*} [Field F] (n : ℕ) {α : F} (hα : α ≠ 0) :
    (annihilatorBilinForm n α).Nondegenerate := by
  have hleft : ∀ c : Fin n → F, (∀ d, annihilatorBilinForm n α c d = 0) → c = 0 := fun c hc ↦
    (mulGramEquiv n hα).injective (by
      rw [map_zero]; ext j; simpa [annihilatorBilinForm_apply] using hc (Pi.single j 1))
  exact ⟨hleft, fun d hd ↦ hleft d fun c ↦ by
    rw [annihilatorBilinForm_apply, vecMul_annihilatorGramMatrix_dotProduct_comm]; exact hd c⟩

/-- Repaired Lemma 6.9 (`main.tex` lines 579–581, quotient version). -/
theorem nondegenerate_annihilatorQuotPairing {k F : Type*} [CommSemiring k] [Field F]
    [Algebra k F] {n : ℕ} [NeZero n] {α : F} (hα : α ≠ 0) :
    (annihilatorQuotPairing (k := k) (R := F) (n := n) α).IsSymm ∧
      (annihilatorQuotPairing (k := k) (R := F) (n := n) α).Nondegenerate :=
  ⟨⟨fun _ _ ↦ by simp only [annihilatorQuotPairing, LinearMap.BilinForm.congr_apply,
      annihilatorBilinForm_apply, vecMul_annihilatorGramMatrix_dotProduct_comm]⟩,
    (nondegenerate_annihilatorBilinForm n hα).congr _⟩

/-- Remark 6.10(1) (`main.tex` line 591): right annihilator candidate `C_R^∘`. -/
def annihilatorDualRight {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] [Nontrivial R]
    (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : R)
    (C : LinearCode R (Fin n)) : Set (Fin n → R) :=
  { f | ∀ c ∈ C, annihilatorPairing θ δ (n := n) α (wordToOre f) (wordToOre c) = 0 }

theorem mem_annihilatorDualRight_iff {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} [NeZero n] {α : R}
    {C : LinearCode R (Fin n)} {f : Fin n → R} :
    f ∈ annihilatorDualRight θ δ α C ↔
      ∀ c ∈ C, annihilatorPairing θ δ (n := n) α (wordToOre f) (wordToOre c) = 0 := Iff.rfl

/-- Remark 6.10(2) (`main.tex` line 592): left annihilator candidate `C_L^∘`. -/
def annihilatorDualLeft {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] [Nontrivial R]
    (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : R)
    (C : LinearCode R (Fin n)) : Set (Fin n → R) :=
  { f | ∀ c ∈ C, annihilatorPairing θ δ (n := n) α (wordToOre c) (wordToOre f) = 0 }

theorem mem_annihilatorDualLeft_iff {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} [NeZero n] {α : R}
    {C : LinearCode R (Fin n)} {f : Fin n → R} :
    f ∈ annihilatorDualLeft θ δ α C ↔
      ∀ c ∈ C, annihilatorPairing θ δ (n := n) α (wordToOre c) (wordToOre f) = 0 := Iff.rfl

/-- Remark 6.10(3) (`main.tex` line 593): two-sided annihilator candidate `C^∘`. -/
def annihilatorDualSet {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] [Nontrivial R]
    (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : R)
    (C : LinearCode R (Fin n)) : Set (Fin n → R) :=
  { f | ∀ c ∈ C, annihilatorPairing θ δ (n := n) α (wordToOre c) (wordToOre f) = 0 ∧
      annihilatorPairing θ δ (n := n) α (wordToOre f) (wordToOre c) = 0 }

theorem mem_annihilatorDualSet_iff {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} [NeZero n] {α : R}
    {C : LinearCode R (Fin n)} {f : Fin n → R} :
    f ∈ annihilatorDualSet θ δ α C ↔
      ∀ c ∈ C, annihilatorPairing θ δ (n := n) α (wordToOre c) (wordToOre f) = 0 ∧
        annihilatorPairing θ δ (n := n) α (wordToOre f) (wordToOre c) = 0 := Iff.rfl

theorem annihilatorDualSet_eq_inter {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : R)
    (C : LinearCode R (Fin n)) :
    annihilatorDualSet θ δ α C = annihilatorDualLeft θ δ α C ∩ annihilatorDualRight θ δ α C :=
  Set.ext fun _ ↦ ⟨fun h ↦ ⟨fun c hc ↦ (h c hc).1, fun c hc ↦ (h c hc).2⟩,
    fun ⟨h₁, h₂⟩ c hc ↦ ⟨h₁ c hc, h₂ c hc⟩⟩

/-- Annihilator dual submodule `C^∘` for `(Id, 0, α)` (`main.tex` line 599). -/
def annihilatorDual {R : Type*} [CommRing R] {n : ℕ} (α : R)
    (C : LinearCode R (Fin n)) : LinearCode R (Fin n) where
  carrier := { d | ∀ c ∈ C, Matrix.vecMul c (annihilatorGramMatrix n α) ⬝ᵥ d = 0 }
  zero_mem' _ _ := dotProduct_zero _
  add_mem' {d₁ d₂} h₁ h₂ c hc := by rw [dotProduct_add, h₁ c hc, h₂ c hc, add_zero]
  smul_mem' a {d} hd c hc := by rw [dotProduct_smul, hd c hc, smul_zero]

theorem mem_annihilatorDual_iff {R : Type*} [CommRing R] {n : ℕ} {α : R}
    {C : LinearCode R (Fin n)} {d : Fin n → R} :
    d ∈ annihilatorDual α C ↔ ∀ c ∈ C, Matrix.vecMul c (annihilatorGramMatrix n α) ⬝ᵥ d = 0 :=
  Iff.rfl

theorem mem_annihilatorDual_iff_annihilatorPairing {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] [Nontrivial R] {n : ℕ} [NeZero n] (α : R)
    (C : LinearCode R (Fin n)) (d : Fin n → R) :
    d ∈ annihilatorDual α C ↔
      ∀ c ∈ C, annihilatorPairing (AlgHom.id k R) 0 (n := n) α (wordToOre c) (wordToOre d) = 0 := by
  simp only [mem_annihilatorDual_iff, annihilatorPairing_wordToOre_eq_dotProduct]

theorem coe_annihilatorDual_eq_annihilatorDualSet {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] [Nontrivial R] {n : ℕ} [NeZero n] (α : R) (C : LinearCode R (Fin n)) :
    (annihilatorDual α C : Set (Fin n → R)) = annihilatorDualSet (AlgHom.id k R) 0 α C ∧
      annihilatorDualLeft (AlgHom.id k R) 0 α C = (annihilatorDual α C : Set (Fin n → R)) ∧
      annihilatorDualRight (AlgHom.id k R) 0 α C = (annihilatorDual α C : Set (Fin n → R)) := by
  have hL : annihilatorDualLeft (AlgHom.id k R) 0 α C = (annihilatorDual α C : Set (Fin n → R)) :=
    Set.ext fun d ↦ (mem_annihilatorDual_iff_annihilatorPairing (k := k) α C d).symm
  have hR : annihilatorDualRight (AlgHom.id k R) 0 α C =
      (annihilatorDual α C : Set (Fin n → R)) := Set.ext fun d ↦ by
    simp only [annihilatorDualRight, Set.mem_ofPred_eq, SetLike.mem_coe, mem_annihilatorDual_iff,
      annihilatorPairing_wordToOre_eq_dotProduct, vecMul_annihilatorGramMatrix_dotProduct_comm _ d]
  exact ⟨by rw [annihilatorDualSet_eq_inter, hL, hR, Set.inter_self], hL, hR⟩

/-- Exact Gram identity `(C · A)^⊥ = C^∘` (`main.tex` line 623). -/
theorem euclideanDual_map_mulGramEquiv {F : Type*} [Field F] {n : ℕ} {α : F} (hα : α ≠ 0)
    (C : LinearCode F (Fin n)) :
    (C.map (mulGramEquiv n hα).toLinearMap).euclideanDual = annihilatorDual α C := by
  ext d
  simp only [Submodule.mem_euclideanDual, Submodule.mem_map, LinearEquiv.coe_coe,
    mem_annihilatorDual_iff]
  exact ⟨fun h c hc ↦ h (mulGramEquiv n hα c) ⟨c, hc, rfl⟩,
    fun h _ ⟨c, hc, hx⟩ ↦ hx ▸ h c hc⟩

/-- Exact Gram identity `C^∘ · A = C^⊥` (`main.tex` line 623). -/
theorem map_annihilatorDual_mulGramEquiv {F : Type*} [Field F] {n : ℕ} {α : F} (hα : α ≠ 0)
    (C : LinearCode F (Fin n)) :
    (annihilatorDual α C).map (mulGramEquiv n hα).toLinearMap = C.euclideanDual := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_euclideanDual, mem_annihilatorDual_iff,
    LinearEquiv.coe_coe]
  refine ⟨fun ⟨d, hd, hx⟩ c hc ↦ ?_, fun hx ↦ ⟨(mulGramEquiv n hα).symm x, fun c hc ↦ ?_,
    (mulGramEquiv n hα).apply_symm_apply x⟩⟩
  · rw [← hx, mulGramEquiv_apply, ← vecMul_annihilatorGramMatrix_dotProduct_eq]; exact hd c hc
  · rw [vecMul_annihilatorGramMatrix_dotProduct_eq, ← mulGramEquiv_apply n hα,
      (mulGramEquiv n hα).apply_symm_apply]; exact hx c hc

@[simp]
theorem annihilatorDual_annihilatorDual {F : Type*} [Field F] {n : ℕ} {α : F} (hα : α ≠ 0)
    (C : LinearCode F (Fin n)) : annihilatorDual α (annihilatorDual α C) = C := by
  rw [← euclideanDual_map_mulGramEquiv hα (annihilatorDual α C),
    map_annihilatorDual_mulGramEquiv hα C, Submodule.euclideanDual_euclideanDual]

theorem finrank_add_finrank_annihilatorDual {F : Type*} [Field F] {n : ℕ} {α : F} (hα : α ≠ 0)
    (C : LinearCode F (Fin n)) :
    Module.finrank F C + Module.finrank F (annihilatorDual α C) = n := by
  rw [← euclideanDual_map_mulGramEquiv hα C, ← LinearEquiv.finrank_map_eq (mulGramEquiv n hα) C]
  simpa using Submodule.finrank_add_finrank_euclideanDual (C.map (mulGramEquiv n hα).toLinearMap)

/-- Right multiplication by `annihilatorGramMatrix n α` (`α ≠ 0`) preserves Hamming weight. -/
theorem hammingNorm_mulGramEquiv {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {α : F}
    (hα : α ≠ 0) (c : Fin n → F) : hammingNorm (mulGramEquiv n hα c) = hammingNorm c := by
  simp only [hammingNorm, mulGramEquiv_apply]
  refine Finset.card_bij (fun j _ ↦ if hj : (j : ℕ) = 0 then j else ⟨n - (j : ℕ), by omega⟩)
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      vecMul_annihilatorGramMatrix_apply] at hj ⊢
    split_ifs at hj ⊢ <;> [exact hj; exact left_ne_zero_of_mul hj]
  · by_cases h1 : (j₁ : ℕ) = 0 <;> by_cases h2 : (j₂ : ℕ) = 0 <;>
      simp only [h1, h2, ↓reduceDIte] at heq
    · exact Fin.ext (h1.trans h2.symm)
    · have hv := congrArg Fin.val heq; simp only [h1] at hv; omega
    · have hv := congrArg Fin.val heq; simp only [h2] at hv; omega
    · have hv := congrArg Fin.val heq; exact Fin.ext (by simp only at hv; omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hi0 : (i : ℕ) = 0
    · exact ⟨i, by simp [Finset.mem_filter, vecMul_annihilatorGramMatrix_apply, hi0, hi],
        by simp [hi0]⟩
    · let j : Fin n := ⟨n - (i : ℕ), by omega⟩
      have hj0 : (j : ℕ) ≠ 0 := by simp [j]; have := i.isLt; omega
      have hji : (⟨n - (j : ℕ), by omega⟩ : Fin n) = i := Fin.ext (by simp [j]; omega)
      exact ⟨j, by simp [Finset.mem_filter, vecMul_annihilatorGramMatrix_apply, hj0, hji,
        mul_ne_zero hi hα], by simp [hj0, hji]⟩

/-- Remark 6.10 (`main.tex` line 599): `annihilatorDual α C` preserves `(Id, 0, α)`-cyclicity. -/
theorem isSkewConstacyclic_annihilatorDual {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] [Nontrivial R] {n : ℕ} [NeZero n] (α : R) (C : LinearCode R (Fin n))
    (hC : IsSkewConstacyclic (0 : SigmaDerivation (AlgHom.id k R)) α C) :
    IsSkewConstacyclic (0 : SigmaDerivation (AlgHom.id k R)) α (annihilatorDual α C) := by
  intro d hd c hc
  rw [← annihilatorQuotPairing_wordToOreQuot (k := k), wordToOreQuot_pseudoLinearTransform]
  have hshift : annihilatorQuotPairing α (wordToOreQuot (AlgHom.id k R) 0 (n := n) α c)
      ((X : OreExtension (AlgHom.id k R) 0) • wordToOreQuot (AlgHom.id k R) 0 (n := n) α d) =
      annihilatorQuotPairing α
        ((X : OreExtension (AlgHom.id k R) 0) • wordToOreQuot (AlgHom.id k R) 0 (n := n) α c)
        (wordToOreQuot (AlgHom.id k R) 0 (n := n) α d) := by
    rw [wordToOreQuot_apply, wordToOreQuot_apply, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul, annihilatorQuotPairing_mk,
      annihilatorQuotPairing_mk, annihilatorPairing, annihilatorPairing, ← mul_assoc,
      oreExtension_id_zero_mul_comm (wordToOre c) X, mul_assoc]
  rw [hshift, ← wordToOreQuot_pseudoLinearTransform, annihilatorQuotPairing_wordToOreQuot]
  exact hd _ (hC c hc)

/-- Example 2 in Remark 6.10 (`main.tex` lines 596–598): for `C = ⟨X^2 + w⟩` in
`𝔽₄[X; σ₂, 0] / ⟨X^6 - 1⟩`, none of `C_R^∘, C_L^∘, C^∘` is invariant under left shift by `X`. -/
theorem example_f4_annihilatorDual_not_invariant {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {w : F} (hw : w ^ 2 + w + 1 = 0)
    (θ : F →ₐ[ZMod 2] F) (hθ : ∀ x : F, θ x = x ^ 2) :
    let code := skewConstacyclicCodeOfGen θ 0 (n := 6) 1 (X ^ 2 + C w)
    let T := pseudoLinearTransform (0 : SigmaDerivation θ) (companionMatrix 6 1)
    (¬ ∀ f ∈ annihilatorDualRight θ 0 1 code, T f ∈ annihilatorDualRight θ 0 1 code) ∧
      (¬ ∀ f ∈ annihilatorDualLeft θ 0 1 code, T f ∈ annihilatorDualLeft θ 0 1 code) ∧
      (¬ ∀ f ∈ annihilatorDualSet θ 0 1 code, T f ∈ annihilatorDualSet θ 0 1 code) := by
  intro code T
  let g : OreExtension θ (0 : SigmaDerivation θ) := X ^ 2 + C w
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h2 : (2 : F) = 0 := two_eq_zero_of_natCard_eq_four hF
  have hdup : ∀ x : F, x + x = 0 := fun x ↦ by linear_combination x * h2
  have hw_ne : w ≠ 0 ∧ w ≠ 1 := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mp hw
  have hw3 : w ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hw
  have hθ2 : ∀ x : F, θ (θ x) = x := fun x ↦ by
    let _ := Fintype.ofFinite F
    have hcard : Fintype.card F = 4 := Nat.card_eq_fintype_card.symm.trans hF
    rw [hθ (θ x), hθ x, ← pow_mul, show 2 * 2 = Fintype.card F by omega, FiniteField.pow_card]
  have hw4 : (w ^ 2) ^ 2 = w := by rw [← hθ (w ^ 2), ← hθ w, hθ2]
  have hiter2 : ∀ x : F, (θ : F → F)^[2] x = x := hθ2
  have hiter3 : ∀ x : F, (θ : F → F)^[3] x = x ^ 2 := fun x ↦ by
    change θ ((θ : F → F)^[2] x) = x ^ 2; rw [hiter2, hθ]
  have hiter4 : ∀ x : F, (θ : F → F)^[4] x = x := fun x ↦ by
    change θ ((θ : F → F)^[3] x) = x; rw [hiter3, ← hθ, hθ2]
  have hiter5 : ∀ x : F, (θ : F → F)^[5] x = x ^ 2 := fun x ↦ by
    change θ ((θ : F → F)^[4] x) = x ^ 2; rw [hiter4, hθ]
  have hpair6 : ∀ p q : Fin 6 → F, annihilatorPairing θ 0 (n := 6) 1 (wordToOre p) (wordToOre q) =
      p 0 * q 0 + p 1 * (q 5) ^ 2 + p 2 * q 4 + p 3 * (q 3) ^ 2 + p 4 * q 2 + p 5 * (q 1) ^ 2 :=
    fun p q ↦ by
      rw [annihilatorPairing_wordToOre_zero_deriv, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
        show ((5 : Fin 6) : ℕ) = 5 from rfl, mul_one, Function.iterate_one, hθ,
        hiter2, hiter3, hiter4, hiter5]
      norm_num
  have hg_eq : g = monomial 2 1 + monomial 0 w := by
    simp only [g, X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial w 0, pow_zero, mul_one]
  have hg_deg : g.natDegree = 2 := le_antisymm
    (by rw [hg_eq]; exact (natDegree_add_le _ _).trans (max_le (natDegree_monomial_le 2 1)
      (by simp)))
    (le_natDegree_of_ne_zero (by rw [hg_eq, coeff_add, coeff_monomial, coeff_monomial]; simp))
  have hg_mon : g.Monic := by
    rw [monic_iff, leadingCoeff_def, hg_deg, hg_eq, coeff_add, coeff_monomial, coeff_monomial]; simp
  have hdvd : OreExtension.RightDvd g (X ^ 6 - C 1) := by
    refine ⟨monomial 4 1 + monomial 2 w + monomial 0 (w ^ 2), ?_⟩
    ext k
    rw [hg_eq, add_mul, add_mul, mul_add, mul_add, mul_add]
    simp_rw [monomial_mul_monomial_zero, iterate_map_one, hiter4, hiter2,
      Function.iterate_zero_apply]
    simp only [coeff_sub, coeff_add, X_pow_eq_monomial, coeff_monomial, coeff_C, mul_one, one_mul]
    by_cases hk6 : 6 = k
    · subst hk6; simp
    · by_cases hk4 : 4 = k
      · subst hk4; simp [hdup]
      · by_cases hk2 : 2 = k
        · subst hk2; simp [← sq, hdup]
        · by_cases hk0 : 0 = k
          · subst hk0; simp only [hk6, hk4, hk2, ↓reduceIte, zero_add, add_zero]
            linear_combination -hw3 - h2
          · simp [hk6, hk4, hk2, hk0, Ne.symm hk0]
  let f : Fin 6 → F := fun i ↦
    if (i : ℕ) = 0 then 1 else if (i : ℕ) = 2 then w ^ 2 else if (i : ℕ) = 4 then w else 0
  have hf_mem : f ∈ annihilatorDualSet θ 0 1 code := by
    intro c hc
    obtain ⟨u, hu⟩ := (mem_skewConstacyclicCodeOfGen_iff_rightDvd hdvd).mp hc
    have hu4 : coeff u 4 = 0 := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hlt := natDegree_wordToOre_lt (θ := θ) (δ := 0) c
        rw [hu, hg_mon.natDegree_mul hu0, hg_deg] at hlt
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hc0 : c 0 = coeff u 0 * w := by
      simpa [coeff_wordToOre, hg_eq, coeff_mul_zero_derivation] using
        congrArg (fun p ↦ coeff p 0) hu
    have hc2 : c 2 = coeff u 0 + coeff u 2 * w := by
      simpa [coeff_wordToOre, hg_eq, mul_add, coeff_mul_zero_derivation,
        Finset.Nat.antidiagonal_succ, hθ, hiter2, iterate_map_zero] using
        congrArg (fun p ↦ coeff p 2) hu
    have hc4 : c 4 = coeff u 2 := by
      simpa [coeff_wordToOre, hg_eq, mul_add, coeff_mul_zero_derivation,
        Finset.Nat.antidiagonal_succ, hθ, hiter2, hiter3, hiter4, hu4, iterate_map_zero] using
        congrArg (fun p ↦ coeff p 4) hu
    rw [hpair6 c f, hpair6 f c]
    simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
      show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl, ↓reduceIte,
      hc0, hc2, hc4]
    norm_num
    exact ⟨by linear_combination (coeff u 0 * w + coeff u 2 * w ^ 2) * h2,
      by linear_combination (coeff u 0 * w + coeff u 2 * w ^ 2) * h2⟩
  let c₁ : Fin 6 → F := fun i ↦ if (i : ℕ) = 1 then w ^ 2 else if (i : ℕ) = 3 then 1 else 0
  have hc₁_mem : c₁ ∈ code := ⟨X, by
    rw [wordToOreQuot_apply]; congr 1
    change wordToOre c₁ = X * g
    ext k
    rw [hg_eq, show (X : OreExtension θ 0) = monomial 1 1 by rw [← pow_one X, X_pow_eq_monomial],
      mul_add, monomial_mul_monomial_zero, monomial_mul_monomial_zero, iterate_map_one,
      Function.iterate_one, hθ, coeff_wordToOre, coeff_add, coeff_monomial, coeff_monomial]
    by_cases hk : k < 6
    · simp only [hk, ↓reduceDIte, c₁]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · by_cases hk3 : k = 3
        · subst hk3; simp
        · simp [hk1, hk3, Ne.symm hk1, Ne.symm hk3]
    · simp [hk, show 1 + 2 ≠ k by omega, show 1 + 0 ≠ k by omega]⟩
  have hTf : ∀ i : Fin 6, T f i =
      if (i : ℕ) = 1 then 1 else if (i : ℕ) = 3 then w else if (i : ℕ) = 5 then w ^ 2 else 0 := by
    intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa [T, f, Fin.last] using pseudoLinearTransform_companionMatrix_zero
        (0 : SigmaDerivation θ) 5 1 f
    · rw [show T f j.succ = θ (f j.castSucc) by
        simpa [T] using pseudoLinearTransform_companionMatrix_succ (0 : SigmaDerivation θ) 5 1 f j]
      fin_cases j <;> simp [f, hθ, hw4]
  have hTf_notR : T f ∉ annihilatorDualRight θ 0 1 code := fun hmem ↦ by
    have h0 := hmem c₁ hc₁_mem
    rw [hpair6 (T f) c₁] at h0
    simp only [hTf, c₁, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
      show ((5 : Fin 6) : ℕ) = 5 from rfl, ↓reduceIte, hw4] at h0
    norm_num at h0
    exact hw_ne.2 (by linear_combination h0 - hw3 - h2)
  have hTf_notL : T f ∉ annihilatorDualLeft θ 0 1 code := fun hmem ↦ by
    have h0 := hmem c₁ hc₁_mem
    rw [hpair6 c₁ (T f)] at h0
    simp only [hTf, c₁, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
      show ((5 : Fin 6) : ℕ) = 5 from rfl, ↓reduceIte] at h0
    norm_num at h0; rw [hw4] at h0
    exact hw_ne.1 (by linear_combination hw - h0 + hw3)
  exact ⟨fun h ↦ hTf_notR (h f fun c hc ↦ (hf_mem c hc).2),
    fun h ↦ hTf_notL (h f fun c hc ↦ (hf_mem c hc).1),
    fun h ↦ hTf_notR fun c hc ↦ (h f hf_mem c hc).2⟩

/-- Unconditional concrete instantiation of the `𝔽₄` Remark 6.10 example on `GaloisField 2 2`. -/
theorem example_galoisField4_annihilatorDual_not_invariant :
    ∃ (w : GaloisField 2 2) (θ : GaloisField 2 2 →ₐ[ZMod 2] GaloisField 2 2),
      w ^ 2 + w + 1 = 0 ∧ (∀ x, θ x = x ^ 2) ∧
        let code := skewConstacyclicCodeOfGen θ 0 (n := 6) 1 (X ^ 2 + C w)
        let T := pseudoLinearTransform (0 : SigmaDerivation θ) (companionMatrix 6 1)
        (¬ ∀ f ∈ annihilatorDualRight θ 0 1 code, T f ∈ annihilatorDualRight θ 0 1 code) ∧
          (¬ ∀ f ∈ annihilatorDualLeft θ 0 1 code, T f ∈ annihilatorDualLeft θ 0 1 code) ∧
          (¬ ∀ f ∈ annihilatorDualSet θ 0 1 code, T f ∈ annihilatorDualSet θ 0 1 code) := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨w, hw⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  let θ : GaloisField 2 2 →ₐ[ZMod 2] GaloisField 2 2 :=
    FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 2)
  exact ⟨w, θ, hw, fun x ↦ by simp [θ], example_f4_annihilatorDual_not_invariant hcard hw θ
    fun x ↦ by simp [θ]⟩

/-- Generator polynomial of the annihilator dual (`main.tex` line 599): if `C = ⟨g⟩` with `α ≠ 0`,
`g` monic, and `h * g = X ^ n - C α`, then `h` is monic and `annihilatorDual α C = ⟨h⟩`. -/
theorem annihilatorDual_skewConstacyclicCodeOfGen {k F : Type*} [CommSemiring k] [Field F]
    [Algebra k F] {n : ℕ} [NeZero n] {α : F} (hα : α ≠ 0)
    {g h : OreExtension (AlgHom.id k F) 0} (hg_mon : g.Monic) (hfac : h * g = X ^ n - C α) :
    h.Monic ∧
      annihilatorDual α (skewConstacyclicCodeOfGen (AlgHom.id k F) 0 (n := n) α g) =
        skewConstacyclicCodeOfGen (AlgHom.id k F) 0 (n := n) α h := by
  have hm_mon : (X (σ := AlgHom.id k F) (δ := 0) ^ n - C α).Monic :=
    monic_X_pow_sub_C' (NeZero.pos n) α
  have hh_mon : h.Monic := by
    rw [monic_iff, ← hg_mon.leadingCoeff_mul h, hfac, monic_iff.mp hm_mon]
  have hdvd_g : OreExtension.RightDvd g (X ^ n - C α) := ⟨h, hfac.symm⟩
  have hdvd_h : OreExtension.RightDvd h (X ^ n - C α) :=
    ⟨g, (oreExtension_id_zero_mul_comm h g ▸ hfac).symm⟩
  have hdeg_add : h.natDegree + g.natDegree = n := by
    rw [← hg_mon.natDegree_mul hh_mon.ne_zero, hfac, natDegree_X_pow_sub_C' (NeZero.pos n) α]
  have hle : skewConstacyclicCodeOfGen (AlgHom.id k F) 0 (n := n) α h ≤
      annihilatorDual α (skewConstacyclicCodeOfGen (AlgHom.id k F) 0 (n := n) α g) := by
    intro d hd; rw [mem_annihilatorDual_iff_annihilatorPairing (k := k)]; intro c hc
    obtain ⟨q₁, hq₁⟩ := (mem_skewConstacyclicCodeOfGen_iff_rightDvd hdvd_g).mp hc
    obtain ⟨q₂, hq₂⟩ := (mem_skewConstacyclicCodeOfGen_iff_rightDvd hdvd_h).mp hd
    unfold annihilatorPairing
    have hmem : wordToOre (θ := AlgHom.id k F) (δ := 0) c * wordToOre d ∈
        Ideal.span ({X ^ n - C α} : Set (OreExtension (AlgHom.id k F) 0)) := by
      refine Ideal.mem_span_singleton'.mpr ⟨q₁ * q₂, ?_⟩
      calc (q₁ * q₂) * (X ^ n - C α)
          = q₁ * (q₂ * (g * h)) := by rw [← hfac, mul_assoc, oreExtension_id_zero_mul_comm h g]
        _ = q₁ * ((g * q₂) * h) := by rw [← mul_assoc q₂ g h, oreExtension_id_zero_mul_comm q₂ g]
        _ = wordToOre c * wordToOre d := by rw [hq₁, hq₂]; simp only [mul_assoc]
    rw [(modByUnit_eq_zero_iff _ hm_mon.isUnit_leadingCoeff).mpr hmem, coeff_zero]
  have hdim_g := finrank_skewConstacyclicCodeOfGen hg_mon hdvd_g
  have hdim_h := finrank_skewConstacyclicCodeOfGen hh_mon hdvd_h
  have hdim_sum := finrank_add_finrank_annihilatorDual hα
    (skewConstacyclicCodeOfGen (AlgHom.id k F) 0 (n := n) α g)
  exact ⟨hh_mon, (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm⟩

/-- Theorem 6.11 (`\label{Ann dual containing over F_q}`, `main.tex` lines 601–603):
`annihilatorDual α C ≤ C ↔ RightDvd g h`. -/
theorem annihilatorDual_le_iff_rightDvd {k F : Type*} [CommSemiring k] [Field F] [Algebra k F]
    {n : ℕ} [NeZero n] {α : F} (hα : α ≠ 0) {g h : OreExtension (AlgHom.id k F) 0}
    (hg_mon : g.Monic) (hfac : h * g = X ^ n - C α) :
    annihilatorDual α (skewConstacyclicCodeOfGen (AlgHom.id k F) 0 (n := n) α g) ≤
        skewConstacyclicCodeOfGen (AlgHom.id k F) 0 (n := n) α g ↔
      OreExtension.RightDvd g h := by
  obtain ⟨hh_mon, hdual⟩ := annihilatorDual_skewConstacyclicCodeOfGen hα hg_mon hfac
  have hdvd_g : OreExtension.RightDvd g (X ^ n - C α) := ⟨h, hfac.symm⟩
  have hdvd_h : OreExtension.RightDvd h (X ^ n - C α) :=
    ⟨g, (oreExtension_id_zero_mul_comm h g ▸ hfac).symm⟩
  rw [hdual]; refine ⟨fun hsub ↦ ?_, fun hgh c hc ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos g.natDegree with hgr0 | hgr_pos
    · have hlc : coeff g 0 = 1 := by
        have hm := monic_iff.mp hg_mon; rwa [leadingCoeff_def, hgr0] at hm
      rw [eq_C_coeff_zero_of_natDegree_eq_zero hgr0, hlc, C_one]; exact one_rightDvd h
    · have hdeg_add : h.natDegree + g.natDegree = n := by
        rw [← hg_mon.natDegree_mul hh_mon.ne_zero, hfac, natDegree_X_pow_sub_C' (NeZero.pos n) α]
      have hh_lt : h.natDegree < n := by omega
      have hword : wordToOre (θ := AlgHom.id k F) (δ := 0)
          (fun i : Fin n ↦ coeff h (i : ℕ)) = h := by
        ext j; rw [coeff_wordToOre]; split_ifs with hj
        · rfl
        · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hh_lt (not_lt.mp hj))).symm
      have hmemC := hsub ⟨1, by rw [one_mul, wordToOreQuot_apply, hword]⟩
      rwa [mem_skewConstacyclicCodeOfGen_iff_rightDvd hdvd_g, hword] at hmemC
  · rw [mem_skewConstacyclicCodeOfGen_iff_rightDvd hdvd_h] at hc
    exact (mem_skewConstacyclicCodeOfGen_iff_rightDvd hdvd_g).mpr (hgh.trans hc)

/-- Classical dual-containment reduction for Theorem 6.12: `C₂^∘ ≤ C₁ ↔ (C₂ · A)^⊥ ≤ C₁`. -/
theorem annihilatorDual_le_iff_euclideanDual_map_le {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : α ≠ 0) (C₁ C₂ : LinearCode F (Fin n)) :
    annihilatorDual α C₂ ≤ C₁ ↔
      (C₂.map (mulGramEquiv n hα).toLinearMap).euclideanDual ≤ C₁ := by
  rw [euclideanDual_map_mulGramEquiv]

/-- Dimension preservation `dim_F (C · A) = dim_F C` for Theorems 6.12 and 6.13. -/
@[simp]
theorem finrank_map_mulGramEquiv {F : Type*} [Field F] {n : ℕ} {α : F} (hα : α ≠ 0)
    (C : LinearCode F (Fin n)) :
    Module.finrank F (C.map (mulGramEquiv n hα).toLinearMap) = Module.finrank F C :=
  LinearEquiv.finrank_map_eq (mulGramEquiv n hα) C

/-- Codeword-difference set identity for Theorem 6.12 (`main.tex` line 623). -/
theorem annihilator_css_codeword_set_eq {F : Type*} [Field F] {n : ℕ} {α : F} (hα : α ≠ 0)
    (C₁ C₂ : LinearCode F (Fin n)) :
    let D₂ : LinearCode F (Fin n) := C₂.map (mulGramEquiv n hα).toLinearMap
    ((C₁ : Set (Fin n → F)) \ (D₂.euclideanDual : Set (Fin n → F))) ∪
        ((D₂ : Set (Fin n → F)) \ (C₁.euclideanDual : Set (Fin n → F))) =
      ((C₁ : Set (Fin n → F)) \ (annihilatorDual α C₂ : Set (Fin n → F))) ∪
        ((D₂ : Set (Fin n → F)) \
          (((annihilatorDual α C₁).map (mulGramEquiv n hα).toLinearMap) : Set (Fin n → F))) := by
  simp only [euclideanDual_map_mulGramEquiv, map_annihilatorDual_mulGramEquiv]

/-- Weight-set reduction for Theorem 6.13 (`main.tex` line 635). -/
theorem annihilator_css_distance_set_eq {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {α : F}
    (hα : α ≠ 0) (C : LinearCode F (Fin n)) :
    {w : ℕ | ∃ c ∈ ((C : Set (Fin n → F)) \ (annihilatorDual α C : Set (Fin n → F))) ∪
        (((C.map (mulGramEquiv n hα).toLinearMap) : Set (Fin n → F)) \
          (((annihilatorDual α C).map (mulGramEquiv n hα).toLinearMap) : Set (Fin n → F))),
      hammingNorm c = w} =
      {w : ℕ | ∃ c ∈ (C : Set (Fin n → F)) \ (annihilatorDual α C : Set (Fin n → F)),
        hammingNorm c = w} := by
  ext w; simp only [Set.mem_ofPred_eq, Set.mem_union]
  refine ⟨?_, fun ⟨c, hc, hcw⟩ ↦ ⟨c, Or.inl hc, hcw⟩⟩
  rintro ⟨c, hc | ⟨⟨c₀, hc₀C, rfl⟩, hc₀_not⟩, rfl⟩
  · exact ⟨c, hc, rfl⟩
  · exact ⟨c₀, ⟨hc₀C, fun hc₀_dual ↦ hc₀_not (Submodule.mem_map_of_mem hc₀_dual)⟩,
      (hammingNorm_mulGramEquiv hα c₀).symm⟩

/-- Whenever `2 * dim_F C > n`, `¬ C ≤ annihilatorDual α C`. -/
theorem not_le_annihilatorDual_of_lt_two_mul_finrank {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : α ≠ 0) {C : LinearCode F (Fin n)} (hk : n < 2 * Module.finrank F C) :
    ¬ C ≤ annihilatorDual α C := fun hle ↦ by
  have := Submodule.finrank_mono hle
  have := finrank_add_finrank_annihilatorDual hα C
  omega

/-- Minimum-distance lower bound for Theorem 6.13 (`main.tex` line 635). -/
theorem hammingMinDist_le_sInf_diff_annihilatorDual {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : F} {C : LinearCode F (Fin n)} (hne : ¬ C ≤ annihilatorDual α C) :
    (C : Set (Fin n → F)).hammingMinDist ≤
      sInf {w : ℕ | ∃ c ∈ (C : Set (Fin n → F)) \ (annihilatorDual α C : Set (Fin n → F)),
        hammingNorm c = w} := by
  have hnonempty : {w : ℕ | ∃ c ∈ (C : Set (Fin n → F)) \ (annihilatorDual α C : Set (Fin n → F)),
      hammingNorm c = w}.Nonempty := by
    by_contra hemp
    exact hne fun c hc ↦ by_contra fun hc_not ↦ hemp ⟨hammingNorm c, c, ⟨hc, hc_not⟩, rfl⟩
  obtain ⟨c, ⟨hcC, hc_not⟩, hmin⟩ := Nat.sInf_mem hnonempty
  rw [← hmin]
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem hcC
    (fun h0 ↦ hc_not (h0 ▸ (annihilatorDual α C).zero_mem))

/-- **Theorem 6.12 (`\label{annCSSconstruction}`, Annihilator CSS Construction, `main.tex` lines
622–624)**: let `C₁, C₂ : LinearCode F (Fin n)` with `α ≠ 0` and `annihilatorDual α C₂ ≤ C₁`, and
let `A = annihilatorGramMatrix n α`. Then `Q = cssCode α₀ β₀ C₁ (C₂.map (mulGramEquiv n hα))` is a
quantum error-correcting code on `n` qudits of dimension `|F|^{dim C₁ + dim C₂ - n}`, with logical
set `(C₁ \ C₂^∘) ∪ (C₂ A \ C₁^∘ A)` and exact minimum distance `cssDist C₁ (C₂ A)` whenever
`n < dim C₁ + dim C₂`. -/
theorem annihilator_css_construction {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {n : ℕ}
    {α₀ β₀ : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α₀ β₀)
    {α : F} (hα : α ≠ 0) {C₁ C₂ : LinearCode F (Fin n)} (hdual : annihilatorDual α C₂ ≤ C₁) :
    let C₂A : LinearCode F (Fin n) := C₂.map (mulGramEquiv n hα).toLinearMap
    let C₁dualA : LinearCode F (Fin n) :=
      (annihilatorDual α C₁).map (mulGramEquiv n hα).toLinearMap
    let Q : Submodule ℂ (QuditSpace p I n) := cssCode α₀ β₀ C₁ C₂A
    Module.finrank ℂ Q = Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - n) ∧
      cssLogicalSet C₁ C₂A =
        (((C₁ : Set (Fin n → F)) \ (annihilatorDual α C₂ : Set (Fin n → F))) ∪
          ((C₂A : Set (Fin n → F)) \ (C₁dualA : Set (Fin n → F)))) ∧
      (n < Module.finrank F C₁ + Module.finrank F C₂ →
        quantumMinDist α₀ β₀ Q = cssDist C₁ C₂A ∧
          HasQuantumCodeParams α₀ β₀ Q n (Module.finrank F C₁ + Module.finrank F C₂ - n)
            (cssDist C₁ C₂A)) := by
  intro C₂A C₁dualA Q
  let Aunit : (Matrix (Fin n) (Fin n) F)ˣ :=
    ⟨annihilatorGramMatrix n α, annihilatorGramMatrix n α⁻¹,
      annihilatorGramMatrix_mul_inv n hα, inv_mul_annihilatorGramMatrix n hα⟩
  have hgram_eq : ∀ D : LinearCode F (Fin n),
      D.map (mulGramEquiv n hα).toLinearMap = D.map (Matrix.vecMulLinear Aunit.1) := fun D ↦ by
    ext x; simp [mulGramEquiv, Matrix.vecMulLinear, Aunit]
  have hgd : ∀ D : LinearCode F (Fin n), gramDual Aunit.1 D = annihilatorDual α D := fun D ↦ by
    ext y; simp [mem_gramDual, mem_annihilatorDual_iff, Aunit]
  obtain ⟨hr1, hr2, hr3⟩ := gram_css_construction hαβ Aunit (annihilatorGramMatrix_transpose n α)
    (C₁ := C₁) (C₂ := C₂) (by rwa [hgd])
  dsimp only [C₂A, C₁dualA, Q]
  rw [← hgram_eq C₂] at hr1 hr2 hr3
  rw [hgd C₁, hgd C₂, ← hgram_eq (annihilatorDual α C₁)] at hr2
  exact ⟨hr1, hr2, hr3⟩

/-- **Theorem 6.13 (`\label{Ann dual containing condition}`, `main.tex` lines 625–636)**: let
`C = ⟨g⟩` be an `(AlgHom.id k F, 0, α)`-cyclic code of length `n ≥ 1` over `F` (`α ≠ 0`, `g` monic,
`h * g = X ^ n - C α`). If `RightDvd g h`, then `Q = cssCode α₀ β₀ C (C.map (mulGramEquiv n hα))`
is a quantum code of length `n`, dimension `|F|^{2 (n - deg g) - n}`, and error-detection distance
`≥ d_H(C)` (with `d_H(C) ≤ quantumMinDist α₀ β₀ Q` whenever `n < 2 * (n - deg g)`). -/
theorem annihilator_dual_containing_quantum_code {p : ℕ} [Fact p.Prime] {k F I : Type*}
    [CommSemiring k] [Field F] [Fintype F] [DecidableEq F] [Algebra k F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]
    {α₀ β₀ : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α₀ β₀)
    {α : F} (hα : α ≠ 0) {g h : OreExtension (AlgHom.id k F) 0}
    (hg_mon : g.Monic) (hfac : h * g = X ^ n - C α) (hdvd : OreExtension.RightDvd g h) :
    let code : LinearCode F (Fin n) := skewConstacyclicCodeOfGen (AlgHom.id k F) 0 (n := n) α g
    let codeA : LinearCode F (Fin n) := code.map (mulGramEquiv n hα).toLinearMap
    let Q : Submodule ℂ (QuditSpace p I n) := cssCode α₀ β₀ code codeA
    Module.finrank ℂ Q = Fintype.card F ^ (2 * (n - g.natDegree) - n) ∧
      IsQuantumCodeOfDist α₀ β₀ Q (code : Set (Fin n → F)).hammingMinDist ∧
      (n < 2 * (n - g.natDegree) →
        (code : Set (Fin n → F)).hammingMinDist ≤ quantumMinDist α₀ β₀ Q ∧
          HasQuantumCodeParams α₀ β₀ Q n (2 * (n - g.natDegree) - n)
            (quantumMinDist α₀ β₀ Q)) := by
  intro code codeA Q
  have hdual : annihilatorDual α code ≤ code :=
    (annihilatorDual_le_iff_rightDvd hα hg_mon hfac).mpr hdvd
  have hdim_code : Module.finrank F code = n - g.natDegree :=
    finrank_skewConstacyclicCodeOfGen hg_mon ⟨h, hfac.symm⟩
  obtain ⟨hdimQ, hlog, hpos⟩ := annihilator_css_construction hαβ hα hdual
  rw [← two_mul, hdim_code] at hdimQ
  have hdist : IsQuantumCodeOfDist α₀ β₀ Q (code : Set (Fin n → F)).hammingMinDist := by
    refine isQuantumCodeOfDist_cssCode_of_le hαβ fun x hx ↦ ?_
    rw [hlog] at hx
    rcases hx with ⟨hxC, hx_nd⟩ | ⟨⟨c₀, hc₀C, rfl⟩, hc₀_nd⟩
    · exact Set.hammingMinDist_le_hammingNorm code.zero_mem hxC
        (fun h0 ↦ hx_nd (h0 ▸ (annihilatorDual α code).zero_mem))
    · rw [LinearEquiv.coe_toLinearMap, hammingNorm_mulGramEquiv hα c₀]
      exact Set.hammingMinDist_le_hammingNorm code.zero_mem hc₀C fun h0 ↦ hc₀_nd <| by
        rw [h0, map_zero]; exact ((annihilatorDual α code).map _).zero_mem
  refine ⟨hdimQ, hdist, fun hnk ↦ ?_⟩
  have hnk' : n < Module.finrank F code + Module.finrank F code := by omega
  obtain ⟨hqeq, hparams⟩ := hpos hnk'
  rw [← two_mul, hdim_code] at hparams
  rw [← hqeq] at hparams
  have hK2 : 2 ≤ Module.finrank ℂ Q := by
    rw [hdimQ]
    have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
    have hpow : Fintype.card F ^ 1 ≤ Fintype.card F ^ (2 * (n - g.natDegree) - n) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at hpow
    exact hq2.trans hpow
  exact ⟨(le_quantumMinDist_iff hαβ hK2 _).mpr hdist, hparams⟩

end Papers.arxiv_2501_01708
