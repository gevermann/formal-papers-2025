module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Quantum binary field
   multiplication with subquadratic Toffoli gate count and low space-time cost",
   arXiv:2501.16136, https://arxiv.org/abs/2501.16136. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot

import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binary Field Multiplication, Reduction Matrix, and Karatsuba Phase Identities

This module formalizes Section 2.3 (binary field multiplication via the Mastrovito matrices `L`,
`U`, and reduction matrix `Q`, including the `GF(2^7)` example), Section 3.1 (the third-order
multilinear phase polynomials `g` and `h`, Theorem 1 `thm:gf_mult`, the base case `eq:gf_base_case`,
and Theorem 2 `thm:gf_mult_odd`), and Appendices A and B of `arXiv:2501.16136`.

It also proves a concrete counterexample (`gf4_no_inv_extension_matches_phase`) showing that for
`P(x) = x^4 + x + 1` no invertible `4 × 4` extension `Q̃` of the `4 × 3` reduction matrix `Q`
satisfies `g(a, b, c) + h(a, b, Q̃⁻¹ c) = c · (d + Q e)` (addressing the `c' = Q⁻¹ c` typo in
`main.tex:372, 436`), together with the sharp repair `c' = Qᵀ c`
(`polyG_add_polyH_transpose_eq_dotProduct_mul`).

## Main definitions

* `Papers.arxiv_2501_16136.vecToPoly`, `Papers.arxiv_2501_16136.polyToVec`: correspondence
  between binary vectors `Fin n → ZMod 2` and polynomials of degree `< n` over `ZMod 2`.
* `Papers.arxiv_2501_16136.vecMulMod`: binary polynomial multiplication modulo `P`, corresponding
  to multiplication in `AdjoinRoot P` (isomorphic to `GaloisField 2 n` when `Irreducible P`).
* `Papers.arxiv_2501_16136.lowerMat`, `Papers.arxiv_2501_16136.upperMat`,
  `Papers.arxiv_2501_16136.vecD`, `Papers.arxiv_2501_16136.vecE`,
  `Papers.arxiv_2501_16136.reductionMat`: Mastrovito matrices `L`, `U`, vectors `d`, `e`, and
  reduction matrix `Q` (Section 2.3).
* `Papers.arxiv_2501_16136.polyG`, `Papers.arxiv_2501_16136.polyH`: third-order multilinear
  homogeneous polynomials `g` and `h` (Equations `eq:gf_g_def` and `eq:gf_h_def`).

## Main results

* `Papers.arxiv_2501_16136.vecMulMod_eq_vecD_add_reductionMat_mulVec_vecE`: Section 2.3 Eq. 12,
  `a · b mod P = L b + Q (U b)` matching multiplication in `AdjoinRoot P`.
* `Papers.arxiv_2501_16136.polyG_add_polyH_transpose_eq_dotProduct_mul`: sharp phase identity
  `g(a, b, c) + h(a, b, Qᵀ c) = c · (a · b mod P)`.
* `Papers.arxiv_2501_16136.gf4_no_inv_extension_matches_phase`: compiling counterexample to
  `c' = Q⁻¹ c` on `GF(2^4)` with `P(x) = x^4 + x + 1`.
* `Papers.arxiv_2501_16136.gf_mult_even`: Theorem 1 (`thm:gf_mult`, Eq. `eq:gf_thm`).
* `Papers.arxiv_2501_16136.polyG_split_even`, `Papers.arxiv_2501_16136.polyH_split_even`:
  Appendix A Equations `eq:gf_2` and `eq:gf_1`.
* `Papers.arxiv_2501_16136.gf_mult_one`: base case Equation `eq:gf_base_case`.
* `Papers.arxiv_2501_16136.gf_mult_succ`: Theorem 2 (`thm:gf_mult_odd`, Appendix B).
* `Papers.arxiv_2501_16136.example7_gf_mult`, `Papers.arxiv_2501_16136.reductionMat_example7`:
  Section 2.3 `GF(2^7)` worked example (`eq:gf_mult_example`).
-/

public section

namespace Papers.arxiv_2501_16136

open Polynomial Matrix Finset

/-! ### Polynomial–vector correspondence and `AdjoinRoot P` -/

/-- Encode a binary vector `a : Fin n → ZMod 2` as the polynomial `∑ i, a i * X ^ i`. -/
noncomputable def vecToPoly {n : ℕ} (a : Fin n → ZMod 2) : (ZMod 2)[X] :=
  ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

/-- Extract the first `n` coefficients of a polynomial `p : (ZMod 2)[X]` as a vector. -/
def polyToVec (n : ℕ) (p : (ZMod 2)[X]) : Fin n → ZMod 2 :=
  fun i ↦ p.coeff i

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  exact map_sum (Polynomial.lcoeff (ZMod 2) k) f s

theorem vecToPoly_coeff {n : ℕ} (a : Fin n → ZMod 2) (k : ℕ) :
    (vecToPoly a).coeff k = if h : k < n then a ⟨k, h⟩ else 0 := by
  unfold vecToPoly
  rw [coeff_finset_sum]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < n
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro i _
    have hne : k ≠ (i : ℕ) := by omega
    simp [hne]

@[simp]
theorem polyToVec_vecToPoly {n : ℕ} (a : Fin n → ZMod 2) :
    polyToVec n (vecToPoly a) = a := by
  funext i
  simp [polyToVec, vecToPoly_coeff, i.isLt]

theorem vecToPoly_degree_lt {n : ℕ} (a : Fin n → ZMod 2) :
    (vecToPoly a).degree < (n : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [vecToPoly_coeff]
  have h : ¬ k < n := by omega
  simp [h]

theorem vecToPoly_polyToVec {n : ℕ} {p : (ZMod 2)[X]} (hp : p.degree < (n : WithBot ℕ)) :
    vecToPoly (polyToVec n p) = p := by
  ext k
  rw [vecToPoly_coeff]
  by_cases hk : k < n
  · simp [polyToVec, hk]
  · simp only [hk, ↓reduceDIte]
    have hlt : p.degree < (k : WithBot ℕ) :=
      lt_of_lt_of_le hp (by exact_mod_cast Nat.le_of_not_lt hk)
    exact (coeff_eq_zero_of_degree_lt hlt).symm

@[simp]
theorem vecToPoly_zero (n : ℕ) : vecToPoly (0 : Fin n → ZMod 2) = 0 := by
  ext k
  simp [vecToPoly_coeff]

theorem vecToPoly_add {n : ℕ} (a b : Fin n → ZMod 2) :
    vecToPoly (a + b) = vecToPoly a + vecToPoly b := by
  ext k
  rw [coeff_add, vecToPoly_coeff, vecToPoly_coeff, vecToPoly_coeff]
  split_ifs <;> simp

theorem polyToVec_add (n : ℕ) (p q : (ZMod 2)[X]) :
    polyToVec n (p + q) = polyToVec n p + polyToVec n q := by
  funext i
  simp [polyToVec]

theorem vecToPoly_mul_coeff_lt {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin n) :
    (vecToPoly a * vecToPoly b).coeff i =
      ∑ j : Fin n, if h : (j : ℕ) ≤ i then a j * b ⟨(i : ℕ) - j, by omega⟩ else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦
    (vecToPoly a).coeff j * (vecToPoly b).coeff k), Nat.succ_eq_add_one]
  have hsub : Finset.range ((i : ℕ) + 1) ⊆ Finset.range n :=
    Finset.range_mono (by omega)
  have hpad : (∑ k ∈ Finset.range ((i : ℕ) + 1),
        (vecToPoly a).coeff k * (vecToPoly b).coeff ((i : ℕ) - k)) =
      ∑ k ∈ Finset.range n,
        if k ≤ (i : ℕ) then (vecToPoly a).coeff k * (vecToPoly b).coeff ((i : ℕ) - k) else 0 := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_range] at hk
      simp [show k ≤ (i : ℕ) by omega]
    · intro x _ hx2
      simp only [Finset.mem_range] at hx2
      simp [show ¬ x ≤ (i : ℕ) by omega]
  rw [hpad, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hji
  · simp [vecToPoly_coeff, j.isLt, show (i : ℕ) - (j : ℕ) < n by omega]
  · rfl

theorem vecToPoly_mul_coeff_ge {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin (n - 1)) :
    (vecToPoly a * vecToPoly b).coeff (n + i) =
      ∑ j : Fin n, if h : (i : ℕ) + 1 ≤ j then a j * b ⟨n + i - j, by omega⟩ else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦
    (vecToPoly a).coeff j * (vecToPoly b).coeff k), Nat.succ_eq_add_one]
  have hsub : Finset.range n ⊆ Finset.range (n + (i : ℕ) + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vecToPoly_coeff, vecToPoly_coeff]
    simp only [j.isLt, ↓reduceDIte]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · simp
  · intro x _ hx2
    simp only [Finset.mem_range] at hx2
    simp [vecToPoly_coeff, hx2]

theorem vecToPoly_mul_coeff_eq_zero {n : ℕ} (a b : Fin n → ZMod 2) {k : ℕ}
    (hk : 2 * n - 1 ≤ k) : (vecToPoly a * vecToPoly b).coeff k = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨j, l⟩ hjl
  rw [Finset.mem_antidiagonal] at hjl
  by_cases hj : j < n
  · have hl : ¬ l < n := by omega
    simp [vecToPoly_coeff, hl]
  · simp [vecToPoly_coeff, hj]

/-- Binary polynomial multiplication modulo `P : (ZMod 2)[X]`, returning the coefficient vector of
`(vecToPoly a * vecToPoly b) %ₘ P`. -/
noncomputable def vecMulMod (n : ℕ) (P : (ZMod 2)[X]) (a b : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  polyToVec n ((vecToPoly a * vecToPoly b) %ₘ P)

/-- Embed a coefficient vector `Fin n → ZMod 2` into the quotient ring `AdjoinRoot P`. -/
noncomputable def vecToAdjoinRoot {n : ℕ} (P : (ZMod 2)[X]) (a : Fin n → ZMod 2) : AdjoinRoot P :=
  AdjoinRoot.mk P (vecToPoly a)

/-- `vecMulMod` faithfully implements multiplication in `AdjoinRoot P` for any monic polynomial `P`
of degree `n`. -/
theorem vecToAdjoinRoot_vecMulMod {n : ℕ} {P : (ZMod 2)[X]} (hPm : P.Monic) (hPd : P.natDegree = n)
    (a b : Fin n → ZMod 2) :
    vecToAdjoinRoot P (vecMulMod n P a b) = vecToAdjoinRoot P a * vecToAdjoinRoot P b := by
  unfold vecToAdjoinRoot vecMulMod
  have hdeg : ((vecToPoly a * vecToPoly b) %ₘ P).degree < (n : WithBot ℕ) := by
    by_cases hn : n = 0
    · subst hn
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm hPd
      have h0 : vecToPoly a = 0 := by ext k; simp [vecToPoly_coeff]
      simp [h0, hP1]
    · have hlt := Polynomial.degree_modByMonic_lt (vecToPoly a * vecToPoly b) hPm
      rwa [degree_eq_natDegree hPm.ne_zero, hPd] at hlt
  rw [vecToPoly_polyToVec hdeg]
  have hdiv := Polynomial.modByMonic_add_div (vecToPoly a * vecToPoly b) P
  have hmk : AdjoinRoot.mk P ((vecToPoly a * vecToPoly b) %ₘ P +
      P * ((vecToPoly a * vecToPoly b) /ₘ P)) =
      AdjoinRoot.mk P (vecToPoly a * vecToPoly b) := congr_arg (AdjoinRoot.mk P) hdiv
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
  rw [hmk, map_mul]

/-- When `P : (ZMod 2)[X]` is irreducible of degree `n`, `AdjoinRoot P` is isomorphic as a
`ZMod 2`-algebra to Mathlib's canonical `GaloisField 2 n` (i.e. `GF(2^n)`). -/
noncomputable def adjoinRootEquivGaloisField {n : ℕ} {P : (ZMod 2)[X]} [Fact (Irreducible P)]
    (hPd : P.natDegree = n) : AdjoinRoot P ≃ₐ[ZMod 2] GaloisField 2 n := by
  have hcard : Nat.card (AdjoinRoot P) = 2 ^ n := by
    have hPne : P ≠ 0 := Fact.out (p := Irreducible P) |>.ne_zero
    let pb := AdjoinRoot.powerBasis hPne
    have hfin : Module.finrank (ZMod 2) (AdjoinRoot P) = n := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hPd]
    have hfinType : Finite (AdjoinRoot P) := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
    have hcard_eq : Nat.card (AdjoinRoot P) =
        Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) (AdjoinRoot P) := by
      simpa using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot P)
    rw [hcard_eq, hfin]
    simp
  exact GaloisField.algEquivGaloisField 2 n hcard

/-! ### Section 2.3: Mastrovito matrices `L`, `U`, vectors `d`, `e`, and reduction matrix `Q` -/

/-- Lower-triangular Toeplitz matrix `L` associated with `a : Fin n → ZMod 2` (Section 2.3 Eq. 14).
Entry `(i, j)` equals `a_{i - j}` for `j ≤ i` and `0` otherwise. -/
def lowerMat {n : ℕ} (a : Fin n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if h : (j : ℕ) ≤ i then a ⟨(i : ℕ) - j, by omega⟩ else 0

/-- Upper-triangular Toeplitz matrix `U` of size `(n - 1) × n` associated with `a : Fin n → ZMod 2`
(Section 2.3 Eq. 14). Entry `(i, j)` equals `a_{n + i - j}` for `i + 1 ≤ j` and `0` otherwise. -/
def upperMat {n : ℕ} (a : Fin n → ZMod 2) : Matrix (Fin (n - 1)) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if h : (i : ℕ) + 1 ≤ j then a ⟨n + (i : ℕ) - j, by omega⟩ else 0

/-- Lower-degree product vector `d = L b` (Section 2.3 Eq. 13). -/
def vecD {n : ℕ} (a b : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  lowerMat a *ᵥ b

/-- Upper-degree product vector `e = U b` (Section 2.3 Eq. 13). -/
def vecE {n : ℕ} (a b : Fin n → ZMod 2) : Fin (n - 1) → ZMod 2 :=
  upperMat a *ᵥ b

/-- Reduction matrix `Q` of size `n × (n - 1)` associated with `P : (ZMod 2)[X]` (Section 2.3
Eq. 15): column `j` holds the coefficients of `X^(n + j) %ₘ P`. -/
noncomputable def reductionMat (n : ℕ) (P : (ZMod 2)[X]) :
    Matrix (Fin n) (Fin (n - 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ (X ^ (n + (j : ℕ)) %ₘ P).coeff i

theorem vecD_apply {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin n) :
    vecD a b i = (vecToPoly a * vecToPoly b).coeff i := by
  rw [vecToPoly_mul_coeff_lt]
  unfold vecD lowerMat
  rw [mulVec, dotProduct]
  have hsum : (∑ j : Fin n, (if h : (j : ℕ) ≤ i then a ⟨(i : ℕ) - j, by omega⟩ else 0) * b j) =
      ∑ j : Fin n, if h : (j : ℕ) ≤ i then a j * b ⟨(i : ℕ) - j, by omega⟩ else 0 := by
    let σ : Fin n ≃ Fin n :=
      { toFun := fun j ↦ if h : (j : ℕ) ≤ i then ⟨(i : ℕ) - j, by omega⟩ else j
        invFun := fun j ↦ if h : (j : ℕ) ≤ i then ⟨(i : ℕ) - j, by omega⟩ else j
        left_inv := fun j ↦ by
          by_cases hj : (j : ℕ) ≤ i
          · simp only [hj, ↓reduceDIte]
            have h2 : (i : ℕ) - (j : ℕ) ≤ (i : ℕ) := Nat.sub_le _ _
            simp only [h2, ↓reduceDIte]
            apply Fin.ext; dsimp; omega
          · simp [hj]
        right_inv := fun j ↦ by
          by_cases hj : (j : ℕ) ≤ i
          · simp only [hj, ↓reduceDIte]
            have h2 : (i : ℕ) - (j : ℕ) ≤ (i : ℕ) := Nat.sub_le _ _
            simp only [h2, ↓reduceDIte]
            apply Fin.ext; dsimp; omega
          · simp [hj] }
    refine Fintype.sum_equiv σ _ _ fun j ↦ ?_
    by_cases hj : (j : ℕ) ≤ i
    · have h2 : (i : ℕ) - (j : ℕ) ≤ (i : ℕ) := Nat.sub_le _ _
      simp only [σ, Equiv.coe_fn_mk, hj, ↓reduceDIte, h2]
      have heq : (i : ℕ) - ((i : ℕ) - (j : ℕ)) = (j : ℕ) := by omega
      have hfin : (⟨(i : ℕ) - ((i : ℕ) - (j : ℕ)), by omega⟩ : Fin n) = j := Fin.ext heq
      rw [hfin]
    · simp only [σ, Equiv.coe_fn_mk, hj, ↓reduceDIte, zero_mul]
  simpa [Matrix.of_apply] using hsum

theorem vecE_apply {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin (n - 1)) :
    vecE a b i = (vecToPoly a * vecToPoly b).coeff (n + i) := by
  rw [vecToPoly_mul_coeff_ge]
  unfold vecE upperMat
  rw [mulVec, dotProduct]
  have hsum : (∑ j : Fin n,
        (if h : (i : ℕ) + 1 ≤ j then a ⟨n + (i : ℕ) - j, by omega⟩ else 0) * b j) =
      ∑ j : Fin n, if h : (i : ℕ) + 1 ≤ j then a j * b ⟨n + (i : ℕ) - j, by omega⟩ else 0 := by
    let σ : Fin n ≃ Fin n :=
      { toFun := fun j ↦ if h : (i : ℕ) + 1 ≤ j then ⟨n + (i : ℕ) - j, by omega⟩ else j
        invFun := fun j ↦ if h : (i : ℕ) + 1 ≤ j then ⟨n + (i : ℕ) - j, by omega⟩ else j
        left_inv := fun j ↦ by
          by_cases hj : (i : ℕ) + 1 ≤ j
          · simp only [hj, ↓reduceDIte]
            have h2 : (i : ℕ) + 1 ≤ n + (i : ℕ) - j := by omega
            simp only [h2, ↓reduceDIte]
            apply Fin.ext; dsimp; omega
          · simp [hj]
        right_inv := fun j ↦ by
          by_cases hj : (i : ℕ) + 1 ≤ j
          · simp only [hj, ↓reduceDIte]
            have h2 : (i : ℕ) + 1 ≤ n + (i : ℕ) - j := by omega
            simp only [h2, ↓reduceDIte]
            apply Fin.ext; dsimp; omega
          · simp [hj] }
    refine Fintype.sum_equiv σ _ _ fun j ↦ ?_
    by_cases hj : (i : ℕ) + 1 ≤ j
    · have h2 : (i : ℕ) + 1 ≤ n + (i : ℕ) - j := by omega
      simp only [σ, Equiv.coe_fn_mk, hj, ↓reduceDIte, h2]
      have heq : n + (i : ℕ) - (n + (i : ℕ) - (j : ℕ)) = (j : ℕ) := by omega
      have hfin : (⟨n + (i : ℕ) - (n + (i : ℕ) - (j : ℕ)), by omega⟩ : Fin n) = j := Fin.ext heq
      rw [hfin]
    · simp only [σ, Equiv.coe_fn_mk, hj, ↓reduceDIte, zero_mul]
  simpa [Matrix.of_apply] using hsum

/-- Section 2.3 Eq. 15 (`main.tex:249`): the reduction matrix satisfies
`X^(n + j) ≡ ∑ i, Q i j * X^i (mod P)`, i.e. `x^↑ ≡ Qᵀ x^↓ (mod P)`. -/
theorem reductionMat_spec {n : ℕ} {P : (ZMod 2)[X]} (hPm : P.Monic) (hPd : P.natDegree = n)
    (j : Fin (n - 1)) :
    vecToPoly (fun i : Fin n ↦ reductionMat n P i j) = X ^ (n + (j : ℕ)) %ₘ P := by
  have hdeg : (X ^ (n + (j : ℕ)) %ₘ P).degree < (n : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt (X ^ (n + (j : ℕ))) hPm
    rwa [degree_eq_natDegree hPm.ne_zero, hPd] at hlt
  exact vecToPoly_polyToVec hdeg

/-- Section 2.3 Eq. 16 (`main.tex:254-256`): the first column of `Q` holds the lower `n`
coefficients `p_0, ..., p_{n-1}` of `P(x) = x^n + ∑_{i<n} p_i x^i`. -/
theorem reductionMat_col_zero {n : ℕ} {P : (ZMod 2)[X]} (hPm : P.Monic) (hPd : P.natDegree = n)
    (hn : 2 ≤ n) (i : Fin n) :
    reductionMat n P i ⟨0, by omega⟩ = P.coeff i := by
  have hPeq : X ^ n = (X ^ n + P) + P := by
    have h2 : P + P = 0 := CharTwo.add_self_eq_zero P
    rw [add_assoc, h2, add_zero]
  have hdeg : (X ^ n + P).degree < P.degree := by
    rw [degree_eq_natDegree hPm.ne_zero, hPd, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_add, coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn
      simp only [↓reduceIte, ← hPd, hPm.coeff_natDegree]
      decide
    · have hgt : P.natDegree < k := by omega
      simp [hkn, coeff_eq_zero_of_natDegree_lt hgt]
  have hmod : X ^ n %ₘ P = X ^ n + P := by
    conv_lhs => rw [hPeq]
    have hself : P %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr dvd_rfl
    rw [Polynomial.add_modByMonic, hself, add_zero,
      (Polynomial.modByMonic_eq_self_iff hPm).mpr hdeg]
  simp only [reductionMat, Matrix.of_apply, add_zero, hmod, coeff_add, coeff_X_pow]
  have hne : (i : ℕ) ≠ n := Nat.ne_of_lt i.isLt
  simp [hne]

/-- Section 2.3 Eq. 12 (`main.tex:216-225`): binary field multiplication modulo any monic
degree-`n` polynomial `P` equals `d + Q e = L b + Q (U b)`. -/
theorem vecMulMod_eq_vecD_add_reductionMat_mulVec_vecE {n : ℕ} {P : (ZMod 2)[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (a b : Fin n → ZMod 2) :
    vecMulMod n P a b = vecD a b + reductionMat n P *ᵥ vecE a b := by
  have hsplit : vecToPoly a * vecToPoly b =
      vecToPoly (vecD a b) + ∑ j : Fin (n - 1), C (vecE a b j) * X ^ (n + (j : ℕ)) := by
    ext k
    rw [coeff_add, vecToPoly_coeff, coeff_finset_sum]
    simp only [coeff_C_mul_X_pow]
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceDIte]
      have h0 : ∑ j : Fin (n - 1), (if k = n + (j : ℕ) then vecE a b j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hne : k ≠ n + (j : ℕ) := by omega
        simp [hne]
      rw [h0, add_zero, vecD_apply]
    · simp only [hkn, ↓reduceDIte, zero_add]
      by_cases hk2 : k < 2 * n - 1
      · have hjlt : k - n < n - 1 := by omega
        rw [Finset.sum_eq_single ⟨k - n, hjlt⟩]
        · have heq : k = n + (k - n) := by omega
          rw [ite_eq_left_iff.mpr (fun h' ↦ absurd heq h'), vecE_apply]
          exact congr_arg (vecToPoly a * vecToPoly b).coeff heq
        · intro j _ hjne
          have hne : k ≠ n + (j : ℕ) := by
            intro h
            apply hjne
            apply Fin.ext
            dsimp
            omega
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [vecToPoly_mul_coeff_eq_zero a b (by omega)]
        symm
        apply Finset.sum_eq_zero
        intro j _
        have hne : k ≠ n + (j : ℕ) := by omega
        simp [hne]
  have hmod_vecD : vecToPoly (vecD a b) %ₘ P = vecToPoly (vecD a b) := by
    rw [Polynomial.modByMonic_eq_self_iff hPm, degree_eq_natDegree hPm.ne_zero, hPd]
    exact vecToPoly_degree_lt (vecD a b)
  have hmod_sum : (∑ j : Fin (n - 1), C (vecE a b j) * X ^ (n + (j : ℕ))) %ₘ P =
      ∑ j : Fin (n - 1), C (vecE a b j) * (X ^ (n + (j : ℕ)) %ₘ P) := by
    have hlin : ∀ s : Finset (Fin (n - 1)),
        (∑ j ∈ s, C (vecE a b j) * X ^ (n + (j : ℕ))) %ₘ P =
          ∑ j ∈ s, C (vecE a b j) * (X ^ (n + (j : ℕ)) %ₘ P) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, Polynomial.add_modByMonic, ih]
        congr 1
        have hdeg : (C (vecE a b j) * (X ^ (n + (j : ℕ)) %ₘ P)).degree < P.degree := by
          by_cases hc : vecE a b j = 0
          · rw [hc, map_zero, zero_mul, degree_zero]
            exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hPm.ne_zero)
          · rw [degree_mul, degree_C hc, zero_add]
            exact Polynomial.degree_modByMonic_lt _ hPm
        have hdiv := Polynomial.modByMonic_add_div (X ^ (n + (j : ℕ))) P
        have hmul : C (vecE a b j) * X ^ (n + (j : ℕ)) =
            C (vecE a b j) * (X ^ (n + (j : ℕ)) %ₘ P) +
              P * (C (vecE a b j) * (X ^ (n + (j : ℕ)) /ₘ P)) := by
          calc
            C (vecE a b j) * X ^ (n + (j : ℕ))
              = C (vecE a b j) * ((X ^ (n + (j : ℕ)) %ₘ P) + P * (X ^ (n + (j : ℕ)) /ₘ P)) := by
                rw [hdiv]
            _ = _ := by ring
        have hpmul : (P * (C (vecE a b j) * (X ^ (n + (j : ℕ)) /ₘ P))) %ₘ P = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr (dvd_mul_right P _)
        rw [hmul, Polynomial.add_modByMonic, hpmul, add_zero,
          (Polynomial.modByMonic_eq_self_iff hPm).mpr hdeg]
    exact hlin Finset.univ
  funext i
  simp only [vecMulMod, polyToVec, Pi.add_apply, mulVec, dotProduct, reductionMat, Matrix.of_apply]
  rw [hsplit, Polynomial.add_modByMonic, hmod_vecD, hmod_sum, coeff_add, vecToPoly_coeff,
    coeff_finset_sum]
  simp only [i.isLt, ↓reduceDIte]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul, mul_comm]

/-! ### Section 3.1: Cubic phase polynomials `g`, `h` and the `Qᵀ` vs `Q⁻¹` identity -/

/-- Third-order multilinear homogeneous polynomial `g(a, b, c)` (Section 3.1 Eq. `eq:gf_g_def`,
`main.tex:374`). -/
def polyG {n : ℕ} (a b c : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, if h : (j : ℕ) ≤ i then a j * b ⟨(i : ℕ) - j, by omega⟩ * c i else 0

/-- Third-order multilinear homogeneous polynomial `h(a, b, c')` (Section 3.1 Eq. `eq:gf_h_def`,
`main.tex:375`). -/
def polyH {n : ℕ} (a b c' : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin (n - 1), ∑ j : Fin n,
    if h : (i : ℕ) + 1 ≤ j then
      a j * b ⟨n + (i : ℕ) - j, by omega⟩ * c' ⟨(i : ℕ), by omega⟩
    else 0

/-- Pad an `(n - 1)`-vector `v` with a trailing `0` at index `n - 1` to obtain a length-`n`
vector. -/
def padTail {n : ℕ} (v : Fin (n - 1) → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) < n - 1 then v ⟨i, h⟩ else 0

/-- The `n × n` matrix whose first `n - 1` rows form `Qᵀ` and whose last row (when `n ≥ 1`) is
zero, mapping `c ↦ c' = (Qᵀ c, 0)`. -/
noncomputable def reductionTransposeMat (n : ℕ) (P : (ZMod 2)[X]) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if h : (i : ℕ) < n - 1 then reductionMat n P j ⟨i, h⟩ else 0

/-- Compute `c' = (Qᵀ c, 0)` from `c : Fin n → ZMod 2`. -/
noncomputable def reductionTransposeVec (n : ℕ) (P : (ZMod 2)[X]) (c : Fin n → ZMod 2) :
    Fin n → ZMod 2 :=
  reductionTransposeMat n P *ᵥ c

theorem reductionTransposeVec_eq_mulVec (n : ℕ) (P : (ZMod 2)[X]) (c : Fin n → ZMod 2) :
    reductionTransposeVec n P c = reductionTransposeMat n P *ᵥ c := by rfl

theorem reductionTransposeMat_apply_lt {n : ℕ} (P : (ZMod 2)[X]) (i j : Fin n)
    (h : (i : ℕ) < n - 1) :
    reductionTransposeMat n P i j = reductionMat n P j ⟨i, h⟩ := by
  simp [reductionTransposeMat, h]

theorem reductionTransposeMat_apply_ge {n : ℕ} (P : (ZMod 2)[X]) (i j : Fin n)
    (h : ¬ (i : ℕ) < n - 1) :
    reductionTransposeMat n P i j = 0 := by
  simp [reductionTransposeMat, h]

theorem polyG_eq_sum_coeff {n : ℕ} (a b c : Fin n → ZMod 2) :
    polyG a b c = ∑ i : Fin n, (vecToPoly a * vecToPoly b).coeff i * c i := by
  unfold polyG
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecToPoly_mul_coeff_lt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

theorem polyH_eq_sum_coeff {n : ℕ} (a b c' : Fin n → ZMod 2) :
    polyH a b c' =
      ∑ i : Fin (n - 1), (vecToPoly a * vecToPoly b).coeff (n + i) * c' ⟨i, by omega⟩ := by
  unfold polyH
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecToPoly_mul_coeff_ge, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

theorem polyG_eq_dotProduct_vecD {n : ℕ} (a b c : Fin n → ZMod 2) :
    polyG a b c = dotProduct c (vecD a b) := by
  rw [polyG_eq_sum_coeff, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecD_apply, mul_comm]

theorem polyH_reductionTransposeVec_eq_dotProduct {n : ℕ} (P : (ZMod 2)[X])
    (a b c : Fin n → ZMod 2) :
    polyH a b (reductionTransposeVec n P c) = dotProduct c (reductionMat n P *ᵥ vecE a b) := by
  rw [polyH_eq_sum_coeff, dotProduct]
  simp_rw [reductionTransposeVec, reductionTransposeMat, mulVec, dotProduct, vecE_apply,
    Matrix.of_apply]
  have h1 : ∀ i : Fin (n - 1),
      (vecToPoly a * vecToPoly b).coeff (n + i) *
        ∑ j : Fin n, (if h : (i : ℕ) < n - 1 then reductionMat n P j ⟨i, h⟩ else 0) * c j =
      ∑ j : Fin n, c j * (reductionMat n P j i * (vecToPoly a * vecToPoly b).coeff (n + i)) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : (i : ℕ) < n - 1 := i.isLt
    simp only [hi, ↓reduceDIte, Fin.eta]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]

/-- Sharp repair of Section 3.1 Eq. `eq:gf_g_plus_h` (`main.tex:370-376`): with `c' = (Qᵀ c, 0)`,
`g(a, b, c) + h(a, b, c')` equals `c · (a · b mod P)` for every monic degree-`n` polynomial `P`. -/
theorem polyG_add_polyH_transpose_eq_dotProduct_mul {n : ℕ} {P : (ZMod 2)[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (a b c : Fin n → ZMod 2) :
    polyG a b c + polyH a b (reductionTransposeVec n P c) =
      dotProduct c (vecMulMod n P a b) := by
  rw [vecMulMod_eq_vecD_add_reductionMat_mulVec_vecE hPm hPd, dotProduct_add,
    polyG_eq_dotProduct_vecD, polyH_reductionTransposeVec_eq_dotProduct]

/-! ### Counterexample to `c' = Q⁻¹ c` on `GF(2^4)` with `P(x) = x^4 + x + 1` -/

/-- Primitive irreducible polynomial `P(x) = x^4 + x + 1` for `GF(2^4)` (Appendix C Fig. 4). -/
noncomputable def gf4Poly : (ZMod 2)[X] := X ^ 4 + X + 1

theorem gf4Poly_monic : gf4Poly.Monic := by
  unfold gf4Poly
  have h1 : (X + 1 : (ZMod 2)[X]).degree < (X ^ 4 : (ZMod 2)[X]).degree := by
    compute_degree!
  rw [add_assoc]
  exact (monic_X_pow 4).add_of_left h1

theorem gf4Poly_natDegree : gf4Poly.natDegree = 4 := by
  unfold gf4Poly
  compute_degree!

theorem irreducible_gf4Poly : Irreducible gf4Poly := by
  have hcode : Cslib.polyOfCode 19 = gf4Poly := by
    unfold gf4Poly
    rw [show (19 : ℕ) = 2 * 9 + 1 by rfl, Cslib.polyOfCode_two_mul_add_one,
      show (9 : ℕ) = 2 * 4 + 1 by rfl, Cslib.polyOfCode_two_mul_add_one,
      show (4 : ℕ) = 2 * 2 by rfl, Cslib.polyOfCode_two_mul,
      Cslib.polyOfCode_two]
    ring
  rw [← hcode, ← Cslib.isIrreducibleCode_iff]
  decide

/-- Compiling counterexample to `c' = Q⁻¹ c` (`main.tex:372, 436`): for the irreducible primitive
polynomial `P(x) = x^4 + x + 1` over `GF(2)` (Appendix C Figure 4), the reduction matrix `Q` is
`4 × 3`, and for *every* invertible `4 × 4` extension `Q̃` of `Q` (with inverse `Q̃⁻¹`), the
formula `g(a, b, c) + h(a, b, Q̃⁻¹ c) = c · (a · b mod P)` fails. -/
theorem gf4_no_inv_extension_matches_phase
    (Qtilde : (Matrix (Fin 4) (Fin 4) (ZMod 2))ˣ)
    (hext : ∀ (i : Fin 4) (j : Fin 3),
      (Qtilde : Matrix (Fin 4) (Fin 4) (ZMod 2)) i ⟨j, by omega⟩ =
        reductionMat 4 gf4Poly i j) :
    ¬ ∀ a b c : Fin 4 → ZMod 2,
      polyG a b c + polyH a b ((↑Qtilde⁻¹ : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ c) =
        dotProduct c (vecMulMod 4 gf4Poly a b) := by
  intro hall
  let e0 : Fin 4 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 4 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
  let e3 : Fin 4 → ZMod 2 := fun i ↦ if i = 3 then 1 else 0
  let c : Fin 4 → ZMod 2 := (Qtilde : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ e0
  have hQinv_c : (↑Qtilde⁻¹ : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ c = e0 := by
    simp only [c, mulVec_mulVec]
    have hmul : (↑Qtilde⁻¹ : Matrix (Fin 4) (Fin 4) (ZMod 2)) *
        (Qtilde : Matrix (Fin 4) (Fin 4) (ZMod 2)) = 1 := by
      exact_mod_cast Qtilde.inv_mul
    rw [hmul, one_mulVec]
  have hc_col : c = fun i ↦ reductionMat 4 gf4Poly i 0 := by
    funext i
    simp only [c, mulVec, dotProduct, e0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact hext i 0
  have hcol0 : ∀ i : Fin 4, reductionMat 4 gf4Poly i 0 = if i = 0 ∨ i = 1 then 1 else 0 := by
    intro i
    have h0 := reductionMat_col_zero gf4Poly_monic gf4Poly_natDegree (by omega) i
    change reductionMat 4 gf4Poly i 0 = gf4Poly.coeff i at h0
    rw [h0]
    unfold gf4Poly
    fin_cases i <;> simp [coeff_X_pow, coeff_X, Polynomial.coeff_one]
  have hprod : vecToPoly e3 * vecToPoly e1 = X ^ 4 := by
    have h3 : vecToPoly e3 = X ^ 3 := by
      ext k; rw [vecToPoly_coeff, coeff_X_pow]
      by_cases hk : k < 4
      · simp only [hk, ↓reduceDIte, e3, Fin.ext_iff]
        split_ifs with h1 h2
        · rfl
        · exfalso; dsimp at h1; omega
        · exfalso; dsimp at h1; omega
        · rfl
      · simp only [hk, ↓reduceDIte]
        have hne : k ≠ 3 := by omega
        simp [hne]
    have h1 : vecToPoly e1 = X := by
      ext k; rw [vecToPoly_coeff, coeff_X]
      by_cases hk : k < 4
      · simp only [hk, ↓reduceDIte, e1, Fin.ext_iff]
        split_ifs with h1 h2
        · rfl
        · exfalso; dsimp at h1; omega
        · exfalso; dsimp at h1; omega
        · rfl
      · simp only [hk, ↓reduceDIte]
        have hne : 1 ≠ k := by omega
        simp [hne]
    rw [h3, h1]; ring
  have hspec := hall e3 e1 c
  rw [hQinv_c] at hspec
  have hg : polyG e3 e1 c = 0 := by
    rw [polyG_eq_sum_coeff, hprod]
    apply Finset.sum_eq_zero
    intro i _
    have hne : (i : ℕ) ≠ 4 := Nat.ne_of_lt i.isLt
    simp [coeff_X_pow, hne]
  have hh : polyH e3 e1 e0 = 1 := by
    rw [polyH_eq_sum_coeff, hprod]
    rw [Finset.sum_eq_single (0 : Fin 3)]
    · simp [e0, coeff_X_pow]
    · intro i _ hi
      have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      have hne4 : (⟨(i : ℕ), by omega⟩ : Fin 4) ≠ 0 := fun h ↦ hne (congr_arg Fin.val h)
      simp [e0, hne4]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hmul : vecMulMod 4 gf4Poly e3 e1 = c := by
    funext i
    rw [hc_col]
    simp only [vecMulMod, polyToVec, reductionMat, Matrix.of_apply, hprod, Fin.val_zero, add_zero]
  have hdot : dotProduct c (vecMulMod 4 gf4Poly e3 e1) = 0 := by
    rw [hmul, hc_col, dotProduct]
    simp_rw [hcol0]
    decide
  rw [hg, hh, zero_add, hdot] at hspec
  exact absurd hspec (by decide)

/-! ### Theorem 1 (`thm:gf_mult`), Appendix A, Base Case, and Theorem 2 (`thm:gf_mult_odd`) -/

/-- Left half `(v_0, ..., v_{m-1})` of a vector of even length `2 * m`. -/
def leftHalf {m : ℕ} (v : Fin (2 * m) → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ v ⟨i, by omega⟩

/-- Right half `(v_m, ..., v_{2m-1})` of a vector of even length `2 * m`. -/
def rightHalf {m : ℕ} (v : Fin (2 * m) → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ v ⟨m + i, by omega⟩

theorem leftHalf_apply {m : ℕ} (v : Fin (2 * m) → ZMod 2) (i : Fin m) :
    leftHalf v i = v ⟨i, by omega⟩ := by rfl

theorem rightHalf_apply {m : ℕ} (v : Fin (2 * m) → ZMod 2) (i : Fin m) :
    rightHalf v i = v ⟨m + i, by omega⟩ := by rfl

/-- Linear functional pairing a polynomial `P` of degree `< 2n - 1` with `(c, c')`. -/
private def evalLinear {n : ℕ} (c c' : Fin n → ZMod 2) (P : (ZMod 2)[X]) : ZMod 2 :=
  (∑ i : Fin n, P.coeff i * c i) +
    ∑ i : Fin (n - 1), P.coeff (n + i) * c' ⟨i, by omega⟩

private theorem evalLinear_vecMul {n : ℕ} (a b c c' : Fin n → ZMod 2) :
    evalLinear c c' (vecToPoly a * vecToPoly b) = polyG a b c + polyH a b c' := by
  rw [evalLinear, polyG_eq_sum_coeff, polyH_eq_sum_coeff]

private theorem evalLinear_add_poly {n : ℕ} (c c' : Fin n → ZMod 2) (P Q : (ZMod 2)[X]) :
    evalLinear c c' (P + Q) = evalLinear c c' P + evalLinear c c' Q := by
  simp only [evalLinear, coeff_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem evalLinear_add_vec {n : ℕ} (c₁ c₂ c₁' c₂' : Fin n → ZMod 2) (P : (ZMod 2)[X]) :
    evalLinear (c₁ + c₂) (c₁' + c₂') P = evalLinear c₁ c₁' P + evalLinear c₂ c₂' P := by
  simp only [evalLinear, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem vecToPoly_split {m : ℕ} (a : Fin (2 * m) → ZMod 2) :
    vecToPoly a = vecToPoly (leftHalf a) + X ^ m * vecToPoly (rightHalf a) := by
  ext k
  rw [coeff_add, coeff_X_pow_mul', vecToPoly_coeff, vecToPoly_coeff, vecToPoly_coeff]
  by_cases h1 : k < m
  · have h2 : k < 2 * m := by omega
    have h3 : ¬ m ≤ k := by omega
    simp [h1, h2, h3, leftHalf]
  · by_cases h2 : k < 2 * m
    · have h3 : m ≤ k := by omega
      have h4 : k - m < m := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, zero_add, rightHalf]
      congr 1; apply Fin.ext; dsimp; omega
    · have h3 : ¬ k - m < m := by omega
      split_ifs <;> simp_all

private theorem evalLinear_even_unshifted {m : ℕ} (c c' : Fin (2 * m) → ZMod 2)
    {P : (ZMod 2)[X]} (hP : ∀ k, 2 * m - 1 ≤ k → P.coeff k = 0) :
    evalLinear c c' P = evalLinear (leftHalf c) (rightHalf c) P := by
  cases m with
  | zero =>
    simp [evalLinear]
  | succ m =>
    unfold evalLinear
    have hhigh : ∑ i : Fin (2 * (m + 1) - 1),
        P.coeff (2 * (m + 1) + i) * c' ⟨i, by omega⟩ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hP _ (by omega), zero_mul]
    rw [hhigh, add_zero]
    have hrew : (∑ i : Fin (2 * (m + 1)), P.coeff i * c i) =
        ∑ k ∈ Finset.range ((m + 1) + (m + 1)),
          if h : k < 2 * (m + 1) then P.coeff k * c ⟨k, h⟩ else 0 := by
      have hr : Finset.range ((m + 1) + (m + 1)) = Finset.range (2 * (m + 1)) := by
        congr 1; omega
      rw [hr, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hrew, Finset.sum_range_add]
    have hleft : (∑ x ∈ Finset.range (m + 1),
        if h : x < 2 * (m + 1) then P.coeff x * c ⟨x, h⟩ else 0) =
        ∑ i : Fin (m + 1), P.coeff i * leftHalf c i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) < 2 * (m + 1) := by omega
      simp [hi, leftHalf]
    have hright : (∑ x ∈ Finset.range (m + 1),
        if h : (m + 1) + x < 2 * (m + 1) then P.coeff ((m + 1) + x) * c ⟨(m + 1) + x, h⟩
        else 0) =
        ∑ i : Fin (m + 1 - 1), P.coeff ((m + 1) + i) * rightHalf c ⟨i, by omega⟩ := by
      rw [Finset.sum_range_succ]
      have hlast : (if h : (m + 1) + m < 2 * (m + 1) then
          P.coeff ((m + 1) + m) * c ⟨(m + 1) + m, h⟩ else 0) = 0 := by
        split_ifs
        · rw [hP _ (by omega), zero_mul]
        · rfl
      rw [hlast, add_zero]
      have hsub : m + 1 - 1 = m := by omega
      rw [← Fin.sum_univ_eq_sum_range (n := m)]
      refine Fintype.sum_equiv (finCongr hsub.symm) _ _ fun i ↦ ?_
      have hi : (m + 1) + (i : ℕ) < 2 * (m + 1) := by omega
      simp [hi, rightHalf, finCongr]
    rw [hleft, hright]

private theorem evalLinear_even_shift_one {m : ℕ} (c c' : Fin (2 * m) → ZMod 2)
    {P : (ZMod 2)[X]} (hP : ∀ k, 2 * m - 1 ≤ k → P.coeff k = 0) :
    evalLinear c c' (X ^ m * P) = evalLinear (rightHalf c) (leftHalf c') P := by
  cases m with
  | zero =>
    simp [evalLinear]
  | succ m =>
    unfold evalLinear
    have h1 : (∑ i : Fin (2 * (m + 1)), (X ^ (m + 1) * P).coeff i * c i) =
        ∑ i : Fin (m + 1), P.coeff i * rightHalf c i := by
      have hrew : (∑ i : Fin (2 * (m + 1)), (X ^ (m + 1) * P).coeff i * c i) =
          ∑ k ∈ Finset.range ((m + 1) + (m + 1)),
            if h : k < 2 * (m + 1) then (X ^ (m + 1) * P).coeff k * c ⟨k, h⟩ else 0 := by
        have hr : Finset.range ((m + 1) + (m + 1)) = Finset.range (2 * (m + 1)) := by
          congr 1; omega
        rw [hr, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      rw [hrew, Finset.sum_range_add]
      have hz : ∑ x ∈ Finset.range (m + 1),
          (if h : x < 2 * (m + 1) then (X ^ (m + 1) * P).coeff x * c ⟨x, h⟩ else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_range] at hx
        split_ifs
        · rw [coeff_X_pow_mul']
          simp [show ¬ m + 1 ≤ x by omega]
        · rfl
      rw [hz, zero_add, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (m + 1) + (i : ℕ) < 2 * (m + 1) := by omega
      simp only [hi, ↓reduceDIte, coeff_X_pow_mul', show m + 1 ≤ m + 1 + (i : ℕ) by omega,
        ↓reduceIte, Nat.add_sub_cancel_left, rightHalf]
    have h2 : (∑ i : Fin (2 * (m + 1) - 1),
          (X ^ (m + 1) * P).coeff (2 * (m + 1) + i) * c' ⟨i, by omega⟩) =
        ∑ i : Fin (m + 1 - 1), P.coeff ((m + 1) + i) * leftHalf c' ⟨i, by omega⟩ := by
      have hrew : (∑ i : Fin (2 * (m + 1) - 1),
            (X ^ (m + 1) * P).coeff (2 * (m + 1) + i) * c' ⟨i, by omega⟩) =
          ∑ k ∈ Finset.range (2 * (m + 1) - 1),
            if h : k < 2 * (m + 1) - 1 then
              (X ^ (m + 1) * P).coeff (2 * (m + 1) + k) * c' ⟨k, by omega⟩ else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      rw [hrew]
      have hsub : Finset.range m ⊆ Finset.range (2 * (m + 1) - 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [← Fin.sum_univ_eq_sum_range (n := m)]
        refine Fintype.sum_equiv (finCongr (show m = m + 1 - 1 by omega)) _ _ fun i ↦ ?_
        have hi : (i : ℕ) < 2 * (m + 1) - 1 := by omega
        simp only [hi, ↓reduceDIte, coeff_X_pow_mul',
          show m + 1 ≤ 2 * (m + 1) + (i : ℕ) by omega, ↓reduceIte, leftHalf, finCongr,
          Equiv.coe_fn_mk, Fin.val_cast]
        congr 1
        congr 1
        omega
      · intro x hx1 hx2
        simp only [Finset.mem_range] at hx1 hx2
        simp only [hx1, ↓reduceDIte, coeff_X_pow_mul',
          show m + 1 ≤ 2 * (m + 1) + x by omega, ↓reduceIte]
        rw [hP _ (by omega), zero_mul]
    rw [h1, h2]

private theorem evalLinear_even_shift_two {m : ℕ} (c c' : Fin (2 * m) → ZMod 2)
    {P : (ZMod 2)[X]} (hP : ∀ k, 2 * m - 1 ≤ k → P.coeff k = 0) :
    evalLinear c c' (X ^ (2 * m) * P) = evalLinear (leftHalf c') (rightHalf c') P := by
  cases m with
  | zero =>
    simp [evalLinear]
  | succ m =>
    unfold evalLinear
    have h1 : ∑ i : Fin (2 * (m + 1)), (X ^ (2 * (m + 1)) * P).coeff i * c i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_X_pow_mul']
      simp [show ¬ 2 * (m + 1) ≤ (i : ℕ) by omega]
    rw [h1, zero_add]
    have hrew : (∑ i : Fin (2 * (m + 1) - 1),
          (X ^ (2 * (m + 1)) * P).coeff (2 * (m + 1) + i) * c' ⟨i, by omega⟩) =
        ∑ k ∈ Finset.range ((m + 1) + m),
          if h : k < 2 * (m + 1) - 1 then
            (X ^ (2 * (m + 1)) * P).coeff (2 * (m + 1) + k) * c' ⟨k, by omega⟩ else 0 := by
      have hr : Finset.range ((m + 1) + m) = Finset.range (2 * (m + 1) - 1) := by
        congr 1; omega
      rw [hr, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hrew, Finset.sum_range_add]
    have hleft : (∑ x ∈ Finset.range (m + 1),
        if h : x < 2 * (m + 1) - 1 then
          (X ^ (2 * (m + 1)) * P).coeff (2 * (m + 1) + x) * c' ⟨x, by omega⟩ else 0) =
        ∑ i : Fin (m + 1), P.coeff i * leftHalf c' i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) < 2 * (m + 1) - 1 := by omega
      simp only [hi, ↓reduceDIte, coeff_X_pow_mul',
        show 2 * (m + 1) ≤ 2 * (m + 1) + (i : ℕ) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        leftHalf]
    have hright : (∑ x ∈ Finset.range m,
        if h : (m + 1) + x < 2 * (m + 1) - 1 then
          (X ^ (2 * (m + 1)) * P).coeff (2 * (m + 1) + ((m + 1) + x)) *
            c' ⟨(m + 1) + x, by omega⟩ else 0) =
        ∑ i : Fin (m + 1 - 1), P.coeff ((m + 1) + i) * rightHalf c' ⟨i, by omega⟩ := by
      rw [← Fin.sum_univ_eq_sum_range (n := m)]
      refine Fintype.sum_equiv (finCongr (show m = m + 1 - 1 by omega)) _ _ fun i ↦ ?_
      have hi : (m + 1) + (i : ℕ) < 2 * (m + 1) - 1 := by omega
      simp only [hi, ↓reduceDIte, coeff_X_pow_mul',
        show 2 * (m + 1) ≤ 2 * (m + 1) + ((m + 1) + (i : ℕ)) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left, rightHalf, finCongr, Equiv.coe_fn_mk, Fin.val_cast]
    rw [hleft, hright]

/-- **Theorem 1 (`thm:gf_mult`, Eq. `eq:gf_thm`, `main.tex:382-393`)**:
Karatsuba-like recursive identity decomposing `g(a, b, c) + h(a, b, c')` on vectors of even size
`2 * m` into three half-size instances. -/
theorem gf_mult_even {m : ℕ} (a b c c' : Fin (2 * m) → ZMod 2) :
    polyG a b c + polyH a b c' =
      (polyG (leftHalf a + rightHalf a) (leftHalf b + rightHalf b) (rightHalf c) +
        polyH (leftHalf a + rightHalf a) (leftHalf b + rightHalf b) (leftHalf c')) +
      (polyG (rightHalf a) (rightHalf b) (leftHalf c' + rightHalf c) +
        polyH (rightHalf a) (rightHalf b) (leftHalf c' + rightHalf c')) +
      (polyG (leftHalf a) (leftHalf b) (leftHalf c + rightHalf c) +
        polyH (leftHalf a) (leftHalf b) (leftHalf c' + rightHalf c)) := by
  let aL := leftHalf a
  let aR := rightHalf a
  let bL := leftHalf b
  let bR := rightHalf b
  let cL := leftHalf c
  let cR := rightHalf c
  let cL' := leftHalf c'
  let cR' := rightHalf c'
  have hkar : vecToPoly a * vecToPoly b =
      (X ^ m * (vecToPoly (aL + aR) * vecToPoly (bL + bR))) +
      (X ^ m * (vecToPoly aR * vecToPoly bR) + X ^ (2 * m) * (vecToPoly aR * vecToPoly bR)) +
      (vecToPoly aL * vecToPoly bL + X ^ m * (vecToPoly aL * vecToPoly bL)) := by
    rw [vecToPoly_split a, vecToPoly_split b, vecToPoly_add, vecToPoly_add]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      have h : (2 : ZMod 2) = 0 := by decide
      rw [← map_ofNat C 2, h, map_zero]
    have hpow : (X ^ m : (ZMod 2)[X]) * X ^ m = X ^ (2 * m) := by
      rw [← pow_add, two_mul]
    calc
      (vecToPoly aL + X ^ m * vecToPoly aR) * (vecToPoly bL + X ^ m * vecToPoly bR)
        = (vecToPoly aL + X ^ m * vecToPoly aR) * (vecToPoly bL + X ^ m * vecToPoly bR) +
            (2 : (ZMod 2)[X]) * (X ^ m * (vecToPoly aL * vecToPoly bL)) +
            (2 : (ZMod 2)[X]) * (X ^ m * (vecToPoly aR * vecToPoly bR)) := by
          rw [h2, zero_mul, zero_mul, add_zero, add_zero]
      _ = X ^ m * ((vecToPoly aL + vecToPoly aR) * (vecToPoly bL + vecToPoly bR)) +
            (X ^ m * (vecToPoly aR * vecToPoly bR) +
              (X ^ m * X ^ m) * (vecToPoly aR * vecToPoly bR)) +
            (vecToPoly aL * vecToPoly bL + X ^ m * (vecToPoly aL * vecToPoly bL)) := by ring
      _ = _ := by rw [hpow]
  rw [← evalLinear_vecMul, hkar, evalLinear_add_poly, evalLinear_add_poly,
    evalLinear_add_poly, evalLinear_add_poly,
    evalLinear_even_shift_one c c' (fun _ hk ↦ vecToPoly_mul_coeff_eq_zero _ _ hk),
    evalLinear_even_shift_one c c' (fun _ hk ↦ vecToPoly_mul_coeff_eq_zero _ _ hk),
    evalLinear_even_shift_two c c' (fun _ hk ↦ vecToPoly_mul_coeff_eq_zero _ _ hk),
    evalLinear_even_unshifted c c' (fun _ hk ↦ vecToPoly_mul_coeff_eq_zero _ _ hk),
    evalLinear_even_shift_one c c' (fun _ hk ↦ vecToPoly_mul_coeff_eq_zero _ _ hk),
    ← evalLinear_add_vec cR cL' cL' cR', ← evalLinear_add_vec cL cR cR cL',
    evalLinear_vecMul, evalLinear_vecMul, evalLinear_vecMul]
  have hcomm1 : cR + cL' = cL' + cR := add_comm _ _
  rw [hcomm1]

/-- Appendix A Equation `eq:gf_2` (`main.tex:614`): `c`-component split of Theorem 1. -/
theorem polyG_split_even {m : ℕ} (a b c : Fin (2 * m) → ZMod 2) :
    polyG a b c =
      polyG (leftHalf a + rightHalf a) (leftHalf b + rightHalf b) (rightHalf c) +
      polyG (rightHalf a) (rightHalf b) (rightHalf c) +
      polyG (leftHalf a) (leftHalf b) (leftHalf c + rightHalf c) +
      polyH (leftHalf a) (leftHalf b) (rightHalf c) := by
  have h0 := gf_mult_even a b c 0
  have hH0 : ∀ {k : ℕ} (u v : Fin k → ZMod 2), polyH u v 0 = 0 := by
    intro k u v; simp [polyH]
  have hl0 : leftHalf (0 : Fin (2 * m) → ZMod 2) = 0 := rfl
  have hr0 : rightHalf (0 : Fin (2 * m) → ZMod 2) = 0 := rfl
  simp only [hl0, hr0, zero_add, hH0, add_zero] at h0
  rw [h0]
  ring

/-- Appendix A Equation `eq:gf_1` (`main.tex:615`): `c'`-component split of Theorem 1. -/
theorem polyH_split_even {m : ℕ} (a b c' : Fin (2 * m) → ZMod 2) :
    polyH a b c' =
      polyH (leftHalf a + rightHalf a) (leftHalf b + rightHalf b) (leftHalf c') +
      polyG (rightHalf a) (rightHalf b) (leftHalf c') +
      polyH (rightHalf a) (rightHalf b) (leftHalf c' + rightHalf c') +
      polyH (leftHalf a) (leftHalf b) (leftHalf c') := by
  have h0 := gf_mult_even a b 0 c'
  have hG0 : ∀ {k : ℕ} (u v : Fin k → ZMod 2), polyG u v 0 = 0 := by
    intro k u v; simp [polyG]
  have hl0 : leftHalf (0 : Fin (2 * m) → ZMod 2) = 0 := rfl
  have hr0 : rightHalf (0 : Fin (2 * m) → ZMod 2) = 0 := rfl
  simp only [hl0, hr0, zero_add, add_zero, hG0] at h0
  rw [h0]
  ring

/-- Base case Equation `eq:gf_base_case` (`main.tex:397-401`): for `n = 1`,
`g(a, b, c) + h(a, b, c') = a_0 b_0 c_0`. -/
theorem gf_mult_one (a b c c' : Fin 1 → ZMod 2) :
    polyG a b c + polyH a b c' = a 0 * b 0 * c 0 := by
  simp [polyG, polyH]

/-- Zero-extension of `a : Fin n → ZMod 2` to `Fin (n + 1) → ZMod 2`
(Theorem 2, `main.tex:411`). -/
def padZero {n : ℕ} (a : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) < n then a ⟨i, h⟩ else 0

/-- Extended vector `c̃ = [c, c'_0]` of size `n + 1` (Theorem 2, `main.tex:413`). -/
def padC {n : ℕ} (hn : 0 < n) (c c' : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) < n then c ⟨i, h⟩ else c' ⟨0, hn⟩

/-- Shifted vector `c̃' = [c'_1, ..., c'_{n-1}, 0, 0]` of size `n + 1`
(Theorem 2, `main.tex:414`). -/
def padCPrime {n : ℕ} (c' : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) + 1 < n then c' ⟨(i : ℕ) + 1, h⟩ else 0

theorem vecToPoly_padZero {n : ℕ} (a : Fin n → ZMod 2) :
    vecToPoly (padZero a) = vecToPoly a := by
  ext k
  rw [vecToPoly_coeff, vecToPoly_coeff]
  by_cases hkn : k < n
  · have hkn1 : k < n + 1 := by omega
    simp [hkn, hkn1, padZero]
  · by_cases hkn1 : k < n + 1
    · simp [hkn, hkn1, padZero]
    · simp [hkn, hkn1]

/-- **Theorem 2 (`thm:gf_mult_odd`, `main.tex:406-423`, Appendix B)**:
Padding vectors of size `n ≥ 1` to size `n + 1` preserves `g(a, b, c) + h(a, b, c')`. -/
theorem gf_mult_succ {n : ℕ} (hn : 0 < n) (a b c c' : Fin n → ZMod 2) :
    polyG a b c + polyH a b c' =
      polyG (padZero a) (padZero b) (padC hn c c') +
        polyH (padZero a) (padZero b) (padCPrime c') := by
  cases n with
  | zero => omega
  | succ m =>
    rw [← evalLinear_vecMul, ← evalLinear_vecMul, vecToPoly_padZero, vecToPoly_padZero]
    set P := vecToPoly a * vecToPoly b
    have hP0 : ∀ k, 2 * (m + 1) - 1 ≤ k → P.coeff k = 0 :=
      fun _ hk ↦ vecToPoly_mul_coeff_eq_zero a b hk
    unfold evalLinear
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin (m + 1), P.coeff i.castSucc * padC hn c c' i.castSucc) =
        ∑ i : Fin (m + 1), P.coeff i * c i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [padC, Fin.val_castSucc, i.isLt]
    have hlast : P.coeff (Fin.last (m + 1)) * padC hn c c' (Fin.last (m + 1)) =
        P.coeff (m + 1) * c' ⟨0, hn⟩ := by
      simp [padC]
    rw [h1, hlast]
    cases m with
    | zero =>
      have h0 : ∑ i : Fin (0 + 1 - 1), P.coeff (0 + 1 + i) * c' ⟨i, by omega⟩ = 0 :=
        Fin.sum_univ_zero _
      have h1' : ∑ i : Fin (0 + 1 + 1 - 1),
          P.coeff (0 + 1 + 1 + i) * padCPrime c' ⟨i, by omega⟩ = 0 := by
        rw [Fin.sum_univ_one]
        simp [padCPrime]
      rw [h0, h1', add_zero, add_zero, hP0 1 (by omega), zero_mul, add_zero]
    | succ r =>
      have h2 : (∑ i : Fin (r + 1 + 1 + 1 - 1),
            P.coeff ((r + 1 + 1 + 1) + i) * padCPrime c' ⟨i, by omega⟩) =
          ∑ i : Fin r, P.coeff ((r + 1 + 1) + (i + 1)) * c' ⟨(i : ℕ) + 1, by omega⟩ := by
        have hrew : (∑ i : Fin (r + 1 + 1 + 1 - 1),
              P.coeff ((r + 1 + 1 + 1) + i) * padCPrime c' ⟨i, by omega⟩) =
            ∑ i : Fin (r + 1 + 1),
              P.coeff ((r + 1 + 1 + 1) + i) * padCPrime c' ⟨i, by omega⟩ :=
          rfl
        rw [hrew, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hz1 : P.coeff ((r + 1 + 1 + 1) + Fin.last (r + 1)) *
            padCPrime c' ⟨Fin.last (r + 1), by omega⟩ = 0 := by
          simp [padCPrime]
        have hz2 : P.coeff ((r + 1 + 1 + 1) + (Fin.last r).castSucc) *
            padCPrime c' ⟨(Fin.last r).castSucc, by omega⟩ = 0 := by
          rw [hP0 _ (by simp [Fin.val_castSucc]; omega), zero_mul]
        rw [hz1, hz2, add_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) + 1 < r + 1 + 1 := by omega
        simp only [Fin.val_castSucc, padCPrime, hi, ↓reduceDIte]
        congr 1; congr 1; omega
      rw [h2, add_assoc (∑ i : Fin (r + 1 + 1), P.coeff i * c i)]
      congr 1
      have hlhs : (∑ i : Fin (r + 1 + 1 - 1), P.coeff ((r + 1 + 1) + i) * c' ⟨i, by omega⟩) =
          ∑ i : Fin (r + 1), P.coeff ((r + 1 + 1) + i) * c' ⟨i, by omega⟩ := rfl
      rw [hlhs, Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ]

/-- Multi-step padding from length `n` to any larger length `N ≥ n` (iterating Theorem 2
`N - n` times; for `N = 2 ^ Nat.clog 2 n`, `N - n < n` so `c̃` reuses `c` and `c'_{0..N-n-1}`). -/
def padZeroTo {n N : ℕ} (a : Fin n → ZMod 2) : Fin N → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) < n then a ⟨i, h⟩ else 0

/-- Multi-step padded `c` vector of length `N ≥ n`: `[c_0, ..., c_{n-1}, c'_0, ..., c'_{N-n-1}]`
(zero-padded beyond `2 * n - 1`). -/
def padCTo {n N : ℕ} (c c' : Fin n → ZMod 2) : Fin N → ZMod 2 :=
  fun i ↦
    if h1 : (i : ℕ) < n then c ⟨i, h1⟩
    else if h2 : (i : ℕ) - n < n - 1 then c' ⟨(i : ℕ) - n, by omega⟩
    else 0

/-- Multi-step shifted `c'` vector of length `N ≥ n`: `[c'_{N-n}, ..., c'_{n-2}, 0, ...]`. -/
def padCPrimeTo {n N : ℕ} (c' : Fin n → ZMod 2) : Fin N → ZMod 2 :=
  fun i ↦ if h : (N - n) + (i : ℕ) < n - 1 then c' ⟨(N - n) + i, by omega⟩ else 0

theorem padZeroTo_apply_lt {n N : ℕ} (a : Fin n → ZMod 2) (i : Fin N) (h : (i : ℕ) < n) :
    padZeroTo a i = a ⟨i, h⟩ := by
  simp [padZeroTo, h]

theorem padZeroTo_apply_ge {n N : ℕ} (a : Fin n → ZMod 2) (i : Fin N) (h : ¬ (i : ℕ) < n) :
    padZeroTo a i = 0 := by
  simp [padZeroTo, h]

theorem padCTo_apply_lt {n N : ℕ} (c c' : Fin n → ZMod 2) (i : Fin N) (h : (i : ℕ) < n) :
    padCTo c c' i = c ⟨i, h⟩ := by
  simp [padCTo, h]

theorem padCTo_apply_mid {n N : ℕ} (c c' : Fin n → ZMod 2) (i : Fin N)
    (h1 : ¬ (i : ℕ) < n) (h2 : (i : ℕ) - n < n - 1) :
    padCTo c c' i = c' ⟨(i : ℕ) - n, by omega⟩ := by
  simp [padCTo, h1, h2]

theorem padCTo_apply_ge {n N : ℕ} (c c' : Fin n → ZMod 2) (i : Fin N)
    (h1 : ¬ (i : ℕ) < n) (h2 : ¬ (i : ℕ) - n < n - 1) :
    padCTo c c' i = 0 := by
  simp [padCTo, h1, h2]

theorem padCPrimeTo_apply_lt {n N : ℕ} (c' : Fin n → ZMod 2) (i : Fin N)
    (h : (N - n) + (i : ℕ) < n - 1) :
    padCPrimeTo c' i = c' ⟨(N - n) + i, by omega⟩ := by
  simp [padCPrimeTo, h]

theorem padCPrimeTo_apply_ge {n N : ℕ} (c' : Fin n → ZMod 2) (i : Fin N)
    (h : ¬ (N - n) + (i : ℕ) < n - 1) :
    padCPrimeTo c' i = 0 := by
  simp [padCPrimeTo, h]

/-- Multi-step consequence of Theorem 2: padding vectors of size `n` to any size `N ≥ n` (in
particular `N = 2 ^ Nat.clog 2 n`) preserves `g(a, b, c) + h(a, b, c')`. -/
theorem gf_mult_padTo {n N : ℕ} (hN : n ≤ N) (a b c c' : Fin n → ZMod 2) :
    polyG a b c + polyH a b c' =
      polyG (padZeroTo a) (padZeroTo b) (padCTo c c' : Fin N → ZMod 2) +
        polyH (padZeroTo a) (padZeroTo b) (padCPrimeTo c' : Fin N → ZMod 2) := by
  have hvp : ∀ v : Fin n → ZMod 2, vecToPoly (padZeroTo (N := N) v) = vecToPoly v := by
    intro v
    ext k
    rw [vecToPoly_coeff, vecToPoly_coeff]
    by_cases hkn : k < n
    · have hkN : k < N := by omega
      simp [hkn, hkN, padZeroTo]
    · by_cases hkN : k < N
      · simp [hkn, hkN, padZeroTo]
      · simp [hkn, hkN]
  rw [← evalLinear_vecMul, ← evalLinear_vecMul, hvp a, hvp b]
  set P := vecToPoly a * vecToPoly b
  let term : ℕ → ZMod 2 := fun k ↦ if h : k < n then P.coeff (n + k) * c' ⟨k, h⟩ else 0
  unfold evalLinear
  have hG : (∑ i : Fin N, P.coeff i * padCTo (N := N) c c' i) =
      (∑ i : Fin n, P.coeff i * c i) +
      ∑ k ∈ Finset.range (min (N - n) (n - 1)), term k := by
    have hrew : (∑ i : Fin N, P.coeff i * padCTo (N := N) c c' i) =
        ∑ k ∈ Finset.range (n + (N - n)),
          if h : k < N then P.coeff k * padCTo (N := N) c c' ⟨k, h⟩ else 0 := by
      have hr : Finset.range (n + (N - n)) = Finset.range N := by congr 1; omega
      rw [hr, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hrew, Finset.sum_range_add]
    have hlo : (∑ x ∈ Finset.range n,
        if h : x < N then P.coeff x * padCTo (N := N) c c' ⟨x, h⟩ else 0) =
        ∑ i : Fin n, P.coeff i * c i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) < N := by omega
      simp [hi, padCTo, i.isLt]
    have hhi : (∑ x ∈ Finset.range (N - n),
        if h : n + x < N then P.coeff (n + x) * padCTo (N := N) c c' ⟨n + x, h⟩
        else 0) =
        ∑ k ∈ Finset.range (min (N - n) (n - 1)), term k := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [Finset.mem_range, lt_min_iff] at hx
        have h1 : n + x < N := by omega
        have h2 : ¬ n + x < n := by omega
        have h3 : n + x - n < n - 1 := by omega
        have h4 : x < n := by omega
        simp only [h1, ↓reduceDIte, padCTo, h2, h3, term, h4]
        congr 2; apply Fin.ext; dsimp; omega
      · intro x hx1 hx2
        simp only [Finset.mem_range, lt_min_iff] at hx1 hx2
        have h1 : n + x < N := by omega
        have h2 : ¬ n + x < n := by omega
        have h3 : ¬ x < n - 1 := by omega
        simp [h1, padCTo, h2, h3]
    rw [hlo, hhi]
  have hH : (∑ i : Fin (N - 1), P.coeff (N + i) * padCPrimeTo (N := N) c' ⟨i, by omega⟩) =
      ∑ k ∈ Finset.Ico (min (N - n) (n - 1)) (n - 1), term k := by
    by_cases hle : N - n < n - 1
    · have hmin : min (N - n) (n - 1) = N - n := Nat.min_eq_left (by omega)
      rw [hmin]
      have hrew : (∑ i : Fin (N - 1), P.coeff (N + i) * padCPrimeTo (N := N) c' ⟨i, by omega⟩) =
          ∑ k ∈ Finset.range (N - 1),
            if h : k < N - 1 then P.coeff (N + k) * padCPrimeTo (N := N) c' ⟨k, by omega⟩
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      rw [hrew]
      have hsub : Finset.range (n - 1 - (N - n)) ⊆ Finset.range (N - 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [Finset.mem_range] at hx
        have h1 : x < N - 1 := by omega
        have h2 : (N - n) + x < n - 1 := by omega
        have h3 : (N - n) + x < n := by omega
        simp only [h1, ↓reduceDIte, padCPrimeTo, h2, term, h3]
        congr 1
        congr 1
        omega
      · intro x hx1 hx2
        simp only [Finset.mem_range] at hx1 hx2
        have h2 : ¬ (N - n) + x < n - 1 := by omega
        simp [hx1, padCPrimeTo, h2]
    · have hmin : min (N - n) (n - 1) = n - 1 := Nat.min_eq_right (by omega)
      rw [hmin, Finset.Ico_self, Finset.sum_empty]
      apply Finset.sum_eq_zero
      intro i _
      have h2 : ¬ (N - n) + (i : ℕ) < n - 1 := by omega
      simp [padCPrimeTo, h2]
  rw [hG, hH, add_assoc]
  congr 1
  have horig : (∑ i : Fin (n - 1), P.coeff (n + i) * c' ⟨i, by omega⟩) =
      ∑ k ∈ Finset.range (n - 1), term k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [term, show (i : ℕ) < n by omega]
  rw [horig, Finset.sum_range_add_sum_Ico term (Nat.min_le_right (N - n) (n - 1))]

/-! ### Section 2.3 Worked Example: `GF(2^7)` with `P(x) = x^7 + x^5 + x^3 + x + 1` -/

/-- Primitive polynomial `P(x) = x^7 + x^5 + x^3 + x + 1` from the Section 2.3 example
(`main.tex:259`). -/
noncomputable def example7Poly : (ZMod 2)[X] := X ^ 7 + X ^ 5 + X ^ 3 + X + 1

theorem example7Poly_monic : example7Poly.Monic := by
  unfold example7Poly
  have h1 : (X ^ 5 + X ^ 3 + X + 1 : (ZMod 2)[X]).degree < (X ^ 7 : (ZMod 2)[X]).degree := by
    compute_degree!
  have heq : (X ^ 7 + X ^ 5 + X ^ 3 + X + 1 : (ZMod 2)[X]) =
      X ^ 7 + (X ^ 5 + X ^ 3 + X + 1) := by ring
  rw [heq]
  exact (monic_X_pow 7).add_of_left h1

theorem example7Poly_natDegree : example7Poly.natDegree = 7 := by
  unfold example7Poly
  compute_degree!

theorem irreducible_example7Poly : Irreducible example7Poly := by
  have hcode : Cslib.polyOfCode 171 = example7Poly := by
    unfold example7Poly
    rw [show (171 : ℕ) = 2 * 85 + 1 by rfl, Cslib.polyOfCode_two_mul_add_one,
      show (85 : ℕ) = 2 * 42 + 1 by rfl, Cslib.polyOfCode_two_mul_add_one,
      show (42 : ℕ) = 2 * 21 by rfl, Cslib.polyOfCode_two_mul,
      show (21 : ℕ) = 2 * 10 + 1 by rfl, Cslib.polyOfCode_two_mul_add_one,
      show (10 : ℕ) = 2 * 5 by rfl, Cslib.polyOfCode_two_mul,
      show (5 : ℕ) = 2 * 2 + 1 by rfl, Cslib.polyOfCode_two_mul_add_one,
      Cslib.polyOfCode_two]
    ring
  rw [← hcode, ← Cslib.isIrreducibleCode_iff]
  decide

/-- Polynomial `A(x) = x^5 + x^3 + 1` as a vector in `Fin 7 → ZMod 2` (`main.tex:282-291`). -/
def example7VecA : Fin 7 → ZMod 2
  | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0

/-- Polynomial `B(x) = x^2 + x` as a vector in `Fin 7 → ZMod 2` (`main.tex:292-301`). -/
def example7VecB : Fin 7 → ZMod 2
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0

/-- Expected product `x^6 + x^4 + x^3 + x^2 + 1` as a vector (`main.tex:334-340`). -/
def example7ExpectedProd : Fin 7 → ZMod 2
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 0 | 6 => 1

/-- Explicit `7 × 6` reduction matrix `Q` for `P(x) = x^7 + x^5 + x^3 + x + 1`
(`main.tex:261-270`). -/
def example7ExpectedQ : Matrix (Fin 7) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 0, 2 => 1
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 => 1
    | 2, 1 | 2, 2 | 2, 3 | 2, 4 => 1
    | 3, 0 | 3, 3 | 3, 4 | 3, 5 => 1
    | 4, 1 | 4, 4 | 4, 5 => 1
    | 5, 0 | 5, 5 => 1
    | 6, 1 => 1
    | _, _ => 0

private theorem modByMonic_eq_of_sub_eq_mul {p q r : (ZMod 2)[X]} (hq : q.Monic)
    (hdeg : r.degree < q.degree) (hdiv : ∃ k : (ZMod 2)[X], p = r + q * k) :
    p %ₘ q = r := by
  rcases hdiv with ⟨k, rfl⟩
  have hqk : (q * k) %ₘ q = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr (dvd_mul_right q k)
  rw [Polynomial.add_modByMonic, hqk, add_zero, (Polynomial.modByMonic_eq_self_iff hq).mpr hdeg]

/-- Verification of the `7 × 6` reduction matrix `Q` in the Section 2.3 example
(`main.tex:261-270`). -/
theorem reductionMat_example7 :
    reductionMat 7 example7Poly = example7ExpectedQ := by
  have hdegP : example7Poly.degree = 7 := by
    rw [degree_eq_natDegree example7Poly_monic.ne_zero, example7Poly_natDegree]
    rfl
  have hcol : ∀ j : Fin 6,
      X ^ (7 + (j : ℕ)) %ₘ example7Poly =
        vecToPoly (fun i : Fin 7 ↦ example7ExpectedQ i j) := by
    intro j
    apply modByMonic_eq_of_sub_eq_mul example7Poly_monic
    · rw [hdegP]; exact vecToPoly_degree_lt _
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        have h : (2 : ZMod 2) = 0 := by decide
        rw [← map_ofNat C 2, h, map_zero]
      fin_cases j
      · refine ⟨1, ?_⟩
        simp only [Fin.val_zero, add_zero, example7Poly, vecToPoly, Fin.sum_univ_seven,
          example7ExpectedQ, Matrix.of_apply]
        calc
          X ^ 7 = X ^ 7 + 2 * (X ^ 5 + X ^ 3 + X + 1) := by rw [h2, zero_mul, add_zero]
          _ = _ := by norm_num; ring
      · refine ⟨X, ?_⟩
        simp only [Fin.val_one, example7Poly, vecToPoly, Fin.sum_univ_seven,
          example7ExpectedQ, Matrix.of_apply]
        calc
          X ^ 8 = X ^ 8 + 2 * (X ^ 6 + X ^ 4 + X ^ 2 + X) := by rw [h2, zero_mul, add_zero]
          _ = _ := by norm_num; ring
      · refine ⟨X ^ 2 + 1, ?_⟩
        simp only [Fin.val_two, example7Poly, vecToPoly, Fin.sum_univ_seven,
          example7ExpectedQ, Matrix.of_apply]
        calc
          X ^ 9 = X ^ 9 + 2 * (X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1) := by
            rw [h2, zero_mul, add_zero]
          _ = _ := by norm_num; ring
      · refine ⟨X ^ 3 + X, ?_⟩
        simp only [example7Poly, vecToPoly, Fin.sum_univ_seven,
          example7ExpectedQ, Matrix.of_apply]
        calc
          X ^ (7 + 3) = X ^ 10 + 2 * (X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X) := by
            rw [h2, zero_mul, add_zero]
          _ = _ := by norm_num; ring
      · refine ⟨X ^ 4 + X ^ 2, ?_⟩
        simp only [example7Poly, vecToPoly, Fin.sum_univ_seven,
          example7ExpectedQ, Matrix.of_apply]
        calc
          X ^ (7 + 4) = X ^ 11 + 2 * (X ^ 9 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) := by
            rw [h2, zero_mul, add_zero]
          _ = _ := by norm_num; ring
      · refine ⟨X ^ 5 + X ^ 3, ?_⟩
        simp only [example7Poly, vecToPoly, Fin.sum_univ_seven,
          example7ExpectedQ, Matrix.of_apply]
        calc
          X ^ (7 + 5) = X ^ 12 + 2 * (X ^ 10 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3) := by
            rw [h2, zero_mul, add_zero]
          _ = _ := by norm_num; ring
  ext i j
  simp only [reductionMat, Matrix.of_apply, hcol j, vecToPoly_coeff, i.isLt, ↓reduceDIte]

/-- Verification of Section 2.3 Equation `eq:gf_mult_example` (`main.tex:273-340`):
`(x^5 + x^3 + 1)(x^2 + x) ≡ x^6 + x^4 + x^3 + x^2 + 1 (mod x^7 + x^5 + x^3 + x + 1)`,
matching `d + Q e`. -/
theorem example7_gf_mult :
    vecMulMod 7 example7Poly example7VecA example7VecB = example7ExpectedProd ∧
    vecD example7VecA example7VecB = ![0, 1, 1, 0, 1, 1, 1] ∧
    vecE example7VecA example7VecB = ![1, 0, 0, 0, 0, 0] := by
  have hd : vecD example7VecA example7VecB = ![0, 1, 1, 0, 1, 1, 1] := by
    funext i; fin_cases i <;> decide
  have he : vecE example7VecA example7VecB = ![1, 0, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> decide
  refine ⟨?_, hd, he⟩
  rw [vecMulMod_eq_vecD_add_reductionMat_mulVec_vecE example7Poly_monic example7Poly_natDegree,
    reductionMat_example7, hd, he]
  funext i; fin_cases i <;> decide

end Papers.arxiv_2501_16136
