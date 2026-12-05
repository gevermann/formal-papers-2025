module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demerson N. Gonçalves, Tharso D. Fernandes,
   Andrias M. M. Cordeiro, Pedro H. G. Lugao, João T. Dias, "Certified Lower Bounds and
   Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods", arXiv:2512.20588,
   https://arxiv.org/abs/2512.20588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2512_20588.LowerBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Quantum Pauli Feature Maps and Induced Kernel Identity

Formalization of the `n`-qubit Pauli feature map construction from Section 2 (`main.tex:98-107`)
and its induced quantum kernel identity (`main.tex:218`) in
*Certified Lower Bounds and Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods*
(`arXiv:2512.20588`).

Single-qubit Pauli operators are built from `1` and `TauCeti.pauli`, tensored across `n` qubits
and normalized by `2^{-n/2}` to form an orthonormal Hermitian basis `{σ_i}_{i=1}^{4^n}` of
`Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ`. For quantum states `ρ(x)` (in particular density
matrices satisfying `Cslib.Quantum.IsDensityMatrix`), the Pauli feature map
`Φ(x)_i = Tr[ρ(x) σ_i] ∈ ℝ` reproduces the Hilbert–Schmidt quantum kernel
`K(x, x') = Tr[ρ(x) ρ(x')] = ⟪Φ(x), Φ(x')⟫`.

## Main definitions

* `Papers.arxiv_2512_20588.pauli1`: single-qubit Pauli basis `{I, X, Y, Z}` via `TauCeti.pauli`.
* `Papers.arxiv_2512_20588.pauliString`: normalized `n`-qubit Pauli strings indexed by
  `Fin n → Fin 4`.
* `Papers.arxiv_2512_20588.pauliBasis`: `n`-qubit orthonormal Pauli basis indexed by
  `Fin (4 ^ n)`.
* `Papers.arxiv_2512_20588.pauliFeatureMap`: quantum Pauli feature map `Φ : X → ℝ^{4^n}`.

## Main results

* `Papers.arxiv_2512_20588.pauliBasis_isHermitian`: every `σ_i` is Hermitian.
* `Papers.arxiv_2512_20588.trace_pauliBasis_mul`: Hilbert–Schmidt orthonormality
  `Tr[σ_i σ_j] = δ_{ij}`.
* `Papers.arxiv_2512_20588.pauliBasis_decomposition`: completeness of the `n`-qubit Pauli
  basis, `A = ∑ i, Tr[A σ_i] σ_i`.
* `Papers.arxiv_2512_20588.pauliFeatureMap_inner_eq_trace`: for Hermitian states (including
  `Cslib.Quantum.IsDensityMatrix`), `⟪Φ(x), Φ(x')⟫ = Tr[ρ(x) ρ(x')]`.
* `Papers.arxiv_2512_20588.pauliFeatureMap_minAccuracy_le_optimalLinearAccuracy`:
  Theorem 1 instantiated on `n`-qubit quantum Pauli feature maps.
-/

public section

open scoped RealInnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2512_20588

/-- Single-qubit unnormalized Pauli operators `{I, X, Y, Z}` on `Matrix (Fin 2) (Fin 2) ℂ`,
constructed via `TauCeti.pauli`. -/
noncomputable def pauli1 (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => TauCeti.pauli ![1, 0, 0]
  | ⟨2, _⟩ => TauCeti.pauli ![0, 1, 0]
  | ⟨3, _⟩ => TauCeti.pauli ![0, 0, 1]

/-- Explicit entries of the single-qubit Pauli-`Z` operator `pauli1 3`. -/
theorem pauli1_three_apply (r c : Fin 2) :
    pauli1 3 r c = if r = c then (if r = 0 then 1 else -1) else 0 := by
  fin_cases r <;> fin_cases c <;> simp [pauli1, TauCeti.pauli_apply]

/-- Every single-qubit Pauli operator is Hermitian. -/
theorem pauli1_isHermitian (a : Fin 4) : (pauli1 a).IsHermitian := by
  fin_cases a
  · simp [pauli1]
  · exact TauCeti.isHermitian_pauli ![1, 0, 0]
  · exact TauCeti.isHermitian_pauli ![0, 1, 0]
  · exact TauCeti.isHermitian_pauli ![0, 0, 1]

/-- Single-qubit Pauli trace orthogonality: `Tr(P_a P_b) = 2 δ_{ab}`. -/
theorem trace_pauli1_mul (a b : Fin 4) :
    (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp only [pauli1, Matrix.one_mul, Matrix.mul_one, TauCeti.trace_pauli,
      TauCeti.trace_pauli_mul_pauli, Matrix.trace_one, Fintype.card_fin] <;>
    norm_num [dotProduct, Fin.sum_univ_three]

/-- Single-qubit Pauli completeness identity on matrix entries. -/
private theorem sum_pauli1_entry_mul (r₁ c₁ r₂ c₂ : Fin 2) :
    ∑ a : Fin 4, pauli1 a c₁ r₁ * pauli1 a r₂ c₂ =
      if r₁ = r₂ ∧ c₁ = c₂ then (2 : ℂ) else 0 := by
  fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
    simp [Fin.sum_univ_four, pauli1, TauCeti.pauli_apply] <;>
    ring

/-- Normalized `n`-qubit Pauli string `σ_p = 2^{-n/2} ⊗_{j=1}^n P_{p_j}` on
`Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ`. -/
noncomputable def pauliString (n : ℕ) (p : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun r c ↦
    ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * ∏ j : Fin n, pauli1 (p j) (r j) (c j)

/-- Entry formula for `pauliString`. -/
theorem pauliString_apply (n : ℕ) (p : Fin n → Fin 4) (r c : Fin n → Fin 2) :
    pauliString n p r c =
      ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * ∏ j : Fin n, pauli1 (p j) (r j) (c j) := by
  rfl

/-- Every normalized `n`-qubit Pauli string is Hermitian. -/
theorem pauliString_isHermitian (n : ℕ) (p : Fin n → Fin 4) :
    (pauliString n p).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, pauliString_apply, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, star_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hH : (pauli1 (p j))ᴴ = pauli1 (p j) := pauli1_isHermitian (p j)
  have hentry := congrFun (congrFun hH (r j)) (c j)
  simpa [Matrix.conjTranspose_apply] using hentry

/-- Normalization square identity: `(√(2^n))⁻¹ * (√(2^n))⁻¹ = (2^n)⁻¹` in `ℂ`. -/
private theorem inv_sqrt_two_pow_mul_self (n : ℕ) :
    (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹) * (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹) =
      ((2 : ℂ) ^ n)⁻¹ := by
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
  push_cast
  rfl

/-- Hilbert–Schmidt orthonormality of `n`-qubit Pauli strings:
`Tr(σ_p σ_q) = δ_{p, q}`. -/
theorem trace_pauliString_mul (n : ℕ) (p q : Fin n → Fin 4) :
    (pauliString n p * pauliString n q).trace = if p = q then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliString_apply]
  have hfactor :
      ∑ r : Fin n → Fin 2, ∑ k : Fin n → Fin 2,
          (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * ∏ j : Fin n, pauli1 (p j) (r j) (k j)) *
          (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * ∏ j : Fin n, pauli1 (q j) (k j) (r j)) =
        ((2 : ℂ) ^ n)⁻¹ *
          ∑ r : Fin n → Fin 2, ∑ k : Fin n → Fin 2,
            ∏ j : Fin n, (pauli1 (p j) (r j) (k j) * pauli1 (q j) (k j) (r j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← inv_sqrt_two_pow_mul_self n]
    ring
  rw [hfactor]
  have hprod :
      (∑ r : Fin n → Fin 2, ∑ k : Fin n → Fin 2,
          ∏ j : Fin n, (pauli1 (p j) (r j) (k j) * pauli1 (q j) (k j) (r j))) =
        ∏ j : Fin n, (pauli1 (p j) * pauli1 (q j)).trace := by
    calc ∑ r : Fin n → Fin 2, ∑ k : Fin n → Fin 2,
            ∏ j : Fin n, (pauli1 (p j) (r j) (k j) * pauli1 (q j) (k j) (r j))
        = ∑ r : Fin n → Fin 2,
            ∏ j : Fin n, ∑ kj : Fin 2, pauli1 (p j) (r j) kj * pauli1 (q j) kj (r j) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact (Fintype.prod_sum fun j kj ↦ pauli1 (p j) (r j) kj * pauli1 (q j) kj (r j)).symm
      _ = ∏ j : Fin n, ∑ rj : Fin 2, ∑ kj : Fin 2,
            pauli1 (p j) rj kj * pauli1 (q j) kj rj := by
          exact (Fintype.prod_sum fun j rj ↦
            ∑ kj : Fin 2, pauli1 (p j) rj kj * pauli1 (q j) kj rj).symm
      _ = ∏ j : Fin n, (pauli1 (p j) * pauli1 (q j)).trace := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hprod]
  have htr : ∏ j : Fin n, (pauli1 (p j) * pauli1 (q j)).trace =
      if p = q then (2 : ℂ) ^ n else 0 := by
    by_cases hpq : p = q
    · subst hpq
      simp [trace_pauli1_mul]
    · simp only [hpq, ↓reduceIte]
      have hex : ∃ j : Fin n, p j ≠ q j := by
        by_contra hall
        push Not at hall
        exact hpq (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [trace_pauli1_mul, hj])
  rw [htr]
  split_ifs with hpq
  · have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    exact inv_mul_cancel₀ hne
  · simp

/-- Entrywise completeness kernel of `n`-qubit Pauli strings. -/
private theorem sum_pauliString_entry_mul (n : ℕ) (r₁ c₁ r₂ c₂ : Fin n → Fin 2) :
    ∑ p : Fin n → Fin 4, pauliString n p c₁ r₁ * pauliString n p r₂ c₂ =
      if r₁ = r₂ ∧ c₁ = c₂ then (1 : ℂ) else 0 := by
  have hfactor :
      ∑ p : Fin n → Fin 4, pauliString n p c₁ r₁ * pauliString n p r₂ c₂ =
        ((2 : ℂ) ^ n)⁻¹ *
          ∑ p : Fin n → Fin 4,
            ∏ j : Fin n, (pauli1 (p j) (c₁ j) (r₁ j) * pauli1 (p j) (r₂ j) (c₂ j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [pauliString_apply]
    rw [Finset.prod_mul_distrib, ← inv_sqrt_two_pow_mul_self n]
    ring
  rw [hfactor]
  have hprod :
      (∑ p : Fin n → Fin 4,
          ∏ j : Fin n, (pauli1 (p j) (c₁ j) (r₁ j) * pauli1 (p j) (r₂ j) (c₂ j))) =
        ∏ j : Fin n, ∑ a : Fin 4, pauli1 a (c₁ j) (r₁ j) * pauli1 a (r₂ j) (c₂ j) :=
    (Fintype.prod_sum fun j a ↦ pauli1 a (c₁ j) (r₁ j) * pauli1 a (r₂ j) (c₂ j)).symm
  rw [hprod]
  by_cases hrc : r₁ = r₂ ∧ c₁ = c₂
  · rcases hrc with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have h2 : (∏ j : Fin n, ∑ a : Fin 4,
        pauli1 a (c₁ j) (r₁ j) * pauli1 a (r₁ j) (c₁ j)) = (2 : ℂ) ^ n := by
      simp [sum_pauli1_entry_mul]
    rw [h2]
    have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    exact inv_mul_cancel₀ hne
  · simp only [hrc, ↓reduceIte]
    have hex : ∃ j : Fin n, ¬ (r₁ j = r₂ j ∧ c₁ j = c₂ j) := by
      by_contra hall
      push Not at hall
      exact hrc ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    obtain ⟨j, hj⟩ := hex
    have hzero : ∏ j : Fin n, ∑ a : Fin 4,
        pauli1 a (c₁ j) (r₁ j) * pauli1 a (r₂ j) (c₂ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [sum_pauli1_entry_mul, hj])
    rw [hzero, mul_zero]

/-- Completeness of the `n`-qubit Pauli strings: every `2^n × 2^n` complex matrix decomposes in
the orthonormal Pauli basis as `A = ∑ p, Tr(A σ_p) σ_p` (`main.tex:106`). -/
theorem pauliString_decomposition (n : ℕ) (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∑ p : Fin n → Fin 4, (A * pauliString n p).trace • pauliString n p = A := by
  ext r₂ c₂
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  calc ∑ p : Fin n → Fin 4,
          (∑ r₁ : Fin n → Fin 2, ∑ c₁ : Fin n → Fin 2, A r₁ c₁ * pauliString n p c₁ r₁) *
            pauliString n p r₂ c₂
      = ∑ p : Fin n → Fin 4, ∑ r₁ : Fin n → Fin 2, ∑ c₁ : Fin n → Fin 2,
          A r₁ c₁ * (pauliString n p c₁ r₁ * pauliString n p r₂ c₂) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        ring
    _ = ∑ r₁ : Fin n → Fin 2, ∑ c₁ : Fin n → Fin 2,
          A r₁ c₁ * ∑ p : Fin n → Fin 4, pauliString n p c₁ r₁ * pauliString n p r₂ c₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ r₁ : Fin n → Fin 2, ∑ c₁ : Fin n → Fin 2,
          A r₁ c₁ * if r₁ = r₂ ∧ c₁ = c₂ then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
        rw [sum_pauliString_entry_mul]
    _ = A r₂ c₂ := by
        simp [ite_and]

/-- Canonical enumeration `Fin (4 ^ n) ≃ (Fin n → Fin 4)` of `n`-qubit Pauli indices. -/
noncomputable def pauliIndexEquiv (n : ℕ) : Fin (4 ^ n) ≃ (Fin n → Fin 4) :=
  (Fintype.equivFinOfCardEq (α := Fin n → Fin 4) (by simp)).symm

/-- Orthonormal `n`-qubit Pauli basis `{σ_i}_{i=1}^{4^n}` indexed by `Fin (4 ^ n)`. -/
noncomputable def pauliBasis (n : ℕ) (i : Fin (4 ^ n)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  pauliString n (pauliIndexEquiv n i)

/-- Evaluating `pauliBasis n` at `(pauliIndexEquiv n).symm p` recovers `pauliString n p`. -/
@[simp]
theorem pauliBasis_symm_apply (n : ℕ) (p : Fin n → Fin 4) :
    pauliBasis n ((pauliIndexEquiv n).symm p) = pauliString n p := by
  simp [pauliBasis]

/-- Every element of `pauliBasis n` is Hermitian. -/
theorem pauliBasis_isHermitian (n : ℕ) (i : Fin (4 ^ n)) : (pauliBasis n i).IsHermitian :=
  pauliString_isHermitian n (pauliIndexEquiv n i)

/-- Hilbert–Schmidt orthonormality of `pauliBasis n`: `Tr(σ_i σ_j) = δ_{ij}`. -/
theorem trace_pauliBasis_mul (n : ℕ) (i j : Fin (4 ^ n)) :
    (pauliBasis n i * pauliBasis n j).trace = if i = j then 1 else 0 := by
  rw [pauliBasis, pauliBasis, trace_pauliString_mul]
  simp [(pauliIndexEquiv n).injective.eq_iff]

/-- Completeness of `pauliBasis n`: `A = ∑ i : Fin (4^n), Tr(A σ_i) σ_i`. -/
theorem pauliBasis_decomposition (n : ℕ) (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∑ i : Fin (4 ^ n), (A * pauliBasis n i).trace • pauliBasis n i = A := by
  conv_rhs => rw [← pauliString_decomposition n A]
  exact Fintype.sum_equiv (pauliIndexEquiv n) _ _ fun _ ↦ rfl

/-- The trace `Tr(ρ σ)` of the product of two Hermitian matrices has zero imaginary part. -/
theorem trace_mul_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    calc star (A * B).trace = ((A * B)ᴴ).trace := (Matrix.trace_conjTranspose (A * B)).symm
      _ = (Bᴴ * Aᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (B * A).trace := by rw [hA, hB]
      _ = (A * B).trace := Matrix.trace_mul_comm B A
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

/-- Quantum Pauli feature map `Φ : X → ℝ^{4^n}` defined by `a_i(x) = Re(Tr[ρ(x) σ_i])`
(`main.tex:101-106`). For Hermitian states `ρ(x)` (including density matrices satisfying
`Cslib.Quantum.IsDensityMatrix`), `Tr[ρ(x) σ_i]` is already real. -/
noncomputable def pauliFeatureMap {X : Type*} (n : ℕ)
    (ρ : X → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x : X) :
    EuclideanSpace ℝ (Fin (4 ^ n)) :=
  (EuclideanSpace.equiv (Fin (4 ^ n)) ℝ).symm fun i ↦ ((ρ x * pauliBasis n i).trace).re

/-- Coordinate `i` of `pauliFeatureMap n ρ x` is `Re(Tr[ρ(x) σ_i])`. -/
@[simp]
theorem pauliFeatureMap_apply {X : Type*} (n : ℕ)
    (ρ : X → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x : X) (i : Fin (4 ^ n)) :
    pauliFeatureMap n ρ x i = ((ρ x * pauliBasis n i).trace).re := by
  rfl

/-- For any Hermitian matrix `ρ`, the `i`-th Pauli feature coordinate cast to `ℂ` equals
`Tr(ρ σ_i)`. -/
theorem ofReal_pauliFeatureMap_apply {X : Type*} (n : ℕ)
    (ρ : X → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) {x : X}
    (hρ : (ρ x).IsHermitian) (i : Fin (4 ^ n)) :
    ((pauliFeatureMap n ρ x i : ℝ) : ℂ) = (ρ x * pauliBasis n i).trace := by
  apply Complex.ext
  · simp
  · simp [trace_mul_im_eq_zero_of_isHermitian hρ (pauliBasis_isHermitian n i)]

/-- Quantum kernel identity (`main.tex:101-106, 218`): for Hermitian states `ρ(x), ρ(x')`,
the real inner product `⟪Φ(x), Φ(x')⟫` equals the Hilbert–Schmidt kernel `Tr[ρ(x) ρ(x')]`. -/
theorem pauliFeatureMap_inner_eq_trace {X : Type*} (n : ℕ)
    (ρ : X → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) {x x' : X}
    (hx : (ρ x).IsHermitian) (hx' : (ρ x').IsHermitian) :
    ((⟪pauliFeatureMap n ρ x, pauliFeatureMap n ρ x'⟫ : ℝ) : ℂ) =
      (ρ x * ρ x').trace := by
  have hdecomp := pauliBasis_decomposition n (ρ x)
  have hmul : ρ x * ρ x' =
      ∑ i : Fin (4 ^ n), (ρ x * pauliBasis n i).trace • (pauliBasis n i * ρ x') := by
    conv_lhs => rw [← hdecomp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul]
  have htrace : (ρ x * ρ x').trace =
      ∑ i : Fin (4 ^ n), (ρ x * pauliBasis n i).trace * (ρ x' * pauliBasis n i).trace := by
    rw [hmul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (pauliBasis n i) (ρ x')]
  rw [htrace, PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Complex.ofReal_mul, ofReal_pauliFeatureMap_apply n ρ hx i,
    ofReal_pauliFeatureMap_apply n ρ hx' i, mul_comm]

/-- Specialization of the quantum kernel identity to density matrices satisfying
`Cslib.Quantum.IsDensityMatrix`. -/
theorem pauliFeatureMap_inner_eq_trace_of_isDensityMatrix {X : Type*} (n : ℕ)
    (ρ : X → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) {x x' : X}
    (hx : Cslib.Quantum.IsDensityMatrix (ρ x))
    (hx' : Cslib.Quantum.IsDensityMatrix (ρ x')) :
    ((⟪pauliFeatureMap n ρ x, pauliFeatureMap n ρ x'⟫ : ℝ) : ℂ) =
      (ρ x * ρ x').trace :=
  pauliFeatureMap_inner_eq_trace n ρ hx.posSemidef.isHermitian hx'.posSemidef.isHermitian

/-- Specialization of Theorem 1 (`thm:lower_bound`) to `n`-qubit quantum Pauli feature maps:
`R_min ≤ R*` in the `4^n`-dimensional Pauli feature space. -/
theorem pauliFeatureMap_minAccuracy_le_optimalLinearAccuracy {X : Type*} {N : ℕ} (n : ℕ)
    (ρ : X → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (D : Fin N → X × ℤˣ) :
    minAccuracy (pauliFeatureMap n ρ) D ≤ optimalLinearAccuracy (pauliFeatureMap n ρ) D :=
  minAccuracy_le_optimalLinearAccuracy (pauliFeatureMap n ρ) D

end Papers.arxiv_2512_20588
