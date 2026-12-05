module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szymon Pliś, Emil Zak, "Quantum Discrete
   Variable Representations", arXiv:2504.15841, https://arxiv.org/abs/2504.15841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2504_15841.RecursiveOracle

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DVR Unitary Synthesis via Reflections and Binary-Tree State Preparation (Section 4.1)

Formalizes Section 4.1 (`sec:DVRunitary-reflection`) of arXiv:2504.15841:

- Householder-reflection synthesis of the ancilla-controlled DVR unitary
  (`eq:DVRunitary-reflection`–`eq:reflections`, `main.tex:366-385`).
- Binary-tree quantum state preparation with parity-symmetry folding (Steps 1–5,
  `eq:recursive-qrom`–`eq:cost-D`, `main.tex:386-433`).
- Exact Toffoli gate-cost identities (`main.tex:418-431`).

## Main results

- `reflectionState_orthonormal`, `reflectionMatrix_mem_unitaryGroup`, `reflectionMatrix_commute`,
  `reflectionMatrix_eq_conj_zero_reflection`: properties of the normalized reflections
  `R_k = I - 2 |w̃_k⟩⟨w̃_k|`.
- `prod_reflectionMatrix_eq` & `prod_reflectionMatrix_swapped_eq`: exact synthesis
  `∏_k R_k = |0⟩⟨1| ⊗ U† + |1⟩⟨0| ⊗ U` (and swapped ancilla version `|0⟩⟨1| ⊗ U + |1⟩⟨0| ⊗ U†`).
- `sourceNote_unnormalized_reflection_not_unitary` &
  `sourceNote_reflection_dagger_swap_counterexample`: public counterexamples documenting the
  missing `1/√2` normalization and `T`/`T†` swap in `main.tex:370, 375, 380, 383`.
- `binaryTreeStatePrep_correct` & `parityStatePrep_correct`: exact state preparation of arbitrary
  and parity-symmetric `n`-qubit real unit vectors (repairing the off-by-one upper summation limit
  in `main.tex:405`, with counterexample `sourceNote_stateprep_sum_bound_counterexample`).
- `sum_stateprep_angles`, `statePrepCost_eq`, & `reflectionUnitaryCost_eq`: exact rotation-angle
  count and Toffoli gate-cost identities (`main.tex:418-431`).
-/

public section

namespace Papers.arxiv_2504_15841

open BigOperators Matrix Cslib.Quantum

/-! ### Part 1: Reflection-Based Synthesis (`eq:DVRunitary-reflection`–`eq:reflections`) -/

section ReflectionSynthesis

/-- Normalized reflection vector `|w̃_k⟩ = (1/√2)(|0⟩|k⟩ - |1⟩ U|k⟩)` (`eq:reflections_state`,
`main.tex:375`, normalized to unit length). -/
noncomputable def reflectionState {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    Bool × Fin N → ℂ
  | (false, i) => (if i = k then (1 : ℂ) else 0) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | (true, i) => -(U i k) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)

/-- Swapped-ancilla normalized reflection vector `|w'_k⟩ = (1/√2)(|1⟩|k⟩ - |0⟩ U|k⟩)`, whose
product of reflections realizes `|0⟩⟨1| ⊗ U + |1⟩⟨0| ⊗ U†` (`eq:DVRunitary-reflection`). -/
noncomputable def reflectionStateSwapped {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    Bool × Fin N → ℂ
  | (false, i) => -(U i k) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | (true, i) => (if i = k then (1 : ℂ) else 0) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)

/-- Householder reflection operator `R_k = I - 2 |w̃_k⟩⟨w̃_k|` (`eq:reflections`, `main.tex:380`).
-/
noncomputable def reflectionMatrix {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  1 - (2 : ℂ) • Matrix.vecMulVec (reflectionState U k) (star (reflectionState U k))

/-- Swapped-ancilla reflection operator `R'_k = I - 2 |w'_k⟩⟨w'_k|`. -/
noncomputable def reflectionMatrixSwapped {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  1 - (2 : ℂ) • Matrix.vecMulVec (reflectionStateSwapped U k) (star (reflectionStateSwapped U k))

/-- Block off-diagonal unitary `|0⟩⟨1| ⊗ U† + |1⟩⟨0| ⊗ U` realized by `∏_k R_k`. -/
def dvrUnitarySwap {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.of fun a b ↦
    match a.1, b.1 with
    | false, true => Uᴴ a.2 b.2
    | true, false => U a.2 b.2
    | _, _ => 0

/-- Block off-diagonal unitary `|0⟩⟨1| ⊗ U + |1⟩⟨0| ⊗ U†` (`eq:DVRunitary-reflection`,
`main.tex:370`). -/
def dvrUnitaryPaper {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.of fun a b ↦
    match a.1, b.1 with
    | false, true => U a.2 b.2
    | true, false => Uᴴ a.2 b.2
    | _, _ => 0

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem one_sub_two_smul_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    (1 - (2 : ℂ) • A) * (1 - (2 : ℂ) • B) =
      1 - (2 : ℂ) • A - (2 : ℂ) • B + (4 : ℂ) • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ k : α,
      ((if i = k then (1 : ℂ) else 0) - 2 * A i k) *
        ((if k = j then (1 : ℂ) else 0) - 2 * B k j) =
      (if i = k then (if k = j then (1 : ℂ) else 0) else 0) -
        (if i = k then 2 * B k j else 0) -
        (if k = j then 2 * A i k else 0) +
        4 * (A i k * B k j) := by
    intro k
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Orthonormality of the normalized reflection vectors `{|w̃_k⟩}` for any unitary `U ∈ U(N, ℂ)`.
-/
theorem reflectionState_orthonormal {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (j k : Fin N) :
    star (reflectionState U j) ⬝ᵥ reflectionState U k = if j = k then 1 else 0 := by
  have hUhU : Uᴴ * U = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
    exact hU
  have hUjk : ∑ i : Fin N, star (U i j) * U i k = if j = k then 1 else 0 := by
    have h := congrFun (congrFun hUhU j) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply, reflectionState]
  have hstar_s : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  have hfalse :
      ∑ i : Fin N,
        star ((if i = j then (1 : ℂ) else 0) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          ((if i = k then (1 : ℂ) else 0) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) =
      (if j = k then (1 : ℂ) else 0) * (2 : ℂ)⁻¹ := by
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, one_mul, hstar_s]
      by_cases hjk : j = k
      · subst hjk; simp [inv_sqrt_two_mul_self]
      · simp [hjk]
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have htrue :
      ∑ i : Fin N,
        star (-(U i j) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (-(U i k) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) =
      (if j = k then (1 : ℂ) else 0) * (2 : ℂ)⁻¹ := by
    have hterm : ∀ i : Fin N,
        star (-(U i j) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (-(U i k) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) =
        (star (U i j) * U i k) * (2 : ℂ)⁻¹ := by
      intro i
      rw [star_mul, star_neg, hstar_s]
      calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (-star (U i j)) *
            (-(U i k) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
          = (star (U i j) * U i k) *
              (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by ring
        _ = (star (U i j) * U i k) * (2 : ℂ)⁻¹ := by rw [inv_sqrt_two_mul_self]
    simp_rw [hterm, ← Finset.sum_mul, hUjk]
  rw [hfalse, htrue]
  by_cases hjk : j = k
  · subst hjk; simp only [ite_true, one_mul]; norm_num
  · simp [hjk]

private theorem vecMulVec_mul_vecMulVec {α : Type*} [Fintype α]
    (u₁ v₁ u₂ v₂ : α → ℂ) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      (v₁ ⬝ᵥ u₂) • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Each reflection matrix `R_k` is Hermitian (`R_k† = R_k`). -/
theorem reflectionMatrix_isHermitian {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    (reflectionMatrix U k)ᴴ = reflectionMatrix U k := by
  ext i j
  simp only [reflectionMatrix, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_sub, star_mul,
    star_star, star_ofNat]
  by_cases h : i = j
  · subst h; simp [mul_comm]
  · simp [h, Ne.symm h, mul_comm]

/-- Each reflection matrix `R_k` is an involution (`R_k² = I`). -/
theorem reflectionMatrix_mul_self {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (k : Fin N) :
    reflectionMatrix U k * reflectionMatrix U k = 1 := by
  set P := Matrix.vecMulVec (reflectionState U k) (star (reflectionState U k))
  have hP2 : P * P = P := by
    change Matrix.vecMulVec (reflectionState U k) (star (reflectionState U k)) *
        Matrix.vecMulVec (reflectionState U k) (star (reflectionState U k)) = P
    rw [vecMulVec_mul_vecMulVec, reflectionState_orthonormal hU k k]
    simp [P]
  change (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1
  rw [one_sub_two_smul_mul, hP2]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Each reflection matrix `R_k` is unitary (`R_k ∈ U(2N, ℂ)`). -/
theorem reflectionMatrix_mem_unitaryGroup {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (k : Fin N) :
    reflectionMatrix U k ∈ Matrix.unitaryGroup (Bool × Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, reflectionMatrix_isHermitian]
  exact reflectionMatrix_mul_self hU k

/-- Distinct reflection matrices `R_j` and `R_k` pairwise commute (`main.tex:383`). -/
theorem reflectionMatrix_commute {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (j k : Fin N) :
    Commute (reflectionMatrix U j) (reflectionMatrix U k) := by
  by_cases hjk : j = k
  · subst hjk; exact Commute.refl _
  · simp only [Commute, SemiconjBy, reflectionMatrix]
    set Pj := Matrix.vecMulVec (reflectionState U j) (star (reflectionState U j))
    set Pk := Matrix.vecMulVec (reflectionState U k) (star (reflectionState U k))
    have hjk0 : Pj * Pk = 0 := by
      rw [vecMulVec_mul_vecMulVec, reflectionState_orthonormal hU j k]
      simp [hjk]
    have hkj0 : Pk * Pj = 0 := by
      rw [vecMulVec_mul_vecMulVec, reflectionState_orthonormal hU k j]
      simp [Ne.symm hjk]
    rw [one_sub_two_smul_mul, one_sub_two_smul_mul, hjk0, hkj0]
    abel

/-- Conjugation factorization of a single reflection (`main.tex:428`):
if `Uk ∈ U(2N, ℂ)` prepares `|w̃_k⟩` from a basis state `z₀` (i.e. `Uk *ᵥ Pi.single z₀ 1 = w̃_k`),
then `R_k = Uk * (I - 2 |z₀⟩⟨z₀|) * Uk†`. -/
theorem reflectionMatrix_eq_conj_zero_reflection {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (k : Fin N) (z₀ : Bool × Fin N)
    {Uk : Matrix (Bool × Fin N) (Bool × Fin N) ℂ}
    (hUk : Uk ∈ Matrix.unitaryGroup (Bool × Fin N) ℂ)
    (hprep : Uk *ᵥ Pi.single z₀ 1 = reflectionState U k) :
    reflectionMatrix U k =
      Uk * (1 - (2 : ℂ) • Matrix.vecMulVec (Pi.single z₀ (1 : ℂ)) (Pi.single z₀ (1 : ℂ))) *
        Ukᴴ := by
  have hUkUkH : Uk * Ukᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hUk
    exact hUk
  have hcol : ∀ i, Uk i z₀ = reflectionState U k i := by
    intro i
    have hi := congrFun hprep i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hmid : Uk * Matrix.vecMulVec (Pi.single z₀ (1 : ℂ)) (Pi.single z₀ (1 : ℂ)) * Ukᴴ =
      Matrix.vecMulVec (reflectionState U k) (star (reflectionState U k)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Pi.single_apply, Pi.star_apply]
    rw [Finset.sum_eq_single z₀]
    · rw [Finset.sum_eq_single z₀]
      · simp [hcol i, hcol j]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ z₀) h
  symm
  calc Uk * (1 - (2 : ℂ) • Matrix.vecMulVec (Pi.single z₀ 1) (Pi.single z₀ 1)) * Ukᴴ
      = Uk * Ukᴴ -
          (2 : ℂ) • (Uk * Matrix.vecMulVec (Pi.single z₀ 1) (Pi.single z₀ 1) * Ukᴴ) := by
        simp [mul_sub, sub_mul]
    _ = reflectionMatrix U k := by
        rw [hUkUkH, hmid]
        rfl

private theorem list_prod_reflectionMatrix {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∀ (l : List (Fin N)), l.Nodup →
      (l.map (reflectionMatrix U)).prod =
        1 - (2 : ℂ) • (l.map fun k ↦
          Matrix.vecMulVec (reflectionState U k) (star (reflectionState U k))).sum
  | [], _ => by simp
  | k :: ks, hnd => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hknot, hks⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [list_prod_reflectionMatrix hU ks hks]
    set Pk := Matrix.vecMulVec (reflectionState U k) (star (reflectionState U k))
    set S := (ks.map fun j ↦
      Matrix.vecMulVec (reflectionState U j) (star (reflectionState U j))).sum
    have hPkS : Pk * S = 0 := by
      have hmul : ∀ m : List (Fin N), (∀ j ∈ m, k ≠ j) →
          Pk * (m.map fun j ↦
            Matrix.vecMulVec (reflectionState U j) (star (reflectionState U j))).sum = 0 := by
        intro m hm
        induction m with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          have hkj : k ≠ j := hm j (List.mem_cons_self ..)
          have h0 : Pk *
              Matrix.vecMulVec (reflectionState U j) (star (reflectionState U j)) = 0 := by
            rw [vecMulVec_mul_vecMulVec, reflectionState_orthonormal hU k j]
            simp [hkj]
          rw [h0, zero_add]
          exact ih fun r hr ↦ hm r (List.mem_cons_of_mem j hr)
      exact hmul ks (fun j hj hEq ↦ hknot (hEq ▸ hj))
    change (1 - (2 : ℂ) • Pk) * (1 - (2 : ℂ) • S) = 1 - (2 : ℂ) • (Pk + S)
    rw [one_sub_two_smul_mul, hPkS, smul_zero, add_zero, smul_add]
    abel

private theorem list_sum_map_finRange {M : Type*} [AddCommMonoid M] (N : ℕ) (f : Fin N → M) :
    ((List.finRange N).map f).sum = ∑ k : Fin N, f k := by
  have h1 : (Finset.univ : Finset (Fin N)) = (List.finRange N).toFinset := by
    ext x; simp
  rw [h1, List.sum_toFinset _ (List.nodup_finRange N)]

/-- Main Reflection Synthesis Theorem (`main.tex:370-383`, repaired for `T`/`T†` and `1/√2`
normalization): for any unitary `U ∈ U(N, ℂ)`, the product of the `N` commuting reflections
`R_k = I - 2 |w̃_k⟩⟨w̃_k|` equals `|0⟩⟨1| ⊗ U† + |1⟩⟨0| ⊗ U`. -/
theorem prod_reflectionMatrix_eq {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ((List.finRange N).map (reflectionMatrix U)).prod = dvrUnitarySwap U := by
  rw [list_prod_reflectionMatrix hU (List.finRange N) (List.nodup_finRange N),
    list_sum_map_finRange]
  have hUUh : U * Uᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
    exact hU
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, dvrUnitarySwap, Matrix.of_apply]
  have hstar_s : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  cases b₁ <;> cases b₂
  · have hterm : ∀ k : Fin N,
        reflectionState U k (false, i) * star (reflectionState U k (false, j)) =
          (if k = i then (if i = j then (1 : ℂ) else 0) else 0) * (2 : ℂ)⁻¹ := by
      intro k
      simp only [reflectionState, star_mul, hstar_s]
      by_cases hki : k = i
      · subst hki
        by_cases hij : k = j
        · subst hij; simp [inv_sqrt_two_mul_self]
        · simp [hij, Ne.symm hij]
      · simp [hki, Ne.symm hki]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · have hterm : ∀ k : Fin N,
        reflectionState U k (false, i) * star (reflectionState U k (true, j)) =
          if k = i then -star (U j i) * (2 : ℂ)⁻¹ else 0 := by
      intro k
      simp only [reflectionState, star_mul, star_neg, hstar_s]
      by_cases hki : k = i
      · subst hki
        simp only [ite_true, one_mul]
        calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * -star (U j k))
            = -star (U j k) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by ring
          _ = -star (U j k) * (2 : ℂ)⁻¹ := by rw [inv_sqrt_two_mul_self]
      · simp [hki, Ne.symm hki]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, ite_false, zero_sub,
      Matrix.conjTranspose_apply]
    ring
  · have hterm : ∀ k : Fin N,
        reflectionState U k (true, i) * star (reflectionState U k (false, j)) =
          if k = j then -(U i j) * (2 : ℂ)⁻¹ else 0 := by
      intro k
      simp only [reflectionState, star_mul, hstar_s]
      by_cases hkj : k = j
      · subst hkj
        simp only [ite_true, star_one, mul_one]
        calc -(U i k) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
            = -(U i k) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by ring
          _ = -(U i k) * (2 : ℂ)⁻¹ := by rw [inv_sqrt_two_mul_self]
      · simp [hkj, Ne.symm hkj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, ite_false, zero_sub]
    ring
  · have hterm : ∀ k : Fin N,
        reflectionState U k (true, i) * star (reflectionState U k (true, j)) =
          (U i k * star (U j k)) * (2 : ℂ)⁻¹ := by
      intro k
      simp only [reflectionState, star_mul, star_neg, hstar_s]
      calc -(U i k) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * -star (U j k))
          = (U i k * star (U j k)) *
              (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by ring
        _ = (U i k * star (U j k)) * (2 : ℂ)⁻¹ := by rw [inv_sqrt_two_mul_self]
    simp_rw [hterm, ← Finset.sum_mul]
    have hUU : ∑ k : Fin N, U i k * star (U j k) = if i = j then 1 else 0 := by
      have h := congrFun (congrFun hUUh i) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [hUU]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- Swapped-ancilla Reflection Synthesis Theorem: using `|w'_k⟩ = (1/√2)(|1⟩|k⟩ - |0⟩ U|k⟩)`
gives `∏_k R'_k = |0⟩⟨1| ⊗ U + |1⟩⟨0| ⊗ U†` (`eq:DVRunitary-reflection`, `main.tex:370`). -/
theorem prod_reflectionMatrix_swapped_eq {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ((List.finRange N).map (reflectionMatrixSwapped U)).prod = dvrUnitaryPaper U := by
  let swapAnc : Equiv.Perm (Bool × Fin N) :=
    { toFun := fun s ↦ (!s.1, s.2)
      invFun := fun s ↦ (!s.1, s.2)
      left_inv := fun ⟨b, i⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨b, i⟩ ↦ by cases b <;> rfl }
  let S : Matrix (Bool × Fin N) (Bool × Fin N) ℂ := (permUnitary swapAnc : Matrix _ _ ℂ)
  have hswap_invol : ∀ a, swapAnc (swapAnc a) = a := fun ⟨b, i⟩ ↦ by cases b <;> rfl
  have hS_inv : S * S = 1 := by
    have hsq : swapAnc.trans swapAnc = Equiv.refl _ := by
      ext ⟨b, i⟩ <;> cases b <;> rfl
    have h := permUnitary_trans swapAnc swapAnc
    rw [hsq] at h
    have h1 : permUnitary (Equiv.refl (Bool × Fin N)) = 1 := by
      apply Subtype.ext
      ext x y
      change (permUnitary (Equiv.refl (Bool × Fin N)) : Matrix _ _ ℂ) x y = (1 : Matrix _ _ ℂ) x y
      simp only [permUnitary_apply, Equiv.refl_apply, Matrix.one_apply]
      by_cases hxy : x = y <;> simp [hxy]
    rw [h1] at h
    exact congrArg Subtype.val h.symm
  have hS_mul_S : ∀ (M : Matrix (Bool × Fin N) (Bool × Fin N) ℂ) (a b : Bool × Fin N),
      (S * M * S) a b = M (swapAnc a) (swapAnc b) := by
    intro M a b
    simp only [S, Matrix.mul_apply, permUnitary_apply]
    rw [Finset.sum_eq_single (swapAnc b)]
    · rw [Finset.sum_eq_single (swapAnc a)]
      · simp [hswap_invol]
      · intro x _ hx
        have hne : a ≠ swapAnc x := fun heq ↦ hx (by rw [heq, hswap_invol])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconj : ∀ k : Fin N, reflectionMatrixSwapped U k = S * reflectionMatrix U k * S := by
    intro k
    ext a b
    rw [hS_mul_S]
    have hSw : ∀ z, reflectionStateSwapped U k z = reflectionState U k (swapAnc z) := by
      rintro ⟨b, idx⟩; cases b <;> rfl
    simp only [reflectionMatrixSwapped, reflectionMatrix, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, hSw,
      swapAnc.injective.eq_iff]
  have hlist : ∀ l : List (Fin N),
      (l.map (reflectionMatrixSwapped U)).prod =
        S * (l.map (reflectionMatrix U)).prod * S := by
    intro l
    induction l with
    | nil => simp [hS_inv]
    | cons k ks ih =>
      simp only [List.map_cons, List.prod_cons, hconj k, ih]
      calc S * reflectionMatrix U k * S * (S * (ks.map (reflectionMatrix U)).prod * S)
          = S * reflectionMatrix U k * (S * S) * (ks.map (reflectionMatrix U)).prod * S := by
            simp [Matrix.mul_assoc]
        _ = S * (reflectionMatrix U k * (ks.map (reflectionMatrix U)).prod) * S := by
            rw [hS_inv]; simp [Matrix.mul_assoc]
  rw [hlist, prod_reflectionMatrix_eq hU]
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [hS_mul_S]
  cases b₁ <;> cases b₂ <;> rfl

/-- Source note disproof 1 (`main.tex:375, 380`): with the unnormalized vector
`w_k = |0⟩|k⟩ - |1⟩ U|k⟩` (`‖w_k‖² = 2`), the matrix `R_raw = I - 2 |w_k⟩⟨w_k|` satisfies
`R_raw w_k = -3 w_k`, and hence is not unitary (`R_raw ∉ U(2N, ℂ)`). -/
theorem sourceNote_unnormalized_reflection_not_unitary {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (k : Fin N) :
    let w : Bool × Fin N → ℂ := fun a ↦ (Real.sqrt 2 : ℂ) * reflectionState U k a
    let Rraw := 1 - (2 : ℂ) • Matrix.vecMulVec w (star w)
    star w ⬝ᵥ w = 2 ∧ Rraw *ᵥ w = (-3 : ℂ) • w ∧
      Rraw ∉ Matrix.unitaryGroup (Bool × Fin N) ℂ := by
  intro w Rraw
  have hnorm : star w ⬝ᵥ w = 2 := by
    have horth := reflectionState_orthonormal hU k k
    simp only [ite_true] at horth
    have hsq : star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc star w ⬝ᵥ w
        = ∑ a : Bool × Fin N,
            (star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
              (star (reflectionState U k a) * reflectionState U k a) := by
          simp only [dotProduct, Pi.star_apply, w, star_mul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = 2 * (star (reflectionState U k) ⬝ᵥ reflectionState U k) := by
          rw [hsq, ← Finset.mul_sum]; rfl
      _ = 2 := by rw [horth, mul_one]
  have heig : Rraw *ᵥ w = (-3 : ℂ) • w := by
    ext a
    simp only [Rraw, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hsum : ∑ b : Bool × Fin N, 2 * (w a * star w b) * w b = 2 * w a * (star w ⬝ᵥ w) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum, hnorm]
    ring
  refine ⟨hnorm, heig, ?_⟩
  intro hmem
  have hRHR : Rrawᴴ * Rraw = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
    exact hmem
  have hRherm : Rrawᴴ = Rraw := by
    ext i j
    simp only [Rraw, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_sub, star_mul,
      star_star, star_ofNat]
    by_cases h : i = j
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h, mul_comm]
  rw [hRherm] at hRHR
  have hsq_act : (Rraw * Rraw) *ᵥ w = (9 : ℂ) • w := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul]
    norm_num
  rw [hRHR, Matrix.one_mulVec] at hsq_act
  have h0 : (8 : ℂ) • w = 0 := by
    ext a
    have ha := congrFun hsq_act a
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha ⊢
    linear_combination -ha
  have hw0 : w = 0 := by
    ext a
    have ha := congrFun h0 a
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
    exact (mul_eq_zero.mp ha).resolve_left (by norm_num)
  rw [hw0] at hnorm
  simp at hnorm

/-- Source note disproof 2 (`main.tex:370, 383`): on the concrete `2 × 2` Gauss–Legendre DVR
matrix `T₂ = (1/√2) * [[1, -1], [1, 1]] ∈ U(2, ℂ)`, `∏_k R_k = |0⟩⟨1| ⊗ T₂† + |1⟩⟨0| ⊗ T₂`
strictly differs from the expression `|0⟩⟨1| ⊗ T₂ + |1⟩⟨0| ⊗ T₂†` written in
`eq:DVRunitary-reflection` (`main.tex:370`). -/
theorem sourceNote_reflection_dagger_swap_counterexample :
    let T2 : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        (if i = 0 ∧ j = 1 then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    T2 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      ((List.finRange 2).map (reflectionMatrix T2)).prod ≠ dvrUnitaryPaper T2 := by
  intro T2
  have hU : T2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        inv_sqrt_two_mul_self]
    norm_num
  refine ⟨hU, ?_⟩
  rw [prod_reflectionMatrix_eq hU]
  intro heq
  have hentry := congrFun (congrFun heq (false, 0)) (true, 1)
  simp only [dvrUnitarySwap, dvrUnitaryPaper, Matrix.of_apply, Matrix.conjTranspose_apply, T2]
    at hentry
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  simp only [h10, false_and, ite_false, one_mul, and_self, ite_true, neg_mul,
    Complex.star_def, map_inv₀, Complex.conj_ofReal] at hentry
  have hne : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hzero : (2 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 0 := by linear_combination hentry
  exact hne ((mul_eq_zero.mp hzero).resolve_left (by norm_num))

end ReflectionSynthesis

/-! ### Part 2: Binary-Tree State Preparation, Parity Folding & Gate Costs -/

section StatePreparation

/-- Strict sign function `σ(x) ∈ {-1, 1}` assigning `+1` to `x ≥ 0` and `-1` to `x < 0`
(making the relative-sign tree of `main.tex:411` exact even at zero entries). -/
noncomputable def strictSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- `strictSign x ^ 2 = 1`. -/
theorem strictSign_sq (x : ℝ) : strictSign x ^ 2 = 1 := by
  simp only [strictSign]
  split_ifs <;> norm_num

/-- `strictSign x * |x| = x`. -/
theorem strictSign_mul_abs (x : ℝ) : strictSign x * |x| = x := by
  simp only [strictSign]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h
    rw [abs_of_neg h]
    ring

/-- Squared norm of the `l`-th dyadic block at tree depth `t` for an `n`-qubit vector
`v : Fin (2 ^ n) → ℝ` (repairing the upper summation index in `main.tex:405` from `2^{-t} N` to
`2^{-t} N - 1`). -/
def blockNormSq (n : ℕ) (v : Fin (2 ^ n) → ℝ) (t l : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (2 ^ (n - t)),
    if h : l * 2 ^ (n - t) + s < 2 ^ n then (v ⟨l * 2 ^ (n - t) + s, h⟩) ^ 2 else 0

/-- Nonnegativity of `blockNormSq`. -/
theorem blockNormSq_nonneg (n : ℕ) (v : Fin (2 ^ n) → ℝ) (t l : ℕ) :
    0 ≤ blockNormSq n v t l := by
  refine Finset.sum_nonneg fun s _ ↦ ?_
  split_ifs <;> positivity

/-- Dyadic splitting identity:
`blockNormSq t l = blockNormSq (t + 1) (2 l) + blockNormSq (t + 1) (2 l + 1)`. -/
theorem blockNormSq_split (n : ℕ) (v : Fin (2 ^ n) → ℝ) {t : ℕ} (ht : t < n) (l : ℕ) :
    blockNormSq n v t l =
      blockNormSq n v (t + 1) (2 * l) + blockNormSq n v (t + 1) (2 * l + 1) := by
  have hexp : 2 ^ (n - t) = 2 ^ (n - (t + 1)) + 2 ^ (n - (t + 1)) := by
    have hsub : n - t = (n - (t + 1)) + 1 := by omega
    rw [hsub, pow_succ, mul_two]
  simp only [blockNormSq]
  rw [hexp, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hidx : l * (2 ^ (n - (t + 1)) + 2 ^ (n - (t + 1))) + s =
        2 * l * 2 ^ (n - (t + 1)) + s := by ring
    simp only [hidx]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hidx : l * (2 ^ (n - (t + 1)) + 2 ^ (n - (t + 1))) + (2 ^ (n - (t + 1)) + s) =
        (2 * l + 1) * 2 ^ (n - (t + 1)) + s := by ring
    simp only [hidx]

/-- At root `t = 0`, `blockNormSq n v 0 0 = ∑ p, v p ^ 2`. -/
theorem blockNormSq_zero (n : ℕ) (v : Fin (2 ^ n) → ℝ) :
    blockNormSq n v 0 0 = ∑ p : Fin (2 ^ n), (v p) ^ 2 := by
  simp only [blockNormSq, Nat.sub_zero, zero_mul, zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun s ↦ if h : s < 2 ^ n then (v ⟨s, h⟩) ^ 2 else 0)]
  refine Finset.sum_congr rfl fun p _ ↦ by simp

/-- At leaves `t = n`, `blockNormSq n v n p.1 = (v p) ^ 2`. -/
theorem blockNormSq_leaf (n : ℕ) (v : Fin (2 ^ n) → ℝ) (p : Fin (2 ^ n)) :
    blockNormSq n v n p.1 = (v p) ^ 2 := by
  simp [blockNormSq, p.2]

/-- Source note counterexample (`main.tex:405`): the denominator sum `∑_{s=0}^{2^{-t} N}` in
`main.tex:405` includes `2^{-t} N + 1` terms instead of `2^{-t} N`; at `N = 4, t = 1, l = 0`,
for the unit vector `v = (1/2, 1/2, 1/2, 1/2)`, the true block-norm ratio `cos² φ₀` is `1/2`,
whereas summing `s = 0..2` gives `3/4` in the denominator and ratio `1/3 ≠ 1/2`. -/
theorem sourceNote_stateprep_sum_bound_counterexample :
    let v : ℕ → ℝ := fun _ ↦ (1 : ℝ) / 2
    let num := ∑ s ∈ Finset.range 1, (v s) ^ 2
    let denTrue := ∑ s ∈ Finset.range 2, (v s) ^ 2
    let denPaper := ∑ s ∈ Finset.range 3, (v s) ^ 2
    num / denTrue = 1 / 2 ∧ num / denPaper = 1 / 3 ∧ num / denTrue ≠ num / denPaper := by
  norm_num [Finset.sum_range_succ]

/-- Rotation angle `φ_{t, l}` (`main.tex:405, 409`) satisfying
`cos² φ = B_L / (B_L + B_R)` and `sin² φ = B_R / (B_L + B_R)`. -/
noncomputable def treeAngle (n : ℕ) (v : Fin (2 ^ n) → ℝ) (t l : ℕ) : ℝ :=
  if blockNormSq n v t l = 0 then 0
  else Real.arccos (Real.sqrt (blockNormSq n v (t + 1) (2 * l) / blockNormSq n v t l))

/-- Relative phase sign `∈ {-1, +1}` between the left and right child representatives
(`main.tex:411`). -/
noncomputable def treeRelSign (n : ℕ) (v : Fin (2 ^ n) → ℝ) (t l : ℕ) : ℝ :=
  let sL := if h : l * 2 ^ (n - t) < 2 ^ n then
    strictSign (v ⟨l * 2 ^ (n - t), h⟩) else 1
  let sR := if h : (2 * l + 1) * 2 ^ (n - (t + 1)) < 2 ^ n then
    strictSign (v ⟨(2 * l + 1) * 2 ^ (n - (t + 1)), h⟩) else 1
  sL * sR

/-- Cosine identity for `treeAngle` when `blockNormSq n v t l ≠ 0`. -/
theorem cos_treeAngle {n : ℕ} (v : Fin (2 ^ n) → ℝ) {t : ℕ} (ht : t < n) (l : ℕ)
    (hne : blockNormSq n v t l ≠ 0) :
    Real.cos (treeAngle n v t l) =
      Real.sqrt (blockNormSq n v (t + 1) (2 * l) / blockNormSq n v t l) := by
  have hpos : 0 < blockNormSq n v t l :=
    lt_of_le_of_ne (blockNormSq_nonneg n v t l) hne.symm
  have hL : 0 ≤ blockNormSq n v (t + 1) (2 * l) := blockNormSq_nonneg n v (t + 1) (2 * l)
  have hR : 0 ≤ blockNormSq n v (t + 1) (2 * l + 1) := blockNormSq_nonneg n v (t + 1) (2 * l + 1)
  have hle : blockNormSq n v (t + 1) (2 * l) / blockNormSq n v t l ≤ 1 := by
    rw [div_le_one hpos, blockNormSq_split n v ht l]
    linarith
  have hsq_le : Real.sqrt (blockNormSq n v (t + 1) (2 * l) / blockNormSq n v t l) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hle
  simp only [treeAngle, hne, ite_false]
  exact Real.cos_arccos (by linarith [Real.sqrt_nonneg (blockNormSq n v (t + 1) (2 * l) /
    blockNormSq n v t l)]) hsq_le

/-- Sine identity for `treeAngle` when `blockNormSq n v t l ≠ 0`. -/
theorem sin_treeAngle {n : ℕ} (v : Fin (2 ^ n) → ℝ) {t : ℕ} (ht : t < n) (l : ℕ)
    (hne : blockNormSq n v t l ≠ 0) :
    Real.sin (treeAngle n v t l) =
      Real.sqrt (blockNormSq n v (t + 1) (2 * l + 1) / blockNormSq n v t l) := by
  have hpos : 0 < blockNormSq n v t l :=
    lt_of_le_of_ne (blockNormSq_nonneg n v t l) hne.symm
  have hL : 0 ≤ blockNormSq n v (t + 1) (2 * l) := blockNormSq_nonneg n v (t + 1) (2 * l)
  have hR : 0 ≤ blockNormSq n v (t + 1) (2 * l + 1) := blockNormSq_nonneg n v (t + 1) (2 * l + 1)
  have hcos := cos_treeAngle v ht l hne
  have hsin_nonneg : 0 ≤ Real.sin (treeAngle n v t l) := by
    simp only [treeAngle, hne, ite_false]
    exact Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsq : Real.sin (treeAngle n v t l) ^ 2 =
      blockNormSq n v (t + 1) (2 * l + 1) / blockNormSq n v t l := by
    have h1 := Real.sin_sq_add_cos_sq (treeAngle n v t l)
    rw [hcos, Real.sq_sqrt (div_nonneg hL hpos.le)] at h1
    have hsp := blockNormSq_split n v ht l
    have hsum : blockNormSq n v (t + 1) (2 * l) / blockNormSq n v t l +
        blockNormSq n v (t + 1) (2 * l + 1) / blockNormSq n v t l = 1 := by
      rw [← add_div, ← hsp, div_self hpos.ne']
    linarith
  rw [← Real.sqrt_sq hsin_nonneg, hsq]

/-- Exact level-`t` controlled-rotation + controlled-`Z` unitary `V^{(t)}` (`main.tex:409-411`) on
`Fin (2 ^ n)`. -/
noncomputable def levelPrepMatrix (n : ℕ) (v : Fin (2 ^ n) → ℝ) (t : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun y x ↦
    let step := 2 ^ (n - (t + 1))
    let l := x.1 / (2 * step)
    let rem := x.1 % (2 * step)
    let φ := treeAngle n v t l
    let s := treeRelSign n v t l
    if rem = 0 then
      if y.1 = x.1 then (Real.cos φ : ℂ)
      else if y.1 = x.1 + step then ((s * Real.sin φ : ℝ) : ℂ)
      else 0
    else if rem = step then
      if y.1 = x.1 - step then ((-(s * Real.sin φ) : ℝ) : ℂ)
      else if y.1 = x.1 then (Real.cos φ : ℂ)
      else 0
    else
      if y = x then 1 else 0

private theorem levelPrepMatrix_apply_zero (n : ℕ) (v : Fin (2 ^ n) → ℝ) (t : ℕ)
    (y x : Fin (2 ^ n)) (hx : x.1 % (2 * 2 ^ (n - (t + 1))) = 0) :
    levelPrepMatrix n v t y x =
      if y.1 = x.1 then (Real.cos (treeAngle n v t (x.1 / (2 * 2 ^ (n - (t + 1))))) : ℂ)
      else if y.1 = x.1 + 2 ^ (n - (t + 1)) then
        ((treeRelSign n v t (x.1 / (2 * 2 ^ (n - (t + 1)))) *
          Real.sin (treeAngle n v t (x.1 / (2 * 2 ^ (n - (t + 1))))) : ℝ) : ℂ)
      else 0 := by
  simp [levelPrepMatrix, hx]

private theorem levelPrepMatrix_apply_step (n : ℕ) (v : Fin (2 ^ n) → ℝ) (t : ℕ)
    (y x : Fin (2 ^ n)) (hx : x.1 % (2 * 2 ^ (n - (t + 1))) = 2 ^ (n - (t + 1))) :
    levelPrepMatrix n v t y x =
      if y.1 = x.1 - 2 ^ (n - (t + 1)) then
        ((-(treeRelSign n v t (x.1 / (2 * 2 ^ (n - (t + 1)))) *
          Real.sin (treeAngle n v t (x.1 / (2 * 2 ^ (n - (t + 1)))))) : ℝ) : ℂ)
      else if y.1 = x.1 then (Real.cos (treeAngle n v t (x.1 / (2 * 2 ^ (n - (t + 1))))) : ℂ)
      else 0 := by
  simp [levelPrepMatrix, hx]

private theorem levelPrepMatrix_apply_other (n : ℕ) (v : Fin (2 ^ n) → ℝ) (t : ℕ)
    (y x : Fin (2 ^ n)) (hx0 : x.1 % (2 * 2 ^ (n - (t + 1))) ≠ 0)
    (hxs : x.1 % (2 * 2 ^ (n - (t + 1))) ≠ 2 ^ (n - (t + 1))) :
    levelPrepMatrix n v t y x = if y = x then 1 else 0 := by
  simp [levelPrepMatrix, hx0, hxs]

private theorem mod_two_mul_add_step {a s : ℕ} (hs : 0 < s) (ha : a % (2 * s) = 0) :
    (a + s) % (2 * s) = s := by
  have hmul : a = (2 * s) * (a / (2 * s)) := by
    have := Nat.div_add_mod a (2 * s); omega
  rw [hmul, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mod_two_mul_sub_step {a s : ℕ} (ha : a % (2 * s) = s) :
    s ≤ a ∧ (a - s) % (2 * s) = 0 := by
  have hdiv := Nat.div_add_mod a (2 * s)
  have hge : s ≤ a := by omega
  have hsub : a - s = (2 * s) * (a / (2 * s)) := by omega
  exact ⟨hge, by rw [hsub, Nat.mul_mod_right]⟩

private theorem div_two_mul_add_step {a s : ℕ} (hs : 0 < s) (ha : a % (2 * s) = 0) :
    (a + s) / (2 * s) = a / (2 * s) := by
  let q := a / (2 * s)
  have hmul : a = (2 * s) * q := by
    have := Nat.div_add_mod a (2 * s); dsimp only [q]; omega
  calc (a + s) / (2 * s)
      = ((2 * s) * q + s) / (2 * s) := by rw [hmul]
    _ = q + s / (2 * s) := Nat.mul_add_div (by omega) q s
    _ = q := by rw [Nat.div_eq_of_lt (by omega), add_zero]

private theorem mod_step_of_mod_two_mul_zero {a s : ℕ} (ha : a % (2 * s) = 0) :
    a % s = 0 := by
  have hmul : a = (2 * s) * (a / (2 * s)) := by
    have := Nat.div_add_mod a (2 * s); omega
  have hmul' : a = s * (2 * (a / (2 * s))) := by linarith
  rw [hmul', Nat.mul_mod_right]

private theorem mod_step_of_mod_two_mul_step {a s : ℕ} (ha : a % (2 * s) = s) :
    a % s = 0 := by
  have hdiv := Nat.div_add_mod a (2 * s)
  have hmul : a = s * (2 * (a / (2 * s)) + 1) := by linarith
  rw [hmul, Nat.mul_mod_right]

private theorem div_step_of_mod_two_mul_zero {a s : ℕ} (hs : 0 < s) (ha : a % (2 * s) = 0) :
    a / s = 2 * (a / (2 * s)) := by
  let q := a / (2 * s)
  have hmul : a = (2 * s) * q := by
    have := Nat.div_add_mod a (2 * s); dsimp only [q]; omega
  have hmul' : a = (2 * q) * s := by linarith
  calc a / s = ((2 * q) * s) / s := by rw [hmul']
    _ = 2 * q := Nat.mul_div_cancel _ hs

private theorem mod_step_ne_zero_of_other {a s : ℕ} (h0 : a % (2 * s) ≠ 0)
    (hs : a % (2 * s) ≠ s) : a % s ≠ 0 := by
  intro hmod
  have h1 : a = s * (a / s) := by
    have := Nat.div_add_mod a s; omega
  rcases Nat.even_or_odd (a / s) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2 : a = (2 * s) * k := by nlinarith
    exact h0 (by rw [h2, Nat.mul_mod_right])
  · have h2 : a = (2 * s) * k + s := by nlinarith
    have hspos : 0 < s := by
      by_contra hle
      have hs0 : s = 0 := by omega
      subst hs0; simp at hmod; omega
    exact hs (by rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])

/-- Each level-`t` binary-tree state preparation matrix is unitary (`V^{(t)} ∈ U(2^n, ℂ)`). -/
theorem levelPrepMatrix_mem_unitaryGroup {n : ℕ} (v : Fin (2 ^ n) → ℝ) {t : ℕ} (ht : t < n) :
    levelPrepMatrix n v t ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  set step := 2 ^ (n - (t + 1)) with hstep
  have hstep_pos : 0 < step := pow_pos (by norm_num) _
  have h2step_dvd : 2 * step ∣ 2 ^ n := by
    have hpow : 2 * step = 2 ^ (n - t) := by
      have : n - t = (n - (t + 1)) + 1 := by omega
      rw [hstep, this, pow_succ']
    rw [hpow]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hzero : ∀ y x : Fin (2 ^ n), x.1 % (2 * step) = 0 →
      levelPrepMatrix n v t y x =
        if y.1 = x.1 then (Real.cos (treeAngle n v t (x.1 / (2 * step))) : ℂ)
        else if y.1 = x.1 + step then
          ((treeRelSign n v t (x.1 / (2 * step)) *
            Real.sin (treeAngle n v t (x.1 / (2 * step))) : ℝ) : ℂ)
        else 0 := fun y x hx ↦ by
    simpa only [← hstep] using levelPrepMatrix_apply_zero n v t y x (by rwa [← hstep])
  have hst : ∀ y x : Fin (2 ^ n), x.1 % (2 * step) = step →
      levelPrepMatrix n v t y x =
        if y.1 = x.1 - step then
          ((-(treeRelSign n v t (x.1 / (2 * step)) *
            Real.sin (treeAngle n v t (x.1 / (2 * step)))) : ℝ) : ℂ)
        else if y.1 = x.1 then (Real.cos (treeAngle n v t (x.1 / (2 * step))) : ℂ)
        else 0 := fun y x hx ↦ by
    simpa only [← hstep] using levelPrepMatrix_apply_step n v t y x (by rwa [← hstep])
  have hoth : ∀ y x : Fin (2 ^ n), x.1 % (2 * step) ≠ 0 → x.1 % (2 * step) ≠ step →
      levelPrepMatrix n v t y x = if y = x then 1 else 0 := fun y x h0 hs ↦
    levelPrepMatrix_apply_other n v t y x (by rwa [← hstep]) (by rwa [← hstep])
  have hrem_bound : ∀ x : Fin (2 ^ n), x.1 % (2 * step) = 0 → x.1 + step < 2 ^ n := by
    intro x hrem
    rcases h2step_dvd with ⟨q, hq⟩
    have hxlt : x.1 < (2 * step) * q := hq ▸ x.2
    have hdiv : x.1 / (2 * step) < q := Nat.div_lt_of_lt_mul (by linarith)
    have hmul : x.1 = (2 * step) * (x.1 / (2 * step)) := by
      have := Nat.div_add_mod x.1 (2 * step)
      omega
    have hle : (2 * step) * (x.1 / (2 * step) + 1) ≤ (2 * step) * q :=
      Nat.mul_le_mul_left _ hdiv
    nlinarith
  have hs_sq : ∀ l, (treeRelSign n v t l) ^ 2 = 1 := by
    intro l
    simp only [treeRelSign, mul_pow]
    split_ifs <;> simp [strictSign_sq]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases h1 : x₁.1 % (2 * step) = 0
  · let yL : Fin (2 ^ n) := x₁
    let yR : Fin (2 ^ n) := ⟨x₁.1 + step, hrem_bound x₁ h1⟩
    have hyLR : yL ≠ yR := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp [yL, yR] at this; omega
    rw [Finset.sum_eq_add yL yR hyLR]
    · simp only [hzero _ x₁ h1, yL, yR, ite_true,
        show x₁.1 + step ≠ x₁.1 by omega, ite_false, Complex.star_def, Complex.conj_ofReal]
      by_cases h2 : x₂.1 % (2 * step) = 0
      · simp only [hzero _ x₂ h2]
        by_cases hx : x₁ = x₂
        · subst hx
          simp only [ite_true, show x₁.1 + step ≠ x₁.1 by omega, ite_false]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          have hid : Real.cos (treeAngle n v t (x₁.1 / (2 * step))) *
              Real.cos (treeAngle n v t (x₁.1 / (2 * step))) +
              treeRelSign n v t (x₁.1 / (2 * step)) *
                Real.sin (treeAngle n v t (x₁.1 / (2 * step))) *
                (treeRelSign n v t (x₁.1 / (2 * step)) *
                  Real.sin (treeAngle n v t (x₁.1 / (2 * step)))) = 1 := by
            have hs := hs_sq (x₁.1 / (2 * step))
            have hsc := Real.sin_sq_add_cos_sq (treeAngle n v t (x₁.1 / (2 * step)))
            nlinarith
          rw [hid, Complex.ofReal_one]
        · have hne1 : x₁.1 ≠ x₂.1 := fun h ↦ hx (Fin.ext h)
          have hne2 : x₁.1 ≠ x₂.1 + step := fun heq ↦ by
            have hm := mod_two_mul_add_step hstep_pos h2; rw [← heq] at hm; omega
          have hne3 : x₁.1 + step ≠ x₂.1 := fun heq ↦ by
            have hm := mod_two_mul_add_step hstep_pos h1; rw [heq] at hm; omega
          simp [hx, hne1, hne2, hne3]
      · by_cases h2s : x₂.1 % (2 * step) = step
        · simp only [hst _ x₂ h2s]
          have hxne : x₁ ≠ x₂ := fun h ↦ by subst h; omega
          simp only [hxne, ite_false]
          have h2ge := (mod_two_mul_sub_step h2s).1
          by_cases hpair : x₂.1 = x₁.1 + step
          · have hdivEq : x₂.1 / (2 * step) = x₁.1 / (2 * step) := by
              rw [hpair, div_two_mul_add_step hstep_pos h1]
            rw [hdivEq]
            simp only [hpair, Nat.add_sub_cancel, ite_true,
              show x₁.1 + step ≠ x₁.1 by omega, ite_false]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
            norm_cast; ring
          · have hne1 : x₁.1 ≠ x₂.1 - step := by omega
            have hne2 : x₁.1 ≠ x₂.1 := fun heq ↦ by rw [heq] at h1; omega
            have hne3 : x₁.1 + step ≠ x₂.1 - step := fun heq ↦ by
              have hm1 := mod_two_mul_add_step hstep_pos h1
              have hm2 := (mod_two_mul_sub_step h2s).2
              rw [heq] at hm1; omega
            simp [hne1, hne2, hne3, Ne.symm hpair]
        · simp only [hoth _ x₂ h2 h2s]
          have hxne : x₁ ≠ x₂ := fun h ↦ by subst h; omega
          have hneR : (⟨x₁.1 + step, hrem_bound x₁ h1⟩ : Fin (2 ^ n)) ≠ x₂ := fun heq ↦ by
            have hv := congrArg Fin.val heq; dsimp at hv
            have hm := mod_two_mul_add_step hstep_pos h1
            rw [hv] at hm; exact h2s hm
          simp [hxne, hneR]
    · rintro y _ ⟨hy1, hy2⟩
      have h1' : y.1 ≠ x₁.1 := fun h ↦ hy1 (Fin.ext h)
      have h2' : y.1 ≠ x₁.1 + step := fun h ↦ hy2 (Fin.ext h)
      simp [hzero y x₁ h1, h1', h2']
    · intro h; exact absurd (Finset.mem_univ yL) h
    · intro h; exact absurd (Finset.mem_univ yR) h
  · by_cases h1s : x₁.1 % (2 * step) = step
    · have h1ge := (mod_two_mul_sub_step h1s).1
      let yL : Fin (2 ^ n) := ⟨x₁.1 - step, by omega⟩
      let yR : Fin (2 ^ n) := x₁
      have hyLR : yL ≠ yR := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [yL, yR] at this; omega
      rw [Finset.sum_eq_add yL yR hyLR]
      · simp only [hst _ x₁ h1s, yL, yR, ite_true,
          show x₁.1 ≠ x₁.1 - step by omega, ite_false, Complex.star_def, Complex.conj_ofReal]
        by_cases h2 : x₂.1 % (2 * step) = 0
        · simp only [hzero _ x₂ h2]
          have hxne : x₁ ≠ x₂ := fun h ↦ by subst h; omega
          simp only [hxne, ite_false]
          by_cases hpair : x₁.1 = x₂.1 + step
          · have hdivEq : x₂.1 / (2 * step) = x₁.1 / (2 * step) := by
              rw [hpair, div_two_mul_add_step hstep_pos h2]
            rw [← hdivEq]
            simp only [hpair, Nat.add_sub_cancel, ite_true,
              show x₂.1 + step ≠ x₂.1 by omega, ite_false]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
            norm_cast; ring
          · have hne1 : x₁.1 - step ≠ x₂.1 := by omega
            have hne2 : x₁.1 - step ≠ x₂.1 + step := fun heq ↦ by
              have hm1 := (mod_two_mul_sub_step h1s).2
              have hm2 := mod_two_mul_add_step hstep_pos h2
              rw [heq] at hm1; omega
            have hne3 : x₁.1 ≠ x₂.1 := fun heq ↦ by rw [heq] at h1s; omega
            simp [hne1, hne2, hne3, hpair]
        · by_cases h2s : x₂.1 % (2 * step) = step
          · simp only [hst _ x₂ h2s]
            by_cases hx : x₁ = x₂
            · subst hx
              simp only [ite_true, show x₁.1 ≠ x₁.1 - step by omega, ite_false]
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
              have hid : -(treeRelSign n v t (x₁.1 / (2 * step)) *
                  Real.sin (treeAngle n v t (x₁.1 / (2 * step)))) *
                  -(treeRelSign n v t (x₁.1 / (2 * step)) *
                    Real.sin (treeAngle n v t (x₁.1 / (2 * step)))) +
                  Real.cos (treeAngle n v t (x₁.1 / (2 * step))) *
                    Real.cos (treeAngle n v t (x₁.1 / (2 * step))) = 1 := by
                have hs := hs_sq (x₁.1 / (2 * step))
                have hsc := Real.sin_sq_add_cos_sq (treeAngle n v t (x₁.1 / (2 * step)))
                nlinarith
              rw [hid, Complex.ofReal_one]
            · have h2ge := (mod_two_mul_sub_step h2s).1
              have hne4 : x₁.1 ≠ x₂.1 := fun h ↦ hx (Fin.ext h)
              have hne1 : x₁.1 - step ≠ x₂.1 - step := by omega
              have hne2 : x₁.1 - step ≠ x₂.1 := fun heq ↦ by
                have hm := (mod_two_mul_sub_step h1s).2; rw [heq] at hm; omega
              have hne3 : x₁.1 ≠ x₂.1 - step := fun heq ↦ by
                have hm := (mod_two_mul_sub_step h2s).2; rw [← heq] at hm; omega
              simp [hx, hne1, hne2, hne3, hne4]
          · simp only [hoth _ x₂ h2 h2s]
            have hxne : x₁ ≠ x₂ := fun h ↦ by subst h; omega
            have hneL : (⟨x₁.1 - step, by omega⟩ : Fin (2 ^ n)) ≠ x₂ := fun heq ↦ by
              have hv := congrArg Fin.val heq; dsimp at hv
              have hm := (mod_two_mul_sub_step h1s).2
              rw [hv] at hm; exact h2 hm
            simp [hxne, hneL]
      · rintro y _ ⟨hy1, hy2⟩
        have h1' : y.1 ≠ x₁.1 - step := fun h ↦ hy1 (Fin.ext h)
        have h2' : y.1 ≠ x₁.1 := fun h ↦ hy2 (Fin.ext h)
        simp [hst y x₁ h1s, h1', h2']
      · intro h; exact absurd (Finset.mem_univ yL) h
      · intro h; exact absurd (Finset.mem_univ yR) h
    · rw [Finset.sum_eq_single x₁]
      · simp only [hoth x₁ x₁ h1 h1s, ite_true, star_one, one_mul]
        by_cases h2 : x₂.1 % (2 * step) = 0
        · simp only [hzero x₁ x₂ h2]
          have hxne : x₁ ≠ x₂ := fun h ↦ by subst h; omega
          have hne1 : x₁.1 ≠ x₂.1 := fun h ↦ hxne (Fin.ext h)
          have hne2 : x₁.1 ≠ x₂.1 + step := fun heq ↦ by
            have hm := mod_two_mul_add_step hstep_pos h2; rw [← heq] at hm; exact h1s hm
          simp [hxne, hne1, hne2]
        · by_cases h2s : x₂.1 % (2 * step) = step
          · simp only [hst x₁ x₂ h2s]
            have hxne : x₁ ≠ x₂ := fun h ↦ by subst h; omega
            have hne1 : x₁.1 ≠ x₂.1 - step := fun heq ↦ by
              have hm := (mod_two_mul_sub_step h2s).2; rw [← heq] at hm; exact h1 hm
            have hne2 : x₁.1 ≠ x₂.1 := fun h ↦ hxne (Fin.ext h)
            simp [hxne, hne1, hne2]
          · simp [hoth x₁ x₂ h2 h2s]
      · intro y _ hyx
        simp [hoth y x₁ h1 h1s, hyx]
      · intro hx; exact absurd (Finset.mem_univ x₁) hx

/-- Intermediate state vector after `t` levels of binary-tree state preparation (`0 ≤ t ≤ n`):
supported on the `2^t` block representatives `l * 2^(n - t)` with amplitude
`strictSign(v(l * 2^(n - t))) * √(blockNormSq n v t l)`. -/
noncomputable def treePrepState (n : ℕ) (v : Fin (2 ^ n) → ℝ) (t : ℕ) : Fin (2 ^ n) → ℂ :=
  fun x ↦
    if x.1 % 2 ^ (n - t) = 0 then
      ((strictSign (v x) * Real.sqrt (blockNormSq n v t (x.1 / 2 ^ (n - t))) : ℝ) : ℂ)
    else 0

/-- One-level step of binary-tree state preparation:
`levelPrepMatrix n v t *ᵥ treePrepState n v t = treePrepState n v (t + 1)`. -/
theorem levelPrepMatrix_mulVec_treePrepState {n : ℕ} (v : Fin (2 ^ n) → ℝ)
    {t : ℕ} (ht : t < n) :
    levelPrepMatrix n v t *ᵥ treePrepState n v t = treePrepState n v (t + 1) := by
  set step := 2 ^ (n - (t + 1)) with hstep
  have hstep_pos : 0 < step := pow_pos (by norm_num) _
  have h2step : 2 ^ (n - t) = 2 * step := by
    have : n - t = (n - (t + 1)) + 1 := by omega
    rw [hstep, this, pow_succ']
  have hzero : ∀ y x : Fin (2 ^ n), x.1 % (2 * step) = 0 →
      levelPrepMatrix n v t y x =
        if y.1 = x.1 then (Real.cos (treeAngle n v t (x.1 / (2 * step))) : ℂ)
        else if y.1 = x.1 + step then
          ((treeRelSign n v t (x.1 / (2 * step)) *
            Real.sin (treeAngle n v t (x.1 / (2 * step))) : ℝ) : ℂ)
        else 0 := fun y x hx ↦ by
    simpa only [← hstep] using levelPrepMatrix_apply_zero n v t y x (by rwa [← hstep])
  ext y
  simp only [Matrix.mulVec, dotProduct, treePrepState, h2step, ← hstep]
  by_cases hy0 : y.1 % (2 * step) = 0
  · have hy_step : y.1 % step = 0 := mod_step_of_mod_two_mul_zero hy0
    rw [Finset.sum_eq_single y]
    · simp only [hy0, hy_step, ite_true, hzero y y hy0]
      set l := y.1 / (2 * step)
      have hy_div : y.1 / step = 2 * l := div_step_of_mod_two_mul_zero hstep_pos hy0
      rw [hy_div, ← Complex.ofReal_mul]
      congr 1
      by_cases hB0 : blockNormSq n v t l = 0
      · have hBL : blockNormSq n v (t + 1) (2 * l) = 0 := by
          have hsp := blockNormSq_split n v ht l
          have h1 := blockNormSq_nonneg n v (t + 1) (2 * l)
          have h2 := blockNormSq_nonneg n v (t + 1) (2 * l + 1)
          linarith
        simp [hB0, hBL]
      · rw [cos_treeAngle v ht l hB0]
        have hpos : 0 < blockNormSq n v t l :=
          lt_of_le_of_ne (blockNormSq_nonneg n v t l) (Ne.symm hB0)
        have hL : 0 ≤ blockNormSq n v (t + 1) (2 * l) := blockNormSq_nonneg n v (t + 1) (2 * l)
        rw [Real.sqrt_div hL]
        have hsqne : Real.sqrt (blockNormSq n v t l) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hsqne]
    · intro x _ hxy
      by_cases hx0 : x.1 % (2 * step) = 0
      · simp only [hx0, ite_true, hzero y x hx0]
        have h1 : y.1 ≠ x.1 := fun h ↦ hxy (Fin.ext h.symm)
        have h2 : y.1 ≠ x.1 + step := fun heq ↦ by
          have hm := mod_two_mul_add_step hstep_pos hx0; rw [← heq] at hm; omega
        simp [h1, h2]
      · simp [hx0]
    · intro h; exact absurd (Finset.mem_univ y) h
  · by_cases hys : y.1 % (2 * step) = step
    · have hy_step : y.1 % step = 0 := mod_step_of_mod_two_mul_step hys
      have hyge := (mod_two_mul_sub_step hys).1
      let xL : Fin (2 ^ n) := ⟨y.1 - step, by omega⟩
      have hxL0 : xL.1 % (2 * step) = 0 := (mod_two_mul_sub_step hys).2
      rw [Finset.sum_eq_single xL]
      · have hadd : y.1 = xL.1 + step := by dsimp [xL]; omega
        have hne : xL.1 + step ≠ xL.1 := by omega
        rw [hy_step]
        simp only [hxL0, ite_true, hzero y xL hxL0, hadd, hne, ite_false]
        set l := xL.1 / (2 * step) with hl
        have hxL_mul : xL.1 = (2 * step) * l := by
          have := Nat.div_add_mod xL.1 (2 * step); rw [← hl] at this; omega
        have hy_div : (xL.1 + step) / step = 2 * l + 1 := by
          have : xL.1 + step = (2 * l + 1) * step := by nlinarith
          rw [this, Nat.mul_div_cancel _ hstep_pos]
        rw [hy_div, ← Complex.ofReal_mul]
        congr 1
        have hlx : l * 2 ^ (n - t) = xL.1 := by rw [h2step]; nlinarith
        have hly : (2 * l + 1) * step = y.1 := by nlinarith
        have hsign_prod :
            treeRelSign n v t l * strictSign (v xL) = strictSign (v y) := by
          simp only [treeRelSign, hlx, ← hstep, hly, xL.2, y.2, dite_true]
          have hsq := strictSign_sq (v xL)
          have hxL_eq : (⟨xL.1, xL.2⟩ : Fin (2 ^ n)) = xL := rfl
          have hy_eq : (⟨y.1, y.2⟩ : Fin (2 ^ n)) = y := rfl
          rw [hxL_eq, hy_eq]
          calc strictSign (v xL) * strictSign (v y) * strictSign (v xL)
              = strictSign (v xL) ^ 2 * strictSign (v y) := by ring
            _ = strictSign (v y) := by rw [hsq, one_mul]
        by_cases hB0 : blockNormSq n v t l = 0
        · have hBR : blockNormSq n v (t + 1) (2 * l + 1) = 0 := by
            have hsp := blockNormSq_split n v ht l
            have h1 := blockNormSq_nonneg n v (t + 1) (2 * l)
            have h2 := blockNormSq_nonneg n v (t + 1) (2 * l + 1)
            linarith
          simp [hB0, hBR]
        · rw [sin_treeAngle v ht l hB0]
          have hpos : 0 < blockNormSq n v t l :=
            lt_of_le_of_ne (blockNormSq_nonneg n v t l) (Ne.symm hB0)
          have hR : 0 ≤ blockNormSq n v (t + 1) (2 * l + 1) :=
            blockNormSq_nonneg n v (t + 1) (2 * l + 1)
          rw [Real.sqrt_div hR]
          have hsqne : Real.sqrt (blockNormSq n v t l) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          calc treeRelSign n v t l *
                (Real.sqrt (blockNormSq n v (t + 1) (2 * l + 1)) /
                  Real.sqrt (blockNormSq n v t l)) *
                (strictSign (v xL) * Real.sqrt (blockNormSq n v t l))
              = (treeRelSign n v t l * strictSign (v xL)) *
                  (Real.sqrt (blockNormSq n v (t + 1) (2 * l + 1)) /
                    Real.sqrt (blockNormSq n v t l) * Real.sqrt (blockNormSq n v t l)) := by ring
            _ = strictSign (v y) * Real.sqrt (blockNormSq n v (t + 1) (2 * l + 1)) := by
                rw [hsign_prod, div_mul_cancel₀ _ hsqne]
      · intro x _ hxne
        by_cases hx0 : x.1 % (2 * step) = 0
        · simp only [hx0, ite_true, hzero y x hx0]
          have h1 : y.1 ≠ x.1 := fun heq ↦ by rw [heq] at hys; omega
          have h2 : y.1 ≠ x.1 + step := fun hEq ↦ hxne (Fin.ext (by dsimp [xL]; omega))
          simp [h1, h2]
        · simp [hx0]
      · intro h; exact absurd (Finset.mem_univ xL) h
    · have hy_not : y.1 % step ≠ 0 := mod_step_ne_zero_of_other hy0 hys
      simp only [hy_not, ite_false]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx0 : x.1 % (2 * step) = 0
      · simp only [hx0, ite_true, hzero y x hx0]
        have h1 : y.1 ≠ x.1 := fun heq ↦ by rw [heq] at hy0; exact hy0 hx0
        have h2 : y.1 ≠ x.1 + step := fun heq ↦ by
          have hm := mod_two_mul_add_step hstep_pos hx0; rw [← heq] at hm; exact hys hm
        simp [h1, h2]
      · simp [hx0]

/-- Product of the first `k` binary-tree state preparation unitaries (`V^{(k-1)} ⋯ V^{(0)}`). -/
noncomputable def binaryTreePrepMatrix (n : ℕ) (v : Fin (2 ^ n) → ℝ) :
    ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => 1
  | k + 1 => levelPrepMatrix n v k * binaryTreePrepMatrix n v k

/-- `binaryTreePrepMatrix n v n` is unitary in `U(2^n, ℂ)`. -/
theorem binaryTreePrepMatrix_mem_unitaryGroup (n : ℕ) (v : Fin (2 ^ n) → ℝ) :
    ∀ k ≤ n, binaryTreePrepMatrix n v k ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ
  | 0, _ => one_mem _
  | k + 1, hk =>
    mul_mem (levelPrepMatrix_mem_unitaryGroup v (by omega))
      (binaryTreePrepMatrix_mem_unitaryGroup n v k (by omega))

/-- Exact Binary-Tree State Preparation Theorem (`main.tex:396-412`): for any unit vector
`v : Fin (2 ^ n) → ℝ` (`∑ p, v p ^ 2 = 1`), applying `binaryTreePrepMatrix n v n` to the
sign-initialized basis state `strictSign (v 0) • |0⟩` produces the exact quantum state `v`. -/
theorem binaryTreeStatePrep_correct (n : ℕ) (v : Fin (2 ^ n) → ℝ)
    (hunit : ∑ p : Fin (2 ^ n), (v p) ^ 2 = 1) :
    binaryTreePrepMatrix n v n *ᵥ
        ((strictSign (v ⟨0, pow_pos (by norm_num) n⟩) : ℂ) •
          Pi.single (⟨0, pow_pos (by norm_num) n⟩ : Fin (2 ^ n)) (1 : ℂ)) =
      fun p ↦ (v p : ℂ) := by
  have h0 : treePrepState n v 0 =
      (strictSign (v ⟨0, pow_pos (by norm_num) n⟩) : ℂ) •
        Pi.single (⟨0, pow_pos (by norm_num) n⟩ : Fin (2 ^ n)) (1 : ℂ) := by
    ext x
    simp only [treePrepState, Nat.sub_zero, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hx : x.1 = 0
    · have hxeq : x = ⟨0, pow_pos (by norm_num) n⟩ := Fin.ext hx
      subst hxeq
      simp [blockNormSq_zero, hunit]
    · have hmod : x.1 % 2 ^ n ≠ 0 := by
        rw [Nat.mod_eq_of_lt x.2]
        exact hx
      have hne : x ≠ ⟨0, pow_pos (by norm_num) n⟩ := fun h ↦ hx (congrArg Fin.val h)
      simp only [hmod, ite_false, hne, mul_zero]
  have hind : ∀ k ≤ n, binaryTreePrepMatrix n v k *ᵥ treePrepState n v 0 = treePrepState n v k := by
    intro k hk
    induction k with
    | zero => simp [binaryTreePrepMatrix]
    | succ k ih =>
      simp only [binaryTreePrepMatrix, ← Matrix.mulVec_mulVec]
      rw [ih (by omega)]
      exact levelPrepMatrix_mulVec_treePrepState v (by omega)
  rw [← h0, hind n le_rfl]
  ext p
  simp only [treePrepState, Nat.sub_self, pow_zero, Nat.mod_one, ite_true, Nat.div_one,
    blockNormSq_leaf, Real.sqrt_sq_eq_abs, strictSign_mul_abs]

/-- Parity-folding unitary on `Bool × Fin (2 ^ m)` implementing Steps 2, 3, and 5 of Section 4.1
(`main.tex:392-415`): Hadamard on qubit `0`, followed by `CX^m` bit-complement on the lower half
and `Z^k` phase on qubit `0`. -/
noncomputable def parityFoldMatrix (m : ℕ) (k : ℕ) :
    Matrix (Bool × Fin (2 ^ m)) (Bool × Fin (2 ^ m)) ℂ :=
  let hGate : Matrix (Bool × Fin (2 ^ m)) (Bool × Fin (2 ^ m)) ℂ :=
    Matrix.of fun y x ↦
      if y.2 = x.2 then
        (if y.1 && x.1 then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0
  let cxPerm : Equiv.Perm (Bool × Fin (2 ^ m)) :=
    { toFun := fun s ↦ if s.1 then (true, ⟨2 ^ m - 1 - s.2.1, by omega⟩) else s
      invFun := fun s ↦ if s.1 then (true, ⟨2 ^ m - 1 - s.2.1, by omega⟩) else s
      left_inv := fun ⟨b, p⟩ ↦ by cases b <;> simp [Fin.ext_iff]; omega
      right_inv := fun ⟨b, p⟩ ↦ by cases b <;> simp [Fin.ext_iff]; omega }
  let zGate : Matrix (Bool × Fin (2 ^ m)) (Bool × Fin (2 ^ m)) ℂ :=
    Matrix.diagonal fun s ↦ if s.1 then ((-1 : ℂ) ^ k) else 1
  zGate * (permUnitary cxPerm : Matrix _ _ ℂ) * hGate

/-- Parity-Symmetry State Preparation Theorem (Steps 2–5, `main.tex:392-415`): for any
parity-symmetric `n = m + 1`-qubit unit vector `v` satisfying
`v (2^(m+1) - 1 - p) = (-1)^k v p`, the upper-half vector `vHalf p = √2 * v p` is a unit vector
on `m` qubits, and applying `parityFoldMatrix m k` to `|0⟩ ⊗ |vHalf⟩` produces `|v⟩`. -/
theorem parityStatePrep_correct (m k : ℕ) (v : Fin (2 ^ (m + 1)) → ℝ)
    (hunit : ∑ p : Fin (2 ^ (m + 1)), (v p) ^ 2 = 1)
    (hsym : ∀ p : Fin (2 ^ (m + 1)),
      v ⟨2 ^ (m + 1) - 1 - p.1, by omega⟩ = (-1 : ℝ) ^ k * v p) :
    let vHalf : Fin (2 ^ m) → ℝ :=
      fun p ↦ Real.sqrt 2 * v ⟨p.1, by have := p.2; rw [pow_succ']; omega⟩
    (∑ p : Fin (2 ^ m), (vHalf p) ^ 2 = 1) ∧
    (parityFoldMatrix m k *ᵥ (fun s : Bool × Fin (2 ^ m) ↦
        if s.1 then 0 else (vHalf s.2 : ℂ))) =
      fun s : Bool × Fin (2 ^ m) ↦
        (v ⟨(if s.1 then 2 ^ m else 0) + s.2.1, by
          have := s.2.2; rw [pow_succ']; split_ifs <;> omega⟩ : ℂ) := by
  intro vHalf
  have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  have hhalf_unit : ∑ p : Fin (2 ^ m), (vHalf p) ^ 2 = 1 := by
    have hsplit : ∑ p : Fin (2 ^ (m + 1)), (v p) ^ 2 =
        (∑ p : Fin (2 ^ m), (v ⟨p.1, by omega⟩) ^ 2) +
          ∑ p : Fin (2 ^ m), (v ⟨2 ^ (m + 1) - 1 - p.1, by omega⟩) ^ 2 := by
      have h1 : ∑ p : Fin (2 ^ (m + 1)), (v p) ^ 2 =
          ∑ i ∈ Finset.range (2 ^ m + 2 ^ m),
            if h : i < 2 ^ (m + 1) then (v ⟨i, h⟩) ^ 2 else 0 := by
        rw [← h2m, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ ↦ by simp
      rw [h1, Finset.sum_range_add]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ ↦ by
          have hp : p.1 < 2 ^ (m + 1) := by omega
          simp [hp]
      · rw [← Fin.sum_univ_eq_sum_range]
        let revEquiv : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
          { toFun := fun p ↦ ⟨2 ^ m - 1 - p.1, by omega⟩
            invFun := fun p ↦ ⟨2 ^ m - 1 - p.1, by omega⟩
            left_inv := fun p ↦ Fin.ext (by dsimp; omega)
            right_inv := fun p ↦ Fin.ext (by dsimp; omega) }
        refine Finset.sum_equiv revEquiv (fun _ ↦ by simp) (fun p _ ↦ ?_)
        have heq : 2 ^ m + p.1 = 2 ^ (m + 1) - 1 - (2 ^ m - 1 - p.1) := by omega
        simp only [revEquiv, Equiv.coe_fn_mk,
          show 2 ^ m + p.1 < 2 ^ (m + 1) by omega, dite_true]
        congr 2
        exact Fin.ext heq
    have hsym_sq : ∀ p : Fin (2 ^ m),
        (v ⟨2 ^ (m + 1) - 1 - p.1, by omega⟩) ^ 2 = (v ⟨p.1, by omega⟩) ^ 2 := by
      intro p
      rw [hsym ⟨p.1, by omega⟩, mul_pow]
      have : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, one_mul]
    simp_rw [hsym_sq] at hsplit
    have hsum_half : ∑ p : Fin (2 ^ m), (v ⟨p.1, by omega⟩) ^ 2 = 1 / 2 := by linarith
    have hsq2 : ∀ p : Fin (2 ^ m), (vHalf p) ^ 2 = 2 * (v ⟨p.1, by omega⟩) ^ 2 := by
      intro p
      simp only [vHalf, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hsq2, ← Finset.mul_sum, hsum_half]
    norm_num
  refine ⟨hhalf_unit, ?_⟩
  ext ⟨b, p⟩
  simp only [parityFoldMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hH : ∀ s : Bool × Fin (2 ^ m),
      ((Matrix.of fun y x : Bool × Fin (2 ^ m) ↦
          if y.2 = x.2 then
            (if y.1 && x.1 then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
          else 0) *ᵥ (fun s : Bool × Fin (2 ^ m) ↦ if s.1 then 0 else (vHalf s.2 : ℂ))) s =
        (v ⟨s.2.1, by omega⟩ : ℂ) := by
    rintro ⟨bs, ps⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      ite_true, mul_zero, Finset.sum_const_zero, zero_add, Bool.false_eq_true, ite_false]
    rw [Finset.sum_eq_single ps]
    · simp only [ite_true, Bool.and_false, Bool.false_eq_true, ite_false, one_mul]
      simp only [vHalf, Complex.ofReal_mul]
      have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', Complex.ofReal_one]
      calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℂ) * (v ⟨ps.1, _⟩ : ℂ))
          = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (Real.sqrt 2 : ℂ)) * (v ⟨ps.1, _⟩ : ℂ) := by ring
        _ = (v ⟨ps.1, _⟩ : ℂ) := by rw [hsq, one_mul]
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro h; exact absurd (Finset.mem_univ ps) h
  have hHv : (Matrix.of fun y x : Bool × Fin (2 ^ m) ↦
        if y.2 = x.2 then
          (if y.1 && x.1 then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
        else 0) *ᵥ (fun s : Bool × Fin (2 ^ m) ↦ if s.1 then 0 else (vHalf s.2 : ℂ)) =
      fun s ↦ (v ⟨s.2.1, by omega⟩ : ℂ) := funext hH
  rw [hHv]
  have hdiag : ∀ (d w : Bool × Fin (2 ^ m) → ℂ) (s : Bool × Fin (2 ^ m)),
      (Matrix.diagonal d *ᵥ w) s = d s * w s := fun d w s ↦ by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [hdiag]
  simp only [Matrix.mulVec, dotProduct, permUnitary_apply]
  cases b
  · simp only [Bool.false_eq_true, ite_false, one_mul, zero_add]
    rw [Finset.sum_eq_single (false, p)]
    · simp
    · intro x _ hx
      have hne : (false, p) ≠ (if x.1 then (true, ⟨2 ^ m - 1 - x.2.1, by omega⟩) else x) := by
        cases hxb : x.1
        · simp only [Bool.false_eq_true, ite_false]
          exact Ne.symm hx
        · simp
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ite_true]
    let pComp : Fin (2 ^ m) := ⟨2 ^ m - 1 - p.1, by omega⟩
    rw [Finset.sum_eq_single (true, pComp)]
    · have hback : (⟨2 ^ m - 1 - pComp.1, by omega⟩ : Fin (2 ^ m)) = p :=
        Fin.ext (by dsimp [pComp]; omega)
      simp only [Equiv.coe_fn_mk, ite_true, hback, one_mul]
      have hidx : 2 ^ m + p.1 = 2 ^ (m + 1) - 1 - pComp.1 := by dsimp [pComp]; omega
      have hsym' := hsym ⟨pComp.1, by omega⟩
      have hfin : (⟨2 ^ m + p.1, by omega⟩ : Fin (2 ^ (m + 1))) =
          ⟨2 ^ (m + 1) - 1 - pComp.1, by omega⟩ := Fin.ext hidx
      rw [hfin, hsym']
      push_cast
      rfl
    · intro x _ hx
      have hne : (true, p) ≠ (if x.1 then (true, ⟨2 ^ m - 1 - x.2.1, by omega⟩) else x) := by
        cases hxb : x.1
        · simp only [Bool.false_eq_true, ite_false]
          intro heq
          have := congrArg Prod.fst heq
          dsimp at this
          rw [hxb] at this
          exact Bool.noConfusion this
        · simp only [ite_true]
          intro heq
          apply hx
          have h2 := congrArg Prod.snd heq
          have hv := congrArg Fin.val h2
          dsimp at hv
          exact Prod.ext hxb (Fin.ext (by dsimp [pComp]; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Geometric sum of QROM angles loaded in Steps 4–5 (`main.tex:418`):
`∑_{t=1}^{n-1} 2^{t-1} = 2^{n-1} - 1` (for `n ≥ 1`). -/
theorem sum_stateprep_angles {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Finset.Ico 1 n, 2 ^ (t - 1) = 2 ^ (n - 1) - 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ, mul_two]
    omega

/-- State-preparation Toffoli cost (`main.tex:423`): `C(U_k) = N + 2(n - 1) m`. -/
theorem statePrepCost_eq (n m : ℕ) (hn : 1 ≤ n) :
    (2 ^ (n - 1) - 1) + 1 + 2 ^ (n - 1) + 2 * (n - 1) * m = 2 ^ n + 2 * (n - 1) * m := by
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_two]
  omega

/-- Total reflection-based DVR unitary Toffoli cost (`eq:cost-D`, `main.tex:428-431`):
`N * (2 N + (4 m + 1) n) = 2 N² + N (4 m + 1) n`. -/
theorem reflectionUnitaryCost_eq (N m n : ℕ) :
    N * (2 * N + (4 * m + 1) * n) = 2 * N ^ 2 + N * (4 * m + 1) * n := by
  ring

end StatePreparation

end Papers.arxiv_2504_15841
