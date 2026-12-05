module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Hatifi, "Geometry-Controlled
   Freezing and Revival of Bell Nonlocality through Environmental Memory", arXiv:2508.07046
   (v2), https://arxiv.org/abs/2508.07046, DOI: https://doi.org/10.1103/mycc-r3bx. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2508_07046.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CHSH Operator, Horodecki Criterion, and Single-Excitation Bell Parameter (`arXiv:2508.07046v2`)

Formalization of Appendix A of Mohamed Hatifi, *Geometry-Controlled Freezing and Revival of
Bell Nonlocality through Environmental Memory* (`Manuscript.tex`, lines 326–424):

- Pauli vector `(σ_x, σ_y, σ_z)`, dichotomic Bloch observables `v · σ`, the CHSH operator
  `B = A ⊗ (B + B') + A' ⊗ (B - B')`, and its expectation value `S(ρ; a, a', b, b') = Re Tr(ρ B)`.
- The two-qubit correlation matrix `T_{ij} = Re Tr(ρ (σ_i ⊗ σ_j))` and positive semidefinite
  Horodecki matrix `U = Tᵀ T`, with the bilinear identity
  `S(ρ; a, a', b, b') = a · T(b + b') + a' · T(b - b')`.
- The full Horodecki two-qubit criterion: the upper bound `S(ρ; a, a', b, b') ≤ 2 √(u₁ + u₂)`
  for sorted eigenvalues `u₁ ≥ u₂ ≥ u₃` of `U`, and explicit unit measurement vectors achieving
  equality `S(ρ; a, a', b, b') = 2 √(u₁ + u₂)`.
- Specialization to the single-excitation two-qubit state `singleExcitationState α₁ α₂`:
  explicit correlation matrix `T(t)`, diagonal matrix
  `U = diag(4 P₁ P₂, 4 P₁ P₂, (1 - 2 P₁ - 2 P₂)²)`,
  closed-form maximal CHSH parameter `S_max = 2 √(4 P₁ P₂ + max(4 P₁ P₂, (1 - 2 P₁ - 2 P₂)²))`,
  Tsirelson bound `S_max ≤ 2 √2`, benchmark regimes `(1/4, 1/4)`, `(1, 0)`, `(0, 1)`, `(0, 0)`,
  `(1/2, 1/2)`, and the Bell nonlocality threshold `2 < S_max ↔ 1/8 < P₁ P₂`.
-/

namespace Papers.arxiv_2508_07046

open Complex Matrix
open scoped Kronecker MatrixOrder

public section

/-! ### A.1 CHSH Operator, Correlation Matrix, and Bilinear Form -/

/-- The Pauli vector `(σ_x, σ_y, σ_z)` indexed by `Fin 3`. -/
@[expose] noncomputable def pauliVec (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single i 1)

theorem pauliVec_def (i : Fin 3) :
    pauliVec i = TauCeti.pauli (Pi.single i 1) := rfl

@[simp]
theorem pauliVec_zero :
    pauliVec 0 = !![(0 : ℂ), 1; 1, 0] := by
  rw [pauliVec_def, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem pauliVec_one :
    pauliVec 1 = !![(0 : ℂ), -I; I, 0] := by
  rw [pauliVec_def, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem pauliVec_two :
    pauliVec 2 = !![(1 : ℂ), 0; 0, -1] := by
  rw [pauliVec_def, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pauliVec_isHermitian (i : Fin 3) : (pauliVec i).IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- Dichotomic single-qubit Bloch observable `v · σ = ∑ i, v_i σ_i`. -/
@[expose] noncomputable def blochObservable (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, (v i : ℂ) • pauliVec i

theorem blochObservable_def (v : Fin 3 → ℝ) :
    blochObservable v = ∑ i, (v i : ℂ) • pauliVec i := rfl

theorem blochObservable_eq_pauli (v : Fin 3 → ℝ) :
    blochObservable v = TauCeti.pauli v := by
  rw [blochObservable_def]
  have hv : v = ∑ i : Fin 3, v i • Pi.single i 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, pauliVec_def]
  ext a b
  simp

theorem blochObservable_isHermitian (v : Fin 3 → ℝ) :
    (blochObservable v).IsHermitian := by
  rw [blochObservable_eq_pauli]
  exact TauCeti.isHermitian_pauli v

theorem blochObservable_add (u v : Fin 3 → ℝ) :
    blochObservable (u + v) = blochObservable u + blochObservable v := by
  simp [blochObservable_eq_pauli, map_add]

theorem blochObservable_sub (u v : Fin 3 → ℝ) :
    blochObservable (u - v) = blochObservable u - blochObservable v := by
  simp [blochObservable_eq_pauli, map_sub]

/-- Two-qubit CHSH operator `B = (a · σ) ⊗ (b · σ + b' · σ) + (a' · σ) ⊗ (b · σ - b' · σ)`. -/
@[expose] noncomputable def chshOperator (a a' b b' : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (blochObservable a ⊗ₖ (blochObservable b + blochObservable b')) +
    (blochObservable a' ⊗ₖ (blochObservable b - blochObservable b'))

theorem chshOperator_def (a a' b b' : Fin 3 → ℝ) :
    chshOperator a a' b b' =
      (blochObservable a ⊗ₖ (blochObservable b + blochObservable b')) +
        (blochObservable a' ⊗ₖ (blochObservable b - blochObservable b')) := rfl

/-- CHSH expectation value `S(ρ; a, a', b, b') = Re Tr(ρ B)` on a two-qubit matrix `ρ`. -/
@[expose] noncomputable def chshExpectation (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a a' b b' : Fin 3 → ℝ) : ℝ :=
  Complex.re (ρ * chshOperator a a' b b').trace

theorem chshExpectation_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a a' b b' : Fin 3 → ℝ) :
    chshExpectation ρ a a' b b' = Complex.re (ρ * chshOperator a a' b b').trace := rfl

/-- Two-qubit Pauli correlation matrix `T_{ij} = Re Tr(ρ (σ_i ⊗ σ_j))`. -/
@[expose] noncomputable def horodeckiCorrMatrix
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ Complex.re (ρ * (pauliVec i ⊗ₖ pauliVec j)).trace

theorem horodeckiCorrMatrix_def
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    horodeckiCorrMatrix ρ =
      Matrix.of fun i j ↦ Complex.re (ρ * (pauliVec i ⊗ₖ pauliVec j)).trace := rfl

@[simp]
theorem horodeckiCorrMatrix_apply
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 3) :
    horodeckiCorrMatrix ρ i j = Complex.re (ρ * (pauliVec i ⊗ₖ pauliVec j)).trace := rfl

/-- Symmetric positive semidefinite Horodecki matrix `U = Tᵀ T`. -/
@[expose] noncomputable def horodeckiMatrix
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (horodeckiCorrMatrix ρ)ᵀ * horodeckiCorrMatrix ρ

theorem horodeckiMatrix_def
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    horodeckiMatrix ρ = (horodeckiCorrMatrix ρ)ᵀ * horodeckiCorrMatrix ρ := rfl

theorem horodeckiMatrix_isHermitian
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (horodeckiMatrix ρ).IsHermitian := by
  rw [horodeckiMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

theorem horodeckiMatrix_posSemidef
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (horodeckiMatrix ρ).PosSemidef := by
  rw [horodeckiMatrix_def]
  simpa using Matrix.posSemidef_conjTranspose_mul_self (horodeckiCorrMatrix ρ)

private theorem re_trace_mul_kronecker_bloch
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x y : Fin 3 → ℝ) :
    Complex.re (ρ * (blochObservable x ⊗ₖ blochObservable y)).trace =
      dotProduct x ((horodeckiCorrMatrix ρ).mulVec y) := by
  have hsumL (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
      (∑ i, A i) ⊗ₖ B = ∑ i, (A i ⊗ₖ B) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hsumR (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
      A ⊗ₖ (∑ j, B j) = ∑ j, (A ⊗ₖ B j) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [blochObservable_def, blochObservable_def, hsumL]
  simp_rw [hsumR, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum]
  simp only [dotProduct, Matrix.mulVec, horodeckiCorrMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (x i : ℂ) * (y j : ℂ) = ((x i * y j : ℝ) : ℂ) := by push_cast; rfl
  rw [hmul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-- Bilinear expansion of the CHSH expectation value in terms of `T = horodeckiCorrMatrix ρ`:
`S(ρ; a, a', b, b') = a · T(b + b') + a' · T(b - b')`. -/
theorem chshExpectation_eq_bilinear
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a a' b b' : Fin 3 → ℝ) :
    chshExpectation ρ a a' b b' =
      dotProduct a ((horodeckiCorrMatrix ρ).mulVec (b + b')) +
        dotProduct a' ((horodeckiCorrMatrix ρ).mulVec (b - b')) := by
  rw [chshExpectation_def, chshOperator_def, ← blochObservable_add, ← blochObservable_sub,
    Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    re_trace_mul_kronecker_bloch, re_trace_mul_kronecker_bloch]

/-! ### A.1 (continued) Full Horodecki Two-Qubit Criterion -/

private noncomputable def vec3Cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private theorem vec3Cross_orth_left (u v : Fin 3 → ℝ) :
    dotProduct u (vec3Cross u v) = 0 := by
  simp [dotProduct, vec3Cross, Fin.sum_univ_three]
  ring

private theorem vec3Cross_orth_right (u v : Fin 3 → ℝ) :
    dotProduct v (vec3Cross u v) = 0 := by
  simp [dotProduct, vec3Cross, Fin.sum_univ_three]
  ring

private theorem vec3Cross_normSq (u v : Fin 3 → ℝ) :
    dotProduct (vec3Cross u v) (vec3Cross u v) =
      dotProduct u u * dotProduct v v - (dotProduct u v) ^ 2 := by
  simp [dotProduct, vec3Cross, Fin.sum_univ_three]
  ring

private theorem trace_eq_sum_orthonormal3 (U : Matrix (Fin 3) (Fin 3) ℝ)
    {e₁ e₂ e₃ : Fin 3 → ℝ}
    (h1 : dotProduct e₁ e₁ = 1) (h2 : dotProduct e₂ e₂ = 1) (h3 : dotProduct e₃ e₃ = 1)
    (h12 : dotProduct e₁ e₂ = 0) (h13 : dotProduct e₁ e₃ = 0) (h23 : dotProduct e₂ e₃ = 0) :
    U.trace =
      dotProduct e₁ (U.mulVec e₁) + dotProduct e₂ (U.mulVec e₂) +
        dotProduct e₃ (U.mulVec e₃) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if j = 0 then e₁ i else if j = 1 then e₂ i else e₃ i
  have hQTQ : Qᵀ * Q = 1 := by
    have h1' : e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using h1
    have h2' : e₂ 0 * e₂ 0 + e₂ 1 * e₂ 1 + e₂ 2 * e₂ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using h2
    have h3' : e₃ 0 * e₃ 0 + e₃ 1 * e₃ 1 + e₃ 2 * e₃ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using h3
    have h12' : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using h12
    have h13' : e₁ 0 * e₃ 0 + e₁ 1 * e₃ 1 + e₁ 2 * e₃ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using h13
    have h23' : e₂ 0 * e₃ 0 + e₂ 1 * e₃ 1 + e₂ 2 * e₃ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using h23
    ext a b
    fin_cases a <;> fin_cases b <;>
      · simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
        linarith
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have htr : U.trace = (Qᵀ * U * Q).trace := by
    calc U.trace = (U * 1).trace := by rw [Matrix.mul_one]
      _ = (U * (Q * Qᵀ)).trace := by rw [hQQT]
      _ = (Qᵀ * (U * Q)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (Qᵀ * U * Q).trace := by rw [Matrix.mul_assoc]
  rw [htr]
  dsimp only [Matrix.trace, Matrix.diag]
  rw [Fin.sum_univ_three]
  have hdiag (k : Fin 3) (v : Fin 3 → ℝ) (hv : ∀ i, Q i k = v i) :
      (Qᵀ * U * Q) k k = dotProduct v (U.mulVec v) := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hv, Fin.sum_univ_three]
    ring
  have h0 : (Qᵀ * U * Q) 0 0 = dotProduct e₁ (U.mulVec e₁) :=
    hdiag 0 e₁ fun i ↦ by simp [Q]
  have h1' : (Qᵀ * U * Q) 1 1 = dotProduct e₂ (U.mulVec e₂) :=
    hdiag 1 e₂ fun i ↦ by simp [Q]
  have h2' : (Qᵀ * U * Q) 2 2 = dotProduct e₃ (U.mulVec e₃) :=
    hdiag 2 e₃ fun i ↦ by simp [Q]
  linarith

private theorem quadForm_horodeckiMatrix_eq (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (x : Fin 3 → ℝ) :
    dotProduct x ((horodeckiMatrix ρ).mulVec x) =
      dotProduct ((horodeckiCorrMatrix ρ).mulVec x) ((horodeckiCorrMatrix ρ).mulVec x) := by
  rw [horodeckiMatrix_def, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    Matrix.vecMul_transpose]

private theorem quadForm_horodeckiMatrix_nonneg (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (x : Fin 3 → ℝ) :
    0 ≤ dotProduct x ((horodeckiMatrix ρ).mulVec x) := by
  rw [quadForm_horodeckiMatrix_eq]
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private theorem dotProduct_le_sqrt_quadForm
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) {a x : Fin 3 → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) :
    dotProduct a ((horodeckiCorrMatrix ρ).mulVec x) ≤
      Real.sqrt (dotProduct x ((horodeckiMatrix ρ).mulVec x)) := by
  set y := (horodeckiCorrMatrix ρ).mulVec x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) a y
  rw [ha, one_mul] at hcs
  have hy : ∑ i, y i ^ 2 = dotProduct x ((horodeckiMatrix ρ).mulVec x) := by
    rw [quadForm_horodeckiMatrix_eq]
    simp [dotProduct, sq, y]
  rw [hy] at hcs
  have hdot : ∑ i, a i * y i = dotProduct a y := rfl
  rw [hdot] at hcs
  exact Real.le_sqrt_of_sq_le hcs

private theorem sum_orth_unit_quadForm_le
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {u₁ u₂ u₃ : ℝ}
    (hu_sum : u₁ + u₂ + u₃ = (horodeckiMatrix ρ).trace)
    (hu_min : ∀ v : Fin 3 → ℝ, ∑ i, v i ^ 2 = 1 →
      u₃ ≤ dotProduct v ((horodeckiMatrix ρ).mulVec v))
    {e₁ e₂ : Fin 3 → ℝ} (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (horth : dotProduct e₁ e₂ = 0) :
    dotProduct e₁ ((horodeckiMatrix ρ).mulVec e₁) +
      dotProduct e₂ ((horodeckiMatrix ρ).mulVec e₂) ≤ u₁ + u₂ := by
  let e₃ := vec3Cross e₁ e₂
  have he₃ : dotProduct e₃ e₃ = 1 := by
    rw [vec3Cross_normSq, he₁, he₂, horth]
    norm_num
  have he₃_sum : ∑ i, e₃ i ^ 2 = 1 := by
    simpa [dotProduct, sq] using he₃
  have htr := trace_eq_sum_orthonormal3 (horodeckiMatrix ρ)
    he₁ he₂ he₃ horth (vec3Cross_orth_left e₁ e₂) (vec3Cross_orth_right e₁ e₂)
  have hmin := hu_min e₃ he₃_sum
  linarith

/-- **Horodecki upper bound** (Eq. `eq:Horodecki`): for any two-qubit state `ρ`, any
eigenvalue triple `u₁ ≥ u₂ ≥ u₃` of `U = Tᵀ T` (`u₁ + u₂ + u₃ = Tr U` and `u₃ ≤ vᵀ U v` for
all unit `v`), and any unit measurement vectors `a, a', b, b' ∈ ℝ³`,
`S(ρ; a, a', b, b') ≤ 2 √(u₁ + u₂)`. -/
theorem chshExpectation_le_horodecki
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) {u₁ u₂ u₃ : ℝ}
    (hu_ord : u₃ ≤ u₂ ∧ u₂ ≤ u₁)
    (hu_sum : u₁ + u₂ + u₃ = (horodeckiMatrix ρ).trace)
    (hu_min : ∀ v : Fin 3 → ℝ, ∑ i, v i ^ 2 = 1 →
      u₃ ≤ dotProduct v ((horodeckiMatrix ρ).mulVec v))
    {a a' b b' : Fin 3 → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (ha' : ∑ i, a' i ^ 2 = 1)
    (hb : ∑ i, b i ^ 2 = 1) (hb' : ∑ i, b' i ^ 2 = 1) :
    chshExpectation ρ a a' b b' ≤ 2 * Real.sqrt (u₁ + u₂) := by
  rw [chshExpectation_eq_bilinear]
  have h1 := dotProduct_le_sqrt_quadForm ρ (x := b + b') ha
  have h2 := dotProduct_le_sqrt_quadForm ρ (x := b - b') ha'
  set x := b + b'
  set y := b - b'
  set nx2 := dotProduct x x
  set ny2 := dotProduct y y
  have hnx2_nonneg : 0 ≤ nx2 := by
    simp only [nx2, dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hny2_nonneg : 0 ≤ ny2 := by
    simp only [ny2, dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hnorm_sum : nx2 + ny2 = 4 := by
    have hsum : (∑ i : Fin 3, (b i + b' i) ^ 2) + (∑ i : Fin 3, (b i - b' i) ^ 2) =
        2 * (∑ i : Fin 3, b i ^ 2) + 2 * (∑ i : Fin 3, b' i ^ 2) := by
      simp only [Fin.sum_univ_three]
      ring
    simp only [nx2, ny2, x, y, dotProduct, Pi.add_apply, Pi.sub_apply, ← sq]
    linarith
  have hxy_orth : dotProduct x y = 0 := by
    have hb_dot : dotProduct b b = 1 := by simpa [dotProduct, sq] using hb
    have hb'_dot : dotProduct b' b' = 1 := by simpa [dotProduct, sq] using hb'
    have hcalc : dotProduct x y = dotProduct b b - dotProduct b' b' := by
      simp only [x, y, dotProduct, Pi.add_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hq_nonneg : 0 ≤ u₁ + u₂ := by
    have hu3_le : 2 * u₃ ≤ u₁ + u₂ := by linarith [hu_ord.1, hu_ord.2]
    have htr_nonneg : 0 ≤ (horodeckiMatrix ρ).trace := by
      dsimp only [Matrix.trace, Matrix.diag]
      rw [Fin.sum_univ_three]
      have h00 : 0 ≤ dotProduct (Pi.single 0 1) ((horodeckiMatrix ρ).mulVec (Pi.single 0 1)) :=
        quadForm_horodeckiMatrix_nonneg ρ _
      have h11 : 0 ≤ dotProduct (Pi.single 1 1) ((horodeckiMatrix ρ).mulVec (Pi.single 1 1)) :=
        quadForm_horodeckiMatrix_nonneg ρ _
      have h22 : 0 ≤ dotProduct (Pi.single 2 1) ((horodeckiMatrix ρ).mulVec (Pi.single 2 1)) :=
        quadForm_horodeckiMatrix_nonneg ρ _
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero] at h00 h11 h22
      linarith
    linarith
  suffices hgoal :
      Real.sqrt (dotProduct x ((horodeckiMatrix ρ).mulVec x)) +
        Real.sqrt (dotProduct y ((horodeckiMatrix ρ).mulVec y)) ≤ 2 * Real.sqrt (u₁ + u₂) by
    linarith
  by_cases hnx0 : nx2 = 0
  · have hx0 : x = 0 := by
      ext i
      have hi : x i * x i ≤ ∑ j : Fin 3, x j * x j :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      have hsq : x i ^ 2 = 0 := by
        have : nx2 = ∑ j : Fin 3, x j * x j := rfl
        nlinarith [sq_nonneg (x i)]
      exact sq_eq_zero_iff.mp hsq
    have hqx0 : dotProduct x ((horodeckiMatrix ρ).mulVec x) = 0 := by simp [hx0]
    have hny4 : ny2 = 4 := by linarith
    set e₁ : Fin 3 → ℝ := (1 / 2 : ℝ) • y
    have he₁ : dotProduct e₁ e₁ = 1 := by
      simp only [e₁, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      change (1 / 2) * ((1 / 2) * ny2) = 1
      linarith
    have he₁_sum : ∑ i, e₁ i ^ 2 = 1 := by simpa [dotProduct, sq] using he₁
    have hmin1 := hu_min e₁ he₁_sum
    have hqy_eq : dotProduct y ((horodeckiMatrix ρ).mulVec y) =
        4 * dotProduct e₁ ((horodeckiMatrix ρ).mulVec e₁) := by
      simp only [e₁, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hqx0, Real.sqrt_zero, zero_add, hqy_eq, Real.sqrt_mul (by norm_num), hsqrt4]
    have hle_u : dotProduct e₁ ((horodeckiMatrix ρ).mulVec e₁) ≤ u₁ + u₂ := by
      let c₀ : Fin 3 → ℝ := if e₁ 0 = 0 then Pi.single 0 1 else Pi.single 1 1
      let w := c₀ - dotProduct e₁ c₀ • e₁
      have hw_orth : dotProduct e₁ w = 0 := by
        simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, he₁]
        ring
      have hw_ne : w ≠ 0 := by
        intro hw0
        by_cases he0 : e₁ 0 = 0
        · have h0 : 1 = 0 := by simpa [w, c₀, he0] using congr_fun hw0 0
          exact one_ne_zero h0
        · have h1 : 1 - e₁ 1 * e₁ 1 = 0 := by
            simpa [w, c₀, he0, dotProduct, Fin.sum_univ_three] using congr_fun hw0 1
          have h0 : e₁ 1 = 0 := by
            simpa [w, c₀, he0, dotProduct, Fin.sum_univ_three] using congr_fun hw0 0
          rw [h0] at h1
          norm_num at h1
      have hnw_pos : 0 < dotProduct w w := by
        have hnn : 0 ≤ dotProduct w w := by
          simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        refine lt_of_le_of_ne hnn fun h0 ↦ hw_ne ?_
        ext i
        have hi : w i * w i ≤ dotProduct w w :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w i)])
      let e₂ := (Real.sqrt (dotProduct w w))⁻¹ • w
      have he₂ : dotProduct e₂ e₂ = 1 := by
        simp only [e₂, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        field_simp [hnw_pos.ne']
        rw [Real.sq_sqrt hnw_pos.le]
      have he₁₂ : dotProduct e₁ e₂ = 0 := by
        simp only [e₂, dotProduct_smul, smul_eq_mul, hw_orth, mul_zero]
      have hsum2 := sum_orth_unit_quadForm_le hu_sum hu_min he₁ he₂ he₁₂
      linarith [quadForm_horodeckiMatrix_nonneg ρ e₂]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_u) (by norm_num)
  · by_cases hny0 : ny2 = 0
    · have hy0 : y = 0 := by
        ext i
        have hi : y i * y i ≤ ∑ j : Fin 3, y j * y j :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (y j)) (Finset.mem_univ i)
        have hsq : y i ^ 2 = 0 := by
          have : ny2 = ∑ j : Fin 3, y j * y j := rfl
          nlinarith [sq_nonneg (y i)]
        exact sq_eq_zero_iff.mp hsq
      have hqy0 : dotProduct y ((horodeckiMatrix ρ).mulVec y) = 0 := by simp [hy0]
      have hnx4 : nx2 = 4 := by linarith
      set e₁ : Fin 3 → ℝ := (1 / 2 : ℝ) • x
      have he₁ : dotProduct e₁ e₁ = 1 := by
        simp only [e₁, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        change (1 / 2) * ((1 / 2) * nx2) = 1
        linarith
      have hqx_eq : dotProduct x ((horodeckiMatrix ρ).mulVec x) =
          4 * dotProduct e₁ ((horodeckiMatrix ρ).mulVec e₁) := by
        simp only [e₁, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hqy0, Real.sqrt_zero, add_zero, hqx_eq, Real.sqrt_mul (by norm_num), hsqrt4]
      have hle_u : dotProduct e₁ ((horodeckiMatrix ρ).mulVec e₁) ≤ u₁ + u₂ := by
        let c₀ : Fin 3 → ℝ := if e₁ 0 = 0 then Pi.single 0 1 else Pi.single 1 1
        let w := c₀ - dotProduct e₁ c₀ • e₁
        have hw_orth : dotProduct e₁ w = 0 := by
          simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, he₁]
          ring
        have hw_ne : w ≠ 0 := by
          intro hw0
          by_cases he0 : e₁ 0 = 0
          · have h0 : 1 = 0 := by simpa [w, c₀, he0] using congr_fun hw0 0
            exact one_ne_zero h0
          · have h1 : 1 - e₁ 1 * e₁ 1 = 0 := by
              simpa [w, c₀, he0, dotProduct, Fin.sum_univ_three] using congr_fun hw0 1
            have h0 : e₁ 1 = 0 := by
              simpa [w, c₀, he0, dotProduct, Fin.sum_univ_three] using congr_fun hw0 0
            rw [h0] at h1
            norm_num at h1
        have hnw_pos : 0 < dotProduct w w := by
          have hnn : 0 ≤ dotProduct w w := by
            simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
          refine lt_of_le_of_ne hnn fun h0 ↦ hw_ne ?_
          ext i
          have hi : w i * w i ≤ dotProduct w w :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w i)])
        let e₂ := (Real.sqrt (dotProduct w w))⁻¹ • w
        have he₂ : dotProduct e₂ e₂ = 1 := by
          simp only [e₂, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          field_simp [hnw_pos.ne']
          rw [Real.sq_sqrt hnw_pos.le]
        have he₁₂ : dotProduct e₁ e₂ = 0 := by
          simp only [e₂, dotProduct_smul, smul_eq_mul, hw_orth, mul_zero]
        have hsum2 := sum_orth_unit_quadForm_le hu_sum hu_min he₁ he₂ he₁₂
        linarith [quadForm_horodeckiMatrix_nonneg ρ e₂]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_u) (by norm_num)
    · have hnx_pos : 0 < nx2 := lt_of_le_of_ne hnx2_nonneg (Ne.symm hnx0)
      have hny_pos : 0 < ny2 := lt_of_le_of_ne hny2_nonneg (Ne.symm hny0)
      let e₁ : Fin 3 → ℝ := (Real.sqrt nx2)⁻¹ • x
      let e₂ : Fin 3 → ℝ := (Real.sqrt ny2)⁻¹ • y
      have he₁ : dotProduct e₁ e₁ = 1 := by
        simp only [e₁, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : Real.sqrt nx2 * Real.sqrt nx2 = nx2 := Real.mul_self_sqrt hnx_pos.le
        have hne : Real.sqrt nx2 ≠ 0 := (Real.sqrt_pos.mpr hnx_pos).ne'
        calc (Real.sqrt nx2)⁻¹ * ((Real.sqrt nx2)⁻¹ * nx2)
            = ((Real.sqrt nx2)⁻¹ * (Real.sqrt nx2)⁻¹) * (Real.sqrt nx2 * Real.sqrt nx2) := by
              rw [hsq]; ring
          _ = ((Real.sqrt nx2)⁻¹ * Real.sqrt nx2) * ((Real.sqrt nx2)⁻¹ * Real.sqrt nx2) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, mul_one]
      have he₂ : dotProduct e₂ e₂ = 1 := by
        simp only [e₂, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : Real.sqrt ny2 * Real.sqrt ny2 = ny2 := Real.mul_self_sqrt hny_pos.le
        have hne : Real.sqrt ny2 ≠ 0 := (Real.sqrt_pos.mpr hny_pos).ne'
        calc (Real.sqrt ny2)⁻¹ * ((Real.sqrt ny2)⁻¹ * ny2)
            = ((Real.sqrt ny2)⁻¹ * (Real.sqrt ny2)⁻¹) * (Real.sqrt ny2 * Real.sqrt ny2) := by
              rw [hsq]; ring
          _ = ((Real.sqrt ny2)⁻¹ * Real.sqrt ny2) * ((Real.sqrt ny2)⁻¹ * Real.sqrt ny2) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, mul_one]
      have he₁₂ : dotProduct e₁ e₂ = 0 := by
        simp only [e₁, e₂, dotProduct_smul, smul_dotProduct, smul_eq_mul, hxy_orth, mul_zero]
      have hsum2 := sum_orth_unit_quadForm_le hu_sum hu_min he₁ he₂ he₁₂
      set q₁ := dotProduct e₁ ((horodeckiMatrix ρ).mulVec e₁)
      set q₂ := dotProduct e₂ ((horodeckiMatrix ρ).mulVec e₂)
      have hq₁_nn : 0 ≤ q₁ := quadForm_horodeckiMatrix_nonneg ρ e₁
      have hq₂_nn : 0 ≤ q₂ := quadForm_horodeckiMatrix_nonneg ρ e₂
      have hqx_eq : dotProduct x ((horodeckiMatrix ρ).mulVec x) = nx2 * q₁ := by
        simp only [q₁, e₁, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : Real.sqrt nx2 ^ 2 = nx2 := Real.sq_sqrt hnx_pos.le
        have hne : Real.sqrt nx2 ≠ 0 := (Real.sqrt_pos.mpr hnx_pos).ne'
        field_simp [hne]
        rw [hsq]
      have hqy_eq : dotProduct y ((horodeckiMatrix ρ).mulVec y) = ny2 * q₂ := by
        simp only [q₂, e₂, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : Real.sqrt ny2 ^ 2 = ny2 := Real.sq_sqrt hny_pos.le
        have hne : Real.sqrt ny2 ≠ 0 := (Real.sqrt_pos.mpr hny_pos).ne'
        field_simp [hne]
        rw [hsq]
      rw [hqx_eq, hqy_eq, Real.sqrt_mul hnx_pos.le, Real.sqrt_mul hny_pos.le]
      have hsq_le : (Real.sqrt nx2 * Real.sqrt q₁ + Real.sqrt ny2 * Real.sqrt q₂) ^ 2 ≤
          (2 * Real.sqrt (u₁ + u₂)) ^ 2 := by
        have hcs2 : (Real.sqrt nx2 * Real.sqrt q₁ + Real.sqrt ny2 * Real.sqrt q₂) ^ 2 ≤
            (nx2 + ny2) * (q₁ + q₂) := by
          have hid : (nx2 + ny2) * (q₁ + q₂) -
              (Real.sqrt nx2 * Real.sqrt q₁ + Real.sqrt ny2 * Real.sqrt q₂) ^ 2 =
              (Real.sqrt nx2 * Real.sqrt q₂ - Real.sqrt ny2 * Real.sqrt q₁) ^ 2 := by
            have hxsq : Real.sqrt nx2 ^ 2 = nx2 := Real.sq_sqrt hnx_pos.le
            have hysq : Real.sqrt ny2 ^ 2 = ny2 := Real.sq_sqrt hny_pos.le
            have hq1sq : Real.sqrt q₁ ^ 2 = q₁ := Real.sq_sqrt hq₁_nn
            have hq2sq : Real.sqrt q₂ ^ 2 = q₂ := Real.sq_sqrt hq₂_nn
            calc (nx2 + ny2) * (q₁ + q₂) -
                  (Real.sqrt nx2 * Real.sqrt q₁ + Real.sqrt ny2 * Real.sqrt q₂) ^ 2
                = (Real.sqrt nx2 ^ 2 + Real.sqrt ny2 ^ 2) * (Real.sqrt q₁ ^ 2 + Real.sqrt q₂ ^ 2) -
                    (Real.sqrt nx2 * Real.sqrt q₁ + Real.sqrt ny2 * Real.sqrt q₂) ^ 2 := by
                  rw [hxsq, hysq, hq1sq, hq2sq]
              _ = (Real.sqrt nx2 * Real.sqrt q₂ - Real.sqrt ny2 * Real.sqrt q₁) ^ 2 := by ring
          linarith [sq_nonneg (Real.sqrt nx2 * Real.sqrt q₂ - Real.sqrt ny2 * Real.sqrt q₁)]
        rw [hnorm_sum] at hcs2
        have hrhs : (2 * Real.sqrt (u₁ + u₂)) ^ 2 = 4 * (u₁ + u₂) := by
          rw [mul_pow, Real.sq_sqrt hq_nonneg]; ring
        rw [hrhs]
        linarith
      exact le_of_sq_le_sq hsq_le (by positivity)

/-- **Horodecki achievability** (Eq. `eq:Horodecki`): given two orthonormal eigenvectors
`e₁, e₂ : Fin 3 → ℝ` of `U = horodeckiMatrix ρ` with eigenvalues `u₁, u₂ : ℝ`, there exist
explicit unit measurement vectors `a, a', b, b' : Fin 3 → ℝ` achieving
`S(ρ; a, a', b, b') = 2 √(u₁ + u₂)`. -/
theorem exists_chshExpectation_eq_horodecki
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    {e₁ e₂ : Fin 3 → ℝ} {u₁ u₂ : ℝ}
    (he₁ : ∑ i, e₁ i ^ 2 = 1) (he₂ : ∑ i, e₂ i ^ 2 = 1)
    (horth : dotProduct e₁ e₂ = 0)
    (heig₁ : (horodeckiMatrix ρ).mulVec e₁ = u₁ • e₁)
    (heig₂ : (horodeckiMatrix ρ).mulVec e₂ = u₂ • e₂) :
    ∃ a a' b b' : Fin 3 → ℝ,
      (∑ i, a i ^ 2 = 1) ∧ (∑ i, a' i ^ 2 = 1) ∧
      (∑ i, b i ^ 2 = 1) ∧ (∑ i, b' i ^ 2 = 1) ∧
      chshExpectation ρ a a' b b' = 2 * Real.sqrt (u₁ + u₂) := by
  have he₁_dot : dotProduct e₁ e₁ = 1 := by simpa [dotProduct, sq] using he₁
  have he₂_dot : dotProduct e₂ e₂ = 1 := by simpa [dotProduct, sq] using he₂
  have he₂₁_orth : dotProduct e₂ e₁ = 0 := by rw [dotProduct_comm, horth]
  have hu₁_eq : dotProduct ((horodeckiCorrMatrix ρ).mulVec e₁)
      ((horodeckiCorrMatrix ρ).mulVec e₁) = u₁ := by
    rw [← quadForm_horodeckiMatrix_eq, heig₁, dotProduct_smul, smul_eq_mul, he₁_dot, mul_one]
  have hu₂_eq : dotProduct ((horodeckiCorrMatrix ρ).mulVec e₂)
      ((horodeckiCorrMatrix ρ).mulVec e₂) = u₂ := by
    rw [← quadForm_horodeckiMatrix_eq, heig₂, dotProduct_smul, smul_eq_mul, he₂_dot, mul_one]
  have hu₁_nn : 0 ≤ u₁ := by
    rw [← hu₁_eq]; simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hu₂_nn : 0 ≤ u₂ := by
    rw [← hu₂_eq]; simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  set r := Real.sqrt (u₁ + u₂)
  by_cases hr0 : r = 0
  · have hu12 : u₁ + u₂ = 0 := by
      have : r ^ 2 = u₁ + u₂ := Real.sq_sqrt (add_nonneg hu₁_nn hu₂_nn)
      nlinarith
    have hu₁0 : u₁ = 0 := by linarith
    have hu₂0 : u₂ = 0 := by linarith
    have hTe₁ : (horodeckiCorrMatrix ρ).mulVec e₁ = 0 := by
      ext i
      have hi : ((horodeckiCorrMatrix ρ).mulVec e₁ i) * ((horodeckiCorrMatrix ρ).mulVec e₁ i) ≤
          dotProduct ((horodeckiCorrMatrix ρ).mulVec e₁) ((horodeckiCorrMatrix ρ).mulVec e₁) :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((horodeckiCorrMatrix ρ).mulVec e₁ i)])
    have hTe₂ : (horodeckiCorrMatrix ρ).mulVec e₂ = 0 := by
      ext i
      have hi : ((horodeckiCorrMatrix ρ).mulVec e₂ i) * ((horodeckiCorrMatrix ρ).mulVec e₂ i) ≤
          dotProduct ((horodeckiCorrMatrix ρ).mulVec e₂) ((horodeckiCorrMatrix ρ).mulVec e₂) :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((horodeckiCorrMatrix ρ).mulVec e₂ i)])
    refine ⟨e₁, e₁, e₁, e₂, he₁, he₁, he₁, he₂, ?_⟩
    rw [chshExpectation_eq_bilinear, Matrix.mulVec_add, Matrix.mulVec_sub, hTe₁, hTe₂]
    simp [hr0]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    set c := Real.sqrt u₁ / r
    set s := Real.sqrt u₂ / r
    have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
      simp only [c, s, div_pow, Real.sq_sqrt hu₁_nn, Real.sq_sqrt hu₂_nn]
      rw [← add_div, div_eq_iff (pow_ne_zero 2 hr_pos.ne')]
      simp [r, Real.sq_sqrt (add_nonneg hu₁_nn hu₂_nn)]
    let b := c • e₁ + s • e₂
    let b' := c • e₁ - s • e₂
    have hb : ∑ i, b i ^ 2 = 1 := by
      have hb_dot : dotProduct b b = 1 := by
        simp only [b, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, he₁_dot, he₂_dot, horth, he₂₁_orth]
        nlinarith [hcs_sq]
      simpa [dotProduct, sq] using hb_dot
    have hb' : ∑ i, b' i ^ 2 = 1 := by
      have hb'_dot : dotProduct b' b' = 1 := by
        simp only [b', dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, he₁_dot, he₂_dot, horth, he₂₁_orth]
        nlinarith [hcs_sq]
      simpa [dotProduct, sq] using hb'_dot
    let a := if u₁ = 0 then e₁ else (Real.sqrt u₁)⁻¹ • (horodeckiCorrMatrix ρ).mulVec e₁
    let a' := if u₂ = 0 then e₂ else (Real.sqrt u₂)⁻¹ • (horodeckiCorrMatrix ρ).mulVec e₂
    have ha : ∑ i, a i ^ 2 = 1 := by
      by_cases hu₁ : u₁ = 0
      · simp [a, hu₁, he₁]
      · simp only [a, hu₁, ↓reduceIte]
        have ha_dot : dotProduct
            ((Real.sqrt u₁)⁻¹ • (horodeckiCorrMatrix ρ).mulVec e₁)
            ((Real.sqrt u₁)⁻¹ • (horodeckiCorrMatrix ρ).mulVec e₁) = 1 := by
          simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hu₁_eq]
          field_simp [hu₁]
          rw [Real.sq_sqrt hu₁_nn]
        simpa [dotProduct, sq] using ha_dot
    have ha' : ∑ i, a' i ^ 2 = 1 := by
      by_cases hu₂ : u₂ = 0
      · simp [a', hu₂, he₂]
      · simp only [a', hu₂, ↓reduceIte]
        have ha'_dot : dotProduct
            ((Real.sqrt u₂)⁻¹ • (horodeckiCorrMatrix ρ).mulVec e₂)
            ((Real.sqrt u₂)⁻¹ • (horodeckiCorrMatrix ρ).mulVec e₂) = 1 := by
          simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hu₂_eq]
          field_simp [hu₂]
          rw [Real.sq_sqrt hu₂_nn]
        simpa [dotProduct, sq] using ha'_dot
    have hdot_a : dotProduct a ((horodeckiCorrMatrix ρ).mulVec e₁) = Real.sqrt u₁ := by
      by_cases hu₁ : u₁ = 0
      · have hTe₁ : (horodeckiCorrMatrix ρ).mulVec e₁ = 0 := by
          ext i
          have hi : ((horodeckiCorrMatrix ρ).mulVec e₁ i) * ((horodeckiCorrMatrix ρ).mulVec e₁ i) ≤
              dotProduct ((horodeckiCorrMatrix ρ).mulVec e₁) ((horodeckiCorrMatrix ρ).mulVec e₁) :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((horodeckiCorrMatrix ρ).mulVec e₁ i)])
        simp [a, hu₁, hTe₁]
      · simp only [a, hu₁, ↓reduceIte, smul_dotProduct, smul_eq_mul, hu₁_eq]
        have hsq_pos : 0 < Real.sqrt u₁ := Real.sqrt_pos.mpr (lt_of_le_of_ne hu₁_nn (Ne.symm hu₁))
        calc (Real.sqrt u₁)⁻¹ * u₁ = (Real.sqrt u₁)⁻¹ * (Real.sqrt u₁ * Real.sqrt u₁) := by
              rw [Real.mul_self_sqrt hu₁_nn]
          _ = Real.sqrt u₁ := by rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
    have hdot_a' : dotProduct a' ((horodeckiCorrMatrix ρ).mulVec e₂) = Real.sqrt u₂ := by
      by_cases hu₂ : u₂ = 0
      · have hTe₂ : (horodeckiCorrMatrix ρ).mulVec e₂ = 0 := by
          ext i
          have hi : ((horodeckiCorrMatrix ρ).mulVec e₂ i) * ((horodeckiCorrMatrix ρ).mulVec e₂ i) ≤
              dotProduct ((horodeckiCorrMatrix ρ).mulVec e₂) ((horodeckiCorrMatrix ρ).mulVec e₂) :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((horodeckiCorrMatrix ρ).mulVec e₂ i)])
        simp [a', hu₂, hTe₂]
      · simp only [a', hu₂, ↓reduceIte, smul_dotProduct, smul_eq_mul, hu₂_eq]
        have hsq_pos : 0 < Real.sqrt u₂ := Real.sqrt_pos.mpr (lt_of_le_of_ne hu₂_nn (Ne.symm hu₂))
        calc (Real.sqrt u₂)⁻¹ * u₂ = (Real.sqrt u₂)⁻¹ * (Real.sqrt u₂ * Real.sqrt u₂) := by
              rw [Real.mul_self_sqrt hu₂_nn]
          _ = Real.sqrt u₂ := by rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
    refine ⟨a, a', b, b', ha, ha', hb, hb', ?_⟩
    have hb_add : b + b' = (2 * c) • e₁ := by
      ext i; simp [b, b']; ring
    have hb_sub : b - b' = (2 * s) • e₂ := by
      ext i; simp [b, b']; ring
    rw [chshExpectation_eq_bilinear, hb_add, hb_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot_a, hdot_a']
    simp only [c, s]
    calc 2 * (Real.sqrt u₁ / r) * Real.sqrt u₁ + 2 * (Real.sqrt u₂ / r) * Real.sqrt u₂
        = 2 * (Real.sqrt u₁ ^ 2 + Real.sqrt u₂ ^ 2) / r := by ring
      _ = 2 * (u₁ + u₂) / r := by rw [Real.sq_sqrt hu₁_nn, Real.sq_sqrt hu₂_nn]
      _ = 2 * (r * r) / r := by rw [Real.mul_self_sqrt (add_nonneg hu₁_nn hu₂_nn)]
      _ = 2 * r := by rw [← mul_assoc, mul_div_cancel_right₀ _ hr_pos.ne']

/-- Existence of sorted eigenvalues `u₁ ≥ u₂ ≥ u₃ ≥ 0` and orthonormal top-two eigenvectors
`e₁, e₂` of `U = horodeckiMatrix ρ` for any two-qubit state `ρ`. -/
theorem exists_horodecki_spectral_data
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ∃ (u₁ u₂ u₃ : ℝ) (e₁ e₂ : Fin 3 → ℝ),
      (0 ≤ u₃ ∧ u₃ ≤ u₂ ∧ u₂ ≤ u₁) ∧
      u₁ + u₂ + u₃ = (horodeckiMatrix ρ).trace ∧
      (∀ v : Fin 3 → ℝ, ∑ i, v i ^ 2 = 1 →
        u₃ ≤ dotProduct v ((horodeckiMatrix ρ).mulVec v)) ∧
      (∑ i, e₁ i ^ 2 = 1) ∧ (∑ i, e₂ i ^ 2 = 1) ∧
      dotProduct e₁ e₂ = 0 ∧
      (horodeckiMatrix ρ).mulVec e₁ = u₁ • e₁ ∧
      (horodeckiMatrix ρ).mulVec e₂ = u₂ • e₂ := by
  have hU := horodeckiMatrix_isHermitian ρ
  have hU_psd := horodeckiMatrix_posSemidef ρ
  let ev := hU.eigenvalues
  let b := hU.eigenvectorBasis
  have heig_vec (k : Fin 3) : (horodeckiMatrix ρ).mulVec (b k).ofLp = ev k • (b k).ofLp := by
    have h1 := hU.mulVec_eigenvectorBasis k
    simpa [ev, b] using h1
  have hnorm (k : Fin 3) : ∑ i, (b k).ofLp i ^ 2 = 1 := by
    have h1 : inner ℝ (b k) (b k) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct, sq] using h1
  have horth_idx {i j : Fin 3} (hij : i ≠ j) : dotProduct (b i).ofLp (b j).ofLp = 0 := by
    have h1 : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hij
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [dotProduct_comm]
    simpa [dotProduct] using h1
  have htr : ev 0 + ev 1 + ev 2 = (horodeckiMatrix ρ).trace := by
    rw [hU.trace_eq_sum_eigenvalues, Fin.sum_univ_three]
    simp [ev]
  have hmin_all (v : Fin 3 → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
      min (ev 0) (min (ev 1) (ev 2)) ≤ dotProduct v ((horodeckiMatrix ρ).mulVec v) := by
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
    let c : Fin 3 → ℝ := fun j ↦ (b.repr x).ofLp j
    have hx_norm : ∑ j : Fin 3, c j ^ 2 = 1 := by
      have hnorm_eq : ‖b.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [b.repr.norm_map x]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm_eq
      simp only [Real.norm_eq_abs, sq_abs] at hnorm_eq
      simpa [c, x] using hnorm_eq.trans hv
    have hv_decomp : v = ∑ j : Fin 3, c j • (b j).ofLp := by
      have h1 := congr_arg WithLp.ofLp (b.sum_repr x).symm
      simpa [x, c] using h1
    have hUv : (horodeckiMatrix ρ).mulVec v = ∑ j : Fin 3, (c j * ev j) • (b j).ofLp := by
      rw [hv_decomp, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, heig_vec j, smul_smul]
    have hdot_b (j k : Fin 3) :
        dotProduct (b j).ofLp (b k).ofLp = if j = k then 1 else 0 := by
      by_cases hjk : j = k
      · subst hjk
        simpa [dotProduct, sq] using hnorm j
      · simpa [hjk] using horth_idx hjk
    have hquad : dotProduct v ((horodeckiMatrix ρ).mulVec v) =
        ∑ j : Fin 3, ev j * c j ^ 2 := by
      rw [hUv, hv_decomp, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_sum]
      simp only [smul_dotProduct, dotProduct_smul, hdot_b, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hquad, Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hx_norm
    set m := min (ev 0) (min (ev 1) (ev 2))
    have hm0 : m * c 0 ^ 2 ≤ ev 0 * c 0 ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg (c 0))
    have hm1 : m * c 1 ^ 2 ≤ ev 1 * c 1 ^ 2 :=
      mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (sq_nonneg (c 1))
    have hm2 : m * c 2 ^ 2 ≤ ev 2 * c 2 ^ 2 :=
      mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (sq_nonneg (c 2))
    have hm_eq : m = m * c 0 ^ 2 + m * c 1 ^ 2 + m * c 2 ^ 2 := by
      rw [← mul_add, ← mul_add, hx_norm, mul_one]
    linarith
  have step (i₁ i₂ i₃ : Fin 3) (h12 : i₁ ≠ i₂)
      (hord : ev i₃ ≤ ev i₂ ∧ ev i₂ ≤ ev i₁) (hsum : ev i₁ + ev i₂ + ev i₃ = ev 0 + ev 1 + ev 2)
      (hm : ev i₃ = min (ev 0) (min (ev 1) (ev 2))) :
      ∃ (u₁ u₂ u₃ : ℝ) (e₁ e₂ : Fin 3 → ℝ),
        (0 ≤ u₃ ∧ u₃ ≤ u₂ ∧ u₂ ≤ u₁) ∧
        u₁ + u₂ + u₃ = (horodeckiMatrix ρ).trace ∧
        (∀ v : Fin 3 → ℝ, ∑ i, v i ^ 2 = 1 →
          u₃ ≤ dotProduct v ((horodeckiMatrix ρ).mulVec v)) ∧
        (∑ i, e₁ i ^ 2 = 1) ∧ (∑ i, e₂ i ^ 2 = 1) ∧
        dotProduct e₁ e₂ = 0 ∧
        (horodeckiMatrix ρ).mulVec e₁ = u₁ • e₁ ∧
        (horodeckiMatrix ρ).mulVec e₂ = u₂ • e₂ :=
    ⟨ev i₁, ev i₂, ev i₃, (b i₁).ofLp, (b i₂).ofLp,
      ⟨hU_psd.eigenvalues_nonneg i₃, hord.1, hord.2⟩,
      hsum.trans htr,
      fun v hv ↦ hm ▸ hmin_all v hv,
      hnorm i₁, hnorm i₂, horth_idx h12, heig_vec i₁, heig_vec i₂⟩
  rcases le_total (ev 0) (ev 1) with h01 | h10
  · rcases le_total (ev 1) (ev 2) with h12 | h21
    · exact step 2 1 0 (by decide) ⟨h01, h12⟩ (by ring)
        (le_antisymm (le_min le_rfl (le_min h01 (le_trans h01 h12))) (min_le_left _ _))
    · rcases le_total (ev 0) (ev 2) with h02 | h20
      · exact step 1 2 0 (by decide) ⟨h02, h21⟩ (by ring)
          (le_antisymm (le_min le_rfl (le_min h01 h02)) (min_le_left _ _))
      · exact step 1 0 2 (by decide) ⟨h20, h01⟩ (by ring)
          (le_antisymm (le_min h20 (le_min h21 le_rfl))
            (le_trans (min_le_right _ _) (min_le_right _ _)))
  · rcases le_total (ev 0) (ev 2) with h02 | h20
    · exact step 2 0 1 (by decide) ⟨h10, h02⟩ (by ring)
        (le_antisymm (le_min h10 (le_min le_rfl (le_trans h10 h02)))
          (le_trans (min_le_right _ _) (min_le_left _ _)))
    · rcases le_total (ev 1) (ev 2) with h12 | h21
      · exact step 0 2 1 (by decide) ⟨h12, h20⟩ (by ring)
          (le_antisymm (le_min h10 (le_min le_rfl h12))
            (le_trans (min_le_right _ _) (min_le_left _ _)))
      · exact step 0 1 2 (by decide) ⟨h21, h10⟩ (by ring)
          (le_antisymm (le_min (le_trans h21 h10) (le_min h21 le_rfl))
            (le_trans (min_le_right _ _) (min_le_right _ _)))

/-! ### A.2–A.3 Single-Excitation Correlation Matrix and Analytic Bell Parameter -/

private theorem trace_singleExcitation_mul_pauliKron (α₁ α₂ : ℂ) (i j : Fin 3) :
    (singleExcitationState α₁ α₂ * (pauliVec i ⊗ₖ pauliVec j)).trace =
      (α₁ * star α₂) * (pauliVec i 0 1 * pauliVec j 1 0) +
      (α₂ * star α₁) * (pauliVec i 1 0 * pauliVec j 0 1) +
      ((‖α₁‖ ^ 2 : ℝ) : ℂ) * (pauliVec i 1 1 * pauliVec j 0 0) +
      ((‖α₂‖ ^ 2 : ℝ) : ℂ) * (pauliVec i 0 0 * pauliVec j 1 1) +
      ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ) * (pauliVec i 0 0 * pauliVec j 0 0) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    singleExcitationState_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq, Fin.isValue,
    zero_ne_one, one_ne_zero, ↓reduceIte, and_false, and_true,
    zero_mul, add_zero, zero_add]
  ring

/-- Explicit two-qubit correlation matrix `T(t)` for `singleExcitationState α₁ α₂`
(Appendix A.3, Eq. `T(t)`):
`T 0 0 = T 1 1 = 2 Re(α₂ α₁*)`, `T 0 1 = -T 1 0 = 2 Im(α₂ α₁*)`,
`T 2 2 = 1 - 2 ‖α₁‖² - 2 ‖α₂‖²`, and `0` elsewhere. -/
theorem horodeckiCorrMatrix_singleExcitationState (α₁ α₂ : ℂ) :
    horodeckiCorrMatrix (singleExcitationState α₁ α₂) =
      !![2 * (α₂ * star α₁).re, 2 * (α₂ * star α₁).im, 0;
         -(2 * (α₂ * star α₁).im), 2 * (α₂ * star α₁).re, 0;
         0, 0, 1 - 2 * ‖α₁‖ ^ 2 - 2 * ‖α₂‖ ^ 2] := by
  have hp0 : pauliVec 0 0 0 = 0 ∧ pauliVec 0 0 1 = 1 ∧
      pauliVec 0 1 0 = 1 ∧ pauliVec 0 1 1 = 0 := by simp
  have hp1 : pauliVec 1 0 0 = 0 ∧ pauliVec 1 0 1 = -I ∧
      pauliVec 1 1 0 = I ∧ pauliVec 1 1 1 = 0 := by simp
  have hp2 : pauliVec 2 0 0 = 1 ∧ pauliVec 2 0 1 = 0 ∧
      pauliVec 2 1 0 = 0 ∧ pauliVec 2 1 1 = -1 := by simp
  have hconj : α₁ * star α₂ = star (α₂ * star α₁) := by
    rw [star_mul, star_star, mul_comm]
  ext i j
  have h00 : horodeckiCorrMatrix (singleExcitationState α₁ α₂) 0 0 =
      2 * (α₂ * star α₁).re := by
    rw [horodeckiCorrMatrix_apply, trace_singleExcitation_mul_pauliKron,
      hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2]
    have h :
        (α₁ * star α₂) * (1 * 1) + (α₂ * star α₁) * (1 * 1) +
          ((‖α₁‖ ^ 2 : ℝ) : ℂ) * (0 * 0) + ((‖α₂‖ ^ 2 : ℝ) : ℂ) * (0 * 0) +
          ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ) * (0 * 0) =
        star (α₂ * star α₁) + α₂ * star α₁ := by
      rw [hconj]; ring
    rw [h, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have h01 : horodeckiCorrMatrix (singleExcitationState α₁ α₂) 0 1 =
      2 * (α₂ * star α₁).im := by
    rw [horodeckiCorrMatrix_apply, trace_singleExcitation_mul_pauliKron,
      hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2]
    have h :
        (α₁ * star α₂) * (1 * I) + (α₂ * star α₁) * (1 * -I) +
          ((‖α₁‖ ^ 2 : ℝ) : ℂ) * (0 * 0) + ((‖α₂‖ ^ 2 : ℝ) : ℂ) * (0 * 0) +
          ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ) * (0 * 0) =
        (star (α₂ * star α₁) - α₂ * star α₁) * I := by
      rw [hconj]; ring
    rw [h, Complex.mul_I_re, Complex.sub_im, Complex.star_def, Complex.conj_im]
    ring
  have h02 : horodeckiCorrMatrix (singleExcitationState α₁ α₂) 0 2 = 0 := by
    rw [horodeckiCorrMatrix_apply, trace_singleExcitation_mul_pauliKron,
      hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2, hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2]
    simp
  have h10 : horodeckiCorrMatrix (singleExcitationState α₁ α₂) 1 0 =
      -(2 * (α₂ * star α₁).im) := by
    rw [horodeckiCorrMatrix_apply, trace_singleExcitation_mul_pauliKron,
      hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2]
    have h :
        (α₁ * star α₂) * (-I * 1) + (α₂ * star α₁) * (I * 1) +
          ((‖α₁‖ ^ 2 : ℝ) : ℂ) * (0 * 0) + ((‖α₂‖ ^ 2 : ℝ) : ℂ) * (0 * 0) +
          ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ) * (0 * 0) =
        (α₂ * star α₁ - star (α₂ * star α₁)) * I := by
      rw [hconj]; ring
    rw [h, Complex.mul_I_re, Complex.sub_im, Complex.star_def, Complex.conj_im]
    ring
  have h11 : horodeckiCorrMatrix (singleExcitationState α₁ α₂) 1 1 =
      2 * (α₂ * star α₁).re := by
    rw [horodeckiCorrMatrix_apply, trace_singleExcitation_mul_pauliKron,
      hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2]
    have hI : (-I : ℂ) * I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hI' : (I : ℂ) * -I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    have h :
        (α₁ * star α₂) * (-I * I) + (α₂ * star α₁) * (I * -I) +
          ((‖α₁‖ ^ 2 : ℝ) : ℂ) * (0 * 0) + ((‖α₂‖ ^ 2 : ℝ) : ℂ) * (0 * 0) +
          ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ) * (0 * 0) =
        star (α₂ * star α₁) + α₂ * star α₁ := by
      rw [hI, hI', hconj]; ring
    rw [h, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have h12 : horodeckiCorrMatrix (singleExcitationState α₁ α₂) 1 2 = 0 := by
    rw [horodeckiCorrMatrix_apply, trace_singleExcitation_mul_pauliKron,
      hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2, hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2]
    simp
  have h20 : horodeckiCorrMatrix (singleExcitationState α₁ α₂) 2 0 = 0 := by
    rw [horodeckiCorrMatrix_apply, trace_singleExcitation_mul_pauliKron,
      hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2]
    simp
  have h21 : horodeckiCorrMatrix (singleExcitationState α₁ α₂) 2 1 = 0 := by
    rw [horodeckiCorrMatrix_apply, trace_singleExcitation_mul_pauliKron,
      hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2]
    simp
  have h22 : horodeckiCorrMatrix (singleExcitationState α₁ α₂) 2 2 =
      1 - 2 * ‖α₁‖ ^ 2 - 2 * ‖α₂‖ ^ 2 := by
    rw [horodeckiCorrMatrix_apply, trace_singleExcitation_mul_pauliKron,
      hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2]
    simp only [mul_zero, zero_add, mul_one, mul_neg, Complex.add_re,
      Complex.neg_re, Complex.ofReal_re]
    ring
  fin_cases i <;> fin_cases j <;>
    first
    | exact h00 | exact h01 | exact h02
    | exact h10 | exact h11 | exact h12
    | exact h20 | exact h21 | exact h22

/-- Polar-phase form of `horodeckiCorrMatrix (singleExcitationState α₁ α₂)` matching Eq. `T(t)`
(`Manuscript.tex` lines 398–406) when `α₂ * star α₁ = √(P₁ P₂) exp(i φ)`. -/
theorem horodeckiCorrMatrix_singleExcitationState_polar {α₁ α₂ : ℂ} {P₁ P₂ φ : ℝ}
    (hP₁ : ‖α₁‖ ^ 2 = P₁) (hP₂ : ‖α₂‖ ^ 2 = P₂)
    (hpolar : α₂ * star α₁ = ((Real.sqrt (P₁ * P₂) : ℝ) : ℂ) * Complex.exp (I * (φ : ℂ))) :
    horodeckiCorrMatrix (singleExcitationState α₁ α₂) =
      !![2 * Real.sqrt (P₁ * P₂) * Real.cos φ, 2 * Real.sqrt (P₁ * P₂) * Real.sin φ, 0;
         -(2 * Real.sqrt (P₁ * P₂) * Real.sin φ), 2 * Real.sqrt (P₁ * P₂) * Real.cos φ, 0;
         0, 0, 1 - 2 * P₁ - 2 * P₂] := by
  have hre : (α₂ * star α₁).re = Real.sqrt (P₁ * P₂) * Real.cos φ := by
    rw [hpolar, Complex.re_ofReal_mul, mul_comm I, Complex.exp_mul_I, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : (α₂ * star α₁).im = Real.sqrt (P₁ * P₂) * Real.sin φ := by
    rw [hpolar, Complex.im_ofReal_mul, mul_comm I, Complex.exp_mul_I, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [horodeckiCorrMatrix_singleExcitationState, hre, him, hP₁, hP₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Diagonal Horodecki matrix `U = Tᵀ T = diag(4 P₁ P₂, 4 P₁ P₂, (1 - 2 P₁ - 2 P₂)²)`
for the single-excitation state (`Manuscript.tex` lines 409–414). -/
theorem horodeckiMatrix_singleExcitationState (α₁ α₂ : ℂ) :
    horodeckiMatrix (singleExcitationState α₁ α₂) =
      Matrix.diagonal ![4 * ‖α₁‖ ^ 2 * ‖α₂‖ ^ 2, 4 * ‖α₁‖ ^ 2 * ‖α₂‖ ^ 2,
        (1 - 2 * ‖α₁‖ ^ 2 - 2 * ‖α₂‖ ^ 2) ^ 2] := by
  have hnorm : ((α₂ * star α₁).re) ^ 2 + ((α₂ * star α₁).im) ^ 2 = ‖α₁‖ ^ 2 * ‖α₂‖ ^ 2 := by
    have h1 : Complex.normSq (α₂ * star α₁) = ‖α₂ * star α₁‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [Complex.normSq_apply, norm_mul, norm_star, mul_pow, mul_comm (‖α₂‖ ^ 2)] at h1
    linarith
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hnorm
  rw [horodeckiMatrix_def, horodeckiCorrMatrix_singleExcitationState]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith

/-- The Horodecki formula `2 √(u₁ + u₂)` for the sorted eigenvalues `u₁ ≥ u₂ ≥ u₃` of
`U = horodeckiMatrix (singleExcitationState α₁ α₂)` equals `singleExcitationSmax ‖α₁‖² ‖α₂‖²`. -/
theorem horodeckiSmax_singleExcitationState (α₁ α₂ : ℂ) {u₁ u₂ u₃ : ℝ}
    (hu_ord : u₃ ≤ u₂ ∧ u₂ ≤ u₁)
    (hu_spec : Multiset.ofList [u₁, u₂, u₃] =
      Multiset.ofList [4 * ‖α₁‖ ^ 2 * ‖α₂‖ ^ 2, 4 * ‖α₁‖ ^ 2 * ‖α₂‖ ^ 2,
        (1 - 2 * ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 - ‖α₂‖ ^ 2) ^ 2]) :
    2 * Real.sqrt (u₁ + u₂) = singleExcitationSmax (‖α₁‖ ^ 2) (‖α₂‖ ^ 2) := by
  set x := 4 * ‖α₁‖ ^ 2 * ‖α₂‖ ^ 2
  set z := (1 - 2 * ‖α₁‖ ^ 2 - 2 * ‖α₂‖ ^ 2) ^ 2
  have hz_eq : (1 - 2 * ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 - ‖α₂‖ ^ 2) ^ 2 = z := by
    dsimp only [z]; ring
  rw [hz_eq] at hu_spec
  have hsum : u₁ + u₂ + u₃ = x + x + z := by
    have h := congr_arg Multiset.sum hu_spec
    simpa [add_assoc] using h
  have hu_mem : ∀ w ∈ ([u₁, u₂, u₃] : List ℝ), w = x ∨ w = z := by
    intro w hw
    have hw' : w ∈ Multiset.ofList [x, x, z] := hu_spec ▸ Multiset.mem_coe.mpr hw
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> simp
  have hu1_cases : u₁ = x ∨ u₁ = z := hu_mem u₁ (by simp)
  have hu2_cases : u₂ = x ∨ u₂ = z := hu_mem u₂ (by simp)
  have hu3_cases : u₃ = x ∨ u₃ = z := hu_mem u₃ (by simp)
  have hu12 : u₁ + u₂ = x + max x z := by
    by_cases hxz : x ≤ z
    · rw [max_eq_right hxz]
      rcases hu3_cases with rfl | rfl
      · linarith
      · rcases hu1_cases with rfl | h1z <;> rcases hu2_cases with rfl | h2z <;>
          linarith [hu_ord.1, hu_ord.2]
    · push Not at hxz
      rw [max_eq_left hxz.le]
      rcases hu1_cases with rfl | rfl
      · rcases hu2_cases with rfl | rfl
        · ring
        · linarith [hu_ord.1]
      · rcases hu2_cases with rfl | rfl <;> linarith [hu_ord.1, hu_ord.2]
  rw [singleExcitationSmax_def, hu12]

/-- Tsirelson bound (`Manuscript.tex` lines 351 and 423): `S_max(P₁, P₂) ≤ 2 √2` on the
physical single-excitation simplex `0 ≤ P₁, 0 ≤ P₂, P₁ + P₂ ≤ 1`. -/
theorem singleExcitationSmax_le_tsirelson {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hsum : P₁ + P₂ ≤ 1) :
    singleExcitationSmax P₁ P₂ ≤ 2 * Real.sqrt 2 := by
  rw [singleExcitationSmax_def]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have hprod : 4 * P₁ * P₂ ≤ 1 := by
    nlinarith [sq_nonneg (P₁ - P₂), sq_nonneg (1 - P₁ - P₂)]
  have hdiag : (1 - 2 * P₁ - 2 * P₂) ^ 2 ≤ 1 := by
    nlinarith
  have hmax : max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2) ≤ 1 :=
    max_le hprod hdiag
  linarith

/-- Equal-population plateau (`Manuscript.tex` line 423):
`S_max(1/4, 1/4) = 2 √(0.5) = √2`. -/
theorem singleExcitationSmax_quarter_quarter :
    singleExcitationSmax (1 / 4) (1 / 4) = Real.sqrt 2 := by
  rw [singleExcitationSmax_def]
  have harg : 4 * ((1 : ℝ) / 4) * (1 / 4) +
      max (4 * ((1 : ℝ) / 4) * (1 / 4)) ((1 - 2 * (1 / 4) - 2 * (1 / 4)) ^ 2) = 1 / 2 := by
    norm_num
  rw [harg, one_div, Real.sqrt_inv]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  calc 2 * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [hsq]
    _ = Real.sqrt 2 := by rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Single-qubit localization dip (`Manuscript.tex` line 423): `S_max(1, 0) = 2`. -/
theorem singleExcitationSmax_one_zero :
    singleExcitationSmax 1 0 = 2 := by
  rw [singleExcitationSmax_def]
  norm_num

/-- Single-qubit localization dip (`Manuscript.tex` line 423): `S_max(0, 1) = 2`. -/
theorem singleExcitationSmax_zero_one :
    singleExcitationSmax 0 1 = 2 := by
  rw [singleExcitationSmax_def]
  norm_num

/-- Ground-state classical limit: `S_max(0, 0) = 2`. -/
theorem singleExcitationSmax_zero_zero :
    singleExcitationSmax 0 0 = 2 := by
  rw [singleExcitationSmax_def]
  norm_num

/-- Maximally entangled Bell-state peak (`Manuscript.tex` line 423):
`S_max(1/2, 1/2) = 2 √2`. -/
theorem singleExcitationSmax_half_half :
    singleExcitationSmax (1 / 2) (1 / 2) = 2 * Real.sqrt 2 := by
  rw [singleExcitationSmax_def]
  norm_num

/-- Bell nonlocality threshold (`Manuscript.tex` line 370 and Eq. `eq:SmaxPiecewise`):
CHSH violation `2 < S_max(P₁, P₂)` holds if and only if
`1/8 < P₁ P₂ ∨ (P₁ + P₂)(1 - P₁ - P₂) < P₁ P₂`. -/
theorem two_lt_singleExcitationSmax_iff (P₁ P₂ : ℝ) :
    2 < singleExcitationSmax P₁ P₂ ↔
      1 / 8 < P₁ * P₂ ∨ (P₁ + P₂) * (1 - P₁ - P₂) < P₁ * P₂ := by
  rw [singleExcitationSmax_def]
  have hsqrt_iff :
      2 < 2 * Real.sqrt (4 * P₁ * P₂ + max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2)) ↔
        1 < 4 * P₁ * P₂ + max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2) := by
    constructor
    · intro h
      have h1 : 1 < Real.sqrt (4 * P₁ * P₂ + max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2)) := by
        linarith
      have hpos : 0 < 4 * P₁ * P₂ + max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2) :=
        Real.sqrt_pos.mp (by linarith)
      nlinarith [Real.sq_sqrt hpos.le]
    · intro h
      have h1 : 1 < Real.sqrt (4 * P₁ * P₂ + max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2)) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (4 * P₁ * P₂ + max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2)) :=
            Real.sqrt_lt_sqrt (by norm_num) h
      linarith
  rw [hsqrt_iff]
  have hid : 4 * P₁ * P₂ + (1 - 2 * P₁ - 2 * P₂) ^ 2 - 1 =
      4 * (P₁ * P₂ - (P₁ + P₂) * (1 - P₁ - P₂)) := by ring
  constructor
  · intro h
    rcases lt_max_iff.mp (by linarith : 1 - 4 * P₁ * P₂ <
        max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2)) with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (h1 | h2)
    · have hlt : 1 < 4 * P₁ * P₂ + 4 * P₁ * P₂ := by linarith
      linarith [le_max_left (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2)]
    · have hlt : 1 < 4 * P₁ * P₂ + (1 - 2 * P₁ - 2 * P₂) ^ 2 := by linarith
      linarith [le_max_right (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2)]

/-- Dark-state freezing and bright-state revival regime (`Manuscript.tex` lines 155–166,
423, and Fig. 1): when the symmetric dark amplitude stays frozen at `‖s‖² = 1/2` and the
antisymmetric bright amplitude revives with `‖a‖² = 1/2` and relative phase `θ` so that
`a = exp(i θ) s`, the qubit populations are `P₁ = (1 + cos θ) / 2` and
`P₂ = (1 - cos θ) / 2`, the maximal CHSH parameter is `S_max = 2 √(1 + sin² θ)`, and Bell
nonlocality `2 < S_max` holds if and only if `sin θ ≠ 0`. -/
theorem singleExcitationSmax_darkFreezing_revival {s a : ℂ} {θ : ℝ}
    (hs : ‖s‖ ^ 2 = 1 / 2) (ha : a = Complex.exp (I * (θ : ℂ)) * s) :
    ‖alphaOne s a‖ ^ 2 = (1 + Real.cos θ) / 2 ∧
      ‖alphaTwo s a‖ ^ 2 = (1 - Real.cos θ) / 2 ∧
      singleExcitationSmax (‖alphaOne s a‖ ^ 2) (‖alphaTwo s a‖ ^ 2) =
        2 * Real.sqrt (1 + Real.sin θ ^ 2) ∧
      (2 < singleExcitationSmax (‖alphaOne s a‖ ^ 2) (‖alphaTwo s a‖ ^ 2) ↔
        Real.sin θ ≠ 0) := by
  have hexp : Complex.exp (I * (θ : ℂ)) =
      ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I]
    simp
  have hnorm_one_add :
      ‖(1 : ℂ) + Complex.exp (I * (θ : ℂ))‖ ^ 2 = 2 * (1 + Real.cos θ) := by
    rw [← Complex.normSq_eq_norm_sq, hexp, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im, Complex.ofReal_im,
      Complex.mul_im]
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  have hnorm_one_sub :
      ‖(1 : ℂ) - Complex.exp (I * (θ : ℂ))‖ ^ 2 = 2 * (1 - Real.cos θ) := by
    rw [← Complex.normSq_eq_norm_sq, hexp, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.one_im,
      Complex.ofReal_im, Complex.mul_im]
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  have hP₁ : ‖alphaOne s a‖ ^ 2 = (1 + Real.cos θ) / 2 := by
    have hfact : s + a = (1 + Complex.exp (I * (θ : ℂ))) * s := by rw [ha]; ring
    rw [alphaOne_def, hfact, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt (by norm_num),
      hnorm_one_add, hs]
    ring
  have hP₂ : ‖alphaTwo s a‖ ^ 2 = (1 - Real.cos θ) / 2 := by
    have hfact : s - a = (1 - Complex.exp (I * (θ : ℂ))) * s := by rw [ha]; ring
    rw [alphaTwo_def, hfact, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt (by norm_num),
      hnorm_one_sub, hs]
    ring
  have hSmax : singleExcitationSmax (‖alphaOne s a‖ ^ 2) (‖alphaTwo s a‖ ^ 2) =
      2 * Real.sqrt (1 + Real.sin θ ^ 2) := by
    rw [hP₁, hP₂, singleExcitationSmax_def]
    have hprod : 4 * ((1 + Real.cos θ) / 2) * ((1 - Real.cos θ) / 2) = Real.sin θ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      linarith
    have hdiag : (1 - 2 * ((1 + Real.cos θ) / 2) - 2 * ((1 - Real.cos θ) / 2)) ^ 2 = 1 := by
      ring
    have hle : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    rw [hprod, hdiag, max_eq_right hle, add_comm]
  refine ⟨hP₁, hP₂, hSmax, ?_⟩
  rw [hSmax]
  have hnn : 0 ≤ 1 + Real.sin θ ^ 2 := by positivity
  constructor
  · intro h
    have h1 : 1 < Real.sqrt (1 + Real.sin θ ^ 2) := by linarith
    have hlt : 1 < 1 + Real.sin θ ^ 2 := by nlinarith [Real.sq_sqrt hnn]
    exact sq_pos_iff.mp (by linarith)
  · intro hsin
    have hpos : 0 < Real.sin θ ^ 2 := sq_pos_iff.mpr hsin
    have hlt : 1 < Real.sqrt (1 + Real.sin θ ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + Real.sin θ ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith

end

end Papers.arxiv_2508_07046
