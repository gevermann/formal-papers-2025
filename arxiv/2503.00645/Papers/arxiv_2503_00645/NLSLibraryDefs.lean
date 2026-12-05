module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00645.NLSWeakLax

/-!
# 12-Matrix NLS Operator Library, Parameter Counts, and Embeddings

Definitions, sparsity counts, admissibility predicates, and operator embeddings for the 12-matrix
NLS SILO library from Section 5 of Adriazola, Zhu, Kevrekidis, and Aceves,
*Computer Assisted Discovery of Integrability via SILO: Sparse Identification of Lax Operators*
(`arXiv:2503.00645v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **12-matrix operator library (`NLSLibraryL`, `NLSLibraryP`)**:
   parameterization of `L̃ = σ₁ ∂_x + σ₂ ψ + σ₃ ψ^*` (`3` matrices) and the `9`-matrix quadratic
   operator ansatz `P̃`, together with entrywise `ℓ⁰` counts (`matNonzeroCount`,
   `nlsLibraryLCount`, `nlsLibraryPCount`, `nlsLibraryTotalCount`) and the real parameter counts
   `12`, `96`, and `64` (`nlsLibrary_matrixCount`, `nlsLibrary_realParamCount`,
   `nlsLibrary_reducedRealParamCount`).
2. **Zakharov–Shabat embedding (`embedZakharovShabatL`, `embedZakharovShabatP`)**:
   proof that the classical Zakharov–Shabat Lax pair `(zsLaxL p, zsLaxP p)` embeds into the
   reduced 64-parameter subspace (`σ₉ = σ₁₀ = σ₁₁ = σ₁₂ = 0`) and agrees pointwise with
   `nlsLibraryLOp` and `nlsLibraryPOp`.
3. **Weak NLS embedding and admissibility (`embedWeakTwoL`, `embedWeakTwoP`,
   `IsWeakNLSLaxPair`)**:
   proof that `(embedWeakTwoL α, embedWeakTwoP β γ)` (`α ≠ 0`) has `3` nonzero scalar entries and
   weakly reproduces `i ψ_t = β ψ_{xx} + γ |ψ|^2 ψ` over `C_c^∞(ℝ; ℂ)`.

## Source correspondence

- `main.tex`, Section 5, lines 672–706 and 761–791 (`eq:ZakShab`,
  `thm:weakNLS2`).

## Formalization Notes

- None for the library definitions, parameter counts, and embeddings in this module (the sign
  convention in `IsWeakNLSLaxPair` follows the faithful equation `i ψ_t = β ψ_{xx} + γ |ψ|^2 ψ`).
-/

namespace Papers.arxiv_2503_00645

open scoped ContDiff SchwartzMap

public section

noncomputable section

/-! ### 1. 12-Matrix NLS Operator Library and Parameter Counts -/

/-- The 3-matrix ansatz `L̃ = σ₁ ∂_x + σ₂ ψ + σ₃ ψ^*`. -/
@[ext]
structure NLSLibraryL where
  /-- Matrix coefficient of `∂_x`. -/
  σ₁ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `ψ`. -/
  σ₂ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `ψ^*`. -/
  σ₃ : Fin 2 → Fin 2 → ℂ

/-- The 9-matrix quadratic ansatz `P̃`. -/
@[ext]
structure NLSLibraryP where
  /-- Matrix coefficient of `∂_x^2`. -/
  σ₄ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `∂_x`. -/
  σ₅ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `ψ_x`. -/
  σ₆ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `ψ_x^*`. -/
  σ₇ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `|ψ|^2`. -/
  σ₈ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `ψ^2`. -/
  σ₉ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `(ψ^*)^2`. -/
  σ₁₀ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `ψ`. -/
  σ₁₁ : Fin 2 → Fin 2 → ℂ
  /-- Matrix coefficient of `ψ^*`. -/
  σ₁₂ : Fin 2 → Fin 2 → ℂ

/-- Action of `L̃(ψ)` on `w`. -/
def nlsLibraryLOp (L : NLSLibraryL) (ψ : ℝ → ℂ)
    (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2) : ℂ :=
  ∑ j : Fin 2,
    (L.σ₁ i j * deriv (w j) x + L.σ₂ i j * ψ x * w j x + L.σ₃ i j * star (ψ x) * w j x)

/-- Pointwise evaluation formula for `nlsLibraryLOp`. -/
theorem nlsLibraryLOp_def (L : NLSLibraryL) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2) :
    nlsLibraryLOp L ψ w x i = ∑ j : Fin 2,
      (L.σ₁ i j * deriv (w j) x + L.σ₂ i j * ψ x * w j x + L.σ₃ i j * star (ψ x) * w j x) := by
  rfl

/-- Action of `∂_t L̃(ψ_t)` on `w`. -/
def nlsLibraryLDtOp (L : NLSLibraryL) (ψ_t : ℝ → ℂ)
    (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2) : ℂ :=
  ∑ j : Fin 2, (L.σ₂ i j * ψ_t x * w j x + L.σ₃ i j * star (ψ_t x) * w j x)

/-- Pointwise evaluation formula for `nlsLibraryLDtOp`. -/
theorem nlsLibraryLDtOp_def (L : NLSLibraryL) (ψ_t : ℝ → ℂ)
    (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2) :
    nlsLibraryLDtOp L ψ_t w x i =
      ∑ j : Fin 2, (L.σ₂ i j * ψ_t x * w j x + L.σ₃ i j * star (ψ_t x) * w j x) := by rfl

/-- Action of `P̃(ψ)` on `w`. -/
def nlsLibraryPOp (P : NLSLibraryP) (ψ : ℝ → ℂ)
    (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2) : ℂ :=
  ∑ j : Fin 2,
    (P.σ₄ i j * iteratedDeriv 2 (w j) x + P.σ₅ i j * deriv (w j) x +
      P.σ₆ i j * deriv ψ x * w j x + P.σ₇ i j * deriv (starRingEnd ℂ ∘ ψ) x * w j x +
      P.σ₈ i j * (Complex.normSq (ψ x) : ℂ) * w j x + P.σ₉ i j * (ψ x ^ 2) * w j x +
      P.σ₁₀ i j * (star (ψ x) ^ 2) * w j x + P.σ₁₁ i j * ψ x * w j x +
      P.σ₁₂ i j * star (ψ x) * w j x)

/-- Pointwise evaluation formula for `nlsLibraryPOp`. -/
theorem nlsLibraryPOp_def (P : NLSLibraryP) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2) :
    nlsLibraryPOp P ψ w x i = ∑ j : Fin 2,
      (P.σ₄ i j * iteratedDeriv 2 (w j) x + P.σ₅ i j * deriv (w j) x +
        P.σ₆ i j * deriv ψ x * w j x + P.σ₇ i j * deriv (starRingEnd ℂ ∘ ψ) x * w j x +
        P.σ₈ i j * (Complex.normSq (ψ x) : ℂ) * w j x + P.σ₉ i j * (ψ x ^ 2) * w j x +
        P.σ₁₀ i j * (star (ψ x) ^ 2) * w j x + P.σ₁₁ i j * ψ x * w j x +
        P.σ₁₂ i j * star (ψ x) * w j x) := by rfl

/-- Number of nonzero entries in a `2 × 2` complex matrix. -/
def matNonzeroCount (M : Fin 2 → Fin 2 → ℂ) : ℕ :=
  (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ M p.1 p.2 ≠ 0).card

/-- Definitional formula for `matNonzeroCount`. -/
theorem matNonzeroCount_def (M : Fin 2 → Fin 2 → ℂ) :
    matNonzeroCount M = (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ M p.1 p.2 ≠ 0).card := by
  rfl

/-- Total nonzero scalar parameters in `L : NLSLibraryL`. -/
def nlsLibraryLCount (L : NLSLibraryL) : ℕ :=
  matNonzeroCount L.σ₁ + matNonzeroCount L.σ₂ + matNonzeroCount L.σ₃

/-- Definitional formula for `nlsLibraryLCount`. -/
theorem nlsLibraryLCount_def (L : NLSLibraryL) :
    nlsLibraryLCount L = matNonzeroCount L.σ₁ + matNonzeroCount L.σ₂ + matNonzeroCount L.σ₃ := by
  rfl

/-- Total nonzero scalar parameters in `P : NLSLibraryP`. -/
def nlsLibraryPCount (P : NLSLibraryP) : ℕ :=
  matNonzeroCount P.σ₄ + matNonzeroCount P.σ₅ + matNonzeroCount P.σ₆ +
    matNonzeroCount P.σ₇ + matNonzeroCount P.σ₈ + matNonzeroCount P.σ₉ +
    matNonzeroCount P.σ₁₀ + matNonzeroCount P.σ₁₁ + matNonzeroCount P.σ₁₂

/-- Definitional formula for `nlsLibraryPCount`. -/
theorem nlsLibraryPCount_def (P : NLSLibraryP) :
    nlsLibraryPCount P = matNonzeroCount P.σ₄ + matNonzeroCount P.σ₅ + matNonzeroCount P.σ₆ +
      matNonzeroCount P.σ₇ + matNonzeroCount P.σ₈ + matNonzeroCount P.σ₉ +
      matNonzeroCount P.σ₁₀ + matNonzeroCount P.σ₁₁ + matNonzeroCount P.σ₁₂ := by rfl

/-- Total nonzero scalar parameters across `(σ₁, ..., σ₁₂)`. -/
def nlsLibraryTotalCount (L : NLSLibraryL) (P : NLSLibraryP) : ℕ :=
  nlsLibraryLCount L + nlsLibraryPCount P

/-- Definitional formula for `nlsLibraryTotalCount`. -/
theorem nlsLibraryTotalCount_def (L : NLSLibraryL) (P : NLSLibraryP) :
    nlsLibraryTotalCount L P = nlsLibraryLCount L + nlsLibraryPCount P := by rfl

/-- A `2 × 2` complex matrix with zero nonzero entries vanishes identically. -/
theorem eq_zero_of_matNonzeroCount_eq_zero {M : Fin 2 → Fin 2 → ℂ}
    (h : matNonzeroCount M = 0) : M = fun _ _ ↦ 0 := by
  ext i j; by_contra hij
  have hpos : 0 < matNonzeroCount M := Finset.card_pos.mpr ⟨(i, j), by simp [hij]⟩
  omega

/-- The full NLS operator library comprises `3 + 9 = 12` complex `2 × 2` matrices. -/
theorem nlsLibrary_matrixCount : 3 + 9 = 12 := by norm_num

/-- The 12-matrix complex `2 × 2` ansatz has `12 * (2 * (2 * 2)) = 96` real parameters. -/
theorem nlsLibrary_realParamCount : 12 * (2 * (2 * 2)) = 96 := by norm_num

/-- Dropping `σ₉, ..., σ₁₂` leaves `8 * (2 * (2 * 2)) = 64` real parameters. -/
theorem nlsLibrary_reducedRealParamCount : 8 * (2 * (2 * 2)) = 64 := by norm_num

/-! ### 2. Classical Zakharov–Shabat Embedding in the 64-Parameter Subspace -/

/-- Embedding of the Zakharov–Shabat spatial operator `zsLaxL p` into `NLSLibraryL`. -/
def embedZakharovShabatL (p : ℝ) : NLSLibraryL where
  σ₁ := ![![Complex.I * (1 + (p : ℂ)), 0], ![0, Complex.I * (1 - (p : ℂ))]]
  σ₂ := ![![0, 0], ![1, 0]]
  σ₃ := ![![0, 1], ![0, 0]]

/-- Embedding of the Zakharov–Shabat temporal operator `zsLaxP p` into `NLSLibraryP`. -/
def embedZakharovShabatP (p : ℝ) : NLSLibraryP where
  σ₄ := ![![-(p : ℂ), 0], ![0, -(p : ℂ)]]
  σ₅ := 0
  σ₆ := ![![0, 0], ![-Complex.I, 0]]
  σ₇ := ![![0, Complex.I], ![0, 0]]
  σ₈ := ![![1 / (1 + (p : ℂ)), 0], ![0, -(1 / (1 - (p : ℂ)))]]
  σ₉ := 0
  σ₁₀ := 0
  σ₁₁ := 0
  σ₁₂ := 0

/-- `embedZakharovShabatP p` sits inside the reduced 64-parameter `(σ₁, ..., σ₈)` subspace
(`σ₉ = σ₁₀ = σ₁₁ = σ₁₂ = 0`). -/
theorem embedZakharovShabatP_reduced (p : ℝ) :
    (embedZakharovShabatP p).σ₉ = 0 ∧ (embedZakharovShabatP p).σ₁₀ = 0 ∧
      (embedZakharovShabatP p).σ₁₁ = 0 ∧ (embedZakharovShabatP p).σ₁₂ = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `nlsLibraryLOp` evaluated at `embedZakharovShabatL p` recovers `zsLaxL p` pointwise. -/
theorem nlsLibraryLOp_embedZakharovShabat (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsLibraryLOp (embedZakharovShabatL p) ψ w x = zsLaxL p ψ w x := by
  ext i
  fin_cases i
  · change nlsLibraryLOp (embedZakharovShabatL p) ψ w x 0 = zsLaxL p ψ w x 0
    simp only [nlsLibraryLOp_def, Fin.sum_univ_two, Fin.isValue, embedZakharovShabatL,
      Matrix.cons_val_zero, Matrix.cons_val_one, zsLaxL_apply_zero]
    ring
  · change nlsLibraryLOp (embedZakharovShabatL p) ψ w x 1 = zsLaxL p ψ w x 1
    simp only [nlsLibraryLOp_def, Fin.sum_univ_two, Fin.isValue, embedZakharovShabatL,
      Matrix.cons_val_zero, Matrix.cons_val_one, zsLaxL_apply_one]
    ring

/-- `nlsLibraryPOp` evaluated at `embedZakharovShabatP p` recovers `zsLaxP p` pointwise. -/
theorem nlsLibraryPOp_embedZakharovShabat (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsLibraryPOp (embedZakharovShabatP p) ψ w x = zsLaxP p ψ w x := by
  ext i
  fin_cases i
  · change nlsLibraryPOp (embedZakharovShabatP p) ψ w x 0 = zsLaxP p ψ w x 0
    simp only [nlsLibraryPOp_def, Fin.sum_univ_two, Fin.isValue, embedZakharovShabatP,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, zsLaxP_apply_zero,
      div_eq_mul_inv]
    ring
  · change nlsLibraryPOp (embedZakharovShabatP p) ψ w x 1 = zsLaxP p ψ w x 1
    simp only [nlsLibraryPOp_def, Fin.sum_univ_two, Fin.isValue, embedZakharovShabatP,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, zsLaxP_apply_one,
      div_eq_mul_inv]
    ring

/-! ### 3. Weak NLS Lax Pair Embedding and Admissibility -/

/-- Embedding of `nlsWeakTwoL α` into `NLSLibraryL`. -/
def embedWeakTwoL (α : ℂ) : NLSLibraryL where
  σ₁ := fun _ _ ↦ 0
  σ₂ := fun _ _ ↦ 0
  σ₃ := fun i j ↦ if i = 1 ∧ j = 0 then α else 0

/-- Embedding of `nlsWeakTwoP β γ` into `NLSLibraryP`. -/
def embedWeakTwoP (β γ : ℂ) : NLSLibraryP where
  σ₄ := fun i j ↦ if i = 0 ∧ j = 0 then β else 0
  σ₅ := fun _ _ ↦ 0
  σ₆ := fun _ _ ↦ 0
  σ₇ := fun _ _ ↦ 0
  σ₈ := fun i j ↦ if i = 0 ∧ j = 0 then γ else 0
  σ₉ := fun _ _ ↦ 0
  σ₁₀ := fun _ _ ↦ 0
  σ₁₁ := fun _ _ ↦ 0
  σ₁₂ := fun _ _ ↦ 0

/-- `(embedWeakTwoL α, embedWeakTwoP β γ)` has `3` nonzero scalar entries when `α, β, γ ≠ 0`. -/
theorem nlsLibraryTotalCount_embedWeakTwo {α β γ : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    nlsLibraryTotalCount (embedWeakTwoL α) (embedWeakTwoP β γ) = 3 := by
  have hz : matNonzeroCount (fun _ _ ↦ 0) = 0 := by simp [matNonzeroCount_def]
  have hc3 : matNonzeroCount (embedWeakTwoL α).σ₃ = 1 := by
    have hset : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
        (embedWeakTwoL α).σ₃ p.1 p.2 ≠ 0) = {(1, 0)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [embedWeakTwoL, hα]
    rw [matNonzeroCount_def, hset, Finset.card_singleton]
  have hc4 : matNonzeroCount (embedWeakTwoP β γ).σ₄ = 1 := by
    have hset : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
        (embedWeakTwoP β γ).σ₄ p.1 p.2 ≠ 0) = {(0, 0)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [embedWeakTwoP, hβ]
    rw [matNonzeroCount_def, hset, Finset.card_singleton]
  have hc8 : matNonzeroCount (embedWeakTwoP β γ).σ₈ = 1 := by
    have hset : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
        (embedWeakTwoP β γ).σ₈ p.1 p.2 ≠ 0) = {(0, 0)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [embedWeakTwoP, hγ]
    rw [matNonzeroCount_def, hset, Finset.card_singleton]
  rw [nlsLibraryTotalCount_def, nlsLibraryLCount_def, nlsLibraryPCount_def, hc3, hc4, hc8]
  simp [embedWeakTwoL, embedWeakTwoP, hz]

/-- `(L, P)` in the 12-matrix operator library weakly reproduces `i ψ_t = β ψ_{xx} + γ |ψ|^2 ψ`
over `C_c^∞(ℝ; ℂ)`. -/
def IsWeakNLSLaxPair (L : NLSLibraryL) (P : NLSLibraryP) (β γ : ℝ) : Prop :=
  ∀ (ψ ψ_t : ℝ → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ContDiff ℝ ∞ ψ_t → HasCompactSupport ψ_t →
    ((∀ (u v : 𝓢(ℝ, ℂ)) (i : Fin 2),
        ∫ x, (nlsLibraryLDtOp L ψ_t ![u, v] x i -
          Complex.I * (nlsLibraryLOp L ψ (fun j y ↦ nlsLibraryPOp P ψ ![u, v] y j) x i -
            nlsLibraryPOp P ψ (fun j y ↦ nlsLibraryLOp L ψ ![u, v] y j) x i)) = 0) ↔
      (∀ x, Complex.I * ψ_t x =
        (β : ℂ) * iteratedDeriv 2 ψ x + (γ : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x))

/-- Definitional formula for `IsWeakNLSLaxPair`. -/
theorem isWeakNLSLaxPair_def (L : NLSLibraryL) (P : NLSLibraryP) (β γ : ℝ) :
    IsWeakNLSLaxPair L P β γ =
      (∀ (ψ ψ_t : ℝ → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ContDiff ℝ ∞ ψ_t → HasCompactSupport ψ_t →
        ((∀ (u v : 𝓢(ℝ, ℂ)) (i : Fin 2),
            ∫ x, (nlsLibraryLDtOp L ψ_t ![u, v] x i -
              Complex.I * (nlsLibraryLOp L ψ (fun j y ↦ nlsLibraryPOp P ψ ![u, v] y j) x i -
                nlsLibraryPOp P ψ
                  (fun j y ↦ nlsLibraryLOp L ψ ![u, v] y j) x i)) = 0) ↔
          (∀ x, Complex.I * ψ_t x =
            (β : ℂ) * iteratedDeriv 2 ψ x +
              (γ : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x))) := by rfl

/-- Characterization of `IsWeakNLSLaxPair`. -/
theorem isWeakNLSLaxPair_iff {L : NLSLibraryL} {P : NLSLibraryP} {β γ : ℝ} :
    IsWeakNLSLaxPair L P β γ ↔
      (∀ (ψ ψ_t : ℝ → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ContDiff ℝ ∞ ψ_t → HasCompactSupport ψ_t →
        ((∀ (u v : 𝓢(ℝ, ℂ)) (i : Fin 2),
            ∫ x, (nlsLibraryLDtOp L ψ_t ![u, v] x i -
              Complex.I * (nlsLibraryLOp L ψ (fun j y ↦ nlsLibraryPOp P ψ ![u, v] y j) x i -
                nlsLibraryPOp P ψ
                  (fun j y ↦ nlsLibraryLOp L ψ ![u, v] y j) x i)) = 0) ↔
          (∀ x, Complex.I * ψ_t x =
            (β : ℂ) * iteratedDeriv 2 ψ x +
              (γ : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x))) := by exact Iff.rfl

/-- `(embedWeakTwoL α, embedWeakTwoP β γ)` (`α ≠ 0`) satisfies `IsWeakNLSLaxPair`. -/
theorem isWeakNLSLaxPair_embedWeakTwo {α : ℂ} (hα : α ≠ 0) (β γ : ℝ) :
    IsWeakNLSLaxPair (embedWeakTwoL α) (embedWeakTwoP (β : ℂ) (γ : ℂ)) β γ := by
  intro ψ ψ_t hψ_cd hψ_supp hψt_cd hψt_supp
  have hL_eq : ∀ φ w x, nlsLibraryLOp (embedWeakTwoL α) φ w x = nlsWeakTwoL α φ w x :=
    fun φ w x ↦ by ext i; fin_cases i <;> simp [nlsLibraryLOp_def, embedWeakTwoL]
  have hLDt_eq : ∀ φ w x, nlsLibraryLDtOp (embedWeakTwoL α) φ w x = nlsWeakTwoL α φ w x :=
    fun φ w x ↦ by ext i; fin_cases i <;> simp [nlsLibraryLDtOp_def, embedWeakTwoL]
  have hP_eq : ∀ φ w x,
      nlsLibraryPOp (embedWeakTwoP (β : ℂ) (γ : ℂ)) φ w x = nlsWeakTwoP (β : ℂ) (γ : ℂ) φ w x :=
    fun φ w x ↦ by ext i; fin_cases i <;> simp [nlsLibraryPOp_def, embedWeakTwoP]
  have hψ_sob := memComplexSobolevOneDim_of_contDiff_hasCompactSupport hψ_cd hψ_supp 3
  have hψt_sob := memComplexSobolevOneDim_of_contDiff_hasCompactSupport hψt_cd hψt_supp 0
  constructor
  · intro hweak
    exact nlsWeakTwo_reproduces_nls hα β γ hψ_sob hψt_sob
      (fun u v ↦ by simpa [hL_eq, hLDt_eq, hP_eq] using hweak u v 1)
  · intro hnls u v i
    simp_rw [hLDt_eq, hL_eq, hP_eq]
    fin_cases i <;> dsimp only
    · simp
    · have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      have hcomm : ∀ x,
          nlsWeakTwoL α ψ (fun j y ↦ nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ ![u, v] y j) x 1 -
            nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ (fun j y ↦ nlsWeakTwoL α ψ ![u, v] y j) x 1 =
          α * (β : ℂ) * star (ψ x) * iteratedDeriv 2 (u : ℝ → ℂ) x +
            α * (γ : ℂ) * (Complex.normSq (ψ x) : ℂ) * star (ψ x) * u x := fun x ↦ by
        simpa using congr_fun (nlsWeakTwo_commutator α (β : ℂ) (γ : ℂ) ψ ![u, v] x) 1
      simp_rw [h1, hcomm, nlsWeakTwoL_apply_one, Matrix.cons_val_zero]
      rw [nlsWeakTwo_integral_eq α (β : ℂ) (γ : ℂ) (hψ_sob.mono (by decide)) hψt_sob u]
      have hzero : (fun y ↦ (α * star (ψ_t y) -
          Complex.I * α * (β : ℂ) * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y -
          Complex.I * α * (γ : ℂ) * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) *
          u y) = fun _ ↦ 0 := by
        ext y
        have hy := congr_arg (starRingEnd ℂ) (hnls y)
        rw [iteratedDeriv_two_star (hψ_sob.mono (by decide)).contDiff y]
        simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.star_def] at hy
        have hmul : star (ψ_t y) = Complex.I *
            ((β : ℂ) * star (iteratedDeriv 2 ψ y) +
              (γ : ℂ) * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) := by
          have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination Complex.I * hy + star (ψ_t y) * hi2
        rw [hmul]
        ring
      rw [hzero, MeasureTheory.integral_zero]

end

end

end Papers.arxiv_2503_00645
