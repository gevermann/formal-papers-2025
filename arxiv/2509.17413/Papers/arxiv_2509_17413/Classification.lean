module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Distributionally Robust
   Safety Verification of Neural Networks via Worst-Case CVaR", arXiv:2509.17413 (v1),
   https://arxiv.org/abs/2509.17413. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17413.FeedForwardSafety
public import Papers.arxiv_2509_17413.ReluQC

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Risk-Aware Neural Network Classification Verification and Sign Counterexamples

Formalizes Section IV.B risk-aware multi-class classification (`2025TAC4.tex`, `\eqref{eq:class_S}`,
lines 620–639), sign counterexamples, exact linear-margin `Theorem III.1` certification
`ANN.riskAwareClassification_of_lmi`, and a concrete `Fin 2`-input `Fin 3`-output ReLU witness,
from Masako Kishida, *"Distributionally Robust Safety Verification of Neural Networks via
Worst-Case CVaR"*, `arXiv:2509.17413v1`.

## Main declarations

* `classDiffMatrix`, `classificationSpecMatrixPaper`, `classificationSpecMatrixRepaired`,
  `quadForm_classificationSpecMatrixRepaired_nonpos`: pairwise selector `S_sub`, paper matrix
  `diag(0, S_subᵀ Γ S_sub, 0)`, negated matrix `diag(0, -S_subᵀ Γ S_sub, 0)`, and nonpositivity.
* `classification_margin_sign_counterexample`, `classification_spec_matrix_sign_counterexample`,
  `classification_spec_matrix_repaired_even_counterexample`,
  `classification_spec_matrix_lmi_counterexample`: counterexamples for `2025TAC4.tex`
  line 625, `\eqref{eq:class_S}`, negating `S_subᵀ Γ S_sub` alone, and full `Theorem III.1`
  LMI-to-failure disproofs on `NeuralNetwork.ANN`.
* `classificationMarginSpecMatrix`, `isSymm_classificationMarginSpecMatrix`,
  `quadForm_classificationMarginSpecMatrix`,
  `satisfiesOutputRiskAwareQC_classificationMarginSpecMatrix_iff`,
  `ANN.riskAwareClassification_of_lmi`: exact linear-margin QC and `Theorem III.1` certification.
* `classWitnessANN`, `classWitnessANN_realize`, `classWitnessCov`, `classWitnessP`,
  `classWitnessQ`, `classWitness_classification_certification`: concrete `Fin 2 → Fin 3` ReLU
  classifier witness. See `Papers/arxiv_2509_17413/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2509_17413

/-! ### Section IV.B: Risk-Aware Classification and Sign-Discrepancy Counterexamples -/

section Classification

/-- Pairwise margin selector matrix `S_sub = [[0, 0], [1_m, -I_m]] ∈ ℝ^{(m+1) × (m+1)}` mapping
output vector `y` to `(0, y 0 - y 1, ..., y 0 - y m)`. -/
def classDiffMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 0 else if j = 0 then 1 else if i = j then -1 else 0

theorem classDiffMatrix_def (m : ℕ) :
    classDiffMatrix m = Matrix.of fun i j ↦
      if i = 0 then 0 else if j = 0 then 1 else if i = j then -1 else 0 := by
  unfold classDiffMatrix; rfl

@[simp]
theorem classDiffMatrix_apply (m : ℕ) (i j : Fin (m + 1)) :
    classDiffMatrix m i j =
      if i = 0 then 0 else if j = 0 then 1 else if i = j then -1 else 0 := by
  unfold classDiffMatrix; rfl

@[simp]
theorem classDiffMatrix_mulVec_zero {m : ℕ} (y : Fin (m + 1) → ℝ) :
    (classDiffMatrix m *ᵥ y) 0 = 0 := by simp [Matrix.mulVec, dotProduct]

@[simp]
theorem classDiffMatrix_mulVec_succ {m : ℕ} (y : Fin (m + 1) → ℝ) (i : Fin m) :
    (classDiffMatrix m *ᵥ y) i.succ = y 0 - y i.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have h0 : classDiffMatrix m i.succ 0 = 1 := by simp [Fin.succ_ne_zero]
  have hrest : (∑ j : Fin m, classDiffMatrix m i.succ j.succ * y j.succ) = -y i.succ := by
    rw [Finset.sum_eq_single i]
    · simp [Fin.succ_ne_zero]
    · intro j _ hj
      have hij : i.succ ≠ j.succ := fun h ↦ hj (Fin.succ_injective _ h).symm
      simp [Fin.succ_ne_zero, hij]
    · exact fun hMem ↦ absurd (Finset.mem_univ _) hMem
  rw [h0, one_mul, hrest]; ring

/-- Paper's un-negated classification specification matrix from `\eqref{eq:class_S}` with
`+S_subᵀ Γ S_sub` in the output block. -/
def classificationSpecMatrixPaper {n m : ℕ} (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix ((Fin n ⊕ Fin (m + 1)) ⊕ Unit) ((Fin n ⊕ Fin (m + 1)) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 ((classDiffMatrix m)ᵀ * Γ * classDiffMatrix m)) 0 0 0

theorem classificationSpecMatrixPaper_def {n m : ℕ}
    (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    classificationSpecMatrixPaper (n := n) Γ = Matrix.fromBlocks
      (Matrix.fromBlocks 0 0 0 ((classDiffMatrix m)ᵀ * Γ * classDiffMatrix m)) 0 0 0 := by
  unfold classificationSpecMatrixPaper; rfl

/-- Sign-negated classification specification matrix with `-S_subᵀ Γ S_sub` in the output block so
that `outputAugVec x y ⬝ᵥ S *ᵥ outputAugVec x y ≤ 0` holds whenever class `0` dominates. -/
def classificationSpecMatrixRepaired {n m : ℕ} (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix ((Fin n ⊕ Fin (m + 1)) ⊕ Unit) ((Fin n ⊕ Fin (m + 1)) ⊕ Unit) ℝ :=
  -classificationSpecMatrixPaper Γ

theorem classificationSpecMatrixRepaired_def {n m : ℕ}
    (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    classificationSpecMatrixRepaired (n := n) Γ = -classificationSpecMatrixPaper (n := n) Γ := by
  unfold classificationSpecMatrixRepaired; rfl

private lemma isSymm_classificationSpecMatrixPaper {n m : ℕ}
    {Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hΓ : Γ.IsSymm) :
    (classificationSpecMatrixPaper (n := n) Γ).IsSymm := by
  have hmid : ((classDiffMatrix m)ᵀ * Γ * classDiffMatrix m).IsSymm := by
    rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hΓ.eq, Matrix.mul_assoc]
  rw [classificationSpecMatrixPaper_def]
  ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;> simp [Matrix.transpose_apply, hmid.apply]

private lemma quadForm_classificationSpecMatrixPaper_eq {n m : ℕ}
    (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : Fin n → ℝ) (y : Fin (m + 1) → ℝ) :
    outputAugVec x y ⬝ᵥ classificationSpecMatrixPaper Γ *ᵥ outputAugVec x y =
      (classDiffMatrix m *ᵥ y) ⬝ᵥ Γ *ᵥ (classDiffMatrix m *ᵥ y) := by
  rw [classificationSpecMatrixPaper_def]
  have h1 : outputAugVec x y ⬝ᵥ Matrix.fromBlocks
      (Matrix.fromBlocks 0 0 0 ((classDiffMatrix m)ᵀ * Γ * classDiffMatrix m)) 0 0 0 *ᵥ
      outputAugVec x y = y ⬝ᵥ ((classDiffMatrix m)ᵀ * Γ * classDiffMatrix m) *ᵥ y := by
    simp only [outputAugVec_def, dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add]
  rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Sharp sign property for `classificationSpecMatrixRepaired`: when `Γ` has nonnegative
entries and `y i.succ ≤ y 0` for all `i`, the quadratic form is nonpositive. -/
theorem quadForm_classificationSpecMatrixRepaired_nonpos {n m : ℕ}
    {Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΓ_nonneg : ∀ i j : Fin (m + 1), 0 ≤ Γ i j)
    (x : Fin n → ℝ) (y : Fin (m + 1) → ℝ) (hy : ∀ i : Fin m, y i.succ ≤ y 0) :
    outputAugVec x y ⬝ᵥ classificationSpecMatrixRepaired Γ *ᵥ outputAugVec x y ≤ 0 := by
  rw [classificationSpecMatrixRepaired_def, neg_mulVec, dotProduct_neg,
    quadForm_classificationSpecMatrixPaper_eq]
  have hv : ∀ a : Fin (m + 1), 0 ≤ (classDiffMatrix m *ᵥ y) a :=
    Fin.cases (by simp) fun i ↦ by rw [classDiffMatrix_mulVec_succ]; exact sub_nonneg.mpr (hy i)
  have hpos : 0 ≤ (classDiffMatrix m *ᵥ y) ⬝ᵥ Γ *ᵥ (classDiffMatrix m *ᵥ y) := by
    simp only [dotProduct, mulVec]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hv a)
      (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hΓ_nonneg a b) (hv b))
  linarith

private lemma wcCvar_const_eq {ι : Type*} [Fintype ι] {μ : EuclideanSpace ℝ ι}
    {Cov : Matrix ι ι ℝ} (hCov : Cov.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (c : ℝ) :
    ProbabilityTheory.wcCvar (ProbabilityTheory.momentAmbiguitySet μ Cov) ε
        (fun _ : EuclideanSpace ℝ ι ↦ c) = c := by
  have hℱ := ProbabilityTheory.nonempty_momentAmbiguitySet (μ := μ) hCov
  have hsup (β : ℝ) : sSup ((fun P : Measure (EuclideanSpace ℝ ι) ↦
      ∫ _ : EuclideanSpace ℝ ι, max ((0 : ℝ) - β) 0 ∂P) ''
      ProbabilityTheory.momentAmbiguitySet μ Cov) = max (-β) 0 := by
    have heq : (fun P : Measure (EuclideanSpace ℝ ι) ↦
        ∫ _ : EuclideanSpace ℝ ι, max ((0 : ℝ) - β) 0 ∂P) ''
        ProbabilityTheory.momentAmbiguitySet μ Cov = {max (-β) 0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff, zero_sub]
      exact ⟨fun ⟨P, hP, h⟩ ↦ by have := hP.1; simpa using h.symm,
        fun h ↦ let ⟨P₀, hP₀⟩ := hℱ; ⟨P₀, hP₀, by have := hP₀.1; simp [h]⟩⟩
    rw [heq, csSup_singleton]
  have hbound (β : ℝ) : 0 ≤ β + ε⁻¹ * max (-β) 0 := by
    by_cases hβ : 0 ≤ β
    · rw [max_eq_right (by linarith), mul_zero, add_zero]; exact hβ
    · push Not at hβ; rw [max_eq_left (by linarith)]; nlinarith [(one_le_inv₀ hε₀).mpr hε₁]
  have hzero : ProbabilityTheory.wcCvar (ProbabilityTheory.momentAmbiguitySet μ Cov) ε
      (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) = 0 := by
    rw [ProbabilityTheory.wcCvar_def]; simp_rw [hsup]
    exact le_antisymm (csInf_le ⟨0, by rintro _ ⟨β, rfl⟩; exact hbound β⟩ ⟨(0 : ℝ), by simp⟩)
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨β, rfl⟩; exact hbound β))
  simpa [hzero] using ProbabilityTheory.wcCvar_add_const hℱ (fun _ hP ↦ hP.1) hε₀ hε₁
    (L := fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ))
    (fun _ hP ↦ by have := hP.1; exact integrable_zero _ _ _)
    (fun β ↦ ⟨max (0 - β) 0, by rintro _ ⟨P, hP, rfl⟩; have := hP.1; simp⟩) c

private lemma isSymm_congr {m n : Type*} [Fintype m] (L : Matrix m n ℝ)
    {A : Matrix m m ℝ} (hA : A.IsSymm) : (Lᵀ * A * L).IsSymm := by
  rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

private lemma ann_single_zero_realize {n m : ℕ} (b : Fin m → ℝ) (φ : ℝ → ℝ) (x : Fin n → ℝ) :
    (⟨n, m, NeuralNetwork.ANNChain.single ⟨0, b⟩⟩ : NeuralNetwork.ANN).realize φ x = b := by
  rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_def, Matrix.zero_mulVec, zero_add]

/-- **Counterexample to Section IV.B margin sign (`2025TAC4.tex:625`)**: for the `NeuralNetwork.ANN`
realizing `f_safe x = ![10, 0]`, `WC-CVaR[f_safe(x)_0 - f_safe(x)_1] = 10 > 0`, whereas
`WC-CVaR[f_safe(x)_1 - f_safe(x)_0] = -10 ≤ 0`. -/
theorem classification_margin_sign_counterexample :
    let Φ_safe : NeuralNetwork.ANN := ⟨1, 2, NeuralNetwork.ANNChain.single ⟨0, ![10, 0]⟩⟩
    let f_safe : (Fin 1 → ℝ) → (Fin 2 → ℝ) := Φ_safe.realize relu
    (∀ x : Fin 1 → ℝ, f_safe x 1 < f_safe x 0) ∧
      0 < ProbabilityTheory.wcCvar
        (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
        (fun x ↦ f_safe x.ofLp 0 - f_safe x.ofLp 1) ∧
      ProbabilityTheory.wcCvar
        (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
        (fun x ↦ f_safe x.ofLp 1 - f_safe x.ofLp 0) ≤ 0 := by
  intro Φ_safe f_safe
  have hpos : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hf (x : Fin 1 → ℝ) : f_safe x = ![10, 0] := ann_single_zero_realize ![10, 0] relu x
  have h1 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f_safe x.ofLp 0 - f_safe x.ofLp 1) =
      fun _ ↦ (10 : ℝ) := by ext x; simp [hf]
  have h2 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f_safe x.ofLp 1 - f_safe x.ofLp 0) =
      fun _ ↦ (-10 : ℝ) := by ext x; simp [hf]
  refine ⟨fun x ↦ by simp [hf], ?_, ?_⟩
  · rw [h1, wcCvar_const_eq hpos (by norm_num) (by norm_num)]; norm_num
  · rw [h2, wcCvar_const_eq hpos (by norm_num) (by norm_num)]; norm_num

private lemma quadForm_classificationSpecMatrixPaper_vec {n m : ℕ}
    (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (u : (Fin n ⊕ Fin (m + 1)) ⊕ Unit → ℝ) :
    u ⬝ᵥ classificationSpecMatrixPaper Γ *ᵥ u =
      (classDiffMatrix m *ᵥ (fun j ↦ u (Sum.inl (Sum.inr j)))) ⬝ᵥ Γ *ᵥ
        (classDiffMatrix m *ᵥ (fun j ↦ u (Sum.inl (Sum.inr j)))) := by
  rw [classificationSpecMatrixPaper_def]
  have h1 : u ⬝ᵥ Matrix.fromBlocks
      (Matrix.fromBlocks 0 0 0 ((classDiffMatrix m)ᵀ * Γ * classDiffMatrix m)) 0 0 0 *ᵥ u =
      (fun j ↦ u (Sum.inl (Sum.inr j))) ⬝ᵥ
        ((classDiffMatrix m)ᵀ * Γ * classDiffMatrix m) *ᵥ
        (fun j ↦ u (Sum.inl (Sum.inr j))) := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma quadForm_swap12_paper (a b c : ℝ) (x : Fin 1 → ℝ) :
    let Γ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    outputAugVec x ![a, b, c] ⬝ᵥ
      classificationSpecMatrixPaper Γ *ᵥ outputAugVec x ![a, b, c] = 2 * (a - b) * (a - c) := by
  intro Γ; rw [quadForm_classificationSpecMatrixPaper_eq]
  have hv : classDiffMatrix 2 *ᵥ ![a, b, c] = ![0, a - b, a - c] := by
    ext i; fin_cases i
    · simp
    · simpa using classDiffMatrix_mulVec_succ ![a, b, c] 0
    · simpa using classDiffMatrix_mulVec_succ ![a, b, c] 1
  rw [hv]; simp [dotProduct, mulVec, Fin.sum_univ_three, Γ]; ring

private lemma swap12_props :
    let Γ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    Γ.IsSymm ∧ (∀ i j : Fin 3, 0 ≤ Γ i j) ∧ (∀ i : Fin 3, Γ i i = 0) :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun i ↦ by fin_cases i <;> simp⟩

private lemma outputQC_const_iff {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    (S : Matrix ((Fin n ⊕ Fin m) ⊕ Unit) ((Fin n ⊕ Fin m) ⊕ Unit) ℝ) (hS : S.IsSymm) (c : ℝ)
    (hc : ∀ x : EuclideanSpace ℝ (Fin n),
      outputAugVec x.ofLp (f x.ofLp) ⬝ᵥ S *ᵥ outputAugVec x.ofLp (f x.ofLp) = c) :
    SatisfiesOutputRiskAwareQC
      (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin n)) 1)
      (1 / 5 : ℝ) f S ↔ c ≤ 0 := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦
      outputAugVec x.ofLp (f x.ofLp) ⬝ᵥ S *ᵥ outputAugVec x.ofLp (f x.ofLp)) = fun _ ↦ c :=
    funext hc
  rw [satisfiesOutputRiskAwareQC_iff, hfn,
    wcCvar_const_eq Matrix.PosSemidef.one (by norm_num) (by norm_num), and_iff_right hS]

/-- **Counterexample to Section IV.B specification matrix sign (`\eqref{eq:class_S}`)**: for
`Γ ∈ ℝ^{3 × 3}` with `Γ 1 2 = Γ 2 1 = 1` (else `0`), `classificationSpecMatrixPaper Γ` fails on
`Φ_safe.realize relu x = ![10, 0, 0]` (`200 > 0`) and falsely certifies
`Φ_unsafe.realize relu x = ![0, -10, 1]` (`-20 ≤ 0`). -/
theorem classification_spec_matrix_sign_counterexample :
    let Γ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let Φ_safe : NeuralNetwork.ANN := ⟨1, 3, NeuralNetwork.ANNChain.single ⟨0, ![10, 0, 0]⟩⟩
    let Φ_unsafe : NeuralNetwork.ANN := ⟨1, 3, NeuralNetwork.ANNChain.single ⟨0, ![0, -10, 1]⟩⟩
    let f_safe : (Fin 1 → ℝ) → (Fin 3 → ℝ) := Φ_safe.realize relu
    let f_unsafe : (Fin 1 → ℝ) → (Fin 3 → ℝ) := Φ_unsafe.realize relu
    Γ.IsSymm ∧ (∀ i j : Fin 3, 0 ≤ Γ i j) ∧ (∀ i : Fin 3, Γ i i = 0) ∧
      (∀ (x : Fin 1 → ℝ) (i : Fin 3), i ≠ 0 → f_safe x i < f_safe x 0) ∧
      ¬ SatisfiesOutputRiskAwareQC
          (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
          f_safe (classificationSpecMatrixPaper Γ) ∧
      SatisfiesOutputRiskAwareQC
          (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
          f_safe (classificationSpecMatrixRepaired Γ) ∧
      (∀ x : Fin 1 → ℝ, f_unsafe x 0 < f_unsafe x 2) ∧
      SatisfiesOutputRiskAwareQC
          (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
          f_unsafe (classificationSpecMatrixPaper Γ) := by
  intro Γ Φ_safe Φ_unsafe f_safe f_unsafe
  have hsafe (x : Fin 1 → ℝ) : f_safe x = ![10, 0, 0] :=
    ann_single_zero_realize ![10, 0, 0] relu x
  have hunsafe (x : Fin 1 → ℝ) : f_unsafe x = ![0, -10, 1] :=
    ann_single_zero_realize ![0, -10, 1] relu x
  obtain ⟨hΓ_symm, hΓ_nn, hΓ_diag⟩ := swap12_props
  have hP := isSymm_classificationSpecMatrixPaper (n := 1) hΓ_symm
  have hR : (classificationSpecMatrixRepaired (n := 1) Γ).IsSymm := by
    rw [classificationSpecMatrixRepaired_def, Matrix.IsSymm, Matrix.transpose_neg, hP.eq]
  refine ⟨hΓ_symm, hΓ_nn, hΓ_diag, fun x i hi ↦ by fin_cases i <;> simp [hsafe] at hi ⊢,
    ?_, ?_, fun x ↦ by simp [hunsafe], ?_⟩
  · rw [outputQC_const_iff f_safe _ hP 200 fun x ↦ by
      rw [hsafe]; exact (quadForm_swap12_paper 10 0 0 x.ofLp).trans (by norm_num)]; norm_num
  · rw [outputQC_const_iff f_safe _ hR (-200) fun x ↦ by
      rw [classificationSpecMatrixRepaired_def, neg_mulVec, dotProduct_neg, hsafe]
      simpa [Γ] using congrArg Neg.neg
        ((quadForm_swap12_paper 10 0 0 x.ofLp).trans (by norm_num))]; norm_num
  · rw [outputQC_const_iff f_unsafe _ hP (-20) fun x ↦ by
      rw [hunsafe]; exact (quadForm_swap12_paper 0 (-10) 1 x.ofLp).trans (by norm_num)]; norm_num

/-- **Insufficiency of negating `S_subᵀ Γ S_sub` alone**:
1) For `m = 1` and any `Γ : Matrix (Fin 2) (Fin 2) ℝ` with `Γ 0 0 = 0 ∧ Γ 1 1 = 0`,
   `classificationSpecMatrixRepaired (n := n) Γ = 0` identically;
2) For `m = 2` with `Γ 1 2 = Γ 2 1 = 1`, `Φ_all_wrong.realize relu x = ![-10, 0, 0]` satisfies
   `SatisfiesOutputRiskAwareQC ... (classificationSpecMatrixRepaired Γ)` (`WC-CVaR = -200 ≤ 0`). -/
theorem classification_spec_matrix_repaired_even_counterexample :
    (∀ (n : ℕ) (Γ : Matrix (Fin 2) (Fin 2) ℝ),
      Γ 0 0 = 0 ∧ Γ 1 1 = 0 → classificationSpecMatrixRepaired (n := n) Γ = 0) ∧
      let Γ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
        if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
      let Φ_all_wrong : NeuralNetwork.ANN :=
        ⟨1, 3, NeuralNetwork.ANNChain.single ⟨0, ![-10, 0, 0]⟩⟩
      let f_all_wrong : (Fin 1 → ℝ) → (Fin 3 → ℝ) := Φ_all_wrong.realize relu
      Γ.IsSymm ∧ (∀ i j : Fin 3, 0 ≤ Γ i j) ∧ (∀ i : Fin 3, Γ i i = 0) ∧
        (∀ (x : Fin 1 → ℝ) (i : Fin 3), i ≠ 0 → f_all_wrong x 0 < f_all_wrong x i) ∧
        SatisfiesOutputRiskAwareQC
          (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
          f_all_wrong (classificationSpecMatrixRepaired Γ) := by
  refine ⟨fun n Γ ⟨_, h11⟩ ↦ ?_, ?_⟩
  · rw [classificationSpecMatrixRepaired_def, classificationSpecMatrixPaper_def]
    have hmid : (classDiffMatrix 1)ᵀ * Γ * classDiffMatrix 1 = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, classDiffMatrix_apply,
        Matrix.zero_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [h11]
    rw [hmid]; ext ((a | a) | ⟨⟩) ((b | b) | ⟨⟩) <;> simp
  · intro Γ Φ_all_wrong f_all_wrong
    have hall (x : Fin 1 → ℝ) : f_all_wrong x = ![-10, 0, 0] :=
      ann_single_zero_realize ![-10, 0, 0] relu x
    obtain ⟨hΓ_symm, hΓ_nn, hΓ_diag⟩ := swap12_props
    have hR : (classificationSpecMatrixRepaired (n := 1) Γ).IsSymm := by
      rw [classificationSpecMatrixRepaired_def, Matrix.IsSymm, Matrix.transpose_neg,
        (isSymm_classificationSpecMatrixPaper hΓ_symm).eq]
    refine ⟨hΓ_symm, hΓ_nn, hΓ_diag,
      fun x i hi ↦ by fin_cases i <;> simp [hall] at hi ⊢, ?_⟩
    rw [outputQC_const_iff f_all_wrong _ hR (-200) fun x ↦ by
      rw [classificationSpecMatrixRepaired_def, neg_mulVec, dotProduct_neg, hall]
      simpa [Γ] using congrArg Neg.neg
        ((quadForm_swap12_paper (-10) 0 0 x.ofLp).trans (by norm_num))]; norm_num

private lemma satisfiesRiskAwareQCSet_pBad :
    let P_bad : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.fromBlocks (-(1 / 5 : ℝ) • 1) 0 0 1
    SatisfiesRiskAwareQCSet
      (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ) {-P_bad} := by
  intro P_bad
  rw [satisfiesRiskAwareQCSet_iff]; rintro H rfl
  let N : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ := Matrix.fromBlocks ((1 / 5 : ℝ) • 1) 0 0 0
  have hN : N.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    rw [Matrix.isHermitian_iff_isSymm]
    ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [N, Matrix.isSymm_one.apply]) fun z ↦ by
    simp only [N, star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      smul_eq_mul, zero_mul, add_zero, ↓reduceIte, mul_one]
    nlinarith [sq_nonneg (z (Sum.inl default))]
  have hNH : (N - (-P_bad - Matrix.fromBlocks 0 0 0 ((-1 : ℝ) • 1))).PosSemidef := by
    rw [show N - (-P_bad - Matrix.fromBlocks 0 0 0 ((-1 : ℝ) • 1)) = 0 by
      ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [N, P_bad]]
    exact Matrix.PosSemidef.zero
  have htr : (-1 : ℝ) + (1 / 5 : ℝ)⁻¹ *
      (augmentedMomentMatrix (0 : EuclideanSpace ℝ (Fin 1)) 1 * N).trace ≤ 0 := by
    rw [show augmentedMomentMatrix (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.fromBlocks 1 0 0 1 by
      ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [augmentedMomentMatrix_eq]]
    simp [N, Matrix.trace, Fintype.sum_sum_type]
  exact satisfiesRiskAwareQC_of_sdp Matrix.PosDef.one.posSemidef (by norm_num) (by norm_num)
    (-P_bad) (-1) hN hNH htr

private def singleHiddenEmptyEquiv (L : NeuralNetwork.AffineLayer 1 3) :
    Fin 0 ≃ ANNHiddenIdx ⟨1, 3, NeuralNetwork.ANNChain.single L⟩ where
  toFun i := Fin.elim0 i
  invFun p := Fin.elim0 p.1
  left_inv i := Fin.elim0 i
  right_inv p := Fin.elim0 p.1

private lemma zero_mem_singleReluQCSet (L : NeuralNetwork.AffineLayer 1 3) :
    (0 : Matrix ((ANNHiddenIdx ⟨1, 3, NeuralNetwork.ANNChain.single L⟩ ⊕
        ANNHiddenIdx ⟨1, 3, NeuralNetwork.ANNChain.single L⟩) ⊕ Unit)
      ((ANNHiddenIdx ⟨1, 3, NeuralNetwork.ANNChain.single L⟩ ⊕
        ANNHiddenIdx ⟨1, 3, NeuralNetwork.ANNChain.single L⟩) ⊕ Unit) ℝ) ∈
      reindexActQC (singleHiddenEmptyEquiv L) '' reluQCSet 0 := by
  refine ⟨reluQCMatrix (d := 0) 0 0 0 0, mem_reluQCSet_iff.mpr
    ⟨0, 0, 0, 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl⟩, ?_⟩
  ext r c
  rcases r with (p | p) | ⟨⟩
  · exact Fin.elim0 p.1
  · exact Fin.elim0 p.1
  · rcases c with (q | q) | ⟨⟩
    · exact Fin.elim0 q.1
    · exact Fin.elim0 q.1
    · simp [reindexActQC_def, reluQCMatrix_def]

private lemma singleZero_liftIn_pBad_le (b : Fin 3 → ℝ)
    (w : ANNStackedIdx ⟨1, 3, NeuralNetwork.ANNChain.single ⟨0, b⟩⟩ ⊕ Unit → ℝ) :
    let Φ : NeuralNetwork.ANN := ⟨1, 3, NeuralNetwork.ANNChain.single ⟨0, b⟩⟩
    let P_bad : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.fromBlocks (-(1 / 5 : ℝ) • 1) 0 0 1
    w ⬝ᵥ ANN.liftInMatrix Φ P_bad *ᵥ w ≤ w (Sum.inr ()) ^ 2 := by
  intro Φ P_bad
  rw [ANN.liftInMatrix_def, dotProduct_transpose_mul_mul_mulVec]
  set Lin : Matrix (Fin 1 ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ :=
    Matrix.fromBlocks (annInSelector Φ) 0 0 1
  have hLin_inr : (Lin *ᵥ w) (Sum.inr ()) = w (Sum.inr ()) := by
    simp [Lin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hQuad : (Lin *ᵥ w) ⬝ᵥ P_bad *ᵥ (Lin *ᵥ w) =
      -(1 / 5 : ℝ) * ((Lin *ᵥ w) (Sum.inl 0)) ^ 2 + ((Lin *ᵥ w) (Sum.inr ())) ^ 2 := by
    simp [P_bad, dotProduct, mulVec, Fintype.sum_sum_type]; ring
  rw [hQuad, hLin_inr]
  linarith [sq_nonneg ((Lin *ᵥ w) (Sum.inl 0))]

private lemma singleZero_liftOut_paper_eq (b : Fin 3 → ℝ)
    (w : ANNStackedIdx ⟨1, 3, NeuralNetwork.ANNChain.single ⟨0, b⟩⟩ ⊕ Unit → ℝ) :
    let Γ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let Φ : NeuralNetwork.ANN := ⟨1, 3, NeuralNetwork.ANNChain.single ⟨0, b⟩⟩
    w ⬝ᵥ ANN.liftOutMatrix Φ (classificationSpecMatrixPaper Γ) *ᵥ w =
      2 * (b 0 - b 1) * (b 0 - b 2) * w (Sum.inr ()) ^ 2 := by
  intro Γ Φ
  rw [ANN.liftOutMatrix_def, dotProduct_transpose_mul_mul_mulVec,
    quadForm_classificationSpecMatrixPaper_vec]
  set Lout : Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ :=
    Matrix.fromBlocks
      (stackRows (annInSelector Φ) (annOutWeight Φ *
        annSelectorE Φ ⟨Φ.hiddenLength, Nat.sub_lt Φ.length_pos Nat.zero_lt_one⟩))
      (stackRows 0 (Matrix.replicateCol Unit (annOutBias Φ))) 0 1
  have hw : annOutWeight Φ = 0 := by
    ext r c; rw [annOutWeight_apply]; rfl
  have hout_j (j : Fin 3) : (Lout *ᵥ w) (Sum.inl (Sum.inr j)) = w (Sum.inr ()) * b j := by
    have hb : annOutBias Φ j = b j := by rw [annOutBias_apply]; rfl
    simp only [Lout, hw, Matrix.zero_mul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, stackRows_inr,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.replicateCol_apply, hb]
    ring
  have hv : (classDiffMatrix 2 *ᵥ fun j ↦ (Lout *ᵥ w) (Sum.inl (Sum.inr j))) =
      ![0, w (Sum.inr ()) * (b 0 - b 1), w (Sum.inr ()) * (b 0 - b 2)] := by
    ext i; fin_cases i
    · simp
    · simpa [hout_j 0, hout_j 1, mul_sub] using
        classDiffMatrix_mulVec_succ (fun j ↦ (Lout *ᵥ w) (Sum.inl (Sum.inr j))) 0
    · simpa [hout_j 0, hout_j 2, mul_sub] using
        classDiffMatrix_mulVec_succ (fun j ↦ (Lout *ᵥ w) (Sum.inl (Sum.inr j))) 1
  rw [hv]; simp [dotProduct, mulVec, Fin.sum_univ_three, Γ]; ring

/-- **Theorem III.1 + `\eqref{eq:class_S}` Full-LMI Counterexample**: with `Cov = 1`, `μ = 0`,
`ε = 1 / 5`, `P_bad = diag(-1/5, 1)` (`-P_bad ∈ ℋ_x`), and `Q = 0 ∈ 𝒬_ReLU`, the full
`Theorem III.1` LMI passes for BOTH:
1) `Φ_bad.realize relu x = ![0, -10, 1]` with `classificationSpecMatrixPaper Γ`, even though
   `Φ_bad` strictly misclassifies class `0` vs class `2` everywhere and has `WC-CVaR = 1 > 0`;
2) `Φ_bad_rep.realize relu x = ![-10, 0, 0]` with `classificationSpecMatrixRepaired Γ`, even though
   `Φ_bad_rep` strictly misclassifies class `0` against every other class everywhere and has
   `WC-CVaR = 10 > 0`. -/
theorem classification_spec_matrix_lmi_counterexample :
    let Γ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let P_bad : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.fromBlocks (-(1 / 5 : ℝ) • 1) 0 0 1
    let Φ_bad : NeuralNetwork.ANN :=
      ⟨1, 3, NeuralNetwork.ANNChain.single ⟨0, ![0, -10, 1]⟩⟩
    let Φ_bad_rep : NeuralNetwork.ANN :=
      ⟨1, 3, NeuralNetwork.ANNChain.single ⟨0, ![-10, 0, 0]⟩⟩
    Γ.IsSymm ∧ (∀ i j : Fin 3, 0 ≤ Γ i j) ∧ (∀ i : Fin 3, Γ i i = 0) ∧
      SatisfiesRiskAwareQCSet
        (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ) {-P_bad} ∧
      (∃ e₁ : Fin 0 ≃ ANNHiddenIdx Φ_bad,
        let 𝒬_bad := reindexActQC e₁ '' reluQCSet 0
        SatisfiesActivationQC relu 𝒬_bad ∧
          (0 : Matrix ((ANNHiddenIdx Φ_bad ⊕ ANNHiddenIdx Φ_bad) ⊕ Unit)
            ((ANNHiddenIdx Φ_bad ⊕ ANNHiddenIdx Φ_bad) ⊕ Unit) ℝ) ∈ 𝒬_bad ∧
          ANN.liftInMatrix Φ_bad P_bad + ANN.liftMidMatrix Φ_bad 0 +
            ANN.liftOutMatrix Φ_bad (classificationSpecMatrixPaper Γ) ≤ 0 ∧
          SatisfiesOutputRiskAwareQC
            (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
            (Φ_bad.realize relu) (classificationSpecMatrixPaper Γ)) ∧
      (∀ x : Fin 1 → ℝ, Φ_bad.realize relu x 0 < Φ_bad.realize relu x 2) ∧
      0 < wcCvar (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
        (fun x ↦ Φ_bad.realize relu x.ofLp 2 - Φ_bad.realize relu x.ofLp 0) ∧
      (∃ e₂ : Fin 0 ≃ ANNHiddenIdx Φ_bad_rep,
        let 𝒬_bad_rep := reindexActQC e₂ '' reluQCSet 0
        SatisfiesActivationQC relu 𝒬_bad_rep ∧
          (0 : Matrix ((ANNHiddenIdx Φ_bad_rep ⊕ ANNHiddenIdx Φ_bad_rep) ⊕ Unit)
            ((ANNHiddenIdx Φ_bad_rep ⊕ ANNHiddenIdx Φ_bad_rep) ⊕ Unit) ℝ) ∈ 𝒬_bad_rep ∧
          ANN.liftInMatrix Φ_bad_rep P_bad + ANN.liftMidMatrix Φ_bad_rep 0 +
            ANN.liftOutMatrix Φ_bad_rep (classificationSpecMatrixRepaired Γ) ≤ 0 ∧
          SatisfiesOutputRiskAwareQC
            (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
            (Φ_bad_rep.realize relu) (classificationSpecMatrixRepaired Γ)) ∧
      (∀ (x : Fin 1 → ℝ) (i : Fin 3), i ≠ 0 →
        Φ_bad_rep.realize relu x 0 < Φ_bad_rep.realize relu x i) ∧
      (∀ i : Fin 3, i ≠ 0 →
        0 < wcCvar (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
          (fun x ↦ Φ_bad_rep.realize relu x.ofLp i - Φ_bad_rep.realize relu x.ofLp 0)) := by
  intro Γ P_bad Φ_bad Φ_bad_rep
  obtain ⟨hΓ_symm, hΓ_nn, hΓ_diag⟩ := swap12_props
  have hP_symm : P_bad.IsSymm := by
    ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [P_bad, Matrix.isSymm_one.apply]
  have hPaper_symm := isSymm_classificationSpecMatrixPaper (n := 1) hΓ_symm
  have hRep_symm : (classificationSpecMatrixRepaired (n := 1) Γ).IsSymm := by
    rw [classificationSpecMatrixRepaired_def, Matrix.IsSymm, Matrix.transpose_neg, hPaper_symm.eq]
  have hIn : SatisfiesRiskAwareQCSet
      (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ) {-P_bad} :=
    satisfiesRiskAwareQCSet_pBad
  have hAct1 : SatisfiesActivationQC relu
      (reindexActQC (singleHiddenEmptyEquiv ⟨0, ![0, -10, 1]⟩) '' reluQCSet 0) :=
    satisfiesActivationQC_reindex _ (satisfiesActivationQC_reluQCSet 0)
  have hAct2 : SatisfiesActivationQC relu
      (reindexActQC (singleHiddenEmptyEquiv ⟨0, ![-10, 0, 0]⟩) '' reluQCSet 0) :=
    satisfiesActivationQC_reindex _ (satisfiesActivationQC_reluQCSet 0)
  have hQ1 : (0 : Matrix ((ANNHiddenIdx Φ_bad ⊕ ANNHiddenIdx Φ_bad) ⊕ Unit)
      ((ANNHiddenIdx Φ_bad ⊕ ANNHiddenIdx Φ_bad) ⊕ Unit) ℝ) ∈
      reindexActQC (singleHiddenEmptyEquiv ⟨0, ![0, -10, 1]⟩) '' reluQCSet 0 :=
    zero_mem_singleReluQCSet ⟨0, ![0, -10, 1]⟩
  have hQ2 : (0 : Matrix ((ANNHiddenIdx Φ_bad_rep ⊕ ANNHiddenIdx Φ_bad_rep) ⊕ Unit)
      ((ANNHiddenIdx Φ_bad_rep ⊕ ANNHiddenIdx Φ_bad_rep) ⊕ Unit) ℝ) ∈
      reindexActQC (singleHiddenEmptyEquiv ⟨0, ![-10, 0, 0]⟩) '' reluQCSet 0 :=
    zero_mem_singleReluQCSet ⟨0, ![-10, 0, 0]⟩
  have hLMI1 : ANN.liftInMatrix Φ_bad P_bad + ANN.liftMidMatrix Φ_bad 0 +
      ANN.liftOutMatrix Φ_bad (classificationSpecMatrixPaper Γ) ≤ 0 := by
    rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [ANN.liftInMatrix_def, ANN.liftMidMatrix_def, ANN.liftOutMatrix_def,
        Matrix.mul_zero, Matrix.zero_mul]
      exact ((isSymm_congr _ hP_symm).add Matrix.isSymm_zero).add
        (isSymm_congr _ hPaper_symm)
    · rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
        ANN.liftMidMatrix_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec,
        dotProduct_zero, add_zero]
      have hin := singleZero_liftIn_pBad_le ![0, -10, 1] w
      have hout := singleZero_liftOut_paper_eq ![0, -10, 1] w
      norm_num at hout
      linarith [sq_nonneg (w (Sum.inr ()))]
  have hLMI2 : ANN.liftInMatrix Φ_bad_rep P_bad + ANN.liftMidMatrix Φ_bad_rep 0 +
      ANN.liftOutMatrix Φ_bad_rep (classificationSpecMatrixRepaired Γ) ≤ 0 := by
    rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [ANN.liftInMatrix_def, ANN.liftMidMatrix_def, ANN.liftOutMatrix_def,
        Matrix.mul_zero, Matrix.zero_mul]
      exact ((isSymm_congr _ hP_symm).add Matrix.isSymm_zero).add
        (isSymm_congr _ hRep_symm)
    · rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
        ANN.liftMidMatrix_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec,
        dotProduct_zero, add_zero]
      have hin := singleZero_liftIn_pBad_le ![-10, 0, 0] w
      have hout_neg : w ⬝ᵥ ANN.liftOutMatrix Φ_bad_rep
            (classificationSpecMatrixRepaired Γ) *ᵥ w =
          -(w ⬝ᵥ ANN.liftOutMatrix Φ_bad_rep
            (classificationSpecMatrixPaper Γ) *ᵥ w) := by
        simp only [ANN.liftOutMatrix_def, classificationSpecMatrixRepaired_def,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg]
      have hout := singleZero_liftOut_paper_eq ![-10, 0, 0] w
      norm_num at hout
      linarith [sq_nonneg (w (Sum.inr ()))]
  have hOut1 : SatisfiesOutputRiskAwareQC
      (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
      (Φ_bad.realize relu) (classificationSpecMatrixPaper Γ) :=
    ANN.satisfiesOutputRiskAwareQC_of_lmi Φ_bad relu Matrix.PosDef.one.posSemidef
      (by norm_num) (by norm_num) measurable_relu hIn hAct1 rfl hQ1 hPaper_symm hLMI1
  have hOut2 : SatisfiesOutputRiskAwareQC
      (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
      (Φ_bad_rep.realize relu) (classificationSpecMatrixRepaired Γ) :=
    ANN.satisfiesOutputRiskAwareQC_of_lmi Φ_bad_rep relu Matrix.PosDef.one.posSemidef
      (by norm_num) (by norm_num) measurable_relu hIn hAct2 rfl hQ2 hRep_symm hLMI2
  have hf1 (x : Fin 1 → ℝ) : Φ_bad.realize relu x = ![0, -10, 1] :=
    ann_single_zero_realize ![0, -10, 1] relu x
  have hf2 (x : Fin 1 → ℝ) : Φ_bad_rep.realize relu x = ![-10, 0, 0] :=
    ann_single_zero_realize ![-10, 0, 0] relu x
  refine ⟨hΓ_symm, hΓ_nn, hΓ_diag, hIn,
    ⟨singleHiddenEmptyEquiv ⟨0, ![0, -10, 1]⟩, hAct1, hQ1, hLMI1, hOut1⟩,
    fun x ↦ by simp [hf1], ?_,
    ⟨singleHiddenEmptyEquiv ⟨0, ![-10, 0, 0]⟩, hAct2, hQ2, hLMI2, hOut2⟩,
    fun x i hi ↦ by fin_cases i <;> simp [hf2] at hi ⊢, fun i hi ↦ ?_⟩
  · have hfn : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Φ_bad.realize relu x.ofLp 2 - Φ_bad.realize relu x.ofLp 0) = fun _ ↦ (1 : ℝ) := by
      ext x; simp [hf1]
    have hcw := wcCvar_const_eq (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      Matrix.PosSemidef.one (ε := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 1
    rw [hfn]
    change 0 < ProbabilityTheory.wcCvar
      (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
      (fun _ ↦ 1)
    rw [hcw]; norm_num
  · have hfn : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Φ_bad_rep.realize relu x.ofLp i - Φ_bad_rep.realize relu x.ofLp 0) =
        fun _ ↦ (10 : ℝ) := by
      ext x; fin_cases i <;> simp [hf2] at hi ⊢
    have hcw := wcCvar_const_eq (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      Matrix.PosSemidef.one (ε := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 10
    rw [hfn]
    change 0 < ProbabilityTheory.wcCvar
      (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 5 : ℝ)
      (fun _ ↦ 10)
    rw [hcw]; norm_num

/-- Exact linear-margin output QC matrix encoding `f(x)_i - f(x)_c ≤ 0` (`2025TAC4.tex:638`). -/
def classificationMarginSpecMatrix (n k : ℕ) (c i : Fin k) :
    Matrix ((Fin n ⊕ Fin k) ⊕ Unit) ((Fin n ⊕ Fin k) ⊕ Unit) ℝ :=
  let v : Fin n ⊕ Fin k → ℝ :=
    Sum.elim 0 (fun j ↦ (if j = i then (1 / 2 : ℝ) else 0) - (if j = c then 1 / 2 else 0))
  Matrix.fromBlocks 0 (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v) 0

theorem classificationMarginSpecMatrix_def (n k : ℕ) (c i : Fin k) :
    classificationMarginSpecMatrix n k c i =
      let v : Fin n ⊕ Fin k → ℝ :=
        Sum.elim 0 (fun j ↦ (if j = i then (1 / 2 : ℝ) else 0) - (if j = c then 1 / 2 else 0))
      Matrix.fromBlocks 0 (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v) 0 := by
  unfold classificationMarginSpecMatrix; rfl

/-- Symmetry of `classificationMarginSpecMatrix n k c i`. -/
theorem isSymm_classificationMarginSpecMatrix (n k : ℕ) (c i : Fin k) :
    (classificationMarginSpecMatrix n k c i).IsSymm := by
  rw [classificationMarginSpecMatrix_def]
  ext ((a | a) | ⟨⟩) ((b | b) | ⟨⟩) <;> simp [Matrix.transpose_apply]

private lemma quadForm_classificationMarginSpecMatrix_t {n k : ℕ} (c i : Fin k)
    (u : (Fin n ⊕ Fin k) ⊕ Unit → ℝ) :
    u ⬝ᵥ classificationMarginSpecMatrix n k c i *ᵥ u =
      u (Sum.inr ()) * (u (Sum.inl (Sum.inr i)) - u (Sum.inl (Sum.inr c))) := by
  rw [classificationMarginSpecMatrix_def]; dsimp only
  let w : Fin k → ℝ := fun j ↦ (if j = i then (1 / 2 : ℝ) else 0) - (if j = c then 1 / 2 else 0)
  have h2 : (∑ j : Fin k, w j * u (Sum.inl (Sum.inr j))) =
      (1 / 2 : ℝ) * u (Sum.inl (Sum.inr i)) - (1 / 2 : ℝ) * u (Sum.inl (Sum.inr c)) := by
    simp only [w, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have h1 : (∑ j : Fin k, u (Sum.inl (Sum.inr j)) * (w j * u (Sum.inr ()))) =
      u (Sum.inr ()) * (∑ j : Fin k, w j * u (Sum.inl (Sum.inr j))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  change (∑ j : Fin k, u (Sum.inl (Sum.inr j)) * (w j * u (Sum.inr ()))) +
      u (Sum.inr ()) * (∑ j : Fin k, w j * u (Sum.inl (Sum.inr j))) = _
  rw [h1, h2]; ring

/-- Exact linear-margin identity `[xᵀ  yᵀ  1] S_{c, i} [xᵀ  yᵀ  1]ᵀ = y i - y c`. -/
theorem quadForm_classificationMarginSpecMatrix {n k : ℕ} (c i : Fin k)
    (x : Fin n → ℝ) (y : Fin k → ℝ) :
    outputAugVec x y ⬝ᵥ classificationMarginSpecMatrix n k c i *ᵥ outputAugVec x y =
      y i - y c := by rw [quadForm_classificationMarginSpecMatrix_t]; simp

/-- Exact equivalence between `SatisfiesOutputRiskAwareQC` for
`classificationMarginSpecMatrix n k c i` and `WC-CVaR_{ℱ, ε}(f(x)_i - f(x)_c) ≤ 0`. -/
theorem satisfiesOutputRiskAwareQC_classificationMarginSpecMatrix_iff {n k : ℕ}
    (ℱ : Set (Measure (EuclideanSpace ℝ (Fin n)))) (ε : ℝ)
    (f : (Fin n → ℝ) → (Fin k → ℝ)) (c i : Fin k) :
    SatisfiesOutputRiskAwareQC ℱ ε f (classificationMarginSpecMatrix n k c i) ↔
      wcCvar ℱ ε (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp i - f x.ofLp c) ≤ 0 := by
  rw [satisfiesOutputRiskAwareQC_iff, and_iff_right (isSymm_classificationMarginSpecMatrix n k c i)]
  simp only [quadForm_classificationMarginSpecMatrix]

/-- **Theorem III.1 Risk-Aware Classification Certification (`2025TAC4.tex:638`)**: if for every
`i ≠ c` there exist `-P_i ∈ ℋ_x` and `Q_i ∈ 𝒬_φ` satisfying the `Theorem III.1` LMI with
`classificationMarginSpecMatrix Φ.inDim Φ.outDim c i`, then
`WC-CVaR_{𝒫(μ, Cov), ε}(f(x)_i - f(x)_c) ≤ 0` for all `i ≠ c`. -/
theorem ANN.riskAwareClassification_of_lmi (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    {μ : EuclideanSpace ℝ (Fin Φ.inDim)} {Cov : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ}
    (hCov : Cov.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hMeas : Measurable φ)
    {ℋ_x : Set (Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ)}
    {𝒬_φ : Set (Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ)}
    (c : Fin Φ.outDim) (hIn : SatisfiesRiskAwareQCSet (momentAmbiguitySet μ Cov) ε ℋ_x)
    (hAct : SatisfiesActivationQC φ 𝒬_φ)
    (hLMI : ∀ i : Fin Φ.outDim, i ≠ c →
      ∃ (P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ)
        (Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
          ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ),
        -P ∈ ℋ_x ∧ Q ∈ 𝒬_φ ∧ ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ Q +
          ANN.liftOutMatrix Φ (classificationMarginSpecMatrix Φ.inDim Φ.outDim c i) ≤ 0) :
    ∀ i : Fin Φ.outDim, i ≠ c → wcCvar (momentAmbiguitySet μ Cov) ε
      (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦ Φ.realize φ x.ofLp i - Φ.realize φ x.ofLp c) ≤
      0 := fun i hi ↦ by
  rcases hLMI i hi with ⟨P, Q, hP, hQ, hle⟩
  exact (satisfiesOutputRiskAwareQC_classificationMarginSpecMatrix_iff _ ε _ c i).mp
    (ANN.satisfiesOutputRiskAwareQC_of_lmi Φ φ hCov hε₀ hε₁ hMeas hIn hAct hP hQ
      (isSymm_classificationMarginSpecMatrix Φ.inDim Φ.outDim c i) hle)

end Classification

/-! ### Concrete Non-Degenerate `Fin 2`-Input `Fin 3`-Output ReLU Classifier Witness -/

section ClassificationWitness

/-- Concrete 1-hidden-layer ReLU `NeuralNetwork.ANN` classifier mapping `ℝ² → ℝ³` via
`x ↦ ![10, relu (x 0), relu (x 1)]`. -/
abbrev classWitnessANN : NeuralNetwork.ANN :=
  ⟨2, 3, NeuralNetwork.ANNChain.cons ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), 0⟩
    (NeuralNetwork.ANNChain.single ⟨Matrix.of ![![0, 0], ![1, 0], ![0, 1]], ![10, 0, 0]⟩)⟩

/-- Exact realization formula `classWitnessANN.realize relu x = ![10, relu (x 0), relu (x 1)]`. -/
theorem classWitnessANN_realize (x : Fin 2 → ℝ) :
    classWitnessANN.realize relu x = ![10, relu (x 0), relu (x 1)] := by
  rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single]
  ext i
  rw [NeuralNetwork.AffineLayer.eval_apply]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply]

/-- Positive definite input covariance `Cov = (1/4) I_2`. -/
def classWitnessCov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1

theorem posDef_classWitnessCov : classWitnessCov.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)

/-- Input QC matrix `P = diag(-I_2, 1)` for `Cov = (1/4) I_2` and `ε = 1 / 2`. -/
def classWitnessP : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := Matrix.fromBlocks (-1) 0 0 1

theorem satisfiesRiskAwareQCSet_classWitnessP :
    SatisfiesRiskAwareQCSet
      (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) classWitnessCov)
      (1 / 2 : ℝ) {-classWitnessP} := by
  rw [satisfiesRiskAwareQCSet_iff]; rintro H rfl
  let N : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := Matrix.fromBlocks 1 0 0 0
  have hN : N.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    rw [Matrix.isHermitian_iff_isSymm]
    ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [N, Matrix.isSymm_one.apply]) fun z ↦ by
    simp only [N, star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, zero_mul, add_zero,
      Fin.sum_univ_two]
    norm_num; nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inl 1))]
  have hNH : (N - (-classWitnessP - Matrix.fromBlocks 0 0 0 ((-1 : ℝ) • 1))).PosSemidef := by
    rw [show N - (-classWitnessP - Matrix.fromBlocks 0 0 0 ((-1 : ℝ) • 1)) = 0 by
      ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [N, classWitnessP]]
    exact Matrix.PosSemidef.zero
  have htr : (-1 : ℝ) + (1 / 2 : ℝ)⁻¹ *
      (augmentedMomentMatrix (0 : EuclideanSpace ℝ (Fin 2)) classWitnessCov * N).trace ≤ 0 := by
    rw [show augmentedMomentMatrix (0 : EuclideanSpace ℝ (Fin 2)) classWitnessCov =
        Matrix.fromBlocks classWitnessCov 0 0 1 by
      ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [augmentedMomentMatrix_eq]]
    simp [N, classWitnessCov, Matrix.fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type]
    norm_num
  exact satisfiesRiskAwareQC_of_sdp posDef_classWitnessCov.posSemidef (by norm_num) (by norm_num)
    (-classWitnessP) (-1) hN hNH htr

private def classWitnessHiddenEquiv : Fin 2 ≃ ANNHiddenIdx classWitnessANN where
  toFun i := ⟨⟨0, Nat.zero_lt_one⟩, ⟨i.val, i.isLt⟩⟩
  invFun p := ⟨p.2.val, by
    rcases p with ⟨⟨k, hk⟩, i⟩; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact i.isLt⟩
  left_inv _ := Fin.ext rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨i, _⟩⟩; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; rfl

/-- Appendix A ReLU activation QC matrix `Q` (`λ = 1`, `λ_pair = 0`, `ν = 0`, `η = 0`) on
`ANNHiddenIdx classWitnessANN`. -/
def classWitnessQ :
    Matrix ((ANNHiddenIdx classWitnessANN ⊕ ANNHiddenIdx classWitnessANN) ⊕ Unit)
      ((ANNHiddenIdx classWitnessANN ⊕ ANNHiddenIdx classWitnessANN) ⊕ Unit) ℝ :=
  reindexActQC classWitnessHiddenEquiv (reluQCMatrix (d := 2) 1 0 0 0)

theorem satisfiesActivationQC_classWitnessQ : SatisfiesActivationQC relu {classWitnessQ} := by
  have h := satisfiesActivationQC_reindex classWitnessHiddenEquiv
    (satisfiesActivationQC_reluQCSet 2)
  rw [satisfiesActivationQC_iff] at h ⊢; rintro Q rfl
  exact h _ ⟨reluQCMatrix (d := 2) 1 0 0 0, mem_reluQCSet_iff.mpr
    ⟨1, 0, 0, 0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, rfl⟩, rfl⟩


private lemma quadForm_reindexActQC_vec {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (Q : Matrix ((α ⊕ α) ⊕ Unit) ((α ⊕ α) ⊕ Unit) ℝ) (u : (β ⊕ β) ⊕ Unit → ℝ) :
    u ⬝ᵥ reindexActQC e Q *ᵥ u =
      (u ∘ Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit)) ⬝ᵥ Q *ᵥ
        (u ∘ Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit)) := by
  set eAug : (α ⊕ α) ⊕ Unit ≃ (β ⊕ β) ⊕ Unit :=
    Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit)
  have hEntry (p q : (β ⊕ β) ⊕ Unit) :
      reindexActQC e Q p q = Q (eAug.symm p) (eAug.symm q) := by
    rw [reindexActQC_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [dotProduct, mulVec, Function.comp_apply]
  simp_rw [hEntry]
  rw [← Equiv.sum_comp eAug]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Equiv.sum_comp eAug]; simp only [Equiv.symm_apply_apply]

private abbrev classSIdx (k i : ℕ) (hk : k < classWitnessANN.length)
    (hi : i < classWitnessANN.dimAt k) : ANNStackedIdx classWitnessANN := ⟨⟨k, hk⟩, ⟨i, hi⟩⟩

private lemma classWitness_in_quad (w : ANNStackedIdx classWitnessANN ⊕ Unit → ℝ) :
    w ⬝ᵥ ANN.liftInMatrix classWitnessANN classWitnessP *ᵥ w =
      -(w (Sum.inl (classSIdx 0 0 Nat.zero_lt_two Nat.zero_lt_two)) ^ 2 +
        w (Sum.inl (classSIdx 0 1 Nat.zero_lt_two Nat.one_lt_two)) ^ 2) +
        w (Sum.inr ()) ^ 2 := by
  rw [ANN.liftInMatrix_def, dotProduct_transpose_mul_mul_mulVec]
  have hLin : Matrix.fromBlocks (annInSelector classWitnessANN) 0 0
      (1 : Matrix Unit Unit ℝ) *ᵥ w =
      Sum.elim ![w (Sum.inl (classSIdx 0 0 Nat.zero_lt_two Nat.zero_lt_two)),
        w (Sum.inl (classSIdx 0 1 Nat.zero_lt_two Nat.one_lt_two))] (fun _ ↦ w (Sum.inr ())) := by
    ext (a | ⟨⟩)
    · rw [show (Matrix.fromBlocks (annInSelector classWitnessANN) 0 0
          (1 : Matrix Unit Unit ℝ) *ᵥ w) (Sum.inl a) =
          (annSelectorE classWitnessANN ⟨0, classWitnessANN.length_pos⟩ *ᵥ
            fun p ↦ w (Sum.inl p)) (a.cast classWitnessANN.dimAt_zero.symm) by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, annInSelector_apply],
        annSelectorE_mulVec_apply]; fin_cases a <;> rfl
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hLin]; simp [classWitnessP, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]; ring

private lemma classWitness_mid_quad (w : ANNStackedIdx classWitnessANN ⊕ Unit → ℝ) :
    w ⬝ᵥ ANN.liftMidMatrix classWitnessANN classWitnessQ *ᵥ w =
      2 * w (Sum.inl (classSIdx 1 0 Nat.one_lt_two Nat.zero_lt_two)) *
        (w (Sum.inl (classSIdx 0 0 Nat.zero_lt_two Nat.zero_lt_two)) -
          w (Sum.inl (classSIdx 1 0 Nat.one_lt_two Nat.zero_lt_two))) +
      2 * w (Sum.inl (classSIdx 1 1 Nat.one_lt_two Nat.one_lt_two)) *
        (w (Sum.inl (classSIdx 0 1 Nat.zero_lt_two Nat.one_lt_two)) -
          w (Sum.inl (classSIdx 1 1 Nat.one_lt_two Nat.one_lt_two))) := by
  let v : ANNStackedIdx classWitnessANN → ℝ := fun p ↦ w (Sum.inl p)
  rw [ANN.liftMidMatrix_def, dotProduct_transpose_mul_mul_mulVec,
    show classWitnessQ = reindexActQC classWitnessHiddenEquiv (reluQCMatrix (d := 2) 1 0 0 0)
      from rfl, quadForm_reindexActQC_vec]
  set L : Matrix ((ANNHiddenIdx classWitnessANN ⊕ ANNHiddenIdx classWitnessANN) ⊕ Unit)
      (ANNStackedIdx classWitnessANN ⊕ Unit) ℝ := Matrix.fromBlocks
    (stackRows (ANN.compactA classWitnessANN) (annCompactB classWitnessANN))
    (stackRows (Matrix.replicateCol Unit (ANN.compactBVec classWitnessANN)) 0) 0 1
  let eAug := Equiv.sumCongr (Equiv.sumCongr classWitnessHiddenEquiv classWitnessHiddenEquiv)
    (Equiv.refl Unit)
  have hT : reluMultiplierT (d := 2) 1 0 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [reluMultiplierT_apply]
  have hLw : (L *ᵥ w) ∘ eAug = Sum.elim
      (Sum.elim ![v (classSIdx 0 0 Nat.zero_lt_two Nat.zero_lt_two),
        v (classSIdx 0 1 Nat.zero_lt_two Nat.one_lt_two)]
        ![v (classSIdx 1 0 Nat.one_lt_two Nat.zero_lt_two),
          v (classSIdx 1 1 Nat.one_lt_two Nat.one_lt_two)]) (fun _ ↦ w (Sum.inr ())) := by
    ext ((a | a) | ⟨⟩)
    · rw [Function.comp_apply, show (L *ᵥ w) (eAug (Sum.inl (Sum.inl a))) =
          (ANN.compactA classWitnessANN *ᵥ v) (classWitnessHiddenEquiv a) by
        change (L *ᵥ w) (Sum.inl (Sum.inl (classWitnessHiddenEquiv a))) = _
        have hb : ANN.compactBVec classWitnessANN (classWitnessHiddenEquiv a) = 0 := by
          rw [ANN.compactBVec_apply]; rfl
        simp only [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, stackRows_inl,
          Matrix.replicateCol_apply, hb, zero_mul, add_zero]; rfl]
      change (ANN.compactA classWitnessANN *ᵥ v) ⟨⟨0, Nat.zero_lt_one⟩, ⟨a.val, a.isLt⟩⟩ = _
      rw [ANN.compactA_mulVec_apply]; dsimp only [Matrix.mulVec, dotProduct]
      change (∑ m : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) a m *
        v (classSIdx 0 m.val Nat.zero_lt_two m.isLt)) = _
      simp only [Fin.sum_univ_two, Matrix.one_apply]; fin_cases a <;> simp
    · rw [Function.comp_apply, show (L *ᵥ w) (eAug (Sum.inl (Sum.inr a))) =
          (annCompactB classWitnessANN *ᵥ v) (classWitnessHiddenEquiv a) by
        change (L *ᵥ w) (Sum.inl (Sum.inr (classWitnessHiddenEquiv a))) = _
        simp only [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, stackRows_inr,
          Matrix.zero_apply, zero_mul, add_zero]; rfl]
      change (annCompactB classWitnessANN *ᵥ v) ⟨⟨0, Nat.zero_lt_one⟩, ⟨a.val, a.isLt⟩⟩ = _
      rw [annCompactB_mulVec_apply]; fin_cases a <;> rfl
    · simp [L, eAug, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hLw, reluQCMatrix_def, hT]
  simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, v]; ring

private lemma classWitness_out_quad (i : Fin 3) (hi : i ≠ 0)
    (w : ANNStackedIdx classWitnessANN ⊕ Unit → ℝ) :
    w ⬝ᵥ ANN.liftOutMatrix classWitnessANN (classificationMarginSpecMatrix 2 3 0 i) *ᵥ w =
      ((if i.val = 1 then w (Sum.inl (classSIdx 1 0 Nat.one_lt_two Nat.zero_lt_two))
        else w (Sum.inl (classSIdx 1 1 Nat.one_lt_two Nat.one_lt_two))) - 10 * w (Sum.inr ())) *
        w (Sum.inr ()) := by
  let v : ANNStackedIdx classWitnessANN → ℝ := fun p ↦ w (Sum.inl p)
  rw [ANN.liftOutMatrix_def, dotProduct_transpose_mul_mul_mulVec,
    quadForm_classificationMarginSpecMatrix_t]
  set Lout : Matrix ((Fin classWitnessANN.inDim ⊕ Fin classWitnessANN.outDim) ⊕ Unit)
      (ANNStackedIdx classWitnessANN ⊕ Unit) ℝ := Matrix.fromBlocks
    (stackRows (annInSelector classWitnessANN) (annOutWeight classWitnessANN *
      annSelectorE classWitnessANN ⟨classWitnessANN.hiddenLength,
        Nat.sub_lt classWitnessANN.length_pos Nat.zero_lt_one⟩))
    (stackRows 0 (Matrix.replicateCol Unit (annOutBias classWitnessANN))) 0 1
  have ht : (Lout *ᵥ w) (Sum.inr ()) = w (Sum.inr ()) := by
    simp [Lout, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hout_j (j : Fin 3) : (Lout *ᵥ w) (Sum.inl (Sum.inr j)) =
      ![10 * w (Sum.inr ()), v (classSIdx 1 0 Nat.one_lt_two Nat.zero_lt_two),
        v (classSIdx 1 1 Nat.one_lt_two Nat.one_lt_two)] j := by
    have h1 : (Lout *ᵥ w) (Sum.inl (Sum.inr j)) =
        (annOutWeight classWitnessANN *ᵥ
          (annSelectorE classWitnessANN ⟨classWitnessANN.hiddenLength,
            Nat.sub_lt classWitnessANN.length_pos Nat.zero_lt_one⟩ *ᵥ v)) j +
          annOutBias classWitnessANN j * w (Sum.inr ()) := by
      rw [Matrix.mulVec_mulVec]
      simp only [Lout, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, stackRows_inr,
        Matrix.replicateCol_apply, v]
    rw [h1, Matrix.mulVec, dotProduct]
    have hsum : (∑ x : Fin (classWitnessANN.dimAt classWitnessANN.hiddenLength),
        annOutWeight classWitnessANN j x *
          (annSelectorE classWitnessANN ⟨classWitnessANN.hiddenLength,
            Nat.sub_lt classWitnessANN.length_pos Nat.zero_lt_one⟩ *ᵥ v) x) =
        (Matrix.of ![![0, 0], ![1, 0], ![0, 1]] : Matrix (Fin 3) (Fin 2) ℝ) j 0 *
            v (classSIdx 1 0 Nat.one_lt_two Nat.zero_lt_two) +
          (Matrix.of ![![0, 0], ![1, 0], ![0, 1]] : Matrix (Fin 3) (Fin 2) ℝ) j 1 *
            v (classSIdx 1 1 Nat.one_lt_two Nat.one_lt_two) := by
      let f : Fin (classWitnessANN.dimAt classWitnessANN.hiddenLength) → ℝ := fun x ↦
        annOutWeight classWitnessANN j x *
          (annSelectorE classWitnessANN ⟨classWitnessANN.hiddenLength,
            Nat.sub_lt classWitnessANN.length_pos Nat.zero_lt_one⟩ *ᵥ v) x
      let idx0 : Fin (classWitnessANN.dimAt classWitnessANN.hiddenLength) := ⟨0, Nat.zero_lt_two⟩
      let idx1 : Fin (classWitnessANN.dimAt classWitnessANN.hiddenLength) := ⟨1, Nat.one_lt_two⟩
      have htwo : (∑ x, f x) = f idx0 + f idx1 := by
        change (∑ x : Fin 2, f ⟨x.val, x.isLt⟩) = _
        rw [Fin.sum_univ_two]; rfl
      have h0 : annOutWeight classWitnessANN j idx0 =
          (Matrix.of ![![0, 0], ![1, 0], ![0, 1]] : Matrix (Fin 3) (Fin 2) ℝ) j 0 := by
        rw [annOutWeight_apply]; rfl
      have h1' : annOutWeight classWitnessANN j idx1 =
          (Matrix.of ![![0, 0], ![1, 0], ![0, 1]] : Matrix (Fin 3) (Fin 2) ℝ) j 1 := by
        rw [annOutWeight_apply]; rfl
      have hs0 := annSelectorE_mulVec_apply classWitnessANN
        ⟨classWitnessANN.hiddenLength, Nat.sub_lt classWitnessANN.length_pos Nat.zero_lt_one⟩
        v idx0
      have hs1 := annSelectorE_mulVec_apply classWitnessANN
        ⟨classWitnessANN.hiddenLength, Nat.sub_lt classWitnessANN.length_pos Nat.zero_lt_one⟩
        v idx1
      refine htwo.trans ?_
      dsimp only [f]
      rw [h0, h1', hs0, hs1]; rfl
    have hb : annOutBias classWitnessANN j = ![10, 0, 0] j := by
      rw [annOutBias_apply]; rfl
    rw [hsum, hb]
    fin_cases j <;> simp
  rw [ht, hout_j i, hout_j 0]
  rcases i with ⟨_ | _ | _ | _, hi'⟩ <;> [exact absurd rfl hi; (simp [v]; ring);
    (simp [v]; ring); omega]

private lemma classWitness_lmi (i : Fin 3) (hi : i ≠ 0) :
    ANN.liftInMatrix classWitnessANN classWitnessP +
      ANN.liftMidMatrix classWitnessANN classWitnessQ +
      ANN.liftOutMatrix classWitnessANN (classificationMarginSpecMatrix 2 3 0 i) ≤ 0 := by
  have hPin : classWitnessP.IsSymm := by
    ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [classWitnessP, Matrix.isSymm_one.apply]
  rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [ANN.liftInMatrix_def, ANN.liftMidMatrix_def, ANN.liftOutMatrix_def]
    exact ((isSymm_congr _ hPin).add (isSymm_congr _ (isSymm_reindexActQC classWitnessHiddenEquiv
      (isSymm_reluQCMatrix (d := 2) 1 0 0 0)))).add
      (isSymm_congr _ (isSymm_classificationMarginSpecMatrix 2 3 0 i))
  · rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
      classWitness_in_quad w, classWitness_mid_quad w, classWitness_out_quad i hi w]
    set x₀ := w (Sum.inl (classSIdx 0 0 Nat.zero_lt_two Nat.zero_lt_two))
    set x₁ := w (Sum.inl (classSIdx 0 1 Nat.zero_lt_two Nat.one_lt_two))
    set h₀ := w (Sum.inl (classSIdx 1 0 Nat.one_lt_two Nat.zero_lt_two))
    set h₁ := w (Sum.inl (classSIdx 1 1 Nat.one_lt_two Nat.one_lt_two))
    set t := w (Sum.inr ())
    rcases i with ⟨_ | _ | _ | _, hi'⟩
    · exact absurd rfl hi
    · simp only [↓reduceIte]; nlinarith [sq_nonneg (x₀ - h₀), sq_nonneg (h₀ - t / 2), sq_nonneg t,
        sq_nonneg (x₁ - h₁), sq_nonneg h₁]
    · simp only [Nat.reduceEqDiff, ↓reduceIte]; nlinarith [sq_nonneg (x₁ - h₁),
        sq_nonneg (h₁ - t / 2), sq_nonneg t, sq_nonneg (x₀ - h₀), sq_nonneg h₀]
    · omega

/-- **Concrete Non-Degenerate `Fin 2`-Input `Fin 3`-Output ReLU Classifier Witness**: exhibits
`classWitnessCov ≻ 0`, `SatisfiesRiskAwareQCSet ... {-classWitnessP}`,
`SatisfiesActivationQC relu {classWitnessQ}`, the `Theorem III.1` LMI for `c = 0`, `i ∈ {1, 2}`,
and the certified margin bounds via `ANN.riskAwareClassification_of_lmi`. -/
theorem classWitness_classification_certification :
    classWitnessCov.PosDef ∧
      SatisfiesRiskAwareQCSet
        (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) classWitnessCov)
        (1 / 2 : ℝ) {-classWitnessP} ∧
      SatisfiesActivationQC relu {classWitnessQ} ∧
      (∀ i : Fin 3, i ≠ 0 → ANN.liftInMatrix classWitnessANN classWitnessP +
        ANN.liftMidMatrix classWitnessANN classWitnessQ +
        ANN.liftOutMatrix classWitnessANN (classificationMarginSpecMatrix 2 3 0 i) ≤ 0) ∧
      (∀ i : Fin 3, i ≠ 0 →
        wcCvar (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) classWitnessCov) (1 / 2 : ℝ)
          (fun x : EuclideanSpace ℝ (Fin 2) ↦
            classWitnessANN.realize relu x.ofLp i - classWitnessANN.realize relu x.ofLp 0) ≤ 0) :=
  ⟨posDef_classWitnessCov, satisfiesRiskAwareQCSet_classWitnessP,
    satisfiesActivationQC_classWitnessQ, fun i hi ↦ classWitness_lmi i hi,
    ANN.riskAwareClassification_of_lmi classWitnessANN relu posDef_classWitnessCov.posSemidef
      (by norm_num) (by norm_num) measurable_relu 0 satisfiesRiskAwareQCSet_classWitnessP
      satisfiesActivationQC_classWitnessQ
      fun i hi ↦ ⟨classWitnessP, classWitnessQ, rfl, rfl, classWitness_lmi i hi⟩⟩

end ClassificationWitness

end Papers.arxiv_2509_17413

end
