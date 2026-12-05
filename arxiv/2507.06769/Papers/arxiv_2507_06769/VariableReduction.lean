module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuancheng Luo, Dmitriy Yamkovoy, Guillermo
   Garcia, "Constraint Optimized Multichannel Mixer-limiter Design", arXiv:2507.06769 (v3),
   https://arxiv.org/abs/2507.06769, DOI: https://doi.org/10.1109/ICASSP55912.2026.11462289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Band Multi-Content Pre-Mixing Variable Reduction

Formalizes the first part of Section IV (`\label{SEC:VCR}`, equations
`\eqref{EQ:VCR:CONSTR}`–`\eqref{EQ:VCR:PREMIX}`) of Luo, Yamkovoy, and Garcia
(`arXiv:2507.06769v3`): column-major vectorization of multi-band multi-content gain matrices,
linear pre-mixing reduction `x = P y`, preservation of positive semi-definiteness and QP
feasibility, and structural properties (losslessness `P 1 = 1`, row uncoupling, and box-bound
propagation) for the single-channel, multi-band, multi-content, and concatenation Kronecker
pre-mixers.

## Main declarations

- `vecCol`, `unvecCol`, `mixerMatrix`: column-major vectorization of `N_B × N_C` gain matrices
  and reshaped mixer matrices `S_m` (`\eqref{EQ:VCR:CONSTR}`).
- `tensorMultibandFeasible`, `tensorMultibandFeasible_iff_vectorized`: equivalence between the
  4-tensor multi-band multi-content constraints and vectorized frame constraints.
- `premixedQpObjective_eq`, `premixed_posSemidef`, `premixed_feasible_lifts`: quadratic objective
  substitution `f(P y)`, convexity preservation `Pᵀ Q P ⪰ 0`, and lifting of reduced feasible
  solutions (`\eqref{EQ:VCR:LOWRANK}`).
- `singleChannelPremixer`, `multiBandPremixer`, `multiContentPremixer`, `concatenationPremixer`:
  the four pre-mixer matrices of `\eqref{EQ:VCR:PREMIX}`.
- `singleChannelPremixer_lossless`, `multiBandPremixer_lossless`, `multiContentPremixer_lossless`,
  `concatenationPremixer_lossless`: losslessness `P 1 = 1` for all four pre-mixers.
- `IsUncoupledPremixer`, `singleChannelPremixer_uncoupled`, `multiBandPremixer_uncoupled`,
  `multiContentPremixer_uncoupled`, `concatenationPremixer_not_uncoupled`: row-uncoupling
  classification (`\eqref{EQ:VCR:PREMIX}`).
- `concatenationPremixer_nonneg`, `concatenationPremixer_box_upper_bounds`: non-negativity and
  induced upper bounds `y ≤ [α⁻¹ 1_{N_B}; (1 - α)⁻¹ 1_{N_C}]` for `0 < α < 1`.

## Source correspondence

- `\label{EQ:VCR:CONSTR}` (`flexlim_icassp_v3.tex:526-532`)
- `\label{EQ:VCR:LOWRANK}`–`\label{EQ:VCR:PREMIX}` (`flexlim_icassp_v3.tex:537-563`)
-/

public section

namespace Papers.arxiv_2507_06769

open scoped BigOperators Matrix Kronecker

section Vectorization

/-- Column-major vectorization `vec(X) ∈ ℝ^{N_C × N_B}` of a multi-band, multi-content gain
matrix `X ∈ ℝ^{N_B × N_C}` (`\eqref{EQ:VCR:CONSTR}`). -/
def vecCol {N_B N_C : ℕ} (X : Matrix (Fin N_B) (Fin N_C) ℝ) : Fin N_C × Fin N_B → ℝ :=
  fun p ↦ X p.2 p.1

/-- Inverse matricization reshaping `x ∈ ℝ^{N_C × N_B}` back into `ℝ^{N_B × N_C}`. -/
def unvecCol {N_B N_C : ℕ} (x : Fin N_C × Fin N_B → ℝ) : Matrix (Fin N_B) (Fin N_C) ℝ :=
  Matrix.of fun j k ↦ x (k, j)

/-- Round-trip identity `unvecCol (vecCol X) = X`. -/
@[simp]
lemma unvecCol_vecCol {N_B N_C : ℕ} (X : Matrix (Fin N_B) (Fin N_C) ℝ) :
    unvecCol (vecCol X) = X := by
  ext j k
  rfl

/-- Round-trip identity `vecCol (unvecCol x) = x`. -/
@[simp]
lemma vecCol_unvecCol {N_B N_C : ℕ} (x : Fin N_C × Fin N_B → ℝ) :
    vecCol (unvecCol x) = x := by
  ext p
  rfl

/-- Reshaped mixer matrix `S_m ∈ ℝ^{F_bar × (N_C × N_B)}` for output mixer terminal `m`
(`\eqref{EQ:VCR:LOWRANK}`). -/
def mixerMatrix {F_bar N_B N_C N_M : ℕ}
    (S : Fin F_bar → Fin N_B → Fin N_C → Fin N_M → ℝ) (m : Fin N_M) :
    Matrix (Fin F_bar) (Fin N_C × Fin N_B) ℝ :=
  Matrix.of fun i p ↦ S i p.2 p.1 m

/-- Multi-band, multi-content, multi-mixer sample and gain box constraint predicate
(`\eqref{EQ:VCR:CONSTR}`). -/
def tensorMultibandFeasible {F_bar N_B N_C N_M : ℕ}
    (S : Fin F_bar → Fin N_B → Fin N_C → Fin N_M → ℝ) (τ : Fin N_M → ℝ)
    (X : Matrix (Fin N_B) (Fin N_C) ℝ) : Prop :=
  (∀ (i : Fin F_bar) (m : Fin N_M),
    -τ m ≤ ∑ j : Fin N_B, ∑ k : Fin N_C, S i j k m * X j k ∧
      ∑ j : Fin N_B, ∑ k : Fin N_C, S i j k m * X j k ≤ τ m) ∧
  (∀ (j : Fin N_B) (k : Fin N_C), 0 ≤ X j k ∧ X j k ≤ 1)

/-- Equivalence between the 4-tensor constraints `\eqref{EQ:VCR:CONSTR}` and the vectorized
mixer constraints across output terminals `m`. -/
theorem tensorMultibandFeasible_iff_vectorized {F_bar N_B N_C N_M : ℕ}
    (S : Fin F_bar → Fin N_B → Fin N_C → Fin N_M → ℝ) (τ : Fin N_M → ℝ)
    (X : Matrix (Fin N_B) (Fin N_C) ℝ) :
    tensorMultibandFeasible S τ X ↔
      (∀ (m : Fin N_M) (i : Fin F_bar),
        -τ m ≤ (mixerMatrix S m *ᵥ vecCol X) i ∧ (mixerMatrix S m *ᵥ vecCol X) i ≤ τ m) ∧
      (∀ p : Fin N_C × Fin N_B, 0 ≤ vecCol X p ∧ vecCol X p ≤ 1) := by
  have hsum : ∀ (m : Fin N_M) (i : Fin F_bar),
      (mixerMatrix S m *ᵥ vecCol X) i =
        ∑ j : Fin N_B, ∑ k : Fin N_C, S i j k m * X j k := by
    intro m i
    simp only [Matrix.mulVec, dotProduct, mixerMatrix, Matrix.of_apply, vecCol]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only [tensorMultibandFeasible]
  simp_rw [hsum]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun m i ↦ h1 i m, fun p ↦ h2 p.2 p.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i m ↦ h1 m i, fun j k ↦ h2 (k, j)⟩

end Vectorization

section PremixerReduction

/-- Substituting `x = P *ᵥ y` into the quadratic objective `qpObjective Q c d` yields
`qpObjective (Pᵀ * Q * P) (Pᵀ *ᵥ c) d y` (`\eqref{EQ:VCR:LOWRANK}`). -/
theorem premixedQpObjective_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (c : ι → ℝ) (d : ℝ) (P : Matrix ι κ ℝ) (y : κ → ℝ) :
    (1 / 2 : ℝ) * ((P *ᵥ y) ⬝ᵥ (Q *ᵥ (P *ᵥ y))) + (c ⬝ᵥ (P *ᵥ y)) + d =
      (1 / 2 : ℝ) * (y ⬝ᵥ ((Pᵀ * Q * P) *ᵥ y)) + ((Pᵀ *ᵥ c) ⬝ᵥ y) + d := by
  have hquad : (P *ᵥ y) ⬝ᵥ (Q *ᵥ (P *ᵥ y)) = y ⬝ᵥ ((Pᵀ * Q * P) *ᵥ y) := by
    calc
      (P *ᵥ y) ⬝ᵥ (Q *ᵥ (P *ᵥ y))
        = ((P *ᵥ y) ᵥ* Q) ⬝ᵥ (P *ᵥ y) := by rw [Matrix.dotProduct_mulVec]
      _ = ((y ᵥ* Pᵀ) ᵥ* Q) ⬝ᵥ (P *ᵥ y) := by rw [Matrix.vecMul_transpose]
      _ = (((y ᵥ* Pᵀ) ᵥ* Q) ᵥ* P) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
      _ = (y ᵥ* (Pᵀ * Q * P)) ⬝ᵥ y := by simp only [Matrix.vecMul_vecMul]
      _ = y ⬝ᵥ ((Pᵀ * Q * P) *ᵥ y) := by rw [← Matrix.dotProduct_mulVec]
  have hlin : c ⬝ᵥ (P *ᵥ y) = (Pᵀ *ᵥ c) ⬝ᵥ y := by
    calc
      c ⬝ᵥ (P *ᵥ y) = (c ᵥ* P) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
      _ = (Pᵀ *ᵥ c) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
  rw [hquad, hlin]

/-- Congruence `Pᵀ * Q * P` preserves positive semi-definiteness (`\eqref{EQ:VCR:LOWRANK}`). -/
theorem premixed_posSemidef {ι κ : Type*} [Fintype ι] [Finite κ] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (P : Matrix ι κ ℝ) :
    (Pᵀ * Q * P).PosSemidef := by
  simpa using hQ.conjTranspose_mul_mul_same P

/-- Any vector `y` feasible for the pre-mixed constraints lifts to a feasible vector `x = P *ᵥ y`
for the full constraints (`\eqref{EQ:VCR:LOWRANK}`). -/
theorem premixed_feasible_lifts {F_bar N_B N_C N_M N_P : ℕ}
    {S : Fin F_bar → Fin N_B → Fin N_C → Fin N_M → ℝ} {τ : Fin N_M → ℝ}
    {u : Fin N_C × Fin N_B → ℝ} (P : Matrix (Fin N_C × Fin N_B) (Fin N_P) ℝ)
    {y : Fin N_P → ℝ}
    (hy_mix : ∀ (m : Fin N_M) (i : Fin F_bar),
      -τ m ≤ ((mixerMatrix S m * P) *ᵥ y) i ∧ ((mixerMatrix S m * P) *ᵥ y) i ≤ τ m)
    (hy_box : ∀ p : Fin N_C × Fin N_B, 0 ≤ (P *ᵥ y) p ∧ (P *ᵥ y) p ≤ u p) :
    (∀ (m : Fin N_M) (i : Fin F_bar),
      -τ m ≤ (mixerMatrix S m *ᵥ (P *ᵥ y)) i ∧ (mixerMatrix S m *ᵥ (P *ᵥ y)) i ≤ τ m) ∧
    (∀ p : Fin N_C × Fin N_B, 0 ≤ (P *ᵥ y) p ∧ (P *ᵥ y) p ≤ u p) := by
  refine ⟨fun m i ↦ ?_, hy_box⟩
  simpa only [Matrix.mulVec_mulVec] using hy_mix m i

/-- Single-channel pre-mixer `1_N ∈ ℝ^{(N_C × N_B) × 1}` (`\eqref{EQ:VCR:PREMIX}`). -/
def singleChannelPremixer (N_B N_C : ℕ) : Matrix (Fin N_C × Fin N_B) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Multi-band pre-mixer `I_{N_C} ⊗ 1_{N_B} ∈ ℝ^{(N_C × N_B) × N_C}` (`\eqref{EQ:VCR:PREMIX}`). -/
def multiBandPremixer (N_B N_C : ℕ) : Matrix (Fin N_C × Fin N_B) (Fin N_C) ℝ :=
  Matrix.of fun p k ↦
    ((1 : Matrix (Fin N_C) (Fin N_C) ℝ) ⊗ₖ (Matrix.of fun (_ : Fin N_B) (_ : Fin 1) ↦ (1 : ℝ)))
      p (k, 0)

/-- Multi-content pre-mixer `1_{N_C} ⊗ I_{N_B} ∈ ℝ^{(N_C × N_B) × N_B}`
(`\eqref{EQ:VCR:PREMIX}`). -/
def multiContentPremixer (N_B N_C : ℕ) : Matrix (Fin N_C × Fin N_B) (Fin N_B) ℝ :=
  Matrix.of fun p j ↦
    ((Matrix.of fun (_ : Fin N_C) (_ : Fin 1) ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix (Fin N_B) (Fin N_B) ℝ))
      p (0, j)

/-- Concatenation pre-mixer `[α (1_{N_C} ⊗ I_{N_B}), (1 - α) (I_{N_C} ⊗ 1_{N_B})]`
(`\eqref{EQ:VCR:PREMIX}`). -/
def concatenationPremixer (N_B N_C : ℕ) (α : ℝ) :
    Matrix (Fin N_C × Fin N_B) (Fin N_B ⊕ Fin N_C) ℝ :=
  Matrix.of fun p col ↦
    match col with
    | Sum.inl j => α * multiContentPremixer N_B N_C p j
    | Sum.inr k => (1 - α) * multiBandPremixer N_B N_C p k

/-- Losslessness `P 1 = 1` of the single-channel pre-mixer (`\eqref{EQ:VCR:PREMIX}`). -/
theorem singleChannelPremixer_lossless (N_B N_C : ℕ) :
    singleChannelPremixer N_B N_C *ᵥ 1 = 1 := by
  ext p
  simp [singleChannelPremixer, Matrix.mulVec, dotProduct]

/-- Losslessness `P 1 = 1` of the multi-band pre-mixer (`\eqref{EQ:VCR:PREMIX}`). -/
theorem multiBandPremixer_lossless (N_B N_C : ℕ) :
    multiBandPremixer N_B N_C *ᵥ 1 = 1 := by
  ext ⟨k0, j0⟩
  simp [multiBandPremixer, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Losslessness `P 1 = 1` of the multi-content pre-mixer (`\eqref{EQ:VCR:PREMIX}`). -/
theorem multiContentPremixer_lossless (N_B N_C : ℕ) :
    multiContentPremixer N_B N_C *ᵥ 1 = 1 := by
  ext ⟨k0, j0⟩
  simp [multiContentPremixer, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

/-- Losslessness `P 1 = 1` of the concatenation pre-mixer (`\eqref{EQ:VCR:PREMIX}`). -/
theorem concatenationPremixer_lossless (N_B N_C : ℕ) (α : ℝ) :
    concatenationPremixer N_B N_C α *ᵥ 1 = 1 := by
  ext p
  have h1 := congrFun (multiContentPremixer_lossless N_B N_C) p
  have h2 := congrFun (multiBandPremixer_lossless N_B N_C) p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, concatenationPremixer,
    Matrix.of_apply, Pi.one_apply, mul_one, ← Finset.mul_sum] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- A pre-mixer matrix `P` uncouples variables if every row contains at most one nonzero entry
(`\eqref{EQ:VCR:PREMIX}`). -/
def IsUncoupledPremixer {ι κ : Type*} (P : Matrix ι κ ℝ) : Prop :=
  ∀ i : ι, ∀ j₁ j₂ : κ, P i j₁ ≠ 0 → P i j₂ ≠ 0 → j₁ = j₂

/-- The single-channel pre-mixer uncouples variables (`\eqref{EQ:VCR:PREMIX}`). -/
theorem singleChannelPremixer_uncoupled (N_B N_C : ℕ) :
    IsUncoupledPremixer (singleChannelPremixer N_B N_C) := by
  intro _ j₁ j₂ _ _
  exact Subsingleton.elim j₁ j₂

/-- The multi-band pre-mixer uncouples variables (`\eqref{EQ:VCR:PREMIX}`). -/
theorem multiBandPremixer_uncoupled (N_B N_C : ℕ) :
    IsUncoupledPremixer (multiBandPremixer N_B N_C) := by
  intro ⟨k0, j0⟩ k₁ k₂ hk₁ hk₂
  simp only [multiBandPremixer, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_one, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hk₁ hk₂
  exact hk₁.symm.trans hk₂

/-- The multi-content pre-mixer uncouples variables (`\eqref{EQ:VCR:PREMIX}`). -/
theorem multiContentPremixer_uncoupled (N_B N_C : ℕ) :
    IsUncoupledPremixer (multiContentPremixer N_B N_C) := by
  intro ⟨k0, j0⟩ j₁ j₂ hj₁ hj₂
  simp only [multiContentPremixer, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    one_mul, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hj₁ hj₂
  exact hj₁.symm.trans hj₂

/-- For `N_B ≥ 1`, `N_C ≥ 1`, and `0 < α < 1`, the concatenation pre-mixer couples variables
(`\eqref{EQ:VCR:PREMIX}`). -/
theorem concatenationPremixer_not_uncoupled {N_B N_C : ℕ} (hB : 0 < N_B) (hC : 0 < N_C)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ IsUncoupledPremixer (concatenationPremixer N_B N_C α) := by
  intro hunc
  let p : Fin N_C × Fin N_B := (⟨0, hC⟩, ⟨0, hB⟩)
  let j₀ : Fin N_B := ⟨0, hB⟩
  let k₀ : Fin N_C := ⟨0, hC⟩
  have h1 : concatenationPremixer N_B N_C α p (Sum.inl j₀) ≠ 0 := by
    simp [concatenationPremixer, multiContentPremixer, Matrix.kroneckerMap_apply, p, j₀,
      ne_of_gt hα0]
  have h2 : concatenationPremixer N_B N_C α p (Sum.inr k₀) ≠ 0 := by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
    simp [concatenationPremixer, multiBandPremixer, Matrix.kroneckerMap_apply, p, k₀, h1α]
  have heq := hunc p (Sum.inl j₀) (Sum.inr k₀) h1 h2
  cases heq

/-- For `0 ≤ α ≤ 1`, every entry of `concatenationPremixer N_B N_C α` is non-negative. -/
theorem concatenationPremixer_nonneg (N_B N_C : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p : Fin N_C × Fin N_B) (col : Fin N_B ⊕ Fin N_C) :
    0 ≤ concatenationPremixer N_B N_C α p col := by
  cases col with
  | inl j =>
    dsimp only [concatenationPremixer, multiContentPremixer, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> linarith
  | inr k =>
    dsimp only [concatenationPremixer, multiBandPremixer, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> linarith

/-- When `N_B ≥ 1`, `N_C ≥ 1`, `0 < α < 1`, `y ≥ 0`, and `P_cat *ᵥ y ≤ 1`, the reduced gain
variables satisfy `y ≤ [α⁻¹ 1_{N_B}; (1 - α)⁻¹ 1_{N_C}]` (`\eqref{EQ:VCR:PREMIX}`). -/
theorem concatenationPremixer_box_upper_bounds {N_B N_C : ℕ} (hB : 0 < N_B) (hC : 0 < N_C)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {y : Fin N_B ⊕ Fin N_C → ℝ}
    (hy_nonneg : ∀ col, 0 ≤ y col) (hy_upper : ∀ p, (concatenationPremixer N_B N_C α *ᵥ y) p ≤ 1) :
    (∀ j : Fin N_B, y (Sum.inl j) ≤ α⁻¹) ∧
    (∀ k : Fin N_C, y (Sum.inr k) ≤ (1 - α)⁻¹) := by
  have heval : ∀ (k : Fin N_C) (j : Fin N_B),
      (concatenationPremixer N_B N_C α *ᵥ y) (k, j) =
        α * y (Sum.inl j) + (1 - α) * y (Sum.inr k) := by
    intro k j
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, concatenationPremixer,
      multiContentPremixer, multiBandPremixer, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · have hrow := hy_upper (⟨0, hC⟩, j)
    rw [heval] at hrow
    have h2 : 0 ≤ (1 - α) * y (Sum.inr ⟨0, hC⟩) :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hα1)) (hy_nonneg _)
    have h1 : α * y (Sum.inl j) ≤ 1 := by linarith
    calc
      y (Sum.inl j) = (α * y (Sum.inl j)) / α := by field_simp [ne_of_gt hα0]
      _ ≤ 1 / α := div_le_div_of_nonneg_right h1 (le_of_lt hα0)
      _ = α⁻¹ := one_div α
  · have hrow := hy_upper (k, ⟨0, hB⟩)
    rw [heval] at hrow
    have h1 : 0 ≤ α * y (Sum.inl ⟨0, hB⟩) := mul_nonneg (le_of_lt hα0) (hy_nonneg _)
    have h2 : (1 - α) * y (Sum.inr k) ≤ 1 := by linarith
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    calc
      y (Sum.inr k) = ((1 - α) * y (Sum.inr k)) / (1 - α) := by field_simp [ne_of_gt h1α]
      _ ≤ 1 / (1 - α) := div_le_div_of_nonneg_right h2 (le_of_lt h1α)
      _ = (1 - α)⁻¹ := one_div (1 - α)

end PremixerReduction

end Papers.arxiv_2507_06769

end
