/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17798.SingleCell

import PaperLib.LinearAlgebra.Matrix.SymmetricBlock

/-!
# Sigmoidally Coupled 4D Caputo-Type Denatured Morris–Lecar Dimer

Formalizes the analytical theory of the second half of Section 5 of `arXiv:2502.17798`
(`\eqref{eq:dML_4D_chemical}`, `\eqref{eq:eqPoints4DChem}`, `\eqref{eq:traceDet4DChemical}`,
`\eqref{eq:betaStar4DChem}`):

1. **Block spectral traces and determinants** (`\eqref{eq:traceDet4DChemical}`):
   `tau4DSigmoid`, `delta4DSigmoid`, and exact `trace`/`det` identities for the reduced `2 × 2`
   blocks `dml4DSigmoidReducedBlock p σ lam q vs x (±1)`.
2. **Symmetric-block Matignon reduction**: via `Matrix.isMatignonStable_reindex_fromBlocks_symm_iff`
   and `Matrix.isMatignonSaddle_reindex_fromBlocks_symm_iff`, stability and saddle classification
   of `dml4DSigmoidJacobian` factor into `s = 1` (`J₂ + Σ`) and `s = -1` (`J₂ - Σ`).
3. **Repaired sigmoidal stability, saddle, fold, order-independent, `β*` Hopf, and
   linearization theorems**:
   - Repaired sigmoidal `iff` (`main.tex:678-682`), restoring `-γ` on the left-hand side of `(ii)`;
   - Sigmoidal saddle condition (`main.tex:683`): `S⁺(x*) > α A exp (α x*) / γ` or
     `S⁻(x*) > α A exp (α x*) / γ`;
   - Sigmoidal saddle-node condition (`main.tex:683`): `S⁺(x*) = α A exp (α x*) / γ` or
     `S⁻(x*) = α A exp (α x*) / γ`;
   - Order-independent stability (`main.tex:685`): when `S^±(x*) < α A exp (α x*) / γ` and
     `S^±(x*) < γ`, Matignon stability holds for all `β ∈ [0, 1]` and Hurwitz stability at
     `β = 1`;
   - Repaired `β*` threshold `\eqref{eq:betaStar4DChem}` (`main.tex:684-691`), characterizing
     stability iff `β < betaStar4DSigmoid` (`betaStar4DSigmoid_iff`,
     `betaStar4DSigmoid_iff_of_lower_bound`, and `symmEq4DSigmoid_stable_iff_of_mixed_trace`),
     reducing to `betaStar2D` when `σ = 0`, and bridging to Caputo linearized trajectory decay
     (`\eqref{eq:linearization}`).

For numerical verification at `I = 0.019`, `σ ∈ {0.001, 0.0001}` (`main.tex:692-758`,
Figures 10–14), see `Papers.arxiv_2502_17798.CoupledSigmoidBenchmarks`.

## Source correspondence

* `main.tex` (`arXiv:2502.17798`, Section 5):
  - Eq. `\eqref{eq:eqPoints4DChem}`, `\eqref{eq:traceDet4DChemical}`, `\eqref{eq:betaStar4DChem}`
  - Unnumbered sigmoidal stability, saddle, fold, order-independent, and `β*` statements
    (`main.tex:678-692`).

## Formalization notes

See `Papers/arxiv_2502_17798/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2502_17798.ErrataWitnesses` for the omitted `-γ` term in condition `(ii)` of the
sigmoidal stability `iff` (`main.tex:678-682`).
-/

public section

namespace Papers.arxiv_2502_17798

open Filter Matrix Set Topology

/-! ### 1. Sigmoidal Block Traces, Determinants, and Matignon Reduction -/

section SigmoidBlockSpectra

/-- Trace `τ^s(x*) = S^s(x*) - γ` (`s = 1` for `+`, `s = -1` for `-`) of `J₂ + s • Σ`
(`\eqref{eq:traceDet4DChemical}`). -/
noncomputable def tau4DSigmoid (p : DMLParams) (σ lam q vs x s : ℝ) : ℝ :=
  sigmoidS σ lam q vs x s - p.γ

/-- Explicit defining formula for `tau4DSigmoid`. -/
theorem tau4DSigmoid_def (p : DMLParams) (σ lam q vs x s : ℝ) :
    tau4DSigmoid p σ lam q vs x s = sigmoidS σ lam q vs x s - p.γ := by rfl

/-- Determinant `δ^s(x*) = -γ S^s(x*) + α A exp (α x*)` (`s = 1` for `+`, `s = -1` for `-`) of
`J₂ + s • Σ` (`\eqref{eq:traceDet4DChemical}`). -/
noncomputable def delta4DSigmoid (p : DMLParams) (σ lam q vs x s : ℝ) : ℝ :=
  -p.γ * sigmoidS σ lam q vs x s + p.α * p.A * Real.exp (p.α * x)

/-- Explicit defining formula for `delta4DSigmoid`. -/
theorem delta4DSigmoid_def (p : DMLParams) (σ lam q vs x s : ℝ) :
    delta4DSigmoid p σ lam q vs x s =
      -p.γ * sigmoidS σ lam q vs x s + p.α * p.A * Real.exp (p.α * x) := by rfl

@[simp]
theorem trace_dml4DSigmoidReducedBlock (p : DMLParams) (σ lam q vs x s : ℝ) :
    (dml4DSigmoidReducedBlock p σ lam q vs x s).trace = tau4DSigmoid p σ lam q vs x s := by
  simp [dml4DSigmoidReducedBlock_def, tau4DSigmoid, Matrix.trace_fin_two, sub_eq_add_neg]

@[simp]
theorem det_dml4DSigmoidReducedBlock (p : DMLParams) (σ lam q vs x s : ℝ) :
    (dml4DSigmoidReducedBlock p σ lam q vs x s).det = delta4DSigmoid p σ lam q vs x s := by
  simp [dml4DSigmoidReducedBlock_def, delta4DSigmoid, Matrix.det_fin_two]
  ring

@[simp]
theorem sigmoidS_zero (x s : ℝ) (lam q vs : ℝ) :
    sigmoidS 0 lam q vs x s = x * (2 - 3 * x) := by
  simp [sigmoidS_def]

@[simp]
theorem tau4DSigmoid_zero (p : DMLParams) (lam q vs x s : ℝ) :
    tau4DSigmoid p 0 lam q vs x s = tau2D p x := by
  simp [tau4DSigmoid, tau2D_def]

@[simp]
theorem delta4DSigmoid_zero (p : DMLParams) (lam q vs x s : ℝ) :
    delta4DSigmoid p 0 lam q vs x s = delta2D p x := by
  simp [delta4DSigmoid, delta2D_def]

/-- Positivity criterion `δ^s(x*) > 0 ↔ S^s(x*) < α A exp (α x*) / γ` for `γ > 0`. -/
theorem delta4DSigmoid_pos_iff {p : DMLParams} (hγ : 0 < p.γ) (σ lam q vs x s : ℝ) :
    0 < delta4DSigmoid p σ lam q vs x s ↔
      sigmoidS σ lam q vs x s < p.α * p.A * Real.exp (p.α * x) / p.γ := by
  rw [delta4DSigmoid, lt_div_iff₀ hγ]
  constructor <;> intro h <;> linarith

/-- Negativity criterion `δ^s(x*) < 0 ↔ α A exp (α x*) / γ < S^s(x*)` for `γ > 0`. -/
theorem delta4DSigmoid_neg_iff {p : DMLParams} (hγ : 0 < p.γ) (σ lam q vs x s : ℝ) :
    delta4DSigmoid p σ lam q vs x s < 0 ↔
      p.α * p.A * Real.exp (p.α * x) / p.γ < sigmoidS σ lam q vs x s := by
  rw [delta4DSigmoid, div_lt_iff₀ hγ]
  constructor <;> intro h <;> linarith

/-- Vanishing criterion `δ^s(x*) = 0 ↔ S^s(x*) = α A exp (α x*) / γ` for `γ ≠ 0`. -/
theorem delta4DSigmoid_eq_zero_iff {p : DMLParams} (hγ : p.γ ≠ 0) (σ lam q vs x s : ℝ) :
    delta4DSigmoid p σ lam q vs x s = 0 ↔
      sigmoidS σ lam q vs x s = p.α * p.A * Real.exp (p.α * x) / p.γ := by
  rw [delta4DSigmoid, eq_div_iff hγ]
  constructor <;> intro h <;> linarith

/-- Matignon stability equivalence for the `4 × 4` sigmoidal dimer Jacobian
`dml4DSigmoidJacobian`: it is Matignon-stable iff both reduced `2 × 2` blocks (`s = 1` and
`s = -1`) are Matignon-stable. -/
theorem isMatignonStable_dml4DSigmoidJacobian_iff (p : DMLParams) (σ lam q vs x β : ℝ) :
    (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β ↔
      (dml4DSigmoidReducedBlock p σ lam q vs x 1).IsMatignonStable β ∧
      (dml4DSigmoidReducedBlock p σ lam q vs x (-1)).IsMatignonStable β := by
  rw [dml4DSigmoidJacobian_def, Matrix.isMatignonStable_reindex_fromBlocks_symm_iff,
    dml4DSigmoidBlockDiag_add_coup, dml4DSigmoidBlockDiag_sub_coup]

/-- Matignon saddle equivalence for `dml4DSigmoidJacobian`. -/
theorem isMatignonSaddle_dml4DSigmoidJacobian_iff (p : DMLParams) (σ lam q vs x β : ℝ) :
    (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonSaddle β ↔
      (dml4DSigmoidReducedBlock p σ lam q vs x 1).IsMatignonSaddle β ∨
      (dml4DSigmoidReducedBlock p σ lam q vs x (-1)).IsMatignonSaddle β := by
  rw [dml4DSigmoidJacobian_def, Matrix.isMatignonSaddle_reindex_fromBlocks_symm_iff,
    dml4DSigmoidBlockDiag_add_coup, dml4DSigmoidBlockDiag_sub_coup]

end SigmoidBlockSpectra

/-! ### 2. Sigmoidal Stability, Saddles, Folds, and Critical Order `β*` -/

section SigmoidTheorems

/-- **Repaired sigmoidal stability `iff` (`main.tex:678-682`)**: for `0 < γ` and `β ∈ [0, 1]`,
`dml4DSigmoidJacobian` is Matignon-stable of order `β` if and only if for both signs `s ∈ {1, -1}`,
1. `sigmoidS σ lam q vs x s < α A exp (α x) / γ`, and
2. `sigmoidS σ lam q vs x s - γ < 2 √(α A exp (α x) - γ S^s(x)) cos (β π / 2)`
   (repairing the omitted `-γ` on the left-hand side of printed condition (ii)). -/
theorem symmEq4DSigmoid_stable_iff_repaired {p : DMLParams} (hγ : 0 < p.γ)
    (σ lam q vs x : ℝ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β ↔
      (sigmoidS σ lam q vs x 1 < p.α * p.A * Real.exp (p.α * x) / p.γ ∧
        sigmoidS σ lam q vs x (-1) < p.α * p.A * Real.exp (p.α * x) / p.γ) ∧
      (sigmoidS σ lam q vs x 1 - p.γ <
          2 * Real.sqrt (p.α * p.A * Real.exp (p.α * x) - p.γ * sigmoidS σ lam q vs x 1) *
            Real.cos (β * Real.pi / 2) ∧
        sigmoidS σ lam q vs x (-1) - p.γ <
          2 * Real.sqrt (p.α * p.A * Real.exp (p.α * x) - p.γ * sigmoidS σ lam q vs x (-1)) *
            Real.cos (β * Real.pi / 2)) := by
  rw [isMatignonStable_dml4DSigmoidJacobian_iff,
    Matrix.isMatignonStable_fin_two_iff _ hβ,
    Matrix.isMatignonStable_fin_two_iff _ hβ,
    trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock,
    trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock,
    delta4DSigmoid_pos_iff hγ, delta4DSigmoid_pos_iff hγ]
  have ht1 : tau4DSigmoid p σ lam q vs x 1 = sigmoidS σ lam q vs x 1 - p.γ := rfl
  have ht2 : tau4DSigmoid p σ lam q vs x (-1) = sigmoidS σ lam q vs x (-1) - p.γ := rfl
  have hr1 : delta4DSigmoid p σ lam q vs x 1 =
      p.α * p.A * Real.exp (p.α * x) - p.γ * sigmoidS σ lam q vs x 1 := by
    rw [delta4DSigmoid]; ring
  have hr2 : delta4DSigmoid p σ lam q vs x (-1) =
      p.α * p.A * Real.exp (p.α * x) - p.γ * sigmoidS σ lam q vs x (-1) := by
    rw [delta4DSigmoid]; ring
  rw [ht1, ht2, hr1, hr2]
  tauto

/-- **Sigmoidal saddle condition (`main.tex:683`)**: if `0 < γ`, `0 < β`, and either
`S⁺(x*) > α A exp (α x*) / γ` or `S⁻(x*) > α A exp (α x*) / γ`, then `dml4DSigmoidJacobian` is
a Matignon saddle (and fails Matignon stability). -/
theorem symmEq4DSigmoid_saddle {p : DMLParams} (hγ : 0 < p.γ) (σ lam q vs x : ℝ)
    {β : ℝ} (hβ : 0 < β)
    (hsad : p.α * p.A * Real.exp (p.α * x) / p.γ < sigmoidS σ lam q vs x 1 ∨
      p.α * p.A * Real.exp (p.α * x) / p.γ < sigmoidS σ lam q vs x (-1)) :
    (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonSaddle β ∧
      ¬ (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β := by
  have hsad' : (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonSaddle β := by
    rw [isMatignonSaddle_dml4DSigmoidJacobian_iff]
    rcases hsad with h | h
    · left
      exact Matrix.isMatignonSaddle_fin_two_of_det_neg
        (by simpa [det_dml4DSigmoidReducedBlock] using
          (delta4DSigmoid_neg_iff hγ _ _ _ _ _ _).mpr h)
        hβ
    · right
      exact Matrix.isMatignonSaddle_fin_two_of_det_neg
        (by simpa [det_dml4DSigmoidReducedBlock] using
          (delta4DSigmoid_neg_iff hγ _ _ _ _ _ _).mpr h)
        hβ
  exact ⟨hsad', hsad'.not_isMatignonStable⟩

/-- **Sigmoidal fold / zero-determinant condition (`main.tex:683`)**: if
`S⁺(x*) = α A exp (α x*) / γ` or `S⁻(x*) = α A exp (α x*) / γ` (with `γ ≠ 0`), then
`(dml4DSigmoidJacobian).det = 0` and Matignon stability fails for every `β ≥ 0`. -/
theorem symmEq4DSigmoid_fold_condition {p : DMLParams} (hγ : p.γ ≠ 0) (σ lam q vs x : ℝ)
    (hfold : sigmoidS σ lam q vs x 1 = p.α * p.A * Real.exp (p.α * x) / p.γ ∨
      sigmoidS σ lam q vs x (-1) = p.α * p.A * Real.exp (p.α * x) / p.γ) :
    (dml4DSigmoidJacobian p σ lam q vs x).det = 0 ∧
      ∀ β ≥ 0, ¬ (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β := by
  have hdet : (dml4DSigmoidJacobian p σ lam q vs x).det = 0 := by
    rw [dml4DSigmoidJacobian_def, Matrix.det_reindex_fromBlocks_symm,
      dml4DSigmoidBlockDiag_add_coup, dml4DSigmoidBlockDiag_sub_coup,
      det_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]
    rcases hfold with h | h
    · rw [(delta4DSigmoid_eq_zero_iff hγ _ _ _ _ _ _).mpr h, zero_mul]
    · rw [(delta4DSigmoid_eq_zero_iff hγ _ _ _ _ _ _).mpr h, mul_zero]
  exact ⟨hdet, fun β hβ ↦ Matrix.not_isMatignonStable_of_det_eq_zero hβ hdet⟩

/-- **Order-independent sigmoidal stability (`main.tex:684-685`)**: when `γ > 0`,
`S^±(x*) < α A exp (α x*) / γ`, and `S^±(x*) < γ`, `dml4DSigmoidJacobian` is Matignon-stable
for every `β ∈ (0, 1]`. -/
theorem symmEq4DSigmoid_stable_all_orders {p : DMLParams} (hγ : 0 < p.γ) (σ lam q vs x : ℝ)
    (h1p : sigmoidS σ lam q vs x 1 < p.α * p.A * Real.exp (p.α * x) / p.γ)
    (h1m : sigmoidS σ lam q vs x (-1) < p.α * p.A * Real.exp (p.α * x) / p.γ)
    (h2p : sigmoidS σ lam q vs x 1 < p.γ)
    (h2m : sigmoidS σ lam q vs x (-1) < p.γ) :
    ∀ β ∈ Set.Icc (0 : ℝ) 1, (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β := by
  have hδp : 0 < delta4DSigmoid p σ lam q vs x 1 := (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mpr h1p
  have hδm : 0 < delta4DSigmoid p σ lam q vs x (-1) :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mpr h1m
  have hτp : tau4DSigmoid p σ lam q vs x 1 < 0 := sub_lt_zero.mpr h2p
  have hτm : tau4DSigmoid p σ lam q vs x (-1) < 0 := sub_lt_zero.mpr h2m
  intro β hβ
  rw [isMatignonStable_dml4DSigmoidJacobian_iff]
  exact ⟨Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos
      (by simpa [det_dml4DSigmoidReducedBlock] using hδp)
      (by simpa [trace_dml4DSigmoidReducedBlock] using hτp) hβ,
    Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos
      (by simpa [det_dml4DSigmoidReducedBlock] using hδm)
      (by simpa [trace_dml4DSigmoidReducedBlock] using hτm) hβ⟩

/-- Companion to `symmEq4DSigmoid_stable_all_orders` recording classical integer-order
Hurwitz stability (`Matrix.IsHurwitzStable`) of `dml4DSigmoidJacobian` alongside all-order
Matignon stability. -/
theorem symmEq4DSigmoid_stable_all_orders_hurwitz {p : DMLParams} (hγ : 0 < p.γ)
    (σ lam q vs x : ℝ)
    (h1p : sigmoidS σ lam q vs x 1 < p.α * p.A * Real.exp (p.α * x) / p.γ)
    (h1m : sigmoidS σ lam q vs x (-1) < p.α * p.A * Real.exp (p.α * x) / p.γ)
    (h2p : sigmoidS σ lam q vs x 1 < p.γ)
    (h2m : sigmoidS σ lam q vs x (-1) < p.γ) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1, (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β) ∧
      (dml4DSigmoidJacobian p σ lam q vs x).IsHurwitzStable := by
  have h := symmEq4DSigmoid_stable_all_orders hγ σ lam q vs x h1p h1m h2p h2m
  exact ⟨h, (Matrix.isMatignonStable_one_iff_isHurwitzStable _).mp (h 1 ⟨zero_le_one, le_rfl⟩)⟩

/-- Critical fractional order `β*` for the 4D sigmoidally coupled dimer
(`\eqref{eq:betaStar4DChem}`). -/
noncomputable def betaStar4DSigmoid (p : DMLParams) (σ lam q vs x : ℝ) : ℝ :=
  min (matignonCriticalOrder (tau4DSigmoid p σ lam q vs x (-1))
        (delta4DSigmoid p σ lam q vs x (-1)))
    (matignonCriticalOrder (tau4DSigmoid p σ lam q vs x 1)
        (delta4DSigmoid p σ lam q vs x 1))

/-- Explicit defining formula for `betaStar4DSigmoid`. -/
theorem betaStar4DSigmoid_def (p : DMLParams) (σ lam q vs x : ℝ) :
    betaStar4DSigmoid p σ lam q vs x =
      min (matignonCriticalOrder (tau4DSigmoid p σ lam q vs x (-1))
            (delta4DSigmoid p σ lam q vs x (-1)))
        (matignonCriticalOrder (tau4DSigmoid p σ lam q vs x 1)
            (delta4DSigmoid p σ lam q vs x 1)) := by rfl

/-- Explicit algebraic formula `\eqref{eq:betaStar4DChem}` for `betaStar4DSigmoid`. -/
theorem betaStar4DSigmoid_eq (p : DMLParams) (σ lam q vs x : ℝ) :
    betaStar4DSigmoid p σ lam q vs x =
      min ((2 / Real.pi) * Real.arccos
          (min 1 ((sigmoidS σ lam q vs x (-1) - p.γ) /
            (2 * Real.sqrt (-p.γ * sigmoidS σ lam q vs x (-1) +
              p.α * p.A * Real.exp (p.α * x))))))
        ((2 / Real.pi) * Real.arccos
          (min 1 ((sigmoidS σ lam q vs x 1 - p.γ) /
            (2 * Real.sqrt (-p.γ * sigmoidS σ lam q vs x 1 +
              p.α * p.A * Real.exp (p.α * x)))))) := by
  rfl

private lemma isMatignonStable_fin_two_iff_lt_criticalOrder_of_lower
    (M : Matrix (Fin 2) (Fin 2) ℝ) {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hdet : 0 < M.det) (hlo : -2 * Real.sqrt M.det ≤ M.trace) :
    M.IsMatignonStable β ↔ β < matignonCriticalOrder M.trace M.det := by
  rw [Matrix.isMatignonStable_fin_two_iff M ⟨hβ.1.le, hβ.2⟩, and_iff_right hdet,
    matignonCriticalOrder_def]
  have hsqrt_pos : 0 < Real.sqrt M.det := Real.sqrt_pos.mpr hdet
  have hbp_pos : 0 < β * Real.pi / 2 := div_pos (mul_pos hβ.1 Real.pi_pos) zero_lt_two
  have hangle_mem : β * Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨hbp_pos.le, by nlinarith [hβ.2, Real.pi_pos]⟩
  set r : ℝ := M.trace / (2 * Real.sqrt M.det)
  have hlt_cos_iff : M.trace < 2 * Real.sqrt M.det * Real.cos (β * Real.pi / 2) ↔
      r < Real.cos (β * Real.pi / 2) := by
    dsimp [r]
    rw [div_lt_iff₀ (mul_pos zero_lt_two hsqrt_pos)]
    constructor <;> intro h <;> linarith
  rw [hlt_cos_iff]
  by_cases hr_ge : 1 ≤ r
  · have hmin : min 1 r = 1 := min_eq_left hr_ge
    rw [hmin, Real.arccos_one, mul_zero]
    constructor
    · intro hlt
      exfalso
      have hle : Real.cos (β * Real.pi / 2) ≤ 1 := Real.cos_le_one _
      linarith
    · intro hlt
      exfalso
      linarith [hβ.1]
  · have hr_lt1 : r < 1 := not_le.mp hr_ge
    have hmin : min 1 r = r := min_eq_right hr_lt1.le
    rw [hmin]
    have hr_ge_neg1 : -1 ≤ r := by
      dsimp [r]
      rw [le_div_iff₀ (mul_pos zero_lt_two hsqrt_pos)]
      linarith
    have harc_mem : Real.arccos r ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hcos_arc : Real.cos (Real.arccos r) = r := Real.cos_arccos hr_ge_neg1 hr_lt1.le
    constructor
    · intro hr_lt_cos
      have hcos_lt : Real.cos (Real.arccos r) < Real.cos (β * Real.pi / 2) := by
        rwa [hcos_arc]
      have hangle_lt : β * Real.pi / 2 < Real.arccos r := by
        by_contra hle
        have hle' := not_lt.mp hle
        linarith [Real.antitoneOn_cos harc_mem hangle_mem hle']
      calc β = (2 / Real.pi) * (β * Real.pi / 2) := by field_simp [Real.pi_ne_zero]
        _ < (2 / Real.pi) * Real.arccos r := by gcongr
    · intro hβ_lt
      have hangle_lt : β * Real.pi / 2 < Real.arccos r := by
        calc β * Real.pi / 2 < (2 / Real.pi * Real.arccos r) * Real.pi / 2 := by gcongr
          _ = Real.arccos r := by field_simp [Real.pi_ne_zero]
      have hcos_lt := Real.strictAntiOn_cos hangle_mem harc_mem hangle_lt
      rwa [hcos_arc] at hcos_lt

/-- **Sigmoidal `β*` threshold theorem (`main.tex:684-691`, Case (ii),
`\eqref{eq:betaStar4DChem}`)**: whenever `0 < γ`, `S^±(x*) < α A exp (α x*) / γ`
(`delta4DSigmoid > 0` for both signs), and `γ ≤ S^±(x*)` (`0 ≤ tau4DSigmoid` for both signs,
keeping both `arccos` arguments in `[0, 1]`), we have `betaStar4DSigmoid p σ lam q vs x* ≤ 1` and
`dml4DSigmoidJacobian` is Matignon-stable at `β ∈ (0, 1]` if and only if
`β < betaStar4DSigmoid p σ lam q vs x*`. -/
theorem betaStar4DSigmoid_iff {p : DMLParams} (hγ : 0 < p.γ) (σ lam q vs x : ℝ)
    (h1p : sigmoidS σ lam q vs x 1 < p.α * p.A * Real.exp (p.α * x) / p.γ)
    (h1m : sigmoidS σ lam q vs x (-1) < p.α * p.A * Real.exp (p.α * x) / p.γ)
    (h2p : p.γ ≤ sigmoidS σ lam q vs x 1)
    (h2m : p.γ ≤ sigmoidS σ lam q vs x (-1)) :
    betaStar4DSigmoid p σ lam q vs x ≤ 1 ∧
      ∀ β ∈ Set.Ioc (0 : ℝ) 1,
        (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β ↔
          β < betaStar4DSigmoid p σ lam q vs x := by
  have hδp : 0 < delta4DSigmoid p σ lam q vs x 1 :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mpr h1p
  have hδm : 0 < delta4DSigmoid p σ lam q vs x (-1) :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mpr h1m
  have hτp_nn : 0 ≤ tau4DSigmoid p σ lam q vs x 1 := sub_nonneg.mpr h2p
  have hτm_nn : 0 ≤ tau4DSigmoid p σ lam q vs x (-1) := sub_nonneg.mpr h2m
  have hble : betaStar4DSigmoid p σ lam q vs x ≤ 1 := by
    rw [betaStar4DSigmoid]
    exact min_le_of_left_le
      (Matrix.matignonCriticalOrder_le_one_of_nonneg hτm_nn (delta4DSigmoid p σ lam q vs x (-1)))
  have hlo_p : -2 * Real.sqrt (delta4DSigmoid p σ lam q vs x 1) ≤
      tau4DSigmoid p σ lam q vs x 1 := by
    linarith only [Real.sqrt_nonneg (delta4DSigmoid p σ lam q vs x 1), hτp_nn]
  have hlo_m : -2 * Real.sqrt (delta4DSigmoid p σ lam q vs x (-1)) ≤
      tau4DSigmoid p σ lam q vs x (-1) := by
    linarith only [Real.sqrt_nonneg (delta4DSigmoid p σ lam q vs x (-1)), hτm_nn]
  refine ⟨hble, fun β hβ ↦ ?_⟩
  rw [isMatignonStable_dml4DSigmoidJacobian_iff,
    isMatignonStable_fin_two_iff_lt_criticalOrder_of_lower
      (dml4DSigmoidReducedBlock p σ lam q vs x 1) hβ
      (by rw [det_dml4DSigmoidReducedBlock]; exact hδp)
      (by rw [trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]; exact hlo_p),
    isMatignonStable_fin_two_iff_lt_criticalOrder_of_lower
      (dml4DSigmoidReducedBlock p σ lam q vs x (-1)) hβ
      (by rw [det_dml4DSigmoidReducedBlock]; exact hδm)
      (by rw [trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]; exact hlo_m),
    trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock,
    trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock,
    betaStar4DSigmoid, lt_min_iff]
  exact and_comm

/-- **In-domain sigmoidal `β*` threshold theorem**: whenever `0 < γ`,
`S^±(x*) < α A exp (α x*) / γ` (`delta4DSigmoid > 0` for both signs), and the lower trace bounds
`-2 √(delta4DSigmoid ... (±1)) ≤ tau4DSigmoid ... (±1)` hold (so both `arccos` arguments in
`betaStar4DSigmoid` lie in `[-1, 1]` without clamping), `dml4DSigmoidJacobian` is Matignon-stable
at `β ∈ (0, 1]` if and only if `β < betaStar4DSigmoid p σ lam q vs x*`. -/
theorem betaStar4DSigmoid_iff_of_lower_bound {p : DMLParams} (hγ : 0 < p.γ) (σ lam q vs x : ℝ)
    (h1p : sigmoidS σ lam q vs x 1 < p.α * p.A * Real.exp (p.α * x) / p.γ)
    (h1m : sigmoidS σ lam q vs x (-1) < p.α * p.A * Real.exp (p.α * x) / p.γ)
    (hlo_p : -2 * Real.sqrt (delta4DSigmoid p σ lam q vs x 1) ≤ tau4DSigmoid p σ lam q vs x 1)
    (hlo_m : -2 * Real.sqrt (delta4DSigmoid p σ lam q vs x (-1)) ≤
      tau4DSigmoid p σ lam q vs x (-1)) :
    ∀ β ∈ Set.Ioc (0 : ℝ) 1,
      (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β ↔
        β < betaStar4DSigmoid p σ lam q vs x := by
  have hδp : 0 < delta4DSigmoid p σ lam q vs x 1 :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mpr h1p
  have hδm : 0 < delta4DSigmoid p σ lam q vs x (-1) :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mpr h1m
  intro β hβ
  rw [isMatignonStable_dml4DSigmoidJacobian_iff,
    isMatignonStable_fin_two_iff_lt_criticalOrder_of_lower
      (dml4DSigmoidReducedBlock p σ lam q vs x 1) hβ
      (by rw [det_dml4DSigmoidReducedBlock]; exact hδp)
      (by rw [trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]; exact hlo_p),
    isMatignonStable_fin_two_iff_lt_criticalOrder_of_lower
      (dml4DSigmoidReducedBlock p σ lam q vs x (-1)) hβ
      (by rw [det_dml4DSigmoidReducedBlock]; exact hδm)
      (by rw [trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]; exact hlo_m),
    trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock,
    trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock,
    betaStar4DSigmoid, lt_min_iff]
  exact and_comm

/-- **Asymmetric-trace sigmoidal `β*` threshold theorem (`main.tex:684-691`, Case (ii)
"Otherwise" with mixed signs)**: whenever `0 < γ`, `S^±(x*) < α A exp (α x*) / γ`
(`delta4DSigmoid > 0`), one sign `s₁ ∈ {1, -1}` satisfies `γ ≤ S^{s₁}(x*)` (`0 ≤ tau4DSigmoid`),
and the opposite sign `s₂` satisfies `S^{s₂}(x*) < γ` (`tau4DSigmoid < 0`), Matignon stability of
`dml4DSigmoidJacobian` at `β ∈ (0, 1]` holds if and only if
`β < matignonCriticalOrder (tau4DSigmoid ... s₁) (delta4DSigmoid ... s₁)`, without invoking
`Real.arccos` on the negative-trace mode `s₂`. -/
theorem symmEq4DSigmoid_stable_iff_of_mixed_trace {p : DMLParams} (hγ : 0 < p.γ)
    (σ lam q vs x : ℝ)
    (h1p : sigmoidS σ lam q vs x 1 < p.α * p.A * Real.exp (p.α * x) / p.γ)
    (h1m : sigmoidS σ lam q vs x (-1) < p.α * p.A * Real.exp (p.α * x) / p.γ)
    {s₁ s₂ : ℝ} (hs : s₁ = 1 ∧ s₂ = -1 ∨ s₁ = -1 ∧ s₂ = 1)
    (hs1 : p.γ ≤ sigmoidS σ lam q vs x s₁)
    (hs2 : sigmoidS σ lam q vs x s₂ < p.γ) :
    ∀ β ∈ Set.Ioc (0 : ℝ) 1,
      (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β ↔
        β < matignonCriticalOrder (tau4DSigmoid p σ lam q vs x s₁)
          (delta4DSigmoid p σ lam q vs x s₁) := by
  have hδp : 0 < delta4DSigmoid p σ lam q vs x 1 :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mpr h1p
  have hδm : 0 < delta4DSigmoid p σ lam q vs x (-1) :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mpr h1m
  intro β hβ
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2⟩
  rw [isMatignonStable_dml4DSigmoidJacobian_iff]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hτp_nn : 0 ≤ tau4DSigmoid p σ lam q vs x 1 := sub_nonneg.mpr hs1
    have hτm_neg : tau4DSigmoid p σ lam q vs x (-1) < 0 := sub_lt_zero.mpr hs2
    have hlo_p : -2 * Real.sqrt (delta4DSigmoid p σ lam q vs x 1) ≤
        tau4DSigmoid p σ lam q vs x 1 := by
      linarith only [Real.sqrt_nonneg (delta4DSigmoid p σ lam q vs x 1), hτp_nn]
    have hm_stab : (dml4DSigmoidReducedBlock p σ lam q vs x (-1)).IsMatignonStable β :=
      Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos
        (by rw [det_dml4DSigmoidReducedBlock]; exact hδm)
        (by rw [trace_dml4DSigmoidReducedBlock]; exact hτm_neg) hβ_Icc
    rw [and_iff_left hm_stab,
      isMatignonStable_fin_two_iff_lt_criticalOrder_of_lower
        (dml4DSigmoidReducedBlock p σ lam q vs x 1) hβ
        (by rw [det_dml4DSigmoidReducedBlock]; exact hδp)
        (by rw [trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]; exact hlo_p),
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]
  · have hτm_nn : 0 ≤ tau4DSigmoid p σ lam q vs x (-1) := sub_nonneg.mpr hs1
    have hτp_neg : tau4DSigmoid p σ lam q vs x 1 < 0 := sub_lt_zero.mpr hs2
    have hlo_m : -2 * Real.sqrt (delta4DSigmoid p σ lam q vs x (-1)) ≤
        tau4DSigmoid p σ lam q vs x (-1) := by
      linarith only [Real.sqrt_nonneg (delta4DSigmoid p σ lam q vs x (-1)), hτm_nn]
    have hp_stab : (dml4DSigmoidReducedBlock p σ lam q vs x 1).IsMatignonStable β :=
      Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos
        (by rw [det_dml4DSigmoidReducedBlock]; exact hδp)
        (by rw [trace_dml4DSigmoidReducedBlock]; exact hτp_neg) hβ_Icc
    rw [and_iff_right hp_stab,
      isMatignonStable_fin_two_iff_lt_criticalOrder_of_lower
        (dml4DSigmoidReducedBlock p σ lam q vs x (-1)) hβ
        (by rw [det_dml4DSigmoidReducedBlock]; exact hδm)
        (by rw [trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]; exact hlo_m),
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]

/-- Exact reduction to `betaStar2D` when `σ = 0` (`main.tex:679, 692`). -/
@[simp]
theorem betaStar4DSigmoid_zero (p : DMLParams) (lam q vs x : ℝ) :
    betaStar4DSigmoid p 0 lam q vs x = betaStar2D p x := by
  simp [betaStar4DSigmoid, betaStar2D_def]

/-- **Linearized Caputo trajectory decay (`\eqref{eq:linearization}` / Section 5)**: for any
`β ∈ (0, 1)` at which `dml4DSigmoidJacobian` is Matignon-stable, every linearized Caputo
trajectory satisfies `y t → 0` as `t → +∞` with `O((1 + t)^(-r))` decay for all `r ∈ (0, β)`. -/
theorem isCaputoLinearSol_dml4DSigmoidJacobian_tendsto_zero
    {p : DMLParams} {σ lam q vs x β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hM : (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β)
    {y : ℝ → Fin 4 → ℝ} (hy : (dml4DSigmoidJacobian p σ lam q vs x).IsCaputoLinearSol β 0 y) :
    Tendsto y atTop (𝓝 0) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) β, ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖y t‖ ≤ C * (1 + t) ^ (-r) := by
  refine ⟨hM.tendsto_atTop_zero hβ.1 hβ.2 hy, fun r hr ↦ ?_⟩
  obtain ⟨C, hC0, hCb⟩ := hM.exists_rpow_decay hβ.1 hβ.2 hr.1 hr.2 hy
  exact ⟨C, hC0, fun t ht ↦ by simpa only [sub_zero] using hCb t ht⟩

end SigmoidTheorems

end Papers.arxiv_2502_17798
