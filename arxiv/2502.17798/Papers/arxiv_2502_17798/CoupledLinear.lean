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
import Papers.arxiv_2502_17798.SingleCellBenchmarks

/-!
# Linearly Coupled 4D Caputo-Type Denatured Morris–Lecar Dimer

Formalizes the first half of Section 5 of `arXiv:2502.17798` (`\eqref{eq:DML_4D}`,
`\eqref{eq:eqPoints4D}`, `\eqref{eq:traceDet4D}`, `\eqref{eq:betaStar4D}`):

1. **Block spectral traces and determinants** (`\eqref{eq:traceDet4D}`): `tau4DLinearPlus`,
   `delta4DLinearPlus`, `tau4DLinearMinus`, `delta4DLinearMinus`, and exact `trace`/`det` identities
   for `dml2DJacobian p x` (`J₁ + Θ`) and `dml4DLinearDiffBlock p θ x` (`J₁ - Θ`).
2. **Symmetric-block Matignon reduction**: via `Matrix.isMatignonStable_reindex_fromBlocks_symm_iff`
   and `Matrix.isMatignonSaddle_reindex_fromBlocks_symm_iff`, stability and saddle classification
   of `dml4DLinearJacobian p θ x` split cleanly into the sum mode `J₁ + Θ` and difference mode
   `J₁ - Θ`.
3. **Repaired stability, saddle, fold, order-independent, `β*` Hopf, and linearization theorems**:
   - Repaired Theorem 5.1 (`main.tex:490-506`), restoring `x*(2-3x*) - γ` (omitted in printed
     (ii)–(iii));
   - Theorem 5.2 (`main.tex:508-518`): saddle condition `δ⁺(x*) < -2 θ γ` (`0 < θ`, `0 < γ`);
   - Fold remark (`main.tex:520-523`): `δ⁺(x*) = 0` and `θ = 0` gives zero determinant for both
     modes and saddle-node failure of Matignon stability;
   - Theorem 5.3 (`main.tex:526-541`): `β`-independent Matignon stability for all `β ∈ [0, 1]`
     and classical Hurwitz stability at `β = 1` when `δ⁺ > 0`, `τ⁺ < 0`, `0 ≤ θ`, `0 ≤ γ`;
   - Theorem `thm:betaStar4D` (`\eqref{eq:betaStar4D}`, `main.tex:543-564`), the exact
     `θ ≥ 0`, `τ⁻(x*) > 0` critical-order collapse `betaStar4DLinear p θ x* = betaStar2D p x*`
     (`main.tex:548, 566-572`), and the direct `β < betaStar2D p x*` reduction
     `isMatignonStable_dml4DLinearJacobian_iff_betaStar2D` (`τ⁺(x*) > 0`);
   - Linearized Caputo trajectory decay `O((1 + t)^(-r))` and saddle blowup along an explicit
     causal Mittag-Leffler eigenvector (`\eqref{eq:linearization}`).
4. **Numerical verification**: at `DMLParams.paperDefault`, `I = 0.019`, and `θ = 0.008` or
   `θ = 0.001` (Figures 6–9), `betaStar4DLinear` equals `betaStar2D`, so the symmetric equilibrium
   transitions at the same critical fractional order `β* ∈ (0.98, 0.99)`.

## Source correspondence

* `main.tex` (`arXiv:2502.17798`, Section 5):
  - Eq. `\eqref{eq:eqPoints4D}`, `\eqref{eq:traceDet4D}`
  - Section 5 Theorem 5.1 (unlabeled, `main.tex:490-506`), Theorem 5.2 (`main.tex:508-518`),
    Fold remark (`main.tex:520-523`), Theorem 5.3 (`main.tex:526-541`), `thm:betaStar4D`
    (`\eqref{eq:betaStar4D}`), and the `β*_{4D} = β*_{2D}` reduction (`main.tex:566-572`).

## Formalization notes

See `Papers/arxiv_2502_17798/README.md` (`## Formalization Notes`) for the omitted linear term in
Theorem 5.1 of Section 5 (`main.tex:490-506`).
-/

public section

namespace Papers.arxiv_2502_17798

open Filter Matrix Set Topology

/-! ### 1. Block Traces, Determinants, and Matignon Reduction -/

section LinearBlockSpectra

/-- Trace `τ⁺(x*) = x*(2 - 3 x*) - γ` of the sum block `J₁ + Θ` (`\eqref{eq:traceDet4D}`). -/
noncomputable def tau4DLinearPlus (p : DMLParams) (x : ℝ) : ℝ :=
  tau2D p x

/-- Explicit defining formula for `tau4DLinearPlus`. -/
theorem tau4DLinearPlus_def (p : DMLParams) (x : ℝ) :
    tau4DLinearPlus p x = tau2D p x := by rfl

/-- Determinant `δ⁺(x*) = -γ x*(2 - 3 x*) + α A exp (α x*)` of the sum block `J₁ + Θ`
(`\eqref{eq:traceDet4D}`). -/
noncomputable def delta4DLinearPlus (p : DMLParams) (x : ℝ) : ℝ :=
  delta2D p x

/-- Explicit defining formula for `delta4DLinearPlus`. -/
theorem delta4DLinearPlus_def (p : DMLParams) (x : ℝ) :
    delta4DLinearPlus p x = delta2D p x := by rfl

/-- Trace `τ⁻(x*) = x*(2 - 3 x*) - γ - 2 θ` of the difference block `J₁ - Θ`
(`\eqref{eq:traceDet4D}`). -/
noncomputable def tau4DLinearMinus (p : DMLParams) (θ x : ℝ) : ℝ :=
  x * (2 - 3 * x) - p.γ - 2 * θ

/-- Determinant `δ⁻(x*) = -γ (x*(2 - 3 x*) - 2 θ) + α A exp (α x*)` of the difference block
`J₁ - Θ` (`\eqref{eq:traceDet4D}`). -/
noncomputable def delta4DLinearMinus (p : DMLParams) (θ x : ℝ) : ℝ :=
  -p.γ * (x * (2 - 3 * x) - 2 * θ) + p.α * p.A * Real.exp (p.α * x)

@[simp]
theorem trace_dml4DLinearDiffBlock (p : DMLParams) (θ x : ℝ) :
    (dml4DLinearDiffBlock p θ x).trace = tau4DLinearMinus p θ x := by
  simp [dml4DLinearDiffBlock_def, tau4DLinearMinus, Matrix.trace_fin_two]
  ring

@[simp]
theorem det_dml4DLinearDiffBlock (p : DMLParams) (θ x : ℝ) :
    (dml4DLinearDiffBlock p θ x).det = delta4DLinearMinus p θ x := by
  simp [dml4DLinearDiffBlock_def, delta4DLinearMinus, Matrix.det_fin_two]
  ring

/-- Relation `τ⁻(x*) = τ⁺(x*) - 2 θ` (`\eqref{eq:traceDet4D}`). -/
theorem tau4DLinearMinus_eq (p : DMLParams) (θ x : ℝ) :
    tau4DLinearMinus p θ x = tau4DLinearPlus p x - 2 * θ := by
  rw [tau4DLinearMinus, tau4DLinearPlus, tau2D_def]

/-- Relation `δ⁻(x*) = δ⁺(x*) + 2 θ γ` (`\eqref{eq:traceDet4D}`). -/
theorem delta4DLinearMinus_eq (p : DMLParams) (θ x : ℝ) :
    delta4DLinearMinus p θ x = delta4DLinearPlus p x + 2 * θ * p.γ := by
  rw [delta4DLinearMinus, delta4DLinearPlus, delta2D_def]
  ring

/-- Spectral Matignon stability equivalence for the `4 × 4` Jacobian `dml4DLinearJacobian p θ x`:
`(J₁ ⊕ Θ)` is Matignon-stable of order `β` iff both `J₁ + Θ` (`dml2DJacobian`) and `J₁ - Θ`
(`dml4DLinearDiffBlock`) are Matignon-stable of order `β`. -/
theorem isMatignonStable_dml4DLinearJacobian_iff (p : DMLParams) (θ x β : ℝ) :
    (dml4DLinearJacobian p θ x).IsMatignonStable β ↔
      (dml2DJacobian p x).IsMatignonStable β ∧ (dml4DLinearDiffBlock p θ x).IsMatignonStable β := by
  rw [dml4DLinearJacobian_def, Matrix.isMatignonStable_reindex_fromBlocks_symm_iff,
    dml4DLinearBlockDiag_add_coup, dml4DLinearBlockDiag_sub_coup]

/-- Spectral Matignon saddle equivalence for `dml4DLinearJacobian p θ x`. -/
theorem isMatignonSaddle_dml4DLinearJacobian_iff (p : DMLParams) (θ x β : ℝ) :
    (dml4DLinearJacobian p θ x).IsMatignonSaddle β ↔
      (dml2DJacobian p x).IsMatignonSaddle β ∨ (dml4DLinearDiffBlock p θ x).IsMatignonSaddle β := by
  rw [dml4DLinearJacobian_def, Matrix.isMatignonSaddle_reindex_fromBlocks_symm_iff,
    dml4DLinearBlockDiag_add_coup, dml4DLinearBlockDiag_sub_coup]

/-- Exact Kaslik characterization for the linearly coupled 4D dimer Jacobian at `β ∈ [0, 1]`. -/
theorem isMatignonStable_dml4DLinearJacobian_iff_kaslik (p : DMLParams) (θ x : ℝ) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) :
    (dml4DLinearJacobian p θ x).IsMatignonStable β ↔
      (0 < delta4DLinearPlus p x ∧
        tau4DLinearPlus p x < 2 * Real.sqrt (delta4DLinearPlus p x) * Real.cos (β * Real.pi / 2)) ∧
      (0 < delta4DLinearMinus p θ x ∧
        tau4DLinearMinus p θ x <
          2 * Real.sqrt (delta4DLinearMinus p θ x) * Real.cos (β * Real.pi / 2)) := by
  rw [isMatignonStable_dml4DLinearJacobian_iff,
    Matrix.isMatignonStable_fin_two_iff (dml2DJacobian p x) hβ,
    Matrix.isMatignonStable_fin_two_iff (dml4DLinearDiffBlock p θ x) hβ,
    trace_dml2DJacobian, det_dml2DJacobian,
    trace_dml4DLinearDiffBlock, det_dml4DLinearDiffBlock]
  rfl

end LinearBlockSpectra

/-! ### 2. Repaired Stability, Saddle, Fold, Order-Independent, and `β*` Hopf Theorems -/

section LinearTheorems

/-- **Repaired first theorem of Section 5 (`main.tex:490-506`)**: assuming `0 ≤ θ`, `0 ≤ γ`,
1. `-γ x*(2 - 3 x*) > -α A exp (α x*)` (`δ⁺(x*) > 0`),
2. `x*(2 - 3 x*) - γ < 2 √(δ⁺(x*)) cos (β π / 2)` (repairing the printed typo `-γ x*(2 - 3 x*)`
   on the left-hand side), and
3. `x*(2 - 3 x*) - γ < 2 (θ + √(δ⁺(x*) + 2 θ γ) cos (β π / 2))` (likewise repaired),
the Jacobian `dml4DLinearJacobian p θ x*` is Matignon-stable of order `β ∈ [0, 1]`.
(With `0 ≤ θ, 0 ≤ γ` and the corrected left-hand sides, this actually characterizes Matignon
stability iff!) -/
theorem symmEq4DLinear_stable_repaired {p : DMLParams} {θ x β : ℝ}
    (hθ : 0 ≤ θ) (hγ : 0 ≤ p.γ) (hβ : β ∈ Set.Icc 0 1)
    (h1 : -p.γ * (x * (2 - 3 * x)) > -(p.α * p.A * Real.exp (p.α * x)))
    (h2 : x * (2 - 3 * x) - p.γ <
      2 * Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x)) *
        Real.cos (β * Real.pi / 2))
    (h3 : x * (2 - 3 * x) - p.γ <
      2 * (θ + Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) +
        2 * θ * p.γ) * Real.cos (β * Real.pi / 2))) :
    (dml4DLinearJacobian p θ x).IsMatignonStable β := by
  rw [isMatignonStable_dml4DLinearJacobian_iff_kaslik p θ x hβ]
  have hδp : 0 < delta4DLinearPlus p x := by
    rw [delta4DLinearPlus, delta2D_def]
    linarith
  have hδm : 0 < delta4DLinearMinus p θ x := by
    rw [delta4DLinearMinus_eq]
    nlinarith [mul_nonneg hθ hγ]
  refine ⟨⟨hδp, ?_⟩, ⟨hδm, ?_⟩⟩
  · simpa [tau4DLinearPlus, tau2D_def, delta4DLinearPlus, delta2D_def] using h2
  · rw [tau4DLinearMinus, delta4DLinearMinus_eq, delta4DLinearPlus, delta2D_def]
    linarith

/-- **Second theorem of Section 5 (`main.tex:508-518`)**: when `0 < θ`, `0 < γ`, and
`δ⁺(x*) < -2 θ γ`, both `δ⁺(x*) < 0` and `δ⁻(x*) < 0`, so `dml4DLinearJacobian p θ x*` is a
Matignon saddle for every `β > 0`. -/
theorem symmEq4DLinear_saddle {p : DMLParams} {θ x β : ℝ}
    (hθ : 0 < θ) (hγ : 0 < p.γ) (hβ : 0 < β)
    (hsad : -p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) < -2 * θ * p.γ) :
    delta4DLinearPlus p x < 0 ∧ delta4DLinearMinus p θ x < 0 ∧
      (dml4DLinearJacobian p θ x).IsMatignonSaddle β := by
  have hδp : delta4DLinearPlus p x < 0 := by
    rw [delta4DLinearPlus, delta2D_def]
    nlinarith [mul_pos hθ hγ]
  have hδm : delta4DLinearMinus p θ x < 0 := by
    rw [delta4DLinearMinus_eq, delta4DLinearPlus, delta2D_def]
    linarith
  have hsad_plus : (dml2DJacobian p x).IsMatignonSaddle β :=
    Matrix.isMatignonSaddle_fin_two_of_det_neg
      (by simpa [det_dml2DJacobian, delta4DLinearPlus] using hδp) hβ
  refine ⟨hδp, hδm, ?_⟩
  rw [isMatignonSaddle_dml4DLinearJacobian_iff]
  exact Or.inl hsad_plus

/-- **Fold remark (`main.tex:520-523`)**: when `-γ x*(2 - 3 x*) + α A exp (α x*) = 0` and
`θ = 0`, both `δ⁺(x*) = 0` and `δ⁻(x*) = 0`, so `dml4DLinearJacobian p 0 x*` is singular and
fails Matignon stability for all `β ≥ 0`. -/
theorem symmEq4DLinear_fold_condition {p : DMLParams} {x : ℝ}
    (hfold : -p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) = 0) :
    delta4DLinearPlus p x = 0 ∧ delta4DLinearMinus p 0 x = 0 ∧
      (dml4DLinearJacobian p 0 x).det = 0 ∧
      ∀ β ≥ 0, ¬ (dml4DLinearJacobian p 0 x).IsMatignonStable β := by
  have hδp : delta4DLinearPlus p x = 0 := by
    rw [delta4DLinearPlus, delta2D_def]
    exact hfold
  have hδm : delta4DLinearMinus p 0 x = 0 := by
    rw [delta4DLinearMinus_eq, hδp]
    ring
  have hdet : (dml4DLinearJacobian p 0 x).det = 0 := by
    rw [dml4DLinearJacobian_def, Matrix.det_reindex_fromBlocks_symm,
      dml4DLinearBlockDiag_add_coup, dml4DLinearBlockDiag_sub_coup,
      det_dml2DJacobian, det_dml4DLinearDiffBlock]
    change delta4DLinearPlus p x * delta4DLinearMinus p 0 x = 0
    rw [hδp, zero_mul]
  exact ⟨hδp, hδm, hdet, fun β hβ ↦ Matrix.not_isMatignonStable_of_det_eq_zero hβ hdet⟩

/-- **Third theorem of Section 5 (`main.tex:526-541`)**: if `0 ≤ θ`, `0 ≤ γ`,
`δ⁺(x*) > 0`, and `τ⁺(x*) < 0`, then `dml4DLinearJacobian p θ x*` is Matignon-stable for every
`β ∈ (0, 1]` (and for `β = 1`, `dml4DLinearJacobian` is Hurwitz-stable, yielding classical
nonlinear stability of the symmetric equilibrium on `Fin 4 → ℝ` in the 2D reduced mode and
linearized Hurwitz stability in `Fin 4`). -/
theorem symmEq4DLinear_stable_all_orders {p : DMLParams} {θ x : ℝ}
    (hθ : 0 ≤ θ) (hγ : 0 ≤ p.γ)
    (hδ : 0 < delta4DLinearPlus p x) (hτ : tau4DLinearPlus p x < 0) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1, (dml4DLinearJacobian p θ x).IsMatignonStable β) ∧
      (dml4DLinearJacobian p θ x).IsHurwitzStable := by
  have hδm : 0 < delta4DLinearMinus p θ x := by
    rw [delta4DLinearMinus_eq]
    nlinarith [mul_nonneg hθ hγ]
  have hτm : tau4DLinearMinus p θ x < 0 := by
    rw [tau4DLinearMinus_eq]
    linarith
  have hall : ∀ β ∈ Set.Icc (0 : ℝ) 1, (dml4DLinearJacobian p θ x).IsMatignonStable β := by
    intro β hβ
    rw [isMatignonStable_dml4DLinearJacobian_iff]
    exact ⟨Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos
        (by simpa [det_dml2DJacobian, delta4DLinearPlus] using hδ)
        (by simpa [trace_dml2DJacobian, tau4DLinearPlus] using hτ) hβ,
      Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos
        (by simpa [det_dml4DLinearDiffBlock] using hδm)
        (by simpa [trace_dml4DLinearDiffBlock] using hτm) hβ⟩
  exact ⟨hall,
    (Matrix.isMatignonStable_one_iff_isHurwitzStable _).mp (hall 1 ⟨zero_le_one, le_rfl⟩)⟩

/-- Critical fractional order `β*` for the 4D linearly coupled dimer (`\eqref{eq:betaStar4D}`). -/
noncomputable def betaStar4DLinear (p : DMLParams) (θ x : ℝ) : ℝ :=
  min (matignonCriticalOrder (tau4DLinearMinus p θ x) (delta4DLinearMinus p θ x))
    (matignonCriticalOrder (tau4DLinearPlus p x) (delta4DLinearPlus p x))

/-- Explicit algebraic formula `\eqref{eq:betaStar4D}` for `betaStar4DLinear`. -/
theorem betaStar4DLinear_eq (p : DMLParams) (θ x : ℝ) :
    betaStar4DLinear p θ x =
      min ((2 / Real.pi) * Real.arccos
          (min 1 ((x * (2 - 3 * x) - 2 * θ - p.γ) /
            (2 * Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) +
              2 * θ * p.γ)))))
        ((2 / Real.pi) * Real.arccos
          (min 1 ((x * (2 - 3 * x) - p.γ) /
            (2 * Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x)))))) := by
  rw [betaStar4DLinear, matignonCriticalOrder_def, matignonCriticalOrder_def]
  have hm1 : tau4DLinearMinus p θ x = x * (2 - 3 * x) - 2 * θ - p.γ := by
    rw [tau4DLinearMinus]; ring
  have hm2 : delta4DLinearMinus p θ x =
      -p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) + 2 * θ * p.γ := by
    rw [delta4DLinearMinus]; ring
  rw [hm1, hm2, tau4DLinearPlus, tau2D_def, delta4DLinearPlus, delta2D_def]

/-- **Theorem `thm:betaStar4D` (`main.tex:543-564`, `\eqref{eq:betaStar4D}`)**: under `θ ≥ 0`,
`γ ≥ 0`, `δ⁺(x*) > 0`, and `x*(2 - 3 x*) - γ > 2 θ`, the critical order satisfies
`betaStar4DLinear p θ x* ≤ 1` and `dml4DLinearJacobian p θ x*` is Matignon-stable at `β ∈ (0, 1]`
if and only if `β < betaStar4DLinear p θ x*`. -/
theorem betaStar4DLinear_iff {p : DMLParams} {θ x : ℝ}
    (hθ : 0 ≤ θ) (hγ : 0 ≤ p.γ)
    (hδ : 0 < delta4DLinearPlus p x) (hτm : 0 < tau4DLinearMinus p θ x) :
    betaStar4DLinear p θ x ≤ 1 ∧
      ∀ β ∈ Set.Ioc (0 : ℝ) 1,
        (dml4DLinearJacobian p θ x).IsMatignonStable β ↔ β < betaStar4DLinear p θ x := by
  have hδm : 0 < delta4DLinearMinus p θ x := by
    rw [delta4DLinearMinus_eq]
    nlinarith [mul_nonneg hθ hγ]
  have hble : betaStar4DLinear p θ x ≤ 1 := by
    rw [betaStar4DLinear]
    exact min_le_of_left_le
      (Matrix.matignonCriticalOrder_le_one_of_nonneg hτm.le (delta4DLinearMinus p θ x))
  refine ⟨hble, fun β hβ ↦ ?_⟩
  rw [isMatignonStable_dml4DLinearJacobian_iff,
    Matrix.isMatignonStable_fin_two_iff_lt_criticalOrder (dml2DJacobian p x) hβ
      (by simpa [det_dml2DJacobian, delta4DLinearPlus] using hδ),
    Matrix.isMatignonStable_fin_two_iff_lt_criticalOrder (dml4DLinearDiffBlock p θ x) hβ
      (by simpa [det_dml4DLinearDiffBlock] using hδm),
    trace_dml2DJacobian, det_dml2DJacobian,
    trace_dml4DLinearDiffBlock, det_dml4DLinearDiffBlock,
    betaStar4DLinear, lt_min_iff]
  change (β < matignonCriticalOrder (tau4DLinearPlus p x) (delta4DLinearPlus p x) ∧
      β < matignonCriticalOrder (tau4DLinearMinus p θ x) (delta4DLinearMinus p θ x)) ↔
    β < matignonCriticalOrder (tau4DLinearMinus p θ x) (delta4DLinearMinus p θ x) ∧
      β < matignonCriticalOrder (tau4DLinearPlus p x) (delta4DLinearPlus p x)
  exact and_comm

/-- **Exact `β^*_{4D} = β^*_{2D}` reduction (`main.tex:548, 566-572`)**: whenever `θ ≥ 0`,
`γ ≥ 0`, `δ⁺(x*) > 0`, and `τ⁻(x*) > 0` (so `τ⁺(x*) = τ⁻(x*) + 2 θ > 0`, keeping both
`Real.arccos` arguments in `(0, 1] ⊆ [-1, 1]`), the difference mode is at least as stable as the
sum mode, so `betaStar4DLinear p θ x* = betaStar2D p x*` and Matignon stability of the `4 × 4`
dimer reduces identically to `β < betaStar2D p x*`. -/
theorem betaStar4DLinear_eq_betaStar2D {p : DMLParams} {θ x : ℝ}
    (hθ : 0 ≤ θ) (hγ : 0 ≤ p.γ)
    (hδ : 0 < delta4DLinearPlus p x) (hτm : 0 < tau4DLinearMinus p θ x) :
    betaStar4DLinear p θ x = betaStar2D p x ∧
      ∀ β ∈ Set.Ioc (0 : ℝ) 1,
        (dml4DLinearJacobian p θ x).IsMatignonStable β ↔ β < betaStar2D p x := by
  have hτ : 0 < tau4DLinearPlus p x := by
    linarith [tau4DLinearMinus_eq p θ x]
  have hδm : 0 < delta4DLinearMinus p θ x := by
    rw [delta4DLinearMinus_eq]
    nlinarith [mul_nonneg hθ hγ]
  have hsqrt_le : Real.sqrt (delta4DLinearPlus p x) ≤ Real.sqrt (delta4DLinearMinus p θ x) :=
    Real.sqrt_le_sqrt (by rw [delta4DLinearMinus_eq]; nlinarith [mul_nonneg hθ hγ])
  have hsqrt_pos_p : 0 < Real.sqrt (delta4DLinearPlus p x) := Real.sqrt_pos.mpr hδ
  have hsqrt_pos_m : 0 < Real.sqrt (delta4DLinearMinus p θ x) := Real.sqrt_pos.mpr hδm
  have hratio_le :
      tau4DLinearMinus p θ x / (2 * Real.sqrt (delta4DLinearMinus p θ x)) ≤
        tau4DLinearPlus p x / (2 * Real.sqrt (delta4DLinearPlus p x)) := by
    have hm_le_p : tau4DLinearMinus p θ x ≤ tau4DLinearPlus p x := by
      rw [tau4DLinearMinus_eq]
      linarith
    have hstep1 :
        tau4DLinearMinus p θ x / (2 * Real.sqrt (delta4DLinearMinus p θ x)) ≤
          tau4DLinearPlus p x / (2 * Real.sqrt (delta4DLinearMinus p θ x)) := by
      gcongr
    have hstep2 :
        tau4DLinearPlus p x / (2 * Real.sqrt (delta4DLinearMinus p θ x)) ≤
          tau4DLinearPlus p x / (2 * Real.sqrt (delta4DLinearPlus p x)) :=
      div_le_div_of_nonneg_left hτ.le (by positivity) (by gcongr)
    exact hstep1.trans hstep2
  have hmin_le :
      min 1 (tau4DLinearMinus p θ x / (2 * Real.sqrt (delta4DLinearMinus p θ x))) ≤
        min 1 (tau4DLinearPlus p x / (2 * Real.sqrt (delta4DLinearPlus p x))) :=
    min_le_min le_rfl hratio_le
  have harc_ge :
      matignonCriticalOrder (tau4DLinearPlus p x) (delta4DLinearPlus p x) ≤
        matignonCriticalOrder (tau4DLinearMinus p θ x) (delta4DLinearMinus p θ x) := by
    rw [matignonCriticalOrder_def, matignonCriticalOrder_def]
    exact mul_le_mul_of_nonneg_left (Real.arccos_le_arccos hmin_le) (by positivity)
  have hβeq : betaStar4DLinear p θ x = betaStar2D p x := by
    rw [betaStar4DLinear, betaStar2D_def, min_eq_right harc_ge]
    rfl
  refine ⟨hβeq, fun β hβ ↦ ?_⟩
  rw [← hβeq]
  exact (betaStar4DLinear_iff hθ hγ hδ hτm).2 β hβ

/-- **Direct `β < betaStar2D` stability reduction for the 4D dimer**: whenever `θ ≥ 0`, `γ ≥ 0`,
`δ⁺(x*) > 0`, and `τ⁺(x*) > 0`, Matignon stability of `dml4DLinearJacobian p θ x*` at
`β ∈ (0, 1]` holds if and only if `β < betaStar2D p x*` (even when `τ⁻(x*) ≤ 0`), without
invoking `betaStar4DLinear` outside `[-1, 1]`. -/
theorem isMatignonStable_dml4DLinearJacobian_iff_betaStar2D {p : DMLParams} {θ x : ℝ}
    (hθ : 0 ≤ θ) (hγ : 0 ≤ p.γ) (hδ : 0 < delta4DLinearPlus p x) (hτ : 0 < tau4DLinearPlus p x)
    {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    (dml4DLinearJacobian p θ x).IsMatignonStable β ↔ β < betaStar2D p x := by
  have h2D : (dml2DJacobian p x).IsMatignonStable β ↔ β < betaStar2D p x :=
    ((betaStar2D_classification hδ).2 hτ.le).2 β hβ
  rw [isMatignonStable_dml4DLinearJacobian_iff]
  refine ⟨fun h ↦ h2D.mp h.1, fun hlt ↦ ?_⟩
  have hplus : (dml2DJacobian p x).IsMatignonStable β := h2D.mpr hlt
  refine ⟨hplus, ?_⟩
  have hβIcc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2⟩
  obtain ⟨_, hkas⟩ := (Matrix.isMatignonStable_fin_two_iff (dml2DJacobian p x) hβIcc).mp hplus
  rw [trace_dml2DJacobian, det_dml2DJacobian] at hkas
  rw [Matrix.isMatignonStable_fin_two_iff (dml4DLinearDiffBlock p θ x) hβIcc,
    trace_dml4DLinearDiffBlock, det_dml4DLinearDiffBlock]
  have hδm : 0 < delta4DLinearMinus p θ x := by
    rw [delta4DLinearMinus_eq]
    nlinarith [mul_nonneg hθ hγ]
  have hcos : 0 ≤ Real.cos (β * Real.pi / 2) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [div_nonneg (mul_nonneg hβ.1.le Real.pi_pos.le) zero_le_two, Real.pi_pos],
       by nlinarith [hβ.2, Real.pi_pos]⟩
  have hsqrt_le : Real.sqrt (delta2D p x) ≤ Real.sqrt (delta4DLinearMinus p θ x) := by
    apply Real.sqrt_le_sqrt
    rw [delta4DLinearMinus_eq, delta4DLinearPlus_def]
    nlinarith [mul_nonneg hθ hγ]
  have htau_le : tau4DLinearMinus p θ x ≤ tau2D p x := by
    rw [tau4DLinearMinus_eq, tau4DLinearPlus_def]
    linarith
  have hrhs_le :
      2 * Real.sqrt (delta2D p x) * Real.cos (β * Real.pi / 2) ≤
        2 * Real.sqrt (delta4DLinearMinus p θ x) * Real.cos (β * Real.pi / 2) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hcos
  exact ⟨hδm, htau_le.trans_lt (hkas.trans_le hrhs_le)⟩

/-- Numerical dimer verification (`main.tex:573-634`, Figures 6–9): under `\eqref{eq:param}`,
`I = 0.019`, and `θ = 0.008` or `θ = 0.001`, the symmetric equilibrium `(x₀, y₀, x₀, y₀)` has the
exact same critical Hopf order `betaStar4DLinear = betaStar2D ∈ (0.98, 0.99)` (Matignon-stable at
`β = 0.98`, unstable at `β = 0.99` and `β = 1`). -/
theorem paperDefault_dimer_linear_hopf_at_I_0019 :
    ∃ x₀ : ℝ, x₀ ∈ Ioo 0.4074 0.4081 ∧
      IsSymmEq4DLinear DMLParams.paperDefault 0.019 0.008 x₀ (yInf DMLParams.paperDefault x₀) ∧
      IsSymmEq4DLinear DMLParams.paperDefault 0.019 0.001 x₀ (yInf DMLParams.paperDefault x₀) ∧
      betaStar4DLinear DMLParams.paperDefault 0.008 x₀ = betaStar2D DMLParams.paperDefault x₀ ∧
      betaStar4DLinear DMLParams.paperDefault 0.001 x₀ = betaStar2D DMLParams.paperDefault x₀ ∧
      (dml4DLinearJacobian DMLParams.paperDefault 0.008 x₀).IsMatignonStable 0.98 ∧
      ¬ (dml4DLinearJacobian DMLParams.paperDefault 0.008 x₀).IsMatignonStable 0.99 ∧
      (dml4DLinearJacobian DMLParams.paperDefault 0.001 x₀).IsMatignonStable 0.98 ∧
      ¬ (dml4DLinearJacobian DMLParams.paperDefault 0.001 x₀).IsMatignonStable 0.99 := by
  obtain ⟨x₀, hx₀, heq2, _, _, hδ, hβmem, _, _, _⟩ := paperDefault_hopf_transition_at_I_0019
  have hγ : (0 : ℝ) ≤ DMLParams.paperDefault.γ := DMLParams.paperDefault_positive.2.2.le
  have hτm008 : 0 < tau4DLinearMinus DMLParams.paperDefault 0.008 x₀ := by
    simp only [tau4DLinearMinus, DMLParams.paperDefault_def]
    nlinarith [hx₀.1, hx₀.2]
  have hτm001 : 0 < tau4DLinearMinus DMLParams.paperDefault 0.001 x₀ := by
    simp only [tau4DLinearMinus, DMLParams.paperDefault_def]
    nlinarith [hx₀.1, hx₀.2]
  have h008 := betaStar4DLinear_eq_betaStar2D (p := DMLParams.paperDefault) (θ := 0.008) (x := x₀)
    (by norm_num) hγ hδ hτm008
  have h001 := betaStar4DLinear_eq_betaStar2D (p := DMLParams.paperDefault) (θ := 0.001) (x := x₀)
    (by norm_num) hγ hδ hτm001
  refine ⟨x₀, hx₀, (isSymmEq4DLinear_iff _ _ _ _ _).mpr heq2,
    (isSymmEq4DLinear_iff _ _ _ _ _).mpr heq2, h008.1, h001.1, ?_, ?_, ?_, ?_⟩
  · exact (h008.2 0.98 ⟨by norm_num, by norm_num⟩).mpr hβmem.1
  · intro h
    have hlt := (h008.2 0.99 ⟨by norm_num, by norm_num⟩).mp h
    linarith [hβmem.2]
  · exact (h001.2 0.98 ⟨by norm_num, by norm_num⟩).mpr hβmem.1
  · intro h
    have hlt := (h001.2 0.99 ⟨by norm_num, by norm_num⟩).mp h
    linarith [hβmem.2]

/-- **Linearized Caputo trajectory decay (`\eqref{eq:linearization}` / Section 5)**: for any
`β ∈ (0, 1)` at which `dml4DLinearJacobian` is Matignon-stable, every trajectory `y` of
`D^β y = (dml4DLinearJacobian p θ x) y` satisfies `y t → 0` as `t → +∞` with `O((1 + t)^(-r))`
decay for every `r ∈ (0, β)`. -/
theorem isCaputoLinearSol_dml4DLinearJacobian_tendsto_zero
    {p : DMLParams} {θ x β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hM : (dml4DLinearJacobian p θ x).IsMatignonStable β)
    {y : ℝ → Fin 4 → ℝ} (hy : (dml4DLinearJacobian p θ x).IsCaputoLinearSol β 0 y) :
    Tendsto y atTop (𝓝 0) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) β, ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖y t‖ ≤ C * (1 + t) ^ (-r) := by
  refine ⟨hM.tendsto_atTop_zero hβ.1 hβ.2 hy, fun r hr ↦ ?_⟩
  obtain ⟨C, hC0, hCb⟩ := hM.exists_rpow_decay hβ.1 hβ.2 hr.1 hr.2 hy
  exact ⟨C, hC0, fun t ht ↦ by simpa only [sub_zero] using hCb t ht⟩

/-- **Linearized Caputo saddle blowup (`\eqref{eq:linearization}` / Section 5)**: when `β ∈ (0, 1)`
and `delta4DLinearPlus p x < 0`, the symmetric mode lifts a positive eigenvector of `J₁ + Θ` to
an explicit causal Mittag-Leffler trajectory of `dml4DLinearJacobian p θ x` satisfying `y 0 ≠ 0`,
`‖y t‖ → +∞`, and `¬ Tendsto y atTop (𝓝 0)`. -/
theorem exists_isCaputoLinearSol_dml4DLinearJacobian_saddle_unbounded
    {p : DMLParams} {θ x β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : delta4DLinearPlus p x < 0) :
    ∃ y : ℝ → Fin 4 → ℝ,
      y 0 ≠ 0 ∧ (dml4DLinearJacobian p θ x).IsCaputoLinearSol β 0 y ∧
        Tendsto (fun t ↦ ‖y t‖) atTop atTop ∧ ¬ Tendsto y atTop (𝓝 0) := by
  have hdet_entries :
      (dml2DJacobian p x 0 0) * (dml2DJacobian p x 1 1) -
        (dml2DJacobian p x 0 1) * (dml2DJacobian p x 1 0) < 0 := by
    have hδ' : delta2D p x < 0 := hδ
    simpa [Matrix.det_fin_two, det_dml2DJacobian] using
      (by rwa [det_dml2DJacobian] : (dml2DJacobian p x).det < 0)
  obtain ⟨r, hr0, hr_root⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet_entries
  have hr_real :
      r ^ 2 - (x * (2 - 3 * x) + -p.γ) * r + delta2D p x = 0 := by
    have hr_complex := ODE.isPlanarCharRoot_iff.mp hr_root
    norm_cast at hr_complex
    have hdet_eq :
        (dml2DJacobian p x 0 0) * (dml2DJacobian p x 1 1) -
          (dml2DJacobian p x 0 1) * (dml2DJacobian p x 1 0) = delta2D p x := by
      simpa [Matrix.det_fin_two] using det_dml2DJacobian p x
    have htr_eq :
        dml2DJacobian p x 0 0 + dml2DJacobian p x 1 1 = x * (2 - 3 * x) + -p.γ := by
      rw [← Matrix.trace_fin_two, trace_dml2DJacobian, tau2D_def, sub_eq_add_neg]
    rwa [← htr_eq, ← hdet_eq]
  let w : Fin 4 → ℝ := ![1, x * (2 - 3 * x) - r, 1, x * (2 - 3 * x) - r]
  have hw0 : w ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [w] at h0
  have hmw : dml4DLinearJacobian p θ x *ᵥ w = r • w := by
    have hs0 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 0 = Sum.inl 0 := rfl
    have hs1 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 1 = Sum.inl 1 := rfl
    have hs2 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 2 = Sum.inr 0 := rfl
    have hs3 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 3 = Sum.inr 1 := rfl
    rw [delta2D_def] at hr_real
    ext i
    fin_cases i <;>
      simp [dml4DLinearJacobian_def, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        hs0, hs1, hs2, hs3, dml4DLinearBlockDiag_def, dml4DLinearBlockCoup_def] <;>
      linarith
  let y : ℝ → Fin 4 → ℝ := fun t ↦ Real.causalMittagLeffler β r 0 t • w
  have hy0 : y 0 ≠ 0 := by
    simpa [y, Real.causalMittagLeffler_same hβ.1] using hw0
  have hysol : (dml4DLinearJacobian p θ x).IsCaputoLinearSol β 0 y :=
    Matrix.isCaputoLinearSol_smul_eigenvector hβ.1 hβ.2 hmw
  have htop : Tendsto (fun t ↦ ‖y t‖) atTop atTop :=
    Matrix.tendsto_norm_causalMittagLeffler_smul_atTop_of_pos hβ.1 hr0 hw0
  have hnot : ¬ Tendsto y atTop (𝓝 0) := by
    intro hzero
    have hnorm : Tendsto (fun t ↦ ‖y t‖) atTop (𝓝 0) := by
      rw [← norm_zero (E := Fin 4 → ℝ)]
      exact (continuous_norm.tendsto 0).comp hzero
    obtain ⟨t, ht_ge, ht_lt⟩ := ((htop.eventually (eventually_ge_atTop (1 : ℝ))).and
      (hnorm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
    linarith
  exact ⟨y, hy0, hysol, htop, hnot⟩

end LinearTheorems

end Papers.arxiv_2502_17798
