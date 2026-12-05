module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Zahari Abdou, Bouzid Mosbahi,
   "Computational Methods for Biderivations of 4-dimensional nilpotent complex leibniz
   algebras", arXiv:2501.10887, https://arxiv.org/abs/2501.10887. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10887.SystemAlgorithm
public import Papers.arxiv_2501_10887.AntiDerivationsPart1
public import Papers.arxiv_2501_10887.AntiDerivationsPart2
public import Papers.arxiv_2501_10887.AntiDerivationsPart3

/-!
# Antiderivation Verification Steps and Table 2 Counterexamples (`L₁`–`L₂₁`)

Explicit `L₁` basis antiderivation verification steps and counterexamples for all nine Table 2
discrepancies across the 4-dimensional nilpotent complex right Leibniz algebras `L₁`–`L₂₁`
(re-exporting the parameterized antiderivation spaces `antiDerivEquivL1`–`antiDerivEquivL21`
and exact dimensions from `AntiDerivationsPart1`, `AntiDerivationsPart2`, and
`AntiDerivationsPart3`).

## Main declarations

- `L1_antiDeriv_e1_e1`, `L1_antiDeriv_e2_e1`,
  `L1_antiDeriv_e3_e1`: explicit `L₁` basis verification steps.
- `table2_L2_entry32_independent`, `table2_L4_zero_param_witness`,
  `table2_L7_dim_ne_seven`, `table2_L8_not_antiDerEq`,
  `table2_L11_not_antiDerEq`, `table2_L11_dim_ne_seven`,
  `table2_L14_not_antiDerEq`, `table2_L16_not_antiDerEq`,
  `table2_L20_not_antiDerEq`, `table2_L21_not_antiDerEq`,
  `table2_L21_dim_ne_ten`: counterexamples for all nine Table 2 discrepancies.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 597–855): Table 2
  antiderivations for `L₁`–`L₂₁` (lines 623–828) and the explicit `L₁` proof steps
  (`L1_antiDeriv_e1_e1`, `L1_antiDeriv_e2_e1`, `L1_antiDeriv_e3_e1`, lines 830–855).

## Formalization notes

- Table 2 discrepancies (`main.tex`, arXiv:2501.10887,
  lines 623–828), with compiling counterexamples for all nine discrepancies (`L₂`, `L₄(α)`,
  `L₇`, `L₈`, `L₁₁`, `L₁₄(α)`, `L₁₆`, `L₂₀(α)`, `L₂₁`):
  - `L₂`, `L₄(α)`, `L₇`, `L₈` (`table2_L2_entry32_independent`,
    `table2_L4_zero_param_witness`, `table2_L7_dim_ne_seven`, `table2_L8_not_antiDerEq`).
  - `L₁₁`, `L₁₄(α)`, `L₁₆` (`table2_L11_not_antiDerEq`, `table2_L11_dim_ne_seven`,
    `table2_L14_not_antiDerEq`, `table2_L16_not_antiDerEq`).
  - `L₂₀(α)` (line 813): writes `(2,2) = ((α + 1)/(α - 1)) * D_{11}` with opposite sign to
    `((1 + α)/(1 - α)) * D_{11}` (`table2_L20_not_antiDerEq`).
  - `L₂₁` (lines 819–824): writes `dim AntiDer(L₂₁) = 10` with `(2,3) = D_{23}` and
    `(3,2) = -D_{13}`; the true dimension is `9` with `(1,3) = -D₃₂`, `(2,3) = D₃₁`, and
    `(3,2) = D₃₂` (`table2_L21_not_antiDerEq`, `table2_L21_dim_ne_ten`).
- Proof-step notes in `main.tex` (arXiv:2501.10887, lines
  835–841): the `L₁` proof text twice writes "derivation" in place of "antiderivation" and expands
  `⟦e₁, D(e₁)⟧` as `D₂₁ e₂` rather than `0`.
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

/-! ### Explicit `L₁` basis verification steps (`main.tex` lines 830–854) -/

private lemma antiDerivEquivL1_apply_basis4 (c : Fin 3 → ℂ) (i j : Fin 4) :
    (antiDerivEquivL1 c (basis4 gamma1 j)).val i =
      mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) 0 0 0) (row4 (c 2) 0 0 0) i j := by
  have h := congrFun (congrFun (antiDerivEquivL1_toMatrix c) i) j
  simpa [LinearMap.toMatrix_apply] using h

private lemma L1_antiDeriv_basis_zero (c : Fin 3 → ℂ) {j : Fin 4} (hj : j ≠ 0) :
    antiDerivEquivL1 c (basis4 gamma1 j) = 0 := by
  ext s
  rw [antiDerivEquivL1_apply_basis4]
  fin_cases j <;> fin_cases s <;> simp_all

private lemma L1_lie_basis_antiDeriv_zero (c : Fin 3 → ℂ) (j : Fin 4) :
    ⁅basis4 gamma1 j, antiDerivEquivL1 c (basis4 gamma1 0)⁆ = 0 := by
  have h0 : (antiDerivEquivL1 c (basis4 gamma1 0)).val 0 = 0 := by
    rw [antiDerivEquivL1_apply_basis4]
    simp
  simp only [basis4_apply] at h0
  ext s
  fin_cases j <;> fin_cases s <;>
    simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply, h0]

/-- Explicit `L₁` verification for `⟦e₁, e₁⁆ = e₂`: `D ⟦e₁, e₁⁆ = D e₂ = 0` and
`⟦e₁, D e₁⁆ - ⟦e₁, D e₁⁆ = 0`. -/
theorem L1_antiDeriv_e1_e1 (c : Fin 3 → ℂ) :
    let D := antiDerivEquivL1 c
    D ⁅basis4 gamma1 0, basis4 gamma1 0⁆ = D (basis4 gamma1 1) ∧
      D (basis4 gamma1 1) = 0 ∧
      ⁅basis4 gamma1 0, D (basis4 gamma1 0)⁆ -
        ⁅basis4 gamma1 0, D (basis4 gamma1 0)⁆ = 0 := by
  refine ⟨congrArg _ ?_, L1_antiDeriv_basis_zero c (by decide), sub_self _⟩
  ext s
  fin_cases s <;>
    simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply]

/-- Explicit `L₁` verification for `⟦e₂, e₁⁆ = e₃`: `D ⟦e₂, e₁⁆ = D e₃ = 0` and
`⟦e₂, D e₁⁆ - ⟦e₁, D e₂⁆ = 0`. -/
theorem L1_antiDeriv_e2_e1 (c : Fin 3 → ℂ) :
    let D := antiDerivEquivL1 c
    D ⁅basis4 gamma1 1, basis4 gamma1 0⁆ = D (basis4 gamma1 2) ∧
      D (basis4 gamma1 2) = 0 ∧
      ⁅basis4 gamma1 1, D (basis4 gamma1 0)⁆ -
        ⁅basis4 gamma1 0, D (basis4 gamma1 1)⁆ = 0 := by
  refine ⟨congrArg _ ?_, L1_antiDeriv_basis_zero c (by decide), ?_⟩
  · ext s
    fin_cases s <;>
      simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply]
  · rw [L1_antiDeriv_basis_zero c (j := 1) (by decide), L1_lie_basis_antiDeriv_zero,
      RightLeibnizRing.lie_zero, sub_self]

/-- Explicit `L₁` verification for `⟦e₃, e₁⁆ = e₄`: `D ⟦e₃, e₁⁆ = D e₄ = 0` and
`⟦e₃, D e₁⁆ - ⟦e₁, D e₃⁆ = 0`. -/
theorem L1_antiDeriv_e3_e1 (c : Fin 3 → ℂ) :
    let D := antiDerivEquivL1 c
    D ⁅basis4 gamma1 2, basis4 gamma1 0⁆ = D (basis4 gamma1 3) ∧
      D (basis4 gamma1 3) = 0 ∧
      ⁅basis4 gamma1 2, D (basis4 gamma1 0)⁆ -
        ⁅basis4 gamma1 0, D (basis4 gamma1 2)⁆ = 0 := by
  refine ⟨congrArg _ ?_, L1_antiDeriv_basis_zero c (by decide), ?_⟩
  · ext s
    fin_cases s <;>
      simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply]
  · rw [L1_antiDeriv_basis_zero c (j := 2) (by decide), L1_lie_basis_antiDeriv_zero,
      RightLeibnizRing.lie_zero, sub_self]

/-! ### Counterexamples for Table 2 discrepancies (`main.tex` lines 623–828) -/

/-- Counterexample for Table 2 `L₂` (`main.tex` line 645): entry `(3, 2)` is independent of
`(3, 1)`, as witnessed by the genuine antiderivation with `(3, 2) = 1` and `(3, 1) = 0`. -/
theorem table2_L2_entry32_independent :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 1 0 0) (row4 0 0 0 0)
    antiDerEq gamma2 M ∧ M 2 1 ≠ M 2 0 := by
  dsimp only
  refine ⟨?_, by simp⟩
  let D := antiDerivEquivL2 (fun k ↦ if k = 2 then 1 else 0)
  have hD : antiDerEq gamma2
      (LinearMap.toMatrix (basis4 gamma2) (basis4 gamma2) (D : L2 →ₗ[ℂ] L2)) :=
    (mem_antiDerivationSubmodule_alg4_iff gamma2 _).mp D.antideriv'
  simpa [D] using hD

/-- Counterexample for Table 2 `L₄(α)` (`main.tex` line 660): at `α = 0`, division by `α` fails
while `D₂₂ = 1` (with `D₂₁ = 0`) yields a genuine antiderivation of `L₄(0)`. -/
theorem table2_L4_zero_param_witness :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 0)
    antiDerEq (gamma4 0) M ∧ M 1 0 = 0 ∧ M 1 1 ≠ 0 := by
  dsimp only
  refine ⟨?_, by simp, by simp⟩
  let D := antiDerivEquivL4 0 (fun k ↦ if k = 0 then 1 else 0)
  have hD : antiDerEq (gamma4 0)
      (LinearMap.toMatrix (basis4 (gamma4 0)) (basis4 (gamma4 0)) (D : L4 0 →ₗ[ℂ] L4 0)) :=
    (mem_antiDerivationSubmodule_alg4_iff (gamma4 0) _).mp D.antideriv'
  simpa [D] using hD

/-- Counterexample for Table 2 `L₇` (`main.tex` line 687): `dim AntiDer(L₇) = 6 ≠ 7`. -/
theorem table2_L7_dim_ne_seven :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L7) ≠ 7 := by
  rw [finrank_antiDerivation_L7]
  decide

/-- Counterexample for Table 2 `L₈` (`main.tex` lines 703–708): the printed matrix at `D₁₁ = 1`
(with `(2, 2) = -1`) fails `antiDerEq gamma8` at `(0, 1, 2)`. -/
theorem table2_L8_not_antiDerEq :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 1 0 0 0) (row4 0 (-1) 0 0) (row4 0 0 (-1) 0) (row4 0 0 2 0)
    ¬ antiDerEq gamma8 M := by
  dsimp only
  intro h
  have h012 := antiDerEq_eval h 0 1 2
  simp at h012

/-- Counterexample for Table 2 `L₁₁` (`main.tex` lines 727–732): the printed matrix at `D₁₂ = 1`
fails `antiDerEq gamma11` at `(0, 1, 2)`. -/
theorem table2_L11_not_antiDerEq :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 1 0 0) (row4 0 (-2) 0 0) (row4 0 0 0 0) (row4 0 0 0 0)
    ¬ antiDerEq gamma11 M := by
  dsimp only
  intro h
  have h012 := antiDerEq_eval h 0 1 2
  simp at h012

/-- Counterexample for Table 2 `L₁₁` (`main.tex` line 732): `dim AntiDer(L₁₁) = 6 ≠ 7`. -/
theorem table2_L11_dim_ne_seven :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L11) ≠ 7 := by
  rw [finrank_antiDerivation_L11]
  decide

/-- Counterexample for Table 2 `L₁₄(α)` (`main.tex` line 753): at `α = 1`, the printed formula
`(2, 2) = D₁₁ - (D₁₂ + D₂₁) / α` at `D₁₁ = 1` (giving `(2, 2) = 1`) fails `antiDerEq (gamma14 1)`
at `(0, 1, 3)`. -/
theorem table2_L14_not_antiDerEq :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 1 0 0 0) (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 0)
    ¬ antiDerEq (gamma14 1) M := by
  dsimp only
  intro h
  have h013 := antiDerEq_eval h 0 1 3
  simp at h013
  norm_num at h013

/-- Counterexample for Table 2 `L₁₆` (`main.tex` line 769): the printed formula
`(2, 2) = -D₁₁ + D₁₂` at `D₁₂ = 1` (giving `(2, 2) = 1`) fails `antiDerEq gamma16` at
`(0, 1, 3)`. -/
theorem table2_L16_not_antiDerEq :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 1 0 0) (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 0)
    ¬ antiDerEq gamma16 M := by
  dsimp only
  intro h
  have h013 := antiDerEq_eval h 0 1 3
  simp at h013
  norm_num at h013

/-- Counterexample for Table 2 `L₂₀(α)` (`main.tex` line 813): at `α = 0`, the printed formula
`(2, 2) = ((α + 1) / (α - 1)) * D₁₁` at `D₁₁ = 1` fails `antiDerEq (gamma20 0 zero_ne_one)` at
`(0, 1, 3)`. -/
theorem table2_L20_not_antiDerEq :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 1 0 0 0) (row4 0 (((0 + 1) / (0 - 1) : ℂ) * 1) 0 0)
        (row4 0 0 0 0) (row4 0 0 0 0)
    ¬ antiDerEq (gamma20 0 zero_ne_one) M := by
  dsimp only
  intro h
  have h013 := antiDerEq_eval h 0 1 3
  simp at h013
  norm_num at h013

/-- Counterexample for Table 2 `L₂₁` (`main.tex` lines 819–824): the printed matrix at `D₂₃ = 1`
and `D₃₁ = 0` fails `antiDerEq gamma21` at `(0, 2, 3)`. -/
theorem table2_L21_not_antiDerEq :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 0 0 1 0) (row4 0 0 0 0) (row4 0 0 0 0)
    ¬ antiDerEq gamma21 M := by
  dsimp only
  intro h
  have h023 := antiDerEq_eval h 0 2 3
  simp at h023

/-- Counterexample for Table 2 `L₂₁` (`main.tex` line 824): `dim AntiDer(L₂₁) = 9 ≠ 10`. -/
theorem table2_L21_dim_ne_ten :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L21) ≠ 10 := by
  rw [finrank_antiDerivation_L21]
  decide

end Papers.arxiv_2501_10887
