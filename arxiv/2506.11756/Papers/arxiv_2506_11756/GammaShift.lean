module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kivva, Sina Akbari, Saber
   Salehkaleybar, Negar Kiyavash, "Causal Effect Identification in Heterogeneous Environments
   from Higher-Order Moments", arXiv:2506.11756 (v1), https://arxiv.org/abs/2506.11756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11756.MomentIdentifiability

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration

/-!
# Causal Effect Identification under Confounder–Outcome Effect Shift

This module formalizes Section 3.3 (`th:case 3`), Steps 1–5, the Appendix A.1 proof, and
Algorithm 3 (`alg:case 3`) of Kivva, Akbari, Salehkaleybar, and Kiyavash, *Causal Effect
Identification in Heterogeneous Environments from Higher-Order Moments* (`arXiv:2506.11756v1`),
covering the two-environment setting where only the confounder-to-outcome effect $\gamma$ varies
across environments ($\mathcal{F}(\mathcal{M}^{(1)}, \mathcal{M}^{(2)}) = \{\gamma\}$).

## Main declarations

- `Papers.arxiv_2506_11756.gammaStep1Ratio`,
  `Papers.arxiv_2506_11756.gammaTX1`, `Papers.arxiv_2506_11756.gammaTX2`,
  `Papers.arxiv_2506_11756.gammaATilde`, `Papers.arxiv_2506_11756.gammaBTilde`:
  observational functionals for Steps 1–2 recovering $2\beta + g_1 + g_2$ and sign witnesses
  $\tilde{a}$ and $\tilde{b}$.
- `Papers.arxiv_2506_11756.gammaPhi1`, `Papers.arxiv_2506_11756.gammaPhi2`,
  `Papers.arxiv_2506_11756.gammaPsi1`, `Papers.arxiv_2506_11756.gammaPsi2`:
  observational higher-order moment defect functionals for Steps 3–4.
- `Papers.arxiv_2506_11756.algCase3`: constructive observational estimator implementing
  Algorithm 3 with repairs for the $\tilde{b} = 0$ early exit, even-$n^*$ exponent $n^* - 2$,
  and $\mathrm{sign}(\tilde{a})$ in Case 1.
- `Papers.arxiv_2506_11756.gammaStep1Ratio_eq`, `Papers.arxiv_2506_11756.gammaATilde_eq`,
  `Papers.arxiv_2506_11756.gammaBTilde_eq`, `Papers.arxiv_2506_11756.gammaPhi_eq_cumulant`,
  `Papers.arxiv_2506_11756.gammaPsi_odd_case1_eq`,
  `Papers.arxiv_2506_11756.gammaPsi_odd_case2_eq`,
  `Papers.arxiv_2506_11756.gammaPsi_even_eq`: soundness of Steps 1–4.
- `Papers.arxiv_2506_11756.algCase3_eq_beta` and
  `Papers.arxiv_2506_11756.thm_case3_identifiable`: exact recovery of $\beta$ and two-domain
  identifiability in the class $\mathcal{F} = \{\gamma\}$ with non-Gaussian treatment noise.

## Source correspondence

- `uai2025.tex`: Section 3.3 (`th:case 3`, Steps 1–5), Appendix
  A.1 (lines 994–1167), and Appendix B Algorithm 3 (`alg:case 3`).

## Formalization Notes

Algorithm 3 and Step 5 in the source omit an early exit `r / 2` when `b̃ = 0` (which prevents
termination if $\varepsilon_u$ is Gaussian and $\gamma^{(1)} + \gamma^{(2)} = 0$), write
$l = n^* - 1$ instead of $l = n^* - 2$ when $n^*$ is even, and print $\mathrm{sign}(\tilde{b})$
instead of $\mathrm{sign}(\tilde{a})$ in Case 1 of Algorithm 3; all three are repaired here.
See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

namespace Papers.arxiv_2506_11756

universe u v w₁ w₂

/-! ### Observational functionals for Steps 1–5 and Algorithm 3 -/

section ObservationalFunctionals

/-- Step 1 observational ratio `(E[Y₂²] - E[Y₁²]) / (E[Y₂ T₂] - E[Y₁ T₁])`, recovering
`2 * β + γ₁ / α + γ₂ / α`. -/
noncomputable def gammaStep1Ratio (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  ((∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ₂) - ∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ₁) /
    ((∫ p : ℝ × ℝ, p.2 * p.1 ∂μ₂) - ∫ p : ℝ × ℝ, p.2 * p.1 ∂μ₁)

/-- Definitional equation for `gammaStep1Ratio`. -/
theorem gammaStep1Ratio_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    gammaStep1Ratio μ₁ μ₂ =
      ((∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ₂) - ∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ₁) /
        ((∫ p : ℝ × ℝ, p.2 * p.1 ∂μ₂) - ∫ p : ℝ × ℝ, p.2 * p.1 ∂μ₁) := by rfl

/-- Step 2 auxiliary moment `E[T₁ (r T₁ - 2 Y₁)]` in domain 1. -/
noncomputable def gammaTX1 (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p : ℝ × ℝ, p.1 * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ∂μ₁

/-- Definitional equation for `gammaTX1`. -/
theorem gammaTX1_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    gammaTX1 μ₁ μ₂ = ∫ p : ℝ × ℝ, p.1 * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ∂μ₁ := by rfl

/-- Step 2 auxiliary moment `E[T₂ (r T₂ - 2 Y₂)]` in domain 2. -/
noncomputable def gammaTX2 (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p : ℝ × ℝ, p.1 * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ∂μ₂

/-- Definitional equation for `gammaTX2`. -/
theorem gammaTX2_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    gammaTX2 μ₁ μ₂ = ∫ p : ℝ × ℝ, p.1 * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ∂μ₂ := by rfl

/-- Step 2 sign witness `ã = (E[T₁ X₁] - E[T₂ X₂]) / 2` having the same sign as `a`. -/
noncomputable def gammaATilde (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  (gammaTX1 μ₁ μ₂ - gammaTX2 μ₁ μ₂) / 2

/-- Definitional equation for `gammaATilde`. -/
theorem gammaATilde_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    gammaATilde μ₁ μ₂ = (gammaTX1 μ₁ μ₂ - gammaTX2 μ₁ μ₂) / 2 := by rfl

/-- Step 2 sign witness `b̃ = (E[T₁ X₁] + E[T₂ X₂]) / 2` having the same sign as `b`. -/
noncomputable def gammaBTilde (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  (gammaTX1 μ₁ μ₂ + gammaTX2 μ₁ μ₂) / 2

/-- Definitional equation for `gammaBTilde`. -/
theorem gammaBTilde_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    gammaBTilde μ₁ μ₂ = (gammaTX1 μ₁ μ₂ + gammaTX2 μ₁ μ₂) / 2 := by rfl

/-- Step 3 observational functional `φ_n^{(1)}` in domain 1. -/
noncomputable def gammaPhi1 (μ₁ μ₂ : Measure (ℝ × ℝ)) (n : ℕ) : ℝ := by
  classical
  exact
    let r := gammaStep1Ratio μ₁ μ₂
    let aPlusB := gammaATilde μ₁ μ₂ + gammaBTilde μ₁ μ₂
    if Odd n then ∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (r * p.1 - 2 * p.2) ∂μ₁
    else (∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (r * p.1 - 2 * p.2) ∂μ₁) -
      ((n : ℝ) - 1) * aPlusB * (∫ p : ℝ × ℝ, p.1 ^ (n - 2) ∂μ₁)

/-- Step 3 observational functional `φ_n^{(2)}` in domain 2. -/
noncomputable def gammaPhi2 (μ₁ μ₂ : Measure (ℝ × ℝ)) (n : ℕ) : ℝ := by
  classical
  exact
    let r := gammaStep1Ratio μ₁ μ₂
    let bMinusA := gammaBTilde μ₁ μ₂ - gammaATilde μ₁ μ₂
    if Odd n then ∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (r * p.1 - 2 * p.2) ∂μ₂
    else (∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (r * p.1 - 2 * p.2) ∂μ₂) -
      ((n : ℝ) - 1) * bMinusA * (∫ p : ℝ × ℝ, p.1 ^ (n - 2) ∂μ₂)

/-- Step 4 observational functional `ψ_j^{(1)}` at order `n` in domain 1. -/
noncomputable def gammaPsi1 (μ₁ μ₂ : Measure (ℝ × ℝ)) (n j : ℕ) : ℝ := by
  classical
  exact
    let r := gammaStep1Ratio μ₁ μ₂
    let aPlusB := gammaATilde μ₁ μ₂ + gammaBTilde μ₁ μ₂
    if Odd n then ∫ p : ℝ × ℝ, p.1 ^ (n - j) * (r * p.1 - 2 * p.2) ^ j ∂μ₁
    else (∫ p : ℝ × ℝ, (r * p.1 - 2 * p.2) ^ (n - j) * p.1 ^ j ∂μ₁) -
      ((n : ℝ) - 1) * aPlusB * (∫ p : ℝ × ℝ, (r * p.1 - 2 * p.2) ^ (n - 2) ∂μ₁)

/-- Step 4 observational functional `ψ_j^{(2)}` at order `n` in domain 2. -/
noncomputable def gammaPsi2 (μ₁ μ₂ : Measure (ℝ × ℝ)) (n j : ℕ) : ℝ := by
  classical
  exact
    let r := gammaStep1Ratio μ₁ μ₂
    let bMinusA := gammaBTilde μ₁ μ₂ - gammaATilde μ₁ μ₂
    if Odd n then ∫ p : ℝ × ℝ, p.1 ^ (n - j) * (r * p.1 - 2 * p.2) ^ j ∂μ₂
    else (∫ p : ℝ × ℝ, (r * p.1 - 2 * p.2) ^ (n - j) * p.1 ^ j ∂μ₂) -
      ((n : ℝ) - 1) * bMinusA * (∫ p : ℝ × ℝ, (r * p.1 - 2 * p.2) ^ (n - 2) ∂μ₂)

/-- Repaired Algorithm 3 (`alg:case 3`) recovering the causal effect `β` from two observational
distributions `(μ₁, μ₂)` under `F = {.gamma}`, incorporating early exit `r / 2` when `b̃ = 0`,
root order `l = n* - 2` when `n*` is even, and `sign(ã)` in Case 1. -/
noncomputable def algCase3 (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ := by
  classical
  exact
    let r := gammaStep1Ratio μ₁ μ₂
    let aT := gammaATilde μ₁ μ₂
    let bT := gammaBTilde μ₁ μ₂
    if bT = 0 then r / 2
    else if h : ∃ n : ℕ, 3 ≤ n ∧ (gammaPhi1 μ₁ μ₂ n ≠ 0 ∨ gammaPhi2 μ₁ μ₂ n ≠ 0) then
      let nStar := Nat.find h
      if gammaPhi1 μ₁ μ₂ nStar - gammaPhi2 μ₁ μ₂ nStar ≠ 0 then
        let j := if Odd nStar then 3 else 1
        let l := if Odd nStar then 2 else nStar - 2
        let aSign := if 0 < aT then (1 : ℝ) else -1
        let aVal := aSign *
          |((gammaPsi1 μ₁ μ₂ nStar j - gammaPsi2 μ₁ μ₂ nStar j) /
            (gammaPhi1 μ₁ μ₂ nStar - gammaPhi2 μ₁ μ₂ nStar))| ^ ((l : ℝ)⁻¹)
        let rTilde := (r - aVal) / 2
        rTilde - crossRatio (μ₁.map fun p ↦ (rTilde * p.1 - p.2, p.1))
      else
        let j := if Odd nStar then 2 else 1
        let l := if Odd nStar then 1 else nStar - 2
        let bSign := if 0 < bT then (1 : ℝ) else -1
        let bVal := bSign *
          |((gammaPsi1 μ₁ μ₂ nStar j + gammaPsi2 μ₁ μ₂ nStar j) /
            (gammaPhi1 μ₁ μ₂ nStar + gammaPhi2 μ₁ μ₂ nStar))| ^ ((l : ℝ)⁻¹)
        (r - bVal) / 2
    else 0

/-- Evaluates `gammaPhi1` when `n` is odd. -/
theorem gammaPhi1_of_odd {μ₁ μ₂ : Measure (ℝ × ℝ)} {n : ℕ} (hn : Odd n) :
    gammaPhi1 μ₁ μ₂ n =
      ∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ∂μ₁ := by
  classical
  rw [gammaPhi1]
  simp only [hn, ↓reduceIte]

/-- Evaluates `gammaPhi1` when `n` is not odd (even). -/
theorem gammaPhi1_of_not_odd {μ₁ μ₂ : Measure (ℝ × ℝ)} {n : ℕ} (hn : ¬ Odd n) :
    gammaPhi1 μ₁ μ₂ n =
      (∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ∂μ₁) -
        ((n : ℝ) - 1) * (gammaATilde μ₁ μ₂ + gammaBTilde μ₁ μ₂) *
          (∫ p : ℝ × ℝ, p.1 ^ (n - 2) ∂μ₁) := by
  classical
  rw [gammaPhi1]
  simp only [hn, ↓reduceIte]

/-- Evaluates `gammaPhi2` when `n` is odd. -/
theorem gammaPhi2_of_odd {μ₁ μ₂ : Measure (ℝ × ℝ)} {n : ℕ} (hn : Odd n) :
    gammaPhi2 μ₁ μ₂ n =
      ∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ∂μ₂ := by
  classical
  rw [gammaPhi2]
  simp only [hn, ↓reduceIte]

/-- Evaluates `gammaPhi2` when `n` is not odd (even). -/
theorem gammaPhi2_of_not_odd {μ₁ μ₂ : Measure (ℝ × ℝ)} {n : ℕ} (hn : ¬ Odd n) :
    gammaPhi2 μ₁ μ₂ n =
      (∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ∂μ₂) -
        ((n : ℝ) - 1) * (gammaBTilde μ₁ μ₂ - gammaATilde μ₁ μ₂) *
          (∫ p : ℝ × ℝ, p.1 ^ (n - 2) ∂μ₂) := by
  classical
  rw [gammaPhi2]
  simp only [hn, ↓reduceIte]

/-- Evaluates `gammaPsi1` when `n` is odd. -/
theorem gammaPsi1_of_odd {μ₁ μ₂ : Measure (ℝ × ℝ)} {n j : ℕ} (hn : Odd n) :
    gammaPsi1 μ₁ μ₂ n j =
      ∫ p : ℝ × ℝ, p.1 ^ (n - j) * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ^ j ∂μ₁ := by
  classical
  rw [gammaPsi1]
  simp only [hn, ↓reduceIte]

/-- Evaluates `gammaPsi1` when `n` is not odd (even). -/
theorem gammaPsi1_of_not_odd {μ₁ μ₂ : Measure (ℝ × ℝ)} {n j : ℕ} (hn : ¬ Odd n) :
    gammaPsi1 μ₁ μ₂ n j =
      (∫ p : ℝ × ℝ, (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ^ (n - j) * p.1 ^ j ∂μ₁) -
        ((n : ℝ) - 1) * (gammaATilde μ₁ μ₂ + gammaBTilde μ₁ μ₂) *
          (∫ p : ℝ × ℝ, (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ^ (n - 2) ∂μ₁) := by
  classical
  rw [gammaPsi1]
  simp only [hn, ↓reduceIte]

/-- Evaluates `gammaPsi2` when `n` is odd. -/
theorem gammaPsi2_of_odd {μ₁ μ₂ : Measure (ℝ × ℝ)} {n j : ℕ} (hn : Odd n) :
    gammaPsi2 μ₁ μ₂ n j =
      ∫ p : ℝ × ℝ, p.1 ^ (n - j) * (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ^ j ∂μ₂ := by
  classical
  rw [gammaPsi2]
  simp only [hn, ↓reduceIte]

/-- Evaluates `gammaPsi2` when `n` is not odd (even). -/
theorem gammaPsi2_of_not_odd {μ₁ μ₂ : Measure (ℝ × ℝ)} {n j : ℕ} (hn : ¬ Odd n) :
    gammaPsi2 μ₁ μ₂ n j =
      (∫ p : ℝ × ℝ, (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ^ (n - j) * p.1 ^ j ∂μ₂) -
        ((n : ℝ) - 1) * (gammaBTilde μ₁ μ₂ - gammaATilde μ₁ μ₂) *
          (∫ p : ℝ × ℝ, (gammaStep1Ratio μ₁ μ₂ * p.1 - 2 * p.2) ^ (n - 2) ∂μ₂) := by
  classical
  rw [gammaPsi2]
  simp only [hn, ↓reduceIte]

/-- Early-exit branch of `algCase3`: whenever `gammaBTilde μ₁ μ₂ = 0`, `algCase3 μ₁ μ₂` returns
`gammaStep1Ratio μ₁ μ₂ / 2`. -/
theorem algCase3_eq_of_gammaBTilde_eq_zero {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (hbT : gammaBTilde μ₁ μ₂ = 0) :
    algCase3 μ₁ μ₂ = gammaStep1Ratio μ₁ μ₂ / 2 := by
  classical
  rw [algCase3]
  simp only [hbT, ↓reduceIte]

end ObservationalFunctionals

/-! ### Private algebraic, independence, and odd-moment vanishing helpers -/

section Helpers

private lemma gammaATilde_add_gammaBTilde (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    gammaATilde μ₁ μ₂ + gammaBTilde μ₁ μ₂ = gammaTX1 μ₁ μ₂ := by
  rw [gammaATilde_def, gammaBTilde_def]; ring

private lemma gammaBTilde_sub_gammaATilde (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    gammaBTilde μ₁ μ₂ - gammaATilde μ₁ μ₂ = gammaTX2 μ₁ μ₂ := by
  rw [gammaATilde_def, gammaBTilde_def]; ring

private lemma abs_pow_rpow_inv {x : ℝ} {l : ℕ} (hl : l ≠ 0) :
    |x ^ l| ^ ((l : ℝ)⁻¹) = |x| := by
  rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hl), Real.rpow_one]

private lemma sign_mul_abs_of_mul_pos {x y c : ℝ} (hc : 0 < c) (hx : x ≠ 0) (hy : y = x * c) :
    (if 0 < y then (1 : ℝ) else -1) * |x| = x := by
  split_ifs with hpos
  · rw [hy, mul_pos_iff_of_pos_right hc] at hpos
    rw [abs_of_pos hpos, one_mul]
  · rw [hy, mul_pos_iff_of_pos_right hc] at hpos
    have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
    rw [abs_of_neg hneg]; ring

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma identDistrib_pow_integral_eq {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {P : Measure Ω₁} {Q : Measure Ω₂} (hXY : IdentDistrib X Y P Q) (k : ℕ) :
    ∫ ω, X ω ^ k ∂P = ∫ ω', Y ω' ^ k ∂Q :=
  (hXY.comp (measurable_id.pow_const k)).integral_eq

private lemma indepFun_pair_of_iIndepFun3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V W : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V) (hWm : Measurable W)
    (hindep : iIndepFun ![U, V, W] P) {g : ℝ → ℝ → ℝ}
    (hg : Measurable (fun p : ℝ × ℝ ↦ g p.1 p.2)) :
    (fun ω ↦ g (U ω) (V ω)) ⟂ᵢ[P] W := by
  let S : Finset (Fin 3) := {0, 1}
  let T : Finset (Fin 3) := {2}
  have hmeas : ∀ i : Fin 3, Measurable (![U, V, W] i) := fun i ↦ by fin_cases i <;> assumption
  have hfin := hindep.indepFun_finset S T (by decide) hmeas
  let i₀ : S := ⟨0, by decide⟩
  let i₁ : S := ⟨1, by decide⟩
  let i₂ : T := ⟨2, by decide⟩
  have hm₁ : Measurable (fun x : S → ℝ ↦ g (x i₀) (x i₁)) := by
    change Measurable ((fun p : ℝ × ℝ ↦ g p.1 p.2) ∘ fun x : S → ℝ ↦ (x i₀, x i₁))
    exact hg.comp ((measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁))
  have h1 : (fun ω ↦ g (U ω) (V ω)) =
      (fun x : S → ℝ ↦ g (x i₀) (x i₁)) ∘ fun a (i : S) ↦ ![U, V, W] i.1 a := rfl
  have h2 : W = (fun f : T → ℝ ↦ f i₂) ∘ fun a (i : T) ↦ ![U, V, W] i.1 a := rfl
  rw [h1, h2]
  exact hfin.comp hm₁ (measurable_pi_apply i₂)

private lemma memLp_two_pow_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : Measurable X) (hX : (0 : ℝ) ∈ interior (integrableExpSet X P)) (p : ℕ) :
    MemLp (fun ω ↦ X ω ^ p) 2 P :=
  (memLp_two_iff_integrable_sq (hXm.pow_const p).aestronglyMeasurable).mpr
    (by simpa [pow_mul] using integrable_pow_of_zero_mem_interior_integrableExpSet hX (p * 2))

private lemma integrable_pow_mul_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P)) (p q : ℕ) :
    Integrable (fun ω ↦ U ω ^ p * V ω ^ q) P :=
  (memLp_two_pow_of_exp hUm hU p).integrable_mul (memLp_two_pow_of_exp hVm hV q)

private lemma integral_pow_mul_pow_eq_zero_of_odd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hUm : Measurable U) (hVm : Measurable V) (hind : U ⟂ᵢ[P] V)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P))
    (hmeanU : ∫ ω, U ω ∂P = 0) (hmeanV : ∫ ω, V ω ∂P = 0)
    {n p q : ℕ} (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant U j P = 0)
    (hvanV : ∀ j : ℕ, 3 ≤ j → j < n → cumulant V j P = 0)
    (hodd : Odd (p + q)) (hpn : p < n) (hqn : q < n) :
    ∫ ω, U ω ^ p * V ω ^ q ∂P = 0 := by
  have hind_pq : (fun ω ↦ U ω ^ p) ⟂ᵢ[P] (fun ω ↦ V ω ^ q) :=
    hind.comp (measurable_id.pow_const p) (measurable_id.pow_const q)
  rw [hind_pq.integral_fun_mul_eq_mul_integral (hUm.pow_const p).aestronglyMeasurable
    (hVm.pow_const q).aestronglyMeasurable]
  rcases Nat.even_or_odd p with hpe | hpo
  · have hqo : Odd q := by
      by_contra hqn_odd
      exact (Nat.not_even_iff_odd.mpr hodd) (hpe.add (Nat.not_odd_iff_even.mp hqn_odd))
    rw [integral_pow_eq_zero_of_odd_of_forall_cumulant_eq_zero hV hmeanV hqo
      (fun j hj3 hjq ↦ hvanV j hj3 (hjq.trans_lt hqn)), mul_zero]
  · rw [integral_pow_eq_zero_of_odd_of_forall_cumulant_eq_zero hU hmeanU hpo
      (fun j hj3 hjp ↦ hvanU j hj3 (hjp.trans_lt hpn)), zero_mul]

private lemma integral_add_pow_mul_linear_pow_expand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P)) (cU cV : ℝ) (m k : ℕ) :
    ∫ ω, (U ω + V ω) ^ m * (cU * U ω + cV * V ω) ^ k ∂P =
      ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (k + 1),
        ((m.choose p.1 : ℝ) * (k.choose p.2 : ℝ) * cU ^ p.2 * cV ^ (k - p.2)) *
          ∫ ω, U ω ^ (p.1 + p.2) * V ω ^ (m - p.1 + (k - p.2)) ∂P := by
  let term : ℕ × ℕ → Ω → ℝ := fun p ω ↦
    ((m.choose p.1 : ℝ) * (k.choose p.2 : ℝ) * cU ^ p.2 * cV ^ (k - p.2)) *
      (U ω ^ (p.1 + p.2) * V ω ^ (m - p.1 + (k - p.2)))
  have hint : ∀ p ∈ Finset.range (m + 1) ×ˢ Finset.range (k + 1), Integrable (term p) P :=
    fun p _ ↦ (integrable_pow_mul_pow hUm hVm hU hV (p.1 + p.2) (m - p.1 + (k - p.2))).const_mul _
  have heq : (fun ω ↦ (U ω + V ω) ^ m * (cU * U ω + cV * V ω) ^ k) =
      fun ω ↦ ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (k + 1), term p ω := by
    ext ω
    rw [Finset.sum_product' (s := Finset.range (m + 1)) (t := Finset.range (k + 1))
      (f := fun i j ↦ term (i, j) ω), add_pow, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [term]
    rw [mul_pow, pow_add, pow_add]
    ring
  rw [heq, integral_sum_finset _ term hint]
  refine Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _

private lemma integral_add_pow_mul_linear_pow_eq_zero_of_odd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hUm : Measurable U) (hVm : Measurable V) (hind : U ⟂ᵢ[P] V)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P))
    (hmeanU : ∫ ω, U ω ∂P = 0) (hmeanV : ∫ ω, V ω ∂P = 0)
    {n m k : ℕ} (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant U j P = 0)
    (hvanV : ∀ j : ℕ, 3 ≤ j → j < n → cumulant V j P = 0)
    (cU cV : ℝ) (hodd : Odd (m + k)) (hmn : m + k < n) :
    ∫ ω, (U ω + V ω) ^ m * (cU * U ω + cV * V ω) ^ k ∂P = 0 := by
  rw [integral_add_pow_mul_linear_pow_expand hUm hVm hU hV cU cV m k]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have hodd_sum : Odd ((p.1 + p.2) + (m - p.1 + (k - p.2))) := by
    rw [show (p.1 + p.2) + (m - p.1 + (k - p.2)) = m + k by omega]; exact hodd
  rw [integral_pow_mul_pow_eq_zero_of_odd hUm hVm hind hU hV hmeanU hmeanV hvanU hvanV
    hodd_sum (by omega) (by omega), mul_zero]

private lemma integral_add_pow_mul_linear_pow_of_odd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hUm : Measurable U) (hVm : Measurable V) (hind : U ⟂ᵢ[P] V)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P))
    (hmeanU : ∫ ω, U ω ∂P = 0) (hmeanV : ∫ ω, V ω ∂P = 0)
    {n : ℕ} (k : ℕ) (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant U j P = 0)
    (hvanV : ∀ j : ℕ, 3 ≤ j → j < n → cumulant V j P = 0)
    (cU cV : ℝ) (hn_odd : Odd n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∫ ω, (U ω + V ω) ^ (n - k) * (cU * U ω + cV * V ω) ^ k ∂P =
      cU ^ k * (∫ ω, U ω ^ n ∂P) + cV ^ k * (∫ ω, V ω ^ n ∂P) := by
  classical
  rw [integral_add_pow_mul_linear_pow_expand hUm hVm hU hV cU cV (n - k) k]
  let S := Finset.range (n - k + 1) ×ˢ Finset.range (k + 1)
  have hp₁ : (n - k, k) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩
  have hp₂ : (0, 0) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩
  have hp₁₂ : ((n - k, k) : ℕ × ℕ) ≠ (0, 0) := fun h ↦ by
    have : k = 0 := congrArg Prod.snd h
    omega
  rw [← Finset.add_sum_erase S _ hp₁,
    Finset.sum_eq_single_of_mem (0, 0) (Finset.mem_erase.mpr ⟨hp₁₂.symm, hp₂⟩)]
  · simp [show n - k + k = n by omega]
  · intro p hp hne
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have hlt1 : p.1 + p.2 < n := by
      by_contra hge; exact hp.1 (Prod.ext (by omega) (by omega))
    have hlt2 : n - k - p.1 + (k - p.2) < n := by
      by_contra hge; exact hne (Prod.ext (by omega) (by omega))
    have hodd_sum : Odd ((p.1 + p.2) + (n - k - p.1 + (k - p.2))) := by
      rw [show (p.1 + p.2) + (n - k - p.1 + (k - p.2)) = n by omega]; exact hn_odd
    rw [integral_pow_mul_pow_eq_zero_of_odd hUm hVm hind hU hV hmeanU hmeanV hvanU hvanV
      hodd_sum hlt1 hlt2, mul_zero]

private lemma integrable_and_integral_noise_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V W : Ω → ℝ}
    (hUm : Measurable U) (hVm : Measurable V) (hWm : Measurable W)
    (hindep : iIndepFun ![U, V, W] P)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P))
    (hW : (0 : ℝ) ∈ interior (integrableExpSet W P))
    (cU cV : ℝ) (p q r : ℕ) :
    Integrable (fun ω ↦ (U ω + V ω) ^ p * (cU * U ω + cV * V ω) ^ q * W ω ^ r) P ∧
      ∫ ω, (U ω + V ω) ^ p * (cU * U ω + cV * V ω) ^ q * W ω ^ r ∂P =
        (∫ ω, (U ω + V ω) ^ p * (cU * U ω + cV * V ω) ^ q ∂P) * ∫ ω, W ω ^ r ∂P := by
  have hindUV : U ⟂ᵢ[P] V := hindep.indepFun (i := 0) (j := 1) (by decide)
  have hT_int := hindUV.zero_mem_interior_integrableExpSet_add hU hV
  have hA_ind : (fun ω ↦ cU * U ω) ⟂ᵢ[P] (fun ω ↦ cV * V ω) :=
    hindUV.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hA_int := hA_ind.zero_mem_interior_integrableExpSet_add
    (zero_mem_interior_integrableExpSet_const_mul hU cU)
    (zero_mem_interior_integrableExpSet_const_mul hV cV)
  have h_int_uv : Integrable (fun ω ↦ (U ω + V ω) ^ p * (cU * U ω + cV * V ω) ^ q) P :=
    integrable_pow_mul_pow (hUm.add hVm)
      ((measurable_const.mul hUm).add (measurable_const.mul hVm)) hT_int hA_int p q
  have h_int_w := integrable_pow_of_zero_mem_interior_integrableExpSet hW r
  have hind_r : (fun ω ↦ (U ω + V ω) ^ p * (cU * U ω + cV * V ω) ^ q) ⟂ᵢ[P]
      (fun ω ↦ W ω ^ r) :=
    (indepFun_pair_of_iIndepFun3 hUm hVm hWm hindep (g := fun u v ↦
      (u + v) ^ p * (cU * u + cV * v) ^ q) (by fun_prop)).comp
        measurable_id (measurable_id.pow_const r)
  exact ⟨hind_r.integrable_mul h_int_uv h_int_w,
    hind_r.integral_fun_mul_eq_mul_integral (((hUm.add hVm).pow_const p).mul
      (((measurable_const.mul hUm).add (measurable_const.mul hVm)).pow_const
        q)).aestronglyMeasurable (hWm.pow_const r).aestronglyMeasurable⟩

private lemma integral_add_pow_mul_add_noise_sq_of_odd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V W : Ω → ℝ}
    (hUm : Measurable U) (hVm : Measurable V) (hWm : Measurable W)
    (hindep : iIndepFun ![U, V, W] P)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P))
    (hW : (0 : ℝ) ∈ interior (integrableExpSet W P))
    (hmeanU : ∫ ω, U ω ∂P = 0) (hmeanV : ∫ ω, V ω ∂P = 0) (hmeanW : ∫ ω, W ω ∂P = 0)
    (cU cV cW : ℝ) {n : ℕ} (hn : 3 ≤ n) (hn_odd : Odd n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant U j P = 0)
    (hvanV : ∀ j : ℕ, 3 ≤ j → j < n → cumulant V j P = 0) :
    ∫ ω, (U ω + V ω) ^ (n - 2) * (cU * U ω + cV * V ω + cW * W ω) ^ 2 ∂P =
      cU ^ 2 * (∫ ω, U ω ^ n ∂P) + cV ^ 2 * (∫ ω, V ω ^ n ∂P) := by
  have hindUV : U ⟂ᵢ[P] V := hindep.indepFun (i := 0) (j := 1) (by decide)
  have h1 := integrable_and_integral_noise_mul hUm hVm hWm hindep hU hV hW cU cV (n - 2) 2 0
  have h2 := integrable_and_integral_noise_mul hUm hVm hWm hindep hU hV hW cU cV (n - 2) 1 1
  have h3 := integrable_and_integral_noise_mul hUm hVm hWm hindep hU hV hW cU cV (n - 2) 0 2
  let f₁ : Ω → ℝ := fun ω ↦ (U ω + V ω) ^ (n - 2) * (cU * U ω + cV * V ω) ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ (2 * cW) * ((U ω + V ω) ^ (n - 2) * (cU * U ω + cV * V ω) ^ 1 * W ω ^ 1)
  let f₃ : Ω → ℝ := fun ω ↦ (cW ^ 2) * ((U ω + V ω) ^ (n - 2) * (cU * U ω + cV * V ω) ^ 0 * W ω ^ 2)
  have hf₁ : Integrable f₁ P := by simpa only [f₁, pow_zero, mul_one] using h1.1
  have hf₂ : Integrable f₂ P := h2.1.const_mul _
  have hf₃ : Integrable f₃ P := h3.1.const_mul _
  have hf₂₃ : Integrable (fun ω ↦ f₂ ω + f₃ ω) P := hf₂.add hf₃
  have hexp : (fun ω ↦ (U ω + V ω) ^ (n - 2) * (cU * U ω + cV * V ω + cW * W ω) ^ 2) =
      fun ω ↦ f₁ ω + (f₂ ω + f₃ ω) := by ext ω; simp only [f₁, f₂, f₃]; ring
  rw [hexp, integral_add hf₁ hf₂₃, integral_add hf₂ hf₃]
  simp only [f₁, f₂, f₃, integral_const_mul]
  rw [h2.2, h3.2]
  have hm2_odd : Odd (n - 2 + 0) := by obtain ⟨k, rfl⟩ := hn_odd; exact ⟨k - 1, by omega⟩
  rw [integral_add_pow_mul_linear_pow_eq_zero_of_odd hUm hVm hindUV hU hV hmeanU hmeanV
      hvanU hvanV cU cV hm2_odd (by omega),
    integral_add_pow_mul_linear_pow_of_odd hUm hVm hindUV hU hV hmeanU hmeanV 2
      hvanU hvanV cU cV hn_odd (by decide) (by omega)]
  simp only [pow_one, hmeanW]
  ring

private lemma integral_add_pow_mul_add_noise_cube_of_odd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V W : Ω → ℝ}
    (hUm : Measurable U) (hVm : Measurable V) (hWm : Measurable W)
    (hindep : iIndepFun ![U, V, W] P)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P))
    (hW : (0 : ℝ) ∈ interior (integrableExpSet W P))
    (hmeanU : ∫ ω, U ω ∂P = 0) (hmeanV : ∫ ω, V ω ∂P = 0) (hmeanW : ∫ ω, W ω ∂P = 0)
    (cU cV cW : ℝ) {n : ℕ} (hn : 3 ≤ n) (hn_odd : Odd n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant U j P = 0)
    (hvanV : ∀ j : ℕ, 3 ≤ j → j < n → cumulant V j P = 0) :
    ∫ ω, (U ω + V ω) ^ (n - 3) * (cU * U ω + cV * V ω + cW * W ω) ^ 3 ∂P =
      cU ^ 3 * (∫ ω, U ω ^ n ∂P) + cV ^ 3 * (∫ ω, V ω ^ n ∂P) +
        cW ^ 3 * (∫ ω, (U ω + V ω) ^ (n - 3) ∂P) * (∫ ω, W ω ^ 3 ∂P) := by
  have hindUV : U ⟂ᵢ[P] V := hindep.indepFun (i := 0) (j := 1) (by decide)
  have h1 := integrable_and_integral_noise_mul hUm hVm hWm hindep hU hV hW cU cV (n - 3) 3 0
  have h2 := integrable_and_integral_noise_mul hUm hVm hWm hindep hU hV hW cU cV (n - 3) 2 1
  have h3 := integrable_and_integral_noise_mul hUm hVm hWm hindep hU hV hW cU cV (n - 3) 1 2
  have h4 := integrable_and_integral_noise_mul hUm hVm hWm hindep hU hV hW cU cV (n - 3) 0 3
  let f₁ : Ω → ℝ := fun ω ↦ (U ω + V ω) ^ (n - 3) * (cU * U ω + cV * V ω) ^ 3
  let f₂ : Ω → ℝ := fun ω ↦ (3 * cW) * ((U ω + V ω) ^ (n - 3) * (cU * U ω + cV * V ω) ^ 2 * W ω ^ 1)
  let f₃ : Ω → ℝ := fun ω ↦
    (3 * cW ^ 2) * ((U ω + V ω) ^ (n - 3) * (cU * U ω + cV * V ω) ^ 1 * W ω ^ 2)
  let f₄ : Ω → ℝ := fun ω ↦
    (cW ^ 3) * ((U ω + V ω) ^ (n - 3) * (cU * U ω + cV * V ω) ^ 0 * W ω ^ 3)
  have hf₁ : Integrable f₁ P := by simpa only [f₁, pow_zero, mul_one] using h1.1
  have hf₂ : Integrable f₂ P := h2.1.const_mul _
  have hf₃ : Integrable f₃ P := h3.1.const_mul _
  have hf₄ : Integrable f₄ P := h4.1.const_mul _
  have hf₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := hf₁.add hf₂
  have hf₃₄ : Integrable (fun ω ↦ f₃ ω + f₄ ω) P := hf₃.add hf₄
  have hexp : (fun ω ↦ (U ω + V ω) ^ (n - 3) * (cU * U ω + cV * V ω + cW * W ω) ^ 3) =
      fun ω ↦ (f₁ ω + f₂ ω) + (f₃ ω + f₄ ω) := by ext ω; simp only [f₁, f₂, f₃, f₄]; ring
  rw [hexp, integral_add hf₁₂ hf₃₄, integral_add hf₁ hf₂, integral_add hf₃ hf₄]
  simp only [f₁, f₂, f₃, f₄, integral_const_mul]
  rw [h2.2, h3.2, h4.2]
  have hm2_odd : Odd (n - 3 + 1) := by obtain ⟨k, rfl⟩ := hn_odd; exact ⟨k - 1, by omega⟩
  rw [integral_add_pow_mul_linear_pow_eq_zero_of_odd hUm hVm hindUV hU hV hmeanU hmeanV
      hvanU hvanV cU cV hm2_odd (by omega),
    integral_add_pow_mul_linear_pow_of_odd hUm hVm hindUV hU hV hmeanU hmeanV 3
      hvanU hvanV cU cV hn_odd (by decide) hn]
  simp only [pow_one, pow_zero, mul_one, hmeanW]
  ring

end Helpers

/-! ### Observational integration bridges and Steps 1–2 soundness -/

section Steps1And2

private lemma integral_obsDist_fst_pow_mul_lin_pow (M : ConfLinearSCM.{u}) (r : ℝ) (a b : ℕ) :
    ∫ p : ℝ × ℝ, p.1 ^ a * (r * p.1 - 2 * p.2) ^ b ∂M.obsDist =
      ∫ ω, M.T ω ^ a * (r * M.T ω - 2 * M.Y ω) ^ b ∂M.P :=
  M.integral_obsDist_eq (((measurable_fst.pow_const a).mul
    (((measurable_const.mul measurable_fst).sub
      (measurable_const.mul measurable_snd)).pow_const b)).aestronglyMeasurable)

private lemma integral_obsDist_lin_pow_mul_fst_pow (M : ConfLinearSCM.{u}) (r : ℝ) (a b : ℕ) :
    ∫ p : ℝ × ℝ, (r * p.1 - 2 * p.2) ^ a * p.1 ^ b ∂M.obsDist =
      ∫ ω, (r * M.T ω - 2 * M.Y ω) ^ a * M.T ω ^ b ∂M.P :=
  M.integral_obsDist_eq ((((measurable_const.mul measurable_fst).sub
    (measurable_const.mul measurable_snd)).pow_const a).mul
      (measurable_fst.pow_const b)).aestronglyMeasurable

private lemma obsDist_snd_mul_fst (M : ConfLinearSCM.{u}) :
    ∫ p : ℝ × ℝ, p.2 * p.1 ∂M.obsDist = ∫ ω, M.T ω * M.Y ω ∂M.P := by
  have heq : (fun p : ℝ × ℝ ↦ p.2 * p.1) = fun p : ℝ × ℝ ↦ p.1 ^ 1 * p.2 ^ 1 := by ext p; ring
  rw [heq, M.integral_mul_pow_eq_obsDist 1 1]
  simp only [pow_one]

private lemma obsDist_snd_mul_fst_sub (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hβ : M₁.β = M₂.β) :
    (∫ p : ℝ × ℝ, p.2 * p.1 ∂M₂.obsDist) - (∫ p : ℝ × ℝ, p.2 * p.1 ∂M₁.obsDist) =
      M₁.α * (M₂.γ - M₁.γ) * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P := by
  obtain ⟨hα_eq, _, hIdU, hIdT, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  rw [obsDist_snd_mul_fst M₁, obsDist_snd_mul_fst M₂, M₁.moment_mul_T_Y, M₂.moment_mul_T_Y,
    ← identDistrib_pow_integral_eq hIdU 2, ← identDistrib_pow_integral_eq hIdT 2, ← hα_eq, ← hβ]
  ring

/-- Soundness of Step 1 (`gammaStep1Ratio`): under `F = {.gamma}` with `α ≠ 0` and invariant `β`,
the observational ratio `(E[Y₂²] - E[Y₁²]) / (E[Y₂ T₂] - E[Y₁ T₁])` equals
`2 * M₁.β + M₁.γ / M₁.α + M₂.γ / M₁.α`. -/
theorem gammaStep1Ratio_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β) :
    gammaStep1Ratio M₁.obsDist M₂.obsDist = 2 * M₁.β + M₁.γ / M₁.α + M₂.γ / M₁.α := by
  obtain ⟨hα_eq, hγ_ne, hIdU, hIdT, hIdY⟩ :=
    (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  have hden := obsDist_snd_mul_fst_sub M₁ M₂ hF hβ
  have hnum : (∫ p : ℝ × ℝ, p.2 ^ 2 ∂M₂.obsDist) - (∫ p : ℝ × ℝ, p.2 ^ 2 ∂M₁.obsDist) =
      (M₂.γ - M₁.γ) * (2 * M₁.α * M₁.β + M₁.γ + M₂.γ) * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P := by
    rw [M₁.moment_Y_eq_obsDist 2, M₂.moment_Y_eq_obsDist 2, M₁.moment_sq_Y, M₂.moment_sq_Y,
      ← identDistrib_pow_integral_eq hIdU 2, ← identDistrib_pow_integral_eq hIdT 2,
      ← identDistrib_pow_integral_eq hIdY 2, ← hα_eq, ← hβ]
    ring
  rw [gammaStep1Ratio_def, hnum, hden]
  have hγ_sub : M₂.γ - M₁.γ ≠ 0 := sub_ne_zero.mpr hγ_ne.symm
  have hvarU : ∫ ω, M₁.εu ω ^ 2 ∂M₁.P ≠ 0 := M₁.var_pos_εu.ne'
  field_simp [hα, hγ_sub, hvarU]

private lemma linear_X1_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β) (ω : M₁.Ω) :
    gammaStep1Ratio M₁.obsDist M₂.obsDist * M₁.T ω - 2 * M₁.Y ω =
      (M₂.γ / M₁.α - M₁.γ / M₁.α) * (M₁.α * M₁.εu ω) +
        (M₁.γ / M₁.α + M₂.γ / M₁.α) * M₁.εt ω + (-2) * M₁.εy ω := by
  rw [gammaStep1Ratio_eq M₁ M₂ hF hα hβ, ConfLinearSCM.T_apply, M₁.Y_eq_noise]
  field_simp [hα]; ring

private lemma linear_X2_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β) (ω : M₂.Ω) :
    gammaStep1Ratio M₁.obsDist M₂.obsDist * M₂.T ω - 2 * M₂.Y ω =
      -(M₂.γ / M₁.α - M₁.γ / M₁.α) * (M₂.α * M₂.εu ω) +
        (M₁.γ / M₁.α + M₂.γ / M₁.α) * M₂.εt ω + (-2) * M₂.εy ω := by
  obtain ⟨hα_eq, _, _, _, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  rw [gammaStep1Ratio_eq M₁ M₂ hF hα hβ, ConfLinearSCM.T_apply, M₂.Y_eq_noise, ← hα_eq, ← hβ]
  field_simp [hα]; ring

private lemma gammaTX_single_aux (M : ConfLinearSCM.{u}) (r cU cV : ℝ)
    (hX : ∀ ω, r * M.T ω - 2 * M.Y ω = cU * (M.α * M.εu ω) + cV * M.εt ω + (-2) * M.εy ω) :
    ∫ p : ℝ × ℝ, p.1 * (r * p.1 - 2 * p.2) ∂M.obsDist =
      cU * (∫ ω, (M.α * M.εu ω) ^ 2 ∂M.P) + cV * (∫ ω, M.εt ω ^ 2 ∂M.P) := by
  have h1 : ∫ p : ℝ × ℝ, p.1 * (r * p.1 - 2 * p.2) ∂M.obsDist =
      ∫ ω, M.T ω * (r * M.T ω - 2 * M.Y ω) ∂M.P := by
    simpa only [pow_one] using integral_obsDist_fst_pow_mul_lin_pow M r 1 1
  have hpt : (fun ω ↦ M.T ω * (r * M.T ω - 2 * M.Y ω)) =
      fun ω ↦ (M.α * M.εu ω + 1 * M.εt ω + 0 * M.εy ω) *
        (cU * M.α * M.εu ω + cV * M.εt ω + (-2) * M.εy ω) := by
    ext ω; rw [hX ω, ConfLinearSCM.T_apply]; ring
  rw [h1, hpt, M.integral_mul_linear3 M.α 1 0 (cU * M.α) cV (-2)]
  simp_rw [mul_pow, integral_const_mul]
  ring

private lemma gammaTX1_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β) :
    gammaTX1 M₁.obsDist M₂.obsDist =
      (M₂.γ / M₁.α - M₁.γ / M₁.α) * (∫ ω, (M₁.α * M₁.εu ω) ^ 2 ∂M₁.P) +
        (M₁.γ / M₁.α + M₂.γ / M₁.α) * (∫ ω, M₁.εt ω ^ 2 ∂M₁.P) := by
  rw [gammaTX1_def]
  exact gammaTX_single_aux M₁ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
    (M₂.γ / M₁.α - M₁.γ / M₁.α) (M₁.γ / M₁.α + M₂.γ / M₁.α) (linear_X1_eq M₁ M₂ hF hα hβ)

private lemma gammaTX2_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β) :
    gammaTX2 M₁.obsDist M₂.obsDist =
      -(M₂.γ / M₁.α - M₁.γ / M₁.α) * (∫ ω, (M₁.α * M₁.εu ω) ^ 2 ∂M₁.P) +
        (M₁.γ / M₁.α + M₂.γ / M₁.α) * (∫ ω, M₁.εt ω ^ 2 ∂M₁.P) := by
  obtain ⟨hα_eq, _, hIdU, hIdT, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  rw [gammaTX2_def, gammaTX_single_aux M₂ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
    (-(M₂.γ / M₁.α - M₁.γ / M₁.α)) (M₁.γ / M₁.α + M₂.γ / M₁.α) (linear_X2_eq M₁ M₂ hF hα hβ)]
  simp_rw [mul_pow, integral_const_mul]
  rw [← identDistrib_pow_integral_eq hIdU 2, ← identDistrib_pow_integral_eq hIdT 2, ← hα_eq]

/-- Soundness of Step 2 (`gammaATilde`): `ã = (γ₂ / α - γ₁ / α) * E[(α ε_u)²]`. -/
theorem gammaATilde_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β) :
    gammaATilde M₁.obsDist M₂.obsDist =
      (M₂.γ / M₁.α - M₁.γ / M₁.α) * (∫ ω, (M₁.α * M₁.εu ω) ^ 2 ∂M₁.P) := by
  rw [gammaATilde_def, gammaTX1_eq M₁ M₂ hF hα hβ, gammaTX2_eq M₁ M₂ hF hα hβ]; ring

/-- Soundness of Step 2 (`gammaBTilde`): `b̃ = (γ₁ / α + γ₂ / α) * E[ε_t²]`. -/
theorem gammaBTilde_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β) :
    gammaBTilde M₁.obsDist M₂.obsDist =
      (M₁.γ / M₁.α + M₂.γ / M₁.α) * (∫ ω, M₁.εt ω ^ 2 ∂M₁.P) := by
  rw [gammaBTilde_def, gammaTX1_eq M₁ M₂ hF hα hβ, gammaTX2_eq M₁ M₂ hF hα hβ]; ring

end Steps1And2

/-! ### Step 3 (`gammaPhi_eq_cumulant`) and minimal non-vanishing order -/

section Step3

private lemma iIndepFun_rescaled (M : ConfLinearSCM.{u}) :
    iIndepFun ![fun ω ↦ M.α * M.εu ω, M.εt, M.εy] M.P := by
  have hcomp := M.indep.comp (fun (i : Fin 3) x ↦ ![M.α, 1, 1] i * x)
    (fun i ↦ measurable_const.mul measurable_id)
  convert hcomp using 1
  ext i ω
  fin_cases i <;> simp

private lemma zero_mem_interior_rescaled_εu (M : ConfLinearSCM.{u}) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ M.α * M.εu ω) M.P) :=
  zero_mem_interior_integrableExpSet_const_mul M.zero_mem_interior_integrableExpSet_εu M.α

private lemma mean_rescaled_εu (M : ConfLinearSCM.{u}) :
    ∫ ω, M.α * M.εu ω ∂M.P = 0 := by
  rw [integral_const_mul, M.mean_εu, mul_zero]

private lemma cumulant_T_eq_add (M : ConfLinearSCM.{u}) (j : ℕ) :
    cumulant M.T j M.P = cumulant (fun ω ↦ M.α * M.εu ω) j M.P + cumulant M.εt j M.P := by
  have hind : (fun ω ↦ M.α * M.εu ω) ⟂ᵢ[M.P] M.εt :=
    (iIndepFun_rescaled M).indepFun (i := 0) (j := 1) (by decide)
  rw [ConfLinearSCM.T_def]
  exact hind.cumulant_fun_add (zero_mem_interior_rescaled_εu M)
    M.zero_mem_interior_integrableExpSet_εt j

private lemma rescaled_a_ne_zero (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) :
    M₂.γ / M₁.α - M₁.γ / M₁.α ≠ 0 := by
  obtain ⟨_, hγ_ne, _, _, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  rw [sub_ne_zero]
  intro h
  apply hγ_ne
  have hmul := congrArg (· * M₁.α) h
  field_simp [hα] at hmul
  exact hmul.symm

private lemma lower_cumulants_transfer (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) {n : ℕ}
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n →
      cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M₁.εt j M₁.P = 0) :
    IdentDistrib (fun ω ↦ M₁.α * M₁.εu ω) (fun ω ↦ M₂.α * M₂.εu ω) M₁.P M₂.P ∧
      (∀ j : ℕ, 3 ≤ j → j < n → cumulant (fun ω ↦ M₂.α * M₂.εu ω) j M₂.P = 0) ∧
      (∀ j : ℕ, 3 ≤ j → j < n → cumulant M₂.εt j M₂.P = 0) := by
  obtain ⟨hα_eq, _, hIdU, hIdT, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  have hIdU' : IdentDistrib (fun ω ↦ M₁.α * M₁.εu ω) (fun ω ↦ M₂.α * M₂.εu ω) M₁.P M₂.P := by
    rw [← hα_eq]
    exact hIdU.comp (measurable_const.mul measurable_id)
  refine ⟨hIdU', fun j hj3 hjn ↦ ?_, fun j hj3 hjn ↦ ?_⟩
  · rw [← cumulant_congr_identDistrib hIdU' j]; exact hvanU j hj3 hjn
  · rw [← cumulant_congr_identDistrib hIdT j]; exact hvanT j hj3 hjn

private lemma gammaPhi_single_aux (M : ConfLinearSCM.{u}) (r cU cV : ℝ)
    (hX : ∀ ω, r * M.T ω - 2 * M.Y ω = cU * (M.α * M.εu ω) + cV * M.εt ω + (-2) * M.εy ω)
    {n : ℕ} (hn : 3 ≤ n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant (fun ω ↦ M.α * M.εu ω) j M.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M.εt j M.P = 0) :
    (if Odd n then ∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (r * p.1 - 2 * p.2) ∂M.obsDist
     else (∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (r * p.1 - 2 * p.2) ∂M.obsDist) -
       ((n : ℝ) - 1) * (∫ p : ℝ × ℝ, p.1 * (r * p.1 - 2 * p.2) ∂M.obsDist) *
         (∫ p : ℝ × ℝ, p.1 ^ (n - 2) ∂M.obsDist)) =
      cU * cumulant (fun ω ↦ M.α * M.εu ω) n M.P + cV * cumulant M.εt n M.P := by
  have hmU : Measurable (fun ω ↦ M.α * M.εu ω) := measurable_const.mul M.meas_εu
  have hcm := crossMoment_two_add_noise_sub_eq_cumulant hmU M.meas_εt M.meas_εy
    (iIndepFun_rescaled M) (zero_mem_interior_rescaled_εu M)
    M.zero_mem_interior_integrableExpSet_εt M.zero_mem_interior_integrableExpSet_εy
    (mean_rescaled_εu M) M.mean_εt M.mean_εy 1 1 cU cV (-2) hn hvanU hvanT
  have hT_eq : ∀ ω, (1 : ℝ) * (M.α * M.εu ω) + (1 : ℝ) * M.εt ω = M.T ω := fun ω ↦ by
    rw [ConfLinearSCM.T_apply]; ring
  simp_rw [hT_eq, ← hX, one_pow, mul_one] at hcm
  have hI1 : ∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (r * p.1 - 2 * p.2) ∂M.obsDist =
      ∫ ω, M.T ω ^ (n - 1) * (r * M.T ω - 2 * M.Y ω) ∂M.P := by
    simpa only [pow_one] using integral_obsDist_fst_pow_mul_lin_pow M r (n - 1) 1
  have hI2 : ∫ p : ℝ × ℝ, p.1 * (r * p.1 - 2 * p.2) ∂M.obsDist =
      ∫ ω, M.T ω * (r * M.T ω - 2 * M.Y ω) ∂M.P := by
    simpa only [pow_one] using integral_obsDist_fst_pow_mul_lin_pow M r 1 1
  rw [hI1, hI2, M.moment_T_eq_obsDist (n - 2)]
  split_ifs with hn_odd
  · obtain ⟨k, rfl⟩ := hn_odd
    have hm_odd : Odd (2 * k + 1 - 2) := ⟨k - 1, by omega⟩
    have hvan_T : ∀ j : ℕ, 3 ≤ j → j ≤ 2 * k + 1 - 2 → cumulant M.T j M.P = 0 := fun j hj3 hjm ↦ by
      rw [cumulant_T_eq_add, hvanU j hj3 (by omega), hvanT j hj3 (by omega), add_zero]
    have hT0 := integral_pow_eq_zero_of_odd_of_forall_cumulant_eq_zero
      M.zero_mem_interior_integrableExpSet_T M.mean_T hm_odd hvan_T
    rw [hT0, mul_zero, sub_zero] at hcm
    exact hcm
  · exact hcm

/-- Soundness of Step 3 (`gammaPhi1`, `gammaPhi2`): when lower-order cumulants (`3 ≤ j < n`) of
both `α * ε_u` and `ε_t` vanish, `φ_n^{(1)} = a * κ_n(α ε_u) + b * κ_n(ε_t)` and
`φ_n^{(2)} = -a * κ_n(α ε_u) + b * κ_n(ε_t)`. -/
theorem gammaPhi_eq_cumulant (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β)
    {n : ℕ} (hn : 3 ≤ n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n →
      cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M₁.εt j M₁.P = 0) :
    gammaPhi1 M₁.obsDist M₂.obsDist n =
      (M₂.γ / M₁.α - M₁.γ / M₁.α) * cumulant (fun ω ↦ M₁.α * M₁.εu ω) n M₁.P +
        (M₁.γ / M₁.α + M₂.γ / M₁.α) * cumulant M₁.εt n M₁.P ∧
    gammaPhi2 M₁.obsDist M₂.obsDist n =
      -(M₂.γ / M₁.α - M₁.γ / M₁.α) * cumulant (fun ω ↦ M₁.α * M₁.εu ω) n M₁.P +
        (M₁.γ / M₁.α + M₂.γ / M₁.α) * cumulant M₁.εt n M₁.P := by
  classical
  obtain ⟨_, _, _, hIdT, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  obtain ⟨hIdU', hvanU₂, hvanT₂⟩ := lower_cumulants_transfer M₁ M₂ hF hvanU hvanT
  constructor
  · have h1 := gammaPhi_single_aux M₁ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
      (M₂.γ / M₁.α - M₁.γ / M₁.α) (M₁.γ / M₁.α + M₂.γ / M₁.α)
      (linear_X1_eq M₁ M₂ hF hα hβ) hn hvanU hvanT
    simpa only [gammaPhi1, gammaATilde_add_gammaBTilde, gammaTX1_def] using h1
  · have h2 := gammaPhi_single_aux M₂ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
      (-(M₂.γ / M₁.α - M₁.γ / M₁.α)) (M₁.γ / M₁.α + M₂.γ / M₁.α)
      (linear_X2_eq M₁ M₂ hF hα hβ) hn hvanU₂ hvanT₂
    rw [← cumulant_congr_identDistrib hIdU' n, ← cumulant_congr_identDistrib hIdT n] at h2
    simpa only [gammaPhi2, gammaBTilde_sub_gammaATilde, gammaTX2_def] using h2

private lemma vanishing_cumulants_lt_nStar (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β)
    (hb : M₁.γ / M₁.α + M₂.γ / M₁.α ≠ 0) {nStar : ℕ}
    (hmin : ∀ m : ℕ, 3 ≤ m → m < nStar →
      gammaPhi1 M₁.obsDist M₂.obsDist m = 0 ∧ gammaPhi2 M₁.obsDist M₂.obsDist m = 0) :
    ∀ j : ℕ, 3 ≤ j → j < nStar →
      cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0 ∧ cumulant M₁.εt j M₁.P = 0 := by
  have ha := rescaled_a_ne_zero M₁ M₂ hF hα
  intro j hj3 hjn
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hphi := gammaPhi_eq_cumulant M₁ M₂ hF hα hβ hj3
      (fun k hk3 hkj ↦ (ih k hkj hk3 (hkj.trans hjn)).1)
      (fun k hk3 hkj ↦ (ih k hkj hk3 (hkj.trans hjn)).2)
    obtain ⟨h01, h02⟩ := hmin j hj3 hjn
    rw [h01] at hphi; rw [h02] at hphi
    have hsub : 2 * (M₂.γ / M₁.α - M₁.γ / M₁.α) *
        cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0 := by linarith [hphi.1, hphi.2]
    have hadd : 2 * (M₁.γ / M₁.α + M₂.γ / M₁.α) * cumulant M₁.εt j M₁.P = 0 := by
      linarith [hphi.1, hphi.2]
    exact ⟨(mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero ha),
      (mul_eq_zero.mp hadd).resolve_left (mul_ne_zero two_ne_zero hb)⟩

private lemma exists_gammaPhi_ne_zero (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β)
    (hb : M₁.γ / M₁.α + M₂.γ / M₁.α ≠ 0) (hng : HasNonGaussianMoment M₁.εt M₁.P) :
    ∃ n : ℕ, 3 ≤ n ∧ (gammaPhi1 M₁.obsDist M₂.obsDist n ≠ 0 ∨
      gammaPhi2 M₁.obsDist M₂.obsDist n ≠ 0) := by
  classical
  have ha := rescaled_a_ne_zero M₁ M₂ hF hα
  obtain ⟨m, hm3, hm_ne⟩ := (hasNonGaussianMoment_iff_exists_cumulant_ne_zero
    M₁.zero_mem_interior_integrableExpSet_εt M₁.mean_εt).mp hng
  have hex : ∃ n : ℕ, 3 ≤ n ∧
      (cumulant (fun ω ↦ M₁.α * M₁.εu ω) n M₁.P ≠ 0 ∨ cumulant M₁.εt n M₁.P ≠ 0) :=
    ⟨m, hm3, Or.inr hm_ne⟩
  let n₀ := Nat.find hex
  have hn₀_spec := Nat.find_spec hex
  have hvanU : ∀ j : ℕ, 3 ≤ j → j < n₀ → cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0 :=
    fun j hj3 hjn ↦ by by_contra hcon; exact Nat.find_min hex hjn ⟨hj3, Or.inl hcon⟩
  have hvanT : ∀ j : ℕ, 3 ≤ j → j < n₀ → cumulant M₁.εt j M₁.P = 0 :=
    fun j hj3 hjn ↦ by by_contra hcon; exact Nat.find_min hex hjn ⟨hj3, Or.inr hcon⟩
  have hphi := gammaPhi_eq_cumulant M₁ M₂ hF hα hβ hn₀_spec.1 hvanU hvanT
  refine ⟨n₀, hn₀_spec.1, ?_⟩
  by_contra hzero
  rw [not_or] at hzero
  obtain ⟨h1, h2⟩ := hzero
  rw [not_ne_iff] at h1 h2
  rw [h1] at hphi; rw [h2] at hphi
  have hsub : 2 * (M₂.γ / M₁.α - M₁.γ / M₁.α) *
      cumulant (fun ω ↦ M₁.α * M₁.εu ω) n₀ M₁.P = 0 := by linarith [hphi.1, hphi.2]
  have hadd : 2 * (M₁.γ / M₁.α + M₂.γ / M₁.α) * cumulant M₁.εt n₀ M₁.P = 0 := by
    linarith [hphi.1, hphi.2]
  rcases hn₀_spec.2 with hU_ne | hT_ne
  · exact hU_ne ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero ha))
  · exact hT_ne ((mul_eq_zero.mp hadd).resolve_left (mul_ne_zero two_ne_zero hb))

end Step3

/-! ### Step 4 (`gammaPsi` formulas for odd and even `n*`) -/

section Step4

private lemma gammaPsi_odd_sq_single (M : ConfLinearSCM.{u}) (r cU cV : ℝ)
    (hX : ∀ ω, r * M.T ω - 2 * M.Y ω = cU * (M.α * M.εu ω) + cV * M.εt ω + (-2) * M.εy ω)
    {n : ℕ} (hn : 3 ≤ n) (hn_odd : Odd n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant (fun ω ↦ M.α * M.εu ω) j M.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M.εt j M.P = 0) :
    ∫ p : ℝ × ℝ, p.1 ^ (n - 2) * (r * p.1 - 2 * p.2) ^ 2 ∂M.obsDist =
      cU ^ 2 * (∫ ω, (M.α * M.εu ω) ^ n ∂M.P) + cV ^ 2 * (∫ ω, M.εt ω ^ n ∂M.P) := by
  have hmU : Measurable (fun ω ↦ M.α * M.εu ω) := measurable_const.mul M.meas_εu
  rw [integral_obsDist_fst_pow_mul_lin_pow]
  have hpt : (fun ω ↦ M.T ω ^ (n - 2) * (r * M.T ω - 2 * M.Y ω) ^ 2) =
      fun ω ↦ (M.α * M.εu ω + M.εt ω) ^ (n - 2) *
        (cU * (M.α * M.εu ω) + cV * M.εt ω + (-2) * M.εy ω) ^ 2 := by
    ext ω; rw [hX ω, ConfLinearSCM.T_apply]
  rw [hpt]
  exact integral_add_pow_mul_add_noise_sq_of_odd hmU M.meas_εt M.meas_εy (iIndepFun_rescaled M)
    (zero_mem_interior_rescaled_εu M) M.zero_mem_interior_integrableExpSet_εt
    M.zero_mem_interior_integrableExpSet_εy (mean_rescaled_εu M) M.mean_εt M.mean_εy
    cU cV (-2) hn hn_odd hvanU hvanT

private lemma gammaPsi_odd_cube_single (M : ConfLinearSCM.{u}) (r cU cV : ℝ)
    (hX : ∀ ω, r * M.T ω - 2 * M.Y ω = cU * (M.α * M.εu ω) + cV * M.εt ω + (-2) * M.εy ω)
    {n : ℕ} (hn : 3 ≤ n) (hn_odd : Odd n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant (fun ω ↦ M.α * M.εu ω) j M.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M.εt j M.P = 0) :
    ∫ p : ℝ × ℝ, p.1 ^ (n - 3) * (r * p.1 - 2 * p.2) ^ 3 ∂M.obsDist =
      cU ^ 3 * (∫ ω, (M.α * M.εu ω) ^ n ∂M.P) + cV ^ 3 * (∫ ω, M.εt ω ^ n ∂M.P) +
        (-2 : ℝ) ^ 3 * (∫ ω, M.T ω ^ (n - 3) ∂M.P) * (∫ ω, M.εy ω ^ 3 ∂M.P) := by
  have hmU : Measurable (fun ω ↦ M.α * M.εu ω) := measurable_const.mul M.meas_εu
  rw [integral_obsDist_fst_pow_mul_lin_pow]
  have hpt : (fun ω ↦ M.T ω ^ (n - 3) * (r * M.T ω - 2 * M.Y ω) ^ 3) =
      fun ω ↦ (M.α * M.εu ω + M.εt ω) ^ (n - 3) *
        (cU * (M.α * M.εu ω) + cV * M.εt ω + (-2) * M.εy ω) ^ 3 := by
    ext ω; rw [hX ω, ConfLinearSCM.T_apply]
  rw [hpt]
  simpa [ConfLinearSCM.T_apply] using integral_add_pow_mul_add_noise_cube_of_odd
    hmU M.meas_εt M.meas_εy (iIndepFun_rescaled M) (zero_mem_interior_rescaled_εu M)
    M.zero_mem_interior_integrableExpSet_εt M.zero_mem_interior_integrableExpSet_εy
    (mean_rescaled_εu M) M.mean_εt M.mean_εy cU cV (-2) hn hn_odd hvanU hvanT

/-- Soundness of Step 4 Case 1 for odd `n`: `ψ_3^{(1)} - ψ_3^{(2)} = 2 * a^3 * E[(α ε_u)^n]`. -/
theorem gammaPsi_odd_case1_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β)
    {n : ℕ} (hn : 3 ≤ n) (hn_odd : Odd n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n →
      cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M₁.εt j M₁.P = 0) :
    gammaPsi1 M₁.obsDist M₂.obsDist n 3 - gammaPsi2 M₁.obsDist M₂.obsDist n 3 =
      2 * (M₂.γ / M₁.α - M₁.γ / M₁.α) ^ 3 * (∫ ω, (M₁.α * M₁.εu ω) ^ n ∂M₁.P) := by
  classical
  obtain ⟨hα_eq, _, hIdU, hIdT, hIdY⟩ :=
    (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  obtain ⟨hIdU', hvanU₂, hvanT₂⟩ := lower_cumulants_transfer M₁ M₂ hF hvanU hvanT
  have hId_T := M₁.identDistrib_T_of_invariant M₂ hα_eq hIdU hIdT
  rw [gammaPsi1, gammaPsi2]
  simp only [hn_odd, ↓reduceIte]
  rw [gammaPsi_odd_cube_single M₁ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
      (M₂.γ / M₁.α - M₁.γ / M₁.α) (M₁.γ / M₁.α + M₂.γ / M₁.α)
      (linear_X1_eq M₁ M₂ hF hα hβ) hn hn_odd hvanU hvanT,
    gammaPsi_odd_cube_single M₂ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
      (-(M₂.γ / M₁.α - M₁.γ / M₁.α)) (M₁.γ / M₁.α + M₂.γ / M₁.α)
      (linear_X2_eq M₁ M₂ hF hα hβ) hn hn_odd hvanU₂ hvanT₂,
    ← identDistrib_pow_integral_eq hIdU' n, ← identDistrib_pow_integral_eq hIdT n,
    ← identDistrib_pow_integral_eq hId_T (n - 3), ← identDistrib_pow_integral_eq hIdY 3]
  ring

/-- Soundness of Step 4 Case 2 for odd `n`: when `κ_n(α ε_u) = 0` as well as all lower cumulants,
`ψ_2^{(1)} + ψ_2^{(2)} = 2 * b^2 * E[ε_t^n]`. -/
theorem gammaPsi_odd_case2_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β)
    {n : ℕ} (hn : 3 ≤ n) (hn_odd : Odd n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j ≤ n →
      cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M₁.εt j M₁.P = 0) :
    gammaPsi1 M₁.obsDist M₂.obsDist n 2 + gammaPsi2 M₁.obsDist M₂.obsDist n 2 =
      2 * (M₁.γ / M₁.α + M₂.γ / M₁.α) ^ 2 * (∫ ω, M₁.εt ω ^ n ∂M₁.P) := by
  classical
  obtain ⟨_, _, _, hIdT, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  have hvanU₁ : ∀ j : ℕ, 3 ≤ j → j < n →
      cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0 := fun j hj3 hjn ↦ hvanU j hj3 hjn.le
  obtain ⟨hIdU', hvanU₂, hvanT₂⟩ := lower_cumulants_transfer M₁ M₂ hF hvanU₁ hvanT
  have hUn_zero : ∫ ω, (M₁.α * M₁.εu ω) ^ n ∂M₁.P = 0 :=
    integral_pow_eq_zero_of_odd_of_forall_cumulant_eq_zero (zero_mem_interior_rescaled_εu M₁)
      (mean_rescaled_εu M₁) hn_odd hvanU
  rw [gammaPsi1, gammaPsi2]
  simp only [hn_odd, ↓reduceIte]
  rw [gammaPsi_odd_sq_single M₁ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
      (M₂.γ / M₁.α - M₁.γ / M₁.α) (M₁.γ / M₁.α + M₂.γ / M₁.α)
      (linear_X1_eq M₁ M₂ hF hα hβ) hn hn_odd hvanU₁ hvanT,
    gammaPsi_odd_sq_single M₂ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
      (-(M₂.γ / M₁.α - M₁.γ / M₁.α)) (M₁.γ / M₁.α + M₂.γ / M₁.α)
      (linear_X2_eq M₁ M₂ hF hα hβ) hn hn_odd hvanU₂ hvanT₂,
    ← identDistrib_pow_integral_eq hIdU' n, ← identDistrib_pow_integral_eq hIdT n, hUn_zero]
  ring

private lemma gammaPsi_even_single_aux (M : ConfLinearSCM.{u}) (r cU cV : ℝ)
    (hX : ∀ ω, r * M.T ω - 2 * M.Y ω = cU * (M.α * M.εu ω) + cV * M.εt ω + (-2) * M.εy ω)
    {n : ℕ} (hn : 3 ≤ n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant (fun ω ↦ M.α * M.εu ω) j M.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M.εt j M.P = 0) :
    (∫ p : ℝ × ℝ, (r * p.1 - 2 * p.2) ^ (n - 1) * p.1 ^ 1 ∂M.obsDist) -
        ((n : ℝ) - 1) * (∫ p : ℝ × ℝ, p.1 * (r * p.1 - 2 * p.2) ∂M.obsDist) *
          (∫ p : ℝ × ℝ, (r * p.1 - 2 * p.2) ^ (n - 2) ∂M.obsDist) =
      cU ^ (n - 1) * cumulant (fun ω ↦ M.α * M.εu ω) n M.P +
        cV ^ (n - 1) * cumulant M.εt n M.P := by
  have hmU : Measurable (fun ω ↦ M.α * M.εu ω) := measurable_const.mul M.meas_εu
  have hcm := crossMoment_two_sub_eq_cumulant hmU M.meas_εt M.meas_εy
    (iIndepFun_rescaled M) (zero_mem_interior_rescaled_εu M)
    M.zero_mem_interior_integrableExpSet_εt M.zero_mem_interior_integrableExpSet_εy
    (mean_rescaled_εu M) M.mean_εt cU cV (-2) 1 1 hn hvanU hvanT
  have hT_eq : ∀ ω, (1 : ℝ) * (M.α * M.εu ω) + (1 : ℝ) * M.εt ω = M.T ω := fun ω ↦ by
    rw [ConfLinearSCM.T_apply]; ring
  have hcomm : ∀ ω, (r * M.T ω - 2 * M.Y ω) * M.T ω = M.T ω * (r * M.T ω - 2 * M.Y ω) :=
    fun ω ↦ mul_comm _ _
  simp_rw [hT_eq, ← hX, hcomm, one_mul] at hcm
  have hI1 : ∫ p : ℝ × ℝ, (r * p.1 - 2 * p.2) ^ (n - 1) * p.1 ^ 1 ∂M.obsDist =
      ∫ ω, (r * M.T ω - 2 * M.Y ω) ^ (n - 1) * M.T ω ∂M.P := by
    simpa only [pow_one] using integral_obsDist_lin_pow_mul_fst_pow M r (n - 1) 1
  have hI2 : ∫ p : ℝ × ℝ, p.1 * (r * p.1 - 2 * p.2) ∂M.obsDist =
      ∫ ω, M.T ω * (r * M.T ω - 2 * M.Y ω) ∂M.P := by
    simpa only [pow_one] using integral_obsDist_fst_pow_mul_lin_pow M r 1 1
  have hI3 : ∫ p : ℝ × ℝ, (r * p.1 - 2 * p.2) ^ (n - 2) ∂M.obsDist =
      ∫ ω, (r * M.T ω - 2 * M.Y ω) ^ (n - 2) ∂M.P := by
    simpa only [pow_zero, mul_one] using integral_obsDist_lin_pow_mul_fst_pow M r (n - 2) 0
  rw [hI1, hI2, hI3]
  exact hcm

/-- Soundness of Step 4 for even `n`: `ψ_1^{(1)} = a^(n-1) κ_n(α ε_u) + b^(n-1) κ_n(ε_t)` and
`ψ_1^{(2)} = -(a^(n-1)) κ_n(α ε_u) + b^(n-1) κ_n(ε_t)`, yielding exponent `n - 2` in Step 5. -/
theorem gammaPsi_even_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β)
    {n : ℕ} (hn : 3 ≤ n) (hn_even : Even n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n →
      cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M₁.εt j M₁.P = 0) :
    gammaPsi1 M₁.obsDist M₂.obsDist n 1 =
      (M₂.γ / M₁.α - M₁.γ / M₁.α) ^ (n - 1) *
          cumulant (fun ω ↦ M₁.α * M₁.εu ω) n M₁.P +
        (M₁.γ / M₁.α + M₂.γ / M₁.α) ^ (n - 1) * cumulant M₁.εt n M₁.P ∧
    gammaPsi2 M₁.obsDist M₂.obsDist n 1 =
      -((M₂.γ / M₁.α - M₁.γ / M₁.α) ^ (n - 1)) *
          cumulant (fun ω ↦ M₁.α * M₁.εu ω) n M₁.P +
        (M₁.γ / M₁.α + M₂.γ / M₁.α) ^ (n - 1) * cumulant M₁.εt n M₁.P := by
  classical
  obtain ⟨_, _, _, hIdT, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  obtain ⟨hIdU', hvanU₂, hvanT₂⟩ := lower_cumulants_transfer M₁ M₂ hF hvanU hvanT
  have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr hn_even
  have hm1_odd : Odd (n - 1) := by obtain ⟨k, rfl⟩ := hn_even; exact ⟨k - 1, by omega⟩
  constructor
  · have h1 := gammaPsi_even_single_aux M₁ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
      (M₂.γ / M₁.α - M₁.γ / M₁.α) (M₁.γ / M₁.α + M₂.γ / M₁.α)
      (linear_X1_eq M₁ M₂ hF hα hβ) hn hvanU hvanT
    simpa only [gammaPsi1, hnot_odd, ↓reduceIte, gammaATilde_add_gammaBTilde, gammaTX1_def] using h1
  · have h2 := gammaPsi_even_single_aux M₂ (gammaStep1Ratio M₁.obsDist M₂.obsDist)
      (-(M₂.γ / M₁.α - M₁.γ / M₁.α)) (M₁.γ / M₁.α + M₂.γ / M₁.α)
      (linear_X2_eq M₁ M₂ hF hα hβ) hn hvanU₂ hvanT₂
    rw [← cumulant_congr_identDistrib hIdU' n, ← cumulant_congr_identDistrib hIdT n,
      hm1_odd.neg_pow] at h2
    simpa only [gammaPsi2, hnot_odd, ↓reduceIte, gammaBTilde_sub_gammaATilde, gammaTX2_def] using h2

end Step4

/-! ### Step 5, Algorithm 3 soundness (`algCase3_eq_beta`), and Theorem 3.3 -/

section MainTheorem

private lemma moment_odd_eq_cumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X P)) (hmean : ∫ ω, X ω ∂P = 0)
    {n : ℕ} (hn : 3 ≤ n) (hn_odd : Odd n)
    (hvan : ∀ j : ℕ, 3 ≤ j → j < n → cumulant X j P = 0) :
    ∫ ω, X ω ^ n ∂P = cumulant X n P := by
  have hm_odd : Odd (n - 2) := by obtain ⟨k, rfl⟩ := hn_odd; exact ⟨k - 1, by omega⟩
  have h0 := integral_pow_eq_zero_of_odd_of_forall_cumulant_eq_zero hX hmean hm_odd
    (fun j hj3 hjm ↦ hvan j hj3 (by omega))
  have hdef := cumulant_eq_gaussianDefect hX hmean hn hvan
  rw [h0, mul_zero, zero_mul, sub_zero] at hdef
  exact hdef.symm

private lemma crossRatio_gamma_case1 (M₁ : ConfLinearSCM.{u}) (hα : M₁.α ≠ 0)
    (hng : HasNonGaussianMoment M₁.εt M₁.P) :
    crossRatio (M₁.obsDist.map fun p : ℝ × ℝ ↦
        ((M₁.β + M₁.γ / M₁.α) * p.1 - p.2, p.1)) = M₁.γ / M₁.α := by
  have heq_map : (fun p : ℝ × ℝ ↦ ((M₁.β + M₁.γ / M₁.α) * p.1 - p.2, p.1)) =
      fun p : ℝ × ℝ ↦ ((M₁.β + M₁.γ / M₁.α) * p.1 + (-1) * p.2, 1 * p.1 + 0 * p.2) := by
    ext p <;> simp [sub_eq_add_neg]
  rw [heq_map]
  have hindep : iIndepFun ![M₁.εt, fun ω ↦ -M₁.εy ω, fun ω ↦ M₁.α * M₁.εu ω] M₁.P := by
    have hpre := M₁.indep.precomp (g := ![1, 2, 0]) (by decide)
    have hcomp := hpre.comp (fun (i : Fin 3) x ↦ ![1, -1, M₁.α] i * x)
      (fun i ↦ measurable_const.mul measurable_id)
    convert hcomp using 1
    ext i ω; fin_cases i <;> simp
  have h1 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ -M₁.εy ω) M₁.P) := by
    have heq : (fun ω ↦ -M₁.εy ω) = fun ω ↦ (-1 : ℝ) * M₁.εy ω := by ext ω; simp
    rw [heq]
    exact zero_mem_interior_integrableExpSet_const_mul M₁.zero_mem_interior_integrableExpSet_εy (-1)
  have hX₁ : ∀ ω, (M₁.β + M₁.γ / M₁.α) * M₁.T ω + (-1) * M₁.Y ω =
      (M₁.γ / M₁.α) * M₁.εt ω + (-M₁.εy ω) := fun ω ↦ by
    rw [ConfLinearSCM.T_apply, M₁.Y_eq_noise]; field_simp [hα]; ring
  have hX₂ : ∀ ω, (1 : ℝ) * M₁.T ω + 0 * M₁.Y ω =
      (1 : ℝ) * M₁.εt ω + M₁.α * M₁.εu ω := fun ω ↦ by rw [ConfLinearSCM.T_apply]; ring
  simpa using crossRatio_obsDist_map_eq_div M₁ (M₁.β + M₁.γ / M₁.α) (-1) 1 0
    M₁.meas_εt M₁.meas_εy.neg (measurable_const.mul M₁.meas_εu) hindep
    M₁.zero_mem_interior_integrableExpSet_εt h1 (zero_mem_interior_rescaled_εu M₁)
    M₁.mean_εt hng one_ne_zero hX₁ hX₂

/-- Exactness of repaired Algorithm 3 (`algCase3`): under `F = {.gamma}`, `α ≠ 0`, invariant `β`,
and non-Gaussian `ε_t`, `algCase3 M₁.obsDist M₂.obsDist = M₁.β`. -/
theorem algCase3_eq_beta (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εt M₁.P) :
    algCase3 M₁.obsDist M₂.obsDist = M₁.β := by
  classical
  let a := M₂.γ / M₁.α - M₁.γ / M₁.α
  let b := M₁.γ / M₁.α + M₂.γ / M₁.α
  have ha_ne : a ≠ 0 := rescaled_a_ne_zero M₁ M₂ hF hα
  have hr : gammaStep1Ratio M₁.obsDist M₂.obsDist = 2 * M₁.β + b := by
    rw [gammaStep1Ratio_eq M₁ M₂ hF hα hβ]; ring
  have haT := gammaATilde_eq M₁ M₂ hF hα hβ
  have hbT := gammaBTilde_eq M₁ M₂ hF hα hβ
  have hU'_pos : 0 < ∫ ω, (M₁.α * M₁.εu ω) ^ 2 ∂M₁.P := by
    have hsq : ∫ ω, (M₁.α * M₁.εu ω) ^ 2 ∂M₁.P = M₁.α ^ 2 * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P := by
      simp_rw [mul_pow, integral_const_mul]
    rw [hsq]
    exact mul_pos (sq_pos_of_ne_zero hα) M₁.var_pos_εu
  have hT_pos : 0 < ∫ ω, M₁.εt ω ^ 2 ∂M₁.P := M₁.var_pos_εt
  rw [algCase3]
  dsimp only
  by_cases hbT0 : gammaBTilde M₁.obsDist M₂.obsDist = 0
  · simp only [hbT0, ↓reduceIte, hr]
    rw [hbT] at hbT0
    have hb0 : b = 0 := (mul_eq_zero.mp hbT0).resolve_right hT_pos.ne'
    rw [hb0]; ring
  · simp only [hbT0, ↓reduceIte]
    have hb_ne : b ≠ 0 := fun hb0 ↦ by apply hbT0; rw [hbT]; change b * _ = 0; rw [hb0, zero_mul]
    have hex := exists_gammaPhi_ne_zero M₁ M₂ hF hα hβ hb_ne hng
    simp only [hex, ↓reduceDIte]
    set nStar := Nat.find hex
    have hnStar_spec := Nat.find_spec hex
    have hnStar3 : 3 ≤ nStar := hnStar_spec.1
    have hmin : ∀ m : ℕ, 3 ≤ m → m < nStar →
        gammaPhi1 M₁.obsDist M₂.obsDist m = 0 ∧ gammaPhi2 M₁.obsDist M₂.obsDist m = 0 :=
      fun m hm3 hmn ↦ by
        by_contra hcon; rw [not_and_or] at hcon; exact Nat.find_min hex hmn ⟨hm3, hcon⟩
    have hvan := vanishing_cumulants_lt_nStar M₁ M₂ hF hα hβ hb_ne hmin
    have hvanU : ∀ j : ℕ, 3 ≤ j → j < nStar →
        cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0 := fun j hj3 hjn ↦ (hvan j hj3 hjn).1
    have hvanT : ∀ j : ℕ, 3 ≤ j → j < nStar → cumulant M₁.εt j M₁.P = 0 :=
      fun j hj3 hjn ↦ (hvan j hj3 hjn).2
    have hphi := gammaPhi_eq_cumulant M₁ M₂ hF hα hβ hnStar3 hvanU hvanT
    have hphi_sub : gammaPhi1 M₁.obsDist M₂.obsDist nStar -
        gammaPhi2 M₁.obsDist M₂.obsDist nStar =
        2 * a * cumulant (fun ω ↦ M₁.α * M₁.εu ω) nStar M₁.P := by linarith [hphi.1, hphi.2]
    have hphi_add : gammaPhi1 M₁.obsDist M₂.obsDist nStar +
        gammaPhi2 M₁.obsDist M₂.obsDist nStar =
        2 * b * cumulant M₁.εt nStar M₁.P := by linarith [hphi.1, hphi.2]
    by_cases hdiff : gammaPhi1 M₁.obsDist M₂.obsDist nStar -
        gammaPhi2 M₁.obsDist M₂.obsDist nStar ≠ 0
    · simp only [eq_true hdiff, ↓reduceIte]
      have hκU : cumulant (fun ω ↦ M₁.α * M₁.εu ω) nStar M₁.P ≠ 0 := by
        intro h0; apply hdiff; rw [hphi_sub, h0, mul_zero]
      have haVal : (if 0 < gammaATilde M₁.obsDist M₂.obsDist then (1 : ℝ) else -1) *
          |((gammaPsi1 M₁.obsDist M₂.obsDist nStar (if Odd nStar then 3 else 1) -
              gammaPsi2 M₁.obsDist M₂.obsDist nStar (if Odd nStar then 3 else 1)) /
            (gammaPhi1 M₁.obsDist M₂.obsDist nStar -
              gammaPhi2 M₁.obsDist M₂.obsDist nStar))| ^
            (((if Odd nStar then 2 else nStar - 2 : ℕ) : ℝ)⁻¹) = a := by
        by_cases hn_odd : Odd nStar
        · simp only [hn_odd, ↓reduceIte,
            gammaPsi_odd_case1_eq M₁ M₂ hF hα hβ hnStar3 hn_odd hvanU hvanT,
            moment_odd_eq_cumulant (zero_mem_interior_rescaled_εu M₁)
              (mean_rescaled_εu M₁) hnStar3 hn_odd hvanU, hphi_sub]
          have hdiv : 2 * a ^ 3 * cumulant (fun ω ↦ M₁.α * M₁.εu ω) nStar M₁.P /
              (2 * a * cumulant (fun ω ↦ M₁.α * M₁.εu ω) nStar M₁.P) = a ^ 2 := by
            field_simp [ha_ne, hκU]
          rw [hdiv, abs_pow_rpow_inv (by decide), sign_mul_abs_of_mul_pos hU'_pos ha_ne haT]
        · have hn_even : Even nStar := Nat.not_odd_iff_even.mp hn_odd
          have hn4 : 4 ≤ nStar := by obtain ⟨k, hk⟩ := hn_even; omega
          have hψ := gammaPsi_even_eq M₁ M₂ hF hα hβ hnStar3 hn_even hvanU hvanT
          have hψ_sub : gammaPsi1 M₁.obsDist M₂.obsDist nStar 1 -
              gammaPsi2 M₁.obsDist M₂.obsDist nStar 1 =
              2 * a ^ (nStar - 1) * cumulant (fun ω ↦ M₁.α * M₁.εu ω) nStar M₁.P := by
            linarith [hψ.1, hψ.2]
          simp only [hn_odd, ↓reduceIte, hψ_sub, hphi_sub]
          have ha_pow : a ^ (nStar - 1) = a * a ^ (nStar - 2) := by
            rw [← pow_succ', show nStar - 2 + 1 = nStar - 1 by omega]
          have hdiv : 2 * a ^ (nStar - 1) * cumulant (fun ω ↦ M₁.α * M₁.εu ω) nStar M₁.P /
              (2 * a * cumulant (fun ω ↦ M₁.α * M₁.εu ω) nStar M₁.P) = a ^ (nStar - 2) := by
            rw [ha_pow]; field_simp [ha_ne, hκU]
          rw [hdiv, abs_pow_rpow_inv (by omega), sign_mul_abs_of_mul_pos hU'_pos ha_ne haT]
      rw [haVal, hr]
      have hrTilde : (2 * M₁.β + b - a) / 2 = M₁.β + M₁.γ / M₁.α := by dsimp only [a, b]; ring
      rw [hrTilde, crossRatio_gamma_case1 M₁ hα hng]
      ring
    · simp only [hdiff, ↓reduceIte]
      have hκU0 : cumulant (fun ω ↦ M₁.α * M₁.εu ω) nStar M₁.P = 0 := by
        rw [not_ne_iff] at hdiff; rw [hdiff] at hphi_sub
        exact (mul_eq_zero.mp hphi_sub.symm).resolve_left (mul_ne_zero two_ne_zero ha_ne)
      have hadd_ne : gammaPhi1 M₁.obsDist M₂.obsDist nStar +
          gammaPhi2 M₁.obsDist M₂.obsDist nStar ≠ 0 := by
        rw [not_ne_iff] at hdiff
        have h12 : gammaPhi1 M₁.obsDist M₂.obsDist nStar = gammaPhi2 M₁.obsDist M₂.obsDist nStar :=
          sub_eq_zero.mp hdiff
        rcases hnStar_spec.2 with h1 | h2
        · rw [← h12]; exact fun h ↦ h1 (by linarith)
        · rw [h12]; exact fun h ↦ h2 (by linarith)
      have hκT : cumulant M₁.εt nStar M₁.P ≠ 0 := fun h0 ↦
        hadd_ne (by rw [hphi_add, h0, mul_zero])
      have hbVal : (if 0 < gammaBTilde M₁.obsDist M₂.obsDist then (1 : ℝ) else -1) *
          |((gammaPsi1 M₁.obsDist M₂.obsDist nStar (if Odd nStar then 2 else 1) +
              gammaPsi2 M₁.obsDist M₂.obsDist nStar (if Odd nStar then 2 else 1)) /
            (gammaPhi1 M₁.obsDist M₂.obsDist nStar +
              gammaPhi2 M₁.obsDist M₂.obsDist nStar))| ^
            (((if Odd nStar then 1 else nStar - 2 : ℕ) : ℝ)⁻¹) = b := by
        by_cases hn_odd : Odd nStar
        · have hvanU_le : ∀ j : ℕ, 3 ≤ j → j ≤ nStar →
              cumulant (fun ω ↦ M₁.α * M₁.εu ω) j M₁.P = 0 := fun j hj3 hjle ↦
            (eq_or_lt_of_le hjle).elim (fun heq ↦ heq ▸ hκU0) (hvanU j hj3)
          simp only [hn_odd, ↓reduceIte,
            gammaPsi_odd_case2_eq M₁ M₂ hF hα hβ hnStar3 hn_odd hvanU_le hvanT,
            moment_odd_eq_cumulant M₁.zero_mem_interior_integrableExpSet_εt
              M₁.mean_εt hnStar3 hn_odd hvanT, hphi_add]
          have hdiv : 2 * b ^ 2 * cumulant M₁.εt nStar M₁.P /
              (2 * b * cumulant M₁.εt nStar M₁.P) = b := by field_simp [hb_ne, hκT]
          rw [hdiv, Nat.cast_one, inv_one, Real.rpow_one,
            sign_mul_abs_of_mul_pos hT_pos hb_ne hbT]
        · have hn_even : Even nStar := Nat.not_odd_iff_even.mp hn_odd
          have hn4 : 4 ≤ nStar := by obtain ⟨k, hk⟩ := hn_even; omega
          have hψ := gammaPsi_even_eq M₁ M₂ hF hα hβ hnStar3 hn_even hvanU hvanT
          have hψ_add : gammaPsi1 M₁.obsDist M₂.obsDist nStar 1 +
              gammaPsi2 M₁.obsDist M₂.obsDist nStar 1 =
              2 * b ^ (nStar - 1) * cumulant M₁.εt nStar M₁.P := by linarith [hψ.1, hψ.2]
          simp only [hn_odd, ↓reduceIte, hψ_add, hphi_add]
          have hb_pow : b ^ (nStar - 1) = b * b ^ (nStar - 2) := by
            rw [← pow_succ', show nStar - 2 + 1 = nStar - 1 by omega]
          have hdiv : 2 * b ^ (nStar - 1) * cumulant M₁.εt nStar M₁.P /
              (2 * b * cumulant M₁.εt nStar M₁.P) = b ^ (nStar - 2) := by
            rw [hb_pow]; field_simp [hb_ne, hκT]
          rw [hdiv, abs_pow_rpow_inv (by omega), sign_mul_abs_of_mul_pos hT_pos hb_ne hbT]
      rw [hbVal, hr]; ring

/-- **Theorem 3.3 (`th:case 3`)**: When `F(M₁, M₂) = {.gamma}` (`α ≠ 0`, invariant `β`) and
treatment noise `ε_t` is non-Gaussian (`HasNonGaussianMoment`), the causal effect `β` is
uniquely identifiable in the class of pairs satisfying `F = {.gamma}` and non-Gaussian `ε_t`. -/
theorem thm_case3_identifiable (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εt M₁.P) :
    IdentifiableInClass
      (fun (A : ConfLinearSCM.{w₁}) (B : ConfLinearSCM.{w₂}) ↦
        nonInvariantFactors A B = {.gamma} ∧ HasNonGaussianMoment A.εt A.P) M₁ M₂ := by
  rw [identifiableInClass_iff]
  rintro M₁' M₂' ⟨hF', hng'⟩ hβ' hobs₁ hobs₂
  obtain ⟨_, hγ_ne, _, _, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  have hdiff_ne : (∫ p : ℝ × ℝ, p.2 * p.1 ∂M₂.obsDist) -
      (∫ p : ℝ × ℝ, p.2 * p.1 ∂M₁.obsDist) ≠ 0 := by
    rw [obsDist_snd_mul_fst_sub M₁ M₂ hF hβ]
    exact mul_ne_zero (mul_ne_zero hα (sub_ne_zero.mpr hγ_ne.symm)) M₁.var_pos_εu.ne'
  have hdiff'_ne : M₁'.α * (M₂'.γ - M₁'.γ) * ∫ ω, M₁'.εu ω ^ 2 ∂M₁'.P ≠ 0 := by
    rw [← obsDist_snd_mul_fst_sub M₁' M₂' hF' hβ', hobs₁, hobs₂]
    exact hdiff_ne
  have hα' : M₁'.α ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hdiff'_ne)
  have h1 := algCase3_eq_beta M₁ M₂ hF hα hβ hng
  have h2 := algCase3_eq_beta M₁' M₂' hF' hα' hβ' hng'
  rw [hobs₁, hobs₂, h1] at h2
  exact h2.symm

end MainTheorem

end Papers.arxiv_2506_11756
