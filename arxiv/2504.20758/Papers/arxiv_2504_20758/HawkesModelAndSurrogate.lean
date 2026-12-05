module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn, Martin Short,
   David J. B. Lloyd, "Influence network reconstruction from discrete time-series of count data
   modelled by multidimensional Hawkes processes", arXiv:2504.20758,
   https://arxiv.org/abs/2504.20758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Multivariate Hawkes Model and Jensen Surrogate

This module formalizes the discrete-time multivariate Hawkes intensity dynamics, node negative
log-likelihood, and Jensen-inequality Majorization-Minimization (MM) surrogate of Section 3 in
Santitissadeekorn, Short, and Lloyd (arXiv:2504.20758) under standard Lean axioms.

## Main declarations

- **Discrete-time Hawkes intensity (`eq:dh`, `eq:integrated`)**:
  - `hawkesIntensityRec`, `hawkesExcitationInput`, `hawkesIntensityClosed`,
    `hawkesIntensityRec_eq_closed`, `hawkesIntensity_ge_mu`, `hawkesIntensity_pos`.
  - `hawkesPhi`, `hawkesIntensityPairwise`, `hawkesIntensityClosed_eq_pairwise`.
- **Node negative log-likelihood & Jensen surrogate (`eq:NLL`)**:
  - `nodeNegLogLik`, `jensenStepSurrogate`, `neg_log_le_jensenStepSurrogate`,
    `jensenStepSurrogate_self`.
  - `jensenStepConst`, `jensenStepSurrogate_decomp`.
  - `mmExactSurrogate`, `mmExactSurrogate_majorizes`, `mmExactSurrogate_self`.

## Source correspondence

- Recursive and closed-form discrete-time Hawkes dynamics correspond to `eq:dh` and `eq:integrated`.
- Node negative log-likelihood corresponds to `eq:NLL`.
- In the source text's step surrogate definition, `\phi_{klj}` is written with `\Delta N_k^j`
  instead of `\Delta N_l^j` (the latter is required to match `eq:integrated` and Jensen's
  inequality), and the assembled surrogate is written with a leading minus sign before
  `\sum Q_k \Delta N_k` instead of `+`. Both are corrected here (`hawkesPhi` uses `ΔN l j`, and
  `mmExactSurrogate` uses `+`).
-/

namespace Papers.arxiv_2504_20758

@[expose] public section

/-! ### 1. Discrete-time multivariate Hawkes model -/

/-- Recursive conditional intensity for a discrete-time multivariate Hawkes node with baseline
rate `μ`, excitation weights `α`, uniform decay rate `γ`, and event counts `ΔN`. -/
def hawkesIntensityRec {m : ℕ} (μ : ℝ) (α : Fin m → ℝ) (γ : ℝ)
    (ΔN : ℕ → Fin m → ℕ) : ℕ → ℝ
  | 0 => μ
  | k + 1 => μ + (hawkesIntensityRec μ α γ ΔN k - μ) * γ + ∑ j : Fin m, α j * (ΔN k j : ℝ)

/-- Initial condition of `hawkesIntensityRec`: at time step `0`, the intensity equals `μ`. -/
@[simp]
theorem hawkesIntensityRec_zero {m : ℕ} (μ : ℝ) (α : Fin m → ℝ) (γ : ℝ)
    (ΔN : ℕ → Fin m → ℕ) : hawkesIntensityRec μ α γ ΔN 0 = μ :=
  rfl

/-- One-step recurrence equation of `hawkesIntensityRec`. -/
@[simp]
theorem hawkesIntensityRec_succ {m : ℕ} (μ : ℝ) (α : Fin m → ℝ) (γ : ℝ)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    hawkesIntensityRec μ α γ ΔN (k + 1) =
      μ + (hawkesIntensityRec μ α γ ΔN k - μ) * γ + ∑ j : Fin m, α j * (ΔN k j : ℝ) :=
  rfl

/-- Instantaneous excitation input at positive step `ℓ ≥ 1`, summing `α j * ΔN (ℓ - 1) j`
across all source nodes `j`. -/
def hawkesExcitationInput {m : ℕ} (α : Fin m → ℝ) (ΔN : ℕ → Fin m → ℕ) (ℓ : ℕ) : ℝ :=
  ∑ j : Fin m, α j * (ΔN (ℓ - 1) j : ℝ)

/-- Defining equation for `hawkesExcitationInput`. -/
theorem hawkesExcitationInput_def {m : ℕ} (α : Fin m → ℝ) (ΔN : ℕ → Fin m → ℕ) (ℓ : ℕ) :
    hawkesExcitationInput α ΔN ℓ = ∑ j : Fin m, α j * (ΔN (ℓ - 1) j : ℝ) :=
  rfl

/-- Evaluation of `hawkesExcitationInput` at `k + 1`. -/
@[simp]
theorem hawkesExcitationInput_succ {m : ℕ} (α : Fin m → ℝ) (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    hawkesExcitationInput α ΔN (k + 1) = ∑ j : Fin m, α j * (ΔN k j : ℝ) :=
  rfl

/-- Closed-form conditional intensity at time step `k` with uniform decay rate `γ`. -/
def hawkesIntensityClosed {m : ℕ} (μ : ℝ) (α : Fin m → ℝ) (γ : ℝ)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) : ℝ :=
  μ + ∑ ℓ ∈ Finset.Icc 1 k, hawkesExcitationInput α ΔN ℓ * γ ^ (k - ℓ)

/-- Defining equation for `hawkesIntensityClosed`. -/
theorem hawkesIntensityClosed_def {m : ℕ} (μ : ℝ) (α : Fin m → ℝ) (γ : ℝ)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    hawkesIntensityClosed μ α γ ΔN k =
      μ + ∑ ℓ ∈ Finset.Icc 1 k, hawkesExcitationInput α ΔN ℓ * γ ^ (k - ℓ) :=
  rfl

/-- At time step `0`, `hawkesIntensityClosed` equals `μ`. -/
@[simp]
theorem hawkesIntensityClosed_zero {m : ℕ} (μ : ℝ) (α : Fin m → ℝ) (γ : ℝ)
    (ΔN : ℕ → Fin m → ℕ) : hawkesIntensityClosed μ α γ ΔN 0 = μ := by
  simp [hawkesIntensityClosed_def]

/-- `Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k)`. -/
theorem icc_one_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext ℓ
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Equivalence between the recursive discrete-time Hawkes intensity and its closed-form
exponentially decayed convolution sum, for every time step `k : ℕ`. -/
theorem hawkesIntensityRec_eq_closed {m : ℕ} (μ : ℝ) (α : Fin m → ℝ) (γ : ℝ)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    hawkesIntensityRec μ α γ ΔN k = hawkesIntensityClosed μ α γ ΔN k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hawkesIntensityRec_succ, ih, hawkesIntensityClosed_def, hawkesIntensityClosed_def,
      icc_one_succ, Finset.sum_insert (by simp)]
    have hsum :
        (∑ ℓ ∈ Finset.Icc 1 k, hawkesExcitationInput α ΔN ℓ * γ ^ (k - ℓ)) * γ =
          ∑ ℓ ∈ Finset.Icc 1 k, hawkesExcitationInput α ΔN ℓ * γ ^ (k + 1 - ℓ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hle : ℓ ≤ k := (Finset.mem_Icc.1 hℓ).2
      have hexp : k + 1 - ℓ = k - ℓ + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [Nat.sub_self, pow_zero, mul_one, hawkesExcitationInput_succ]
    linarith [hsum]

/-- Closed-form Hawkes intensity is at least the baseline `μ` whenever excitation weights and
decay rate are nonnegative. -/
theorem hawkesIntensityClosed_ge_mu {m : ℕ} {μ : ℝ} {α : Fin m → ℝ} {γ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hγ : 0 ≤ γ) (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    μ ≤ hawkesIntensityClosed μ α γ ΔN k := by
  rw [hawkesIntensityClosed_def]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg ?_ (pow_nonneg hγ _))
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (Nat.cast_nonneg _)

/-- Recursive Hawkes intensity is at least the baseline `μ` whenever excitation weights and
decay rate are nonnegative. -/
theorem hawkesIntensity_ge_mu {m : ℕ} {μ : ℝ} {α : Fin m → ℝ} {γ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hγ : 0 ≤ γ) (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    μ ≤ hawkesIntensityRec μ α γ ΔN k := by
  rw [hawkesIntensityRec_eq_closed]
  exact hawkesIntensityClosed_ge_mu hα hγ ΔN k

/-- Strict positivity of `hawkesIntensityRec` when `0 < μ`, `∀ j, 0 ≤ α j`, and `0 ≤ γ`. -/
theorem hawkesIntensity_pos {m : ℕ} {μ : ℝ} {α : Fin m → ℝ} {γ : ℝ}
    (hμ : 0 < μ) (hα : ∀ j, 0 ≤ α j) (hγ : 0 ≤ γ) (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    0 < hawkesIntensityRec μ α γ ΔN k :=
  lt_of_lt_of_le hμ (hawkesIntensity_ge_mu hα hγ ΔN k)

/-- Strict positivity of `hawkesIntensityClosed` when `0 < μ`, `∀ j, 0 ≤ α j`, and `0 ≤ γ`. -/
theorem hawkesIntensityClosed_pos {m : ℕ} {μ : ℝ} {α : Fin m → ℝ} {γ : ℝ}
    (hμ : 0 < μ) (hα : ∀ j, 0 ≤ α j) (hγ : 0 ≤ γ) (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    0 < hawkesIntensityClosed μ α γ ΔN k :=
  lt_of_lt_of_le hμ (hawkesIntensityClosed_ge_mu hα hγ ΔN k)

/-- Pairwise excitation contribution at step `k` from past step `l` and node `j`, allowing
node-dependent decay rates `γ : Fin m → ℝ`. -/
def hawkesPhi {m : ℕ} (α γ : Fin m → ℝ) (ΔN : ℕ → Fin m → ℕ)
    (k l : ℕ) (j : Fin m) : ℝ :=
  α j * γ j ^ (k - l - 1) * (ΔN l j : ℝ)

/-- Defining equation for `hawkesPhi`. -/
theorem hawkesPhi_def {m : ℕ} (α γ : Fin m → ℝ) (ΔN : ℕ → Fin m → ℕ)
    (k l : ℕ) (j : Fin m) :
    hawkesPhi α γ ΔN k l j = α j * γ j ^ (k - l - 1) * (ΔN l j : ℝ) :=
  rfl

/-- `hawkesPhi` is nonnegative when `α j ≥ 0` and `γ j ≥ 0`. -/
theorem hawkesPhi_nonneg {m : ℕ} {α γ : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hγ : ∀ j, 0 ≤ γ j) (ΔN : ℕ → Fin m → ℕ) (k l : ℕ) (j : Fin m) :
    0 ≤ hawkesPhi α γ ΔN k l j :=
  mul_nonneg (mul_nonneg (hα j) (pow_nonneg (hγ j) _)) (Nat.cast_nonneg _)

/-- `hawkesPhi` is strictly positive when `α j > 0`, `γ j > 0`, and `ΔN l j ≠ 0`. -/
theorem hawkesPhi_pos {m : ℕ} {α γ : Fin m → ℝ} (hα : ∀ j, 0 < α j)
    (hγ : ∀ j, 0 < γ j) {ΔN : ℕ → Fin m → ℕ} {l : ℕ} {j : Fin m}
    (hN : ΔN l j ≠ 0) (k : ℕ) :
    0 < hawkesPhi α γ ΔN k l j := by
  have hcast : (0 : ℝ) < (ΔN l j : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  exact mul_pos (mul_pos (hα j) (pow_pos (hγ j) _)) hcast

/-- `hawkesPhi` vanishes whenever `ΔN l j = 0`. -/
theorem hawkesPhi_eq_zero_of_count_zero {m : ℕ} (α γ : Fin m → ℝ)
    {ΔN : ℕ → Fin m → ℕ} {l : ℕ} {j : Fin m} (hN : ΔN l j = 0) (k : ℕ) :
    hawkesPhi α γ ΔN k l j = 0 := by
  simp [hawkesPhi_def, hN]

/-- Conditional intensity written in pairwise-kernel form with potentially node-dependent decay
rates `γ : Fin m → ℝ`. -/
def hawkesIntensityPairwise {m : ℕ} (μ : ℝ) (α γ : Fin m → ℝ)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) : ℝ :=
  μ + ∑ l ∈ Finset.range k, ∑ j : Fin m, hawkesPhi α γ ΔN k l j

/-- Defining equation for `hawkesIntensityPairwise`. -/
theorem hawkesIntensityPairwise_def {m : ℕ} (μ : ℝ) (α γ : Fin m → ℝ)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    hawkesIntensityPairwise μ α γ ΔN k =
      μ + ∑ l ∈ Finset.range k, ∑ j : Fin m, hawkesPhi α γ ΔN k l j :=
  rfl

/-- At time step `0`, `hawkesIntensityPairwise` equals `μ`. -/
@[simp]
theorem hawkesIntensityPairwise_zero {m : ℕ} (μ : ℝ) (α γ : Fin m → ℝ)
    (ΔN : ℕ → Fin m → ℕ) : hawkesIntensityPairwise μ α γ ΔN 0 = μ := by
  simp [hawkesIntensityPairwise_def]

/-- `hawkesIntensityPairwise` is at least `μ` when `∀ j, 0 ≤ α j` and `∀ j, 0 ≤ γ j`. -/
theorem hawkesIntensityPairwise_ge_mu {m : ℕ} {μ : ℝ} {α γ : Fin m → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hγ : ∀ j, 0 ≤ γ j) (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    μ ≤ hawkesIntensityPairwise μ α γ ΔN k := by
  rw [hawkesIntensityPairwise_def]
  exact le_add_of_nonneg_right <| Finset.sum_nonneg fun l _ ↦
    Finset.sum_nonneg fun j _ ↦ hawkesPhi_nonneg hα hγ ΔN k l j

/-- Strict positivity of `hawkesIntensityPairwise` when `0 < μ`, `∀ j, 0 ≤ α j`, and
`∀ j, 0 ≤ γ j`. -/
theorem hawkesIntensityPairwise_pos {m : ℕ} {μ : ℝ} {α γ : Fin m → ℝ}
    (hμ : 0 < μ) (hα : ∀ j, 0 ≤ α j) (hγ : ∀ j, 0 ≤ γ j) (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    0 < hawkesIntensityPairwise μ α γ ΔN k :=
  lt_of_lt_of_le hμ (hawkesIntensityPairwise_ge_mu hα hγ ΔN k)

/-- For a uniform decay rate `∀ j, γ j = γ₀`, `hawkesIntensityClosed` coincides with
`hawkesIntensityPairwise`. -/
theorem hawkesIntensityClosed_eq_pairwise {m : ℕ} (μ : ℝ) (α : Fin m → ℝ) {γ₀ : ℝ}
    {γ : Fin m → ℝ} (hγ : ∀ j, γ j = γ₀) (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    hawkesIntensityClosed μ α γ₀ ΔN k = hawkesIntensityPairwise μ α γ ΔN k := by
  rw [hawkesIntensityClosed_def, hawkesIntensityPairwise_def]
  congr 1
  refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.mem_Icc] at hℓ
    simp only [Finset.mem_range]
    omega
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h
    simp only [Finset.mem_Icc] at hℓ₁ hℓ₂
    omega
  · intro l hl
    simp only [Finset.mem_range] at hl
    exact ⟨l + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro ℓ hℓ
    simp only [Finset.mem_Icc] at hℓ
    rw [hawkesExcitationInput_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hawkesPhi_def, hγ j]
    have hexp : k - (ℓ - 1) - 1 = k - ℓ := by omega
    rw [hexp]
    ring

/-! ### 2. Node negative log-likelihood and Jensen step surrogate -/

/-- Node negative log-likelihood over steps `1, ..., K` with bin width `dt` and observed
self-counts `ΔN_self` (up to an additive data-only constant). -/
noncomputable def nodeNegLogLik {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt μ : ℝ) (α γ : Fin m → ℝ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * Real.log (hawkesIntensityPairwise μ α γ ΔN k) +
    dt * ∑ k ∈ Finset.Icc 1 K, hawkesIntensityPairwise μ α γ ΔN k

/-- Defining equation for `nodeNegLogLik`. -/
theorem nodeNegLogLik_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt μ : ℝ) (α γ : Fin m → ℝ) :
    nodeNegLogLik K ΔN_self ΔN dt μ α γ =
      -∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * Real.log (hawkesIntensityPairwise μ α γ ΔN k) +
        dt * ∑ k ∈ Finset.Icc 1 K, hawkesIntensityPairwise μ α γ ΔN k :=
  rfl

/-- Jensen upper-bound surrogate for `-Real.log (hawkesIntensityPairwise μ α γ ΔN k)` anchored
at `(μCur, αCur, γCur)`, with zero-count summands guarded explicitly to avoid `Real.log 0`. -/
noncomputable def jensenStepSurrogate {m : ℕ} (ΔN : ℕ → Fin m → ℕ) (k : ℕ)
    (μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ) : ℝ :=
  let lamCur := hawkesIntensityPairwise μCur αCur γCur ΔN k
  (-(μCur / lamCur) * Real.log ((lamCur / μCur) * μ)) -
    ∑ l ∈ Finset.range k, ∑ j : Fin m,
      if ΔN l j = 0 then 0
      else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
        Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) * hawkesPhi α γ ΔN k l j)

/-- Defining equation for `jensenStepSurrogate`. -/
theorem jensenStepSurrogate_def {m : ℕ} (ΔN : ℕ → Fin m → ℕ) (k : ℕ)
    (μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ) :
    jensenStepSurrogate ΔN k μ μCur α γ αCur γCur =
      -(μCur / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
          Real.log ((hawkesIntensityPairwise μCur αCur γCur ΔN k / μCur) * μ) -
        ∑ l ∈ Finset.range k, ∑ j : Fin m,
          if ΔN l j = 0 then 0
          else (hawkesPhi αCur γCur ΔN k l j / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
            Real.log ((hawkesIntensityPairwise μCur αCur γCur ΔN k /
              hawkesPhi αCur γCur ΔN k l j) * hawkesPhi α γ ΔN k l j) :=
  rfl

private lemma jensen_weights_sum_one {m : ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 ≤ αCur j) (hγCur : ∀ j, 0 ≤ γCur j)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    let lamCur := hawkesIntensityPairwise μCur αCur γCur ΔN k
    μCur / lamCur + ∑ l ∈ Finset.range k, ∑ j : Fin m,
      (if ΔN l j = 0 then 0 else hawkesPhi αCur γCur ΔN k l j / lamCur) = 1 := by
  intro lamCur
  have hlamCur : 0 < lamCur := hawkesIntensityPairwise_pos hμCur hαCur hγCur ΔN k
  have hterm :
      ∑ l ∈ Finset.range k, ∑ j : Fin m,
        (if ΔN l j = 0 then 0 else hawkesPhi αCur γCur ΔN k l j / lamCur) =
      (∑ l ∈ Finset.range k, ∑ j : Fin m, hawkesPhi αCur γCur ΔN k l j) * lamCur⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hN
    · simp [hawkesPhi_def, hN]
    · rw [div_eq_mul_inv]
  rw [hterm, ← div_eq_mul_inv, ← add_div]
  have hdecomp : lamCur = μCur + ∑ l ∈ Finset.range k, ∑ j : Fin m,
      hawkesPhi αCur γCur ΔN k l j :=
    hawkesIntensityPairwise_def μCur αCur γCur ΔN k
  rw [← hdecomp, div_self hlamCur.ne']

private lemma log_ratio_bound {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    a / b - c / d ≤ (a / b) * (Real.log d - Real.log ((b / a) * c)) := by
  have hu : 0 < (b / a) * c / d := by positivity
  have hineq := Real.log_le_sub_one_of_pos hu
  have hlogeq : Real.log d - Real.log ((b / a) * c) = -Real.log ((b / a) * c / d) := by
    rw [Real.log_div (by positivity) hd.ne']
    ring
  have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hineq) (by positivity : 0 ≤ a / b)
  rw [← hlogeq] at hmul
  have hid : (a / b) * -((b / a) * c / d - 1) = a / b - c / d := by
    field_simp
    ring
  linarith [hmul, hid]

/-- Jensen's inequality for the step log-intensity: `-Real.log (λ_k(θ)) ≤ Q_k(θ ∣ θCur)`. -/
theorem neg_log_le_jensenStepSurrogate {m : ℕ} {μ μCur : ℝ} {α γ αCur γCur : Fin m → ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hγ : ∀ j, 0 < γ j)
    (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    -Real.log (hawkesIntensityPairwise μ α γ ΔN k) ≤
      jensenStepSurrogate ΔN k μ μCur α γ αCur γCur := by
  set lam := hawkesIntensityPairwise μ α γ ΔN k
  set lamCur := hawkesIntensityPairwise μCur αCur γCur ΔN k
  have hlam : 0 < lam := hawkesIntensityPairwise_pos hμ (fun j ↦ (hα j).le) (fun j ↦ (hγ j).le) ΔN k
  have hlamCur : 0 < lamCur :=
    hawkesIntensityPairwise_pos hμCur (fun j ↦ (hαCur j).le) (fun j ↦ (hγCur j).le) ΔN k
  have hweights := jensen_weights_sum_one hμCur (fun j ↦ (hαCur j).le) (fun j ↦ (hγCur j).le) ΔN k
  dsimp only at hweights
  have hlog_split : Real.log lam = (μCur / lamCur) * Real.log lam +
      ∑ l ∈ Finset.range k, ∑ j : Fin m,
        (if ΔN l j = 0 then 0 else (hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log lam) := by
    have h1 :
        ∑ l ∈ Finset.range k, ∑ j : Fin m,
          (if ΔN l j = 0 then 0 else (hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log lam) =
        (∑ l ∈ Finset.range k, ∑ j : Fin m,
          (if ΔN l j = 0 then 0 else hawkesPhi αCur γCur ΔN k l j / lamCur)) * Real.log lam := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [h1, ← add_mul, hweights, one_mul]
  have hbase := log_ratio_bound hμCur hlamCur hμ hlam
  have hcross :
      ∑ l ∈ Finset.range k, ∑ j : Fin m,
        (hawkesPhi αCur γCur ΔN k l j / lamCur - hawkesPhi α γ ΔN k l j / lam) ≤
      ∑ l ∈ Finset.range k, ∑ j : Fin m,
        (if ΔN l j = 0 then 0 else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
          (Real.log lam - Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) *
            hawkesPhi α γ ΔN k l j))) := by
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hN
    · simp [hawkesPhi_def, hN]
    · exact log_ratio_bound (hawkesPhi_pos hαCur hγCur hN k) hlamCur
        (hawkesPhi_pos hα hγ hN k) hlam
  have hsum_zero :
      (μCur / lamCur - μ / lam) + ∑ l ∈ Finset.range k, ∑ j : Fin m,
        (hawkesPhi αCur γCur ΔN k l j / lamCur - hawkesPhi α γ ΔN k l j / lam) = 0 := by
    simp_rw [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
    have h1 : lamCur = μCur + ∑ l ∈ Finset.range k, ∑ j : Fin m,
        hawkesPhi αCur γCur ΔN k l j := hawkesIntensityPairwise_def μCur αCur γCur ΔN k
    have h2 : lam = μ + ∑ l ∈ Finset.range k, ∑ j : Fin m,
        hawkesPhi α γ ΔN k l j := hawkesIntensityPairwise_def μ α γ ΔN k
    have h3 : (μCur * lamCur⁻¹ - μ * lam⁻¹) +
        ((∑ l ∈ Finset.range k, ∑ j : Fin m, hawkesPhi αCur γCur ΔN k l j) * lamCur⁻¹ -
          (∑ l ∈ Finset.range k, ∑ j : Fin m, hawkesPhi α γ ΔN k l j) * lam⁻¹) =
        lamCur * lamCur⁻¹ - lam * lam⁻¹ := by
      rw [h1, h2]; ring
    rw [h3, mul_inv_cancel₀ hlamCur.ne', mul_inv_cancel₀ hlam.ne', sub_self]
  have hdiff : jensenStepSurrogate ΔN k μ μCur α γ αCur γCur + Real.log lam =
      (μCur / lamCur) * (Real.log lam - Real.log ((lamCur / μCur) * μ)) +
      ∑ l ∈ Finset.range k, ∑ j : Fin m,
        (if ΔN l j = 0 then 0 else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
          (Real.log lam - Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) *
            hawkesPhi α γ ΔN k l j))) := by
    rw [jensenStepSurrogate_def]
    nth_rw 1 [hlog_split]
    have hsub :
        (∑ l ∈ Finset.range k, ∑ j : Fin m,
          if ΔN l j = 0 then 0 else (hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log lam) -
        (∑ l ∈ Finset.range k, ∑ j : Fin m,
          if ΔN l j = 0 then 0 else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
            Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) * hawkesPhi α γ ΔN k l j)) =
        ∑ l ∈ Finset.range k, ∑ j : Fin m,
          if ΔN l j = 0 then 0 else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
            (Real.log lam - Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) *
              hawkesPhi α γ ΔN k l j)) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hbase_diff :
        -(μCur / lamCur) * Real.log ((lamCur / μCur) * μ) + (μCur / lamCur) * Real.log lam =
          (μCur / lamCur) * (Real.log lam - Real.log ((lamCur / μCur) * μ)) := by ring
    linarith [hsub, hbase_diff]
  have hbound :
      (μCur / lamCur - μ / lam) + ∑ l ∈ Finset.range k, ∑ j : Fin m,
          (hawkesPhi αCur γCur ΔN k l j / lamCur - hawkesPhi α γ ΔN k l j / lam) ≤
        jensenStepSurrogate ΔN k μ μCur α γ αCur γCur + Real.log lam := by
    rw [hdiff]; exact add_le_add hbase hcross
  rw [hsum_zero] at hbound
  linarith

/-- Tightness of `jensenStepSurrogate` at the expansion point `(μCur, αCur, γCur)`. -/
theorem jensenStepSurrogate_self {m : ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 ≤ αCur j) (hγCur : ∀ j, 0 ≤ γCur j)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    jensenStepSurrogate ΔN k μCur μCur αCur γCur αCur γCur =
      -Real.log (hawkesIntensityPairwise μCur αCur γCur ΔN k) := by
  set lamCur := hawkesIntensityPairwise μCur αCur γCur ΔN k
  rw [jensenStepSurrogate_def, div_mul_cancel₀ lamCur hμCur.ne']
  have hsum :
      ∑ l ∈ Finset.range k, ∑ j : Fin m,
        (if ΔN l j = 0 then 0
        else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
          Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) * hawkesPhi αCur γCur ΔN k l j)) =
      (∑ l ∈ Finset.range k, ∑ j : Fin m,
        if ΔN l j = 0 then 0 else hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log lamCur := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hN
    · simp
    · by_cases hφ : hawkesPhi αCur γCur ΔN k l j = 0
      · simp [hφ]
      · rw [div_mul_cancel₀ lamCur hφ]
  rw [hsum]
  have hweights := jensen_weights_sum_one hμCur hαCur hγCur ΔN k
  dsimp only at hweights
  calc -(μCur / lamCur) * Real.log lamCur -
        (∑ l ∈ Finset.range k, ∑ j : Fin m,
          if ΔN l j = 0 then 0 else hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log lamCur
      = -(μCur / lamCur + ∑ l ∈ Finset.range k, ∑ j : Fin m,
          if ΔN l j = 0 then 0 else hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log lamCur := by
        ring
    _ = -Real.log lamCur := by rw [hweights, neg_one_mul]

/-- Constant (in `μ` and `α`) component of `jensenStepSurrogate`. -/
noncomputable def jensenStepConst {m : ℕ} (ΔN : ℕ → Fin m → ℕ) (k : ℕ)
    (μCur : ℝ) (γ αCur γCur : Fin m → ℝ) : ℝ :=
  let lamCur := hawkesIntensityPairwise μCur αCur γCur ΔN k
  (-(μCur / lamCur) * Real.log (lamCur / μCur)) -
    ∑ l ∈ Finset.range k, ∑ j : Fin m,
      if ΔN l j = 0 then 0
      else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
        Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) *
          (γ j ^ (k - l - 1) * (ΔN l j : ℝ)))

/-- Defining equation for `jensenStepConst`. -/
theorem jensenStepConst_def {m : ℕ} (ΔN : ℕ → Fin m → ℕ) (k : ℕ)
    (μCur : ℝ) (γ αCur γCur : Fin m → ℝ) :
    jensenStepConst ΔN k μCur γ αCur γCur =
      -(μCur / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
          Real.log (hawkesIntensityPairwise μCur αCur γCur ΔN k / μCur) -
        ∑ l ∈ Finset.range k, ∑ j : Fin m,
          if ΔN l j = 0 then 0
          else (hawkesPhi αCur γCur ΔN k l j / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
            Real.log ((hawkesIntensityPairwise μCur αCur γCur ΔN k /
              hawkesPhi αCur γCur ΔN k l j) * (γ j ^ (k - l - 1) * (ΔN l j : ℝ))) :=
  rfl

/-- Separation of `jensenStepSurrogate` into a `(μ, α)`-independent constant and decoupled
logarithmic terms in `μ` and each `α j`. -/
theorem jensenStepSurrogate_decomp {m : ℕ} {μ μCur : ℝ} {α γ αCur γCur : Fin m → ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hγ : ∀ j, 0 < γ j)
    (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    let lamCur := hawkesIntensityPairwise μCur αCur γCur ΔN k
    jensenStepSurrogate ΔN k μ μCur α γ αCur γCur =
      jensenStepConst ΔN k μCur γ αCur γCur -
        (μCur / lamCur) * Real.log μ -
        ∑ j : Fin m, (∑ l ∈ Finset.range k, hawkesPhi αCur γCur ΔN k l j / lamCur) *
          Real.log (α j) := by
  intro lamCur
  have hlamCur : 0 < lamCur :=
    hawkesIntensityPairwise_pos hμCur (fun j ↦ (hαCur j).le) (fun j ↦ (hγCur j).le) ΔN k
  rw [jensenStepSurrogate_def, jensenStepConst_def,
    Real.log_mul (div_pos hlamCur hμCur).ne' hμ.ne']
  have hsum :
      ∑ l ∈ Finset.range k, ∑ j : Fin m,
        (if ΔN l j = 0 then 0
        else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
          Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) * hawkesPhi α γ ΔN k l j)) =
      (∑ l ∈ Finset.range k, ∑ j : Fin m,
        if ΔN l j = 0 then 0
        else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
          Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) *
            (γ j ^ (k - l - 1) * (ΔN l j : ℝ)))) +
      ∑ j : Fin m, (∑ l ∈ Finset.range k, hawkesPhi αCur γCur ΔN k l j / lamCur) *
        Real.log (α j) := by
    have hrhs :
        ∑ j : Fin m, (∑ l ∈ Finset.range k, hawkesPhi αCur γCur ΔN k l j / lamCur) *
          Real.log (α j) =
        ∑ l ∈ Finset.range k, ∑ j : Fin m,
          (hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log (α j) := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hrhs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hN
    · simp [hawkesPhi_def, hN]
    · have hφCur : 0 < hawkesPhi αCur γCur ΔN k l j := hawkesPhi_pos hαCur hγCur hN k
      have hcast : (0 : ℝ) < (ΔN l j : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
      have hrem : 0 < (lamCur / hawkesPhi αCur γCur ΔN k l j) *
          (γ j ^ (k - l - 1) * (ΔN l j : ℝ)) :=
        mul_pos (div_pos hlamCur hφCur) (mul_pos (pow_pos (hγ j) _) hcast)
      have hmul :
          (lamCur / hawkesPhi αCur γCur ΔN k l j) * hawkesPhi α γ ΔN k l j =
          ((lamCur / hawkesPhi αCur γCur ΔN k l j) *
            (γ j ^ (k - l - 1) * (ΔN l j : ℝ))) * α j := by
        simp_rw [hawkesPhi_def]
        ring
      rw [hmul, Real.log_mul hrem.ne' (hα j).ne']
      ring
  rw [hsum]
  ring

/-- Exact MM surrogate for the node negative log-likelihood, summing the Jensen upper bounds
with the corrected `+` sign on `∑ k ∈ Finset.Icc 1 K, ΔN_self k * jensenStepSurrogate ...`. -/
noncomputable def mmExactSurrogate {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α γ αCur γCur +
    dt * ∑ k ∈ Finset.Icc 1 K, hawkesIntensityPairwise μ α γ ΔN k

/-- Defining equation for `mmExactSurrogate`. -/
theorem mmExactSurrogate_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ) :
    mmExactSurrogate K ΔN_self ΔN dt μ μCur α γ αCur γCur =
      ∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α γ αCur γCur +
        dt * ∑ k ∈ Finset.Icc 1 K, hawkesIntensityPairwise μ α γ ΔN k :=
  rfl

/-- Majorization property: `nodeNegLogLik` is bounded above by `mmExactSurrogate`. -/
theorem mmExactSurrogate_majorizes {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt : ℝ) {μ μCur : ℝ} {α γ αCur γCur : Fin m → ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hγ : ∀ j, 0 < γ j)
    (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j) :
    nodeNegLogLik K ΔN_self ΔN dt μ α γ ≤
      mmExactSurrogate K ΔN_self ΔN dt μ μCur α γ αCur γCur := by
  rw [nodeNegLogLik_def, mmExactSurrogate_def]
  refine add_le_add ?_ le_rfl
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hstep := neg_log_le_jensenStepSurrogate hμ hμCur hα hγ hαCur hγCur ΔN k
  have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (ΔN_self k))
  linarith

/-- Tightness of `mmExactSurrogate` at the anchor point `(μCur, αCur, γCur)`. -/
theorem mmExactSurrogate_self {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt : ℝ) {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 ≤ αCur j) (hγCur : ∀ j, 0 ≤ γCur j) :
    mmExactSurrogate K ΔN_self ΔN dt μCur μCur αCur γCur αCur γCur =
      nodeNegLogLik K ΔN_self ΔN dt μCur αCur γCur := by
  rw [mmExactSurrogate_def, nodeNegLogLik_def]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [jensenStepSurrogate_self hμCur hαCur hγCur ΔN k]
  ring

end

end Papers.arxiv_2504_20758
