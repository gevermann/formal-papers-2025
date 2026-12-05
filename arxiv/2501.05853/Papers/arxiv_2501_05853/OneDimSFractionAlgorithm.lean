module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05853.OneDimJFractionAlgorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Iterated 1D S-Fraction Schur Algorithms and Regularity

This module develops the iterated odd and even S-fraction Schur algorithms of `arXiv:2501.05853v1`,
Section 1, on top of `OneDimJFractionAlgorithm`.

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `sFracSeqBy`, `sFracAtomMOf`, `sFracAtomLOf`, `sFracMidSeqOf`: iterated S-fraction residual
  sequences and atom polynomials `(m_j, l_j)`.
* `hasInvPowerAsymptotic_oddSFraction_spec`, `hasInvPowerAsymptotic_oddSFraction_iff`,
  `hasInvPowerAsymptotic_oddSFraction_resolvent_iff`: iterated odd S-fraction characterization
  (`\label{2p.pr.alg1}`, `\eqref{5p.eq:3.6*9}`--`\eqref{eq:l_j0xxx1}`).
* `hasInvPowerAsymptotic_evenSFraction_spec`, `hasInvPowerAsymptotic_evenSFraction_iff`,
  `hasInvPowerAsymptotic_evenSFraction_resolvent_iff`: iterated even S-fraction characterization
  (`\label{14p.int.th_ind**}`, `\eqref{5p.eq:f1}`--`\eqref{eq:tau_j009}`).
* `sFrac_stepSpecs_of_nuMuIndices`, `sFrac_toeplitz_equations_at_step`: canonical `(ν, μ)` index
  witness and step Toeplitz inverse equations (`lines 282-290`).
* `sFracAtomLOf_const_of_gap_zero`, `sFracAtomLOf_const_of_isRegularEvenUpTo`,
  `sFracAtomLOf_const_of_isRegularSeq`: constant-`l_j` remark for regular sequences
  (`lines 325-327`).

## Source correspondence

* `\label{2p.pr.alg1}`, `\eqref{5p.eq:3.6*9}`--`\eqref{eq:l_j0xxx1}`, `lines 282-290` —
  `sFracSeqBy`, `sFracAtomMOf`, `sFracAtomLOf`, `hasInvPowerAsymptotic_oddSFraction_iff`,
  `sFrac_toeplitz_equations_at_step`.
* `\label{14p.int.th_ind**}`, `\eqref{5p.eq:f1}`, `\eqref{eq:tau_j009}` —
  `hasInvPowerAsymptotic_evenSFraction_iff`.
* `Remark` (`lines 325-327`) — `sFracAtomLOf_const_of_gap_zero`,
  `sFracAtomLOf_const_of_isRegularEvenUpTo`, `sFracAtomLOf_const_of_isRegularSeq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter Matrix Polynomial
open scoped OnePoint Topology

/-! ### 1. Iterated S-Fraction Sequences and Atom Polynomials -/

/-- Iterated S-fraction residual sequence `s^{(2j+1)}` (`j = 0` is `s^{(1)} = s`) parameterized
by step widths `νStep` and gap widths `μGapStep`. -/
def sFracSeqBy {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) : ℕ → ℕ → K
  | 0 => s
  | j + 1 => sFracNextSeq (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j)

/-- Defining formula for `sFracSeqBy`. -/
theorem sFracSeqBy_def {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    sFracSeqBy νStep μGapStep s j =
      match j with
      | 0 => s
      | k + 1 => sFracNextSeq (sFracSeqBy νStep μGapStep s k) (νStep k) (μGapStep k) := by
  cases j <;> rfl

@[simp, grind =]
theorem sFracSeqBy_zero {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) :
    sFracSeqBy νStep μGapStep s 0 = s := by simp [sFracSeqBy_def]

@[simp, grind =]
theorem sFracSeqBy_succ {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    sFracSeqBy νStep μGapStep s (j + 1) =
      sFracNextSeq (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) := by
  rw [sFracSeqBy_def]

/-- `1`-indexed S-fraction polynomial atom `m_j(z)` (`j ≥ 1`, `m_0 = 0`) from `\eqref{eqimnm1:}`. -/
def sFracAtomMOf {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) : ℕ → K[X]
  | 0 => 0
  | j + 1 => sFracAtomM (sFracSeqBy νStep μGapStep s j) (νStep j)

/-- Defining formula for `sFracAtomMOf`. -/
theorem sFracAtomMOf_def {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    sFracAtomMOf νStep μGapStep s j =
      match j with
      | 0 => 0
      | k + 1 => sFracAtomM (sFracSeqBy νStep μGapStep s k) (νStep k) := by
  cases j <;> rfl

@[simp, grind =]
theorem sFracAtomMOf_succ {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    sFracAtomMOf νStep μGapStep s (j + 1) =
      sFracAtomM (sFracSeqBy νStep μGapStep s j) (νStep j) := by
  rw [sFracAtomMOf_def]

/-- `1`-indexed S-fraction polynomial atom `l_j(z)` (`j ≥ 1`, `l_0 = 0`) from
`\eqref{eq:l_j0xxx1}`. -/
def sFracAtomLOf {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) : ℕ → K[X]
  | 0 => 0
  | j + 1 => sFracAtomL (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j)

/-- Defining formula for `sFracAtomLOf`. -/
theorem sFracAtomLOf_def {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    sFracAtomLOf νStep μGapStep s j =
      match j with
      | 0 => 0
      | k + 1 => sFracAtomL (sFracSeqBy νStep μGapStep s k) (νStep k) (μGapStep k) := by
  cases j <;> rfl

@[simp, grind =]
theorem sFracAtomLOf_succ {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    sFracAtomLOf νStep μGapStep s (j + 1) =
      sFracAtomL (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) := by
  rw [sFracAtomLOf_def]

/-- Intermediate residual sequence `s^{(2(j+1))}` (`r ≥ -1` shifted to `0`-based
`sFracRemainderG`). -/
def sFracMidSeqOf {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) (j : ℕ) : ℕ → K :=
  sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j)

/-- Defining formula for `sFracMidSeqOf`. -/
theorem sFracMidSeqOf_def {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    sFracMidSeqOf νStep μGapStep s j =
      sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) := by
  simp only [sFracMidSeqOf]

private lemma sFracSeqBy_shift {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K)
    (j : ℕ) :
    sFracSeqBy (fun i ↦ νStep (i + 1)) (fun i ↦ μGapStep (i + 1))
        (sFracNextSeq s (νStep 0) (μGapStep 0)) j =
      sFracSeqBy νStep μGapStep s (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih]

private lemma sFracAtomMOf_shift {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K)
    {j : ℕ} (hj : 1 ≤ j) :
    sFracAtomMOf (fun i ↦ νStep (i + 1)) (fun i ↦ μGapStep (i + 1))
        (sFracNextSeq s (νStep 0) (μGapStep 0)) j =
      sFracAtomMOf νStep μGapStep s (j + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [sFracAtomMOf_succ, sFracSeqBy_shift]

private lemma sFracAtomLOf_shift {K : Type*} [Field K] (νStep μGapStep : ℕ → ℕ) (s : ℕ → K)
    {j : ℕ} (hj : 1 ≤ j) :
    sFracAtomLOf (fun i ↦ νStep (i + 1)) (fun i ↦ μGapStep (i + 1))
        (sFracNextSeq s (νStep 0) (μGapStep 0)) j =
      sFracAtomLOf νStep μGapStep s (j + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [sFracAtomLOf_succ, sFracSeqBy_shift]

private lemma resolventMatrix_shift_congr {m₁ m₂ l₁ l₂ : ℕ → Polynomial ℝ}
    (hm : ∀ j ≥ 1, m₁ j = m₂ j) (hl : ∀ j ≥ 1, l₁ j = l₂ j) (k : ℕ) (w : ℂ) :
    resolventMatrix m₁ l₁ k w = resolventMatrix m₂ l₂ k w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [resolventMatrix_def m₁ l₁ (k + 1) w, resolventMatrix_def m₂ l₂ (k + 1) w]
    dsimp only
    rw [ih]
    split_ifs
    · rw [hm (k / 2 + 1) (Nat.succ_pos _)]
    · rw [hl (k / 2 + 1) (Nat.succ_pos _)]

private lemma oddSFraction_shift_congr {m₁ m₂ l₁ l₂ : ℕ → Polynomial ℝ}
    (hm : ∀ j ≥ 1, m₁ j = m₂ j) (hl : ∀ j ≥ 1, l₁ j = l₂ j) {N : ℕ} (hN : 1 ≤ N)
    (w : ℂ) (τ : OnePoint ℂ) :
    oddSFraction m₁ l₁ N w τ = oddSFraction m₂ l₂ N w τ := by
  rw [oddSFraction_eq_mobiusAct_resolventMatrix _ _ hN,
    oddSFraction_eq_mobiusAct_resolventMatrix _ _ hN,
    resolventMatrix_shift_congr hm hl]

private lemma evenSFraction_shift_congr {m₁ m₂ l₁ l₂ : ℕ → Polynomial ℝ}
    (hm : ∀ j ≥ 1, m₁ j = m₂ j) (hl : ∀ j ≥ 1, l₁ j = l₂ j) {N : ℕ} (hN : 1 ≤ N)
    (w : ℂ) (τ : OnePoint ℂ) :
    evenSFraction m₁ l₁ N w τ = evenSFraction m₂ l₂ N w τ := by
  rw [evenSFraction_eq_mobiusAct_resolventMatrix _ _ hN,
    evenSFraction_eq_mobiusAct_resolventMatrix _ _ hN,
    resolventMatrix_shift_congr hm hl]

private lemma mobiusAct_stepM_stepL_coe {p q : Polynomial ℝ} {w z : ℂ}
    (hz2 : Polynomial.aeval w q + z ≠ 0)
    (hz1 : -w * Polynomial.aeval w p + (Polynomial.aeval w q + z)⁻¹ ≠ 0) :
    mobiusAct (stepMatrixM p w * stepMatrixL q w) (z : OnePoint ℂ) =
      (((-w * Polynomial.aeval w p + (Polynomial.aeval w q + z)⁻¹)⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [mobiusAct_mul (by simp), mobiusAct_stepMatrixL, onePointAdd_coe, mobiusAct_stepMatrixM,
    onePointInv_coe_of_ne_zero hz2, onePointAdd_coe, onePointInv_coe_of_ne_zero hz1]

/-! ### 2. Iterated Odd S-Fraction Algorithm (`\label{2p.pr.alg1}`) -/

/-- **Iterated odd S-fraction step invariance** (`\label{2p.pr.alg1}`): iff characterization of
solutions to the order-`2 * (∑ j ∈ range N, νStep j + ∑ j ∈ range (N - 1), μGapStep j) - 2`
moment problem via `oddSFraction` with `1 / τ = o(w)`, together with eventual finiteness. -/
theorem hasInvPowerAsymptotic_oddSFraction_spec {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {N : ℕ} (hN : 1 ≤ N) :
    ∀ (s : ℕ → ℝ) (νStep μGapStep : ℕ → ℕ),
      (∀ j < N, 1 ≤ νStep j ∧
        (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0) ∧
        sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0) →
      (∀ j < N - 1,
        (∀ r < μGapStep j, sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) r = 0) ∧
        sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) ≠ 0) →
      (∀ F : α → ℂ,
        HasInvPowerAsymptotic ℱ w s
            (2 * (∑ j ∈ Finset.range N, νStep j + ∑ j ∈ Finset.range (N - 1), μGapStep j) - 2)
            F ↔
          ∃ τ : α → OnePoint ℂ, HasInvLittleO ℱ w τ ∧
            ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
              oddSFraction (sFracAtomMOf νStep μGapStep s)
                (sFracAtomLOf νStep μGapStep s) N (w x) (τ x)) ∧
      (∀ τ : α → OnePoint ℂ, HasInvLittleO ℱ w τ →
        (∀ᶠ x in ℱ, ∃ f : ℂ,
          oddSFraction (sFracAtomMOf νStep μGapStep s) (sFracAtomLOf νStep μGapStep s)
            N (w x) (τ x) = ↑f) ∧
          HasInvPowerAsymptotic ℱ w s
            (2 * (∑ j ∈ Finset.range N, νStep j + ∑ j ∈ Finset.range (N - 1), μGapStep j) - 2)
            (fun y ↦ ((oddSFraction (sFracAtomMOf νStep μGapStep s)
              (sFracAtomLOf νStep μGapStep s) N (w y) (τ y)).elim 0 id))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction k with
  | zero =>
    intro s νStep μGapStep hνSpec _
    obtain ⟨hν0, hz0, hne0⟩ := hνSpec 0 Nat.one_pos
    rw [sFracSeqBy_zero] at hz0 hne0
    have hm1 : sFracAtomMOf νStep μGapStep s 1 = sFracAtomM s (νStep 0) := by
      simp [sFracAtomMOf_succ]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, Finset.range_zero,
      Finset.sum_empty, add_zero]
    constructor
    · intro F
      rw [hasInvPowerAsymptotic_oddSFraction_one_iff hw hν0 hz0 hne0]
      refine exists_congr fun τ ↦ and_congr_right fun _ ↦ ?_
      simp [oddSFraction_one]
    · intro τ hτ₀
      obtain ⟨σ, hτ, ho⟩ := hasInvLittleO_iff.mp hτ₀
      have hden := eventually_w_mul_sFracAtomM_add_ne_zero_of_isLittleO_w hw hν0 hz0 hne0 ho
      have hcoe : ∀ᶠ x in ℱ, ∃ f : ℂ,
          oddSFraction (sFracAtomMOf νStep μGapStep s) (sFracAtomLOf νStep μGapStep s)
            1 (w x) (τ x) = ↑f := by
        filter_upwards [hτ, hden] with x hτx hdx
        refine ⟨(-w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) + σ x)⁻¹, ?_⟩
        rw [oddSFraction_one, hm1, hτx, onePointInv_onePointInv, onePointAdd_coe,
          onePointInv_coe_of_ne_zero hdx]
      refine ⟨hcoe, ?_⟩
      rw [hasInvPowerAsymptotic_oddSFraction_one_iff hw hν0 hz0 hne0]
      refine ⟨τ, hτ₀, ?_⟩
      filter_upwards [hcoe] with x ⟨f, hf⟩
      have hf' := hf
      rw [hf', OnePoint.elim_some, id_eq]
      rw [oddSFraction_one, hm1] at hf'
      rw [oddSFraction_one]
      exact hf'.symm
  | succ k ih =>
    intro s νStep μGapStep hνSpec hμSpec
    obtain ⟨hν0, hz0, hne0⟩ := hνSpec 0 (Nat.zero_lt_succ _)
    obtain ⟨hg0, hgne⟩ := hμSpec 0 (Nat.zero_lt_succ _)
    rw [sFracSeqBy_zero] at hz0 hne0 hg0 hgne
    let s₃ := sFracNextSeq s (νStep 0) (μGapStep 0)
    let ν₁ : ℕ → ℕ := fun i ↦ νStep (i + 1)
    let μ₁ : ℕ → ℕ := fun i ↦ μGapStep (i + 1)
    have hν₁ : ∀ j < k + 1, 1 ≤ ν₁ j ∧
        (∀ r < ν₁ j - 1, sFracSeqBy ν₁ μ₁ s₃ j r = 0) ∧
        sFracSeqBy ν₁ μ₁ s₃ j (ν₁ j - 1) ≠ 0 := fun j hj ↦ by
      simpa [ν₁, μ₁, s₃, sFracSeqBy_shift] using hνSpec (j + 1) (by omega)
    have hμ₁ : ∀ j < k + 1 - 1,
        (∀ r < μ₁ j, sFracRemainderG (sFracSeqBy ν₁ μ₁ s₃ j) (ν₁ j) r = 0) ∧
        sFracRemainderG (sFracSeqBy ν₁ μ₁ s₃ j) (ν₁ j) (μ₁ j) ≠ 0 := fun j hj ↦ by
      simpa [ν₁, μ₁, s₃, sFracSeqBy_shift] using hμSpec (j + 1) (by omega)
    obtain ⟨ihIff, ihFin⟩ := ih s₃ ν₁ μ₁ hν₁ hμ₁
    have hsum_ν : ∑ j ∈ Finset.range (k + 1 + 1), νStep j =
        νStep 0 + ∑ j ∈ Finset.range (k + 1), ν₁ j :=
      (Finset.sum_range_succ' νStep (k + 1)).trans (add_comm _ _)
    have hsum_μ : ∑ j ∈ Finset.range (k + 1 + 1 - 1), μGapStep j =
        μGapStep 0 + ∑ j ∈ Finset.range (k + 1 - 1), μ₁ j := by
      rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
      exact (Finset.sum_range_succ' μGapStep k).trans (add_comm _ _)
    have hsum_ν1_pos : 1 ≤ ∑ j ∈ Finset.range (k + 1), ν₁ j := by
      calc
        1 ≤ ν₁ 0 := (hν₁ 0 (Nat.zero_lt_succ _)).1
        _ ≤ ∑ j ∈ Finset.range (k + 1), ν₁ j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    have hℓ_ge : 2 * (νStep 0 + μGapStep 0) ≤
        2 * (∑ j ∈ Finset.range (k + 1 + 1), νStep j +
          ∑ j ∈ Finset.range (k + 1 + 1 - 1), μGapStep j) - 2 := by
      rw [hsum_ν, hsum_μ]; omega
    have hℓ_sub : 2 * (∑ j ∈ Finset.range (k + 1 + 1), νStep j +
          ∑ j ∈ Finset.range (k + 1 + 1 - 1), μGapStep j) - 2 -
        2 * (νStep 0 + μGapStep 0) =
        2 * (∑ j ∈ Finset.range (k + 1), ν₁ j +
          ∑ j ∈ Finset.range (k + 1 - 1), μ₁ j) - 2 := by
      rw [hsum_ν, hsum_μ]; omega
    let m := sFracAtomMOf νStep μGapStep s
    let l := sFracAtomLOf νStep μGapStep s
    let m₁ := sFracAtomMOf ν₁ μ₁ s₃
    let l₁ := sFracAtomLOf ν₁ μ₁ s₃
    have hm_sh : ∀ j ≥ 1, m₁ j = m (j + 1) := fun j hj ↦ sFracAtomMOf_shift νStep μGapStep s hj
    have hl_sh : ∀ j ≥ 1, l₁ j = l (j + 1) := fun j hj ↦ sFracAtomLOf_shift νStep μGapStep s hj
    have hm_zero : m 1 = sFracAtomM s (νStep 0) := by simp [m]
    have hl_zero : l 1 = sFracAtomL s (νStep 0) (μGapStep 0) := by simp [l]
    constructor
    · intro F
      rw [hasInvPowerAsymptotic_sStep_succ_iff hw hν0 hℓ_ge hz0 hne0 hg0 hgne, hℓ_sub]
      constructor
      · rintro ⟨f₃, hf₃, hrel⟩
        obtain ⟨τ, hτ, hEq₃⟩ := (ihIff f₃).mp hf₃
        refine ⟨τ, hτ, ?_⟩
        filter_upwards [hrel, hEq₃] with x ⟨hFx, hdx2, hf₃x⟩ hx3
        rw [oddSFraction_succ_eq_step m l (Nat.succ_pos k),
          ← oddSFraction_shift_congr hm_sh hl_sh (Nat.succ_pos k), ← hx3]
        have hz2 : Polynomial.aeval (w x) (l 1) + f₃ x ≠ 0 := by
          rw [hl_zero, hf₃x, add_sub_cancel]; exact inv_ne_zero hdx2
        have hz1 : -w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + f₃ x)⁻¹ ≠ 0 := by
          rw [hl_zero, hm_zero, hf₃x, add_sub_cancel, inv_inv]
          have hcalc : -w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) +
              (w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) + (F x)⁻¹) = (F x)⁻¹ := by
            ring
          rw [hcalc]; exact inv_ne_zero hFx
        rw [mobiusAct_stepM_stepL_coe hz2 hz1, OnePoint.coe_eq_coe, hl_zero, hm_zero, hf₃x,
          add_sub_cancel, inv_inv]
        have hcalc : -w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) +
            (w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) + (F x)⁻¹) = (F x)⁻¹ := by
          ring
        rw [hcalc, inv_inv]
      · rintro ⟨τ, hτ, hEq⟩
        obtain ⟨hfin₁, hf₁⟩ := ihFin τ hτ
        let f₃ : α → ℂ := fun y ↦ (oddSFraction m₁ l₁ (k + 1) (w y) (τ y)).elim 0 id
        have hf₃_o : f₃ =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
          tendsto_zero_of_hasInvPowerAsymptotic hw hf₁
        have hdz2 := eventually_sFracAtomL_add_ne_zero_of_littleO hw hg0 hgne hf₃_o
        have hinv_O1 := inv_sFracAtomL_add_isBigO_one hw hg0 hgne hf₃_o
        have hdz1 := eventually_w_mul_sFracAtomM_add_ne_zero_of_isBigO_one hw hν0 hz0 hne0 hinv_O1
        refine ⟨f₃, hf₁, ?_⟩
        filter_upwards [hEq, hfin₁, hdz2, hdz1] with x hx ⟨v₃, hv₃⟩ h2 h1
        have hf₃x : f₃ x = v₃ := by dsimp only [f₃]; rw [hv₃, OnePoint.elim_some, id_eq]
        rw [oddSFraction_succ_eq_step m l (Nat.succ_pos k),
          ← oddSFraction_shift_congr hm_sh hl_sh (Nat.succ_pos k), hv₃] at hx
        have h2' : Polynomial.aeval (w x) (l 1) + v₃ ≠ 0 := by
          rw [hl_zero, ← hf₃x]; exact h2
        have h1' : -w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ ≠ 0 := by
          rw [hm_zero, hl_zero, ← hf₃x]; exact h1
        rw [mobiusAct_stepM_stepL_coe h2' h1', OnePoint.coe_eq_coe] at hx
        have hFx : F x ≠ 0 := by rw [hx]; exact inv_ne_zero h1'
        have hFxinv : (F x)⁻¹ = -w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ := by rw [hx, inv_inv]
        have hmid : w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) + (F x)⁻¹ =
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ := by
          rw [hFxinv, hm_zero]; ring
        refine ⟨hFx, ?_, ?_⟩
        · rw [hmid]; exact inv_ne_zero h2'
        · rw [hmid, inv_inv, hl_zero, hf₃x]; ring
    · intro τ hτ
      obtain ⟨hfin₁, hf₁⟩ := ihFin τ hτ
      let f₃ : α → ℂ := fun y ↦ (oddSFraction m₁ l₁ (k + 1) (w y) (τ y)).elim 0 id
      have hf₃_o : f₃ =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
        tendsto_zero_of_hasInvPowerAsymptotic hw hf₁
      have hdz2 := eventually_sFracAtomL_add_ne_zero_of_littleO hw hg0 hgne hf₃_o
      have hinv_O1 := inv_sFracAtomL_add_isBigO_one hw hg0 hgne hf₃_o
      have hdz1 := eventually_w_mul_sFracAtomM_add_ne_zero_of_isBigO_one hw hν0 hz0 hne0 hinv_O1
      have hfin : ∀ᶠ x in ℱ, ∃ f : ℂ,
          oddSFraction m l (k + 1 + 1) (w x) (τ x) = ↑f := by
        filter_upwards [hfin₁, hdz2, hdz1] with x ⟨v₃, hv₃⟩ h2 h1
        have hf₃x : f₃ x = v₃ := by dsimp only [f₃]; rw [hv₃, OnePoint.elim_some, id_eq]
        have h2' : Polynomial.aeval (w x) (l 1) + v₃ ≠ 0 := by
          rw [hl_zero, ← hf₃x]; exact h2
        have h1' : -w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ ≠ 0 := by
          rw [hm_zero, hl_zero, ← hf₃x]; exact h1
        rw [oddSFraction_succ_eq_step m l (Nat.succ_pos k),
          ← oddSFraction_shift_congr hm_sh hl_sh (Nat.succ_pos k), hv₃,
          mobiusAct_stepM_stepL_coe h2' h1']
        exact ⟨_, rfl⟩
      refine ⟨hfin, ?_⟩
      rw [hasInvPowerAsymptotic_sStep_succ_iff hw hν0 hℓ_ge hz0 hne0 hg0 hgne, hℓ_sub]
      refine ⟨f₃, hf₁, ?_⟩
      filter_upwards [hfin₁, hdz2, hdz1] with x ⟨v₃, hv₃⟩ h2 h1
      have hf₃x : f₃ x = v₃ := by dsimp only [f₃]; rw [hv₃, OnePoint.elim_some, id_eq]
      have h2' : Polynomial.aeval (w x) (l 1) + v₃ ≠ 0 := by
        rw [hl_zero, ← hf₃x]; exact h2
      have h1' : -w x * Polynomial.aeval (w x) (m 1) +
          (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ ≠ 0 := by
        rw [hm_zero, hl_zero, ← hf₃x]; exact h1
      have hod : oddSFraction m l (k + 1 + 1) (w x) (τ x) =
          (((-w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹)⁻¹ : ℂ) : OnePoint ℂ) := by
        rw [oddSFraction_succ_eq_step m l (Nat.succ_pos k),
          ← oddSFraction_shift_congr hm_sh hl_sh (Nat.succ_pos k), hv₃,
          mobiusAct_stepM_stepL_coe h2' h1']
      have hFx : (-w x * Polynomial.aeval (w x) (m 1) +
          (Polynomial.aeval (w x) (l 1) + v₃)⁻¹)⁻¹ ≠ 0 := inv_ne_zero h1'
      have hmid : w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) +
          ((-w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹)⁻¹)⁻¹ =
          (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ := by
        rw [inv_inv, hm_zero]; ring
      change (let f := _; f ≠ 0 ∧ _ ∧ _)
      dsimp only
      rw [hod, OnePoint.elim_some, id_eq]
      refine ⟨hFx, ?_, ?_⟩
      · rw [hmid]; exact inv_ne_zero h2'
      · rw [hmid, inv_inv, hl_zero, hf₃x]; ring

/-- **Iterated odd S-fraction representation** (`\label{2p.pr.alg1}`): iff characterization of
solutions via `oddSFraction` (equivalently `mobiusAct (resolventMatrix ... (2 * N - 1) (w x))`). -/
theorem hasInvPowerAsymptotic_oddSFraction_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {νStep μGapStep : ℕ → ℕ} {N : ℕ} {F : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (hN : 1 ≤ N)
    (hνSpec : ∀ j < N, 1 ≤ νStep j ∧
      (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0) ∧
      sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0)
    (hμSpec : ∀ j < N - 1,
      (∀ r < μGapStep j, sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) r = 0) ∧
      sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s
        (2 * (∑ j ∈ Finset.range N, νStep j + ∑ j ∈ Finset.range (N - 1), μGapStep j) - 2) F ↔
      ∃ τ : α → OnePoint ℂ, HasInvLittleO ℱ w τ ∧
        ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
          oddSFraction (sFracAtomMOf νStep μGapStep s)
            (sFracAtomLOf νStep μGapStep s) N (w x) (τ x) :=
  (hasInvPowerAsymptotic_oddSFraction_spec hw hN s νStep μGapStep hνSpec hμSpec).1 F

/-- **Iterated odd S-fraction resolvent representation** in terms of
`resolventMatrix` (`W_{2N-1}`). -/
theorem hasInvPowerAsymptotic_oddSFraction_resolvent_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {νStep μGapStep : ℕ → ℕ} {N : ℕ} {F : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (hN : 1 ≤ N)
    (hνSpec : ∀ j < N, 1 ≤ νStep j ∧
      (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0) ∧
      sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0)
    (hμSpec : ∀ j < N - 1,
      (∀ r < μGapStep j, sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) r = 0) ∧
      sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s
        (2 * (∑ j ∈ Finset.range N, νStep j + ∑ j ∈ Finset.range (N - 1), μGapStep j) - 2) F ↔
      ∃ τ : α → OnePoint ℂ, HasInvLittleO ℱ w τ ∧
        ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
          mobiusAct (resolventMatrix (sFracAtomMOf νStep μGapStep s)
            (sFracAtomLOf νStep μGapStep s) (2 * N - 1) (w x)) (τ x) := by
  rw [hasInvPowerAsymptotic_oddSFraction_iff hw hN hνSpec hμSpec]
  refine exists_congr fun τ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [oddSFraction_eq_mobiusAct_resolventMatrix _ _ hN]

/-! ### 3. Iterated Even S-Fraction Algorithm (`\label{14p.int.th_ind**}`) -/

/-- **Iterated even S-fraction step invariance** (`\label{14p.int.th_ind**}`): iff
characterization of solutions to the order-`2 * (∑ j ∈ range N, (νStep j + μGapStep j)) - 1`
moment problem via `evenSFraction` with `τ = o(1)`, together with eventual finiteness. -/
theorem hasInvPowerAsymptotic_evenSFraction_spec {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {N : ℕ} (hN : 1 ≤ N) :
    ∀ (s : ℕ → ℝ) (νStep μGapStep : ℕ → ℕ),
      (∀ j < N, 1 ≤ νStep j ∧
        (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0) ∧
        sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0) →
      (∀ j < N,
        (∀ r < μGapStep j, sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) r = 0) ∧
        sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) ≠ 0) →
      (∀ F : α → ℂ,
        HasInvPowerAsymptotic ℱ w s
            (2 * (∑ j ∈ Finset.range N, (νStep j + μGapStep j)) - 1) F ↔
          ∃ τ : α → ℂ, τ =o[ℱ] (fun _ ↦ (1 : ℂ)) ∧
            ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
              evenSFraction (sFracAtomMOf νStep μGapStep s)
                (sFracAtomLOf νStep μGapStep s) N (w x) (τ x : OnePoint ℂ)) ∧
      (∀ τ : α → ℂ, τ =o[ℱ] (fun _ ↦ (1 : ℂ)) →
        (∀ᶠ x in ℱ, ∃ f : ℂ,
          evenSFraction (sFracAtomMOf νStep μGapStep s) (sFracAtomLOf νStep μGapStep s)
            N (w x) (τ x : OnePoint ℂ) = ↑f) ∧
          HasInvPowerAsymptotic ℱ w s
            (2 * (∑ j ∈ Finset.range N, (νStep j + μGapStep j)) - 1)
            (fun y ↦ ((evenSFraction (sFracAtomMOf νStep μGapStep s)
              (sFracAtomLOf νStep μGapStep s) N (w y) (τ y : OnePoint ℂ)).elim 0 id))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction k with
  | zero =>
    intro s νStep μGapStep hνSpec hμSpec
    obtain ⟨hν0, hz0, hne0⟩ := hνSpec 0 Nat.one_pos
    obtain ⟨hg0, hgne⟩ := hμSpec 0 Nat.one_pos
    rw [sFracSeqBy_zero] at hz0 hne0 hg0 hgne
    have hm1 : sFracAtomMOf νStep μGapStep s 1 = sFracAtomM s (νStep 0) := by
      simp [sFracAtomMOf_succ]
    have hl1 : sFracAtomLOf νStep μGapStep s 1 = sFracAtomL s (νStep 0) (μGapStep 0) := by
      simp [sFracAtomLOf_succ]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have hev1 : ∀ (x : ℂ) (τx : OnePoint ℂ),
        evenSFraction (sFracAtomMOf νStep μGapStep s) (sFracAtomLOf νStep μGapStep s) 1 x τx =
          evenSFraction (fun _ ↦ sFracAtomM s (νStep 0))
            (fun _ ↦ sFracAtomL s (νStep 0) (μGapStep 0)) 1 x τx := fun x τx ↦ by
      simp [evenSFraction_succ, evenSFraction_zero]
    constructor
    · intro F
      rw [hasInvPowerAsymptotic_sStep_base_iff hw hν0 hz0 hne0 hg0 hgne]
      refine exists_congr fun τ ↦ and_congr_right fun _ ↦ ?_
      simp [evenSFraction_succ, evenSFraction_zero]
    · intro τ hτ
      have hdz2 := eventually_sFracAtomL_add_ne_zero_of_littleO hw hg0 hgne hτ
      have hinv_O1 := inv_sFracAtomL_add_isBigO_one hw hg0 hgne hτ
      have hdz1 := eventually_w_mul_sFracAtomM_add_ne_zero_of_isBigO_one hw hν0 hz0 hne0 hinv_O1
      have hcoe : ∀ᶠ x in ℱ, ∃ f : ℂ,
          evenSFraction (sFracAtomMOf νStep μGapStep s) (sFracAtomLOf νStep μGapStep s)
            1 (w x) (τ x : OnePoint ℂ) = ↑f := by
        filter_upwards [hdz2, hdz1] with x h2 h1
        rw [hev1, evenSFraction_succ, evenSFraction_zero, onePointAdd_coe,
          onePointInv_coe_of_ne_zero h2, onePointAdd_coe, onePointInv_coe_of_ne_zero h1]
        exact ⟨_, rfl⟩
      refine ⟨hcoe, ?_⟩
      rw [hasInvPowerAsymptotic_sStep_base_iff hw hν0 hz0 hne0 hg0 hgne]
      refine ⟨τ, hτ, ?_⟩
      filter_upwards [hcoe] with x ⟨f, hf⟩
      have hev_eq :
          (((evenSFraction (sFracAtomMOf νStep μGapStep s) (sFracAtomLOf νStep μGapStep s)
              1 (w x) (τ x : OnePoint ℂ)).elim (0 : ℂ) id : ℂ) : OnePoint ℂ) =
            evenSFraction (fun _ ↦ sFracAtomM s (νStep 0))
              (fun _ ↦ sFracAtomL s (νStep 0) (μGapStep 0)) 1 (w x) (τ x : OnePoint ℂ) := by
        have hf' := hf
        rw [hf', OnePoint.elim_some, id_eq]
        exact hf'.symm.trans (hev1 (w x) (τ x : OnePoint ℂ))
      exact hev_eq
  | succ k ih =>
    intro s νStep μGapStep hνSpec hμSpec
    obtain ⟨hν0, hz0, hne0⟩ := hνSpec 0 (Nat.zero_lt_succ _)
    obtain ⟨hg0, hgne⟩ := hμSpec 0 (Nat.zero_lt_succ _)
    rw [sFracSeqBy_zero] at hz0 hne0 hg0 hgne
    let s₃ := sFracNextSeq s (νStep 0) (μGapStep 0)
    let ν₁ : ℕ → ℕ := fun i ↦ νStep (i + 1)
    let μ₁ : ℕ → ℕ := fun i ↦ μGapStep (i + 1)
    have hν₁ : ∀ j < k + 1, 1 ≤ ν₁ j ∧
        (∀ r < ν₁ j - 1, sFracSeqBy ν₁ μ₁ s₃ j r = 0) ∧
        sFracSeqBy ν₁ μ₁ s₃ j (ν₁ j - 1) ≠ 0 := fun j hj ↦ by
      simpa [ν₁, μ₁, s₃, sFracSeqBy_shift] using hνSpec (j + 1) (by omega)
    have hμ₁ : ∀ j < k + 1,
        (∀ r < μ₁ j, sFracRemainderG (sFracSeqBy ν₁ μ₁ s₃ j) (ν₁ j) r = 0) ∧
        sFracRemainderG (sFracSeqBy ν₁ μ₁ s₃ j) (ν₁ j) (μ₁ j) ≠ 0 := fun j hj ↦ by
      simpa [ν₁, μ₁, s₃, sFracSeqBy_shift] using hμSpec (j + 1) (by omega)
    obtain ⟨ihIff, ihFin⟩ := ih s₃ ν₁ μ₁ hν₁ hμ₁
    have hsum_eq : ∑ j ∈ Finset.range (k + 1 + 1), (νStep j + μGapStep j) =
        (νStep 0 + μGapStep 0) + ∑ j ∈ Finset.range (k + 1), (ν₁ j + μ₁ j) :=
      (Finset.sum_range_succ' (fun j ↦ νStep j + μGapStep j) (k + 1)).trans (add_comm _ _)
    have hsum1_pos : 1 ≤ ∑ j ∈ Finset.range (k + 1), (ν₁ j + μ₁ j) := by
      calc
        1 ≤ ν₁ 0 + μ₁ 0 := Nat.le_add_right_of_le (hν₁ 0 (Nat.zero_lt_succ _)).1
        _ ≤ ∑ j ∈ Finset.range (k + 1), (ν₁ j + μ₁ j) :=
          Finset.single_le_sum (f := fun j ↦ ν₁ j + μ₁ j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    have hℓ_ge : 2 * (νStep 0 + μGapStep 0) ≤
        2 * (∑ j ∈ Finset.range (k + 1 + 1), (νStep j + μGapStep j)) - 1 := by
      rw [hsum_eq]; omega
    have hℓ_sub : 2 * (∑ j ∈ Finset.range (k + 1 + 1), (νStep j + μGapStep j)) - 1 -
        2 * (νStep 0 + μGapStep 0) =
        2 * (∑ j ∈ Finset.range (k + 1), (ν₁ j + μ₁ j)) - 1 := by
      rw [hsum_eq]; omega
    let m := sFracAtomMOf νStep μGapStep s
    let l := sFracAtomLOf νStep μGapStep s
    let m₁ := sFracAtomMOf ν₁ μ₁ s₃
    let l₁ := sFracAtomLOf ν₁ μ₁ s₃
    have hm_sh : ∀ j ≥ 1, m₁ j = m (j + 1) := fun j hj ↦ sFracAtomMOf_shift νStep μGapStep s hj
    have hl_sh : ∀ j ≥ 1, l₁ j = l (j + 1) := fun j hj ↦ sFracAtomLOf_shift νStep μGapStep s hj
    have hm_zero : m 1 = sFracAtomM s (νStep 0) := by simp [m]
    have hl_zero : l 1 = sFracAtomL s (νStep 0) (μGapStep 0) := by simp [l]
    constructor
    · intro F
      rw [hasInvPowerAsymptotic_sStep_succ_iff hw hν0 hℓ_ge hz0 hne0 hg0 hgne, hℓ_sub]
      constructor
      · rintro ⟨f₃, hf₃, hrel⟩
        obtain ⟨τ, hτ, hEq₃⟩ := (ihIff f₃).mp hf₃
        refine ⟨τ, hτ, ?_⟩
        filter_upwards [hrel, hEq₃] with x ⟨hFx, hdx2, hf₃x⟩ hx3
        rw [evenSFraction_succ_eq_step m l (k + 1),
          ← evenSFraction_shift_congr hm_sh hl_sh (Nat.succ_pos k), ← hx3]
        have hz2 : Polynomial.aeval (w x) (l 1) + f₃ x ≠ 0 := by
          rw [hl_zero, hf₃x, add_sub_cancel]; exact inv_ne_zero hdx2
        have hz1 : -w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + f₃ x)⁻¹ ≠ 0 := by
          rw [hl_zero, hm_zero, hf₃x, add_sub_cancel, inv_inv]
          have hcalc : -w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) +
              (w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) + (F x)⁻¹) = (F x)⁻¹ := by
            ring
          rw [hcalc]; exact inv_ne_zero hFx
        rw [mobiusAct_stepM_stepL_coe hz2 hz1, OnePoint.coe_eq_coe, hl_zero, hm_zero, hf₃x,
          add_sub_cancel, inv_inv]
        have hcalc : -w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) +
            (w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) + (F x)⁻¹) = (F x)⁻¹ := by
          ring
        rw [hcalc, inv_inv]
      · rintro ⟨τ, hτ, hEq⟩
        obtain ⟨hfin₁, hf₁⟩ := ihFin τ hτ
        let f₃ : α → ℂ := fun y ↦
          (evenSFraction m₁ l₁ (k + 1) (w y) (τ y : OnePoint ℂ)).elim 0 id
        have hf₃_o : f₃ =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
          tendsto_zero_of_hasInvPowerAsymptotic hw hf₁
        have hdz2 := eventually_sFracAtomL_add_ne_zero_of_littleO hw hg0 hgne hf₃_o
        have hinv_O1 := inv_sFracAtomL_add_isBigO_one hw hg0 hgne hf₃_o
        have hdz1 := eventually_w_mul_sFracAtomM_add_ne_zero_of_isBigO_one hw hν0 hz0 hne0 hinv_O1
        refine ⟨f₃, hf₁, ?_⟩
        filter_upwards [hEq, hfin₁, hdz2, hdz1] with x hx ⟨v₃, hv₃⟩ h2 h1
        have hf₃x : f₃ x = v₃ := by dsimp only [f₃]; rw [hv₃, OnePoint.elim_some, id_eq]
        rw [evenSFraction_succ_eq_step m l (k + 1),
          ← evenSFraction_shift_congr hm_sh hl_sh (Nat.succ_pos k), hv₃] at hx
        have h2' : Polynomial.aeval (w x) (l 1) + v₃ ≠ 0 := by
          rw [hl_zero, ← hf₃x]; exact h2
        have h1' : -w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ ≠ 0 := by
          rw [hm_zero, hl_zero, ← hf₃x]; exact h1
        rw [mobiusAct_stepM_stepL_coe h2' h1', OnePoint.coe_eq_coe] at hx
        have hFx : F x ≠ 0 := by rw [hx]; exact inv_ne_zero h1'
        have hFxinv : (F x)⁻¹ = -w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ := by rw [hx, inv_inv]
        have hmid : w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) + (F x)⁻¹ =
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ := by
          rw [hFxinv, hm_zero]; ring
        refine ⟨hFx, ?_, ?_⟩
        · rw [hmid]; exact inv_ne_zero h2'
        · rw [hmid, inv_inv, hl_zero, hf₃x]; ring
    · intro τ hτ
      obtain ⟨hfin₁, hf₁⟩ := ihFin τ hτ
      let f₃ : α → ℂ := fun y ↦
        (evenSFraction m₁ l₁ (k + 1) (w y) (τ y : OnePoint ℂ)).elim 0 id
      have hf₃_o : f₃ =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
        tendsto_zero_of_hasInvPowerAsymptotic hw hf₁
      have hdz2 := eventually_sFracAtomL_add_ne_zero_of_littleO hw hg0 hgne hf₃_o
      have hinv_O1 := inv_sFracAtomL_add_isBigO_one hw hg0 hgne hf₃_o
      have hdz1 := eventually_w_mul_sFracAtomM_add_ne_zero_of_isBigO_one hw hν0 hz0 hne0 hinv_O1
      have hfin : ∀ᶠ x in ℱ, ∃ f : ℂ,
          evenSFraction m l (k + 1 + 1) (w x) (τ x : OnePoint ℂ) = ↑f := by
        filter_upwards [hfin₁, hdz2, hdz1] with x ⟨v₃, hv₃⟩ h2 h1
        have hf₃x : f₃ x = v₃ := by dsimp only [f₃]; rw [hv₃, OnePoint.elim_some, id_eq]
        have h2' : Polynomial.aeval (w x) (l 1) + v₃ ≠ 0 := by
          rw [hl_zero, ← hf₃x]; exact h2
        have h1' : -w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ ≠ 0 := by
          rw [hm_zero, hl_zero, ← hf₃x]; exact h1
        rw [evenSFraction_succ_eq_step m l (k + 1),
          ← evenSFraction_shift_congr hm_sh hl_sh (Nat.succ_pos k), hv₃,
          mobiusAct_stepM_stepL_coe h2' h1']
        exact ⟨_, rfl⟩
      refine ⟨hfin, ?_⟩
      rw [hasInvPowerAsymptotic_sStep_succ_iff hw hν0 hℓ_ge hz0 hne0 hg0 hgne, hℓ_sub]
      refine ⟨f₃, hf₁, ?_⟩
      filter_upwards [hfin₁, hdz2, hdz1] with x ⟨v₃, hv₃⟩ h2 h1
      have hf₃x : f₃ x = v₃ := by dsimp only [f₃]; rw [hv₃, OnePoint.elim_some, id_eq]
      have h2' : Polynomial.aeval (w x) (l 1) + v₃ ≠ 0 := by
        rw [hl_zero, ← hf₃x]; exact h2
      have h1' : -w x * Polynomial.aeval (w x) (m 1) +
          (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ ≠ 0 := by
        rw [hm_zero, hl_zero, ← hf₃x]; exact h1
      have hev : evenSFraction m l (k + 1 + 1) (w x) (τ x : OnePoint ℂ) =
          (((-w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹)⁻¹ : ℂ) : OnePoint ℂ) := by
        rw [evenSFraction_succ_eq_step m l (k + 1),
          ← evenSFraction_shift_congr hm_sh hl_sh (Nat.succ_pos k), hv₃,
          mobiusAct_stepM_stepL_coe h2' h1']
      have hFx : (-w x * Polynomial.aeval (w x) (m 1) +
          (Polynomial.aeval (w x) (l 1) + v₃)⁻¹)⁻¹ ≠ 0 := inv_ne_zero h1'
      have hmid : w x * Polynomial.aeval (w x) (sFracAtomM s (νStep 0)) +
          ((-w x * Polynomial.aeval (w x) (m 1) +
            (Polynomial.aeval (w x) (l 1) + v₃)⁻¹)⁻¹)⁻¹ =
          (Polynomial.aeval (w x) (l 1) + v₃)⁻¹ := by
        rw [inv_inv, hm_zero]; ring
      change (let f := _; f ≠ 0 ∧ _ ∧ _)
      dsimp only
      rw [hev, OnePoint.elim_some, id_eq]
      refine ⟨hFx, ?_, ?_⟩
      · rw [hmid]; exact inv_ne_zero h2'
      · rw [hmid, inv_inv, hl_zero, hf₃x]; ring

/-- **Iterated even S-fraction representation** (`\label{14p.int.th_ind**}`): iff
characterization of solutions via `evenSFraction` with `τ = o(1)`. -/
theorem hasInvPowerAsymptotic_evenSFraction_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {νStep μGapStep : ℕ → ℕ} {N : ℕ} {F : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (hN : 1 ≤ N)
    (hνSpec : ∀ j < N, 1 ≤ νStep j ∧
      (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0) ∧
      sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0)
    (hμSpec : ∀ j < N,
      (∀ r < μGapStep j, sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) r = 0) ∧
      sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s
        (2 * (∑ j ∈ Finset.range N, (νStep j + μGapStep j)) - 1) F ↔
      ∃ τ : α → ℂ, τ =o[ℱ] (fun _ ↦ (1 : ℂ)) ∧
        ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
          evenSFraction (sFracAtomMOf νStep μGapStep s)
            (sFracAtomLOf νStep μGapStep s) N (w x) (τ x : OnePoint ℂ) :=
  (hasInvPowerAsymptotic_evenSFraction_spec hw hN s νStep μGapStep hνSpec hμSpec).1 F

/-- **Iterated even S-fraction resolvent representation** in terms of
`resolventMatrix` (`W_{2N}`). -/
theorem hasInvPowerAsymptotic_evenSFraction_resolvent_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {νStep μGapStep : ℕ → ℕ} {N : ℕ} {F : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (hN : 1 ≤ N)
    (hνSpec : ∀ j < N, 1 ≤ νStep j ∧
      (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0) ∧
      sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0)
    (hμSpec : ∀ j < N,
      (∀ r < μGapStep j, sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) r = 0) ∧
      sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s
        (2 * (∑ j ∈ Finset.range N, (νStep j + μGapStep j)) - 1) F ↔
      ∃ τ : α → ℂ, τ =o[ℱ] (fun _ ↦ (1 : ℂ)) ∧
        ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
          mobiusAct (resolventMatrix (sFracAtomMOf νStep μGapStep s)
            (sFracAtomLOf νStep μGapStep s) (2 * N) (w x)) (τ x : OnePoint ℂ) := by
  rw [hasInvPowerAsymptotic_evenSFraction_iff hw hN hνSpec hμSpec]
  refine exists_congr fun τ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [evenSFraction_eq_mobiusAct_resolventMatrix _ _ hN]

/-! ### 4. Normal-Index Witness, Toeplitz Equations, and Regularity Remark -/

/-- Canonical `(ν, μ)` normal-index step construction for both odd and even S-fractions: given
`μIdx 0 = 0`, alternating `μIdx j < νIdx (j + 1) ≤ μIdx (j + 1)` with `νIdx (j + 1)` normal
and `μIdx (j + 1)` the first `μ`-index above `νIdx (j + 1)`, the widths
`νStep j = νIdx (j + 1) - μIdx j` and `μGapStep j = μIdx (j + 1) - νIdx (j + 1)` satisfy all
iterated S-fraction step hypotheses. -/
theorem sFrac_stepSpecs_of_nuMuIndices {K : Type*} [Field K] {s : ℕ → K}
    (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0) (N M : ℕ) (hNM : M ≤ N)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex s (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex s k)
    (hνμ : ∀ j < M, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < M, IsMuIndex s (μIdx (j + 1)))
    (hmuMin : ∀ j < M, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) → ¬ IsMuIndex s k) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    (∀ R ≤ M, ∑ j ∈ Finset.range R, (νStep j + μGapStep j) = μIdx R) ∧
      (M < N → ∑ j ∈ Finset.range (M + 1), νStep j +
          ∑ j ∈ Finset.range M, μGapStep j = νIdx (M + 1)) ∧
      (∀ j < M + 1, j < N → 1 ≤ νStep j ∧
        (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0) ∧
        sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0) ∧
      (∀ j < M,
        (∀ r < μGapStep j, sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) r = 0) ∧
        sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) ≠ 0) := by
  intro νStep μGapStep
  have hsumEven : ∀ R ≤ M, ∑ j ∈ Finset.range R, (νStep j + μGapStep j) = μIdx R := by
    intro R hR
    induction R with
    | zero => simp [hμ0]
    | succ R ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      dsimp only [νStep, μGapStep]
      have h1 := hord R (by omega); have h2 := hνμ R (by omega); omega
  have hsumOdd : M < N → ∑ j ∈ Finset.range (M + 1), νStep j +
      ∑ j ∈ Finset.range M, μGapStep j = νIdx (M + 1) := fun hMN ↦ by
    rw [Finset.sum_range_succ, add_right_comm, ← Finset.sum_add_distrib, hsumEven M le_rfl]
    dsimp only [νStep]
    have := hord M hMN; omega
  have hmain : ∀ R ≤ M,
      (∀ j < R, 1 ≤ νStep j ∧
        (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0) ∧
        sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0) ∧
      (∀ j < R,
        (∀ r < μGapStep j, sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) r = 0) ∧
        sFracRemainderG (sFracSeqBy νStep μGapStep s j) (νStep j) (μGapStep j) ≠ 0) ∧
      (∀ k, 1 ≤ k → (IsNormalIndex s (μIdx R + k) ↔
        IsNormalIndex (sFracSeqBy νStep μGapStep s R) k)) ∧
      (∀ k, 1 ≤ k → (IsMuIndex s (μIdx R + k) ↔
        IsMuIndex (sFracSeqBy νStep μGapStep s R) k)) := by
    intro R hR
    induction R with
    | zero =>
      refine ⟨fun _ h ↦ False.elim (Nat.not_lt_zero _ h),
        fun _ h ↦ False.elim (Nat.not_lt_zero _ h), fun k _ ↦ ?_, fun k _ ↦ ?_⟩ <;>
        simp [hμ0]
    | succ R ih =>
      obtain ⟨ihν, ihμ, ihNorm, ihMu⟩ := ih (by omega)
      have hordR := hord R (by omega)
      have hνμR := hνμ R (by omega)
      have hνR : 1 ≤ νStep R := by dsimp only [νStep]; omega
      have hfirstNu : hankelDet (sFracSeqBy νStep μGapStep s R) (νStep R) ≠ 0 ∧
          ∀ k, 1 ≤ k → k < νStep R → hankelDet (sFracSeqBy νStep μGapStep s R) k = 0 := by
        refine ⟨((ihNorm (νStep R) hνR).mp ?_).hankelDet_ne_zero, fun k hk1 hklt ↦ ?_⟩
        · simpa [νStep, show μIdx R + (νIdx (R + 1) - μIdx R) = νIdx (R + 1) by omega] using
            hnuNorm R (by omega)
        · by_contra hk0
          have hnk := (ihNorm k hk1).mpr (isNormalIndex_iff.mpr ⟨hk1, hk0⟩)
          exact hnuMin R (by omega) (μIdx R + k) (by omega)
            (by dsimp only [νStep] at hklt; omega) hnk
      have hmu_cur : IsMuIndex (sFracSeqBy νStep μGapStep s R) (νStep R + μGapStep R) :=
        (ihMu (νStep R + μGapStep R) (by omega)).mp (by
          simpa [νStep, μGapStep, show μIdx R + (νIdx (R + 1) - μIdx R +
            (μIdx (R + 1) - νIdx (R + 1))) = μIdx (R + 1) by omega] using hmuIdx R (by omega))
      have hmu_min : ∀ k, νStep R ≤ k → k < νStep R + μGapStep R →
          ¬ IsMuIndex (sFracSeqBy νStep μGapStep s R) k := fun k hk1 hk2 hmk ↦ by
        have hmk' := (ihMu k (by omega)).mpr hmk
        exact hmuMin R (by omega) (μIdx R + k)
          (by dsimp only [νStep] at hk1; omega)
          (by dsimp only [νStep, μGapStep] at hk2; omega) hmk'
      obtain ⟨hzR, hneR, hg0R, hgneR⟩ :=
        firstNu_firstMu_step_spec hνR hfirstNu (Nat.le_add_right _ _) hmu_cur hmu_min
      rw [Nat.add_sub_cancel_left] at hg0R hgneR
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjR | hj_eq
        · exact ihν j hjR
        · subst hj_eq; exact ⟨hνR, hzR, hneR⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjR | hj_eq
        · exact ihμ j hjR
        · subst hj_eq; exact ⟨hg0R, hgneR⟩
      · rw [show μIdx (R + 1) + k = μIdx R + (νStep R + μGapStep R + k) by
            dsimp only [νStep, μGapStep]; omega,
          ihNorm (νStep R + μGapStep R + k) (by omega),
          isNormalIndex_add_iff_sFracNextSeq hνR hzR hneR hg0R hgneR hk, sFracSeqBy_succ]
      · rw [show μIdx (R + 1) + k = μIdx R + (νStep R + μGapStep R + k) by
            dsimp only [νStep, μGapStep]; omega,
          ihMu (νStep R + μGapStep R + k) (by omega),
          isMuIndex_add_iff_sFracNextSeq hνR hzR hneR hg0R hgneR hk, sFracSeqBy_succ]
  obtain ⟨hνM, hμM, hNormM, _⟩ := hmain M le_rfl
  refine ⟨hsumEven, hsumOdd, fun j hj1 hjN ↦ ?_, hμM⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hjM | hj_eq
  · exact hνM j hjM
  · rw [hj_eq]
    have hjN' : M < N := hj_eq ▸ hjN
    have hordM := hord M hjN'
    have hνM_pos : 1 ≤ νStep M := by dsimp only [νStep]; omega
    have hfirst : hankelDet (sFracSeqBy νStep μGapStep s M) (νStep M) ≠ 0 ∧
        ∀ k, 1 ≤ k → k < νStep M → hankelDet (sFracSeqBy νStep μGapStep s M) k = 0 := by
      refine ⟨((hNormM (νStep M) hνM_pos).mp ?_).hankelDet_ne_zero, fun k hk1 hklt ↦ ?_⟩
      · simpa [νStep, show μIdx M + (νIdx (M + 1) - μIdx M) = νIdx (M + 1) by omega] using
          hnuNorm M hjN'
      · by_contra hk0
        have hnk := (hNormM k hk1).mpr (isNormalIndex_iff.mpr ⟨hk1, hk0⟩)
        exact hnuMin M hjN' (μIdx M + k) (by omega)
          (by dsimp only [νStep] at hklt; omega) hnk
    obtain ⟨hzM, hneM⟩ := (firstNormalIndex_iff hνM_pos).mp hfirst
    exact ⟨hνM_pos, hzM, hneM⟩

/-- Lower-triangular Toeplitz matrix equations at step `j` (`lines 282-290` of
`arXiv:2501.05853v1`, `\eqref{20.3.11}`--`\eqref{20.3.12}`): both atom coefficient Toeplitz
matrices invert the corresponding residual-sequence Toeplitz matrices. -/
theorem sFrac_toeplitz_equations_at_step {K : Type*} [Field K] {s : ℕ → K}
    {νStep μGapStep : ℕ → ℕ} {j : ℕ} (hν : 1 ≤ νStep j)
    (hzero : ∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0)
    (hne : sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0)
    (hg0 : ∀ r < μGapStep j, sFracMidSeqOf νStep μGapStep s j r = 0)
    (hgne : sFracMidSeqOf νStep μGapStep s j (μGapStep j) ≠ 0) (N : ℕ) :
    lowerTriToeplitz (fun r ↦
        if r < νStep j then (sFracAtomMOf νStep μGapStep s (j + 1)).coeff (νStep j - 1 - r)
        else -sFracMidSeqOf νStep μGapStep s j (r - νStep j)) N *
      lowerTriToeplitz (fun u ↦ sFracSeqBy νStep μGapStep s j (νStep j - 1 + u)) N = 1 ∧
    lowerTriToeplitz (fun r ↦
        if r ≤ μGapStep j then (sFracAtomLOf νStep μGapStep s (j + 1)).coeff (μGapStep j - r)
        else -sFracSeqBy νStep μGapStep s (j + 1) (r - (μGapStep j + 1))) N *
      lowerTriToeplitz (fun u ↦ sFracMidSeqOf νStep μGapStep s j (μGapStep j + u)) N = 1 := by
  refine ⟨?_, ?_⟩
  · simpa [sFracAtomMOf_succ, sFracMidSeqOf_def] using
      lowerTriToeplitz_sFracAtomM_mul_eq_one hν hzero hne N
  · simpa [sFracAtomLOf_succ, sFracMidSeqOf_def, sFracSeqBy_succ] using
      lowerTriToeplitz_sFracAtomL_mul_eq_one hg0 hgne N

/-- **Remark (lines 325-327) on regularity (`\label{def:3p.4.3}`)**: if `μGapStep j = 0`, then
`l_{j+1}` is a scalar constant equal to
`Polynomial.C ((sFracMidSeqOf ... j 0)⁻¹) = Polynomial.C ((-1)^{ν_j + 1} s^{(2j+1)}_{ν_j-1}
D^{(2j+1)}_{ν_j} / D^{(2j+1)+}_{ν_j})`. -/
theorem sFracAtomLOf_const_of_gap_zero {K : Type*} [Field K] {s : ℕ → K}
    (νStep μGapStep : ℕ → ℕ) {j : ℕ} (hν : 1 ≤ νStep j)
    (hgap0 : μGapStep j = 0)
    (hzero : ∀ r < νStep j - 1, sFracSeqBy νStep μGapStep s j r = 0)
    (hne : sFracSeqBy νStep μGapStep s j (νStep j - 1) ≠ 0) :
    sFracAtomLOf νStep μGapStep s (j + 1) =
        Polynomial.C ((sFracMidSeqOf νStep μGapStep s j 0)⁻¹) ∧
      sFracAtomLOf νStep μGapStep s (j + 1) =
        Polynomial.C ((-1 : K) ^ (νStep j + 1) *
          sFracSeqBy νStep μGapStep s j (νStep j - 1) *
          (hankelDet (sFracSeqBy νStep μGapStep s j) (νStep j) /
            shiftedHankelDet (sFracSeqBy νStep μGapStep s j) (νStep j))) := by
  rw [sFracAtomLOf_succ, hgap0]
  refine ⟨?_, sFracAtomL_zero_eq hν hzero hne⟩
  simp [sFracAtomL_def, sFracMidSeqOf_def]

/-- Under `IsRegularEvenUpTo s (μIdx N)`, every gap `μGapStep j` vanishes (`0 ≤ j < N`), so every
`l_{j+1}` (`j < N`) is constant (`Remark` at `lines 325-327`). -/
theorem sFracAtomLOf_const_of_isRegularEvenUpTo {K : Type*} [Field K] {s : ℕ → K}
    (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0) (N : ℕ)
    (hreg : IsRegularEvenUpTo s (μIdx N))
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex s (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex s k)
    (hνμ : ∀ j < N, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N, IsMuIndex s (μIdx (j + 1)))
    (hmuMin : ∀ j < N, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) → ¬ IsMuIndex s k) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    ∀ j < N, μGapStep j = 0 ∧
      sFracAtomLOf νStep μGapStep s (j + 1) =
        Polynomial.C ((sFracMidSeqOf νStep μGapStep s j 0)⁻¹) := by
  intro νStep μGapStep j hj
  have hspec := sFrac_stepSpecs_of_nuMuIndices νIdx μIdx hμ0 N N le_rfl
    hord hnuNorm hnuMin hνμ hmuIdx hmuMin
  have hle : νIdx (j + 1) ≤ μIdx N := by
    induction hj_rem : N - (j + 1) generalizing j with
    | zero =>
      have : j + 1 = N := by omega
      subst this; exact hνμ j hj
    | succ d ih =>
      have h1 := hνμ j hj
      have h2 := hord (j + 1) (by omega)
      have h3 := ih (j + 1) (by omega) (by omega)
      omega
  have hS : shiftedHankelDet s (νIdx (j + 1)) ≠ 0 :=
    (isRegularEvenUpTo_iff.mp hreg) (νIdx (j + 1))
      (mem_normalIndicesUpTo_iff.mpr ⟨hnuNorm j hj, hle⟩)
  have hmu_nu : IsMuIndex s (νIdx (j + 1)) :=
    isMuIndex_iff.mpr ⟨(hnuNorm j hj).one_le, (hnuNorm j hj).hankelDet_ne_zero, hS⟩
  have hgap0 : μGapStep j = 0 := by
    have hnot : ¬ νIdx (j + 1) < μIdx (j + 1) := fun hlt ↦
      hmuMin j hj (νIdx (j + 1)) le_rfl hlt hmu_nu
    have hle' := hνμ j hj
    dsimp only [μGapStep]; omega
  obtain ⟨hνj, hz, hne⟩ := hspec.2.2.1 j (Nat.lt_succ_of_lt hj) hj
  exact ⟨hgap0, (sFracAtomLOf_const_of_gap_zero νStep μGapStep hνj hgap0 hz hne).1⟩

/-- Under `IsRegularSeq s`, every gap `μGapStep j` vanishes and `l_{j+1}` is constant for all
`j`. -/
theorem sFracAtomLOf_const_of_isRegularSeq {K : Type*} [Field K] {s : ℕ → K}
    (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hreg : IsRegularSeq s)
    (hord : ∀ j, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j, IsNormalIndex s (νIdx (j + 1)))
    (hnuMin : ∀ j k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex s k)
    (hνμ : ∀ j, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j, IsMuIndex s (μIdx (j + 1)))
    (hmuMin : ∀ j k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) → ¬ IsMuIndex s k) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    ∀ j, μGapStep j = 0 ∧
      sFracAtomLOf νStep μGapStep s (j + 1) =
        Polynomial.C ((sFracMidSeqOf νStep μGapStep s j 0)⁻¹) := by
  intro νStep μGapStep j
  have hreg_j : IsRegularEvenUpTo s (μIdx (j + 1)) :=
    isRegularEvenUpTo_iff.mpr fun n hn ↦
      (isRegularSeq_iff.mp hreg).2 n (mem_normalIndicesUpTo_iff.mp hn).1
  exact sFracAtomLOf_const_of_isRegularEvenUpTo νIdx μIdx hμ0 (j + 1)
    hreg_j (fun i _ ↦ hord i) (fun i _ ↦ hnuNorm i)
    (fun i _ k h1 h2 ↦ hnuMin i k h1 h2) (fun i _ ↦ hνμ i) (fun i _ ↦ hmuIdx i)
    (fun i _ k h1 h2 ↦ hmuMin i k h1 h2) j (Nat.lt_succ_self j)

end Papers.arxiv_2501_05853

end
end
