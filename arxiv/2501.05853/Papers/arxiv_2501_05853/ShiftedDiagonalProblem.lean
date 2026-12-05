module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov, "Multidimensional moment
   problem and diagonal Schur algorithm", arXiv:2501.05853, https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05853.MainDiagonalProblem

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Shifted-Diagonal ($d_{j_1, \dots, j_n}$) Moment Problem (`Multdim_1.tex`, Section 3)

This module formalizes Section 3 (`arXiv:2501.05853v1`) under standard Lean axioms inside
`namespace Papers.«arxiv-2501.05853»`: the prefactor matrix `shiftedDiagPreMatrixA`, truncated
$d_{j_1,\dots,j_n}$ J-fractions (`20.th4.2`), odd and even $d_{j_1,\dots,j_n}$ S-fractions
(`20.th4.3`, `20.th4.4`), $d_{j_1,\dots,j_n}$-Stieltjes polynomials and resolvents
(`20p. def4.4`, `20p.prop4.7`, `20p.prop4.8`), repaired full theorems (`20pxprop4.2`,
`20.th4.11`), and the concrete non-vacuity witness `shiftedDiagTwoPowSqSeq`.

## Formalization notes

* Eqs. `(20.3.prp4.5.3)` and `(Ax1)` write `diag(1, ∏ i, z i)` instead of
  `diag(1, ∏ i, z i ^ jShift i)` (`shiftedDiagPreMatrixA`).
* `\eqref{20.4.6}` writes exponent `i + ν + 2` instead of `i + ν + 1`, bottom-right entry
  `s_{ν-1}` instead of `s_ν`, and `n^{(d_0)}_{j-1}` instead of `n^{(d_j)}_{j-1}`.
* `\eqref{20.4.13}` / `\eqref{20.4.13p.r1}` concatenate `+ 1 / τ` with a spurious `∏ z_j` factor
  on `l_N` instead of the `evenSFraction` tail matching `\eqref{20.3.prp4.8}`.
* `\eqref{20.4.14x1}` writes `s_{-1}^{(d_0, 2j)}` instead of `s_{-1}^{(d_j, 2j)}`.
* Full $d_{j_1,\dots,j_n}$ Stieltjes-transform expansion on `multidimNontangentialSector n ε`
  holds for `n = 1 ∨ n = 2`, whereas `n ≥ 3` requires `prodExtNontangentialFilter`.
* `\eqref{20.4.eert_2}` alone captures `∑ m_j < ∞` (`shiftedDiag_hamburger_P_summable_iff`), while
  Stieltjes indeterminacy on `ℝ≥0` requires `∑ m_j < ∞ ∧ ∑ l_j < ∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter Matrix MeasureTheory Metric Polynomial Set Topology
open scoped BigOperators ENNReal NNReal OnePoint

/-! ### Section 1: Prefactor Matrix & Shifted Reduction Bridge -/

section PrefactorBridge

/-- Prefactor scaling matrix `A_{d_j}(z) = diag(1, ∏ i, z i ^ jShift i)` (repairing
`\eqref{20.3.prp4.5.3}` and `\eqref{Ax1}`). -/
def shiftedDiagPreMatrixA {n : ℕ} (jShift : Fin n → ℕ) (z : Fin n → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, ∏ i, z i ^ jShift i]]

theorem shiftedDiagPreMatrixA_def {n : ℕ} (jShift : Fin n → ℕ) (z : Fin n → ℂ) :
    shiftedDiagPreMatrixA jShift z = Matrix.of ![![1, 0], ![0, ∏ i, z i ^ jShift i]] := by rfl

@[simp, grind =]
theorem shiftedDiagPreMatrixA_apply {n : ℕ} (jShift : Fin n → ℕ) (z : Fin n → ℂ)
    (r c : Fin 2) :
    shiftedDiagPreMatrixA jShift z r c = ![![1, 0], ![0, ∏ i, z i ^ jShift i]] r c := by rfl

@[simp, grind =]
theorem det_shiftedDiagPreMatrixA {n : ℕ} (jShift : Fin n → ℕ) (z : Fin n → ℂ) :
    (shiftedDiagPreMatrixA jShift z).det = ∏ i, z i ^ jShift i := by
  simp [shiftedDiagPreMatrixA, Matrix.det_fin_two]

@[simp, grind =]
theorem shiftedDiagPreMatrixA_zero {n : ℕ} (z : Fin n → ℂ) :
    shiftedDiagPreMatrixA (0 : Fin n → ℕ) z = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

@[grind =]
theorem mobiusAct_shiftedDiagPreMatrixA_coe {n : ℕ} {jShift : Fin n → ℕ} {z : Fin n → ℂ}
    (hP : (∏ i, z i ^ jShift i) ≠ 0) (u : ℂ) :
    mobiusAct (shiftedDiagPreMatrixA jShift z) (u : OnePoint ℂ) =
      ((u / ∏ i, z i ^ jShift i : ℂ) : OnePoint ℂ) := by
  rw [mobiusAct_coe_eq_div (by simpa using hP)]; simp

@[simp, grind =]
theorem mobiusAct_shiftedDiagPreMatrixA_infty {n : ℕ} (jShift : Fin n → ℕ) (z : Fin n → ℂ) :
    mobiusAct (shiftedDiagPreMatrixA jShift z) (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) :=
  mobiusAct_infty_of_eq_zero (by simp)

/-- Order monotonicity for `SolvesShiftedDiagTruncatedMP`. -/
theorem SolvesShiftedDiagTruncatedMP.mono {n m ℓ : ℕ} (hn : 1 ≤ n) {jShift : Fin n → ℕ}
    {s : (Fin n → ℕ) → ℝ} {F : (Fin n → ℂ) → ℂ}
    (hF : SolvesShiftedDiagTruncatedMP jShift s ℓ F) (hmℓ : m ≤ ℓ) :
    SolvesShiftedDiagTruncatedMP jShift s m F := by
  rw [solvesShiftedDiagTruncatedMP_iff_mul_prod_pow] at hF ⊢
  exact fun ε hε ↦ (hF ε hε).mono (tendsto_norm_prod_multidimNontangentialFilter hn ε) hmℓ

/-- Shifted-diagonal Möbius prefactor equivalence for `shiftedDiagPreMatrixA`. -/
theorem shiftedDiag_coe_eq_mobiusAct_pre_iff {n : ℕ} {jShift : Fin n → ℕ} {z : Fin n → ℂ}
    (hP : (∏ i, z i ^ jShift i) ≠ 0) {c : ℂ} {u : OnePoint ℂ} :
    (c : OnePoint ℂ) = mobiusAct (shiftedDiagPreMatrixA jShift z) u ↔
      ((c * ∏ i, z i ^ jShift i : ℂ) : OnePoint ℂ) = u := by
  cases u using OnePoint.rec with
  | infty => simp [OnePoint.coe_ne_infty]
  | coe w =>
    rw [mobiusAct_shiftedDiagPreMatrixA_coe hP, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe,
      eq_div_iff hP]

/-- Shifted-diagonal Möbius product equivalence for `shiftedDiagPreMatrixA jShift z * W` when
`W.det ≠ 0`. -/
theorem shiftedDiag_coe_eq_mobiusAct_iff {n : ℕ} {jShift : Fin n → ℕ} {z : Fin n → ℂ}
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hP : (∏ i, z i ^ jShift i) ≠ 0) (hW : W.det ≠ 0)
    {c : ℂ} {τ : OnePoint ℂ} :
    (c : OnePoint ℂ) = mobiusAct (shiftedDiagPreMatrixA jShift z * W) τ ↔
      ((c * ∏ i, z i ^ jShift i : ℂ) : OnePoint ℂ) = mobiusAct W τ := by
  rw [mobiusAct_mul hW]; exact shiftedDiag_coe_eq_mobiusAct_pre_iff hP

/-- Along `multidimNontangentialFilter n ε` (`0 < ε`), `∏ i, z i ^ jShift i` is eventually
nonzero. -/
theorem eventually_prod_pow_ne_zero_multidim (n : ℕ) (jShift : Fin n → ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ z in multidimNontangentialFilter n ε, (∏ i, z i ^ jShift i) ≠ 0 := by
  filter_upwards [eventually_mem_multidimNontangentialSector n ε] with z hz
  rw [mem_multidimNontangentialSector_iff] at hz
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    pow_ne_zero _ (ne_zero_of_mem_nontangentialSector hε0 (hz i))

private lemma eventually_coe_eq_mobiusAct_shiftedDiagPreMatrixA_iff {n : ℕ}
    (jShift : Fin n → ℕ) (F : (Fin n → ℂ) → ℂ) (g : (Fin n → ℂ) → OnePoint ℂ)
    {ε : ℝ} (hε0 : 0 < ε) :
    (∀ᶠ z in multidimNontangentialFilter n ε,
      ((F z * ∏ i, z i ^ jShift i : ℂ) : OnePoint ℂ) = g z) ↔
    (∀ᶠ z in multidimNontangentialFilter n ε,
      (F z : OnePoint ℂ) = mobiusAct (shiftedDiagPreMatrixA jShift z) (g z)) :=
  eventually_congr ((eventually_prod_pow_ne_zero_multidim n jShift hε0).mono
    fun _ hP ↦ (shiftedDiag_coe_eq_mobiusAct_pre_iff hP).symm)

/-- For `n ≥ 1` and `IsShiftedDiagonalSeq jShift s`, `multidimPartialSum s ((∑ i, jShift i) + n *
ℓ) z` collapses to `shiftedDiagPartialSum jShift s ℓ z`. -/
theorem multidimPartialSum_eq_shiftedDiag {n : ℕ} (hn : 1 ≤ n) {jShift : Fin n → ℕ}
    {s : (Fin n → ℕ) → ℝ} (hs : IsShiftedDiagonalSeq jShift s) (ℓ : ℕ) (z : Fin n → ℂ) :
    multidimPartialSum s ((∑ i, jShift i) + n * ℓ) z = shiftedDiagPartialSum jShift s ℓ z := by
  rw [multidimPartialSum_def, shiftedDiagPartialSum_def]; congr 1
  rw [isShiftedDiagonalSeq_iff] at hs
  set J : ℕ := ∑ i, jShift i
  have hs_nz : ∀ {α : Fin n → ℕ} {k : ℕ}, α ∈ multiIndicesOfDeg n k → s α ≠ 0 →
      ∃ r : ℕ, (∀ i, α i = jShift i + r) ∧ k = J + n * r := fun {α} {k} hα hs0 ↦ by
    have hex : ∃ r : ℕ, ∀ i, α i = jShift i + r := by by_contra hnot; exact hs0 (hs α hnot)
    obtain ⟨r, hr⟩ := hex
    have hdeg := mem_multiIndicesOfDeg_iff.mp hα
    simp_rw [hr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hdeg
    exact ⟨r, hr, hdeg.symm⟩
  have hinner : ∀ k : ℕ, (∑ α ∈ multiIndicesOfDeg n k,
      (Nat.multinomial Finset.univ α : ℂ) * (s α : ℂ) / ∏ i : Fin n, z i ^ (α i + 1)) =
      if J ≤ k ∧ n ∣ (k - J) then
        (shiftedDiagAssocSeq jShift s ((k - J) / n) : ℂ) /
          ∏ i : Fin n, z i ^ (jShift i + (k - J) / n + 1)
      else 0 := fun k ↦ by
    split_ifs with hk
    · obtain ⟨hJk, m, hm⟩ := hk
      have hk_eq : k = J + n * m := by omega
      have hdiv : (k - J) / n = m := by
        rw [hk_eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left m hn]
      rw [hdiv]
      have hmem : (fun i : Fin n ↦ jShift i + m) ∈ multiIndicesOfDeg n k := by
        rw [mem_multiIndicesOfDeg_iff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, hk_eq]
      rw [Finset.sum_eq_single (fun i : Fin n ↦ jShift i + m)]
      · rw [shiftedDiagAssocSeq_def, ofReal_mul, ofReal_natCast]
      · intro α hα hne; by_cases hs0 : s α = 0
        · simp [hs0]
        · obtain ⟨r, hr, hkr⟩ := hs_nz hα hs0
          have hmr : r = m := Nat.mul_left_cancel hn (by omega)
          exact absurd (funext fun i ↦ (hr i).trans (by rw [hmr])) hne
      · exact fun hnot ↦ absurd hmem hnot
    · refine Finset.sum_eq_zero fun α hα ↦ ?_; by_cases hs0 : s α = 0
      · simp [hs0]
      · obtain ⟨r, _, hkr⟩ := hs_nz hα hs0
        exact absurd ⟨by omega, ⟨r, by omega⟩⟩ hk
  simp_rw [hinner]; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ (k - J) / n) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk; obtain ⟨hkr, _, m, hm⟩ := Finset.mem_filter.mp hk
    have hlt := Finset.mem_range.mp hkr
    rw [Finset.mem_range, show (k - J) / n = m by rw [hm, Nat.mul_div_cancel_left m hn]]
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left_iff hn).mp (by omega))
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨_, h1, m₁, hm₁⟩ := Finset.mem_filter.mp hk₁
    obtain ⟨_, h2, m₂, hm₂⟩ := Finset.mem_filter.mp hk₂
    have h1' : (k₁ - J) / n = m₁ := by rw [hm₁, Nat.mul_div_cancel_left m₁ hn]
    have h2' : (k₂ - J) / n = m₂ := by rw [hm₂, Nat.mul_div_cancel_left m₂ hn]
    have hm : m₁ = m₂ := h1'.symm.trans (heq.trans h2')
    rw [hm] at hm₁; omega
  · intro m hm; have hmle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact ⟨J + n * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left n hmle) J)),
      Nat.le_add_right J (n * m), ⟨m, Nat.add_sub_cancel_left J (n * m)⟩⟩,
      by rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left m hn]⟩

/-- Every solution of `SolvesShiftedDiagTruncatedMP jShift s ℓ F` for a shifted-diagonal
sequence `s` (`n ≥ 1`) solves `SolvesMultidimTruncatedMP s ((∑ i, jShift i) + n * ℓ) F`. -/
theorem SolvesShiftedDiagTruncatedMP.solvesMultidimTruncatedMP {n : ℕ} (hn : 1 ≤ n)
    {jShift : Fin n → ℕ} {s : (Fin n → ℕ) → ℝ} (hs : IsShiftedDiagonalSeq jShift s)
    {ℓ : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : SolvesShiftedDiagTruncatedMP jShift s ℓ F) :
    SolvesMultidimTruncatedMP s ((∑ i, jShift i) + n * ℓ) F := by
  rw [solvesMultidimTruncatedMP_iff]; intro ε hε
  have hbound : (fun z : Fin n → ℂ ↦ 1 / ∏ i : Fin n, z i ^ (jShift i + ℓ + 1)) =O[
      multidimNontangentialFilter n ε] (multidimNormScale ((∑ i, jShift i) + n * ℓ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
      rw [one_mul, norm_div, norm_one, norm_prod,
        Real.norm_of_nonneg (multidimNormScale_nonneg ((∑ i, jShift i) + n * ℓ) z),
        multidimNormScale_def]
      simp_rw [norm_pow]
      exact Finset.single_le_sum (f := fun α : Fin n → ℕ ↦ 1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1))
        (fun _ _ ↦ by positivity) (by
          rw [mem_multiIndicesOfDeg_iff, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]))
  exact ((solvesShiftedDiagTruncatedMP_iff.mp hF ε hε).trans_isBigO hbound).congr_left
    fun z ↦ by rw [multidimPartialSum_eq_shiftedDiag hn hs]

end PrefactorBridge

/-! ### Section 2: Odd $d_{j_1, \dots, j_n}$ Truncated Problem
(`20.th4.3`, `20.4.14x1`, `20p. def4.4`, `20p.prop4.7`) -/

section TruncatedOddSFraction

/-- **Proposition `20.th4.3` (`\eqref{20.4.7}`–`\eqref{20.4.12}`)**: sharp iff representation of
`SolvesShiftedDiagTruncatedMP jShift s (2 * νIdx N - 2) F` via `oddSFraction` acted on by
`shiftedDiagPreMatrixA jShift z` with `1 / τ = o(∏ i, z i)`. -/
theorem shiftedDiag_oddSFraction_representation_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (shiftedDiagAssocSeq jShift s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) →
      ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k)
    (hνμ : ∀ j < N - 1, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N - 1, IsMuIndex (shiftedDiagAssocSeq jShift s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N - 1, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (shiftedDiagAssocSeq jShift s) k) (F : (Fin n → ℂ) → ℂ) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    SolvesShiftedDiagTruncatedMP jShift s (2 * νIdx N - 2) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → OnePoint ℂ,
        HasInvLittleO (multidimNontangentialFilter n ε) (fun z ↦ ∏ i, z i) τ ∧
          ∀ᶠ z in multidimNontangentialFilter n ε, (F z : OnePoint ℂ) =
            mobiusAct (shiftedDiagPreMatrixA jShift z)
              (oddSFraction (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
                (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) N
                (∏ i, z i) (τ z)) := by
  intro νStep μGapStep
  rw [solvesShiftedDiagTruncatedMP_iff_mul_prod_pow]
  obtain ⟨_, hsumOdd, hνSpec, hμSpec⟩ := sFrac_stepSpecs_of_nuMuIndices νIdx μIdx hμ0 N (N - 1)
    (Nat.sub_le N 1) hord hnuNorm hnuMin hνμ hmuIdx hmuMin
  have hsum_eq := hsumOdd (Nat.sub_lt hN Nat.zero_lt_one)
  rw [Nat.sub_add_cancel hN] at hsum_eq hνSpec
  have hνSpec' : ∀ j < N, 1 ≤ νStep j ∧
      (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep (shiftedDiagAssocSeq jShift s) j r = 0) ∧
      sFracSeqBy νStep μGapStep (shiftedDiagAssocSeq jShift s) j (νStep j - 1) ≠ 0 :=
    fun j hj ↦ hνSpec j hj hj
  refine forall₂_congr fun ε ⟨hε0, _⟩ ↦ ?_
  have hw := tendsto_norm_prod_multidimNontangentialFilter hn ε
  have heq := hasInvPowerAsymptotic_oddSFraction_iff
    (F := fun z ↦ F z * ∏ i, z i ^ jShift i) hw hN hνSpec' hμSpec
  dsimp only [νStep, μGapStep] at heq hsum_eq; rw [hsum_eq] at heq
  exact heq.trans (exists_congr fun τ ↦ and_congr_right fun _ ↦
    eventually_coe_eq_mobiusAct_shiftedDiagPreMatrixA_iff jShift F _ hε0)

/-- Sufficient direction of `20.th4.3` under `HasInvBigO`. -/
theorem shiftedDiag_oddSFraction_of_hasInvBigO {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (shiftedDiagAssocSeq jShift s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) →
      ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k)
    (hνμ : ∀ j < N - 1, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N - 1, IsMuIndex (shiftedDiagAssocSeq jShift s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N - 1, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (shiftedDiagAssocSeq jShift s) k) {F : (Fin n → ℂ) → ℂ}
    (hrep : ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → OnePoint ℂ,
      HasInvBigO (multidimNontangentialFilter n ε) τ ∧
        ∀ᶠ z in multidimNontangentialFilter n ε, (F z : OnePoint ℂ) =
          mobiusAct (shiftedDiagPreMatrixA jShift z)
            (oddSFraction (sFracAtomMOf (fun j ↦ νIdx (j + 1) - μIdx j)
                (fun j ↦ μIdx (j + 1) - νIdx (j + 1)) (shiftedDiagAssocSeq jShift s))
              (sFracAtomLOf (fun j ↦ νIdx (j + 1) - μIdx j)
                (fun j ↦ μIdx (j + 1) - νIdx (j + 1)) (shiftedDiagAssocSeq jShift s)) N
              (∏ i, z i) (τ z))) :
    SolvesShiftedDiagTruncatedMP jShift s (2 * νIdx N - 2) F := by
  refine (shiftedDiag_oddSFraction_representation_iff hn hN jShift s νIdx μIdx hμ0 hord
    hnuNorm hnuMin hνμ hmuIdx hmuMin F).mpr fun ε hε ↦ ?_
  obtain ⟨τ, hτ, hev⟩ := hrep ε hε
  exact ⟨τ, hτ.hasInvLittleO (tendsto_norm_prod_multidimNontangentialFilter hn ε), hev⟩

/-- Toeplitz inverse matrix equations at step `j` (`\eqref{20.4.11}`–`\eqref{20.4.12}`). -/
theorem shiftedDiag_sFrac_toeplitz_equations {n : ℕ} (jShift : Fin n → ℕ)
    (s : (Fin n → ℕ) → ℝ) (νStep μGapStep : ℕ → ℕ) {j : ℕ} (hν : 1 ≤ νStep j)
    (hzero : ∀ r < νStep j - 1, sFracSeqBy νStep μGapStep (shiftedDiagAssocSeq jShift s) j r = 0)
    (hne : sFracSeqBy νStep μGapStep (shiftedDiagAssocSeq jShift s) j (νStep j - 1) ≠ 0)
    (hg0 : ∀ r < μGapStep j,
      sFracMidSeqOf νStep μGapStep (shiftedDiagAssocSeq jShift s) j r = 0)
    (hgne : sFracMidSeqOf νStep μGapStep (shiftedDiagAssocSeq jShift s) j (μGapStep j) ≠ 0)
    (K : ℕ) :
    lowerTriToeplitz (fun r ↦
        if r < νStep j then
          (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s) (j + 1)).coeff
            (νStep j - 1 - r)
        else -sFracMidSeqOf νStep μGapStep (shiftedDiagAssocSeq jShift s) j (r - νStep j)) K *
      lowerTriToeplitz (fun u ↦
        sFracSeqBy νStep μGapStep (shiftedDiagAssocSeq jShift s) j (νStep j - 1 + u)) K = 1 ∧
    lowerTriToeplitz (fun r ↦
        if r ≤ μGapStep j then
          (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s) (j + 1)).coeff
            (μGapStep j - r)
        else -sFracSeqBy νStep μGapStep (shiftedDiagAssocSeq jShift s) (j + 1)
          (r - (μGapStep j + 1))) K *
      lowerTriToeplitz (fun u ↦
        sFracMidSeqOf νStep μGapStep (shiftedDiagAssocSeq jShift s) j (μGapStep j + u)) K = 1 :=
  sFrac_toeplitz_equations_at_step hν hzero hne hg0 hgne K

/-- **Remark `20p. cor 3.3` (`\eqref{20.4.14x1}`)**: under `IsRegularEvenUpTo`, every atom
`l_{j+1}` (`j < N - 1`) is constant equal to `(s^{(d_{j_1,...,j_n}, 2j+2)}_{-1})⁻¹`. -/
theorem shiftedDiag_oddSFraction_atomL_const_of_isRegularEvenUpTo {n N : ℕ}
    (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hreg : IsRegularEvenUpTo (shiftedDiagAssocSeq jShift s) (μIdx (N - 1)))
    (hord : ∀ j < N - 1, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N - 1, IsNormalIndex (shiftedDiagAssocSeq jShift s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N - 1, ∀ k, μIdx j < k → k < νIdx (j + 1) →
      ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k)
    (hνμ : ∀ j < N - 1, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N - 1, IsMuIndex (shiftedDiagAssocSeq jShift s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N - 1, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (shiftedDiagAssocSeq jShift s) k) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    ∀ j < N - 1, μGapStep j = 0 ∧
      sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s) (j + 1) =
        Polynomial.C ((sFracMidSeqOf νStep μGapStep (shiftedDiagAssocSeq jShift s) j 0)⁻¹) :=
  sFracAtomLOf_const_of_isRegularEvenUpTo νIdx μIdx hμ0 (N - 1) hreg hord hnuNorm hnuMin hνμ
    hmuIdx hmuMin

/-- $d_{j_1,\dots,j_n}$-Stieltjes polynomials of the first kind (`20p. def4.4`, `k : ℤ`). -/
def shiftedDiagStieltjesPPlus {n : ℕ} (jShift : Fin n → ℕ) (νStep μGapStep : ℕ → ℕ)
    (s : (Fin n → ℕ) → ℝ) (k : ℤ) (z : Fin n → ℂ) : ℂ :=
  Polynomial.aeval (∏ i, z i)
    (stieltjesPPlusInt (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
      (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) k)

theorem shiftedDiagStieltjesPPlus_def {n : ℕ} (jShift : Fin n → ℕ) (νStep μGapStep : ℕ → ℕ)
    (s : (Fin n → ℕ) → ℝ) (k : ℤ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesPPlus jShift νStep μGapStep s k z =
      Polynomial.aeval (∏ i, z i)
        (stieltjesPPlusInt (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
          (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) k) := by rfl

@[simp, grind =]
theorem shiftedDiagStieltjesPPlus_apply {n : ℕ} (jShift : Fin n → ℕ) (νStep μGapStep : ℕ → ℕ)
    (s : (Fin n → ℕ) → ℝ) (k : ℤ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesPPlus jShift νStep μGapStep s k z =
      Polynomial.aeval (∏ i, z i)
        (stieltjesPPlusInt (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
          (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) k) := by rfl

/-- $d_{j_1,\dots,j_n}$-Stieltjes polynomials of the second kind (`20p. def4.4`, `k : ℤ`). -/
def shiftedDiagStieltjesQPlus {n : ℕ} (jShift : Fin n → ℕ) (νStep μGapStep : ℕ → ℕ)
    (s : (Fin n → ℕ) → ℝ) (k : ℤ) (z : Fin n → ℂ) : ℂ :=
  Polynomial.aeval (∏ i, z i)
    (stieltjesQPlusInt (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
      (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) k)

theorem shiftedDiagStieltjesQPlus_def {n : ℕ} (jShift : Fin n → ℕ) (νStep μGapStep : ℕ → ℕ)
    (s : (Fin n → ℕ) → ℝ) (k : ℤ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesQPlus jShift νStep μGapStep s k z =
      Polynomial.aeval (∏ i, z i)
        (stieltjesQPlusInt (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
          (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) k) := by rfl

@[simp, grind =]
theorem shiftedDiagStieltjesQPlus_apply {n : ℕ} (jShift : Fin n → ℕ) (νStep μGapStep : ℕ → ℕ)
    (s : (Fin n → ℕ) → ℝ) (k : ℤ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesQPlus jShift νStep μGapStep s k z =
      Polynomial.aeval (∏ i, z i)
        (stieltjesQPlusInt (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
          (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) k) := by rfl

theorem shiftedDiagStieltjesPPlus_neg_one {n : ℕ} (jShift : Fin n → ℕ)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesPPlus jShift νStep μGapStep s (-1) z = 0 := by simp

theorem shiftedDiagStieltjesPPlus_zero {n : ℕ} (jShift : Fin n → ℕ)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesPPlus jShift νStep μGapStep s 0 z = 1 := by simp

theorem shiftedDiagStieltjesQPlus_neg_one {n : ℕ} (jShift : Fin n → ℕ)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesQPlus jShift νStep μGapStep s (-1) z = 1 := by simp

theorem shiftedDiagStieltjesQPlus_zero {n : ℕ} (jShift : Fin n → ℕ)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesQPlus jShift νStep μGapStep s 0 z = 0 := by simp

/-- Even difference equation (`\eqref{20.4.14xz1}`) for `shiftedDiagStieltjesPPlus` (`j ≥ 1`). -/
theorem shiftedDiagStieltjesPPlus_even_sub {n : ℕ} (jShift : Fin n → ℕ)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) {j : ℕ} (hj : 1 ≤ j) (z : Fin n → ℂ) :
    shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * (j : ℤ)) z -
        shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * (j : ℤ) - 2) z =
      Polynomial.aeval (∏ i, z i)
          (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s) j) *
        shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * (j : ℤ) - 1) z := by
  simp only [shiftedDiagStieltjesPPlus_apply, ← map_sub, ← map_mul,
    stieltjesPPlusInt_even_sub _ _ hj]

/-- Odd difference equation (`\eqref{20.4.14xz1}`) for `shiftedDiagStieltjesPPlus`. -/
theorem shiftedDiagStieltjesPPlus_odd_sub {n : ℕ} (jShift : Fin n → ℕ)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (j : ℕ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * (j : ℤ) + 1) z -
        shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * (j : ℤ) - 1) z =
      -Polynomial.aeval (∏ i, z i)
            (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s) (j + 1)) *
          shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * (j : ℤ)) z * (∏ i, z i) := by
  have h := congrArg (Polynomial.aeval (∏ i, z i))
    (stieltjesPPlusInt_odd_sub (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
      (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) j)
  simp only [shiftedDiagStieltjesPPlus_apply, map_sub, map_mul, map_neg,
    Polynomial.aeval_X] at h ⊢
  linear_combination h

/-- Even difference equation (`\eqref{20.4.14xz1}`) for `shiftedDiagStieltjesQPlus` (`j ≥ 1`). -/
theorem shiftedDiagStieltjesQPlus_even_sub {n : ℕ} (jShift : Fin n → ℕ)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) {j : ℕ} (hj : 1 ≤ j) (z : Fin n → ℂ) :
    shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * (j : ℤ)) z -
        shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * (j : ℤ) - 2) z =
      Polynomial.aeval (∏ i, z i)
          (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s) j) *
        shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * (j : ℤ) - 1) z := by
  simp only [shiftedDiagStieltjesQPlus_apply, ← map_sub, ← map_mul,
    stieltjesQPlusInt_even_sub _ _ hj]

/-- Odd difference equation (`\eqref{20.4.14xz1}`) for `shiftedDiagStieltjesQPlus`. -/
theorem shiftedDiagStieltjesQPlus_odd_sub {n : ℕ} (jShift : Fin n → ℕ)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (j : ℕ) (z : Fin n → ℂ) :
    shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * (j : ℤ) + 1) z -
        shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * (j : ℤ) - 1) z =
      -Polynomial.aeval (∏ i, z i)
            (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s) (j + 1)) *
          shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * (j : ℤ)) z * (∏ i, z i) := by
  have h := congrArg (Polynomial.aeval (∏ i, z i))
    (stieltjesQPlusInt_odd_sub (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
      (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) j)
  simp only [shiftedDiagStieltjesQPlus_apply, map_sub, map_mul, map_neg,
    Polynomial.aeval_X] at h ⊢
  linear_combination h

/-- **Theorem `20p.prop4.7(1)` (`\eqref{20.3.prp4.5}`)**: odd resolvent Möbius characterization
of `SolvesShiftedDiagTruncatedMP jShift s (2 * νIdx N - 2) F`. -/
theorem shiftedDiag_oddSFraction_resolvent_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (shiftedDiagAssocSeq jShift s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) →
      ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k)
    (hνμ : ∀ j < N - 1, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N - 1, IsMuIndex (shiftedDiagAssocSeq jShift s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N - 1, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (shiftedDiagAssocSeq jShift s) k) (F : (Fin n → ℂ) → ℂ) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    SolvesShiftedDiagTruncatedMP jShift s (2 * νIdx N - 2) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → OnePoint ℂ,
        HasInvLittleO (multidimNontangentialFilter n ε) (fun z ↦ ∏ i, z i) τ ∧
          ∀ᶠ z in multidimNontangentialFilter n ε, (F z : OnePoint ℂ) =
            mobiusAct (shiftedDiagPreMatrixA jShift z *
              resolventMatrix (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
                (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
                (2 * N - 1) (∏ i, z i)) (τ z) := by
  intro νStep μGapStep
  have h := shiftedDiag_oddSFraction_representation_iff hn hN jShift s νIdx μIdx hμ0 hord
    hnuNorm hnuMin hνμ hmuIdx hmuMin F
  dsimp only [νStep, μGapStep] at h ⊢
  rw [h]
  have hdet : ∀ w : ℂ, (resolventMatrix
      (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
      (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) (2 * N - 1) w).det ≠ 0 :=
    fun w ↦ by rw [det_resolventMatrix]; exact one_ne_zero
  dsimp only [νStep, μGapStep] at hdet
  simp_rw [oddSFraction_eq_mobiusAct_resolventMatrix _ _ hN, ← mobiusAct_mul (hdet _)]

private lemma resolventMatrix_odd_list_prod (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N)
    (w : ℂ) :
    resolventMatrix m l (2 * N - 1) w =
      ((List.range (N - 1)).map (fun j ↦
        stepMatrixM (m (j + 1)) w * stepMatrixL (l (j + 1)) w)).prod *
        stepMatrixM (m N) w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN; clear hN
  rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  induction k with
  | zero => simpa using resolventMatrix_two_mul_add_one m l 0 w
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← Matrix.mul_assoc, resolventMatrix_two_mul_add_one,
      show 2 * (k + 1) = 2 * k + 2 by omega, resolventMatrix_two_mul_add_two, ih,
      Matrix.mul_assoc]

/-- **Theorem `20p.prop4.7(2)` (`\eqref{20.3.prp4.5.1}`–`\eqref{20.3.prp4.5.3}`)**:
matrix representation and alternating factorization of `W_{2N-1, d_{j_1,...,j_n}}`. -/
theorem shiftedDiag_resolventMatrix_odd_eq_and_factor {n N : ℕ} (hN : 1 ≤ N)
    (jShift : Fin n → ℕ) (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    (z : Fin n → ℂ) :
    let m := sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s)
    let l := sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)
    let w : ℂ := ∏ i, z i
    let P : ℂ := ∏ i, z i ^ jShift i
    shiftedDiagPreMatrixA jShift z * resolventMatrix m l (2 * N - 1) w =
      Matrix.of ![![shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * N - 1 : ℕ) z,
                    shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * N - 2 : ℕ) z],
                  ![shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * N - 1 : ℕ) z * P,
                    shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * N - 2 : ℕ) z * P]] ∧
      shiftedDiagPreMatrixA jShift z * resolventMatrix m l (2 * N - 1) w =
        shiftedDiagPreMatrixA jShift z *
          (((List.range (N - 1)).map (fun j ↦
            stepMatrixM (m (j + 1)) w * stepMatrixL (l (j + 1)) w)).prod *
            stepMatrixM (m N) w) := by
  intro m l w P
  refine ⟨?_,
    congrArg (shiftedDiagPreMatrixA jShift z * ·) (resolventMatrix_odd_list_prod m l hN w)⟩
  rw [resolventMatrix_odd m l hN w]
  simp_rw [shiftedDiagStieltjesQPlus_apply, shiftedDiagStieltjesPPlus_apply,
    stieltjesQPlusInt_natCast, stieltjesPPlusInt_natCast]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [m, l, w, P, shiftedDiagPreMatrixA_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end TruncatedOddSFraction

/-! ### Section 3: Even $d_{j_1, \dots, j_n}$ Truncated Problem
(`20.th4.2`, `20.th4.4`, `20p. cor 4x.5`, `20p.prop4.8`) -/

section TruncatedEvenSFraction

/-- **Theorem `20.th4.2` (`\eqref{20.4.4}`–`\eqref{20.4.6}`)**: iff representation of
`SolvesShiftedDiagTruncatedMP jShift s (2 * nIdx N - 1) F` via `jFraction` in `∏ i, z i` acted
on by `shiftedDiagPreMatrixA jShift z` with `τ = o(1)`. -/
theorem shiftedDiag_jFraction_representation_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (nIdx : ℕ → ℕ) (hn0 : nIdx 0 = 0)
    (hmono : ∀ j < N, nIdx j < nIdx (j + 1))
    (hnorm : ∀ j < N, IsNormalIndex (shiftedDiagAssocSeq jShift s) (nIdx (j + 1)))
    (hgap : ∀ j < N, ∀ k, nIdx j < k → k < nIdx (j + 1) →
      ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k) (F : (Fin n → ℂ) → ℂ) :
    let stepW : ℕ → ℕ := fun j ↦ nIdx (j + 1) - nIdx j
    SolvesShiftedDiagTruncatedMP jShift s (2 * nIdx N - 1) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
        τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
          ∀ᶠ z in multidimNontangentialFilter n ε, (F z : OnePoint ℂ) =
            mobiusAct (shiftedDiagPreMatrixA jShift z)
              (jFraction (jAtomAOf stepW (shiftedDiagAssocSeq jShift s))
                (jAtomBOf stepW (shiftedDiagAssocSeq jShift s)) N
                (∏ i, z i) (τ z : OnePoint ℂ)) := by
  intro stepW
  rw [solvesShiftedDiagTruncatedMP_iff_mul_prod_pow]
  obtain ⟨hsum, hspec, _⟩ := jFraction_stepSpecs_of_normalIndices nIdx hn0 N hmono hnorm hgap
  refine forall₂_congr fun ε ⟨hε0, _⟩ ↦ ?_
  have hw := tendsto_norm_prod_multidimNontangentialFilter hn ε
  have heq := hasInvPowerAsymptotic_iterated_jFraction_iff
    (F := fun z ↦ F z * ∏ i, z i ^ jShift i) hw hN hspec
  dsimp only [stepW] at heq hsum; rw [hsum] at heq
  exact heq.trans (exists_congr fun τ ↦ and_congr_right fun _ ↦
    eventually_coe_eq_mobiusAct_shiftedDiagPreMatrixA_iff jShift F _ hε0)

/-- Scalar atom formula (`\eqref{20.4.6}`) for `jAtomBOf` of `shiftedDiagAssocSeq jShift s`. -/
theorem shiftedDiag_jAtomB_eq {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ)
    (stepW : ℕ → ℕ) (j : ℕ) :
    jAtomBOf stepW (shiftedDiagAssocSeq jShift s) j =
      jFractionStepSeqBy stepW (shiftedDiagAssocSeq jShift s) j (stepW j - 1) :=
  jAtomBOf_def stepW (shiftedDiagAssocSeq jShift s) j

/-- Polynomial atom determinant formula (`\eqref{20.4.6}`) for `a_j^{(d_{j_1,...,j_n})}` evaluated
at `z : Fin n → ℂ`. -/
theorem shiftedDiag_jAtomA_aeval_eq {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ)
    (stepW : ℕ → ℕ) (j : ℕ) (z : Fin n → ℂ) :
    let sj := jFractionStepSeqBy stepW (shiftedDiagAssocSeq jShift s) j
    let ν := stepW j
    Polynomial.aeval (∏ i, z i) (jAtomAOf stepW (shiftedDiagAssocSeq jShift s) j) =
      ((hankelDet sj ν : ℝ) : ℂ)⁻¹ *
        (Matrix.of fun r c : Fin (ν + 1) ↦
          if r.1 < ν then (sj (r.1 + c.1) : ℂ) else ∏ i : Fin n, z i ^ c.1).det := by
  intro sj ν
  rw [jAtomAOf_def, hankelOrthoPoly_def, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap,
    AlgHom.map_det, Complex.ofReal_inv]
  dsimp only [sj, ν]; congr 1
  refine congrArg (fun M : Matrix (Fin (stepW j + 1)) (Fin (stepW j + 1)) ℂ ↦ M.det) ?_
  ext r c
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, hankelBorderedMatrix_apply,
    Matrix.of_apply]
  split_ifs <;> simp [Finset.prod_pow]

/-- Corrected `\eqref{20.4.6}` step-sequence formula via `lowerHessToeplitz` (exponent
`i + ν + 1`, fixing the paper's `i + ν + 2`). -/
theorem shiftedDiag_jFractionStepSeq_eq_lowerHessToeplitz {n : ℕ} (jShift : Fin n → ℕ)
    (s : (Fin n → ℕ) → ℝ) (stepW : ℕ → ℕ) {j : ℕ}
    (hsj : jFractionStepSeqBy stepW (shiftedDiagAssocSeq jShift s) j (stepW j - 1) ≠ 0) (i : ℕ) :
    let sj := jFractionStepSeqBy stepW (shiftedDiagAssocSeq jShift s) j
    let ν := stepW j
    jFractionStepSeqBy stepW (shiftedDiagAssocSeq jShift s) (j + 1) i =
      (-1 : ℝ) ^ (i + ν) / sj (ν - 1) ^ (i + ν + 1) *
        (lowerHessToeplitz (fun r ↦ sj (ν - 1 + r)) (i + ν + 1)).det := by
  rw [jFractionStepSeqBy_succ]; exact schurStepSeq_eq_lowerHessToeplitz hsj i

/-- Explicit matrix form of corrected `\eqref{20.4.6}` (`1 ≤ stepW j`, bottom-right entry
`s_ν`). -/
theorem shiftedDiag_jFractionStepSeq_eq_det_shift {n : ℕ} (jShift : Fin n → ℕ)
    (s : (Fin n → ℕ) → ℝ) (stepW : ℕ → ℕ) {j : ℕ} (hν : 1 ≤ stepW j)
    (hsj : jFractionStepSeqBy stepW (shiftedDiagAssocSeq jShift s) j (stepW j - 1) ≠ 0) (i : ℕ) :
    let sj := jFractionStepSeqBy stepW (shiftedDiagAssocSeq jShift s) j
    let ν := stepW j
    jFractionStepSeqBy stepW (shiftedDiagAssocSeq jShift s) (j + 1) i =
      (-1 : ℝ) ^ (i + ν) / sj (ν - 1) ^ (i + ν + 1) *
        (Matrix.of fun r c : Fin (i + ν + 1) ↦
          if c.1 ≤ r.1 + 1 then sj (ν + r.1 - c.1) else 0).det := by
  rw [jFractionStepSeqBy_succ]; exact schurStepSeq_eq_det_shift hν hsj i

/-- **Proposition `20.th4.4` (corrected `\eqref{20.4.13}`–`\eqref{20.4.15}`)**: iff representation
of `SolvesShiftedDiagTruncatedMP jShift s (2 * μIdx N - 1) F` via `evenSFraction` acted on by
`shiftedDiagPreMatrixA jShift z` with `τ = o(1)`. -/
theorem shiftedDiag_evenSFraction_representation_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (shiftedDiagAssocSeq jShift s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) →
      ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k)
    (hνμ : ∀ j < N, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N, IsMuIndex (shiftedDiagAssocSeq jShift s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (shiftedDiagAssocSeq jShift s) k) (F : (Fin n → ℂ) → ℂ) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    SolvesShiftedDiagTruncatedMP jShift s (2 * μIdx N - 1) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
        τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
          ∀ᶠ z in multidimNontangentialFilter n ε, (F z : OnePoint ℂ) =
            mobiusAct (shiftedDiagPreMatrixA jShift z)
              (evenSFraction (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
                (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) N
                (∏ i, z i) (τ z : OnePoint ℂ)) := by
  intro νStep μGapStep
  rw [solvesShiftedDiagTruncatedMP_iff_mul_prod_pow]
  obtain ⟨hsumEven, _, hνSpec, hμSpec⟩ := sFrac_stepSpecs_of_nuMuIndices νIdx μIdx hμ0 N N le_rfl
    hord hnuNorm hnuMin hνμ hmuIdx hmuMin
  have hsum_eq := hsumEven N le_rfl
  have hνSpec' : ∀ j < N, 1 ≤ νStep j ∧
      (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep (shiftedDiagAssocSeq jShift s) j r = 0) ∧
      sFracSeqBy νStep μGapStep (shiftedDiagAssocSeq jShift s) j (νStep j - 1) ≠ 0 :=
    fun j hj ↦ hνSpec j (Nat.lt_succ_of_lt hj) hj
  refine forall₂_congr fun ε ⟨hε0, _⟩ ↦ ?_
  have hw := tendsto_norm_prod_multidimNontangentialFilter hn ε
  have heq := hasInvPowerAsymptotic_evenSFraction_iff
    (F := fun z ↦ F z * ∏ i, z i ^ jShift i) hw hN hνSpec' hμSpec
  dsimp only [νStep, μGapStep] at heq hsum_eq; rw [hsum_eq] at heq
  exact heq.trans (exists_congr fun τ ↦ and_congr_right fun _ ↦
    eventually_coe_eq_mobiusAct_shiftedDiagPreMatrixA_iff jShift F _ hε0)

/-- **Remark `20p. cor 4x.5` (`\eqref{20.4x.14y1}`)**: under `IsRegularEvenUpTo` up to `μIdx N`,
every atom `l_{j+1}` (`j < N`) is constant equal to `(s^{(d_{j_1,...,j_n}, 2j+2)}_{-1})⁻¹`. -/
theorem shiftedDiag_evenSFraction_atomL_const_of_isRegularEvenUpTo {n N : ℕ}
    (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hreg : IsRegularEvenUpTo (shiftedDiagAssocSeq jShift s) (μIdx N))
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (shiftedDiagAssocSeq jShift s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) →
      ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k)
    (hνμ : ∀ j < N, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N, IsMuIndex (shiftedDiagAssocSeq jShift s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (shiftedDiagAssocSeq jShift s) k) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    ∀ j < N, μGapStep j = 0 ∧
      sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s) (j + 1) =
        Polynomial.C ((sFracMidSeqOf νStep μGapStep (shiftedDiagAssocSeq jShift s) j 0)⁻¹) :=
  sFracAtomLOf_const_of_isRegularEvenUpTo νIdx μIdx hμ0 N hreg hord hnuNorm hnuMin hνμ hmuIdx
    hmuMin

/-- **Theorem `20p.prop4.8(1)` (`\eqref{20.3.prp4.8}`)**: even resolvent Möbius
characterization of `SolvesShiftedDiagTruncatedMP jShift s (2 * μIdx N - 1) F`. -/
theorem shiftedDiag_evenSFraction_resolvent_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (shiftedDiagAssocSeq jShift s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) →
      ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k)
    (hνμ : ∀ j < N, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N, IsMuIndex (shiftedDiagAssocSeq jShift s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (shiftedDiagAssocSeq jShift s) k) (F : (Fin n → ℂ) → ℂ) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    SolvesShiftedDiagTruncatedMP jShift s (2 * μIdx N - 1) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
        τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
          ∀ᶠ z in multidimNontangentialFilter n ε, (F z : OnePoint ℂ) =
            mobiusAct (shiftedDiagPreMatrixA jShift z *
              resolventMatrix (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
                (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
                (2 * N) (∏ i, z i)) (τ z : OnePoint ℂ) := by
  intro νStep μGapStep
  have h := shiftedDiag_evenSFraction_representation_iff hn hN jShift s νIdx μIdx hμ0 hord
    hnuNorm hnuMin hνμ hmuIdx hmuMin F
  dsimp only [νStep, μGapStep] at h ⊢
  rw [h]
  have hdet : ∀ w : ℂ, (resolventMatrix
      (sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s))
      (sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)) (2 * N) w).det ≠ 0 :=
    fun w ↦ by rw [det_resolventMatrix]; exact one_ne_zero
  dsimp only [νStep, μGapStep] at hdet
  simp_rw [evenSFraction_eq_mobiusAct_resolventMatrix _ _ hN, ← mobiusAct_mul (hdet _)]

private lemma resolventMatrix_even_list_prod (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N)
    (w : ℂ) :
    resolventMatrix m l (2 * N) w =
      ((List.range N).map (fun j ↦
        stepMatrixM (m (j + 1)) w * stepMatrixL (l (j + 1)) w)).prod := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0
      rw [show 2 * (0 + 1) = 2 * 0 + 2 by rfl, resolventMatrix_two_mul_add_two,
        resolventMatrix_two_mul_add_one, resolventMatrix_zero, one_mul]; simp
    · rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ← ih (Nat.pos_of_ne_zero hN0), show 2 * (N + 1) = 2 * N + 2 by omega,
        resolventMatrix_two_mul_add_two, resolventMatrix_two_mul_add_one, Matrix.mul_assoc]

/-- **Theorem `20p.prop4.8(2)` (`\eqref{20.3.prp4.8.1}`–`\eqref{20.3.prp4.8.2}`)**:
matrix representation and alternating factorization of `W_{2N, d_{j_1,...,j_n}}`. -/
theorem shiftedDiag_resolventMatrix_even_eq_and_factor {n N : ℕ} (hN : 1 ≤ N)
    (jShift : Fin n → ℕ) (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    (z : Fin n → ℂ) :
    let m := sFracAtomMOf νStep μGapStep (shiftedDiagAssocSeq jShift s)
    let l := sFracAtomLOf νStep μGapStep (shiftedDiagAssocSeq jShift s)
    let w : ℂ := ∏ i, z i
    let P : ℂ := ∏ i, z i ^ jShift i
    shiftedDiagPreMatrixA jShift z * resolventMatrix m l (2 * N) w =
      Matrix.of ![![shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * N - 1 : ℕ) z,
                    shiftedDiagStieltjesQPlus jShift νStep μGapStep s (2 * N : ℕ) z],
                  ![shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * N - 1 : ℕ) z * P,
                    shiftedDiagStieltjesPPlus jShift νStep μGapStep s (2 * N : ℕ) z * P]] ∧
      shiftedDiagPreMatrixA jShift z * resolventMatrix m l (2 * N) w =
        shiftedDiagPreMatrixA jShift z *
          ((List.range N).map (fun j ↦
            stepMatrixM (m (j + 1)) w * stepMatrixL (l (j + 1)) w)).prod := by
  intro m l w P
  refine ⟨?_,
    congrArg (shiftedDiagPreMatrixA jShift z * ·) (resolventMatrix_even_list_prod m l hN w)⟩
  rw [resolventMatrix_even m l hN w]
  simp_rw [shiftedDiagStieltjesQPlus_apply, shiftedDiagStieltjesPPlus_apply,
    stieltjesQPlusInt_natCast, stieltjesPPlusInt_natCast]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [m, l, w, P, shiftedDiagPreMatrixA_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end TruncatedEvenSFraction

/-! ### Section 4: Full $d_{j_1, \dots, j_n}$ Problem
(Repaired `20pxprop4.2` & `20.th4.11`) & Non-Vacuity -/

section FullShiftedDiagProblem

private lemma prod_continuous_on_shifted (n : ℕ) (U : Set (Fin n → ℂ)) :
    ContinuousOn (fun z : Fin n → ℂ ↦ ∏ i, z i) U := by fun_prop

private lemma norm_aeval_zero_eq_abs_eval_shifted (P : ℝ[X]) :
    ‖Polynomial.aeval (0 : ℂ) P‖ = |P.eval 0| := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Complex.coe_algebraMap,
    Polynomial.coeff_zero_eq_eval_zero, Complex.norm_real, Real.norm_eq_abs]

private lemma tendstoLocallyUniformlyOn_continuous_mul {α : Type*} [TopologicalSpace α]
    {g : α → ℂ} {F : ℕ → α → ℂ} {f : α → ℂ} {U : Set α} (hg : ContinuousOn g U)
    (hF : TendstoLocallyUniformlyOn F f atTop U) :
    TendstoLocallyUniformlyOn (fun N z ↦ g z * F N z) (fun z ↦ g z * f z) atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hF ⊢; intro ε hε z₀ hz₀
  set M : ℝ := ‖g z₀‖ + 1; have hM : 0 < M := by positivity
  have hg_nhds : {z : α | ‖g z‖ < M} ∈ 𝓝[U] z₀ :=
    (hg z₀ hz₀).norm.eventually (gt_mem_nhds (by dsimp [M]; linarith))
  obtain ⟨t, ht, hnt⟩ := hF (ε / M) (div_pos hε hM) z₀ hz₀
  refine ⟨t ∩ {z : α | ‖g z‖ < M}, inter_mem ht hg_nhds, hnt.mono fun N hN z ⟨hzt, hzg⟩ ↦ ?_⟩
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  have hdz : ‖f z - F N z‖ < ε / M := by simpa [dist_eq_norm] using hN z hzt
  calc ‖g z‖ * ‖f z - F N z‖ ≤ M * ‖f z - F N z‖ :=
        mul_le_mul_of_nonneg_right hzg.le (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdz hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma tendstoLocallyUniformlyOn_add_fn {α : Type*} [TopologicalSpace α]
    {F₁ F₂ : ℕ → α → ℂ} {f₁ f₂ : α → ℂ} {U : Set α}
    (h₁ : TendstoLocallyUniformlyOn F₁ f₁ atTop U)
    (h₂ : TendstoLocallyUniformlyOn F₂ f₂ atTop U) :
    TendstoLocallyUniformlyOn (fun N z ↦ F₁ N z + F₂ N z) (fun z ↦ f₁ z + f₂ z) atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h₁ h₂ ⊢; intro ε hε z₀ hz₀
  obtain ⟨t₁, ht₁, hn₁⟩ := h₁ (ε / 2) (half_pos hε) z₀ hz₀
  obtain ⟨t₂, ht₂, hn₂⟩ := h₂ (ε / 2) (half_pos hε) z₀ hz₀
  refine ⟨t₁ ∩ t₂, inter_mem ht₁ ht₂, (hn₁.and hn₂).mono fun N ⟨hN₁, hN₂⟩ z ⟨hz₁, hz₂⟩ ↦ ?_⟩
  have hd₁ : ‖f₁ z - F₁ N z‖ < ε / 2 := by simpa [dist_eq_norm] using hN₁ z hz₁
  have hd₂ : ‖f₂ z - F₂ N z‖ < ε / 2 := by simpa [dist_eq_norm] using hN₂ z hz₂
  rw [dist_eq_norm, show f₁ z + f₂ z - (F₁ N z + F₂ N z) =
    (f₁ z - F₁ N z) + (f₂ z - F₂ N z) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma shiftedDiag_inv_prod_pow_asymptotic_filter {n : ℕ} {ℱ : Filter (Fin n → ℂ)}
    (jShift : Fin n → ℕ) {s : (Fin n → ℕ) → ℝ} {ℓ : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hP_ne : ∀ᶠ z : Fin n → ℂ in ℱ, (∏ i, z i ^ jShift i) ≠ 0)
    (hg : HasInvPowerAsymptotic ℱ (fun z ↦ ∏ i, z i) (shiftedDiagAssocSeq jShift s) ℓ g) :
    (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * g z - shiftedDiagPartialSum jShift s ℓ z) =o[ℱ]
      (fun z ↦ 1 / ∏ i, z i ^ (jShift i + ℓ + 1)) := by
  rw [hasInvPowerAsymptotic_iff] at hg; rw [isLittleO_iff] at hg ⊢; intro c hc
  filter_upwards [hg hc, hP_ne] with z hz hP
  have hpow : ∀ m : ℕ, (∏ i : Fin n, z i ^ (jShift i + m + 1)) =
      (∏ i : Fin n, z i ^ jShift i) * (∏ i : Fin n, z i) ^ (m + 1) := fun m ↦ by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [add_assoc, pow_add]
  have hlhs : ((∏ i, z i ^ jShift i)⁻¹ * g z - shiftedDiagPartialSum jShift s ℓ z) *
      (∏ i, z i ^ jShift i) =
      g z - invPowerPartialSum (shiftedDiagAssocSeq jShift s) ℓ (∏ i, z i) := by
    rw [sub_mul, mul_right_comm, inv_mul_cancel₀ hP, one_mul, shiftedDiagPartialSum_def,
      invPowerPartialSum_def, neg_mul, Finset.sum_mul]
    congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [hpow m]; field_simp [hP]
  have hrhs : (1 / ∏ i, z i ^ (jShift i + ℓ + 1)) * (∏ i, z i ^ jShift i) =
      1 / (∏ i, z i) ^ (ℓ + 1) := by rw [hpow ℓ]; field_simp [hP]
  rw [← hlhs, ← hrhs, norm_mul, norm_mul, ← mul_assoc] at hz
  exact le_of_mul_le_mul_right hz (norm_pos_iff.mpr hP)

private lemma hasShiftedDiagAsymptotic_stieltjesTransform1D_prodExtFilter {n : ℕ} (hn : 1 ≤ n)
    (jShift : Fin n → ℕ) {σ : Measure ℝ≥0} {s : (Fin n → ℕ) → ℝ}
    (hmom : HasFullMoments1D σ (shiftedDiagAssocSeq jShift s))
    {ε c : ℝ} (hε0 : 0 < ε) (hc : 0 < c) (ℓ : ℕ) :
    (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i) -
        shiftedDiagPartialSum jShift s ℓ z) =o[prodExtNontangentialFilter n ε c]
      (fun z ↦ 1 / ∏ i, z i ^ (jShift i + ℓ + 1)) := by
  rw [prodExtNontangentialFilter_def]
  have hw_norm : Tendsto (fun z : Fin n → ℂ ↦ ‖∏ i, z i‖)
      (multidimNontangentialFilter n ε ⊓ Filter.principal (prodExtSector n c)) atTop :=
    (tendsto_norm_prod_multidimNontangentialFilter hn ε).mono_left inf_le_left
  have hw_sec : ∀ᶠ z in multidimNontangentialFilter n ε ⊓ Filter.principal (prodExtSector n c),
      z ∈ multidimNontangentialSector n ε :=
    Filter.mem_inf_of_left (eventually_mem_multidimNontangentialSector n ε)
  have hw_ext : ∀ᶠ z in multidimNontangentialFilter n ε ⊓ Filter.principal (prodExtSector n c),
      (∏ i, z i) ≠ 0 ∧ ((∏ i, z i).re < 0 ∨ c * ‖∏ i, z i‖ ≤ |(∏ i, z i).im|) := by
    filter_upwards [hw_sec, Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz hzc
    rw [mem_multidimNontangentialSector_iff] at hz
    rw [mem_prodExtSector_iff] at hzc
    exact ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_zero_of_mem_nontangentialSector hε0 (hz i),
      hzc⟩
  have hP_ne : ∀ᶠ z in multidimNontangentialFilter n ε ⊓ Filter.principal (prodExtSector n c),
      (∏ i, z i ^ jShift i) ≠ 0 :=
    (eventually_prod_pow_ne_zero_multidim n jShift hε0).filter_mono inf_le_left
  exact shiftedDiag_inv_prod_pow_asymptotic_filter jShift hP_ne
    (hasInvPowerAsymptotic_stieltjesTransform1D_of_extSector hw_norm hc hw_ext hmom ℓ)

/-- For `n = 1 ∨ n = 2`, any finite Borel measure `σ` realizing `shiftedDiagAssocSeq jShift s`
gives a solution `z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i)` of
`SolvesShiftedDiagFullMP jShift s`. -/
theorem solvesShiftedDiagFullMP_inv_prod_pow_mul_stieltjesTransform1D {n : ℕ} (hn : n = 1 ∨ n = 2)
    (jShift : Fin n → ℕ) {σ : Measure ℝ≥0} {s : (Fin n → ℕ) → ℝ}
    (hmom : HasFullMoments1D σ (shiftedDiagAssocSeq jShift s)) :
    SolvesShiftedDiagFullMP jShift s
        (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i)) ∧
      (IsShiftedDiagonalSeq jShift s →
        ∀ ℓ : ℕ, SolvesMultidimTruncatedMP s ((∑ i, jShift i) + n * ℓ)
          (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i))) := by
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> omega
  have hfull : SolvesShiftedDiagFullMP jShift s
      (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i)) := by
    rw [solvesShiftedDiagFullMP_iff]; intro ℓ; rw [solvesShiftedDiagTruncatedMP_iff]
    intro ε ⟨hε0, hεpi⟩
    obtain ⟨hc, hsub, _⟩ := multidimNontangentialSector_prodExtSector hn hε0 hεpi
    refine (hasShiftedDiagAsymptotic_stieltjesTransform1D_prodExtFilter hn1 jShift hmom hε0 hc
      ℓ).mono ?_
    rw [prodExtNontangentialFilter_def]
    exact le_inf le_rfl (le_principal_iff.mpr
      ((eventually_mem_multidimNontangentialSector n ε).mono fun _ hz ↦ hsub hz))
  exact ⟨hfull, fun hs ℓ ↦ ((solvesShiftedDiagFullMP_iff.mp hfull) ℓ).solvesMultidimTruncatedMP
    hn1 hs⟩

/-- **Repaired determinate full $d_{j_1,\dots,j_n}$ theorem (`20pxprop4.2`, `20.th4.11`)**. -/
theorem shiftedDiag_full_determinate {n : ℕ} (hn : 1 ≤ n) (jShift : Fin n → ℕ)
    {s : (Fin n → ℕ) → ℝ} (hs : IsPosDefStieltjesSeq (shiftedDiagAssocSeq jShift s))
    (hnot : ¬ (Summable (fun j ↦ posDefAtomM (shiftedDiagAssocSeq jShift s) (j + 1)) ∧
      Summable (fun j ↦ posDefAtomL (shiftedDiagAssocSeq jShift s) (j + 1)))) :
    let sj := shiftedDiagAssocSeq jShift s
    let m := fun r ↦ Polynomial.C (posDefAtomM sj r)
    let l := fun r ↦ Polynomial.C (posDefAtomL sj r)
    let U : Set (Fin n → ℂ) :=
      {z | (∏ i, z i ^ jShift i) ≠ 0 ∧ (∏ i, z i) ∈ TauCeti.extNonnegReals}
    ∃ σ : Measure ℝ≥0, IsFiniteMeasure σ ∧ HasFullMoments1D σ sj ∧
      (∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → HasFullMoments1D μ sj → μ = σ) ∧
      TendstoLocallyUniformlyOn
        (fun N z ↦ (∏ i, z i ^ jShift i)⁻¹ *
          (evenSFraction m l N (∏ i, z i) ((0 : ℂ) : OnePoint ℂ)).elim 0 id)
        (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i)) atTop U ∧
      TendstoLocallyUniformlyOn
        (fun N z ↦ (∏ i, z i ^ jShift i)⁻¹ * (oddSFraction m l N (∏ i, z i) ∞).elim 0 id)
        (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i)) atTop U ∧
      TendstoLocallyUniformlyOn
        (fun N z ↦ (∏ i, z i ^ jShift i)⁻¹ *
          (jFraction (jAtomAOf (fun _ ↦ 1) sj) (jAtomBOf (fun _ ↦ 1) sj) N
            (∏ i, z i) ∞).elim 0 id)
        (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i)) atTop U ∧
      (∀ ε ∈ Ioo 0 (Real.pi / 2), ∀ c > 0, ∀ ℓ : ℕ,
        (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i) -
            shiftedDiagPartialSum jShift s ℓ z) =o[prodExtNontangentialFilter n ε c]
          (fun z ↦ 1 / ∏ i, z i ^ (jShift i + ℓ + 1))) ∧
      ((n = 1 ∨ n = 2) → SolvesShiftedDiagFullMP jShift s
        (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D σ (∏ i, z i))) := by
  intro sj m l U
  obtain ⟨σ, hfin, hmom, huniq, hev, hodd, hj, _⟩ := stieltjes_determinate_of_not_summable hs hnot
  have hc : ContinuousOn (fun z : Fin n → ℂ ↦ ∏ i, z i) U := prod_continuous_on_shifted n U
  have hinv_cont : ContinuousOn (fun z : Fin n → ℂ ↦ (∏ i, z i ^ jShift i)⁻¹) U :=
    ContinuousOn.inv₀ (by fun_prop) fun _ hz ↦ hz.1
  refine ⟨σ, hfin, hmom, huniq,
    tendstoLocallyUniformlyOn_continuous_mul hinv_cont (hev.comp _ (fun _ h ↦ h.2) hc),
    tendstoLocallyUniformlyOn_continuous_mul hinv_cont (hodd.comp _ (fun _ h ↦ h.2) hc),
    tendstoLocallyUniformlyOn_continuous_mul hinv_cont (hj.comp _ (fun _ h ↦ h.2) hc),
    fun ε ⟨hε0, _⟩ c hc0 ℓ ↦
      hasShiftedDiagAsymptotic_stieltjesTransform1D_prodExtFilter hn jShift hmom hε0 hc0 ℓ,
    fun hn2 ↦ (solvesShiftedDiagFullMP_inv_prod_pow_mul_stieltjesTransform1D hn2 jShift hmom).1⟩

/-- **Repaired indeterminate full $d_{j_1,\dots,j_n}$ theorem (`20.th4.11`, `20pxprop4.2`)**. -/
theorem shiftedDiag_full_indeterminate {n : ℕ} (hn : 1 ≤ n) (jShift : Fin n → ℕ)
    {s : (Fin n → ℕ) → ℝ} (hs : IsPosDefStieltjesSeq (shiftedDiagAssocSeq jShift s))
    (hm_sum : Summable (fun j ↦ posDefAtomM (shiftedDiagAssocSeq jShift s) (j + 1)))
    (hl_sum : Summable (fun j ↦ posDefAtomL (shiftedDiagAssocSeq jShift s) (j + 1))) :
    let sj := shiftedDiagAssocSeq jShift s
    let mConst := posDefAtomM sj
    let lConst := posDefAtomL sj
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    let U : Set (Fin n → ℂ) :=
      {z | (∏ i, z i ^ jShift i) ≠ 0 ∧ (∏ i, z i) ∈ TauCeti.extNonnegReals}
    (∀ r c : Fin 2, Differentiable ℂ (fun z : Fin n → ℂ ↦
      (shiftedDiagPreMatrixA jShift z * resolventMatrixInf mConst lConst (∏ i, z i)) r c)) ∧
      (∀ r c : Fin 2, TendstoLocallyUniformlyOn
        (fun N (z : Fin n → ℂ) ↦
          (shiftedDiagPreMatrixA jShift z * resolventMatrix m l (2 * N) (∏ i, z i)) r c)
        (fun z ↦
          (shiftedDiagPreMatrixA jShift z * resolventMatrixInf mConst lConst (∏ i, z i)) r c)
        atTop Set.univ) ∧
      (∀ τ : OnePoint ℂ,
        (τ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ = ((c : ℂ) : OnePoint ℂ)) →
        ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ HasFullMoments1D ν sj ∧
          (∀ z ∈ U,
            mobiusAct
              (shiftedDiagPreMatrixA jShift z * resolventMatrixInf mConst lConst (∏ i, z i)) τ =
              ↑((∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D ν (∏ i, z i))) ∧
          (∀ ε ∈ Ioo 0 (Real.pi / 2), ∀ c > 0, ∀ ℓ : ℕ,
            (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D ν (∏ i, z i) -
                shiftedDiagPartialSum jShift s ℓ z) =o[prodExtNontangentialFilter n ε c]
              (fun z ↦ 1 / ∏ i, z i ^ (jShift i + ℓ + 1))) ∧
          ((n = 1 ∨ n = 2) → SolvesShiftedDiagFullMP jShift s
            (fun z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D ν (∏ i, z i)))) ∧
      (∀ τ₁ τ₂ : OnePoint ℂ,
        (τ₁ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ₁ = ((c : ℂ) : OnePoint ℂ)) →
        (τ₂ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ₂ = ((c : ℂ) : OnePoint ℂ)) →
        τ₁ ≠ τ₂ → ∃ ν₁ ν₂ : Measure ℝ≥0, IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧
          HasFullMoments1D ν₁ sj ∧ HasFullMoments1D ν₂ sj ∧ ν₁ ≠ ν₂) ∧
      Summable (fun i ↦
        ‖Polynomial.aeval (∏ _ : Fin n, (0 : ℂ))
          (jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i)‖ ^ 2 /
          bTilde mConst lConst i) ∧
      Summable (fun i ↦
        ‖Polynomial.aeval (∏ _ : Fin n, (0 : ℂ))
          (jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) i)‖ ^ 2 /
          bTilde mConst lConst i) := by
  intro sj mConst lConst m l U
  obtain ⟨hdiff_W, hconv_W, hdist, _, hP_sum, hQ_sum⟩ :=
    stieltjes_indeterminate_of_summable hs hm_sum hl_sum
  have hprod_diff : Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ i, z i) := by fun_prop
  have hpre_diff : ∀ r k : Fin 2,
      Differentiable ℂ (fun z : Fin n → ℂ ↦ shiftedDiagPreMatrixA jShift z r k) := by
    intro r k; fin_cases r <;> fin_cases k
    · change Differentiable ℂ (fun _ : Fin n → ℂ ↦ (1 : ℂ)); fun_prop
    · change Differentiable ℂ (fun _ : Fin n → ℂ ↦ (0 : ℂ)); fun_prop
    · change Differentiable ℂ (fun _ : Fin n → ℂ ↦ (0 : ℂ)); fun_prop
    · change Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ i, z i ^ jShift i); fun_prop
  have hprod0 : (∏ _ : Fin n, (0 : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl
  have hpos := posDefAtoms_pos hs
  have hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j := fun j hj ↦
    ⟨(hpos j hj).1.le, (hpos j hj).2.le⟩
  refine ⟨fun r c ↦ ?_, fun r c ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hpre_diff r 0).mul ((hdiff_W 0 c).comp hprod_diff)).add
      ((hpre_diff r 1).mul ((hdiff_W 1 c).comp hprod_diff))
  · simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact tendstoLocallyUniformlyOn_add_fn
      (tendstoLocallyUniformlyOn_continuous_mul (hpre_diff r 0).continuous.continuousOn
        ((hconv_W 0 c).comp _ (fun _ h ↦ h) (prod_continuous_on_shifted n Set.univ)))
      (tendstoLocallyUniformlyOn_continuous_mul (hpre_diff r 1).continuous.continuousOn
        ((hconv_W 1 c).comp _ (fun _ h ↦ h) (prod_continuous_on_shifted n Set.univ)))
  · intro τ hτ
    obtain ⟨ν, hfin, hmom, hmob, _⟩ :=
      stieltjes_indeterminate_param_realization hs hm_sum hl_sum hτ
    refine ⟨ν, hfin, hmom, fun z hz ↦ ?_,
      fun ε ⟨hε0, _⟩ c hc0 ℓ ↦
        hasShiftedDiagAsymptotic_stieltjesTransform1D_prodExtFilter hn jShift hmom hε0 hc0 ℓ,
      fun hn2 ↦ (solvesShiftedDiagFullMP_inv_prod_pow_mul_stieltjesTransform1D hn2 jShift hmom).1⟩
    have hdet : (resolventMatrixInf mConst lConst (∏ i, z i)).det ≠ 0 := by
      rw [det_resolventMatrixInf hnonneg hm_sum hl_sum]; exact one_ne_zero
    rw [mobiusAct_mul hdet, hmob _ hz.2, mobiusAct_shiftedDiagPreMatrixA_coe hz.1, div_eq_inv_mul]
  · intro τ₁ τ₂ hτ₁ hτ₂ hne
    obtain ⟨ν₁, ν₂, hfin₁, hfin₂, hmom₁, hmom₂, hν_ne, _⟩ := hdist τ₁ τ₂ hτ₁ hτ₂ hne
    exact ⟨ν₁, ν₂, hfin₁, hfin₂, hmom₁, hmom₂, hν_ne⟩
  · simpa [hprod0, norm_aeval_zero_eq_abs_eval_shifted] using hP_sum
  · simpa [hprod0, norm_aeval_zero_eq_abs_eval_shifted] using hQ_sum

/-- **Complete $d_{j_1,\dots,j_n}$ Stieltjes indeterminacy equivalence**. -/
theorem shiftedDiag_full_indeterminate_iff {n : ℕ} (jShift : Fin n → ℕ)
    {s : (Fin n → ℕ) → ℝ} (hs : IsPosDefStieltjesSeq (shiftedDiagAssocSeq jShift s)) :
    (∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      HasFullMoments1D μ₁ (shiftedDiagAssocSeq jShift s) ∧
      HasFullMoments1D μ₂ (shiftedDiagAssocSeq jShift s) ∧ μ₁ ≠ μ₂) ↔
      Summable (fun j ↦ posDefAtomM (shiftedDiagAssocSeq jShift s) (j + 1)) ∧
        Summable (fun j ↦ posDefAtomL (shiftedDiagAssocSeq jShift s) (j + 1)) :=
  stieltjes_1D_indeterminate_iff hs

/-- **Erratum clarification for `\eqref{20.4.eert_2}`**: summability of the first
$d_{j_1,\dots,j_n}$ Hamburger series `∑ |P_i(0, ..., 0)|^2 / b̃_i` is equivalent to
`∑ m_j < ∞` alone. -/
theorem shiftedDiag_hamburger_P_summable_iff {n : ℕ} (hn : 1 ≤ n) (jShift : Fin n → ℕ)
    {s : (Fin n → ℕ) → ℝ} (hs : IsPosDefStieltjesSeq (shiftedDiagAssocSeq jShift s)) :
    let mConst := posDefAtomM (shiftedDiagAssocSeq jShift s)
    let lConst := posDefAtomL (shiftedDiagAssocSeq jShift s)
    Summable (fun i ↦
      ‖Polynomial.aeval (∏ _ : Fin n, (0 : ℂ))
        (jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i)‖ ^ 2 /
        bTilde mConst lConst i) ↔
      Summable (fun j ↦ mConst (j + 1)) := by
  intro mConst lConst
  have hpos := posDefAtoms_pos hs
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  have hprod0 : (∏ _ : Fin n, (0 : ℂ)) = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl
  simpa [hprod0, norm_aeval_zero_eq_abs_eval_shifted] using
    summable_jPolyP_eval_zero_sq_div_bTilde_iff hml

/-- Explicit `n`-dimensional `jShift`-shifted-diagonal sequence whose `shiftedDiagAssocSeq` is
`k ↦ 2 ^ (k ^ 2)`. -/
def shiftedDiagTwoPowSqSeq {n : ℕ} (jShift : Fin n → ℕ) (α : Fin n → ℕ) : ℝ :=
  if h : 0 < n then
    if ∀ k : Fin n, jShift k ≤ α k ∧ α k - jShift k = α ⟨0, h⟩ - jShift ⟨0, h⟩ then
      (2 : ℝ) ^ ((α ⟨0, h⟩ - jShift ⟨0, h⟩) ^ 2) / (Nat.multinomial Finset.univ α : ℝ)
    else 0
  else 0

theorem shiftedDiagTwoPowSqSeq_def {n : ℕ} (jShift : Fin n → ℕ) (α : Fin n → ℕ) :
    shiftedDiagTwoPowSqSeq jShift α =
      if h : 0 < n then
        if ∀ k : Fin n, jShift k ≤ α k ∧ α k - jShift k = α ⟨0, h⟩ - jShift ⟨0, h⟩ then
          (2 : ℝ) ^ ((α ⟨0, h⟩ - jShift ⟨0, h⟩) ^ 2) / (Nat.multinomial Finset.univ α : ℝ)
        else 0
      else 0 := by rfl

@[simp, grind =]
theorem shiftedDiagTwoPowSqSeq_apply {n : ℕ} (jShift : Fin n → ℕ) (α : Fin n → ℕ) :
    shiftedDiagTwoPowSqSeq jShift α =
      if h : 0 < n then
        if ∀ k : Fin n, jShift k ≤ α k ∧ α k - jShift k = α ⟨0, h⟩ - jShift ⟨0, h⟩ then
          (2 : ℝ) ^ ((α ⟨0, h⟩ - jShift ⟨0, h⟩) ^ 2) / (Nat.multinomial Finset.univ α : ℝ)
        else 0
      else 0 := by rfl

theorem isShiftedDiagonalSeq_shiftedDiagTwoPowSqSeq {n : ℕ} (jShift : Fin n → ℕ) :
    IsShiftedDiagonalSeq jShift (shiftedDiagTwoPowSqSeq jShift) := by
  rw [isShiftedDiagonalSeq_iff]; intro α hnot; rw [shiftedDiagTwoPowSqSeq_apply]
  split_ifs with h hdiag
  · exact absurd ⟨α ⟨0, h⟩ - jShift ⟨0, h⟩, fun k ↦ by have hk := hdiag k; omega⟩ hnot
  · rfl
  · rfl

@[simp]
theorem shiftedDiagAssocSeq_shiftedDiagTwoPowSqSeq {n : ℕ} {jShift : Fin n → ℕ} (hn : 1 ≤ n) :
    shiftedDiagAssocSeq jShift (shiftedDiagTwoPowSqSeq jShift) =
      fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2) := by
  ext k
  have hm_ne : (Nat.multinomial Finset.univ (fun i : Fin n ↦ jShift i + k) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos Finset.univ (fun i : Fin n ↦ jShift i + k)).ne'
  rw [shiftedDiagAssocSeq_def, shiftedDiagTwoPowSqSeq_apply]
  split_ifs with h hdiag
  · rw [Nat.add_sub_cancel_left, mul_div_cancel₀ _ hm_ne]
  · exact absurd (fun i ↦ ⟨Nat.le_add_right _ _, by simp⟩) hdiag
  · exact absurd hn (by omega)

/-- **Shifted-diagonal non-vacuity witness** for every valid shift `jShift` (`∃ k, jShift k = 0`).
-/
theorem shiftedDiagTwoPowSqSeq_witness {n : ℕ} {jShift : Fin n → ℕ}
    (hj : IsValidDiagShift jShift) :
    IsValidDiagShift jShift ∧
      IsShiftedDiagonalSeq jShift (shiftedDiagTwoPowSqSeq jShift) ∧
      shiftedDiagAssocSeq jShift (shiftedDiagTwoPowSqSeq jShift) =
        (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) ∧
      IsPosDefStieltjesSeq (shiftedDiagAssocSeq jShift (shiftedDiagTwoPowSqSeq jShift)) ∧
      (∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
        HasFullMoments1D μ₁ (shiftedDiagAssocSeq jShift (shiftedDiagTwoPowSqSeq jShift)) ∧
        HasFullMoments1D μ₂ (shiftedDiagAssocSeq jShift (shiftedDiagTwoPowSqSeq jShift)) ∧
        μ₁ ≠ μ₂) ∧
      Summable (fun j ↦ posDefAtomM
        (shiftedDiagAssocSeq jShift (shiftedDiagTwoPowSqSeq jShift)) (j + 1)) ∧
      Summable (fun j ↦ posDefAtomL
        (shiftedDiagAssocSeq jShift (shiftedDiagTwoPowSqSeq jShift)) (j + 1)) := by
  rw [isValidDiagShift_iff] at hj
  obtain ⟨k₀, hk₀⟩ := hj
  have hn : 1 ≤ n := by have := k₀.isLt; omega
  rw [shiftedDiagAssocSeq_shiftedDiagTwoPowSqSeq hn]
  exact ⟨isValidDiagShift_iff.mpr ⟨k₀, hk₀⟩, isShiftedDiagonalSeq_shiftedDiagTwoPowSqSeq jShift,
    rfl, isPosDefStieltjesSeq_two_pow_sq, two_pow_sq_indeterminate⟩

end FullShiftedDiagProblem

end Papers.arxiv_2501_05853

end
end
