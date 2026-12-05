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

public import Papers.arxiv_2501_05853.OneDimIndeterminate

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Main-Diagonal ($d_0$) Moment Problem (`Multdim_1.tex`, Section 2)

This module formalizes Section 2 (`arXiv:2501.05853v1`) under standard Lean axioms inside
`namespace Papers.«arxiv-2501.05853»`: truncated $d_0$ J-fractions (`20.th3.1`), odd and even
$d_0$ S-fractions (`20.th3.3`, `20.th3.4`), $d_0$-Stieltjes polynomials and resolvent
factorizations (`20p. def3.4`, `20p.prop3.7`, `20p.prop3.8`), the repaired full $d_0$ moment
problem (`20pxprop3.2`, `20.th3.6`) via `prodExtSector` and `prodExtNontangentialFilter`, and
concrete non-vacuity and indeterminacy witnesses.

## Formalization notes

* Eq. `(20.3.7)` writes exponent `i + ν + 2` instead of `i + ν + 1` and bottom-right entry
  `s_{ν-1}` instead of `s_ν`; `d0_jFractionStepSeq_eq_lowerHessToeplitz` and
  `d0_jFractionStepSeq_eq_det_shift` prove the exact formula.
* `\eqref{20.3.9}` states `1 / τ = O(1)` instead of the sharp `1 / τ = o(∏ i, z i)`;
  `erratum_20_3_9_hasInvBigO_strictly_stronger` witnesses the gap.
* Full $d_0$ Stieltjes-transform expansion on all of `multidimNontangentialSector n ε` holds for
  `n = 1 ∨ n = 2` (`multidimNontangentialSector_prodExtSector`), whereas for `n ≥ 3` the product
  `∏ i, z i` enters `[0, ∞)` (`prod_mem_pos_reals_of_three`), requiring
  `prodExtNontangentialFilter`.
* `\eqref{20.3.eert_2}` alone captures `∑ m_j < ∞` / Hamburger indeterminacy
  (`d0_hamburger_P_summable_iff`), while Stieltjes indeterminacy on `ℝ≥0` requires
  `∑ m_j < ∞ ∧ ∑ l_j < ∞` (`d0_full_indeterminate_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter Matrix MeasureTheory Metric Polynomial Set Topology
open scoped BigOperators ENNReal NNReal OnePoint

/-! ### Section 1: Truncated $d_0$ J-Fraction (`20.th3.1`, `\eqref{20.3.5}`–`\eqref{20.3.7}`) -/

section TruncatedJFraction

/-- **Proposition `20.th3.1` (`\eqref{20.3.5}`–`\eqref{20.3.6}`)**: for `1 ≤ n` and normal-index
enumeration `nIdx` of `d0AssocSeq s` up to `nIdx N` (`N ≥ 1`), `F` solves `SolvesD0TruncatedMP` of
order `2 * nIdx N - 1` iff along every nontangential sector `ε ∈ (0, π / 2)` it equals the `N`-step
J-fraction in `∏ i, z i` with tail `τ = o(1)`. -/
theorem d0_jFraction_representation_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (s : (Fin n → ℕ) → ℝ) (nIdx : ℕ → ℕ) (hn0 : nIdx 0 = 0)
    (hmono : ∀ j < N, nIdx j < nIdx (j + 1))
    (hnorm : ∀ j < N, IsNormalIndex (d0AssocSeq s) (nIdx (j + 1)))
    (hgap : ∀ j < N, ∀ k, nIdx j < k → k < nIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    (F : (Fin n → ℂ) → ℂ) :
    let stepW : ℕ → ℕ := fun j ↦ nIdx (j + 1) - nIdx j
    SolvesD0TruncatedMP s (2 * nIdx N - 1) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
        τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
          ∀ᶠ z in multidimNontangentialFilter n ε,
            (F z : OnePoint ℂ) =
              jFraction (jAtomAOf stepW (d0AssocSeq s)) (jAtomBOf stepW (d0AssocSeq s)) N
                (∏ i, z i) (τ z : OnePoint ℂ) := by
  intro stepW
  rw [solvesD0TruncatedMP_iff]
  obtain ⟨hsum, hspec, _⟩ := jFraction_stepSpecs_of_normalIndices nIdx hn0 N hmono hnorm hgap
  refine forall₂_congr fun ε _ ↦ ?_
  have hw := tendsto_norm_prod_multidimNontangentialFilter hn ε
  have heq := hasInvPowerAsymptotic_iterated_jFraction_iff (F := F) hw hN hspec
  dsimp only [stepW] at heq hsum
  rw [hsum] at heq
  exact heq

/-- Under `IsMainDiagonalSeq s`, any function admitting the depth-`N` J-fraction representation of
`20.th3.1` solves `SolvesMultidimTruncatedMP s (n * (2 * nIdx N - 1)) F`. -/
theorem d0_jFraction_solvesMultidimTruncatedMP {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {s : (Fin n → ℕ) → ℝ} (hs : IsMainDiagonalSeq s) (nIdx : ℕ → ℕ) (hn0 : nIdx 0 = 0)
    (hmono : ∀ j < N, nIdx j < nIdx (j + 1))
    (hnorm : ∀ j < N, IsNormalIndex (d0AssocSeq s) (nIdx (j + 1)))
    (hgap : ∀ j < N, ∀ k, nIdx j < k → k < nIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    {F : (Fin n → ℂ) → ℂ}
    (hrep : ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
      τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
        ∀ᶠ z in multidimNontangentialFilter n ε,
          (F z : OnePoint ℂ) =
            jFraction (jAtomAOf (fun j ↦ nIdx (j + 1) - nIdx j) (d0AssocSeq s))
              (jAtomBOf (fun j ↦ nIdx (j + 1) - nIdx j) (d0AssocSeq s)) N
              (∏ i, z i) (τ z : OnePoint ℂ)) :
    SolvesMultidimTruncatedMP s (n * (2 * nIdx N - 1)) F :=
  ((d0_jFraction_representation_iff hn hN s nIdx hn0 hmono hnorm hgap F).mpr
    hrep).solvesMultidimTruncatedMP hn hs

/-- Scalar atom formula (`\eqref{20.3.7}`) for `jAtomBOf` of `d0AssocSeq s`. -/
theorem d0_jAtomB_eq {n : ℕ} (s : (Fin n → ℕ) → ℝ) (stepW : ℕ → ℕ) (j : ℕ) :
    jAtomBOf stepW (d0AssocSeq s) j =
      jFractionStepSeqBy stepW (d0AssocSeq s) j (stepW j - 1) :=
  jAtomBOf_def stepW (d0AssocSeq s) j

/-- Polynomial atom determinant formula (`\eqref{20.3.7}`) for `a_j^{(d_0)}(z_1, ..., z_n)`
evaluated at `z : Fin n → ℂ`. -/
theorem d0_jAtomA_aeval_eq {n : ℕ} (s : (Fin n → ℕ) → ℝ) (stepW : ℕ → ℕ) (j : ℕ)
    (z : Fin n → ℂ) :
    let sj := jFractionStepSeqBy stepW (d0AssocSeq s) j
    let ν := stepW j
    Polynomial.aeval (∏ i, z i) (jAtomAOf stepW (d0AssocSeq s) j) =
      ((hankelDet sj ν : ℝ) : ℂ)⁻¹ *
        (Matrix.of fun r c : Fin (ν + 1) ↦
          if r.1 < ν then (sj (r.1 + c.1) : ℂ) else ∏ i : Fin n, z i ^ c.1).det := by
  intro sj ν
  rw [jAtomAOf_def, hankelOrthoPoly_def, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap,
    AlgHom.map_det, Complex.ofReal_inv]
  dsimp only [sj, ν]
  congr 1
  refine congrArg (fun M : Matrix (Fin (stepW j + 1)) (Fin (stepW j + 1)) ℂ ↦ M.det) ?_
  ext r c
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, hankelBorderedMatrix_apply,
    Matrix.of_apply]
  split_ifs <;> simp [Finset.prod_pow]

/-- Corrected `\eqref{20.3.7}` step-sequence formula via `lowerHessToeplitz` (exponent `i + ν + 1`,
fixing the paper's `i + ν + 2`). -/
theorem d0_jFractionStepSeq_eq_lowerHessToeplitz {n : ℕ} (s : (Fin n → ℕ) → ℝ) (stepW : ℕ → ℕ)
    {j : ℕ} (hsj : jFractionStepSeqBy stepW (d0AssocSeq s) j (stepW j - 1) ≠ 0) (i : ℕ) :
    let sj := jFractionStepSeqBy stepW (d0AssocSeq s) j
    let ν := stepW j
    jFractionStepSeqBy stepW (d0AssocSeq s) (j + 1) i =
      (-1 : ℝ) ^ (i + ν) / sj (ν - 1) ^ (i + ν + 1) *
        (lowerHessToeplitz (fun r ↦ sj (ν - 1 + r)) (i + ν + 1)).det := by
  rw [jFractionStepSeqBy_succ]; exact schurStepSeq_eq_lowerHessToeplitz hsj i

/-- Explicit matrix form of corrected `\eqref{20.3.7}` (`1 ≤ stepW j`, bottom-right entry `s_ν`). -/
theorem d0_jFractionStepSeq_eq_det_shift {n : ℕ} (s : (Fin n → ℕ) → ℝ) (stepW : ℕ → ℕ)
    {j : ℕ} (hν : 1 ≤ stepW j)
    (hsj : jFractionStepSeqBy stepW (d0AssocSeq s) j (stepW j - 1) ≠ 0) (i : ℕ) :
    let sj := jFractionStepSeqBy stepW (d0AssocSeq s) j
    let ν := stepW j
    jFractionStepSeqBy stepW (d0AssocSeq s) (j + 1) i =
      (-1 : ℝ) ^ (i + ν) / sj (ν - 1) ^ (i + ν + 1) *
        (Matrix.of fun r c : Fin (i + ν + 1) ↦
          if c.1 ≤ r.1 + 1 then sj (ν + r.1 - c.1) else 0).det := by
  rw [jFractionStepSeqBy_succ]; exact schurStepSeq_eq_det_shift hν hsj i

end TruncatedJFraction

/-! ### Section 2: Truncated Odd $d_0$ S-Fraction (`20.th3.3`, `20p. def3.4`, `20p.prop3.7`) -/

section TruncatedOddSFraction

/-- Bounded-reciprocal condition `1 / τ = O(1)` on `OnePoint ℂ` along `ℱ` (`\eqref{20.3.9}`). -/
def HasInvBigO {α : Type*} (ℱ : Filter α) (τ : α → OnePoint ℂ) : Prop :=
  ∃ σ : α → ℂ, (∀ᶠ x in ℱ, τ x = onePointInv (σ x : OnePoint ℂ)) ∧ σ =O[ℱ] (fun _ ↦ (1 : ℂ))

theorem hasInvBigO_def {α : Type*} (ℱ : Filter α) (τ : α → OnePoint ℂ) :
    HasInvBigO ℱ τ =
      (∃ σ : α → ℂ, (∀ᶠ x in ℱ, τ x = onePointInv (σ x : OnePoint ℂ)) ∧
        σ =O[ℱ] (fun _ ↦ (1 : ℂ))) := by rfl

@[simp, grind =]
theorem hasInvBigO_iff {α : Type*} {ℱ : Filter α} {τ : α → OnePoint ℂ} :
    HasInvBigO ℱ τ ↔
      ∃ σ : α → ℂ, (∀ᶠ x in ℱ, τ x = onePointInv (σ x : OnePoint ℂ)) ∧
        σ =O[ℱ] (fun _ ↦ (1 : ℂ)) := Iff.rfl

/-- Whenever `‖g x‖ → ∞` along `ℱ`, `HasInvBigO ℱ τ` implies `HasInvLittleO ℱ g τ`. -/
theorem HasInvBigO.hasInvLittleO {α : Type*} {ℱ : Filter α} {g : α → ℂ} {τ : α → OnePoint ℂ}
    (hτ : HasInvBigO ℱ τ) (hg : Tendsto (fun x ↦ ‖g x‖) ℱ atTop) : HasInvLittleO ℱ g τ := by
  obtain ⟨σ, hev, hO⟩ := hτ
  refine hasInvLittleO_iff.mpr ⟨σ, hev, hO.trans_isLittleO (isLittleO_iff.mpr fun c hc ↦ ?_)⟩
  filter_upwards [hg.eventually (eventually_gt_atTop c⁻¹)] with x hx
  simpa using ((inv_lt_iff_one_lt_mul₀' hc).mp hx).le

/-- **Proposition `20.th3.3` (`\eqref{20.3.8}`–`\eqref{20.3.10}`)**: sharp iff representation of
`SolvesD0TruncatedMP s (2 * νIdx N - 2) F` via `oddSFraction` with `1 / τ = o(∏ i, z i)`. -/
theorem d0_oddSFraction_representation_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (d0AssocSeq s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    (hνμ : ∀ j < N - 1, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N - 1, IsMuIndex (d0AssocSeq s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N - 1, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (d0AssocSeq s) k)
    (F : (Fin n → ℂ) → ℂ) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    SolvesD0TruncatedMP s (2 * νIdx N - 2) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → OnePoint ℂ,
        HasInvLittleO (multidimNontangentialFilter n ε) (fun z ↦ ∏ i, z i) τ ∧
          ∀ᶠ z in multidimNontangentialFilter n ε,
            (F z : OnePoint ℂ) =
              oddSFraction (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
                (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) N (∏ i, z i) (τ z) := by
  intro νStep μGapStep
  rw [solvesD0TruncatedMP_iff]
  obtain ⟨_, hsumOdd, hνSpec, hμSpec⟩ := sFrac_stepSpecs_of_nuMuIndices νIdx μIdx hμ0 N (N - 1)
    (Nat.sub_le N 1) hord hnuNorm hnuMin hνμ hmuIdx hmuMin
  have hsum_eq := hsumOdd (Nat.sub_lt hN Nat.zero_lt_one)
  rw [Nat.sub_add_cancel hN] at hsum_eq hνSpec
  have hνSpec' : ∀ j < N, 1 ≤ νStep j ∧
      (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep (d0AssocSeq s) j r = 0) ∧
      sFracSeqBy νStep μGapStep (d0AssocSeq s) j (νStep j - 1) ≠ 0 := fun j hj ↦ hνSpec j hj hj
  refine forall₂_congr fun ε _ ↦ ?_
  have hw := tendsto_norm_prod_multidimNontangentialFilter hn ε
  have heq := hasInvPowerAsymptotic_oddSFraction_iff (F := F) hw hN hνSpec' hμSpec
  dsimp only [νStep, μGapStep] at heq hsum_eq
  rw [hsum_eq] at heq
  exact heq

/-- Sufficient direction of `20.th3.3` under the stronger condition `\eqref{20.3.9}`
(`HasInvBigO`). -/
theorem d0_oddSFraction_of_hasInvBigO {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (d0AssocSeq s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    (hνμ : ∀ j < N - 1, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N - 1, IsMuIndex (d0AssocSeq s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N - 1, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (d0AssocSeq s) k)
    {F : (Fin n → ℂ) → ℂ}
    (hrep : ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → OnePoint ℂ,
      HasInvBigO (multidimNontangentialFilter n ε) τ ∧
        ∀ᶠ z in multidimNontangentialFilter n ε,
          (F z : OnePoint ℂ) =
            oddSFraction (sFracAtomMOf (fun j ↦ νIdx (j + 1) - μIdx j)
                (fun j ↦ μIdx (j + 1) - νIdx (j + 1)) (d0AssocSeq s))
              (sFracAtomLOf (fun j ↦ νIdx (j + 1) - μIdx j)
                (fun j ↦ μIdx (j + 1) - νIdx (j + 1)) (d0AssocSeq s)) N (∏ i, z i) (τ z)) :
    SolvesD0TruncatedMP s (2 * νIdx N - 2) F := by
  refine (d0_oddSFraction_representation_iff hn hN s νIdx μIdx hμ0 hord hnuNorm hnuMin hνμ
    hmuIdx hmuMin F).mpr fun ε hε ↦ ?_
  obtain ⟨τ, hτ, hev⟩ := hrep ε hε
  exact ⟨τ, hτ.hasInvLittleO (tendsto_norm_prod_multidimNontangentialFilter hn ε), hev⟩

/-- **Erratum witness for `\eqref{20.3.9}`**: for `n = 1, N = 1, s ≡ 1`, `F z = (-z 0 + √‖z 0‖)⁻¹`
solves `SolvesD0TruncatedMP s 0 F` (`IsMainDiagonalSeq s`), yet no `HasInvBigO` parameter
represents `F` via `oddSFraction` on `multidimNontangentialFilter 1 (π / 4)`. -/
theorem erratum_20_3_9_hasInvBigO_strictly_stronger :
    let s : (Fin 1 → ℕ) → ℝ := fun _ ↦ 1
    let νIdx : ℕ → ℕ := fun k ↦ k
    let μIdx : ℕ → ℕ := fun k ↦ k
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    let F : (Fin 1 → ℂ) → ℂ := fun z ↦ (-z 0 + ((Real.sqrt ‖z 0‖ : ℝ) : ℂ))⁻¹
    IsMainDiagonalSeq s ∧ SolvesD0TruncatedMP s (2 * νIdx 1 - 2) F ∧
      ¬ ∃ τ : (Fin 1 → ℂ) → OnePoint ℂ,
        HasInvBigO (multidimNontangentialFilter 1 (Real.pi / 4)) τ ∧
          ∀ᶠ z in multidimNontangentialFilter 1 (Real.pi / 4),
            (F z : OnePoint ℂ) =
              oddSFraction (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
                (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) 1 (∏ i, z i) (τ z) := by
  intro s νIdx μIdx νStep μGapStep F
  have hs_diag : IsMainDiagonalSeq s := isMainDiagonalSeq_iff.mpr fun α j k hne ↦
    absurd (congrArg α ((Fin.eq_zero j).trans (Fin.eq_zero k).symm)) hne
  have hm1_eq : sFracAtomMOf νStep μGapStep (d0AssocSeq s) 1 = 1 := by
    have hv : νStep 0 = 1 := by simp [νStep, νIdx, μIdx]
    rw [sFracAtomMOf_succ, sFracSeqBy_zero, hv, sFracAtomM_def, sFracAtomMMatrix_def]
    simp [s, d0AssocSeq_apply]
  have hne_fn : ∀ {u : ℂ}, 2 < ‖u‖ → -u + ((Real.sqrt ‖u‖ : ℝ) : ℂ) ≠ 0 := fun {u} hu2 h0 ↦ by
    have hu_eq : u = ((Real.sqrt ‖u‖ : ℝ) : ℂ) := by linear_combination -h0
    have h1 : ‖u‖ = Real.sqrt ‖u‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using congrArg norm hu_eq
    nlinarith [Real.sq_sqrt (norm_nonneg u)]
  have hsol : SolvesD0TruncatedMP s (2 * νIdx 1 - 2) F := by
    refine (d0_oddSFraction_representation_iff (n := 1) (N := 1) le_rfl le_rfl s νIdx μIdx rfl
      (fun _ _ ↦ Nat.lt_succ_self _)
      (fun j hj ↦ by
        cases Nat.lt_one_iff.mp hj; simp [νIdx, isNormalIndex_iff, s, d0AssocSeq_apply])
      (fun j hj k hk1 hk2 ↦ by cases Nat.lt_one_iff.mp hj; dsimp [νIdx, μIdx] at hk1 hk2; omega)
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) F).mpr fun ε _ ↦ ?_
    let ℱ := multidimNontangentialFilter 1 ε
    have hw : Tendsto (fun z : Fin 1 → ℂ ↦ ‖z 0‖) ℱ atTop :=
      tendsto_norm_coord_multidimNontangentialFilter ε 0
    let σ : (Fin 1 → ℂ) → ℂ := fun z ↦ ((Real.sqrt ‖z 0‖ : ℝ) : ℂ)
    have hσo : σ =o[ℱ] (fun z : Fin 1 → ℂ ↦ ∏ i, z i) := by
      refine isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [hw.eventually (eventually_gt_atTop (max 1 c⁻¹ ^ 2))] with z hz
      have hsq : c⁻¹ < Real.sqrt ‖z 0‖ := by
        have hm := lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (le_max_right 1 c⁻¹) 2) hz
        rwa [← Real.lt_sqrt (by positivity)] at hm
      have hc_le : 1 ≤ c * Real.sqrt ‖z 0‖ := ((inv_lt_iff_one_lt_mul₀' hc).mp hsq).le
      rw [show ‖σ z‖ = Real.sqrt ‖z 0‖ by
          simp [σ, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)],
        Fin.prod_univ_one]
      conv_rhs => rw [← Real.mul_self_sqrt (norm_nonneg (z 0))]
      nlinarith [Real.sqrt_nonneg ‖z 0‖]
    refine ⟨fun z ↦ onePointInv (σ z : OnePoint ℂ),
      hasInvLittleO_iff.mpr ⟨σ, Eventually.of_forall fun _ ↦ rfl, hσo⟩, ?_⟩
    filter_upwards [hw.eventually (eventually_gt_atTop (2 : ℝ))] with z hz2
    rw [oddSFraction_one, hm1_eq, Fin.prod_univ_one, map_one, mul_one, onePointInv_onePointInv,
      onePointAdd_coe, onePointInv_coe_of_ne_zero (hne_fn hz2)]
  refine ⟨hs_diag, hsol, ?_⟩
  rintro ⟨τ, ⟨σ, hτ, hO⟩, hev⟩
  let ℱ := multidimNontangentialFilter 1 (Real.pi / 4)
  have : ℱ.NeBot := multidimNontangentialFilter_neBot (by positivity) (by linarith [Real.pi_pos])
  have hw : Tendsto (fun z : Fin 1 → ℂ ↦ ‖z 0‖) ℱ atTop :=
    tendsto_norm_coord_multidimNontangentialFilter (Real.pi / 4) 0
  obtain ⟨C, hC⟩ := hO.bound
  have hsqrt_le : ∀ᶠ z in ℱ, Real.sqrt ‖z 0‖ ≤ C := by
    filter_upwards [hev, hτ, hC, hw.eventually (eventually_gt_atTop (2 : ℝ))] with z hfz hτz hCz hz2
    have hne := hne_fn hz2
    rw [oddSFraction_one, hm1_eq, Fin.prod_univ_one, map_one, mul_one, hτz,
      onePointInv_onePointInv, onePointAdd_coe] at hfz
    by_cases hd0 : -z 0 + σ z = 0
    · rw [hd0, onePointInv_zero] at hfz; exact absurd hfz (OnePoint.coe_ne_infty _)
    · rw [onePointInv_coe_of_ne_zero hd0, OnePoint.coe_eq_coe] at hfz
      have hinv := congrArg Inv.inv hfz
      dsimp only [F] at hinv; rw [inv_inv, inv_inv] at hinv
      have hσ_eq : σ z = ((Real.sqrt ‖z 0‖ : ℝ) : ℂ) := by linear_combination -hinv
      rw [hσ_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        norm_one, mul_one] at hCz
      exact hCz
  obtain ⟨z, hle, hgt⟩ :=
    (hsqrt_le.and (hw.eventually (eventually_gt_atTop ((max C 0 + 1) ^ 2)))).exists
  linarith [(Real.lt_sqrt (by positivity)).mpr hgt, le_max_left C 0]

/-- Toeplitz inverse matrix equations at step `j` (`\eqref{20.3.11}`–`\eqref{20.3.12}`). -/
theorem d0_sFrac_toeplitz_equations {n : ℕ} (s : (Fin n → ℕ) → ℝ) (νStep μGapStep : ℕ → ℕ)
    {j : ℕ} (hν : 1 ≤ νStep j)
    (hzero : ∀ r < νStep j - 1, sFracSeqBy νStep μGapStep (d0AssocSeq s) j r = 0)
    (hne : sFracSeqBy νStep μGapStep (d0AssocSeq s) j (νStep j - 1) ≠ 0)
    (hg0 : ∀ r < μGapStep j, sFracMidSeqOf νStep μGapStep (d0AssocSeq s) j r = 0)
    (hgne : sFracMidSeqOf νStep μGapStep (d0AssocSeq s) j (μGapStep j) ≠ 0) (K : ℕ) :
    lowerTriToeplitz (fun r ↦
        if r < νStep j then
          (sFracAtomMOf νStep μGapStep (d0AssocSeq s) (j + 1)).coeff (νStep j - 1 - r)
        else -sFracMidSeqOf νStep μGapStep (d0AssocSeq s) j (r - νStep j)) K *
      lowerTriToeplitz (fun u ↦ sFracSeqBy νStep μGapStep (d0AssocSeq s) j (νStep j - 1 + u)) K =
      1 ∧
    lowerTriToeplitz (fun r ↦
        if r ≤ μGapStep j then
          (sFracAtomLOf νStep μGapStep (d0AssocSeq s) (j + 1)).coeff (μGapStep j - r)
        else -sFracSeqBy νStep μGapStep (d0AssocSeq s) (j + 1) (r - (μGapStep j + 1))) K *
      lowerTriToeplitz (fun u ↦ sFracMidSeqOf νStep μGapStep (d0AssocSeq s) j (μGapStep j + u)) K =
      1 :=
  sFrac_toeplitz_equations_at_step hν hzero hne hg0 hgne K

/-- **Remark `20p. cor 3.3` (`\eqref{20.3.14x1}`)**: under `IsRegularEvenUpTo`, every atom
`l_{j+1}` (`j < N - 1`) is constant equal to `(s^{(d_0, 2j+2)}_{-1})⁻¹`. -/
theorem d0_oddSFraction_atomL_const_of_isRegularEvenUpTo {n N : ℕ} (s : (Fin n → ℕ) → ℝ)
    (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hreg : IsRegularEvenUpTo (d0AssocSeq s) (μIdx (N - 1)))
    (hord : ∀ j < N - 1, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N - 1, IsNormalIndex (d0AssocSeq s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N - 1, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    (hνμ : ∀ j < N - 1, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N - 1, IsMuIndex (d0AssocSeq s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N - 1, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (d0AssocSeq s) k) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    ∀ j < N - 1, μGapStep j = 0 ∧
      sFracAtomLOf νStep μGapStep (d0AssocSeq s) (j + 1) =
        Polynomial.C ((sFracMidSeqOf νStep μGapStep (d0AssocSeq s) j 0)⁻¹) :=
  sFracAtomLOf_const_of_isRegularEvenUpTo νIdx μIdx hμ0 (N - 1) hreg hord hnuNorm hnuMin hνμ hmuIdx
    hmuMin

/-- $d_0$-Stieltjes polynomials of the first kind $P_{k, d_0}^+(z_1, \dots, z_n)$ (`20p. def3.4`,
`k : ℤ`). -/
def d0StieltjesPPlus {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (k : ℤ)
    (z : Fin n → ℂ) : ℂ :=
  Polynomial.aeval (∏ i, z i)
    (stieltjesPPlusInt (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
      (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) k)

theorem d0StieltjesPPlus_def {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (k : ℤ)
    (z : Fin n → ℂ) :
    d0StieltjesPPlus νStep μGapStep s k z =
      Polynomial.aeval (∏ i, z i)
        (stieltjesPPlusInt (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
          (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) k) := by rfl

@[simp, grind =]
theorem d0StieltjesPPlus_apply {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (k : ℤ)
    (z : Fin n → ℂ) :
    d0StieltjesPPlus νStep μGapStep s k z =
      Polynomial.aeval (∏ i, z i)
        (stieltjesPPlusInt (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
          (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) k) := by rfl

/-- $d_0$-Stieltjes polynomials of the second kind $Q_{k, d_0}^+(z_1, \dots, z_n)$ (`20p. def3.4`,
`k : ℤ`). -/
def d0StieltjesQPlus {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (k : ℤ)
    (z : Fin n → ℂ) : ℂ :=
  Polynomial.aeval (∏ i, z i)
    (stieltjesQPlusInt (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
      (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) k)

theorem d0StieltjesQPlus_def {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (k : ℤ)
    (z : Fin n → ℂ) :
    d0StieltjesQPlus νStep μGapStep s k z =
      Polynomial.aeval (∏ i, z i)
        (stieltjesQPlusInt (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
          (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) k) := by rfl

@[simp, grind =]
theorem d0StieltjesQPlus_apply {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (k : ℤ)
    (z : Fin n → ℂ) :
    d0StieltjesQPlus νStep μGapStep s k z =
      Polynomial.aeval (∏ i, z i)
        (stieltjesQPlusInt (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
          (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) k) := by rfl

theorem d0StieltjesPPlus_neg_one {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    (z : Fin n → ℂ) : d0StieltjesPPlus νStep μGapStep s (-1) z = 0 := by simp

theorem d0StieltjesPPlus_zero {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    (z : Fin n → ℂ) : d0StieltjesPPlus νStep μGapStep s 0 z = 1 := by simp

theorem d0StieltjesQPlus_neg_one {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    (z : Fin n → ℂ) : d0StieltjesQPlus νStep μGapStep s (-1) z = 1 := by simp

theorem d0StieltjesQPlus_zero {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    (z : Fin n → ℂ) : d0StieltjesQPlus νStep μGapStep s 0 z = 0 := by simp

/-- Even difference equation (`\eqref{20.3.14xz1}`) for `d0StieltjesPPlus` (`j ≥ 1`). -/
theorem d0StieltjesPPlus_even_sub {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    {j : ℕ} (hj : 1 ≤ j) (z : Fin n → ℂ) :
    d0StieltjesPPlus νStep μGapStep s (2 * (j : ℤ)) z -
        d0StieltjesPPlus νStep μGapStep s (2 * (j : ℤ) - 2) z =
      Polynomial.aeval (∏ i, z i) (sFracAtomLOf νStep μGapStep (d0AssocSeq s) j) *
        d0StieltjesPPlus νStep μGapStep s (2 * (j : ℤ) - 1) z := by
  simp only [d0StieltjesPPlus_apply, ← map_sub, ← map_mul, stieltjesPPlusInt_even_sub _ _ hj]

/-- Odd difference equation (`\eqref{20.3.14xz1}`) for `d0StieltjesPPlus`. -/
theorem d0StieltjesPPlus_odd_sub {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    (j : ℕ) (z : Fin n → ℂ) :
    d0StieltjesPPlus νStep μGapStep s (2 * (j : ℤ) + 1) z -
        d0StieltjesPPlus νStep μGapStep s (2 * (j : ℤ) - 1) z =
      -Polynomial.aeval (∏ i, z i) (sFracAtomMOf νStep μGapStep (d0AssocSeq s) (j + 1)) *
          d0StieltjesPPlus νStep μGapStep s (2 * (j : ℤ)) z * (∏ i, z i) := by
  have h := congrArg (Polynomial.aeval (∏ i, z i))
    (stieltjesPPlusInt_odd_sub (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
      (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) j)
  simp only [d0StieltjesPPlus_apply, map_sub, map_mul, map_neg, Polynomial.aeval_X] at h ⊢
  linear_combination h

/-- Even difference equation (`\eqref{20.3.14xz1}`) for `d0StieltjesQPlus` (`j ≥ 1`). -/
theorem d0StieltjesQPlus_even_sub {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    {j : ℕ} (hj : 1 ≤ j) (z : Fin n → ℂ) :
    d0StieltjesQPlus νStep μGapStep s (2 * (j : ℤ)) z -
        d0StieltjesQPlus νStep μGapStep s (2 * (j : ℤ) - 2) z =
      Polynomial.aeval (∏ i, z i) (sFracAtomLOf νStep μGapStep (d0AssocSeq s) j) *
        d0StieltjesQPlus νStep μGapStep s (2 * (j : ℤ) - 1) z := by
  simp only [d0StieltjesQPlus_apply, ← map_sub, ← map_mul, stieltjesQPlusInt_even_sub _ _ hj]

/-- Odd difference equation (`\eqref{20.3.14xz1}`) for `d0StieltjesQPlus`. -/
theorem d0StieltjesQPlus_odd_sub {n : ℕ} (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ)
    (j : ℕ) (z : Fin n → ℂ) :
    d0StieltjesQPlus νStep μGapStep s (2 * (j : ℤ) + 1) z -
        d0StieltjesQPlus νStep μGapStep s (2 * (j : ℤ) - 1) z =
      -Polynomial.aeval (∏ i, z i) (sFracAtomMOf νStep μGapStep (d0AssocSeq s) (j + 1)) *
          d0StieltjesQPlus νStep μGapStep s (2 * (j : ℤ)) z * (∏ i, z i) := by
  have h := congrArg (Polynomial.aeval (∏ i, z i))
    (stieltjesQPlusInt_odd_sub (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
      (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) j)
  simp only [d0StieltjesQPlus_apply, map_sub, map_mul, map_neg, Polynomial.aeval_X] at h ⊢
  linear_combination h

/-- **Proposition `20p.prop3.7(1)` (`\eqref{20.3.prp3.5}`)**: odd resolvent Möbius characterization
of `SolvesD0TruncatedMP s (2 * νIdx N - 2) F`. -/
theorem d0_oddSFraction_resolvent_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (d0AssocSeq s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    (hνμ : ∀ j < N - 1, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N - 1, IsMuIndex (d0AssocSeq s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N - 1, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (d0AssocSeq s) k)
    (F : (Fin n → ℂ) → ℂ) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    SolvesD0TruncatedMP s (2 * νIdx N - 2) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → OnePoint ℂ,
        HasInvLittleO (multidimNontangentialFilter n ε) (fun z ↦ ∏ i, z i) τ ∧
          ∀ᶠ z in multidimNontangentialFilter n ε,
            (F z : OnePoint ℂ) =
              mobiusAct (resolventMatrix (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
                (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) (2 * N - 1) (∏ i, z i)) (τ z) := by
  intro νStep μGapStep
  have h := d0_oddSFraction_representation_iff hn hN s νIdx μIdx hμ0 hord hnuNorm hnuMin hνμ hmuIdx
    hmuMin F
  dsimp only [νStep, μGapStep] at h ⊢
  rw [h]
  simp_rw [oddSFraction_eq_mobiusAct_resolventMatrix _ _ hN]

/-- **Proposition `20p.prop3.7(2)` (`\eqref{20.3.prp3.5.1}`–`\eqref{20.3.prp3.5.3}`)**:
matrix representation of `W_{2N-1, d_0}` in terms of `d0StieltjesPPlus` / `d0StieltjesQPlus` and
its alternating `stepMatrixM`/`stepMatrixL` product factorization. -/
theorem d0_resolventMatrix_odd_eq_and_factor {n N : ℕ} (hN : 1 ≤ N)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (z : Fin n → ℂ) :
    let m := sFracAtomMOf νStep μGapStep (d0AssocSeq s)
    let l := sFracAtomLOf νStep μGapStep (d0AssocSeq s)
    let w : ℂ := ∏ i, z i
    resolventMatrix m l (2 * N - 1) w =
      Matrix.of ![![d0StieltjesQPlus νStep μGapStep s (2 * N - 1 : ℕ) z,
                    d0StieltjesQPlus νStep μGapStep s (2 * N - 2 : ℕ) z],
                  ![d0StieltjesPPlus νStep μGapStep s (2 * N - 1 : ℕ) z,
                    d0StieltjesPPlus νStep μGapStep s (2 * N - 2 : ℕ) z]] ∧
      resolventMatrix m l (2 * N - 1) w =
        ((List.range (N - 1)).map (fun j ↦
          stepMatrixM (m (j + 1)) w * stepMatrixL (l (j + 1)) w)).prod *
          stepMatrixM (m N) w := by
  intro m l w
  refine ⟨?_, ?_⟩
  · simpa [d0StieltjesQPlus_apply, d0StieltjesPPlus_apply, stieltjesQPlusInt_natCast,
      stieltjesPPlusInt_natCast, m, l, w] using resolventMatrix_odd m l hN w
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    clear hN
    rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    induction k with
    | zero => simpa using resolventMatrix_two_mul_add_one m l 0 w
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ← Matrix.mul_assoc, resolventMatrix_two_mul_add_one,
        show 2 * (k + 1) = 2 * k + 2 by omega, resolventMatrix_two_mul_add_two, ih,
        Matrix.mul_assoc]

end TruncatedOddSFraction

/-! ### Section 3: Truncated Even $d_0$ S-Fraction (`20.th3.4`, `20p.prop3.8`) -/

section TruncatedEvenSFraction

/-- **Proposition `20.th3.4` (`\eqref{20.3.14}`–`\eqref{20.3.15}`)**: iff representation of
`SolvesD0TruncatedMP s (2 * μIdx N - 1) F` via `evenSFraction` with `τ = o(1)`. -/
theorem d0_evenSFraction_representation_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (d0AssocSeq s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    (hνμ : ∀ j < N, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N, IsMuIndex (d0AssocSeq s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (d0AssocSeq s) k)
    (F : (Fin n → ℂ) → ℂ) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    SolvesD0TruncatedMP s (2 * μIdx N - 1) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
        τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
          ∀ᶠ z in multidimNontangentialFilter n ε,
            (F z : OnePoint ℂ) =
              evenSFraction (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
                (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) N (∏ i, z i) (τ z : OnePoint ℂ) := by
  intro νStep μGapStep
  rw [solvesD0TruncatedMP_iff]
  obtain ⟨hsumEven, _, hνSpec, hμSpec⟩ := sFrac_stepSpecs_of_nuMuIndices νIdx μIdx hμ0 N N le_rfl
    hord hnuNorm hnuMin hνμ hmuIdx hmuMin
  have hsum_eq := hsumEven N le_rfl
  have hνSpec' : ∀ j < N, 1 ≤ νStep j ∧
      (∀ r < νStep j - 1, sFracSeqBy νStep μGapStep (d0AssocSeq s) j r = 0) ∧
      sFracSeqBy νStep μGapStep (d0AssocSeq s) j (νStep j - 1) ≠ 0 :=
    fun j hj ↦ hνSpec j (Nat.lt_succ_of_lt hj) hj
  refine forall₂_congr fun ε _ ↦ ?_
  have hw := tendsto_norm_prod_multidimNontangentialFilter hn ε
  have heq := hasInvPowerAsymptotic_evenSFraction_iff (F := F) hw hN hνSpec' hμSpec
  dsimp only [νStep, μGapStep] at heq hsum_eq
  rw [hsum_eq] at heq
  exact heq

/-- Under `IsMainDiagonalSeq s`, any depth-`N` `evenSFraction` representation solves
`SolvesMultidimTruncatedMP s (n * (2 * μIdx N - 1)) F`. -/
theorem d0_evenSFraction_solvesMultidimTruncatedMP {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {s : (Fin n → ℕ) → ℝ} (hs : IsMainDiagonalSeq s) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (d0AssocSeq s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    (hνμ : ∀ j < N, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N, IsMuIndex (d0AssocSeq s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (d0AssocSeq s) k)
    {F : (Fin n → ℂ) → ℂ}
    (hrep : ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
      τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
        ∀ᶠ z in multidimNontangentialFilter n ε,
          (F z : OnePoint ℂ) =
            evenSFraction (sFracAtomMOf (fun j ↦ νIdx (j + 1) - μIdx j)
                (fun j ↦ μIdx (j + 1) - νIdx (j + 1)) (d0AssocSeq s))
              (sFracAtomLOf (fun j ↦ νIdx (j + 1) - μIdx j)
                (fun j ↦ μIdx (j + 1) - νIdx (j + 1)) (d0AssocSeq s)) N
              (∏ i, z i) (τ z : OnePoint ℂ)) :
    SolvesMultidimTruncatedMP s (n * (2 * μIdx N - 1)) F :=
  ((d0_evenSFraction_representation_iff hn hN s νIdx μIdx hμ0 hord hnuNorm hnuMin hνμ hmuIdx
    hmuMin F).mpr hrep).solvesMultidimTruncatedMP hn hs

/-- **Remark `20p. cor 3.5` (`\eqref{20.3.14y1}`)**: under `IsRegularEvenUpTo s (μIdx N)`, every
atom `l_{j+1}` (`j < N`) is constant equal to `(s^{(d_0, 2j+2)}_{-1})⁻¹`. -/
theorem d0_evenSFraction_atomL_const_of_isRegularEvenUpTo {n N : ℕ} (s : (Fin n → ℕ) → ℝ)
    (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hreg : IsRegularEvenUpTo (d0AssocSeq s) (μIdx N))
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (d0AssocSeq s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    (hνμ : ∀ j < N, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N, IsMuIndex (d0AssocSeq s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (d0AssocSeq s) k) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    ∀ j < N, μGapStep j = 0 ∧
      sFracAtomLOf νStep μGapStep (d0AssocSeq s) (j + 1) =
        Polynomial.C ((sFracMidSeqOf νStep μGapStep (d0AssocSeq s) j 0)⁻¹) :=
  sFracAtomLOf_const_of_isRegularEvenUpTo νIdx μIdx hμ0 N hreg hord hnuNorm hnuMin hνμ hmuIdx
    hmuMin

/-- **Proposition `20p.prop3.8(1)` (`\eqref{20.3.prp3.8}`)**: even resolvent Möbius
characterization of `SolvesD0TruncatedMP s (2 * μIdx N - 1) F`. -/
theorem d0_evenSFraction_resolvent_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (s : (Fin n → ℕ) → ℝ) (νIdx μIdx : ℕ → ℕ) (hμ0 : μIdx 0 = 0)
    (hord : ∀ j < N, μIdx j < νIdx (j + 1))
    (hnuNorm : ∀ j < N, IsNormalIndex (d0AssocSeq s) (νIdx (j + 1)))
    (hnuMin : ∀ j < N, ∀ k, μIdx j < k → k < νIdx (j + 1) → ¬ IsNormalIndex (d0AssocSeq s) k)
    (hνμ : ∀ j < N, νIdx (j + 1) ≤ μIdx (j + 1))
    (hmuIdx : ∀ j < N, IsMuIndex (d0AssocSeq s) (μIdx (j + 1)))
    (hmuMin : ∀ j < N, ∀ k, νIdx (j + 1) ≤ k → k < μIdx (j + 1) →
      ¬ IsMuIndex (d0AssocSeq s) k)
    (F : (Fin n → ℂ) → ℂ) :
    let νStep : ℕ → ℕ := fun j ↦ νIdx (j + 1) - μIdx j
    let μGapStep : ℕ → ℕ := fun j ↦ μIdx (j + 1) - νIdx (j + 1)
    SolvesD0TruncatedMP s (2 * μIdx N - 1) F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
        τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
          ∀ᶠ z in multidimNontangentialFilter n ε,
            (F z : OnePoint ℂ) =
              mobiusAct (resolventMatrix (sFracAtomMOf νStep μGapStep (d0AssocSeq s))
                (sFracAtomLOf νStep μGapStep (d0AssocSeq s)) (2 * N) (∏ i, z i))
                (τ z : OnePoint ℂ) := by
  intro νStep μGapStep
  have h := d0_evenSFraction_representation_iff hn hN s νIdx μIdx hμ0 hord hnuNorm hnuMin hνμ hmuIdx
    hmuMin F
  dsimp only [νStep, μGapStep] at h ⊢
  rw [h]
  simp_rw [evenSFraction_eq_mobiusAct_resolventMatrix _ _ hN]

/-- **Proposition `20p.prop3.8(2)` (`\eqref{20.3.prp3.8.1}`–`\eqref{20.3.prp3.8.2}`)**:
matrix representation of `W_{2N, d_0}` in terms of `d0StieltjesPPlus` / `d0StieltjesQPlus` and
its alternating `stepMatrixM`/`stepMatrixL` product factorization. -/
theorem d0_resolventMatrix_even_eq_and_factor {n N : ℕ} (hN : 1 ≤ N)
    (νStep μGapStep : ℕ → ℕ) (s : (Fin n → ℕ) → ℝ) (z : Fin n → ℂ) :
    let m := sFracAtomMOf νStep μGapStep (d0AssocSeq s)
    let l := sFracAtomLOf νStep μGapStep (d0AssocSeq s)
    let w : ℂ := ∏ i, z i
    resolventMatrix m l (2 * N) w =
      Matrix.of ![![d0StieltjesQPlus νStep μGapStep s (2 * N - 1 : ℕ) z,
                    d0StieltjesQPlus νStep μGapStep s (2 * N : ℕ) z],
                  ![d0StieltjesPPlus νStep μGapStep s (2 * N - 1 : ℕ) z,
                    d0StieltjesPPlus νStep μGapStep s (2 * N : ℕ) z]] ∧
      resolventMatrix m l (2 * N) w =
        ((List.range N).map (fun j ↦
          stepMatrixM (m (j + 1)) w * stepMatrixL (l (j + 1)) w)).prod := by
  intro m l w
  refine ⟨?_, ?_⟩
  · rw [resolventMatrix_even m l hN w]
    simp only [d0StieltjesQPlus_apply, d0StieltjesPPlus_apply, stieltjesQPlusInt_natCast,
      stieltjesPPlusInt_natCast, m, l, w]
  · induction N with
    | zero => omega
    | succ N ih =>
      by_cases hN0 : N = 0
      · subst hN0
        rw [show 2 * (0 + 1) = 2 * 0 + 2 by rfl, resolventMatrix_two_mul_add_two,
          resolventMatrix_two_mul_add_one, resolventMatrix_zero, one_mul]
        simp
      · rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ← ih (Nat.pos_of_ne_zero hN0), show 2 * (N + 1) = 2 * N + 2 by omega,
          resolventMatrix_two_mul_add_two, resolventMatrix_two_mul_add_one, Matrix.mul_assoc]

end TruncatedEvenSFraction

/-! ### Section 4: Full $d_0$ Moment Problem (Repaired `20pxprop3.2` and `20.th3.6`) -/

section FullD0Problem

/-- Extended product sector `{z ∈ ℂ^n | Re(∏ i, z i) < 0 ∨ c * ‖∏ i, z i‖ ≤ |Im(∏ i, z i)|}`
ensuring `∏ i, z i` stays uniformly bounded away from `[0, ∞)`. -/
def prodExtSector (n : ℕ) (c : ℝ) : Set (Fin n → ℂ) :=
  {z | (∏ i, z i).re < 0 ∨ c * ‖∏ i, z i‖ ≤ |(∏ i, z i).im|}

theorem prodExtSector_def (n : ℕ) (c : ℝ) :
    prodExtSector n c = {z | (∏ i, z i).re < 0 ∨ c * ‖∏ i, z i‖ ≤ |(∏ i, z i).im|} := by rfl

@[simp, grind =]
theorem mem_prodExtSector_iff {n : ℕ} {c : ℝ} {z : Fin n → ℂ} :
    z ∈ prodExtSector n c ↔ (∏ i, z i).re < 0 ∨ c * ‖∏ i, z i‖ ≤ |(∏ i, z i).im| := Iff.rfl

/-- Restricted nontangential filter `multidimNontangentialFilter n ε ⊓ 𝓟 (prodExtSector n c)`
for arbitrary dimension `n ≥ 1`. -/
def prodExtNontangentialFilter (n : ℕ) (ε c : ℝ) : Filter (Fin n → ℂ) :=
  multidimNontangentialFilter n ε ⊓ Filter.principal (prodExtSector n c)

theorem prodExtNontangentialFilter_def (n : ℕ) (ε c : ℝ) :
    prodExtNontangentialFilter n ε c =
      multidimNontangentialFilter n ε ⊓ Filter.principal (prodExtSector n c) := by rfl

private lemma isFiniteMeasure_of_hasFullMoments1D {σ : Measure ℝ≥0} {s1D : ℕ → ℝ}
    (hmom : HasFullMoments1D σ s1D) : IsFiniteMeasure σ := by
  have h0 : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) σ := by
    simpa using ((hasFullMoments1D_iff.mp hmom) 0).1
  exact (integrable_const_iff.mp h0).resolve_left one_ne_zero

private lemma norm_one_sub_div_ge_of_extSector {c : ℝ} (hc : 0 < c) {u : ℂ} (hu0 : u ≠ 0)
    (hu : u.re < 0 ∨ c * ‖u‖ ≤ |u.im|) {r : ℝ} (hr : 0 ≤ r) :
    min c 1 / 2 ≤ ‖1 - (r : ℂ) / u‖ ∧ min c 1 * ‖(r : ℂ) / u‖ ≤ ‖1 - (r : ℂ) / u‖ := by
  set c' : ℝ := min c 1
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right c 1
  set v : ℂ := (r : ℂ) / u
  have hv_norm : ‖v‖ = r / ‖u‖ := by simp [v, abs_of_nonneg hr]
  have hre : v.re = r * u.re / ‖u‖ ^ 2 := by
    rw [div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero, Complex.normSq_eq_norm_sq]
  have him : v.im = -r * u.im / ‖u‖ ^ 2 := by
    rw [div_im, ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub, Complex.normSq_eq_norm_sq]
    ring
  have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have him_abs : |v.im| = r * |u.im| / ‖u‖ ^ 2 := by
    rw [him, abs_div, abs_of_nonneg (sq_nonneg ‖u‖), abs_mul, abs_neg, abs_of_nonneg hr]
  have h1v_ge : c' * ‖v‖ ≤ ‖1 - v‖ := by
    rcases hu with hre_u | him_u
    · have hvre : v.re ≤ 0 := by
        rw [hre]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
      have hsq : ‖v‖ ^ 2 ≤ ‖1 - v‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [sub_re, one_re, sub_im, one_im, zero_sub]; nlinarith
      exact (mul_le_of_le_one_left (norm_nonneg v) hc'1).trans (le_of_sq_le_sq hsq (norm_nonneg _))
    · have hc'le : c' * ‖v‖ ≤ |v.im| := by
        calc
          c' * ‖v‖ ≤ c * (r / ‖u‖) := by rw [hv_norm]; gcongr; exact min_le_left c 1
          _ = r * (c * ‖u‖) / ‖u‖ ^ 2 := by field_simp [hnorm_u.ne']
          _ ≤ r * |u.im| / ‖u‖ ^ 2 := by gcongr
          _ = |v.im| := him_abs.symm
      exact hc'le.trans (by simpa using Complex.abs_im_le_norm (1 - v))
  refine ⟨?_, h1v_ge⟩
  rcases hu with hre_u | _
  · have hvre : v.re ≤ 0 := by
      rw [hre]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
    have h1 : 1 ≤ |(1 - v).re| := by
      simp only [sub_re, one_re]; rw [abs_of_nonneg (by linarith)]; linarith
    exact (by linarith : c' / 2 ≤ 1).trans (h1.trans (Complex.abs_re_le_norm (1 - v)))
  · rcases le_or_gt (1 / 2) ‖v‖ with hge | hlt
    · exact (by linarith [mul_le_mul_of_nonneg_left hge hc'0.le] : c' / 2 ≤ c' * ‖v‖).trans h1v_ge
    · have htri : 1 - ‖v‖ ≤ ‖1 - v‖ := by simpa [norm_one] using norm_sub_norm_le (1 : ℂ) v
      linarith

/-- **General extended-sector Hamburger–Nevanlinna expansion**: if `HasFullMoments1D σ s1D` and
along `ℱ` we have `‖w x‖ → ∞` with `w x ≠ 0` and `(w x).re < 0 ∨ c * ‖w x‖ ≤ |(w x).im|`
(`0 < c`), then `x ↦ stieltjesTransform1D σ (w x)` satisfies `HasInvPowerAsymptotic ℱ w s1D ℓ`. -/
theorem hasInvPowerAsymptotic_stieltjesTransform1D_of_extSector {α : Type*} {ℱ : Filter α}
    {w : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {c : ℝ} (hc : 0 < c)
    (hw_ext : ∀ᶠ x in ℱ, w x ≠ 0 ∧ ((w x).re < 0 ∨ c * ‖w x‖ ≤ |(w x).im|))
    {σ : Measure ℝ≥0} {s1D : ℕ → ℝ} (hmom : HasFullMoments1D σ s1D) (ℓ : ℕ) :
    HasInvPowerAsymptotic ℱ w s1D ℓ (fun x ↦ stieltjesTransform1D σ (w x)) := by
  have hfin : IsFiniteMeasure σ := isFiniteMeasure_of_hasFullMoments1D hmom
  let S : Set ℂ := {u : ℂ | u ≠ 0 ∧ (u.re < 0 ∨ c * ‖u‖ ≤ |u.im|)}
  let 𝒢 : Filter ℂ := Filter.atTop.comap norm ⊓ Filter.principal S
  have h𝒢_cg : 𝒢.IsCountablyGenerated := by dsimp [𝒢]; infer_instance
  have h𝒢_norm : Tendsto norm 𝒢 atTop := tendsto_comap.mono_left inf_le_left
  have h𝒢_mem : ∀ᶠ u in 𝒢, u ∈ S := Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hw_𝒢 : Tendsto w ℱ 𝒢 :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hw, tendsto_principal.mpr hw_ext⟩
  suffices hmain : HasInvPowerAsymptotic 𝒢 id s1D ℓ (stieltjesTransform1D σ) from
    hasInvPowerAsymptotic_iff.mpr ((hasInvPowerAsymptotic_iff.mp hmain).comp_tendsto hw_𝒢)
  rw [hasInvPowerAsymptotic_iff]
  set c' : ℝ := min c 1
  have hc'0 : 0 < c' := lt_min hc one_pos
  let R : ℂ → ℝ≥0 → ℂ := fun u t ↦
    -((t : ℝ) : ℂ) ^ ℓ * ((((t : ℝ) : ℂ) / u) / (1 - ((t : ℝ) : ℂ) / u))
  have hbd_u : ∀ {u : ℂ}, u ∈ S → ∀ t : ℝ≥0,
      c' / 2 ≤ ‖1 - ((t : ℝ) : ℂ) / u‖ ∧ c' * ‖((t : ℝ) : ℂ) / u‖ ≤ ‖1 - ((t : ℝ) : ℂ) / u‖ :=
    fun hu t ↦ norm_one_sub_div_ge_of_extSector hc hu.1 hu.2 t.coe_nonneg
  have hint_tend : Tendsto (fun u : ℂ ↦ ∫ t : ℝ≥0, R u t ∂σ) 𝒢 (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _ : ℝ≥0, (0 : ℂ) ∂σ by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ≥0 ↦ (t : ℝ) ^ ℓ * c'⁻¹) ?_ ?_ ((hasFullMoments1D_iff.mp hmom ℓ).1.mul_const _) ?_
    · filter_upwards [h𝒢_mem] with u hu
      refine (Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
        fun t h0 ↦ ?_)).aestronglyMeasurable
      have hle := (hbd_u hu t).1; rw [h0, norm_zero] at hle; linarith
    · filter_upwards [h𝒢_mem] with u hu
      refine Eventually.of_forall fun t ↦ ?_
      obtain ⟨h1, h2⟩ := hbd_u hu t
      have hdiv_le : ‖(((t : ℝ) : ℂ) / u) / (1 - ((t : ℝ) : ℂ) / u)‖ ≤ c'⁻¹ := by
        rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (half_pos hc'0) h1), le_inv_mul_iff₀ hc'0]
        exact h2
      dsimp only [R]; rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg t.coe_nonneg]
      exact mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg t.coe_nonneg ℓ)
    · refine Eventually.of_forall fun t ↦ ?_
      have hw0 : Tendsto (fun u : ℂ ↦ ((t : ℝ) : ℂ) / u) 𝒢 (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [norm_div, div_eq_mul_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg t.coe_nonneg] using (tendsto_inv_atTop_zero.comp h𝒢_norm).const_mul (t : ℝ)
      have hdiv0 : Tendsto (fun u : ℂ ↦ (((t : ℝ) : ℂ) / u) / (1 - ((t : ℝ) : ℂ) / u))
          𝒢 (𝓝 0) := by
        simpa only [Pi.div_def, zero_div] using
          hw0.div (by simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hw0) one_ne_zero
      simpa [R] using hdiv0.const_mul (-((t : ℝ) : ℂ) ^ ℓ)
  refine ((isBigO_refl (fun u : ℂ ↦ 1 / u ^ (ℓ + 1)) 𝒢).mul_isLittleO
    ((isLittleO_one_iff ℂ).mpr hint_tend)).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [h𝒢_mem, h𝒢_norm.eventually (eventually_ge_atTop (1 : ℝ))] with u hu hu1
  have hu0 : u ≠ 0 := hu.1
  have hint_ker : Integrable (fun t : ℝ≥0 ↦ (((t : ℝ) : ℂ) - u)⁻¹) σ := by
    have hcont : Continuous (fun t : ℝ≥0 ↦ (((t : ℝ) : ℂ) - u)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun t h0 ↦ ?_
      have heq : ((t : ℝ) : ℂ) - u = -u * (1 - ((t : ℝ) : ℂ) / u) := by
        field_simp [hu0]; ring
      rw [heq, mul_eq_zero, neg_eq_zero] at h0
      rcases h0 with rfl | h0
      · exact hu0 rfl
      · have h1 := (hbd_u hu t).1; rw [h0, norm_zero] at h1; linarith
    refine (integrable_const ((c' / 2)⁻¹)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    have heq : ((t : ℝ) : ℂ) - u = -u * (1 - ((t : ℝ) : ℂ) / u) := by field_simp [hu0]; ring
    rw [heq, norm_inv, norm_mul, norm_neg]
    exact inv_anti₀ (by positivity) (by
      have := mul_le_mul hu1 (hbd_u hu t).1 (by positivity) (norm_nonneg u); linarith)
  have hint_poly : ∀ j ∈ Finset.range (ℓ + 1),
      Integrable (fun t : ℝ≥0 ↦ -((((t : ℝ) ^ j : ℝ) : ℂ) / u ^ (j + 1))) σ :=
    fun j _ ↦ (((hasFullMoments1D_iff.mp hmom j).1.ofReal).div_const _).neg
  have hsum_eq : invPowerPartialSum s1D ℓ u =
      ∫ t : ℝ≥0, (∑ j ∈ Finset.range (ℓ + 1), -((((t : ℝ) ^ j : ℝ) : ℂ) / u ^ (j + 1))) ∂σ := by
    rw [integral_finsetSum _ hint_poly, invPowerPartialSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_neg, integral_div, integral_complex_ofReal, (hasFullMoments1D_iff.mp hmom j).2]
  dsimp only [id_eq]
  rw [stieltjesTransform1D_apply, hsum_eq,
    ← integral_sub hint_ker (integrable_finsetSum _ hint_poly), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; set v : ℂ := ((t : ℝ) : ℂ) / u
  have h1v_ne : 1 - v ≠ 0 := fun h0 ↦ by
    have h1 := (hbd_u hu t).1; dsimp only [v] at h0; rw [h0, norm_zero] at h1; linarith
  have hgeom : (1 - v)⁻¹ - ∑ j ∈ Finset.range (ℓ + 1), v ^ j = v ^ (ℓ + 1) / (1 - v) := by
    rw [eq_div_iff h1v_ne, sub_mul, inv_mul_cancel₀ h1v_ne, geom_sum_mul_neg v (ℓ + 1)]; ring
  have hker_eq : (((t : ℝ) : ℂ) - u)⁻¹ = -(1 / u) * (1 - v)⁻¹ := by
    rw [show ((t : ℝ) : ℂ) - u = -u * (1 - v) by dsimp only [v]; field_simp [hu0]; ring, mul_inv]
    field_simp [hu0]
  have hsum_v : (∑ j ∈ Finset.range (ℓ + 1), -((((t : ℝ) ^ j : ℝ) : ℂ) / u ^ (j + 1))) =
      -(1 / u) * ∑ j ∈ Finset.range (ℓ + 1), v ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [v]; rw [ofReal_pow, div_pow, pow_succ]; ring
  symm; rw [hker_eq, hsum_v, ← mul_sub, hgeom]
  dsimp only [R, v]; rw [div_pow, pow_succ, pow_succ]; field_simp [hu0, h1v_ne]

/-- **Sharp sector containment (`n = 1 ∨ n = 2`)**: for `n = 1` or `n = 2` and `ε ∈ (0, π / 2)`,
all of `multidimNontangentialSector n ε` lies inside `prodExtSector n c` (hence `∏ i, z i` avoids
`[0, ∞)` and lies in `TauCeti.extNonnegReals`). -/
theorem multidimNontangentialSector_prodExtSector {n : ℕ} (hn : n = 1 ∨ n = 2)
    {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    let c : ℝ :=
      if n = 1 then min (1 / 2) (Real.sin ε)
      else if ε < Real.pi / 4 then Real.sin (2 * ε) else 1
    0 < c ∧ multidimNontangentialSector n ε ⊆ prodExtSector n c ∧
      ∀ z ∈ multidimNontangentialSector n ε,
        (∏ i, z i) ≠ 0 ∧ (∏ i, z i) ∈ TauCeti.extNonnegReals := by
  intro c
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hc_pos : 0 < c := by
    dsimp only [c]; split_ifs
    · exact lt_min (by norm_num) hsin_pos
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    · exact one_pos
  have hsub : multidimNontangentialSector n ε ⊆ prodExtSector n c := by
    intro z hz
    rw [mem_multidimNontangentialSector_iff] at hz; rw [mem_prodExtSector_iff]
    rcases hn with rfl | rfl
    · have him := (mem_nontangentialSector_iff_norm_mul_sin_lt_im hε0 hεpi).mp (hz 0)
      right; simp only [Fin.prod_univ_one]
      have hcle : c ≤ Real.sin ε := by simp [c]
      calc c * ‖z 0‖ ≤ Real.sin ε * ‖z 0‖ := mul_le_mul_of_nonneg_right hcle (norm_nonneg _)
        _ = ‖z 0‖ * Real.sin ε := mul_comm _ _
        _ ≤ |(z 0).im| := him.le.trans (le_abs_self _)
    · simp only [Fin.prod_univ_two]
      have hz0 := ne_zero_of_mem_nontangentialSector hε0 (hz 0)
      have hz1 := ne_zero_of_mem_nontangentialSector hε0 (hz 1)
      have h0_mem := hz 0; have h1_mem := hz 1
      rw [mem_nontangentialSector_iff] at h0_mem h1_mem
      set θ : ℝ := (z 0).arg + (z 1).arg
      have hre : (z 0 * z 1).re = ‖z 0 * z 1‖ * Real.cos θ := by
        rw [Complex.mul_re, ← Complex.norm_mul_cos_arg (z 0), ← Complex.norm_mul_cos_arg (z 1),
          ← Complex.norm_mul_sin_arg (z 0), ← Complex.norm_mul_sin_arg (z 1), norm_mul,
          Real.cos_add]; ring
      have him : (z 0 * z 1).im = ‖z 0 * z 1‖ * Real.sin θ := by
        rw [Complex.mul_im, ← Complex.norm_mul_cos_arg (z 0), ← Complex.norm_mul_cos_arg (z 1),
          ← Complex.norm_mul_sin_arg (z 0), ← Complex.norm_mul_sin_arg (z 1), norm_mul,
          Real.sin_add]; ring
      have hnorm_pos : 0 < ‖z 0 * z 1‖ := norm_pos_iff.mpr (mul_ne_zero hz0 hz1)
      by_cases hpi4 : ε < Real.pi / 4
      · have hc_eq : c = Real.sin (2 * ε) := by simp [c, hpi4]
        rcases lt_or_ge (Real.pi / 2) θ with hgt | hle
        · rcases lt_or_ge θ (3 * Real.pi / 2) with hlt | hge
          · left; rw [hre]
            exact mul_neg_of_pos_of_neg hnorm_pos
              (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith))
          · right
            have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith : -(Real.pi / 2) ≤ 2 * ε)
              (by linarith : 2 * Real.pi - θ ≤ Real.pi / 2)
              (by linarith : 2 * ε ≤ 2 * Real.pi - θ)
            rw [Real.sin_two_pi_sub] at hsin_le
            have hsin_pos2 : 0 < Real.sin (2 * ε) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
            rw [hc_eq, him, abs_mul, abs_of_pos hnorm_pos, mul_comm]
            exact mul_le_mul_of_nonneg_left (by rw [abs_of_neg (by linarith)]; exact hsin_le)
              hnorm_pos.le
        · right
          have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith : -(Real.pi / 2) ≤ 2 * ε) hle (by linarith : 2 * ε ≤ θ)
          have hsin_pos2 : 0 < Real.sin (2 * ε) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
          rw [hc_eq, him, abs_mul, abs_of_pos hnorm_pos, mul_comm]
          exact mul_le_mul_of_nonneg_left (by rw [abs_of_pos (by linarith)]; exact hsin_le)
            hnorm_pos.le
      · left; rw [hre]
        exact mul_neg_of_pos_of_neg hnorm_pos
          (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  refine ⟨hc_pos, hsub, fun z hz ↦ ?_⟩
  have hne : (∏ i, z i) ≠ 0 := by
    rw [mem_multidimNontangentialSector_iff] at hz
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_zero_of_mem_nontangentialSector hε0 (hz i)
  refine ⟨hne, ?_⟩
  rcases hsub hz with hre | him
  · exact TauCeti.mem_extNonnegReals_iff.mpr (Or.inl hre)
  · exact TauCeti.mem_extNonnegReals_of_im_ne_zero
      (abs_pos.mp (lt_of_lt_of_le (mul_pos hc_pos (norm_pos_iff.mpr hne)) him))

/-- **Obstruction for `n = 3`**: for every `ε ∈ (0, π / 3)`, there exists an unbounded family in
`multidimNontangentialSector 3 ε` whose product `∏ i, z i` lies on `(0, ∞)`. -/
theorem prod_mem_pos_reals_of_three {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε < Real.pi / 3) :
    let u : ℂ := Complex.exp (I * ((2 * Real.pi / 3 : ℝ) : ℂ))
    let ray : ℝ → (Fin 3 → ℂ) := fun r _ ↦ (r : ℂ) * u
    (∀ r > 0, ray r ∈ multidimNontangentialSector 3 ε ∧
      ∏ i, ray r i = ((r ^ 3 : ℝ) : ℂ) ∧ ∏ i, ray r i ∉ TauCeti.extNonnegReals) ∧
      Tendsto (fun r ↦ ‖∏ i, ray r i‖) atTop atTop := by
  intro u ray
  have harg : u.arg = 2 * Real.pi / 3 := by
    have hmem : 2 * Real.pi / 3 ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    dsimp only [u]
    rw [mul_comm I _, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hmem]
  have hu3 : u ^ 3 = 1 := by
    dsimp only [u]; rw [← Complex.exp_nat_mul]
    rw [show ((3 : ℕ) : ℂ) * (I * ((2 * Real.pi / 3 : ℝ) : ℂ)) = 2 * Real.pi * I by
      push_cast; ring, Complex.exp_two_pi_mul_I]
  have hprod_eq : ∀ r : ℝ, ∏ i, ray r i = ((r ^ 3 : ℝ) : ℂ) := fun r ↦ by
    simp [ray, mul_pow, hu3]
  refine ⟨fun r hr ↦ ⟨mem_multidimNontangentialSector_iff.mpr fun i ↦ ?_, hprod_eq r, ?_⟩, ?_⟩
  · rw [mem_nontangentialSector_iff]
    dsimp only [ray]; rw [Complex.arg_real_mul u hr, harg]
    exact ⟨by linarith, by linarith⟩
  · rw [hprod_eq r, TauCeti.mem_extNonnegReals_iff, Complex.ofReal_re, Complex.ofReal_im]
    simp [pow_nonneg hr.le 3]
  · simp_rw [hprod_eq, Complex.norm_real, Real.norm_eq_abs]
    exact (tendsto_pow_atTop (by omega : 3 ≠ 0)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ (abs_of_nonneg (pow_nonneg hr 3)).symm)

/-- Order monotonicity for `SolvesD0TruncatedMP`. -/
theorem SolvesD0TruncatedMP.mono {n m ℓ : ℕ} (hn : 1 ≤ n) {s : (Fin n → ℕ) → ℝ}
    {F : (Fin n → ℂ) → ℂ} (hF : SolvesD0TruncatedMP s ℓ F) (hmℓ : m ≤ ℓ) :
    SolvesD0TruncatedMP s m F := by
  rw [solvesD0TruncatedMP_iff] at hF ⊢
  exact fun ε hε ↦ (hF ε hε).mono (tendsto_norm_prod_multidimNontangentialFilter hn ε) hmℓ

/-- Extended-sector `HasInvPowerAsymptotic` along `prodExtNontangentialFilter n ε c` for any
`n ≥ 1` whenever `HasFullMoments1D σ (d0AssocSeq s)`. -/
theorem hasInvPowerAsymptotic_stieltjesTransform1D_prodExtFilter {n : ℕ} (hn : 1 ≤ n)
    {σ : Measure ℝ≥0} {s : (Fin n → ℕ) → ℝ} (hmom : HasFullMoments1D σ (d0AssocSeq s))
    {ε c : ℝ} (hε0 : 0 < ε) (hc : 0 < c) (ℓ : ℕ) :
    HasInvPowerAsymptotic (prodExtNontangentialFilter n ε c) (fun z ↦ ∏ i, z i) (d0AssocSeq s) ℓ
      (fun z ↦ stieltjesTransform1D σ (∏ i, z i)) := by
  have hw_norm : Tendsto (fun z : Fin n → ℂ ↦ ‖∏ i, z i‖)
      (prodExtNontangentialFilter n ε c) atTop :=
    (tendsto_norm_prod_multidimNontangentialFilter hn ε).mono_left inf_le_left
  have hw_sec : ∀ᶠ z in prodExtNontangentialFilter n ε c,
      z ∈ multidimNontangentialSector n ε :=
    Filter.mem_inf_of_left (eventually_mem_multidimNontangentialSector n ε)
  have hw_ext : ∀ᶠ z in prodExtNontangentialFilter n ε c,
      (∏ i, z i) ≠ 0 ∧ ((∏ i, z i).re < 0 ∨ c * ‖∏ i, z i‖ ≤ |(∏ i, z i).im|) := by
    filter_upwards [hw_sec, Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz hzc
    rw [mem_multidimNontangentialSector_iff] at hz
    exact ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_zero_of_mem_nontangentialSector hε0 (hz i),
      hzc⟩
  exact hasInvPowerAsymptotic_stieltjesTransform1D_of_extSector hw_norm hc hw_ext hmom ℓ

/-- For `n = 1 ∨ n = 2`, any finite Borel measure `σ` realizing `d0AssocSeq s` gives a solution
`z ↦ stieltjesTransform1D σ (∏ i, z i)` of `SolvesD0FullMP s` (and of `SolvesMultidimTruncatedMP
s (n * ℓ)` whenever `IsMainDiagonalSeq s`). -/
theorem solvesD0FullMP_stieltjesTransform1D {n : ℕ} (hn : n = 1 ∨ n = 2)
    {σ : Measure ℝ≥0} {s : (Fin n → ℕ) → ℝ} (hmom : HasFullMoments1D σ (d0AssocSeq s)) :
    SolvesD0FullMP s (fun z ↦ stieltjesTransform1D σ (∏ i, z i)) ∧
      (IsMainDiagonalSeq s →
        ∀ ℓ : ℕ, SolvesMultidimTruncatedMP s (n * ℓ)
          (fun z ↦ stieltjesTransform1D σ (∏ i, z i))) := by
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> omega
  have hfull : SolvesD0FullMP s (fun z ↦ stieltjesTransform1D σ (∏ i, z i)) := by
    rw [solvesD0FullMP_iff]
    intro ℓ
    rw [solvesD0TruncatedMP_iff]
    intro ε ⟨hε0, hεpi⟩
    obtain ⟨hc, hsub, _⟩ := multidimNontangentialSector_prodExtSector hn hε0 hεpi
    have hinf : multidimNontangentialFilter n ε ≤ prodExtNontangentialFilter n ε _ :=
      le_inf le_rfl (le_principal_iff.mpr ((eventually_mem_multidimNontangentialSector n ε).mono
        fun _ hz ↦ hsub hz))
    exact (hasInvPowerAsymptotic_stieltjesTransform1D_prodExtFilter hn1 hmom hε0 hc ℓ).mono_filter
      hinf
  exact ⟨hfull, fun hs ℓ ↦ ((solvesD0FullMP_iff.mp hfull) ℓ).solvesMultidimTruncatedMP hn1 hs⟩

private lemma prod_continuous_on (n : ℕ) (U : Set (Fin n → ℂ)) :
    ContinuousOn (fun z : Fin n → ℂ ↦ ∏ i, z i) U := by fun_prop

private lemma norm_aeval_zero_eq_abs_eval (P : ℝ[X]) :
    ‖Polynomial.aeval (0 : ℂ) P‖ = |P.eval 0| := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Complex.coe_algebraMap,
    Polynomial.coeff_zero_eq_eval_zero, Complex.norm_real, Real.norm_eq_abs]

/-- **Repaired determinate full `d_0` theorem (`20pxprop3.2`, `20.th3.6`)**: if
`IsPosDefStieltjesSeq (d0AssocSeq s)` and either `∑ posDefAtomM (d0AssocSeq s) (j + 1)` or
`∑ posDefAtomL (d0AssocSeq s) (j + 1)` diverges, there is a unique finite Borel measure `σ` on
`ℝ≥0` realizing `d0AssocSeq s`, `evenSFraction ... ↑0`, `oddSFraction ... ∞`, and contracted
`jFraction ... ∞` converge locally uniformly on `{z | ∏ i, z i ∈ TauCeti.extNonnegReals}` to
`z ↦ stieltjesTransform1D σ (∏ i, z i)`, which satisfies `prodExtNontangentialFilter` asymptotics
for all `n ≥ 1` and `SolvesD0FullMP s` for `n = 1 ∨ n = 2`. -/
theorem d0_full_determinate {n : ℕ} (hn : 1 ≤ n) {s : (Fin n → ℕ) → ℝ}
    (hs : IsPosDefStieltjesSeq (d0AssocSeq s))
    (hnot : ¬ (Summable (fun j ↦ posDefAtomM (d0AssocSeq s) (j + 1)) ∧
      Summable (fun j ↦ posDefAtomL (d0AssocSeq s) (j + 1)))) :
    let m := fun r ↦ Polynomial.C (posDefAtomM (d0AssocSeq s) r)
    let l := fun r ↦ Polynomial.C (posDefAtomL (d0AssocSeq s) r)
    let U : Set (Fin n → ℂ) := {z | (∏ i, z i) ∈ TauCeti.extNonnegReals}
    ∃ σ : Measure ℝ≥0, IsFiniteMeasure σ ∧ HasFullMoments1D σ (d0AssocSeq s) ∧
      (∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → HasFullMoments1D μ (d0AssocSeq s) → μ = σ) ∧
      TendstoLocallyUniformlyOn
        (fun N z ↦ (evenSFraction m l N (∏ i, z i) ((0 : ℂ) : OnePoint ℂ)).elim 0 id)
        (fun z ↦ stieltjesTransform1D σ (∏ i, z i)) atTop U ∧
      TendstoLocallyUniformlyOn (fun N z ↦ (oddSFraction m l N (∏ i, z i) ∞).elim 0 id)
        (fun z ↦ stieltjesTransform1D σ (∏ i, z i)) atTop U ∧
      TendstoLocallyUniformlyOn
        (fun N z ↦ (jFraction (jAtomAOf (fun _ ↦ 1) (d0AssocSeq s))
          (jAtomBOf (fun _ ↦ 1) (d0AssocSeq s)) N (∏ i, z i) ∞).elim 0 id)
        (fun z ↦ stieltjesTransform1D σ (∏ i, z i)) atTop U ∧
      (∀ ε ∈ Ioo 0 (Real.pi / 2), ∀ c > 0, ∀ ℓ : ℕ,
        HasInvPowerAsymptotic (prodExtNontangentialFilter n ε c) (fun z ↦ ∏ i, z i)
          (d0AssocSeq s) ℓ (fun z ↦ stieltjesTransform1D σ (∏ i, z i))) ∧
      ((n = 1 ∨ n = 2) → SolvesD0FullMP s (fun z ↦ stieltjesTransform1D σ (∏ i, z i))) := by
  intro m l U
  obtain ⟨σ, hfin, hmom, huniq, hev, hodd, hj, _⟩ := stieltjes_determinate_of_not_summable hs hnot
  have hc : ContinuousOn (fun z : Fin n → ℂ ↦ ∏ i, z i) U := prod_continuous_on n U
  refine ⟨σ, hfin, hmom, huniq, hev.comp _ (fun _ h ↦ h) hc, hodd.comp _ (fun _ h ↦ h) hc,
    hj.comp _ (fun _ h ↦ h) hc, fun ε ⟨hε0, _⟩ c hc0 ℓ ↦
      hasInvPowerAsymptotic_stieltjesTransform1D_prodExtFilter hn hmom hε0 hc0 ℓ,
    fun hn2 ↦ (solvesD0FullMP_stieltjesTransform1D hn2 hmom).1⟩

/-- **Repaired indeterminate full `d_0` theorem (`20.th3.6`, `20pxprop3.2`)**: when
`IsPosDefStieltjesSeq (d0AssocSeq s)` and both `∑ posDefAtomM (d0AssocSeq s) (j + 1)` and
`∑ posDefAtomL (d0AssocSeq s) (j + 1)` converge:
1. `W_{2N, d_0}(z)` converges locally uniformly on `ℂ^n` to the entire matrix `W_∞^+(∏ i, z i)`;
2. every constant parameter `τ ∈ [0, ∞) ∪ {∞}` yields a finite Borel measure `ν_τ` realizing
   `d0AssocSeq s`, with `mobiusAct (W_∞^+(∏ i, z i)) τ = ↑(stieltjesTransform1D ν_τ (∏ i, z i))`,
   `prodExtNontangentialFilter` asymptotics for `n ≥ 1`, and `SolvesD0FullMP s` for `n = 1 ∨ n = 2`;
3. distinct parameters `τ₁ ≠ τ₂` give distinct measures `ν₁ ≠ ν₂`; and
4. both `d_0` Hamburger series at `(0, ..., 0)` converge. -/
theorem d0_full_indeterminate {n : ℕ} (hn : 1 ≤ n) {s : (Fin n → ℕ) → ℝ}
    (hs : IsPosDefStieltjesSeq (d0AssocSeq s))
    (hm_sum : Summable (fun j ↦ posDefAtomM (d0AssocSeq s) (j + 1)))
    (hl_sum : Summable (fun j ↦ posDefAtomL (d0AssocSeq s) (j + 1))) :
    let mConst := posDefAtomM (d0AssocSeq s)
    let lConst := posDefAtomL (d0AssocSeq s)
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    let U : Set (Fin n → ℂ) := {z | (∏ i, z i) ∈ TauCeti.extNonnegReals}
    (∀ r c : Fin 2, Differentiable ℂ (fun z : Fin n → ℂ ↦
      resolventMatrixInf mConst lConst (∏ i, z i) r c)) ∧
      (∀ r c : Fin 2, TendstoLocallyUniformlyOn
        (fun N (z : Fin n → ℂ) ↦ resolventMatrix m l (2 * N) (∏ i, z i) r c)
        (fun z ↦ resolventMatrixInf mConst lConst (∏ i, z i) r c) atTop Set.univ) ∧
      (∀ τ : OnePoint ℂ,
        (τ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ = ((c : ℂ) : OnePoint ℂ)) →
        ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ HasFullMoments1D ν (d0AssocSeq s) ∧
          (∀ z ∈ U, mobiusAct (resolventMatrixInf mConst lConst (∏ i, z i)) τ =
            ↑(stieltjesTransform1D ν (∏ i, z i))) ∧
          (∀ ε ∈ Ioo 0 (Real.pi / 2), ∀ c > 0, ∀ ℓ : ℕ,
            HasInvPowerAsymptotic (prodExtNontangentialFilter n ε c) (fun z ↦ ∏ i, z i)
              (d0AssocSeq s) ℓ (fun z ↦ stieltjesTransform1D ν (∏ i, z i))) ∧
          ((n = 1 ∨ n = 2) → SolvesD0FullMP s (fun z ↦ stieltjesTransform1D ν (∏ i, z i)))) ∧
      (∀ τ₁ τ₂ : OnePoint ℂ,
        (τ₁ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ₁ = ((c : ℂ) : OnePoint ℂ)) →
        (τ₂ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ₂ = ((c : ℂ) : OnePoint ℂ)) →
        τ₁ ≠ τ₂ → ∃ ν₁ ν₂ : Measure ℝ≥0, IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧
          HasFullMoments1D ν₁ (d0AssocSeq s) ∧ HasFullMoments1D ν₂ (d0AssocSeq s) ∧ ν₁ ≠ ν₂) ∧
      Summable (fun i ↦
        ‖Polynomial.aeval (∏ _ : Fin n, (0 : ℂ))
          (jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i)‖ ^ 2 /
          bTilde mConst lConst i) ∧
      Summable (fun i ↦
        ‖Polynomial.aeval (∏ _ : Fin n, (0 : ℂ))
          (jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) i)‖ ^ 2 /
          bTilde mConst lConst i) := by
  intro mConst lConst m l U
  obtain ⟨hdiff_W, hconv_W, hdist, _, hP_sum, hQ_sum⟩ :=
    stieltjes_indeterminate_of_summable hs hm_sum hl_sum
  have hprod_diff : Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ i, z i) := by fun_prop
  have hprod0 : (∏ _ : Fin n, (0 : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl
  refine ⟨fun r c ↦ (hdiff_W r c).comp hprod_diff,
    fun r c ↦ (hconv_W r c).comp _ (fun _ h ↦ h) (prod_continuous_on n Set.univ), ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨ν, hfin, hmom, hmob, _⟩ := stieltjes_indeterminate_param_realization hs hm_sum hl_sum hτ
    exact ⟨ν, hfin, hmom, fun z hz ↦ hmob _ hz,
      fun ε ⟨hε0, _⟩ c hc0 ℓ ↦
        hasInvPowerAsymptotic_stieltjesTransform1D_prodExtFilter hn hmom hε0 hc0 ℓ,
      fun hn2 ↦ (solvesD0FullMP_stieltjesTransform1D hn2 hmom).1⟩
  · intro τ₁ τ₂ hτ₁ hτ₂ hne
    obtain ⟨ν₁, ν₂, hfin₁, hfin₂, hmom₁, hmom₂, hν_ne, _⟩ := hdist τ₁ τ₂ hτ₁ hτ₂ hne
    exact ⟨ν₁, ν₂, hfin₁, hfin₂, hmom₁, hmom₂, hν_ne⟩
  · simpa [hprod0, norm_aeval_zero_eq_abs_eval] using hP_sum
  · simpa [hprod0, norm_aeval_zero_eq_abs_eval] using hQ_sum

/-- **Complete `d_0` Stieltjes indeterminacy equivalence (`\eqref{20.3.20}`)**: under
`IsPosDefStieltjesSeq (d0AssocSeq s)`, there exist two distinct finite Borel measures on `ℝ≥0`
realizing `d0AssocSeq s` iff both S-fraction atom series converge. -/
theorem d0_full_indeterminate_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsPosDefStieltjesSeq (d0AssocSeq s)) :
    (∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      HasFullMoments1D μ₁ (d0AssocSeq s) ∧ HasFullMoments1D μ₂ (d0AssocSeq s) ∧ μ₁ ≠ μ₂) ↔
      Summable (fun j ↦ posDefAtomM (d0AssocSeq s) (j + 1)) ∧
        Summable (fun j ↦ posDefAtomL (d0AssocSeq s) (j + 1)) :=
  stieltjes_1D_indeterminate_iff hs

/-- **Erratum clarification for `\eqref{20.3.eert_2}`**: summability of the first `d_0`
Hamburger series `∑ |P_i(0, ..., 0)|^2 / b̃_i` is equivalent to `∑ m_j < ∞` alone (without
requiring `∑ l_j < ∞`). -/
theorem d0_hamburger_P_summable_iff {n : ℕ} (hn : 1 ≤ n) {s : (Fin n → ℕ) → ℝ}
    (hs : IsPosDefStieltjesSeq (d0AssocSeq s)) :
    let mConst := posDefAtomM (d0AssocSeq s)
    let lConst := posDefAtomL (d0AssocSeq s)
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
  simpa [hprod0, norm_aeval_zero_eq_abs_eval] using summable_jPolyP_eval_zero_sq_div_bTilde_iff hml

end FullD0Problem

/-! ### Section 5: Non-Vacuity and Indeterminacy Witnesses -/

section NonVacuityWitness

/-- Explicit `n`-dimensional main-diagonal sequence whose `d_0`-associated 1D sequence is
`k ↦ 2 ^ (k ^ 2)`. -/
def diagTwoPowSqSeq (n : ℕ) (α : Fin n → ℕ) : ℝ :=
  if h : 0 < n ∧ ∀ j k : Fin n, α j = α k then
    (2 : ℝ) ^ (α ⟨0, h.1⟩ ^ 2) / (Nat.multinomial Finset.univ α : ℝ)
  else 0

theorem diagTwoPowSqSeq_def (n : ℕ) (α : Fin n → ℕ) :
    diagTwoPowSqSeq n α =
      if h : 0 < n ∧ ∀ j k : Fin n, α j = α k then
        (2 : ℝ) ^ (α ⟨0, h.1⟩ ^ 2) / (Nat.multinomial Finset.univ α : ℝ)
      else 0 := by rfl

@[simp, grind =]
theorem diagTwoPowSqSeq_apply (n : ℕ) (α : Fin n → ℕ) :
    diagTwoPowSqSeq n α =
      if h : 0 < n ∧ ∀ j k : Fin n, α j = α k then
        (2 : ℝ) ^ (α ⟨0, h.1⟩ ^ 2) / (Nat.multinomial Finset.univ α : ℝ)
      else 0 := by rfl

theorem isMainDiagonalSeq_diagTwoPowSqSeq (n : ℕ) : IsMainDiagonalSeq (diagTwoPowSqSeq n) :=
  isMainDiagonalSeq_iff.mpr fun _ j k hne ↦ dite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd (h j k) hne

@[simp]
theorem d0AssocSeq_diagTwoPowSqSeq {n : ℕ} (hn : 1 ≤ n) :
    d0AssocSeq (diagTwoPowSqSeq n) = fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2) := by
  ext k
  have hm_ne : (Nat.multinomial Finset.univ (fun _ : Fin n ↦ k) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos Finset.univ (fun _ : Fin n ↦ k)).ne'
  rw [d0AssocSeq_apply, diagTwoPowSqSeq_apply]
  split_ifs with h
  · exact mul_div_cancel₀ _ hm_ne
  · exact absurd ⟨by omega, fun _ _ ↦ rfl⟩ h

private lemma zpow_neg_quad_le_of_nat (δ : ℤ) (n : ℕ) :
    -((n : ℤ) ^ 2 + δ * (n : ℤ)) ≤ δ ^ 2 - (n : ℤ) := by
  have h1 : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · have h4 : 0 ≤ 4 * ((n : ℤ) ^ 2 + δ * (n : ℤ) + δ ^ 2 - (n : ℤ)) := by
      have hsq : 0 ≤ (2 * (n : ℤ) + δ - 1) ^ 2 := sq_nonneg _
      have hfac : 0 ≤ (3 * δ - 1) * (δ + 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      linarith
    linarith
  · linarith
  · have hdn : 0 ≤ δ * (n : ℤ) := mul_nonneg hpos.le (Int.natCast_nonneg n)
    linarith [sq_nonneg δ]

private def twoPowPt (δ m : ℤ) : ℝ≥0 := ⟨(2 : ℝ) ^ (2 * m + δ), by positivity⟩

private lemma coe_twoPowPt (δ m : ℤ) : (twoPowPt δ m : ℝ) = (2 : ℝ) ^ (2 * m + δ) := rfl

private def twoPowWeight (δ m : ℤ) : ℝ := (2 : ℝ) ^ (-(m ^ 2 + δ * m))

private def twoPowMeasure (δ : ℤ) : Measure ℝ≥0 :=
  Measure.sum fun m : ℤ ↦
    ENNReal.ofReal ((∑' r : ℤ, twoPowWeight δ r)⁻¹ * twoPowWeight δ m) •
      Measure.dirac (twoPowPt δ m)

private lemma discrete_two_pow_measure_moments (δ : ℤ) :
    0 < (∑' r : ℤ, twoPowWeight δ r) ∧
      HasFullMoments1D (twoPowMeasure δ) (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) := by
  set C : ℝ := ∑' r : ℤ, twoPowWeight δ r
  have hsum_nat : ∀ η : ℤ, Summable (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℤ) ^ 2 + η * (n : ℤ)))) := by
    intro η
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        ((2 : ℝ) ^ (η ^ 2)))
    calc (2 : ℝ) ^ (-((n : ℤ) ^ 2 + η * (n : ℤ)))
        ≤ (2 : ℝ) ^ (η ^ 2 - (n : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (zpow_neg_quad_le_of_nat η n)
      _ = (2 : ℝ) ^ (η ^ 2) * (1 / 2 : ℝ) ^ n := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num), _root_.zpow_neg, zpow_natCast, one_div,
            inv_pow]
  have hsum_w : Summable (twoPowWeight δ) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hsum_nat δ, (hsum_nat (-δ)).congr fun n ↦ ?_⟩
    dsimp only [twoPowWeight]; congr 1; ring
  have hw_nn : ∀ r : ℤ, 0 ≤ twoPowWeight δ r := fun _ ↦ by dsimp [twoPowWeight]; positivity
  have hC_pos : 0 < C := by
    have hle : twoPowWeight δ 0 ≤ C := hsum_w.le_tsum 0 fun _ _ ↦ hw_nn _
    have hw0 : twoPowWeight δ 0 = 1 := by simp [twoPowWeight]
    linarith
  refine ⟨hC_pos, hasFullMoments1D_iff.mpr fun k ↦ ?_⟩
  have hterm_eq : ∀ m : ℤ,
      C⁻¹ * twoPowWeight δ m * ((twoPowPt δ m : ℝ) ^ k) =
        (2 : ℝ) ^ (k ^ 2) * (C⁻¹ * twoPowWeight δ (m - (k : ℤ))) := fun m ↦ by
    have hxpow : ((twoPowPt δ m : ℝ) ^ k) = (2 : ℝ) ^ ((2 * m + δ) * (k : ℤ)) := by
      rw [coe_twoPowPt, ← zpow_natCast, ← _root_.zpow_mul]
    rw [hxpow]
    dsimp only [twoPowWeight]
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_left_comm,
      ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; push_cast; ring
  have hsum_shifted : Summable (fun m : ℤ ↦ C⁻¹ * twoPowWeight δ m * ((twoPowPt δ m : ℝ) ^ k)) := by
    simp_rw [hterm_eq]
    exact (((Equiv.subRight (k : ℤ)).summable_iff).mpr (hsum_w.mul_left C⁻¹)).mul_left _
  have hint_m : ∀ m : ℤ,
      Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ k)
        (ENNReal.ofReal (C⁻¹ * twoPowWeight δ m) • Measure.dirac (twoPowPt δ m)) :=
    fun m ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hnorm_sum : Summable (fun m : ℤ ↦
      ∫ t : ℝ≥0, ‖(t : ℝ) ^ k‖ ∂
        (ENNReal.ofReal (C⁻¹ * twoPowWeight δ m) • Measure.dirac (twoPowPt δ m))) := by
    refine hsum_shifted.congr fun m ↦ ?_
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hC_pos.le) (hw_nn m)), smul_eq_mul,
      Real.norm_of_nonneg (pow_nonneg (twoPowPt δ m).coe_nonneg k)]
  have hint : Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ k) (twoPowMeasure δ) :=
    integrable_sum_measure hint_m hnorm_sum
  refine ⟨hint, ?_⟩
  rw [twoPowMeasure, integral_sum_measure hint]
  have heach : ∀ m : ℤ,
      ∫ t : ℝ≥0, (t : ℝ) ^ k ∂
        (ENNReal.ofReal (C⁻¹ * twoPowWeight δ m) • Measure.dirac (twoPowPt δ m)) =
        (2 : ℝ) ^ (k ^ 2) * (C⁻¹ * twoPowWeight δ (m - (k : ℤ))) := fun m ↦ by
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hC_pos.le) (hw_nn m)), smul_eq_mul,
      hterm_eq]
  rw [tsum_congr heach, tsum_mul_left, tsum_mul_left]
  have htsum : (∑' m : ℤ, twoPowWeight δ (m - (k : ℤ))) = C :=
    (Equiv.subRight (k : ℤ)).tsum_eq (twoPowWeight δ)
  rw [htsum]
  change (2 : ℝ) ^ (k ^ 2) * (C⁻¹ * C) = (2 : ℝ) ^ (k ^ 2)
  rw [inv_mul_cancel₀ hC_pos.ne', mul_one]

/-- **Concrete indeterminate Stieltjes witness**: `s k = 2 ^ (k ^ 2)` admits two distinct
discrete moment measures `μ₁ ≠ μ₂` supported on `{2^(2m)}` and `{2^(2m+1)}`, and both S-fraction
atom series `∑ posDefAtomM s (j + 1)` and `∑ posDefAtomL s (j + 1)` converge. -/
theorem two_pow_sq_indeterminate :
    let s : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k ^ 2)
    (∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      HasFullMoments1D μ₁ s ∧ HasFullMoments1D μ₂ s ∧ μ₁ ≠ μ₂) ∧
      Summable (fun j ↦ posDefAtomM s (j + 1)) ∧
      Summable (fun j ↦ posDefAtomL s (j + 1)) := by
  intro s
  obtain ⟨hC0_pos, hmom0⟩ := discrete_two_pow_measure_moments 0
  obtain ⟨hC1_pos, hmom1⟩ := discrete_two_pow_measure_moments 1
  have hfin₁ := isFiniteMeasure_of_hasFullMoments1D hmom0
  have hfin₂ := isFiniteMeasure_of_hasFullMoments1D hmom1
  have hne : twoPowMeasure 0 ≠ twoPowMeasure 1 := by
    intro heq
    have hs1 : MeasurableSet ({(1 : ℝ≥0)} : Set ℝ≥0) := MeasurableSet.singleton _
    have h1_eq : twoPowMeasure 0 {(1 : ℝ≥0)} = twoPowMeasure 1 {(1 : ℝ≥0)} :=
      congrArg (fun μ ↦ μ {(1 : ℝ≥0)}) heq
    simp only [twoPowMeasure, Measure.sum_apply _ hs1] at h1_eq
    have hμ₂_zero : (∑' m : ℤ,
        (ENNReal.ofReal ((∑' r : ℤ, twoPowWeight 1 r)⁻¹ * twoPowWeight 1 m) •
          Measure.dirac (twoPowPt 1 m)) {(1 : ℝ≥0)}) = 0 := by
      refine tsum_eq_zero_iff.mpr fun m ↦ ?_
      have hne1 : twoPowPt 1 m ≠ 1 := by
        intro h
        have hr := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
        rw [coe_twoPowPt, NNReal.coe_one, ← zpow_zero (2 : ℝ)] at hr
        have hexp : 2 * m + 1 = 0 := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1)) hr
        omega
      rw [smul_apply, Measure.dirac_apply' _ hs1,
        Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hne1), smul_zero]
    have hμ₁_pos : 0 < ∑' m : ℤ,
        (ENNReal.ofReal ((∑' r : ℤ, twoPowWeight 0 r)⁻¹ * twoPowWeight 0 m) •
          Measure.dirac (twoPowPt 0 m)) {(1 : ℝ≥0)} := by
      refine lt_of_lt_of_le ?_ (le_tsum _ (0 : ℤ))
      have h0eq : twoPowPt 0 0 = 1 := NNReal.coe_inj.mp (by rw [coe_twoPowPt]; norm_num)
      rw [smul_apply, Measure.dirac_apply' _ hs1, h0eq,
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one,
        ENNReal.ofReal_pos]
      exact mul_pos (inv_pos.mpr hC0_pos) (by dsimp [twoPowWeight]; positivity)
    rw [hμ₂_zero] at h1_eq
    exact absurd h1_eq hμ₁_pos.ne'
  have hex : ∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      HasFullMoments1D μ₁ s ∧ HasFullMoments1D μ₂ s ∧ μ₁ ≠ μ₂ :=
    ⟨twoPowMeasure 0, twoPowMeasure 1, hfin₁, hfin₂, hmom0, hmom1, hne⟩
  exact ⟨hex, (stieltjes_1D_indeterminate_iff isPosDefStieltjesSeq_two_pow_sq).mp hex⟩

/-- **Main-diagonal non-vacuity witness**: for every `n ≥ 1`, `diagTwoPowSqSeq n` is a genuine
main-diagonal sequence whose associated `d_0` sequence satisfies `IsPosDefStieltjesSeq`, is
indeterminate, and satisfies both S-fraction atom summability hypotheses of `d0_full_indeterminate`.
-/
theorem diagTwoPowSqSeq_witness {n : ℕ} (hn : 1 ≤ n) :
    IsMainDiagonalSeq (diagTwoPowSqSeq n) ∧
      d0AssocSeq (diagTwoPowSqSeq n) = (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) ∧
      IsPosDefStieltjesSeq (d0AssocSeq (diagTwoPowSqSeq n)) ∧
      (∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
        HasFullMoments1D μ₁ (d0AssocSeq (diagTwoPowSqSeq n)) ∧
        HasFullMoments1D μ₂ (d0AssocSeq (diagTwoPowSqSeq n)) ∧ μ₁ ≠ μ₂) ∧
      Summable (fun j ↦ posDefAtomM (d0AssocSeq (diagTwoPowSqSeq n)) (j + 1)) ∧
      Summable (fun j ↦ posDefAtomL (d0AssocSeq (diagTwoPowSqSeq n)) (j + 1)) := by
  rw [d0AssocSeq_diagTwoPowSqSeq hn]
  exact ⟨isMainDiagonalSeq_diagTwoPowSqSeq n, rfl, isPosDefStieltjesSeq_two_pow_sq,
    two_pow_sq_indeterminate⟩

end NonVacuityWitness

end Papers.arxiv_2501_05853

end
end
