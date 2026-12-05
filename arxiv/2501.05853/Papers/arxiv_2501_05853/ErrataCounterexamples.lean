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
public import Papers.arxiv_2501_05853.OneDimStieltjesInverse
public import PaperLib.Probability.Moments.Hamburger

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for `arXiv:2501.05853v1`

This module formalizes compiling, genuine-carrier counterexamples on `Mathlib`, `TauCeti`, and
`PaperLib` for all seven confirmed mathematical errata groups in `arXiv:2501.05853v1`
(`Multdim_1.tex`) under standard Lean axioms inside
`namespace Papers.«arxiv-2501.05853»`:
1. Odd-index regularity (`erratum_def14_odd_regularity_counterexample`);
2. Schur-step denominator/entry/exponent discrepancies (`erratum_schurStepSeq_*`,
   `erratum_schurStep_remainder_exponent`);
3. `1 / τ = O(1)` necessity failure (`erratum_oddSFraction_invBigO_one_fails`);
4. Unconditional resolvent equality and `τ = o(1)` failure
   (`erratum_indeterminate_d0_continued_fraction_and_tau_littleO`);
5. Hamburger series convergence with Stieltjes uniqueness
   (`erratum_hamburger_series_vs_stieltjes_uniqueness`);
6. Shifted-diagonal scaling and even S-fraction typos
   (`erratum_shiftedDiag_scaling_matrix_missing_exponent`,
   `erratum_evenSFraction_shifted_concatenation_typo`);
7. Section 4 existence/uniqueness, function-space non-uniqueness, and `n ≥ 3` sector obstructions
   (`erratum_mainDiagonal_*`, `erratum_all_diags_*`,
   `erratum_multidimFullMP_function_nonuniqueness`, `erratum_prod_sector_hits_pos_real`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter Matrix MeasureTheory Metric Polynomial Set Topology
open scoped BigOperators ENNReal NNReal OnePoint

/-! ### Shared Private Helpers -/

private def geomHalfSeq : ℕ → ℝ := fun j ↦ if j = 0 then 0 else (2 : ℝ) ^ (-(j : ℤ))

private lemma geomHalfSeq_pos : ∀ j ≥ 1, 0 < geomHalfSeq j ∧ 0 < geomHalfSeq j := fun j hj ↦ by
  simp only [geomHalfSeq, show j ≠ 0 by omega, ↓reduceIte]; exact ⟨by positivity, by positivity⟩

private lemma geomHalfSeq_summable : Summable (fun j ↦ geomHalfSeq (j + 1)) := by
  have hpow : (fun j : ℕ ↦ geomHalfSeq (j + 1)) = fun j : ℕ ↦ (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ j := by
    ext j; simp only [geomHalfSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      _root_.zpow_neg, zpow_natCast, zpow_one, inv_pow, mul_comm]
  rw [hpow]; exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma geomHalf_atoms_summable :
    let s1D := inverseMomentSeq geomHalfSeq geomHalfSeq
    IsPosDefStieltjesSeq s1D ∧ Summable (fun k ↦ posDefAtomM s1D (k + 1)) ∧
      Summable (fun k ↦ posDefAtomL s1D (k + 1)) := by
  intro s1D
  have hs := isPosDefStieltjesSeq_inverseMomentSeq geomHalfSeq_pos
  have hm : (fun k ↦ posDefAtomM s1D (k + 1)) = fun k ↦ geomHalfSeq (k + 1) :=
    funext fun k ↦ (posDefAtom_inverseMomentSeq geomHalfSeq_pos (Nat.succ_pos k)).1
  have hl : (fun k ↦ posDefAtomL s1D (k + 1)) = fun k ↦ geomHalfSeq (k + 1) :=
    funext fun k ↦ (posDefAtom_inverseMomentSeq geomHalfSeq_pos (Nat.succ_pos k)).2
  exact ⟨hs, hm ▸ geomHalfSeq_summable, hl ▸ geomHalfSeq_summable⟩

private lemma isFiniteMeasure_of_hasFullMoments1D {σ : Measure ℝ≥0} {s : ℕ → ℝ}
    (hm : HasFullMoments1D σ s) : IsFiniteMeasure σ := by
  rw [hasFullMoments1D_iff] at hm
  exact (integrable_const_iff.mp (by simpa using (hm 0).1)).resolve_left one_ne_zero

private lemma geomHalf_resolvent_det_ne_zero (w : ℂ) :
    let s1D := inverseMomentSeq geomHalfSeq geomHalfSeq
    (resolventMatrixInf (posDefAtomM s1D) (posDefAtomL s1D) w).det ≠ 0 := by
  intro s1D; obtain ⟨hs, hm, hl⟩ := geomHalf_atoms_summable
  rw [det_resolventMatrixInf (fun j hj ↦ ⟨(posDefAtoms_pos hs j hj).1.le,
    (posDefAtoms_pos hs j hj).2.le⟩) hm hl w]
  exact one_ne_zero

/-! ### Group 1: Odd-Index Regularity Counterexample (`\label{def:3p.4.3}`) -/

/-- Counterexample for `\label{def:3p.4.3}`: for the Dirac moment sequence `s = (1, 0, 0, ...)`
of `δ₀` on `ℝ≥0` at `M = 1`, `IsNuIndex s 1` and `IsRegularOddUpTo s 1` hold, while
`IsMuIndex s 1`, `nuIndicesUpTo s 1 = muIndicesUpTo s 1`, and the nonvanishing of
`(hankelOrthoPoly s 1).eval 0` and `shiftedHankelDet s 1` all fail. -/
theorem erratum_def14_odd_regularity_counterexample :
    let s : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
    HasFullMoments1D (Measure.dirac (0 : ℝ≥0)) s ∧
      IsNuIndex s 1 ∧ ¬ IsMuIndex s 1 ∧ IsRegularOddUpTo s 1 ∧
      nuIndicesUpTo s 1 = {1} ∧ muIndicesUpTo s 1 = ∅ ∧
      nuIndicesUpTo s 1 ≠ muIndicesUpTo s 1 ∧
      ¬ (∀ n ∈ normalIndicesUpTo s 1, (hankelOrthoPoly s n).eval 0 ≠ 0) ∧
      ¬ (∀ n ∈ normalIndicesUpTo s 1, shiftedHankelDet s n ≠ 0) := by
  intro s
  have hmom : HasFullMoments1D (Measure.dirac (0 : ℝ≥0)) s := by
    rw [hasFullMoments1D_iff]; intro k; refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac' _ _ (Continuous.stronglyMeasurable (by fun_prop))]; cases k <;> simp [s]
  have hbase := erratum_def14_diracZero_counterexample
  have hnu_set : nuIndicesUpTo s 1 = {1} := by
    ext n; simp only [mem_nuIndicesUpTo_iff, isNuIndex_iff, Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, _, _⟩, _⟩ ↦ by omega, fun h ↦ by subst h; simp [s]⟩
  have hmu_set : muIndicesUpTo s 1 = ∅ := by
    ext n; simp only [mem_muIndicesUpTo_iff, isMuIndex_iff, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hn1, _, hsn⟩, _⟩; obtain rfl : n = 1 := by omega
    simp [s] at hsn
  refine ⟨hmom, by rw [isNuIndex_iff]; simp [s], by rw [isMuIndex_iff]; simp [s],
    by rw [isRegularOddUpTo_iff_forall]; exact hbase.2.1, hnu_set, hmu_set,
    by rw [hnu_set, hmu_set]; exact Finset.singleton_ne_empty 1, hbase.2.2.1, hbase.2.2.2⟩

/-! ### Group 2: Schur-Step Denominator, Entry, and Exponent Errata -/

/-- Denominator exponent erratum in `\eqref{14.int.th_4}`, `\eqref{20.3.7}`, and
`\eqref{20.4.6}`: for `s = (2, 1, 2, 1, ...)` (`n₁ = 1`), `schurStepSeq s 1 0 = 3 / 4` and
`schurStepSeq s 1 1 = -3 / 8`, whereas the paper's `s_{n₁-1}^{j+n₁+2}` denominator yields
`3 / 8` and `-3 / 16` (and the bottom-right matrix entry is `s 1 = 1 ≠ 2 = s 0`). -/
theorem erratum_schurStepSeq_denominator_mismatch :
    let s : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 2 else 1
    let paperFormula := fun j : ℕ ↦
      (-1 : ℝ) ^ (j + 1) / s 0 ^ (j + 1 + 2) *
        (lowerHessToeplitz (fun r ↦ s (0 + r)) (j + 1 + 1)).det
    hankelDet s 1 = 2 ∧ hankelDet s 1 ≠ 0 ∧
      schurStepSeq s 1 0 = 3 / 4 ∧ paperFormula 0 = 3 / 8 ∧
      schurStepSeq s 1 0 ≠ paperFormula 0 ∧
      schurStepSeq s 1 1 = -3 / 8 ∧ paperFormula 1 = -3 / 16 ∧
      schurStepSeq s 1 1 ≠ paperFormula 1 ∧
      lowerHessToeplitz (fun r ↦ s (0 + r)) 2 1 1 ≠ s 0 := by
  intro s paperFormula
  have hs0 : s (1 - 1) ≠ 0 := by norm_num [s]
  have hd2 : (lowerHessToeplitz (fun r ↦ s (0 + r)) 2).det = -3 := by
    rw [Matrix.det_fin_two]; norm_num [lowerHessToeplitz_apply, s]
  have hd3 : (lowerHessToeplitz (fun r ↦ s (0 + r)) 3).det = -3 := by
    rw [Matrix.det_fin_three]; norm_num [lowerHessToeplitz_apply, s]
  have htrue0 : schurStepSeq s 1 0 = 3 / 4 := by
    rw [schurStepSeq_eq_lowerHessToeplitz hs0 0, show 1 - 1 = 0 by rfl, show 0 + 1 + 1 = 2 by rfl,
      hd2]; norm_num [s]
  have htrue1 : schurStepSeq s 1 1 = -3 / 8 := by
    rw [schurStepSeq_eq_lowerHessToeplitz hs0 1, show 1 - 1 = 0 by rfl, show 1 + 1 + 1 = 3 by rfl,
      hd3]; norm_num [s]
  have hp0 : paperFormula 0 = 3 / 8 := by dsimp [paperFormula]; rw [hd2]; norm_num [s]
  have hp1 : paperFormula 1 = -3 / 16 := by dsimp [paperFormula]; rw [hd3]; norm_num [s]
  refine ⟨by norm_num [hankelDet_one, s], by norm_num [hankelDet_one, s], htrue0, hp0,
    by rw [htrue0, hp0]; norm_num, htrue1, hp1, by rw [htrue1, hp1]; norm_num,
    by norm_num [lowerHessToeplitz_apply, s]⟩

/-- Zero initial-moment erratum in `\eqref{20.3.7}` and `\eqref{20.4.6}`: when `n₁ = 2` and
`s₀ = 0`, the paper's `s₀^{...}` denominator vanishes, while `schurStepSeq` depends only on
`s_{n₁ - 1} = s₁ ≠ 0` and is well-defined (illustrated for `(0, 1, 1, ...)` and
`(0, 1, 0, 0, 1, ...)` where `schurStepSeq s0' 2 0 = 1 ≠ 0`). -/
theorem erratum_schurStepSeq_zero_initial_moment :
    let s0 : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    let s0' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 ∨ k = 4 then 1 else 0
    s0 0 = 0 ∧ hankelDet s0 1 = 0 ∧ hankelDet s0 2 = -1 ∧ schurStepSeq s0 2 0 = 0 ∧
      s0' 0 = 0 ∧ hankelDet s0' 1 = 0 ∧ hankelDet s0' 2 = -1 ∧ schurStepSeq s0' 2 0 = 1 := by
  intro s0 s0'
  have hd_s0 : (lowerHessToeplitz (fun r ↦ s0 (2 - 1 + r)) (0 + 2 + 1)).det = 0 := by
    rw [Matrix.det_fin_three]; norm_num [lowerHessToeplitz_apply, s0]
  have hd_s0' : (lowerHessToeplitz (fun r ↦ s0' (2 - 1 + r)) (0 + 2 + 1)).det = 1 := by
    rw [Matrix.det_fin_three]; norm_num [lowerHessToeplitz_apply, s0']
  refine ⟨rfl, by norm_num [hankelDet_one, s0],
    by rw [hankelDet_def, Matrix.det_fin_two]; norm_num [hankelMatrix_apply, s0],
    by rw [schurStepSeq_eq_lowerHessToeplitz (by norm_num [s0]) 0, hd_s0, mul_zero], rfl,
    by norm_num [hankelDet_one, s0'],
    by rw [hankelDet_def, Matrix.det_fin_two]; norm_num [hankelMatrix_apply, s0'],
    by rw [schurStepSeq_eq_lowerHessToeplitz (by norm_num [s0']) 0, hd_s0']; norm_num [s0']⟩

/-- Remainder exponent erratum in `\eqref{14.int.th_3}`: for `s = (2, 1, 2, 1, ...)` (`n₁ = 1`)
and `F = invPowerPartialSum s 2`, the Schur residual `f₁(z) = -s₀ / F(z) - a₀(z)` converges to
`0` along `nontangentialFilter (π / 4)` and does NOT match the paper's `z^j`-indexed expansion
`-∑_{j=0}^0 s_j^{(1)} / z^j = -3 / 4`. -/
theorem erratum_schurStep_remainder_exponent :
    let s : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 2 else 1
    let F : ℂ → ℂ := invPowerPartialSum s 2
    let f1 : ℂ → ℂ := fun z ↦ -(s 0 : ℂ) / F z - Polynomial.aeval z (hankelOrthoPoly s 1)
    let paperSum : ℂ → ℂ := fun z ↦ -((schurStepSeq s 1 0 : ℝ) : ℂ) / z ^ 0
    HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id s 2 F ∧
      HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id (schurStepSeq s 1) 0 f1 ∧
      Tendsto f1 (nontangentialFilter (Real.pi / 4)) (𝓝 0) ∧
      ¬ (fun z ↦ f1 z - paperSum z) =o[nontangentialFilter (Real.pi / 4)] (fun _ ↦ (1 : ℂ)) := by
  intro s F f1 paperSum; let ℱ := nontangentialFilter (Real.pi / 4)
  have hnb : ℱ.NeBot := nontangentialFilter_neBot (by positivity) (by linarith [Real.pi_pos])
  have hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop := tendsto_norm_nontangentialFilter (Real.pi / 4)
  have hF : HasInvPowerAsymptotic ℱ id s 2 F := by rw [hasInvPowerAsymptotic_iff]; simp [F]
  have hf1 : HasInvPowerAsymptotic ℱ id (schurStepSeq s 1) 0 f1 :=
    ((hasInvPowerAsymptotic_jStep_iff hw le_rfl (by omega)
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by norm_num [s])).mp hF).2
  have hf1_0 : Tendsto f1 ℱ (𝓝 0) :=
    (isLittleO_one_iff ℂ).mp (tendsto_zero_of_hasInvPowerAsymptotic hw hf1)
  refine ⟨hF, hf1, hf1_0, fun ho ↦ ?_⟩
  have hs0 : schurStepSeq s 1 0 = 3 / 4 := by
    have hd2 : (lowerHessToeplitz (fun r ↦ s (1 - 1 + r)) (0 + 1 + 1)).det = -3 := by
      rw [Matrix.det_fin_two]; norm_num [lowerHessToeplitz_apply, s]
    rw [schurStepSeq_eq_lowerHessToeplitz (by norm_num [s] : s (1 - 1) ≠ 0) 0, hd2]; norm_num [s]
  have hdiff : Tendsto (fun z ↦ f1 z - paperSum z) ℱ (𝓝 (3 / 4 : ℂ)) := by
    simpa only [paperSum, pow_zero, div_one, hs0, zero_sub, neg_neg,
      show (3 : ℂ) / 4 = -(-((3 / 4 : ℝ) : ℂ)) by norm_num] using
      hf1_0.sub (tendsto_const_nhds (x := (-((3 / 4 : ℝ) : ℂ))))
  have heq : (3 / 4 : ℂ) = 0 := tendsto_nhds_unique hdiff ((isLittleO_one_iff ℂ).mp ho)
  norm_num at heq

/-! ### Group 3: Failure of `1 / τ = O(1)` in `\eqref{20.3.9}` -/

/-- Counterexample for `\eqref{20.3.9}` in every dimension `n ≥ 1`: for `s α = 1` if `α = 0` else
`0` (`IsMainDiagonalSeq s`), `F z = -(∏ i, z i - √‖∏ i, z i‖)⁻¹` solves both
`SolvesD0TruncatedMP s 0 F` and `SolvesMultidimTruncatedMP s 0 F` and admits an odd S-fraction
representation with `HasInvLittleO`, yet no `τ` with `1 / τ = O(1)` realizes `F`. -/
theorem erratum_oddSFraction_invBigO_one_fails {n : ℕ} (hn : 1 ≤ n) :
    let s : (Fin n → ℕ) → ℝ := fun α ↦ if α = 0 then 1 else 0
    let F : (Fin n → ℂ) → ℂ := fun z ↦
      -(∏ i : Fin n, z i - ((Real.sqrt ‖∏ i : Fin n, z i‖ : ℝ) : ℂ))⁻¹
    let m := sFracAtomMOf (fun _ ↦ 1) (fun _ ↦ 0) (d0AssocSeq s)
    let l := sFracAtomLOf (fun _ ↦ 1) (fun _ ↦ 0) (d0AssocSeq s)
    IsMainDiagonalSeq s ∧ SolvesD0TruncatedMP s 0 F ∧ SolvesMultidimTruncatedMP s 0 F ∧
      (∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → OnePoint ℂ,
        HasInvLittleO (multidimNontangentialFilter n ε) (fun z ↦ ∏ i, z i) τ ∧
          ∀ᶠ z in multidimNontangentialFilter n ε,
            (F z : OnePoint ℂ) = oddSFraction m l 1 (∏ i, z i) (τ z)) ∧
      ∀ ε ∈ Ioo 0 (Real.pi / 2), ∀ τ : (Fin n → ℂ) → OnePoint ℂ,
        (∀ᶠ z in multidimNontangentialFilter n ε,
          (F z : OnePoint ℂ) = oddSFraction m l 1 (∏ i, z i) (τ z)) →
        ¬ ∃ σ : (Fin n → ℂ) → ℂ,
          (∀ᶠ z in multidimNontangentialFilter n ε,
            τ z = onePointInv (σ z : OnePoint ℂ)) ∧
          σ =O[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) := by
  intro s F m l
  have hs_diag : IsMainDiagonalSeq s := by
    rw [isMainDiagonalSeq_iff]; intro α j k hne
    simp [s, show α ≠ 0 from fun h ↦ hne (by simp [h])]
  have hd0 : d0AssocSeq s 0 = 1 := by
    rw [d0AssocSeq_apply, show (fun _ : Fin n ↦ (0 : ℕ)) = (0 : Fin n → ℕ) from rfl]
    simp [s, Nat.multinomial]
  have hm1 : m 1 = 1 := by
    dsimp only [m]
    rw [sFracAtomMOf_succ, sFracSeqBy_zero, sFracAtomM_def, sFracAtomMMatrix_def,
      hankelDet_one, hd0]; simp
  have hrep : ∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → OnePoint ℂ,
      HasInvLittleO (multidimNontangentialFilter n ε) (fun z ↦ ∏ i, z i) τ ∧
        ∀ᶠ z in multidimNontangentialFilter n ε,
          (F z : OnePoint ℂ) = oddSFraction m l 1 (∏ i, z i) (τ z) := by
    intro ε _; let ℱ := multidimNontangentialFilter n ε
    have hw := tendsto_norm_prod_multidimNontangentialFilter hn ε
    let σ : (Fin n → ℂ) → ℂ := fun z ↦ ((Real.sqrt ‖∏ i, z i‖ : ℝ) : ℂ)
    let τ : (Fin n → ℂ) → OnePoint ℂ := fun z ↦ onePointInv (σ z : OnePoint ℂ)
    have hσo : σ =o[ℱ] (fun z : Fin n → ℂ ↦ ∏ i, z i) := by
      refine isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [hw.eventually (eventually_gt_atTop (max 1 c⁻¹ ^ 2))] with z hz
      have hsq : c⁻¹ < Real.sqrt ‖∏ i, z i‖ := (Real.lt_sqrt (by positivity)).mpr
        (lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (le_max_right 1 c⁻¹) 2) hz)
      have hc_le : 1 ≤ c * Real.sqrt ‖∏ i, z i‖ := ((inv_lt_iff_one_lt_mul₀' hc).mp hsq).le
      calc ‖σ z‖ = 1 * Real.sqrt ‖∏ i, z i‖ := by simp [σ, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ (c * Real.sqrt ‖∏ i, z i‖) * Real.sqrt ‖∏ i, z i‖ :=
            mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _)
        _ = c * ‖∏ i, z i‖ := by rw [mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    refine ⟨τ, hasInvLittleO_iff.mpr ⟨σ, Eventually.of_forall fun _ ↦ rfl, hσo⟩, ?_⟩
    filter_upwards [hw.eventually (eventually_gt_atTop (2 : ℝ))] with z hz2
    have hne : -(∏ i, z i) + σ z ≠ 0 := fun h0 ↦ by
      have h1 : ‖∏ i, z i‖ = Real.sqrt ‖∏ i, z i‖ := by
        simpa [σ, abs_of_nonneg (Real.sqrt_nonneg _)] using
          congrArg norm (show (∏ i, z i) = σ z by linear_combination -h0)
      have hlt : Real.sqrt ‖∏ i, z i‖ < ‖∏ i, z i‖ :=
        (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
      linarith
    have hF_eq : F z = (-(∏ i, z i) + σ z)⁻¹ := by
      dsimp only [F, σ]
      rw [show -(∏ i, z i) + (Real.sqrt ‖∏ i, z i‖ : ℂ) =
        -(∏ i, z i - (Real.sqrt ‖∏ i, z i‖ : ℂ)) by ring, neg_inv]
    rw [oddSFraction_one, hm1, Polynomial.aeval_one, mul_one,
      show onePointInv (τ z) = (σ z : OnePoint ℂ) from onePointInv_onePointInv _,
      onePointAdd_coe, onePointInv_coe_of_ne_zero hne, hF_eq]
  have hsolD0 : SolvesD0TruncatedMP s 0 F := by
    rw [solvesD0TruncatedMP_iff]; intro ε hε; obtain ⟨τ, hτo, hev⟩ := hrep ε hε
    have hw := tendsto_norm_prod_multidimNontangentialFilter hn ε
    rw [hasInvPowerAsymptotic_oddSFraction_one_iff hw le_rfl
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by rw [Nat.sub_self, hd0]; exact one_ne_zero)]
    exact ⟨τ, hτo, by filter_upwards [hev] with z hfz; simpa [m, oddSFraction_one] using hfz⟩
  have hsolMD : SolvesMultidimTruncatedMP s 0 F := by
    have h := hsolD0.solvesMultidimTruncatedMP hn hs_diag; rwa [mul_zero] at h
  refine ⟨hs_diag, hsolD0, hsolMD, hrep, fun ε ⟨hε0, hεpi⟩ τ hev ⟨σ, hτ, hO⟩ ↦ ?_⟩
  let ℱ := multidimNontangentialFilter n ε
  have : ℱ.NeBot := multidimNontangentialFilter_neBot hε0 hεpi
  have hw := tendsto_norm_prod_multidimNontangentialFilter hn ε; obtain ⟨C, hC⟩ := hO.bound
  have hbd : ∀ᶠ z in ℱ, Real.sqrt ‖∏ i, z i‖ ≤ C := by
    filter_upwards [hev, hτ, hC, hw.eventually (eventually_gt_atTop (2 : ℝ))] with z hfz hτz hCz _
    rw [oddSFraction_one, hm1, Polynomial.aeval_one, mul_one, hτz,
      onePointInv_onePointInv, onePointAdd_coe] at hfz
    by_cases hd0_z : -(∏ i, z i) + σ z = 0
    · rw [hd0_z, onePointInv_zero] at hfz; exact absurd hfz (OnePoint.coe_ne_infty _)
    · rw [onePointInv_coe_of_ne_zero hd0_z, OnePoint.coe_eq_coe] at hfz
      have hinv := congrArg Inv.inv hfz; dsimp only [F] at hinv
      rw [inv_neg, inv_inv, inv_inv] at hinv
      have hσ_eq : σ z = ((Real.sqrt ‖∏ i, z i‖ : ℝ) : ℂ) :=
        add_left_cancel (show -(∏ i, z i) + σ z = -(∏ i, z i) + ((Real.sqrt ‖∏ i, z i‖ : ℝ) : ℂ)
          from by rw [← hinv]; ring)
      simpa [hσ_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hCz
  obtain ⟨z, hle, hgt⟩ :=
    (hbd.and (hw.eventually (eventually_gt_atTop ((max C 0 + 1) ^ 2)))).exists
  linarith [le_max_left C 0, (Real.lt_sqrt (by positivity)).mpr hgt]

/-! ### Group 4: Indeterminate `d₀` Resolvent Non-Uniqueness & `τ = o(1)` Failure -/

private lemma prod_fin2_extSector_of_mem {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2)
    {z : Fin 2 → ℂ} (hz : z ∈ multidimNontangentialSector 2 ε) :
    let c : ℝ := Real.sin (2 * ε)
    0 < c ∧ c ≤ 1 ∧ (∏ i, z i) ≠ 0 ∧ (∏ i, z i) ∈ TauCeti.extNonnegReals ∧
      ((∏ i, z i).re < 0 ∨ c * ‖∏ i, z i‖ ≤ |(∏ i, z i).im|) := by
  intro c
  have hc_pos : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [mem_multidimNontangentialSector_iff] at hz
  have hprod_ne : (∏ i : Fin 2, z i) ≠ 0 := by
    rw [Fin.prod_univ_two]
    exact mul_ne_zero (ne_zero_of_mem_nontangentialSector hε0 (hz 0))
      (ne_zero_of_mem_nontangentialSector hε0 (hz 1))
  have h0m := mem_nontangentialSector_iff.mp (hz 0)
  have h1m := mem_nontangentialSector_iff.mp (hz 1)
  set θ : ℝ := (z 0).arg + (z 1).arg
  have hre : (∏ i : Fin 2, z i).re = ‖∏ i : Fin 2, z i‖ * Real.cos θ := by
    rw [Fin.prod_univ_two, Complex.mul_re, ← Complex.norm_mul_cos_arg (z 0),
      ← Complex.norm_mul_cos_arg (z 1), ← Complex.norm_mul_sin_arg (z 0),
      ← Complex.norm_mul_sin_arg (z 1), norm_mul, Real.cos_add]; ring
  have him : (∏ i : Fin 2, z i).im = ‖∏ i : Fin 2, z i‖ * Real.sin θ := by
    rw [Fin.prod_univ_two, Complex.mul_im, ← Complex.norm_mul_cos_arg (z 0),
      ← Complex.norm_mul_cos_arg (z 1), ← Complex.norm_mul_sin_arg (z 0),
      ← Complex.norm_mul_sin_arg (z 1), norm_mul, Real.sin_add]; ring
  have hnorm_pos : 0 < ‖∏ i : Fin 2, z i‖ := norm_pos_iff.mpr hprod_ne
  have hsec : (∏ i, z i).re < 0 ∨ c * ‖∏ i, z i‖ ≤ |(∏ i, z i).im| := by
    rcases lt_or_ge (Real.pi / 2) θ with hgt | hle
    · rcases lt_or_ge θ (3 * Real.pi / 2) with hlt | hge
      · exact Or.inl <| by
          rw [hre]; exact mul_neg_of_pos_of_neg hnorm_pos
            (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith))
      · have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (x := 2 * ε) (y := 2 * Real.pi - θ)
          (by linarith) (by linarith [h0m.2, h1m.2]) (by linarith)
        rw [Real.sin_two_pi_sub] at hsin_le
        refine Or.inr ?_; rw [him, abs_mul, abs_of_pos hnorm_pos, mul_comm]
        exact mul_le_mul_of_nonneg_left (hsin_le.trans (neg_le_abs _)) hnorm_pos.le
    · have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (x := 2 * ε) (y := θ)
        (by linarith) hle (by linarith [h0m.1, h1m.1])
      refine Or.inr ?_; rw [him, abs_mul, abs_of_pos hnorm_pos, mul_comm]
      exact mul_le_mul_of_nonneg_left (hsin_le.trans (le_abs_self _)) hnorm_pos.le
  refine ⟨hc_pos, Real.sin_le_one _, hprod_ne, ?_, hsec⟩
  rcases hsec with hre_lt | him_le
  · exact TauCeti.mem_extNonnegReals_iff.mpr (Or.inl hre_lt)
  · exact TauCeti.mem_extNonnegReals_of_im_ne_zero
      (abs_pos.mp (lt_of_lt_of_le (mul_pos hc_pos hnorm_pos) him_le))

private lemma norm_one_sub_div_ge_sector {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {u : ℂ}
    (hu0 : u ≠ 0) (hu : u.re < 0 ∨ c * ‖u‖ ≤ |u.im|) {r : ℝ} (hr : 0 ≤ r) :
    c / 2 ≤ ‖1 - (r : ℂ) / u‖ ∧ c * ‖(r : ℂ) / u‖ ≤ ‖1 - (r : ℂ) / u‖ := by
  set v : ℂ := (r : ℂ) / u; have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hre : v.re = r * u.re / ‖u‖ ^ 2 := by
    rw [div_re, ofReal_re, ofReal_im, Complex.normSq_eq_norm_sq]; ring
  have him : v.im = -r * u.im / ‖u‖ ^ 2 := by
    rw [div_im, ofReal_re, ofReal_im, Complex.normSq_eq_norm_sq]; ring
  have hvre_neg : u.re < 0 → v.re ≤ 0 := fun h ↦ by
    rw [hre]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg ‖u‖)
  have h1v_ge : c * ‖v‖ ≤ ‖1 - v‖ := by
    rcases hu with hre_u | him_u
    · have hvre := hvre_neg hre_u
      have hsq : ‖v‖ ^ 2 ≤ ‖1 - v‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, one_re, sub_im, one_im, zero_sub]; nlinarith
      exact (mul_le_of_le_one_left (norm_nonneg v) hc1).trans (le_of_sq_le_sq hsq (norm_nonneg _))
    · have him_abs : |v.im| = r * |u.im| / ‖u‖ ^ 2 := by
        rw [him, abs_div, abs_of_nonneg (sq_nonneg ‖u‖), abs_mul, abs_neg, abs_of_nonneg hr]
      have hcle : c * ‖v‖ ≤ |v.im| := calc
        c * ‖v‖ = r * (c * ‖u‖) / ‖u‖ ^ 2 := by
            simp [v, abs_of_nonneg hr]; field_simp [hnorm_u.ne']
        _ ≤ r * |u.im| / ‖u‖ ^ 2 := by gcongr
        _ = |v.im| := him_abs.symm
      exact hcle.trans (by simpa using Complex.abs_im_le_norm (1 - v))
  refine ⟨?_, h1v_ge⟩
  rcases hu with hre_u | _
  · have hvre := hvre_neg hre_u
    have h1 : 1 ≤ |(1 - v).re| := by
      simp only [sub_re, one_re]; rw [abs_of_nonneg (by linarith)]; linarith
    exact (by linarith : c / 2 ≤ 1).trans (h1.trans (Complex.abs_re_le_norm (1 - v)))
  · rcases le_or_gt (1 / 2) ‖v‖ with hge | _
    · exact (by linarith [mul_le_mul_of_nonneg_left hge hc0.le] : c / 2 ≤ c * ‖v‖).trans h1v_ge
    · have htri : 1 - ‖v‖ ≤ ‖1 - v‖ := by simpa [norm_one] using norm_sub_norm_le (1 : ℂ) v
      linarith

private lemma solvesD0FullMP_lift_fin2 {σ : Measure ℝ≥0} {s1D : ℕ → ℝ}
    (hmom : HasFullMoments1D σ s1D) {s : (Fin 2 → ℕ) → ℝ} (hs : d0AssocSeq s = s1D) :
    SolvesD0FullMP s (fun z ↦ stieltjesTransform1D σ (∏ i, z i)) := by
  have hfin : IsFiniteMeasure σ := isFiniteMeasure_of_hasFullMoments1D hmom
  rw [hasFullMoments1D_iff] at hmom; rw [solvesD0FullMP_iff]; intro ℓ
  rw [solvesD0TruncatedMP_iff]; intro ε ⟨hε0, hεpi⟩; rw [hs, hasInvPowerAsymptotic_iff]
  let ℱ := multidimNontangentialFilter 2 ε; let w : (Fin 2 → ℂ) → ℂ := fun z ↦ ∏ i, z i
  let c : ℝ := Real.sin (2 * ε)
  have hc_pos : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc_le : c ≤ 1 := Real.sin_le_one _
  have hw_norm := tendsto_norm_prod_multidimNontangentialFilter (by decide : 1 ≤ 2) ε
  let R : (Fin 2 → ℂ) → ℝ≥0 → ℂ := fun z t ↦
    -((t : ℝ) : ℂ) ^ ℓ * ((((t : ℝ) : ℂ) / w z) / (1 - ((t : ℝ) : ℂ) / w z))
  have hbd : ∀ z ∈ multidimNontangentialSector 2 ε, ∀ t : ℝ≥0,
      c / 2 ≤ ‖1 - ((t : ℝ) : ℂ) / w z‖ ∧
        c * ‖((t : ℝ) : ℂ) / w z‖ ≤ ‖1 - ((t : ℝ) : ℂ) / w z‖ := fun z hz t ↦
    norm_one_sub_div_ge_sector hc_pos hc_le (prod_fin2_extSector_of_mem hε0 hεpi hz).2.2.1
      (prod_fin2_extSector_of_mem hε0 hεpi hz).2.2.2.2 t.coe_nonneg
  have hint_tend : Tendsto (fun z : Fin 2 → ℂ ↦ ∫ t : ℝ≥0, R z t ∂σ) ℱ (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _ : ℝ≥0, (0 : ℂ) ∂σ by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ≥0 ↦ (t : ℝ) ^ ℓ * c⁻¹) ?_ ?_ ((hmom ℓ).1.mul_const _) ?_
    · filter_upwards [eventually_mem_multidimNontangentialSector 2 ε] with z hz
      refine (Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
        fun t h0 ↦ ?_)).aestronglyMeasurable
      have h1 := (hbd z hz t).1; rw [h0, norm_zero] at h1; linarith
    · filter_upwards [eventually_mem_multidimNontangentialSector 2 ε] with z hz
      refine Eventually.of_forall fun t ↦ ?_; obtain ⟨h1, h2⟩ := hbd z hz t
      have hdiv_le : ‖(((t : ℝ) : ℂ) / w z) / (1 - ((t : ℝ) : ℂ) / w z)‖ ≤ c⁻¹ := by
        rw [norm_div, div_le_iff₀ (by linarith), le_inv_mul_iff₀ hc_pos]; exact h2
      dsimp only [R]; rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg t.coe_nonneg]
      exact mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg t.coe_nonneg ℓ)
    · refine Eventually.of_forall fun t ↦ ?_
      have hw0 : Tendsto (fun z : Fin 2 → ℂ ↦ ((t : ℝ) : ℂ) / w z) ℱ (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero,
          show (fun z : Fin 2 → ℂ ↦ ‖((t : ℝ) : ℂ) / w z‖) = fun z ↦ (t : ℝ) * ‖w z‖⁻¹ by
            ext z; simp [div_eq_mul_inv, abs_of_nonneg t.coe_nonneg]]
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_inv_atTop_zero.comp hw_norm).const_mul (t : ℝ)
      simpa [R] using (hw0.div (by simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hw0)
        one_ne_zero).const_mul (-((t : ℝ) : ℂ) ^ ℓ)
  refine ((isBigO_refl (fun z : Fin 2 → ℂ ↦ 1 / w z ^ (ℓ + 1)) ℱ).mul_isLittleO
    ((isLittleO_one_iff ℂ).mpr hint_tend)).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [eventually_mem_multidimNontangentialSector 2 ε] with z hz
  obtain ⟨_, _, hw0, hw_ext, _⟩ := prod_fin2_extSector_of_mem hε0 hεpi hz
  have hint_ker : Integrable (fun t : ℝ≥0 ↦ (((t : ℝ) : ℂ) - w z)⁻¹) σ :=
    TauCeti.integrable_sub_inv_of_mem_extNonnegReals (TauCeti.integrable_stieltjesWeight σ) hw_ext
  have hint_poly : ∀ j ∈ Finset.range (ℓ + 1),
      Integrable (fun t : ℝ≥0 ↦ -((((t : ℝ) ^ j : ℝ) : ℂ) / w z ^ (j + 1))) σ :=
    fun j _ ↦ (((hmom j).1.ofReal).div_const _).neg
  have hsum_eq : invPowerPartialSum s1D ℓ (w z) =
      ∫ t : ℝ≥0, (∑ j ∈ Finset.range (ℓ + 1), -((((t : ℝ) ^ j : ℝ) : ℂ) / w z ^ (j + 1))) ∂σ := by
    rw [integral_finsetSum _ hint_poly, invPowerPartialSum_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_neg, integral_div, integral_complex_ofReal, (hmom j).2]
  rw [stieltjesTransform1D_apply, hsum_eq,
    ← integral_sub hint_ker (integrable_finsetSum _ hint_poly), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
  set v : ℂ := ((t : ℝ) : ℂ) / w z
  have h1v_ne : 1 - v ≠ 0 := fun h0 ↦ by
    have h1 := (hbd z hz t).1; dsimp only [v] at h0; rw [h0, norm_zero] at h1; linarith
  have hgeom : (1 - v)⁻¹ - ∑ j ∈ Finset.range (ℓ + 1), v ^ j = v ^ (ℓ + 1) / (1 - v) := by
    rw [eq_div_iff h1v_ne, sub_mul, inv_mul_cancel₀ h1v_ne, geom_sum_mul_neg v (ℓ + 1)]; ring
  have hker_eq : (((t : ℝ) : ℂ) - w z)⁻¹ = -(1 / w z) * (1 - v)⁻¹ := by
    rw [show ((t : ℝ) : ℂ) - w z = -w z * (1 - v) by
      dsimp only [v]; rw [mul_sub, mul_one, neg_mul, mul_div_cancel₀ _ hw0]; ring, mul_inv]
    field_simp [hw0]
  have hsum_v : (∑ j ∈ Finset.range (ℓ + 1), -((((t : ℝ) ^ j : ℝ) : ℂ) / w z ^ (j + 1))) =
      -(1 / w z) * ∑ j ∈ Finset.range (ℓ + 1), v ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [v]; rw [ofReal_pow, div_pow, pow_succ]; ring
  symm; rw [hker_eq, hsum_v, ← mul_sub, hgeom]
  dsimp only [R, v]; rw [div_pow, pow_succ, pow_succ]; field_simp [hw0, h1v_ne]

/-- Counterexample for unconditional `\eqref{20.3.19}` / `\eqref{20.4.289}` and
`\eqref{20.3.19x_1}` / `\eqref{20.4.19x_1}` (`τ = o(1)`): for the indeterminate geometric atom
sequence `m_j = l_j = 2^{-j}` lifted to `n = 2`, two distinct Borel measures `μ₀ ≠ μ₁` yield
distinct full `d₀`-solutions `F₀, F₁` (`F₀ ![I, I] ≠ F₁ ![I, I]`), and `F₁` cannot be realized via
`W_∞` with any `τ = o(1)` boundary parameter. -/
theorem erratum_indeterminate_d0_continued_fraction_and_tau_littleO :
    let mConst : ℕ → ℝ := fun j ↦ if j = 0 then 0 else (2 : ℝ) ^ (-(j : ℤ))
    let lConst : ℕ → ℝ := mConst
    let s1D := inverseMomentSeq mConst lConst
    let s : (Fin 2 → ℕ) → ℝ := fun α ↦
      if α 0 = α 1 then s1D (α 0) / (Nat.multinomial Finset.univ α : ℝ) else 0
    IsMainDiagonalSeq s ∧ d0AssocSeq s = s1D ∧
      ∃ μ₀ μ₁ : Measure ℝ≥0, IsFiniteMeasure μ₀ ∧ IsFiniteMeasure μ₁ ∧ μ₀ ≠ μ₁ ∧
        HasFullMoments1D μ₀ s1D ∧ HasFullMoments1D μ₁ s1D ∧
        let F₀ : (Fin 2 → ℂ) → ℂ := fun z ↦ stieltjesTransform1D μ₀ (∏ i, z i)
        let F₁ : (Fin 2 → ℂ) → ℂ := fun z ↦ stieltjesTransform1D μ₁ (∏ i, z i)
        SolvesD0FullMP s F₀ ∧ SolvesD0FullMP s F₁ ∧ F₀ ![I, I] ≠ F₁ ![I, I] ∧
          ¬ ∃ τ : (Fin 2 → ℂ) → OnePoint ℂ,
            (∃ σ : (Fin 2 → ℂ) → ℂ,
              (∀ᶠ z in multidimNontangentialFilter 2 (Real.pi / 4),
                τ z = (σ z : OnePoint ℂ)) ∧
              σ =o[multidimNontangentialFilter 2 (Real.pi / 4)] (fun _ ↦ (1 : ℂ))) ∧
            (∀ᶠ z in multidimNontangentialFilter 2 (Real.pi / 4),
              (F₁ z : OnePoint ℂ) =
                mobiusAct (resolventMatrixInf (posDefAtomM s1D) (posDefAtomL s1D) (∏ i, z i))
                  (τ z)) := by
  intro mConst lConst s1D s
  obtain ⟨hs1D, hm_atom_sum, hl_atom_sum⟩ := geomHalf_atoms_summable
  have hs_diag : IsMainDiagonalSeq s := by
    rw [isMainDiagonalSeq_iff]; intro α j k hne
    have h01 : α 0 ≠ α 1 := by
      fin_cases j <;> fin_cases k <;> dsimp at hne <;>
        first | exact absurd rfl hne | exact hne | exact fun h ↦ hne h.symm
    simp [s, h01]
  have hd0 : d0AssocSeq s = s1D := by
    ext j; simp only [d0AssocSeq_apply, s, ↓reduceIte]
    field_simp [(Nat.cast_pos.mpr (Nat.multinomial_pos _ _)).ne']
  obtain ⟨_, _, hdistinct, _, _, _⟩ :=
    stieltjes_indeterminate_of_summable hs1D hm_atom_sum hl_atom_sum
  obtain ⟨μ₀, μ₁, hfin₀, hfin₁, hmom₀, hmom₁, hne, hmob, _, _⟩ :=
    hdistinct ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
      (Or.inr ⟨0, le_rfl, rfl⟩) (Or.inr ⟨1, zero_le_one, rfl⟩) (by simp)
  refine ⟨hs_diag, hd0, μ₀, μ₁, hfin₀, hfin₁, hne, hmom₀, hmom₁,
    solvesD0FullMP_lift_fin2 hmom₀ hd0, solvesD0FullMP_lift_fin2 hmom₁ hd0, ?_, ?_⟩
  · have hneg1 : (-1 : ℂ) ∈ TauCeti.extNonnegReals := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg]
      exact TauCeti.ofReal_mem_extNonnegReals_of_neg (by norm_num)
    intro hFeq
    have heq_coe : (stieltjesTransform1D μ₀ (-1) : OnePoint ℂ) =
        (stieltjesTransform1D μ₁ (-1) : OnePoint ℂ) := by
      rw [OnePoint.coe_eq_coe]
      simpa [show (∏ i : Fin 2, (![I, I] : Fin 2 → ℂ) i) = -1 by
        rw [Fin.prod_univ_two]; simp [Complex.I_mul_I]] using hFeq
    rw [← (hmob (-1) hneg1).1, ← (hmob (-1) hneg1).2] at heq_coe
    have h01 := (mobiusAct_bijective (geomHalf_resolvent_det_ne_zero (-1))).1 heq_coe; simp at h01
  · rintro ⟨τ, ⟨σ, hτσ, hσo⟩, hF1_eq⟩; let ℱ := multidimNontangentialFilter 2 (Real.pi / 4)
    have hnb : ℱ.NeBot :=
      multidimNontangentialFilter_neBot (by positivity) (by linarith [Real.pi_pos])
    have hσ_one : ∀ᶠ z in ℱ, σ z = 1 := by
      filter_upwards [eventually_mem_multidimNontangentialSector 2 (Real.pi / 4),
        hτσ, hF1_eq] with z hz hτz hFz
      obtain ⟨_, _, _, hw_ext, _⟩ :=
        prod_fin2_extSector_of_mem (by positivity) (by linarith [Real.pi_pos]) hz
      have hτ_one := (mobiusAct_bijective (geomHalf_resolvent_det_ne_zero (∏ i, z i))).1
        (hFz.symm.trans (hmob (∏ i, z i) hw_ext).2.symm)
      rw [hτz, OnePoint.coe_eq_coe] at hτ_one; exact hτ_one
    exact one_ne_zero <| tendsto_nhds_unique
      (tendsto_const_nhds.congr' (hσ_one.mono fun _ h ↦ h.symm)) ((isLittleO_one_iff ℂ).mp hσo)

/-! ### Group 5: Hamburger Series Convergence vs. 1D Stieltjes Uniqueness -/

/-- Counterexample for `20pxprop3.2(2)` / `\eqref{20.3.eert_2}` and `20pxprop4.2(2)`: for the
positive-definite Stieltjes sequence with `m_j = j^{-4}` and `l_j = 1`, both Hamburger series
`∑ |P_i(0)|^2 / b̃_i` and `∑ |Q_i(0)|^2 / b̃_i` converge, yet `∑ l_j` diverges, so the
representing finite Borel measure on `ℝ≥0` is unique. -/
theorem erratum_hamburger_series_vs_stieltjes_uniqueness :
    let mConst : ℕ → ℝ := fun j ↦ if j = 0 then 0 else (j : ℝ) ^ (-4 : ℤ)
    let lConst : ℕ → ℝ := fun j ↦ if j = 0 then 0 else 1
    let s1D := inverseMomentSeq mConst lConst
    IsPosDefStieltjesSeq s1D ∧
      (∀ j : ℕ, posDefAtomM s1D (j + 1) = ((j + 1 : ℝ) ^ (-4 : ℤ)) ∧
        posDefAtomL s1D (j + 1) = 1) ∧
      Summable (fun i ↦
        |(jPolyP (contractedJA (posDefAtomM s1D) (posDefAtomL s1D))
          (contractedJB (posDefAtomM s1D) (posDefAtomL s1D)) i).eval 0| ^ 2 /
          bTilde (posDefAtomM s1D) (posDefAtomL s1D) i) ∧
      Summable (fun i ↦
        |(jPolyQ (contractedJA (posDefAtomM s1D) (posDefAtomL s1D))
          (contractedJB (posDefAtomM s1D) (posDefAtomL s1D)) i).eval 0| ^ 2 /
          bTilde (posDefAtomM s1D) (posDefAtomL s1D) i) ∧
      ¬ Summable (fun j ↦ posDefAtomL s1D (j + 1)) ∧
      ∃ σ : Measure ℝ≥0, IsFiniteMeasure σ ∧ HasFullMoments1D σ s1D ∧
        ∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → HasFullMoments1D μ s1D → μ = σ := by
  intro mConst lConst s1D
  have hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j := fun j hj ↦ by
    simp only [mConst, lConst, show j ≠ 0 by omega, ↓reduceIte]
    exact ⟨by positivity, zero_lt_one⟩
  have hs1D := isPosDefStieltjesSeq_inverseMomentSeq hpos
  have hatom : ∀ j : ℕ, posDefAtomM s1D (j + 1) = ((j + 1 : ℝ) ^ (-4 : ℤ)) ∧
      posDefAtomL s1D (j + 1) = 1 := fun j ↦ by
    simpa only [s1D, mConst, lConst, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_succ] using
      posDefAtom_inverseMomentSeq hpos (Nat.succ_pos j)
  have hml : ∀ j ≥ 1, posDefAtomM s1D j ≠ 0 ∧ posDefAtomL s1D j ≠ 0 := fun j hj ↦
    ⟨(posDefAtoms_pos hs1D j hj).1.ne', (posDefAtoms_pos hs1D j hj).2.ne'⟩
  have hp_pow : ∀ p : ℕ, 1 < p → Summable (fun i : ℕ ↦ 1 / ((i + 1 : ℝ) ^ p)) := fun p hp ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)
  have hz4 : ∀ i : ℕ, ((i + 1 : ℝ) ^ (-4 : ℤ)) = 1 / ((i : ℝ) + 1) ^ 4 := fun i ↦ by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  have hP_sum : Summable (fun i ↦
      |(jPolyP (contractedJA (posDefAtomM s1D) (posDefAtomL s1D))
        (contractedJB (posDefAtomM s1D) (posDefAtomL s1D)) i).eval 0| ^ 2 /
        bTilde (posDefAtomM s1D) (posDefAtomL s1D) i) := by
    simp_rw [jPolyP_eval_zero_abs_sq_div_bTilde hml, fun i ↦ (hatom i).1, hz4]
    exact hp_pow 4 (by decide)
  have hQ_sum : Summable (fun i ↦
      |(jPolyQ (contractedJA (posDefAtomM s1D) (posDefAtomL s1D))
        (contractedJB (posDefAtomM s1D) (posDefAtomL s1D)) i).eval 0| ^ 2 /
        bTilde (posDefAtomM s1D) (posDefAtomL s1D) i) := by
    simp_rw [jPolyQ_eval_zero_abs_sq_div_bTilde hml]
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (posDefAtoms_pos hs1D (i + 1)
      (Nat.succ_pos i)).1.le (sq_nonneg _)) (fun i ↦ ?_) (hp_pow 2 (by decide))
    rw [(hatom i).1, hz4]
    have hsum_l : ∑ r ∈ Finset.Icc 1 i, posDefAtomL s1D r = (i : ℝ) := by
      have hmem : ∀ r ∈ Finset.Icc 1 i, posDefAtomL s1D r = 1 := fun r hr ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hr).1; exact (hatom k).2
      rw [Finset.sum_congr rfl hmem, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
    have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [hsum_l]
    calc 1 / ((i : ℝ) + 1) ^ 4 * (i : ℝ) ^ 2 = (i : ℝ) ^ 2 / ((i : ℝ) + 1) ^ 4 := by ring
      _ ≤ ((i : ℝ) + 1) ^ 2 / ((i : ℝ) + 1) ^ 4 := by gcongr; linarith
      _ = 1 / ((i : ℝ) + 1) ^ 2 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; field_simp [hi1_pos.ne']
  have hl_not : ¬ Summable (fun j ↦ posDefAtomL s1D (j + 1)) := by
    simp_rw [fun j ↦ (hatom j).2]; exact fun h ↦ by simpa using h.tendsto_atTop_zero
  refine ⟨hs1D, hatom, hP_sum, hQ_sum, hl_not,
    stieltjes_1D_measure_unique_of_not_summable hs1D (fun h ↦ hl_not h.2)⟩

/-! ### Group 6: Shifted-Diagonal Matrix Scaling & Concatenation Typo -/

/-- Missing exponent erratum in `A_{d_j}` (`\eqref{20.3.prp4.5.3}` / `\eqref{Ax1}`): at `n = 2`,
`jShift = ![2, 0]`, `z = ![3, 2]`, `∏ i, z i = 6 ≠ 9 = ∏ i, z i ^ jShift i`, producing distinct
resolvent products `A * W` and distinct Möbius images. -/
theorem erratum_shiftedDiag_scaling_matrix_missing_exponent :
    let jShift : Fin 2 → ℕ := ![2, 0]
    let z : Fin 2 → ℂ := ![3, 2]
    let m : ℕ → Polynomial ℝ := fun _ ↦ 1
    let l : ℕ → Polynomial ℝ := fun _ ↦ 1
    let W := resolventMatrix m l 2 (∏ i, z i)
    let ATrue : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![1, 0], ![0, ∏ i : Fin 2, z i ^ jShift i]]
    let APaper : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![1, 0], ![0, ∏ i : Fin 2, z i]]
    IsValidDiagShift jShift ∧
      (∏ i : Fin 2, z i) = 6 ∧ (∏ i : Fin 2, z i ^ jShift i) = 9 ∧
      (∏ i : Fin 2, z i) ≠ (∏ i : Fin 2, z i ^ jShift i) ∧
      ATrue * W ≠ APaper * W ∧
      mobiusAct (ATrue * W) ((0 : ℂ) : OnePoint ℂ) = ((-1 / 45 : ℂ) : OnePoint ℂ) ∧
      mobiusAct (APaper * W) ((0 : ℂ) : OnePoint ℂ) = ((-1 / 30 : ℂ) : OnePoint ℂ) ∧
      mobiusAct (ATrue * W) ((0 : ℂ) : OnePoint ℂ) ≠
        mobiusAct (APaper * W) ((0 : ℂ) : OnePoint ℂ) := by
  intro jShift z m l W ATrue APaper
  have hprod : (∏ i : Fin 2, z i) = 6 := by rw [Fin.prod_univ_two]; norm_num [z]
  have hpow : (∏ i : Fin 2, z i ^ jShift i) = 9 := by rw [Fin.prod_univ_two]; norm_num [z, jShift]
  have hW_eq : W = Matrix.of ![![1, 1], ![-6, -5]] := by
    dsimp only [W]; rw [hprod]; change resolventMatrix m l (2 * 0 + 2) 6 = _
    rw [resolventMatrix_two_mul_add_two, resolventMatrix_two_mul_add_one, resolventMatrix_zero,
      one_mul]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [stepMatrixM_def, stepMatrixL_def, Matrix.mul_apply, Fin.sum_univ_two, m, l]; ring
  have hAT : ATrue * W = Matrix.of ![![1, 1], ![-54, -45]] := by
    rw [hW_eq]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [ATrue, hpow, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hAP : APaper * W = Matrix.of ![![1, 1], ![-36, -30]] := by
    rw [hW_eq]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [APaper, hprod, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hmobT : mobiusAct (ATrue * W) ((0 : ℂ) : OnePoint ℂ) = ((-1 / 45 : ℂ) : OnePoint ℂ) := by
    rw [hAT, mobiusAct_coe_eq_div (by norm_num)]; simp; norm_num
  have hmobP : mobiusAct (APaper * W) ((0 : ℂ) : OnePoint ℂ) = ((-1 / 30 : ℂ) : OnePoint ℂ) := by
    rw [hAP, mobiusAct_coe_eq_div (by norm_num)]; simp; norm_num
  refine ⟨isValidDiagShift_iff.mpr ⟨1, rfl⟩, hprod, hpow, by rw [hprod, hpow]; norm_num,
    fun heq ↦ by have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) heq
                 rw [hAT, hAP] at h11; norm_num at h11,
    hmobT, hmobP, by rw [hmobT, hmobP]; simpa only [ne_eq, OnePoint.coe_eq_coe] using by norm_num⟩

/-- Concatenation and spurious factor typo in `\eqref{20.4.13}`: at `N = 1`, `m = 1`, `l = 1`,
`τ = 1`, `evenSFraction` gives `-2` at `w = 1` (and `-2 / 3` at `w = 2`), whereas the literal
concatenated Pringsheim fraction yields `2`, the literal additive split yields `∞`, and the
spurious `l₁ * w` factor at `w = 2` yields `-3 / 5`. -/
theorem erratum_evenSFraction_shifted_concatenation_typo :
    let m : ℕ → Polynomial ℝ := fun _ ↦ 1
    let l : ℕ → Polynomial ℝ := fun _ ↦ 1
    let opAdd : OnePoint ℂ → OnePoint ℂ → OnePoint ℂ := fun a b ↦ a.elim ∞ fun z ↦ onePointAdd z b
    let paperConcat := fun (w : ℂ) (τ : OnePoint ℂ) ↦
      onePointInv (onePointAdd (-w * Polynomial.aeval w (m 1) + 1)
        (onePointInv (onePointAdd (Polynomial.aeval w (l 1) * w) τ)))
    let paperAdd := fun (w : ℂ) (τ : OnePoint ℂ) ↦
      opAdd (onePointInv (onePointAdd (-w * Polynomial.aeval w (m 1)) (onePointInv τ)))
        (onePointInv (onePointAdd (Polynomial.aeval w (l 1) * w) τ))
    let paperWithProdL := fun (w : ℂ) (τ : OnePoint ℂ) ↦
      evenSFraction m (fun j ↦ l j * Polynomial.X) 1 w τ
    evenSFraction m l 1 1 ((1 : ℂ) : OnePoint ℂ) = ((-2 : ℂ) : OnePoint ℂ) ∧
      paperConcat 1 ((1 : ℂ) : OnePoint ℂ) = ((2 : ℂ) : OnePoint ℂ) ∧
      paperAdd 1 ((1 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) ∧
      evenSFraction m l 1 1 ((1 : ℂ) : OnePoint ℂ) ≠ paperConcat 1 ((1 : ℂ) : OnePoint ℂ) ∧
      evenSFraction m l 1 1 ((1 : ℂ) : OnePoint ℂ) ≠ paperAdd 1 ((1 : ℂ) : OnePoint ℂ) ∧
      evenSFraction m l 1 2 ((1 : ℂ) : OnePoint ℂ) = ((-2 / 3 : ℂ) : OnePoint ℂ) ∧
      paperWithProdL 2 ((1 : ℂ) : OnePoint ℂ) = ((-3 / 5 : ℂ) : OnePoint ℂ) ∧
      evenSFraction m l 1 2 ((1 : ℂ) : OnePoint ℂ) ≠
        paperWithProdL 2 ((1 : ℂ) : OnePoint ℂ) := by
  intro m l opAdd paperConcat paperAdd paperWithProdL
  have hev1 : evenSFraction m l 1 1 ((1 : ℂ) : OnePoint ℂ) = ((-2 : ℂ) : OnePoint ℂ) := by
    rw [evenSFraction_succ, evenSFraction_zero]
    simp only [m, l, map_one, mul_one, onePointAdd_coe]
    rw [show (1 + 1 : ℂ) = 2 by norm_num, onePointInv_coe_of_ne_zero (by norm_num),
      onePointAdd_coe, show -1 + (2 : ℂ)⁻¹ = -1 / 2 by norm_num,
      onePointInv_coe_of_ne_zero (by norm_num)]; norm_num
  have hcat1 : paperConcat 1 ((1 : ℂ) : OnePoint ℂ) = ((2 : ℂ) : OnePoint ℂ) := by
    dsimp only [paperConcat]; simp only [m, l, map_one, mul_one, onePointAdd_coe]
    rw [show (1 + 1 : ℂ) = 2 by norm_num, onePointInv_coe_of_ne_zero (by norm_num),
      onePointAdd_coe, show (-1 + 1 : ℂ) + (2 : ℂ)⁻¹ = 1 / 2 by norm_num,
      onePointInv_coe_of_ne_zero (by norm_num)]; norm_num
  have hadd1 : paperAdd 1 ((1 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
    dsimp only [paperAdd, opAdd]
    simp [m, l, onePointInv_coe_of_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0)]
  have hev2 : evenSFraction m l 1 2 ((1 : ℂ) : OnePoint ℂ) = ((-2 / 3 : ℂ) : OnePoint ℂ) := by
    rw [evenSFraction_succ, evenSFraction_zero]
    simp only [m, l, map_one, mul_one, onePointAdd_coe]
    rw [show (1 + 1 : ℂ) = 2 by norm_num, onePointInv_coe_of_ne_zero (by norm_num),
      onePointAdd_coe, show -(2 : ℂ) + (2 : ℂ)⁻¹ = -3 / 2 by norm_num,
      onePointInv_coe_of_ne_zero (by norm_num)]; norm_num
  have hprod2 : paperWithProdL 2 ((1 : ℂ) : OnePoint ℂ) = ((-3 / 5 : ℂ) : OnePoint ℂ) := by
    dsimp only [paperWithProdL]; rw [evenSFraction_succ, evenSFraction_zero]
    simp only [m, l, map_one, Polynomial.aeval_X, mul_one, one_mul, onePointAdd_coe]
    rw [show (2 + 1 : ℂ) = 3 by norm_num, onePointInv_coe_of_ne_zero (by norm_num),
      onePointAdd_coe, show -(2 : ℂ) + (3 : ℂ)⁻¹ = -5 / 3 by norm_num,
      onePointInv_coe_of_ne_zero (by norm_num)]; norm_num
  refine ⟨hev1, hcat1, hadd1,
    by rw [hev1, hcat1]; simpa only [ne_eq, OnePoint.coe_eq_coe] using by norm_num,
    by rw [hev1, hadd1]; exact OnePoint.coe_ne_infty _, hev2, hprod2,
    by rw [hev2, hprod2]; simpa only [ne_eq, OnePoint.coe_eq_coe] using by norm_num⟩

/-! ### Group 7: Section 4 `20pxprop5.2` & `20.th5.11` Errata -/

private lemma ae_coord_zero_of_isMainDiagonal {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin n → ℝ≥0)} {s : (Fin n → ℕ) → ℝ}
    (hmom : HasMultidimMomentsUpTo μ s 2) (hs : IsMainDiagonalSeq s) :
    (fun t : Fin n → ℝ≥0 ↦ (t ⟨0, by omega⟩ : ℝ)) =ᵐ[μ] 0 := by
  rw [hasMultidimMomentsUpTo_iff] at hmom; rw [isMainDiagonalSeq_iff] at hs
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let α₂ : Fin n → ℕ := fun i ↦ if i = i₀ then 2 else 0
  have hdeg2 : ∑ i : Fin n, α₂ i = 2 := by
    rw [Finset.sum_eq_single i₀]
    exacts [by simp [α₂], fun i _ hi ↦ by simp [α₂, hi], fun h ↦ absurd (Finset.mem_univ i₀) h]
  have hs_α₂ : s α₂ = 0 := hs α₂ i₀ i₁ (by simp [α₂, show i₁ ≠ i₀ from fun h ↦ by
    have := congrArg Fin.val h; simp [i₀, i₁] at this])
  have hm₂ := hmom α₂ hdeg2.le
  have hprod_sq : (fun t : Fin n → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α₂ i) = fun t ↦ (t i₀ : ℝ) ^ 2 := by
    ext t; rw [Finset.prod_eq_single i₀]
    exacts [by simp [α₂], fun i _ hi ↦ by simp [α₂, hi], fun h ↦ absurd (Finset.mem_univ i₀) h]
  rw [hprod_sq, hs_α₂] at hm₂
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hm₂.1).mp hm₂.2).mono
    fun _ ht ↦ sq_eq_zero_iff.mp ht

/-- **(7a) Degeneracy of main-diagonal multidimensional moment measures (`2 ≤ n`)**: any finite
Borel measure `μ` on `(Fin n → ℝ≥0)` realizing a main-diagonal sequence up to degree `max 2 n`
must satisfy `s (1, ..., 1) = 0`. -/
theorem erratum_mainDiagonal_measure_degenerate {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin n → ℝ≥0)} {s : (Fin n → ℕ) → ℝ}
    (hmom : HasMultidimMomentsUpTo μ s (max 2 n)) (hs : IsMainDiagonalSeq s) :
    s (fun _ ↦ 1) = 0 := by
  have hae := ae_coord_zero_of_isMainDiagonal hn (hmom.mono (le_max_left 2 n)) hs
  have hae_one : (fun t : Fin n → ℝ≥0 ↦ ∏ i : Fin n, (t i : ℝ) ^ (1 : ℕ)) =ᵐ[μ] 0 :=
    hae.mono fun t ht ↦ by
      simp only [pow_one, Pi.zero_apply] at ht ⊢
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) ht
  rw [hasMultidimMomentsUpTo_iff] at hmom
  rw [← (hmom (fun _ ↦ 1) (by simp)).2, integral_congr_ae hae_one]; simp

/-- Under `HasFullMultidimMoments μ s` (`2 ≤ n`) and `IsMainDiagonalSeq s`, `d0AssocSeq s`
vanishes at every `j ≥ 1`, hence `¬ IsPosDefStieltjesSeq (d0AssocSeq s)`. -/
theorem erratum_mainDiagonal_full_not_posDef {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin n → ℝ≥0)} {s : (Fin n → ℕ) → ℝ}
    (hmom : HasFullMultidimMoments μ s) (hs : IsMainDiagonalSeq s) :
    (∀ j ≥ 1, d0AssocSeq s j = 0) ∧ ¬ IsPosDefStieltjesSeq (d0AssocSeq s) := by
  have hae := ae_coord_zero_of_isMainDiagonal hn
    (hasFullMultidimMoments_iff_forall_hasMultidimMomentsUpTo.mp hmom 2) hs
  rw [hasFullMultidimMoments_iff] at hmom
  have hs1 : ∀ j ≥ 1, s (fun _ ↦ j) = 0 := fun j hj ↦ by
    have hae_j : (fun t : Fin n → ℝ≥0 ↦ ∏ i : Fin n, (t i : ℝ) ^ j) =ᵐ[μ] 0 :=
      hae.mono fun t ht ↦ Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩)
        (by simp [ht, Nat.ne_of_gt hj])
    rw [← (hmom (fun _ ↦ j)).2, integral_congr_ae hae_j]; simp
  refine ⟨fun j hj ↦ by simp [d0AssocSeq_apply, hs1 j hj], fun hpos ↦ ?_⟩
  have h1 := (isPosDefStieltjesSeq_iff.mp hpos 1 le_rfl).2
  rw [shiftedHankelDet_one, d0AssocSeq_apply, hs1 1 le_rfl, mul_zero] at h1; exact lt_irrefl 0 h1

private lemma cauchyInv_smul {c : ℝ} (hc : c ≠ 0) (t : ℕ → ℝ) (k : ℕ) :
    cauchyInv (c • t) k = c⁻¹ * cauchyInv t k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · simp [cauchyInv_zero, Pi.smul_apply, smul_eq_mul, mul_comm]
    · rw [cauchyInv_succ, cauchyInv_succ, Pi.smul_apply, smul_eq_mul, mul_inv]
      have hsum : ∑ i : Fin (m + 1), cauchyInv (c • t) i.1 * (c • t) (m + 1 - i.1) =
          ∑ i : Fin (m + 1), cauchyInv t i.1 * t (m + 1 - i.1) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [ih i.1 i.isLt, Pi.smul_apply, smul_eq_mul]; field_simp [hc]
      rw [hsum]; ring

private lemma posDefSeq_smul {c : ℝ} (hc : c ≠ 0) (s : ℕ → ℝ) (j : ℕ) :
    posDefSeq (c • s) j = c • posDefSeq s j := by
  induction j with
  | zero => simp [posDefSeq_zero]
  | succ j ih =>
    ext r; rw [posDefSeq_succ, ih, posDefSeq_succ, Pi.smul_apply, smul_eq_mul,
      sFracNextSeq_def, sFracNextSeq_def]
    have hg : (fun u ↦ sFracRemainderG (c • posDefSeq s j) 1 (0 + u)) =
        c⁻¹ • fun u ↦ sFracRemainderG (posDefSeq s j) 1 (0 + u) := by
      ext u; rw [Pi.smul_apply, smul_eq_mul, sFracRemainderG_def, sFracRemainderG_def]
      rw [show (fun v ↦ (c • posDefSeq s j) (1 - 1 + v)) =
        c • fun v ↦ posDefSeq s j (1 - 1 + v) from rfl, cauchyInv_smul hc]; ring
    rw [hg, cauchyInv_smul (inv_ne_zero hc), inv_inv]; ring

private lemma isPosDefStieltjesSeq_smul {c : ℝ} (hc : 0 < c) {s : ℕ → ℝ}
    (hs : IsPosDefStieltjesSeq s) : IsPosDefStieltjesSeq (c • s) := by
  rw [isPosDefStieltjesSeq_iff] at hs ⊢; intro n hn
  rw [hankelDet_def, show hankelMatrix (c • s) n = c • hankelMatrix s n from by
      ext i j; simp [hankelMatrix_apply], Matrix.det_smul, Fintype.card_fin,
    shiftedHankelDet_def, show shiftedHankelMatrix (c • s) n = c • shiftedHankelMatrix s n from by
      ext i j; simp [shiftedHankelMatrix_apply], Matrix.det_smul, Fintype.card_fin,
    ← hankelDet_def, ← shiftedHankelDet_def]
  exact ⟨mul_pos (pow_pos hc n) (hs n hn).1, mul_pos (pow_pos hc n) (hs n hn).2⟩

private lemma posDefAtoms_smul {c : ℝ} (hc : c ≠ 0) (s : ℕ → ℝ) (j : ℕ) :
    posDefAtomM (c • s) (j + 1) = c⁻¹ * posDefAtomM s (j + 1) ∧
      posDefAtomL (c • s) (j + 1) = c * posDefAtomL s (j + 1) := by
  rw [posDefAtomM_succ, posDefAtomM_succ, posDefAtomL_succ, posDefAtomL_succ, posDefSeq_smul hc]
  dsimp only [Pi.smul_apply, smul_eq_mul]; rw [mul_inv]; refine ⟨rfl, ?_⟩
  rw [show (c * posDefSeq s j 0) ^ 2 / (c * posDefSeq s j 1) =
    (c * (c * posDefSeq s j 0 ^ 2)) / (c * posDefSeq s j 1) by ring,
    mul_div_mul_left _ _ hc, mul_div_assoc]

/-- **(7b) Failure of `(⇐)` in `20pxprop5.2(2)` and `20.th5.11(2)`**: in `n = 2`, there exists
a multi-indexed sequence `s` whose associated 1D sequence on EVERY valid shifted diagonal
`IsValidDiagShift jShift` is positive-definite Stieltjes with summable `m_j, l_j` and
convergent Hamburger series `\eqref{20.4.eert_2}`, yet NO finite Borel measure `μ` on
`(Fin 2 → ℝ≥0)` realizes `s` even up to total degree `2` (`s ![2, 0] * s ![0, 2] = 4 < 256 =
s ![1, 1]^2`). -/
theorem erratum_all_diags_indeterminate_no_measure :
    let mConst : ℕ → ℝ := fun j ↦ if j = 0 then 0 else (2 : ℝ) ^ (-(j : ℤ))
    let lConst : ℕ → ℝ := mConst
    let s_ind := inverseMomentSeq mConst lConst
    let s : (Fin 2 → ℕ) → ℝ := fun α ↦
      (if α 0 = α 1 then 4 * s_ind (α 0) else s_ind (min (α 0) (α 1))) /
        (Nat.multinomial Finset.univ α : ℝ)
    (∀ jShift : Fin 2 → ℕ, IsValidDiagShift jShift →
      let sj := shiftedDiagAssocSeq jShift s
      IsPosDefStieltjesSeq sj ∧
        Summable (fun k ↦ posDefAtomM sj (k + 1)) ∧
        Summable (fun k ↦ posDefAtomL sj (k + 1)) ∧
        Summable (fun i ↦
          |(jPolyP (contractedJA (posDefAtomM sj) (posDefAtomL sj))
            (contractedJB (posDefAtomM sj) (posDefAtomL sj)) i).eval 0| ^ 2 /
            bTilde (posDefAtomM sj) (posDefAtomL sj) i) ∧
        Summable (fun i ↦
          |(jPolyQ (contractedJA (posDefAtomM sj) (posDefAtomL sj))
            (contractedJB (posDefAtomM sj) (posDefAtomL sj)) i).eval 0| ^ 2 /
            bTilde (posDefAtomM sj) (posDefAtomL sj) i)) ∧
      s ![2, 0] = 2 ∧ s ![0, 2] = 2 ∧ s ![1, 1] = 16 ∧
      ∀ μ : Measure (Fin 2 → ℝ≥0), ¬ HasMultidimMomentsUpTo μ s 2 := by
  intro mConst lConst s_ind s
  obtain ⟨hs_ind, hm_ind_sum, hl_ind_sum⟩ := geomHalf_atoms_summable
  have hatom1 : posDefAtomM s_ind 1 = 1 / 2 ∧ posDefAtomL s_ind 1 = 1 / 2 := by
    have h := posDefAtom_inverseMomentSeq geomHalfSeq_pos le_rfl
    change posDefAtomM s_ind 1 = geomHalfSeq 1 ∧ posDefAtomL s_ind 1 = geomHalfSeq 1 at h
    simpa [geomHalfSeq] using h
  have hs0_eq : s_ind 0 = 2 := by
    have hm1 := hatom1.1; rw [posDefAtomM_succ, posDefSeq_zero] at hm1
    simpa using congrArg Inv.inv hm1
  have hs1_eq : s_ind 1 = 8 := by
    have hl1 := hatom1.2; rw [posDefAtomL_succ, posDefSeq_zero, hs0_eq] at hl1
    linarith [(div_eq_iff (show s_ind 1 ≠ 0 from fun h ↦ by simp [h] at hl1)).mp hl1]
  have hdiag : ∀ jShift : Fin 2 → ℕ, IsValidDiagShift jShift →
      let sj := shiftedDiagAssocSeq jShift s
      IsPosDefStieltjesSeq sj ∧
        Summable (fun k ↦ posDefAtomM sj (k + 1)) ∧
        Summable (fun k ↦ posDefAtomL sj (k + 1)) ∧
        Summable (fun i ↦
          |(jPolyP (contractedJA (posDefAtomM sj) (posDefAtomL sj))
            (contractedJB (posDefAtomM sj) (posDefAtomL sj)) i).eval 0| ^ 2 /
            bTilde (posDefAtomM sj) (posDefAtomL sj) i) ∧
        Summable (fun i ↦
          |(jPolyQ (contractedJA (posDefAtomM sj) (posDefAtomL sj))
            (contractedJB (posDefAtomM sj) (posDefAtomL sj)) i).eval 0| ^ 2 /
            bTilde (posDefAtomM sj) (posDefAtomL sj) i) := by
    intro jShift hjShift sj; rw [isValidDiagShift_iff] at hjShift
    have hj_zero : jShift 0 = 0 ∨ jShift 1 = 0 := by
      rcases hjShift with ⟨k, hk⟩; fin_cases k <;> simp_all
    have hsj_pos : IsPosDefStieltjesSeq sj ∧ Summable (fun k ↦ posDefAtomM sj (k + 1)) ∧
        Summable (fun k ↦ posDefAtomL sj (k + 1)) := by
      by_cases hj_eq : jShift 0 = jShift 1
      · have hsj_eq : sj = (4 : ℝ) • s_ind := by
          ext m
          have h00 : jShift 0 = 0 := by rcases hj_zero with h | h <;> omega
          have h01 : jShift 1 = 0 := hj_eq.symm.trans h00
          simp only [sj, shiftedDiagAssocSeq_def, s, h00, h01, zero_add, ↓reduceIte,
            Pi.smul_apply, smul_eq_mul]
          field_simp [(Nat.cast_pos.mpr (Nat.multinomial_pos _ _)).ne']
        rw [hsj_eq]; refine ⟨isPosDefStieltjesSeq_smul (by norm_num) hs_ind, ?_, ?_⟩
        · simp_rw [(posDefAtoms_smul (c := 4) (by norm_num) s_ind _).1]
          exact hm_ind_sum.mul_left _
        · simp_rw [(posDefAtoms_smul (c := 4) (by norm_num) s_ind _).2]
          exact hl_ind_sum.mul_left _
      · have hsj_eq : sj = s_ind := by
          ext m
          have hmin : min (jShift 0 + m) (jShift 1 + m) = m := by
            rcases hj_zero with h | h <;> simp [h]
          simp only [sj, shiftedDiagAssocSeq_def, s, show jShift 0 + m ≠ jShift 1 + m by omega,
            ↓reduceIte, hmin]
          field_simp [(Nat.cast_pos.mpr (Nat.multinomial_pos _ _)).ne']
        rw [hsj_eq]; exact ⟨hs_ind, hm_ind_sum, hl_ind_sum⟩
    obtain ⟨_, _, _, _, hP, hQ⟩ :=
      stieltjes_indeterminate_of_summable hsj_pos.1 hsj_pos.2.1 hsj_pos.2.2
    exact ⟨hsj_pos.1, hsj_pos.2.1, hsj_pos.2.2, hP, hQ⟩
  have hs20 : s ![2, 0] = 2 := by simp [s, Nat.multinomial_univ_two, Nat.factorial, hs0_eq]
  have hs02 : s ![0, 2] = 2 := by simp [s, Nat.multinomial_univ_two, Nat.factorial, hs0_eq]
  have hs11 : s ![1, 1] = 16 := by
    simp [s, Nat.multinomial_univ_two, Nat.factorial, hs1_eq]; norm_num
  refine ⟨hdiag, hs20, hs02, hs11, fun μ hmom ↦ ?_⟩
  rw [hasMultidimMomentsUpTo_iff] at hmom
  have h20 := hmom ![2, 0] (by simp); have h11 := hmom ![1, 1] (by simp)
  have h02 := hmom ![0, 2] (by simp)
  rw [show (fun t : Fin 2 → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ (![2, 0] : Fin 2 → ℕ) i) =
      fun t ↦ (t 0 : ℝ) ^ 2 by ext t; simp [Fin.prod_univ_two], hs20] at h20
  rw [show (fun t : Fin 2 → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ (![1, 1] : Fin 2 → ℕ) i) =
      fun t ↦ (t 0 : ℝ) * (t 1 : ℝ) by ext t; simp [Fin.prod_univ_two], hs11] at h11
  rw [show (fun t : Fin 2 → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ (![0, 2] : Fin 2 → ℕ) i) =
      fun t ↦ (t 1 : ℝ) ^ 2 by ext t; simp [Fin.prod_univ_two], hs02] at h02
  have hnn : 0 ≤ ∫ t : Fin 2 → ℝ≥0, ((t 0 : ℝ) - (t 1 : ℝ)) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h11' : Integrable (fun t : Fin 2 → ℝ≥0 ↦ 2 * ((t 0 : ℝ) * (t 1 : ℝ))) μ :=
    h11.1.const_mul 2
  have h21 : Integrable (fun t : Fin 2 → ℝ≥0 ↦ (t 0 : ℝ) ^ 2 - 2 * ((t 0 : ℝ) * (t 1 : ℝ))) μ :=
    h20.1.sub h11'
  have heval : ∫ t : Fin 2 → ℝ≥0, ((t 0 : ℝ) - (t 1 : ℝ)) ^ 2 ∂μ = -28 := by
    rw [show (fun t : Fin 2 → ℝ≥0 ↦ ((t 0 : ℝ) - (t 1 : ℝ)) ^ 2) =
        fun t ↦ (t 0 : ℝ) ^ 2 - 2 * ((t 0 : ℝ) * (t 1 : ℝ)) + (t 1 : ℝ) ^ 2 by ext t; ring,
      integral_add h21 h02.1, integral_sub h20.1 h11', integral_const_mul, h20.2, h11.2, h02.2]
    norm_num
  linarith

private noncomputable def expDensNN (t : ℝ) : ℝ≥0 :=
  if 0 < t then Real.toNNReal (Real.exp (-t)) else 0

private lemma measurable_expDensNN : Measurable expDensNN :=
  Measurable.ite measurableSet_Ioi
    (continuous_id.neg.rexp.measurable.real_toNNReal) measurable_const

private noncomputable def exp1Measure : Measure ℝ≥0 :=
  (volume.withDensity (fun t ↦ (expDensNN t : ℝ≥0∞))).map Real.toNNReal

private lemma expDensNN_smul_pow (k : ℕ) :
    (fun t : ℝ ↦ expDensNN t • (t.toNNReal : ℝ) ^ k) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1)) := by
  ext t; rw [NNReal.smul_def, smul_eq_mul, Set.indicator_apply]; split_ifs with ht
  · have hp : 0 < t := Set.mem_Ioi.mp ht
    simp only [expDensNN, hp, ↓reduceIte, Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.coe_toNNReal t hp.le, add_sub_cancel_right, Real.rpow_natCast]
  · have hle : ¬ 0 < t := ht; simp [expDensNN, hle]

private lemma integrable_pow_exp1 (k : ℕ) :
    Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ k) exp1Measure := by
  rw [exp1Measure, integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
    continuous_real_toNNReal.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul measurable_expDensNN]
  change Integrable (fun t : ℝ ↦ expDensNN t • (t.toNNReal : ℝ) ^ k) volume
  rw [expDensNN_smul_pow]
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (k : ℝ) + 1))

private lemma integral_pow_exp1 (k : ℕ) :
    ∫ t : ℝ≥0, (t : ℝ) ^ k ∂exp1Measure = (k.factorial : ℝ) := by
  rw [exp1Measure, integral_map continuous_real_toNNReal.measurable.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_withDensity_eq_integral_smul measurable_expDensNN, expDensNN_smul_pow,
    integral_indicator measurableSet_Ioi, ← Real.Gamma_eq_integral (by positivity),
    Real.Gamma_nat_eq_factorial]

private lemma isFiniteMeasure_exp1 : IsFiniteMeasure exp1Measure :=
  (integrable_const_iff.mp (by simpa using integrable_pow_exp1 0)).resolve_left one_ne_zero

private lemma posDef_of_exp1_density {ρ : Measure ℝ≥0} {a : ℕ → ℝ}
    (hmom : HasFullMoments1D ρ a) (J : ℕ)
    (hge : ∀ P : ℝ[X], ∀ k : ℕ,
      ∫ t : ℝ≥0, (t : ℝ) ^ (2 * k + J) * (P.eval ((t : ℝ) ^ 2)) ^ 2 ∂exp1Measure ≤
        ∫ u : ℝ≥0, (u : ℝ) ^ k * (P.eval (u : ℝ)) ^ 2 ∂ρ) : IsPosDefStieltjesSeq a := by
  have hfin_e : IsFiniteMeasure exp1Measure := isFiniteMeasure_exp1
  rw [hasFullMoments1D_iff] at hmom; rw [isPosDefStieltjesSeq_iff]
  have hpos_mat : ∀ (N k : ℕ), 1 ≤ N →
      (Matrix.of fun j l : Fin N ↦ a ((j : ℕ) + (l : ℕ) + k)).PosDef := by
    intro N k hN
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext j l; simp [add_comm], fun c hc ↦ ?_⟩
    let P : ℝ[X] := ∑ j : Fin N, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
    have hP_ne : P ≠ 0 := fun h0 ↦ hc (funext fun j ↦ by
      have hcf := congrArg (fun Q : ℝ[X] ↦ Q.coeff (j : ℕ)) h0
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hcf
      rw [Finset.sum_eq_single j] at hcf
      exacts [by simpa using hcf, fun i _ hij ↦ by simp [Fin.val_ne_of_ne hij.symm],
        fun hj ↦ absurd (Finset.mem_univ j) hj])
    have hint_P : ∀ u : ℝ≥0, (u : ℝ) ^ k * (P.eval (u : ℝ)) ^ 2 =
        ∑ j : Fin N, ∑ l : Fin N, c j * c l * (u : ℝ) ^ ((j : ℕ) + (l : ℕ) + k) := fun u ↦ by
      rw [show P.eval (u : ℝ) = ∑ j : Fin N, c j * (u : ℝ) ^ (j : ℕ) by
        simp [P, Polynomial.eval_finsetSum], sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_add, pow_add]; ring
    have hquad_eq : dotProduct (star c) ((Matrix.of fun j l : Fin N ↦
        a ((j : ℕ) + (l : ℕ) + k)).mulVec c) =
        ∫ u : ℝ≥0, (u : ℝ) ^ k * (P.eval (u : ℝ)) ^ 2 ∂ρ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]; symm; simp_rw [hint_P]
      rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
        (hmom _).1.const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun l _ ↦ (hmom _).1.const_mul _]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, (hmom _).2]; ring
    rw [hquad_eq]
    have hQ_int : Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ (2 * k + J) * (P.eval ((t : ℝ) ^ 2)) ^ 2)
        exp1Measure := by
      simp_rw [show ∀ x : ℝ, x ^ (2 * k + J) * (P.eval (x ^ 2)) ^ 2 =
        (Polynomial.X ^ (2 * k + J) * (P.comp (Polynomial.X ^ 2)) ^ 2).eval x from
        fun x ↦ by simp, Polynomial.eval_eq_sum_range]
      exact integrable_finsetSum _ fun d _ ↦ (integrable_pow_exp1 d).const_mul _
    have hexp_pos : 0 < ∫ t : ℝ≥0,
        (t : ℝ) ^ (2 * k + J) * (P.eval ((t : ℝ) ^ 2)) ^ 2 ∂exp1Measure := by
      by_contra hle
      have hae_exp1 := (integral_eq_zero_iff_of_nonneg (fun t : ℝ≥0 ↦
        mul_nonneg (pow_nonneg t.coe_nonneg _) (sq_nonneg _)) hQ_int).mp
        (le_antisymm (not_lt.mp hle) (integral_nonneg fun t ↦
          mul_nonneg (pow_nonneg t.coe_nonneg _) (sq_nonneg _)))
      have hae_vol := (ae_withDensity_iff measurable_expDensNN.coe_nnreal_ennreal).mp
        (ae_of_ae_map continuous_real_toNNReal.measurable.aemeasurable hae_exp1)
      have hroot : ∀ m : ℕ, ∃ x : ℝ, (m : ℝ) + 1 < x ∧ x < (m : ℝ) + 2 ∧ P.eval (x ^ 2) = 0 := by
        intro m; let S : Set ℝ := Ioo ((m : ℝ) + 1) ((m : ℝ) + 2)
        have hS_ne : (ae (volume.restrict S)).NeBot := ae_neBot.mpr fun h0 ↦ by
          have h1 := congrArg (fun ν : Measure ℝ ↦ ν S) h0
          rw [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioo] at h1
          simp at h1
        have hae_S : ∀ᵐ x ∂(volume.restrict S), x ∈ S ∧ (expDensNN x ≠ 0 →
            (x.toNNReal : ℝ) ^ (2 * k + J) * (P.eval ((x.toNNReal : ℝ) ^ 2)) ^ 2 = 0) :=
          (ae_restrict_mem measurableSet_Ioo).and
            (ae_restrict_of_ae (hae_vol.mono fun x hx hne ↦ hx (ENNReal.coe_ne_zero.mpr hne)))
        obtain ⟨x, hxS, hx0⟩ := hae_S.exists
        have hx_pos : 0 < x := by linarith [hxS.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        have hprod0 := hx0 (by simp [expDensNN, hx_pos, Real.exp_pos])
        rw [Real.coe_toNNReal x hx_pos.le, mul_eq_zero] at hprod0
        exact ⟨x, hxS.1, hxS.2, hprod0.elim (fun h ↦ absurd h (pow_ne_zero _ hx_pos.ne'))
          sq_eq_zero_iff.mp⟩
      choose x hx_lo hx_hi hxP using hroot
      let R_set : Finset ℝ := (Finset.range (P.natDegree + 1)).image (fun m ↦ x m ^ 2)
      have hinj : Set.InjOn (fun m ↦ x m ^ 2) ↑(Finset.range (P.natDegree + 1)) := by
        have hlt_sq : ∀ p q : ℕ, p < q → x p ^ 2 < x q ^ 2 := fun p q hpq ↦ by
          have : (p : ℝ) + 2 ≤ (q : ℝ) + 1 := by exact_mod_cast (by omega : p + 2 ≤ q + 1)
          have := hx_hi p; have := hx_lo q; have := hx_lo p
          nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
        intro a _ b _ hab; rcases lt_trichotomy a b with h | rfl | h
        exacts [absurd hab (hlt_sq a b h).ne, rfl, absurd hab.symm (hlt_sq b a h).ne]
      exact hP_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P R_set
        (fun r hr ↦ by rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩; exact hxP m)
        (by rw [Finset.card_image_of_injOn hinj, Finset.card_range]; omega))
    exact hexp_pos.trans_le (hge P k)
  intro n hn; refine ⟨?_, ?_⟩
  · rw [hankelDet_def, hankelMatrix_def]
    simpa only [add_zero] using (hpos_mat n 0 hn).det_pos
  · rw [shiftedHankelDet_def, shiftedHankelMatrix_def]; exact (hpos_mat n 1 hn).det_pos

private lemma unique_stieltjes_of_factorial_add_const {sj : ℕ → ℝ} (J : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hsj : ∀ m : ℕ, sj m = ((2 * m + J).factorial : ℝ) + if m = 0 then c else 0) :
    ∀ ν₁ ν₂ : Measure ℝ≥0, IsFiniteMeasure ν₁ → IsFiniteMeasure ν₂ →
      HasFullMoments1D ν₁ sj → HasFullMoments1D ν₂ sj → ν₁ = ν₂ := by
  intro ν₁ ν₂ hfinν₁ hfinν₂ hmomν₁ hmomν₂
  let posMap : ℝ≥0 → ℝ := fun t ↦ Real.sqrt (t : ℝ)
  let negMap : ℝ≥0 → ℝ := fun t ↦ -Real.sqrt (t : ℝ)
  let symmMeas : Measure ℝ≥0 → Measure ℝ := fun ν ↦ Measure.map posMap ν + Measure.map negMap ν
  have hsqrt_cont : Continuous posMap := Real.continuous_sqrt.comp continuous_subtype_val
  have hpos_meas : Measurable posMap := hsqrt_cont.measurable
  have hneg_meas : Measurable negMap := hsqrt_cont.neg.measurable
  let sSymm : ℕ → ℝ := fun k ↦ if Even k then 2 * sj (k / 2) else 0
  have hsymm_rep : ∀ ν : Measure ℝ≥0, IsFiniteMeasure ν → HasFullMoments1D ν sj →
      RepresentsHamburgerMoment (symmMeas ν) sSymm := by
    intro ν _ hν_mom; rw [hasFullMoments1D_iff] at hν_mom; rw [representsHamburgerMoment_iff]
    refine ⟨inferInstance, fun k ↦ ?_⟩
    have hk_cont : Continuous (fun x : ℝ ↦ x ^ k) := continuous_id.pow k
    have hint1 : Integrable (fun x : ℝ ↦ x ^ k) (Measure.map posMap ν) := by
      rw [integrable_map_measure hk_cont.aestronglyMeasurable hpos_meas.aemeasurable]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show ((fun x : ℝ ↦ x ^ (m + m)) ∘ posMap) = fun t : ℝ≥0 ↦ (t : ℝ) ^ m from
          funext fun t ↦ by dsimp [posMap]; rw [← two_mul, pow_mul, Real.sq_sqrt t.coe_nonneg]]
        exact (hν_mom m).1
      · rw [show ((fun x : ℝ ↦ x ^ (2 * m + 1)) ∘ posMap) =
            fun t : ℝ≥0 ↦ (t : ℝ) ^ m * Real.sqrt (t : ℝ) from
          funext fun t ↦ by dsimp [posMap]; rw [pow_succ, pow_mul, Real.sq_sqrt t.coe_nonneg]]
        refine ((hν_mom (m + 1)).1.add (hν_mom m).1).mono' (by fun_prop)
          (Eventually.of_forall fun t ↦ ?_)
        have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg; dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 m) (Real.sqrt_nonneg _))]
        rcases le_or_gt (t : ℝ) 1 with ht1 | ht1
        · have hsq1 : Real.sqrt (t : ℝ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
          nlinarith [pow_nonneg ht0 m, pow_nonneg ht0 (m + 1)]
        · have hsq_le : Real.sqrt (t : ℝ) ≤ (t : ℝ) := (Real.sqrt_le_left ht0).mpr (by nlinarith)
          rw [pow_succ]; nlinarith [pow_nonneg ht0 m]
    have hint2 : Integrable (fun x : ℝ ↦ x ^ k) (Measure.map negMap ν) := by
      rw [integrable_map_measure hk_cont.aestronglyMeasurable hneg_meas.aemeasurable,
        show ((fun x : ℝ ↦ x ^ k) ∘ negMap) = fun t : ℝ≥0 ↦ (-1 : ℝ) ^ k * (posMap t ^ k) from
          funext fun t ↦ by dsimp [negMap, posMap]; rw [neg_eq_neg_one_mul, mul_pow]]
      exact ((integrable_map_measure hk_cont.aestronglyMeasurable hpos_meas.aemeasurable).mp
        hint1).const_mul _
    refine ⟨hint1.add_measure hint2, ?_⟩
    rw [integral_add_measure hint1 hint2,
      integral_map hpos_meas.aemeasurable hk_cont.aestronglyMeasurable,
      integral_map hneg_meas.aemeasurable hk_cont.aestronglyMeasurable]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (fun t : ℝ≥0 ↦ posMap t ^ (m + m)) = fun t : ℝ≥0 ↦ (t : ℝ) ^ m from
          funext fun t ↦ by dsimp [posMap]; rw [← two_mul, pow_mul, Real.sq_sqrt t.coe_nonneg],
        show (fun t : ℝ≥0 ↦ negMap t ^ (m + m)) = fun t : ℝ≥0 ↦ (t : ℝ) ^ m from
          funext fun t ↦ by dsimp [negMap]; rw [← two_mul, pow_mul, neg_sq,
            Real.sq_sqrt t.coe_nonneg], (hν_mom m).2]
      simp [sSymm, show Even (m + m) from ⟨m, rfl⟩, show (m + m) / 2 = m by omega]; ring
    · rw [show (fun t : ℝ≥0 ↦ negMap t ^ (2 * m + 1)) = fun t ↦ -(posMap t ^ (2 * m + 1)) from
          funext fun t ↦ by dsimp [negMap, posMap]; rw [neg_pow, Odd.neg_one_pow (by simp)]; ring,
        integral_neg, add_neg_cancel]
      simp [sSymm, show ¬ Even (2 * m + 1) from Nat.not_even_iff_odd.mpr ⟨m, rfl⟩]
  have hC_bound : ∀ m : ℕ, sSymm (2 * m) ≤
      (2 * (2 ^ J * (J.factorial : ℝ) + c)) * (2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) := by
    intro m; simp only [sSymm, show Even (2 * m) from ⟨m, two_mul m⟩, ↓reduceIte,
      Nat.mul_div_cancel_left m two_pos, hsj m]
    have hfac : ((2 * m + J).factorial : ℝ) =
        (Nat.choose (2 * m + J) J : ℝ) * (J.factorial : ℝ) * ((2 * m).factorial : ℝ) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show J ≤ 2 * m + J by omega)
      rw [show 2 * m + J - J = 2 * m by omega] at hch; exact_mod_cast by linarith
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by exact_mod_cast Nat.factorial_pos (2 * m))
    have hc_le : (if m = 0 then c else 0) ≤ c * (2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) :=
      (by split_ifs <;> linarith : (if m = 0 then c else 0) ≤ c).trans
        ((le_mul_of_one_le_right hc h1_le).trans_eq (by ring))
    have hterm1 : ((2 * m + J).factorial : ℝ) ≤
        (2 ^ J * (J.factorial : ℝ)) * (2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) := by
      have hch_le : (Nat.choose (2 * m + J) J : ℝ) ≤ (2 : ℝ) ^ (2 * m + J) := by
        exact_mod_cast Nat.choose_le_two_pow (2 * m + J) J
      rw [hfac, show (2 ^ J * (J.factorial : ℝ)) * (2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) =
        (2 : ℝ) ^ (2 * m + J) * (J.factorial : ℝ) * ((2 * m).factorial : ℝ) by rw [pow_add]; ring]
      gcongr
    linarith
  have hsymm_eq : symmMeas ν₁ = symmMeas ν₂ :=
    eq_of_representsHamburgerMoment_of_even_moment_le (hsymm_rep ν₁ hfinν₁ hmomν₁)
      (hsymm_rep ν₂ hfinν₂ hmomν₂) (mul_nonneg (by norm_num) (add_nonneg (by positivity) hc))
      two_pos hC_bound
  let sqNN : ℝ → ℝ≥0 := fun x ↦ ⟨x ^ 2, sq_nonneg x⟩
  have hmap_sq : ∀ ν : Measure ℝ≥0, (symmMeas ν).map sqNN = ν + ν := fun ν ↦ by
    have h1 : sqNN ∘ posMap = id := funext fun t ↦ Subtype.ext (Real.sq_sqrt t.coe_nonneg)
    have h2 : sqNN ∘ negMap = id := funext fun t ↦ Subtype.ext <| by
      change (-Real.sqrt (t : ℝ)) ^ 2 = (t : ℝ); rw [neg_sq, Real.sq_sqrt t.coe_nonneg]
    rw [Measure.map_add _ _ (by fun_prop), Measure.map_map (by fun_prop) hpos_meas,
      Measure.map_map (by fun_prop) hneg_meas, h1, h2, Measure.map_id]
  ext A _
  have hmeas := congrArg (fun m : Measure ℝ≥0 ↦ (m A).toReal)
    (by rw [← hmap_sq ν₁, ← hmap_sq ν₂, hsymm_eq] : ν₁ + ν₁ = ν₂ + ν₂)
  simp only [FunLike.coe_add, Pi.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hmeas
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (by linarith)

/-- **(7c) Failure of `(⇒)` in `20.th5.11(2)` and `20pxprop5.2(2)`**: in `n = 2`, there exist two
distinct finite Borel measures `M₀ ≠ M₁` on `(Fin 2 → ℝ≥0)` with identical full moments
`HasFullMultidimMoments M₀ s ∧ HasFullMultidimMoments M₁ s` and distinct multidimensional
Stieltjes transforms (`stieltjesTransformMultidim M₀ ![I, I] ≠ stieltjesTransformMultidim M₁
![I, I]`), even though on EVERY valid shifted diagonal `IsValidDiagShift jShift`, the 1D
sequence `shiftedDiagAssocSeq jShift s` is positive-definite Stieltjes and determinate (unique
1D representing measure, hence `¬ (Summable m_j ∧ Summable l_j)`). -/
theorem erratum_all_diags_determinate_two_measures :
    let mConst : ℕ → ℝ := fun j ↦ if j = 0 then 0 else (2 : ℝ) ^ (-(j : ℤ))
    let lConst : ℕ → ℝ := mConst
    let s_ind := inverseMomentSeq mConst lConst
    let s : (Fin 2 → ℕ) → ℝ := fun α ↦
      (if α 1 = 0 then s_ind (α 0) else 0) + ((α 0).factorial : ℝ) * ((α 1).factorial : ℝ)
    ∃ M₀ M₁ : Measure (Fin 2 → ℝ≥0), IsFiniteMeasure M₀ ∧ IsFiniteMeasure M₁ ∧ M₀ ≠ M₁ ∧
      HasFullMultidimMoments M₀ s ∧ HasFullMultidimMoments M₁ s ∧
      SolvesMultidimFullMP s (stieltjesTransformMultidim M₀) ∧
      SolvesMultidimFullMP s (stieltjesTransformMultidim M₁) ∧
      stieltjesTransformMultidim M₀ ![I, I] ≠ stieltjesTransformMultidim M₁ ![I, I] ∧
      ∀ jShift : Fin 2 → ℕ, IsValidDiagShift jShift →
        let sj := shiftedDiagAssocSeq jShift s
        (∀ m : ℕ, sj m = ((2 * m + jShift 0 + jShift 1).factorial : ℝ) +
          if m = 0 ∧ jShift 1 = 0 then s_ind (jShift 0) else 0) ∧
        IsPosDefStieltjesSeq sj ∧
        (∀ ν₁ ν₂ : Measure ℝ≥0, IsFiniteMeasure ν₁ → IsFiniteMeasure ν₂ →
          HasFullMoments1D ν₁ sj → HasFullMoments1D ν₂ sj → ν₁ = ν₂) ∧
        ¬ (Summable (fun k ↦ posDefAtomM sj (k + 1)) ∧
          Summable (fun k ↦ posDefAtomL sj (k + 1))) := by
  intro mConst lConst s_ind s; have hfin_e : IsFiniteMeasure exp1Measure := isFiniteMeasure_exp1
  obtain ⟨hs_ind, hm_atom_sum, hl_atom_sum⟩ := geomHalf_atoms_summable
  obtain ⟨_, _, hdistinct, _, _, _⟩ :=
    stieltjes_indeterminate_of_summable hs_ind hm_atom_sum hl_atom_sum
  obtain ⟨μ₀, μ₁, hfin₀, hfin₁, hmom₀, hmom₁, _, hmob, _, _⟩ :=
    hdistinct ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
      (Or.inr ⟨0, le_rfl, rfl⟩) (Or.inr ⟨1, zero_le_one, rfl⟩) (by simp)
  let ιAxis : ℝ≥0 → (Fin 2 → ℝ≥0) := fun t ↦ ![t, 0]
  let ιPair : ℝ≥0 × ℝ≥0 → (Fin 2 → ℝ≥0) := fun p ↦ ![p.1, p.2]
  have hιAxis : Measurable ιAxis := by fun_prop
  have hιPair : Measurable ιPair := by fun_prop
  let Mexp : Measure (Fin 2 → ℝ≥0) := Measure.map ιPair (exp1Measure.prod exp1Measure)
  let M₀ : Measure (Fin 2 → ℝ≥0) := Measure.map ιAxis μ₀ + Mexp
  let M₁ : Measure (Fin 2 → ℝ≥0) := Measure.map ιAxis μ₁ + Mexp
  have hmom_M : ∀ {μ : Measure ℝ≥0}, IsFiniteMeasure μ → HasFullMoments1D μ s_ind →
      HasFullMultidimMoments (Measure.map ιAxis μ + Mexp) s := by
    intro μ hfinμ hμ_mom; rw [hasFullMoments1D_iff] at hμ_mom; rw [hasFullMultidimMoments_iff]
    intro α
    have hm_cont : Continuous (fun t : Fin 2 → ℝ≥0 ↦ ∏ i : Fin 2, (t i : ℝ) ^ α i) := by
      fun_prop
    have hax_eq : (fun t : ℝ≥0 ↦ ∏ i : Fin 2, (ιAxis t i : ℝ) ^ α i) =
        fun t : ℝ≥0 ↦ if α 1 = 0 then (t : ℝ) ^ α 0 else 0 := by
      ext t; rw [Fin.prod_univ_two]; dsimp [ιAxis]; cases α 1 <;> simp
    have hpr_eq : (fun p : ℝ≥0 × ℝ≥0 ↦ ∏ i : Fin 2, (ιPair p i : ℝ) ^ α i) =
        fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) ^ α 0 * (p.2 : ℝ) ^ α 1 := by
      ext p; rw [Fin.prod_univ_two]; rfl
    have haxis_int : Integrable (fun t : Fin 2 → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i)
        (Measure.map ιAxis μ) := by
      rw [integrable_map_measure hm_cont.aestronglyMeasurable hιAxis.aemeasurable,
        show ((fun t : Fin 2 → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i) ∘ ιAxis) = _ from hax_eq]
      split_ifs; exacts [(hμ_mom (α 0)).1, integrable_zero _ _ _]
    have hpair_int : Integrable (fun t : Fin 2 → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i) Mexp := by
      rw [integrable_map_measure hm_cont.aestronglyMeasurable hιPair.aemeasurable,
        show ((fun t : Fin 2 → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i) ∘ ιPair) = _ from hpr_eq]
      exact (integrable_pow_exp1 (α 0)).mul_prod (integrable_pow_exp1 (α 1))
    refine ⟨haxis_int.add_measure hpair_int, ?_⟩
    rw [integral_add_measure haxis_int hpair_int,
      integral_map hιAxis.aemeasurable hm_cont.aestronglyMeasurable,
      integral_map hιPair.aemeasurable hm_cont.aestronglyMeasurable, hax_eq, hpr_eq,
      integral_prod_mul (f := fun t : ℝ≥0 ↦ (t : ℝ) ^ α 0) (g := fun t : ℝ≥0 ↦ (t : ℝ) ^ α 1),
      integral_pow_exp1, integral_pow_exp1]
    split_ifs <;> simp [s, *]
  have hM0_mom := hmom_M hfin₀ hmom₀; have hM1_mom := hmom_M hfin₁ hmom₁
  have hM_sol : ∀ {M : Measure (Fin 2 → ℝ≥0)}, IsFiniteMeasure M → HasFullMultidimMoments M s →
      SolvesMultidimFullMP s (stieltjesTransformMultidim M) := fun _ hMm ↦ by
    rw [solvesMultidimFullMP_iff]; intro ℓ
    exact solvesMultidimTruncatedMP_stieltjesTransformMultidim (by decide)
      (hasFullMultidimMoments_iff_forall_hasMultidimMomentsUpTo.mp hMm ℓ)
  have hzII : (![I, I] : Fin 2 → ℂ) ∈ multidimNontangentialSector 2 (Real.pi / 4) := by
    rw [mem_multidimNontangentialSector_iff]; intro i; rw [mem_nontangentialSector_iff]
    fin_cases i <;> simp [Complex.arg_I] <;> constructor <;> linarith [Real.pi_pos]
  have hst_ne :
      stieltjesTransformMultidim M₀ ![I, I] ≠ stieltjesTransformMultidim M₁ ![I, I] := by
    have hcont_ker : Continuous (fun t : Fin 2 → ℝ≥0 ↦
        (1 - ∑ i : Fin 2, ((t i : ℝ) : ℂ) / (![I, I] : Fin 2 → ℂ) i)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun t h0 ↦ by
        have hre := congrArg Complex.re h0
        rw [Fin.sum_univ_two] at hre; simp [Complex.div_I] at hre
    have hax_eq : ∀ μ : Measure ℝ≥0,
        ∫ t : Fin 2 → ℝ≥0, (1 - ∑ i : Fin 2, ((t i : ℝ) : ℂ) / (![I, I] : Fin 2 → ℂ) i)⁻¹
          ∂(Measure.map ιAxis μ) = (-I) * stieltjesTransform1D μ I := fun μ ↦ by
      rw [integral_map hιAxis.aemeasurable hcont_ker.aestronglyMeasurable,
        stieltjesTransform1D_apply, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
      rw [Fin.sum_univ_two]; dsimp only [ιAxis]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_zero,
        Complex.ofReal_zero, zero_div, add_zero]
      have htI : ((t : ℝ) : ℂ) - I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
      have h1I : 1 - ((t : ℝ) : ℂ) / I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp [Complex.div_I] at this
      rw [eq_mul_inv_iff_mul_eq₀ htI, inv_mul_eq_iff_eq_mul₀ h1I]; field_simp [I_ne_zero]; ring
    intro heq
    rw [stieltjesTransformMultidim_apply, stieltjesTransformMultidim_apply,
      show -(1 / ∏ i : Fin 2, (![I, I] : Fin 2 → ℂ) i) = 1 by
        rw [Fin.prod_univ_two]; simp [Complex.I_mul_I], one_mul, one_mul,
      integral_add_measure (integrable_multidimStieltjesKernel _ (by positivity) hzII)
        (integrable_multidimStieltjesKernel _ (by positivity) hzII),
      integral_add_measure (integrable_multidimStieltjesKernel _ (by positivity) hzII)
        (integrable_multidimStieltjesKernel _ (by positivity) hzII),
      hax_eq μ₀, hax_eq μ₁] at heq
    have hcoe : (stieltjesTransform1D μ₀ I : OnePoint ℂ) =
        (stieltjesTransform1D μ₁ I : OnePoint ℂ) :=
      congrArg (fun z : ℂ ↦ (z : OnePoint ℂ))
        (mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) (by linear_combination heq))
    have hI_ext : I ∈ TauCeti.extNonnegReals := TauCeti.mem_extNonnegReals_of_im_ne_zero (by simp)
    rw [← (hmob I hI_ext).1, ← (hmob I hI_ext).2] at hcoe
    have h01 := (mobiusAct_bijective (geomHalf_resolvent_det_ne_zero I)).1 hcoe; simp at h01
  refine ⟨M₀, M₁, inferInstance, inferInstance, fun heq ↦ hst_ne (by rw [heq]),
    hM0_mom, hM1_mom, hM_sol inferInstance hM0_mom, hM_sol inferInstance hM1_mom, hst_ne, ?_⟩
  intro jShift _ sj; set J : ℕ := jShift 0 + jShift 1
  have hsj_formula : ∀ m : ℕ, sj m = ((2 * m + J).factorial : ℝ) +
      if m = 0 ∧ jShift 1 = 0 then s_ind (jShift 0) else 0 := fun m ↦ by
    dsimp only [sj]; rw [shiftedDiagAssocSeq_def]; dsimp only [s]
    have hsum_idx : (jShift 0 + m) + (jShift 1 + m) = 2 * m + J := by dsimp [J]; omega
    have hmult_two : Nat.multinomial Finset.univ (fun k : Fin 2 ↦ jShift k + m) =
        (2 * m + J).factorial / ((jShift 0 + m).factorial * (jShift 1 + m).factorial) := by
      rw [show (fun k : Fin 2 ↦ jShift k + m) = ![jShift 0 + m, jShift 1 + m] by
        ext k; fin_cases k <;> rfl, Nat.multinomial_univ_two, hsum_idx]
    rw [mul_add, show (Nat.multinomial Finset.univ (fun k : Fin 2 ↦ jShift k + m) : ℝ) *
        (((jShift 0 + m).factorial : ℝ) * ((jShift 1 + m).factorial : ℝ)) =
        ((2 * m + J).factorial : ℝ) from by
      rw [hmult_two]; exact_mod_cast Nat.div_mul_cancel
        (hsum_idx ▸ Nat.factorial_mul_factorial_dvd_factorial_add _ _), add_comm]
    congr 1; by_cases hm0 : m = 0 ∧ jShift 1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦
          absurd (Nat.add_eq_zero_iff.mpr ⟨hm0.2, hm0.1⟩ : (jShift 1 + m) = 0) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hmult_two,
        show J = jShift 0 + jShift 1 from rfl, hm0.1, hm0.2]
      simp [Nat.div_self (Nat.factorial_pos _)]
    · have hjne : (fun k : Fin 2 ↦ jShift k + m) 1 ≠ 0 := by dsimp; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjne, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
  have hs_ind_nonneg : 0 ≤ s_ind (jShift 0) := by
    dsimp only [s_ind]; change 0 ≤ inverseMomentSeq geomHalfSeq geomHalfSeq (jShift 0)
    rw [hasFullMoments1D_iff] at hmom₀; rw [← (hmom₀ (jShift 0)).2]
    exact integral_nonneg fun t ↦ pow_nonneg t.coe_nonneg _
  let c : ℝ := if jShift 1 = 0 then s_ind (jShift 0) else 0
  have hc_nonneg : 0 ≤ c := by dsimp [c]; split_ifs; exacts [hs_ind_nonneg, le_rfl]
  have hsj_c : ∀ m : ℕ, sj m = ((2 * m + J).factorial : ℝ) + if m = 0 then c else 0 := fun m ↦ by
    rw [hsj_formula m]; rcases m with _ | m <;> simp [c]
  let ρ₀ : Measure ℝ≥0 :=
    (exp1Measure.withDensity (fun t : ℝ≥0 ↦ ((t ^ J : ℝ≥0) : ℝ≥0∞))).map (fun t ↦ t ^ 2)
  let ρ : Measure ℝ≥0 := ρ₀ + ENNReal.ofReal c • Measure.dirac (0 : ℝ≥0)
  have hdens_meas : Measurable (fun t : ℝ≥0 ↦ t ^ J) := by fun_prop
  have hsq_meas : Measurable (fun t : ℝ≥0 ↦ t ^ 2) := by fun_prop
  have hρ₀_mom : HasFullMoments1D ρ₀ (fun m ↦ ((2 * m + J).factorial : ℝ)) := by
    rw [hasFullMoments1D_iff]; intro m
    have heq : (fun t : ℝ≥0 ↦ (t ^ J : ℝ≥0) • ((t ^ 2 : ℝ≥0) : ℝ) ^ m) =
        fun t : ℝ≥0 ↦ (t : ℝ) ^ (2 * m + J) := by
      ext t; rw [NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, NNReal.coe_pow, ← pow_mul,
        ← pow_add]; congr 1; omega
    have hm_cont : Continuous (fun u : ℝ≥0 ↦ (u : ℝ) ^ m) := by fun_prop
    refine ⟨(integrable_map_measure hm_cont.aestronglyMeasurable hsq_meas.aemeasurable).mpr <|
      (integrable_withDensity_iff_integrable_smul hdens_meas).mpr <|
        by simpa only [Function.comp_apply, heq] using integrable_pow_exp1 (2 * m + J), ?_⟩
    rw [integral_map hsq_meas.aemeasurable hm_cont.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hdens_meas, heq, integral_pow_exp1 (2 * m + J)]
  have hfin_ρ₀ := isFiniteMeasure_of_hasFullMoments1D hρ₀_mom
  have hρ_mom : HasFullMoments1D ρ sj := by
    rw [hasFullMoments1D_iff] at hρ₀_mom ⊢; intro m
    have hdir_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ m)
        (ENNReal.ofReal c • Measure.dirac (0 : ℝ≥0)) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    refine ⟨(hρ₀_mom m).1.add_measure hdir_int, ?_⟩
    rw [integral_add_measure (hρ₀_mom m).1 hdir_int, (hρ₀_mom m).2, integral_smul_measure,
      integral_dirac' _ _ (Continuous.stronglyMeasurable (by fun_prop)),
      ENNReal.toReal_ofReal hc_nonneg, hsj_c m]
    rcases m with _ | m <;> simp
  have hfin_ρ := isFiniteMeasure_of_hasFullMoments1D hρ_mom
  have hsj_pos : IsPosDefStieltjesSeq sj := posDef_of_exp1_density hρ_mom J fun P k ↦ by
    have hint_ρ₀ : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ k * (P.eval (u : ℝ)) ^ 2) ρ₀ := by
      simp_rw [show ∀ x : ℝ, x ^ k * (P.eval x) ^ 2 = (Polynomial.X ^ k * P ^ 2).eval x from
        fun x ↦ by simp, Polynomial.eval_eq_sum_range]
      exact integrable_finsetSum _ fun d _ ↦ ((hasFullMoments1D_iff.mp hρ₀_mom d).1).const_mul _
    have hle_ρ : ∫ u : ℝ≥0, (u : ℝ) ^ k * (P.eval (u : ℝ)) ^ 2 ∂ρ₀ ≤
        ∫ u : ℝ≥0, (u : ℝ) ^ k * (P.eval (u : ℝ)) ^ 2 ∂ρ := by
      rw [show ρ = ρ₀ + ENNReal.ofReal c • Measure.dirac (0 : ℝ≥0) from rfl,
        integral_add_measure hint_ρ₀
          ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
      exact le_add_of_nonneg_right
        (integral_nonneg fun u ↦ mul_nonneg (pow_nonneg u.coe_nonneg k) (sq_nonneg _))
    have heq_int : ∫ u : ℝ≥0, (u : ℝ) ^ k * (P.eval (u : ℝ)) ^ 2 ∂ρ₀ =
        ∫ t : ℝ≥0, (t : ℝ) ^ (2 * k + J) * (P.eval ((t : ℝ) ^ 2)) ^ 2 ∂exp1Measure := by
      rw [integral_map hsq_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
        integral_withDensity_eq_integral_smul hdens_meas]
      congr 1; ext t; rw [NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, NNReal.coe_pow, ← pow_mul,
        mul_comm 2 k, pow_add]; ring
    exact heq_int ▸ hle_ρ
  have huniq := unique_stieltjes_of_factorial_add_const J hc_nonneg hsj_c
  refine ⟨fun m ↦ by simpa [J, add_assoc] using hsj_formula m, hsj_pos, huniq, fun ⟨hm, hl⟩ ↦ ?_⟩
  obtain ⟨ν₁, ν₂, _, _, _, _, hne⟩ := (stieltjes_1D_indeterminate_iff hsj_pos).mpr ⟨hm, hl⟩
  exact hne (huniq ν₁ ν₂ inferInstance inferInstance ‹_› ‹_›)

/-- **(7d) Function-space non-uniqueness in `SolvesMultidimFullMP`**: for every `n ≥ 1`, `s`,
and solution `F` of `SolvesMultidimFullMP s F`, adding `z ↦ Complex.exp (I * ∑ i, z i)`
produces a distinct solution `F' ≠ F` of `SolvesMultidimFullMP s`. -/
theorem erratum_multidimFullMP_function_nonuniqueness {n : ℕ} (hn : 1 ≤ n)
    {s : (Fin n → ℕ) → ℝ} {F : (Fin n → ℂ) → ℂ} (hF : SolvesMultidimFullMP s F) :
    let G : (Fin n → ℂ) → ℂ := fun z ↦ F z + Complex.exp (I * ∑ i : Fin n, z i)
    SolvesMultidimFullMP s G ∧ ∀ z : Fin n → ℂ, G z ≠ F z := by
  intro G; rw [solvesMultidimFullMP_iff] at hF ⊢
  refine ⟨fun ℓ ↦ ?_, fun z h ↦ Complex.exp_ne_zero (I * ∑ i, z i) (by linear_combination h)⟩
  rw [solvesMultidimTruncatedMP_iff]; intro ε ⟨hε0, hεpi⟩
  let ℱ := multidimNontangentialFilter n ε
  have hFℓ := (solvesMultidimTruncatedMP_iff.mp (hF ℓ)) ε ⟨hε0, hεpi⟩
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  let i₀ : Fin n := ⟨0, hn⟩; let α₀ : Fin n → ℕ := fun i ↦ if i = i₀ then ℓ else 0
  have hα₀_mem : α₀ ∈ multiIndicesOfDeg n ℓ := by
    rw [mem_multiIndicesOfDeg_iff, Finset.sum_eq_single i₀]
    exacts [by simp [α₀], fun i _ hi ↦ by simp [α₀, hi], fun h ↦ absurd (Finset.mem_univ i₀) h]
  let C : ℝ := ((ℓ + 2).factorial : ℝ) / (Real.sin ε) ^ (ℓ + 2) * (2 / (Real.sin ε) ^ 2) ^ (n - 1)
  have hexp_o : (fun z : Fin n → ℂ ↦ Complex.exp (I * ∑ i : Fin n, z i)) =o[ℱ]
      (multidimNormScale ℓ) := by
    rw [isLittleO_iff]; intro c hc
    have hw_all : ∀ᶠ z in ℱ, ∀ i : Fin n, 1 ≤ ‖z i‖ := eventually_all.mpr fun i ↦
      (tendsto_norm_coord_multidimNontangentialFilter ε i).eventually (eventually_ge_atTop 1)
    filter_upwards [eventually_mem_multidimNontangentialSector n ε, hw_all,
      (tendsto_norm_coord_multidimNontangentialFilter ε i₀).eventually
        (eventually_ge_atTop (max 1 (C / c)))] with z hz hz1 hz0_ge
    rw [mem_multidimNontangentialSector_iff] at hz
    have hexp_le : ∀ (i : Fin n) (k : ℕ), Real.exp (-Real.sin ε * ‖z i‖) ≤
        (k.factorial : ℝ) / (Real.sin ε) ^ k * (1 / ‖z i‖ ^ k) := fun i k ↦ by
      have hzi_pos : 0 < ‖z i‖ := lt_of_lt_of_le zero_lt_one (hz1 i)
      rw [neg_mul, Real.exp_neg]
      refine (inv_anti₀ (by positivity)
        (Real.pow_div_factorial_le_exp _ (mul_nonneg hsin_pos.le hzi_pos.le) k)).trans_eq ?_
      rw [inv_div, mul_pow]; field_simp [(pow_pos hsin_pos k).ne', (pow_pos hzi_pos k).ne']
    have hnorm_exp : ‖Complex.exp (I * ∑ i : Fin n, z i)‖ ≤
        ∏ i : Fin n, Real.exp (-Real.sin ε * ‖z i‖) := by
      rw [Complex.norm_exp, show (I * ∑ i : Fin n, z i).re = -∑ i : Fin n, (z i).im by
        simp [Complex.mul_re, Complex.im_sum], ← Finset.sum_neg_distrib, ← Real.exp_sum]
      exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ ↦ by
        linarith [(mem_nontangentialSector_iff_norm_mul_sin_lt_im hε0 hεpi).mp (hz i)])
    have hrest_bd : (∏ i ∈ Finset.univ.erase i₀, Real.exp (-Real.sin ε * ‖z i‖)) ≤
        (2 / (Real.sin ε) ^ 2) ^ (n - 1) * ∏ i ∈ Finset.univ.erase i₀, (1 / ‖z i‖) := by
      calc ∏ i ∈ Finset.univ.erase i₀, Real.exp (-Real.sin ε * ‖z i‖)
          ≤ ∏ i ∈ Finset.univ.erase i₀, ((2 / (Real.sin ε) ^ 2) * (1 / ‖z i‖)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ by
              have h2 := hexp_le i 2
              rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at h2
              have hpow_le : 1 / ‖z i‖ ^ 2 ≤ 1 / ‖z i‖ := by
                rw [sq]; exact one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (hz1 i))
                  (le_mul_of_one_le_right (norm_nonneg _) (hz1 i))
              exact h2.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        _ = (2 / (Real.sin ε) ^ 2) ^ (n - 1) * ∏ i ∈ Finset.univ.erase i₀, (1 / ‖z i‖) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hscale_lb : (1 / ‖z i₀‖ ^ (ℓ + 1)) * ∏ i ∈ Finset.univ.erase i₀, (1 / ‖z i‖) ≤
        multidimNormScale ℓ z := by
      rw [← show (1 / ∏ i : Fin n, ‖z i‖ ^ (α₀ i + 1)) =
            (1 / ‖z i₀‖ ^ (ℓ + 1)) * ∏ i ∈ Finset.univ.erase i₀, (1 / ‖z i‖) by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), one_div, mul_inv,
            ← Finset.prod_inv_distrib]
          simp only [α₀, ↓reduceIte, one_div]; congr 1
          exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1],
        multidimNormScale_def]
      exact Finset.single_le_sum (f := fun α ↦ 1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1))
        (fun _ _ ↦ by positivity) hα₀_mem
    have hC_inv : C / ‖z i₀‖ ≤ c := (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hz1 i₀))).mpr <| by
      rw [mul_comm]; exact (div_le_iff₀ hc).mp (le_trans (le_max_right _ _) hz0_ge)
    rw [Real.norm_of_nonneg (multidimNormScale_nonneg ℓ z)]
    calc ‖Complex.exp (I * ∑ i : Fin n, z i)‖
        ≤ Real.exp (-Real.sin ε * ‖z i₀‖) *
            ∏ i ∈ Finset.univ.erase i₀, Real.exp (-Real.sin ε * ‖z i‖) :=
          hnorm_exp.trans_eq (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      _ ≤ (((ℓ + 2).factorial : ℝ) / (Real.sin ε) ^ (ℓ + 2) * (1 / ‖z i₀‖ ^ (ℓ + 2))) *
            ((2 / (Real.sin ε) ^ 2) ^ (n - 1) * ∏ i ∈ Finset.univ.erase i₀, (1 / ‖z i‖)) :=
          mul_le_mul (hexp_le i₀ (ℓ + 2)) hrest_bd
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (by positivity)
      _ = (C / ‖z i₀‖) * ((1 / ‖z i₀‖ ^ (ℓ + 1)) * ∏ i ∈ Finset.univ.erase i₀, (1 / ‖z i‖)) := by
          rw [pow_succ' ‖z i₀‖ (ℓ + 1)]; dsimp only [C]; ring
      _ ≤ c * multidimNormScale ℓ z := mul_le_mul hC_inv hscale_lb (by positivity) hc.le
  refine (hFℓ.add hexp_o).congr_left fun z ↦ ?_; dsimp only [G]; ring

/-- **(7e) Product sector hits `(0, ∞)` for `n ≥ 3`**: if `3 ≤ n` and `0 < ε` with
`ε < min (2 * π / n) (π - 2 * π / n)`, there exists `z ∈ multidimNontangentialSector n ε` with
`∏ i, z i = (1 : ℂ)` (and a ray `r ↦ (r : ℂ) * exp (I * 2π / n)` with `∏ i, z_r i = r ^ n > 0`
tending to `∞`). -/
theorem erratum_prod_sector_hits_pos_real {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε_lt : ε < min (2 * Real.pi / n) (Real.pi - 2 * Real.pi / n)) :
    let u : ℂ := Complex.exp (I * ((2 * Real.pi / n : ℝ) : ℂ))
    let ray : ℝ → (Fin n → ℂ) := fun r _ ↦ (r : ℂ) * u
    ε ∈ Ioo 0 (Real.pi / 2) ∧ (multidimNontangentialFilter n ε).NeBot ∧
      (∀ r : ℝ, 0 < r → ray r ∈ multidimNontangentialSector n ε ∧
        ∏ i, ray r i = ((r ^ n : ℝ) : ℂ) ∧ ∏ i, ray r i ∉ TauCeti.extNonnegReals) ∧
      ray 1 ∈ multidimNontangentialSector n ε ∧ ∏ i, ray 1 i = (1 : ℂ) := by
  intro u ray; have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ_pos : 0 < 2 * Real.pi / n := by positivity
  have hθ_lt_pi : 2 * Real.pi / n < Real.pi := by rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hε_pi : ε < Real.pi / 2 := by
    linarith [lt_of_lt_of_le hε_lt (min_le_left (2 * Real.pi / n) (Real.pi - 2 * Real.pi / n)),
      lt_of_lt_of_le hε_lt (min_le_right (2 * Real.pi / n) (Real.pi - 2 * Real.pi / n))]
  have hu_arg : u.arg = 2 * Real.pi / n := by
    rw [show u = Complex.cos ((2 * Real.pi / n : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi / n : ℝ) : ℂ) * I by
      dsimp [u]; rw [mul_comm I _, Complex.exp_mul_I]]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, hθ_pos], hθ_lt_pi.le⟩
  have hray_mem : ∀ r : ℝ, 0 < r → ray r ∈ multidimNontangentialSector n ε := fun r hr ↦ by
    rw [mem_multidimNontangentialSector_iff]; intro i; rw [mem_nontangentialSector_iff]
    dsimp only [ray]; rw [Complex.arg_real_mul u hr, hu_arg]
    exact ⟨lt_of_lt_of_le hε_lt (min_le_left _ _),
      by linarith [lt_of_lt_of_le hε_lt (min_le_right _ _)]⟩
  have hray_prod : ∀ r : ℝ, ∏ i : Fin n, ray r i = ((r ^ n : ℝ) : ℂ) := fun r ↦ by
    dsimp only [ray]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    have hu_pow : u ^ n = 1 := by
      dsimp only [u]; rw [← Complex.exp_nat_mul]
      rw [show (n : ℂ) * (I * ((2 * Real.pi / n : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) * I by
        push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)], Complex.exp_two_pi_mul_I]
    rw [hu_pow, mul_one]; norm_cast
  refine ⟨⟨hε0, hε_pi⟩, multidimNontangentialFilter_neBot hε0 hε_pi,
    fun r hr ↦ ⟨hray_mem r hr, hray_prod r, ?_⟩, hray_mem 1 one_pos, ?_⟩
  · rw [hray_prod r, TauCeti.mem_extNonnegReals_iff, Complex.ofReal_re, Complex.ofReal_im]
    rintro (hlt | hne); exacts [absurd hlt (not_lt_of_ge (pow_nonneg hr.le n)), hne rfl]
  · simpa using hray_prod 1

end Papers.arxiv_2501_05853

end
end
