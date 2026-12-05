module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import PaperLib.Probability.CoveringHittingTimes.MonotoneFamily
public import Papers.arxiv_2501_12274.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Expected Random Access Hitting Time Formula, Identity Baseline, and Code Example

Formalizes the subset-counting formulas for expected random-access reads (Lemma 1, and its
complementary non-recovery `β`-form), the identity-code
and square full-rank baseline `E[τ_i(I_k)] = k` and `T_q(k, k) = k`, and the `2 × 5` generator
matrix of Example 1 achieving `T_max(G) = 23 / 12 < 2` from Section 2
(`Preliminaries`) of Boruchovsky et al., "Making It to First: The Random Access Problem in DNA
Storage" (`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_12274.tauMatrix_eq_familyHittingTime`,
  `Papers.arxiv_2501_12274.iidColMeasure_eq_iidUniformMeasure`,
  `Papers.arxiv_2501_12274.tauExpMatrix_eq_lintegral_familyHittingTime`:
  bridge from matrix column-sampling stopping times to `MeasureTheory.familyHittingTime`.
* `Papers.arxiv_2501_12274.toReal_tauExpMatrix_eq_harmonic_sub_sum_alpha`,
  `Papers.arxiv_2501_12274.toReal_tauExpMatrix_eq_harmonic_sub_sum_Icc_alpha`,
  `Papers.arxiv_2501_12274.tauExpMatrix_eq_ofReal_harmonic_sub_sum_alpha`:
  recovery-count (`α_i^s(G)`) harmonic subtraction formula for `E[τ_i(G)]`.
* `Papers.arxiv_2501_12274.toReal_tauExpMatrix_eq_one_add_sum_beta`,
  `Papers.arxiv_2501_12274.tauExpMatrix_eq_ofReal_one_add_sum_beta`,
  `Papers.arxiv_2501_12274.toReal_tauExpMatrix_eq_sum_nonRecovery_subsets`,
  `Papers.arxiv_2501_12274.toReal_TmaxMatrix_eq_sup`:
  non-recovery (`β_i^s(G)`), subset-sum, and finite-supremum expectation identities.
* `Papers.arxiv_2501_12274.tauExpMatrix_one`,
  `Papers.arxiv_2501_12274.TmaxMatrix_one`,
  `Papers.arxiv_2501_12274.natCast_le_TmaxMatrix_of_rank_eq`,
  `Papers.arxiv_2501_12274.TqnField_self`,
  `Papers.arxiv_2501_12274.Tqn_self_eq`:
  identity-matrix random access expectation `k` and `T_q(k, k) = k`.
* `Papers.arxiv_2501_12274.example1Matrix`,
  `Papers.arxiv_2501_12274.TmaxMatrix_example1Matrix`,
  `Papers.arxiv_2501_12274.TmaxMatrix_example1Matrix_lt_two`,
  `Papers.arxiv_2501_12274.Tqn_five_two_lt_two`:
  explicit `2 × 5` generator matrix achieving `23 / 12 < 2` over any field.
-/

public section

namespace Papers.arxiv_2501_12274

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Bridge to monotone set-family hitting times -/

/-- The column-recovery stopping time `tauMatrix G i` coincides with
`MeasureTheory.familyHittingTime` for `recoveryFamilyMatrix G i`. -/
theorem tauMatrix_eq_familyHittingTime {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    tauMatrix G i = MeasureTheory.familyHittingTime (recoveryFamilyMatrix G i) := by
  ext ω
  rw [tauMatrix_def, MeasureTheory.familyHittingTime_def]
  simp only [MeasureTheory.prefixFinset_def]

/-- For positive block length `n`, `iidColMeasure n` coincides with
`MeasureTheory.iidUniformMeasure (Fin n)`. -/
theorem iidColMeasure_eq_iidUniformMeasure (n : ℕ) [NeZero n] :
    iidColMeasure n = MeasureTheory.iidUniformMeasure (Fin n) := by
  rw [iidColMeasure_def, MeasureTheory.iidUniformMeasure_def]

/-- For positive block length `n`, `tauExpMatrix G i` equals the Lebesgue integral of
`MeasureTheory.familyHittingTime (recoveryFamilyMatrix G i)` under
`MeasureTheory.iidUniformMeasure (Fin n)`. -/
theorem tauExpMatrix_eq_lintegral_familyHittingTime {F : Type*} [Field F] {k n : ℕ}
    [NeZero n] (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    tauExpMatrix G i =
      ∫⁻ ω, ENat.toENNReal (MeasureTheory.familyHittingTime (recoveryFamilyMatrix G i) ω)
        ∂MeasureTheory.iidUniformMeasure (Fin n) := by
  rw [tauExpMatrix_eq_of_pos (NeZero.pos n), tauMatrix_eq_familyHittingTime,
    iidColMeasure_eq_iidUniformMeasure]

private lemma width_pos_of_rank_eq {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
  have hzero : G.rank = 0 := by
    rw [Matrix.rank_eq_finrank_span_cols, Set.range_eq_empty, Submodule.span_empty, finrank_bot]
  exact (Fin.pos i).ne' (hG.symm.trans hzero)

private lemma Ico_one_eq_Icc_sub_one (n : ℕ) : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
  ext s
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-! ### Lemma 1: Recovery-count (`α`) and non-recovery-count (`β`) expectation formulas -/

/-- Subset-level non-recovery formula for the expected number of column draws `tauExpMatrix G i`
of a full-rank `k × n` generator matrix `G`. -/
theorem toReal_tauExpMatrix_eq_sum_nonRecovery_subsets {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k)
    [DecidablePred fun S : Finset (Fin n) ↦ S ∉ recoveryFamilyMatrix G i] :
    (tauExpMatrix G i).toReal =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S ∉ recoveryFamilyMatrix G i),
        (((n - 1).choose S.card : ℝ))⁻¹ := by
  have hn : 0 < n := width_pos_of_rank_eq hG i
  have : NeZero n := ⟨hn.ne'⟩
  rw [tauExpMatrix_eq_lintegral_familyHittingTime G i]
  let _ : DecidablePred (· ∈ recoveryFamilyMatrix G i) :=
    Classical.decPred (· ∈ recoveryFamilyMatrix G i)
  rw [MeasureTheory.toReal_lintegral_familyHittingTime_eq_sum_filter
    (isUpperSet_recoveryFamilyMatrix G i) (univ_mem_recoveryFamilyMatrix_of_rank_eq hG i)]
  rw [Fintype.card_fin]
  congr 1
  ext S
  simp

/-- Positive-cardinality non-recovery (`β_i^s(G)`) formula for `(tauExpMatrix G i).toReal` when
`G` has full row rank `k`. -/
theorem toReal_tauExpMatrix_eq_one_add_sum_beta {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    (tauExpMatrix G i).toReal =
      1 + ∑ s ∈ Finset.Ico 1 n, (betaCount G i s : ℝ) / ((n - 1).choose s : ℝ) := by
  classical
  have hn : 0 < n := width_pos_of_rank_eq hG i
  have : NeZero n := ⟨hn.ne'⟩
  rw [tauExpMatrix_eq_lintegral_familyHittingTime G i,
    MeasureTheory.toReal_lintegral_familyHittingTime_eq_one_add_sum_nonRecovery
      (isUpperSet_recoveryFamilyMatrix G i)
      (univ_mem_recoveryFamilyMatrix_of_rank_eq hG i)
      (empty_notMem_recoveryFamilyMatrix G i),
    Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← betaCount_eq_card_filter]

/-- Closed-interval (`1 ≤ s ≤ n - 1`) form of the non-recovery (`β_i^s(G)`) formula for
`(tauExpMatrix G i).toReal`. -/
theorem toReal_tauExpMatrix_eq_one_add_sum_Icc_beta {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    (tauExpMatrix G i).toReal =
      1 + ∑ s ∈ Finset.Icc 1 (n - 1), (betaCount G i s : ℝ) / ((n - 1).choose s : ℝ) := by
  rw [← Ico_one_eq_Icc_sub_one, toReal_tauExpMatrix_eq_one_add_sum_beta hG i]

/-- Extended nonnegative real form of the non-recovery (`β_i^s(G)`) expectation formula for
`tauExpMatrix G i`. -/
theorem tauExpMatrix_eq_ofReal_one_add_sum_beta {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    tauExpMatrix G i =
      ENNReal.ofReal
        (1 + ∑ s ∈ Finset.Ico 1 n, (betaCount G i s : ℝ) / ((n - 1).choose s : ℝ)) := by
  rw [← toReal_tauExpMatrix_eq_one_add_sum_beta hG i,
    ENNReal.ofReal_toReal (tauExpMatrix_ne_top_of_rank_eq hG i)]

/-- Closed-interval (`1 ≤ s ≤ n - 1`) `ℝ≥0∞` form of the non-recovery (`β_i^s(G)`) expectation
formula for `tauExpMatrix G i`. -/
theorem tauExpMatrix_eq_ofReal_one_add_sum_Icc_beta {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    tauExpMatrix G i =
      ENNReal.ofReal
        (1 + ∑ s ∈ Finset.Icc 1 (n - 1), (betaCount G i s : ℝ) / ((n - 1).choose s : ℝ)) := by
  rw [← Ico_one_eq_Icc_sub_one, tauExpMatrix_eq_ofReal_one_add_sum_beta hG i]

/-- Harmonic subtraction formula expressing `(tauExpMatrix G i).toReal` in terms of the recovery
subset counts `alphaCount G i s` for a full-rank `k × n` matrix `G`. -/
theorem toReal_tauExpMatrix_eq_harmonic_sub_sum_alpha {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    (tauExpMatrix G i).toReal =
      (n : ℝ) * (harmonic n : ℝ) -
        ∑ s ∈ Finset.Ico 1 n, (alphaCount G i s : ℝ) / ((n - 1).choose s : ℝ) := by
  classical
  have hn : 0 < n := width_pos_of_rank_eq hG i
  have : NeZero n := ⟨hn.ne'⟩
  rw [tauExpMatrix_eq_lintegral_familyHittingTime G i,
    MeasureTheory.toReal_lintegral_familyHittingTime_eq_harmonic_sub_sum_recovery
      (isUpperSet_recoveryFamilyMatrix G i)
      (univ_mem_recoveryFamilyMatrix_of_rank_eq hG i)
      (empty_notMem_recoveryFamilyMatrix G i),
    Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← alphaCount_eq_card_filter]

/-- Closed-interval (`1 ≤ s ≤ n - 1`) form of the harmonic subtraction formula for
`(tauExpMatrix G i).toReal`. -/
theorem toReal_tauExpMatrix_eq_harmonic_sub_sum_Icc_alpha {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    (tauExpMatrix G i).toReal =
      (n : ℝ) * (harmonic n : ℝ) -
        ∑ s ∈ Finset.Icc 1 (n - 1), (alphaCount G i s : ℝ) / ((n - 1).choose s : ℝ) := by
  rw [← Ico_one_eq_Icc_sub_one, toReal_tauExpMatrix_eq_harmonic_sub_sum_alpha hG i]

/-- Extended nonnegative real form of the harmonic subtraction formula for `tauExpMatrix G i`. -/
theorem tauExpMatrix_eq_ofReal_harmonic_sub_sum_alpha {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    tauExpMatrix G i =
      ENNReal.ofReal
        ((n : ℝ) * (harmonic n : ℝ) -
          ∑ s ∈ Finset.Ico 1 n, (alphaCount G i s : ℝ) / ((n - 1).choose s : ℝ)) := by
  rw [← toReal_tauExpMatrix_eq_harmonic_sub_sum_alpha hG i,
    ENNReal.ofReal_toReal (tauExpMatrix_ne_top_of_rank_eq hG i)]

/-- Closed-interval (`1 ≤ s ≤ n - 1`) `ℝ≥0∞` form of the harmonic subtraction formula for
`tauExpMatrix G i`. -/
theorem tauExpMatrix_eq_ofReal_harmonic_sub_sum_Icc_alpha {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    tauExpMatrix G i =
      ENNReal.ofReal
        ((n : ℝ) * (harmonic n : ℝ) -
          ∑ s ∈ Finset.Icc 1 (n - 1), (alphaCount G i s : ℝ) / ((n - 1).choose s : ℝ)) := by
  rw [← Ico_one_eq_Icc_sub_one, tauExpMatrix_eq_ofReal_harmonic_sub_sum_alpha hG i]

/-- For positive `k` and a full-rank `k × n` matrix `G`, the real worst-case expectation
`(TmaxMatrix G).toReal` equals the finite supremum of `(tauExpMatrix G i).toReal` over `Fin k`. -/
theorem toReal_TmaxMatrix_eq_sup {F : Type*} [Field F] {k n : ℕ} [NeZero k]
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) :
    (TmaxMatrix G).toReal =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ (tauExpMatrix G i).toReal) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ (tauExpMatrix G i).toReal)
  apply le_antisymm
  · have hM_nonneg : 0 ≤ M := by
      have hi₀ : (0 : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      exact ENNReal.toReal_nonneg.trans
        (Finset.le_sup' (fun i : Fin k ↦ (tauExpMatrix G i).toReal) hi₀)
    have hle : TmaxMatrix G ≤ ENNReal.ofReal M := by
      rw [TmaxMatrix_le_iff]
      intro i
      rw [← ENNReal.ofReal_toReal (tauExpMatrix_ne_top_of_rank_eq hG i)]
      exact ENNReal.ofReal_le_ofReal
        (Finset.le_sup' (fun j : Fin k ↦ (tauExpMatrix G j).toReal) (Finset.mem_univ i))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM_nonneg)
  · rw [Finset.sup'_le_iff]
    intro i _
    exact ENNReal.toReal_mono (TmaxMatrix_ne_top_of_rank_eq hG) (tauExpMatrix_le_TmaxMatrix G i)

/-- Explicit `1 ≤ k` variant of `toReal_TmaxMatrix_eq_sup`. -/
theorem toReal_TmaxMatrix_eq_sup_of_one_le {F : Type*} [Field F] {k n : ℕ} (hk : 1 ≤ k)
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) :
    (TmaxMatrix G).toReal =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        (fun i : Fin k ↦ (tauExpMatrix G i).toReal) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  exact toReal_TmaxMatrix_eq_sup hG

/-! ### Identity code baseline and square full-rank optimality (`T_q(k, k) = k`) -/

private lemma col_one_eq_single {F : Type*} [Field F] {k : ℕ} (j : Fin k) :
    (1 : Matrix (Fin k) (Fin k) F).col j = Pi.single j 1 := by
  ext r
  simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

private lemma apply_eq_zero_of_mem_span_single_image {F : Type*} [Field F] {k : ℕ}
    {S : Finset (Fin k)} {j₀ : Fin k} (hj₀ : j₀ ∉ S) {v : Fin k → F}
    (hv : v ∈ Submodule.span F ((fun j : Fin k ↦ (Pi.single j (1 : F) : Fin k → F)) ''
      (S : Set (Fin k)))) :
    v j₀ = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, hj, rfl⟩
    have hne : j ≠ j₀ := fun hEq ↦ hj₀ (hEq ▸ hj)
    simp [hne.symm]
  · rfl
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

/-- For the `k × k` identity matrix, a subset `S` of column indices recovers the `i`-th standard
basis vector if and only if `i ∈ S`. -/
theorem mem_recoveryFamilyMatrix_one {F : Type*} [Field F] {k : ℕ}
    (i : Fin k) (S : Finset (Fin k)) :
    S ∈ recoveryFamilyMatrix (1 : Matrix (Fin k) (Fin k) F) i ↔ i ∈ S := by
  rw [mem_recoveryFamilyMatrix]
  have himg : (1 : Matrix (Fin k) (Fin k) F).col '' (S : Set (Fin k)) =
      (fun j : Fin k ↦ (Pi.single j (1 : F) : Fin k → F)) '' (S : Set (Fin k)) := by
    ext v
    simp [col_one_eq_single]
  rw [himg]
  constructor
  · intro hmem
    by_contra hi
    have h0 := apply_eq_zero_of_mem_span_single_image hi hmem
    simp at h0
  · intro hi
    exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- For the `k × k` identity matrix, the number of `s`-subsets failing to recover strand `i`
equals `(k - 1).choose s`. -/
@[simp]
theorem betaCount_one {F : Type*} [Field F] {k : ℕ} (i : Fin k) (s : ℕ) :
    betaCount (1 : Matrix (Fin k) (Fin k) F) i s = (k - 1).choose s := by
  classical
  rw [betaCount_eq_card_powersetCard]
  have hfil : ((Finset.powersetCard s (Finset.univ : Finset (Fin k))).filter
        (· ∉ recoveryFamilyMatrix (1 : Matrix (Fin k) (Fin k) F) i)) =
      Finset.powersetCard s ((Finset.univ : Finset (Fin k)).erase i) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      mem_recoveryFamilyMatrix_one, Finset.subset_erase, and_comm]
  rw [hfil, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]

/-- For the `k × k` identity matrix and `1 ≤ s`, the number of `s`-subsets recovering strand `i`
equals `(k - 1).choose (s - 1)`. -/
theorem alphaCount_one_of_pos {F : Type*} [Field F] {k : ℕ} (i : Fin k) {s : ℕ} (hs : 1 ≤ s) :
    alphaCount (1 : Matrix (Fin k) (Fin k) F) i s = (k - 1).choose (s - 1) := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos i)
  have hadd := alphaCount_add_betaCount (1 : Matrix (Fin k) (Fin k) F) i s
  rw [betaCount_one] at hadd
  have hpascal : (k - 1).choose (s - 1) + (k - 1).choose s = k.choose s := by
    cases k with
    | zero => omega
    | succ m =>
      cases s with
      | zero => omega
      | succ t =>
        simpa [Nat.succ_sub_one, Nat.add_comm] using (Nat.choose_succ_succ m t).symm
  omega

/-- Real expected hitting time of each strand under the `k × k` identity generator matrix is `k`. -/
theorem toReal_tauExpMatrix_one {F : Type*} [Field F] {k : ℕ} (i : Fin k) :
    (tauExpMatrix (1 : Matrix (Fin k) (Fin k) F) i).toReal = k := by
  have hrank : (1 : Matrix (Fin k) (Fin k) F).rank = k := by
    rw [Matrix.rank_one, Fintype.card_fin]
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos i)
  rw [toReal_tauExpMatrix_eq_one_add_sum_beta hrank i]
  have hones : ∀ s ∈ Finset.Ico 1 k,
      (betaCount (1 : Matrix (Fin k) (Fin k) F) i s : ℝ) / ((k - 1).choose s : ℝ) = 1 := by
    intro s hs
    rw [betaCount_one]
    have hs_le : s ≤ k - 1 := by
      rw [Finset.mem_Ico] at hs
      omega
    have hne : ((k - 1).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hs_le).ne'
    exact div_self hne
  rw [Finset.sum_congr rfl hones, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hk]
  ring

/-- Expected number of column draws to recover strand `i` from the `k × k` identity matrix is
`(k : ℝ≥0∞)`. -/
@[simp]
theorem tauExpMatrix_one {F : Type*} [Field F] {k : ℕ} (i : Fin k) :
    tauExpMatrix (1 : Matrix (Fin k) (Fin k) F) i = (k : ℝ≥0∞) := by
  have hrank : (1 : Matrix (Fin k) (Fin k) F).rank = k := by
    rw [Matrix.rank_one, Fintype.card_fin]
  rw [← ENNReal.ofReal_toReal (tauExpMatrix_ne_top_of_rank_eq hrank i), toReal_tauExpMatrix_one,
    ENNReal.ofReal_natCast]

/-- Worst-case expected number of column draws for the `k × k` identity matrix is `(k : ℝ≥0∞)`. -/
@[simp]
theorem TmaxMatrix_one {F : Type*} [Field F] (k : ℕ) :
    TmaxMatrix (1 : Matrix (Fin k) (Fin k) F) = (k : ℝ≥0∞) := by
  rw [TmaxMatrix_def]
  cases k with
  | zero =>
    simp
  | succ m =>
    simp [tauExpMatrix_one]

private lemma exists_essential_col_of_rank_eq {F : Type*} [Field F] {k : ℕ}
    {G : Matrix (Fin k) (Fin k) F} (hG : G.rank = k) (i : Fin k) :
    ∃ j₀ : Fin k, ∀ S : Finset (Fin k), S ∈ recoveryFamilyMatrix G i → j₀ ∈ S := by
  have hrange : LinearMap.range G.mulVecLin = ⊤ := by
    rw [Matrix.range_mulVecLin]
    have hfin : Module.finrank F (Submodule.span F (Set.range G.col)) =
        Module.finrank F (Fin k → F) := by
      rw [← Matrix.rank_eq_finrank_span_cols, hG, Module.finrank_fin_fun]
    exact Submodule.eq_top_of_finrank_eq hfin
  have hsurj : Function.Surjective G.mulVecLin := LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective G.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
  obtain ⟨a, ha⟩ := hsurj (Pi.single i (1 : F))
  have ha_ne : a ≠ 0 := by
    rintro rfl
    have h0 : (Pi.single i (1 : F) : Fin k → F) i = 0 := by
      rw [← ha, map_zero, Pi.zero_apply]
    simp at h0
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, a j₀ ≠ 0 := Function.ne_iff.mp ha_ne
  refine ⟨j₀, fun S hS ↦ ?_⟩
  rw [mem_recoveryFamilyMatrix] at hS
  have hcol_img : G.col '' (S : Set (Fin k)) =
      G.mulVecLin ''
        ((fun j : Fin k ↦ (Pi.single j (1 : F) : Fin k → F)) '' (S : Set (Fin k))) := by
    ext v
    simp only [Set.mem_image, exists_exists_and_eq_and]
    refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
    have hmul : G.mulVecLin (Pi.single j (1 : F)) = G.col j := by
      ext r
      simp [Matrix.col_apply]
    rw [hmul]
  rw [hcol_img, ← LinearMap.map_span] at hS
  rcases Submodule.mem_map.mp hS with ⟨b, hb_span, hb_eq⟩
  have hba : b = a := hinj (hb_eq.trans ha.symm)
  subst hba
  by_contra hnotMem
  exact hj₀ (apply_eq_zero_of_mem_span_single_image hnotMem hb_span)

/-- For any full-rank `k × k` square matrix `G`, every strand `i` has at least `(k - 1).choose s`
non-recovering column subsets of size `s`. -/
theorem choose_le_betaCount_of_rank_eq {F : Type*} [Field F] {k : ℕ}
    {G : Matrix (Fin k) (Fin k) F} (hG : G.rank = k) (i : Fin k) (s : ℕ) :
    (k - 1).choose s ≤ betaCount G i s := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_essential_col_of_rank_eq hG i
  rw [betaCount_eq_card_powersetCard]
  have hcard : (Finset.powersetCard s ((Finset.univ : Finset (Fin k)).erase j₀)).card =
      (k - 1).choose s := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
  rw [← hcard]
  refine Finset.card_le_card fun S hS ↦ ?_
  rw [Finset.mem_powersetCard] at hS
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨Finset.subset_univ S, hS.2⟩, fun hrec ↦ ?_⟩
  exact (Finset.mem_erase.mp (hS.1 (hj₀ S hrec))).1 rfl

/-- For any full-rank `k × k` square matrix `G` and strand `i`, the expected number of column draws
`tauExpMatrix G i` is at least `k`. -/
theorem natCast_le_tauExpMatrix_of_rank_eq {F : Type*} [Field F] {k : ℕ}
    {G : Matrix (Fin k) (Fin k) F} (hG : G.rank = k) (i : Fin k) :
    (k : ℝ≥0∞) ≤ tauExpMatrix G i := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos i)
  rw [tauExpMatrix_eq_ofReal_one_add_sum_beta hG i, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum_ge : ((k - 1 : ℕ) : ℝ) ≤
      ∑ s ∈ Finset.Ico 1 k, (betaCount G i s : ℝ) / ((k - 1).choose s : ℝ) := by
    have hterm : ∀ s ∈ Finset.Ico 1 k,
        (1 : ℝ) ≤ (betaCount G i s : ℝ) / ((k - 1).choose s : ℝ) := by
      intro s hs
      have hs_le : s ≤ k - 1 := by
        rw [Finset.mem_Ico] at hs
        omega
      have hpos : (0 : ℝ) < ((k - 1).choose s : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hs_le)
      rw [one_le_div hpos]
      exact_mod_cast choose_le_betaCount_of_rank_eq hG i s
    calc ((k - 1 : ℕ) : ℝ)
        = ∑ _s ∈ Finset.Ico 1 k, (1 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      _ ≤ ∑ s ∈ Finset.Ico 1 k, (betaCount G i s : ℝ) / ((k - 1).choose s : ℝ) :=
            Finset.sum_le_sum hterm
  have hk_eq : (k : ℝ) = 1 + ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    ring
  linarith

/-- For any full-rank `k × k` square matrix `G`, the worst-case expectation `TmaxMatrix G` is at
least `k`. -/
theorem natCast_le_TmaxMatrix_of_rank_eq {F : Type*} [Field F] {k : ℕ}
    {G : Matrix (Fin k) (Fin k) F} (hG : G.rank = k) :
    (k : ℝ≥0∞) ≤ TmaxMatrix G := by
  cases k with
  | zero => simp
  | succ m =>
    exact (natCast_le_tauExpMatrix_of_rank_eq hG 0).trans (tauExpMatrix_le_TmaxMatrix G 0)

/-- Over any field `F`, the minimum worst-case random access expectation among full-rank `k × k`
matrices equals `k`. -/
@[simp]
theorem TqnField_self (F : Type*) [Field F] (k : ℕ) :
    TqnField F k k = (k : ℝ≥0∞) := by
  apply le_antisymm
  · have hrank : (1 : Matrix (Fin k) (Fin k) F).rank = k := by
      rw [Matrix.rank_one, Fintype.card_fin]
    exact (TqnField_le_of_rank_eq hrank).trans_eq (TmaxMatrix_one k)
  · rw [TqnField_def]
    exact le_iInf₂ fun G hG ↦ natCast_le_TmaxMatrix_of_rank_eq hG

/-- For every prime power `q` and integer `k`, `T_q(k, k) = k`. -/
theorem Tqn_self_eq {q : ℕ} (hq : IsPrimePow q) (k : ℕ) :
    Tqn q k k = (k : ℝ≥0∞) := by
  apply le_antisymm
  · rw [isPrimePow_nat_iff] at hq
    rcases hq with ⟨p, m, hp, hm, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    let F : Type := GaloisField p m
    have : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = p ^ m := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p m hm.ne'
    exact (Tqn_le_TqnField hcard).trans_eq (TqnField_self F k)
  · rw [Tqn_def]
    exact le_iInf fun F ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
      (TqnField_self F k).ge

/-! ### Example 1: Explicit `2 × 5` code with `T_max(G) = 23 / 12 < 2` -/

/-- The `2 × 5` generator matrix `[[1, 0, 1, 0, 1], [0, 1, 0, 1, 1]]` over `F` encoding `(x₁, x₂)`
as `(x₁, x₂, x₁, x₂, x₁ + x₂)`. -/
def example1Matrix (F : Type*) [Field F] : Matrix (Fin 2) (Fin 5) F :=
  Matrix.of fun r j ↦ match r, j with
    | 0, 0 | 0, 2 | 0, 4 | 1, 1 | 1, 3 | 1, 4 => 1
    | _, _ => 0

/-- Entrywise evaluation of `example1Matrix`. -/
@[simp]
theorem example1Matrix_apply (F : Type*) [Field F] (r : Fin 2) (j : Fin 5) :
    example1Matrix F r j = match r, j with
      | 0, 0 | 0, 2 | 0, 4 | 1, 1 | 1, 3 | 1, 4 => 1
      | _, _ => 0 := by
  fin_cases r <;> fin_cases j <;> rfl

/-- Definitional matrix representation of `example1Matrix`. -/
theorem example1Matrix_def (F : Type*) [Field F] :
    example1Matrix F = Matrix.of fun r j ↦ match r, j with
      | 0, 0 | 0, 2 | 0, 4 | 1, 1 | 1, 3 | 1, 4 => 1
      | _, _ => 0 := by
  ext r j
  simp [example1Matrix_apply]

/-- Over any field `F`, `example1Matrix F` has full row rank `2`. -/
@[simp]
theorem rank_example1Matrix (F : Type*) [Field F] :
    (example1Matrix F).rank = 2 := by
  have hspan : Submodule.span F (Set.range (example1Matrix F).col) = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ?_
    have he0 : (Pi.single 0 (1 : F) : Fin 2 → F) ∈
        Submodule.span F (Set.range (example1Matrix F).col) := by
      refine Submodule.subset_span ⟨0, ?_⟩
      ext r
      fin_cases r <;> simp
    have he1 : (Pi.single 1 (1 : F) : Fin 2 → F) ∈
        Submodule.span F (Set.range (example1Matrix F).col) := by
      refine Submodule.subset_span ⟨1, ?_⟩
      ext r
      fin_cases r <;> simp
    have hv : v = v 0 • (Pi.single 0 (1 : F) : Fin 2 → F) +
        v 1 • (Pi.single 1 (1 : F) : Fin 2 → F) := by
      ext r
      fin_cases r <;> simp
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
  rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_top, Module.finrank_fin_fun]

/-- Characterization of column subsets of `example1Matrix F` that recover the first information
strand (`i = 0`). -/
theorem mem_recoveryFamilyMatrix_example1Matrix_zero {F : Type*} [Field F]
    (S : Finset (Fin 5)) :
    S ∈ recoveryFamilyMatrix (example1Matrix F) 0 ↔
      (0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S ∨
        ((4 : Fin 5) ∈ S ∧ ((1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S)) := by
  rw [mem_recoveryFamilyMatrix]
  constructor
  · intro hmem
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h0, h2, h413⟩
    by_cases h4 : (4 : Fin 5) ∈ S
    · obtain ⟨h1, h3⟩ := h413 h4
      have heq_coord : ∀ v ∈ Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))),
          v 0 = v 1 := fun v hv ↦ by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, hj, rfl⟩
          fin_cases j
          · exact False.elim (h0 hj)
          · exact False.elim (h1 hj)
          · exact False.elim (h2 hj)
          · exact False.elim (h3 hj)
          · simp
        · simp
        · intro x y _ _ hx hy
          simp [hx, hy]
        · intro c x _ hx
          simp [hx]
      have h10 := heq_coord _ hmem
      simp at h10
    · have hzero_coord : ∀ v ∈ Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))),
          v 0 = 0 := fun v hv ↦ by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, hj, rfl⟩
          fin_cases j
          · exact False.elim (h0 hj)
          · simp
          · exact False.elim (h2 hj)
          · simp
          · exact False.elim (h4 hj)
        · simp
        · intro x y _ _ hx hy
          simp [hx, hy]
        · intro c x _ hx
          simp [hx]
      have h10 := hzero_coord _ hmem
      simp at h10
  · rintro (h0 | h2 | ⟨h4, h1 | h3⟩)
    · refine Submodule.subset_span ⟨0, h0, ?_⟩
      ext r
      fin_cases r <;> simp
    · refine Submodule.subset_span ⟨2, h2, ?_⟩
      ext r
      fin_cases r <;> simp
    · have hc4 : (example1Matrix F).col 4 ∈
          Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))) :=
        Submodule.subset_span ⟨4, h4, rfl⟩
      have hc1 : (example1Matrix F).col 1 ∈
          Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))) :=
        Submodule.subset_span ⟨1, h1, rfl⟩
      have hdiff : (Pi.single 0 (1 : F) : Fin 2 → F) =
          (example1Matrix F).col 4 - (example1Matrix F).col 1 := by
        ext r
        fin_cases r <;> simp
      rw [hdiff]
      exact Submodule.sub_mem _ hc4 hc1
    · have hc4 : (example1Matrix F).col 4 ∈
          Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))) :=
        Submodule.subset_span ⟨4, h4, rfl⟩
      have hc3 : (example1Matrix F).col 3 ∈
          Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))) :=
        Submodule.subset_span ⟨3, h3, rfl⟩
      have hdiff : (Pi.single 0 (1 : F) : Fin 2 → F) =
          (example1Matrix F).col 4 - (example1Matrix F).col 3 := by
        ext r
        fin_cases r <;> simp
      rw [hdiff]
      exact Submodule.sub_mem _ hc4 hc3

/-- Characterization of column subsets of `example1Matrix F` that recover the second information
strand (`i = 1`). -/
theorem mem_recoveryFamilyMatrix_example1Matrix_one {F : Type*} [Field F]
    (S : Finset (Fin 5)) :
    S ∈ recoveryFamilyMatrix (example1Matrix F) 1 ↔
      (1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S ∨
        ((4 : Fin 5) ∈ S ∧ ((0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S)) := by
  rw [mem_recoveryFamilyMatrix]
  constructor
  · intro hmem
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h3, h402⟩
    by_cases h4 : (4 : Fin 5) ∈ S
    · obtain ⟨h0, h2⟩ := h402 h4
      have heq_coord : ∀ v ∈ Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))),
          v 0 = v 1 := fun v hv ↦ by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, hj, rfl⟩
          fin_cases j
          · exact False.elim (h0 hj)
          · exact False.elim (h1 hj)
          · exact False.elim (h2 hj)
          · exact False.elim (h3 hj)
          · simp
        · simp
        · intro x y _ _ hx hy
          simp [hx, hy]
        · intro c x _ hx
          simp [hx]
      have h01 := heq_coord _ hmem
      simp at h01
    · have hzero_coord : ∀ v ∈ Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))),
          v 1 = 0 := fun v hv ↦ by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, hj, rfl⟩
          fin_cases j
          · simp
          · exact False.elim (h1 hj)
          · simp
          · exact False.elim (h3 hj)
          · exact False.elim (h4 hj)
        · simp
        · intro x y _ _ hx hy
          simp [hx, hy]
        · intro c x _ hx
          simp [hx]
      have h01 := hzero_coord _ hmem
      simp at h01
  · rintro (h1 | h3 | ⟨h4, h0 | h2⟩)
    · refine Submodule.subset_span ⟨1, h1, ?_⟩
      ext r
      fin_cases r <;> simp
    · refine Submodule.subset_span ⟨3, h3, ?_⟩
      ext r
      fin_cases r <;> simp
    · have hc4 : (example1Matrix F).col 4 ∈
          Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))) :=
        Submodule.subset_span ⟨4, h4, rfl⟩
      have hc0 : (example1Matrix F).col 0 ∈
          Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))) :=
        Submodule.subset_span ⟨0, h0, rfl⟩
      have hdiff : (Pi.single 1 (1 : F) : Fin 2 → F) =
          (example1Matrix F).col 4 - (example1Matrix F).col 0 := by
        ext r
        fin_cases r <;> simp
      rw [hdiff]
      exact Submodule.sub_mem _ hc4 hc0
    · have hc4 : (example1Matrix F).col 4 ∈
          Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))) :=
        Submodule.subset_span ⟨4, h4, rfl⟩
      have hc2 : (example1Matrix F).col 2 ∈
          Submodule.span F ((example1Matrix F).col '' (S : Set (Fin 5))) :=
        Submodule.subset_span ⟨2, h2, rfl⟩
      have hdiff : (Pi.single 1 (1 : F) : Fin 2 → F) =
          (example1Matrix F).col 4 - (example1Matrix F).col 2 := by
        ext r
        fin_cases r <;> simp
      rw [hdiff]
      exact Submodule.sub_mem _ hc4 hc2

/-- Sampling the last two encoded columns `{3, 4}` of `example1Matrix F` recovers the first
information strand via `-x₂ + (x₁ + x₂) = x₁`. -/
theorem pair_three_four_mem_recoveryFamilyMatrix_example1Matrix_zero (F : Type*) [Field F] :
    ({3, 4} : Finset (Fin 5)) ∈ recoveryFamilyMatrix (example1Matrix F) 0 := by
  rw [mem_recoveryFamilyMatrix_example1Matrix_zero]
  decide

private lemma alphaCount_example1Matrix_zero_eq (F : Type*) [Field F] (s : ℕ) :
    alphaCount (example1Matrix F) 0 s =
      ((Finset.univ : Finset (Finset (Fin 5))).filter fun S ↦
        S.card = s ∧ ((0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S ∨
          ((4 : Fin 5) ∈ S ∧ ((1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S)))).card := by
  classical
  rw [alphaCount_eq_card_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    ← mem_recoveryFamilyMatrix_example1Matrix_zero (F := F)]

private lemma alphaCount_example1Matrix_one_eq (F : Type*) [Field F] (s : ℕ) :
    alphaCount (example1Matrix F) 1 s =
      ((Finset.univ : Finset (Finset (Fin 5))).filter fun S ↦
        S.card = s ∧ ((1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S ∨
          ((4 : Fin 5) ∈ S ∧ ((0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S)))).card := by
  classical
  rw [alphaCount_eq_card_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    ← mem_recoveryFamilyMatrix_example1Matrix_one (F := F)]

private lemma betaCount_example1Matrix_zero_eq (F : Type*) [Field F] (s : ℕ) :
    betaCount (example1Matrix F) 0 s =
      ((Finset.univ : Finset (Finset (Fin 5))).filter fun S ↦
        S.card = s ∧ ¬ ((0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S ∨
          ((4 : Fin 5) ∈ S ∧ ((1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S)))).card := by
  classical
  rw [betaCount_eq_card_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    ← mem_recoveryFamilyMatrix_example1Matrix_zero (F := F)]

private lemma betaCount_example1Matrix_one_eq (F : Type*) [Field F] (s : ℕ) :
    betaCount (example1Matrix F) 1 s =
      ((Finset.univ : Finset (Finset (Fin 5))).filter fun S ↦
        S.card = s ∧ ¬ ((1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S ∨
          ((4 : Fin 5) ∈ S ∧ ((0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S)))).card := by
  classical
  rw [betaCount_eq_card_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    ← mem_recoveryFamilyMatrix_example1Matrix_one (F := F)]

/-- Number of recovering `1`-subsets of `example1Matrix F` for strand `i` equals `2`. -/
@[simp]
theorem alphaCount_example1Matrix_one (F : Type*) [Field F] (i : Fin 2) :
    alphaCount (example1Matrix F) i 1 = 2 := by
  fin_cases i <;> dsimp
  · rw [alphaCount_example1Matrix_zero_eq]; decide
  · rw [alphaCount_example1Matrix_one_eq]; decide

/-- Number of recovering `2`-subsets of `example1Matrix F` for strand `i` equals `9`. -/
@[simp]
theorem alphaCount_example1Matrix_two (F : Type*) [Field F] (i : Fin 2) :
    alphaCount (example1Matrix F) i 2 = 9 := by
  fin_cases i <;> dsimp
  · rw [alphaCount_example1Matrix_zero_eq]; decide
  · rw [alphaCount_example1Matrix_one_eq]; decide

/-- Number of recovering `3`-subsets of `example1Matrix F` for strand `i` equals `10`. -/
@[simp]
theorem alphaCount_example1Matrix_three (F : Type*) [Field F] (i : Fin 2) :
    alphaCount (example1Matrix F) i 3 = 10 := by
  fin_cases i <;> dsimp
  · rw [alphaCount_example1Matrix_zero_eq]; decide
  · rw [alphaCount_example1Matrix_one_eq]; decide

/-- Number of recovering `4`-subsets of `example1Matrix F` for strand `i` equals `5`. -/
@[simp]
theorem alphaCount_example1Matrix_four (F : Type*) [Field F] (i : Fin 2) :
    alphaCount (example1Matrix F) i 4 = 5 := by
  fin_cases i <;> dsimp
  · rw [alphaCount_example1Matrix_zero_eq]; decide
  · rw [alphaCount_example1Matrix_one_eq]; decide

/-- Number of non-recovering `1`-subsets of `example1Matrix F` for strand `i` equals `3`. -/
@[simp]
theorem betaCount_example1Matrix_one (F : Type*) [Field F] (i : Fin 2) :
    betaCount (example1Matrix F) i 1 = 3 := by
  fin_cases i <;> dsimp
  · rw [betaCount_example1Matrix_zero_eq]; decide
  · rw [betaCount_example1Matrix_one_eq]; decide

/-- Number of non-recovering `2`-subsets of `example1Matrix F` for strand `i` equals `1`. -/
@[simp]
theorem betaCount_example1Matrix_two (F : Type*) [Field F] (i : Fin 2) :
    betaCount (example1Matrix F) i 2 = 1 := by
  fin_cases i <;> dsimp
  · rw [betaCount_example1Matrix_zero_eq]; decide
  · rw [betaCount_example1Matrix_one_eq]; decide

/-- Number of non-recovering `3`-subsets of `example1Matrix F` for strand `i` equals `0`. -/
@[simp]
theorem betaCount_example1Matrix_three (F : Type*) [Field F] (i : Fin 2) :
    betaCount (example1Matrix F) i 3 = 0 := by
  fin_cases i <;> dsimp
  · rw [betaCount_example1Matrix_zero_eq]; decide
  · rw [betaCount_example1Matrix_one_eq]; decide

/-- Number of non-recovering `4`-subsets of `example1Matrix F` for strand `i` equals `0`. -/
@[simp]
theorem betaCount_example1Matrix_four (F : Type*) [Field F] (i : Fin 2) :
    betaCount (example1Matrix F) i 4 = 0 := by
  fin_cases i <;> dsimp
  · rw [betaCount_example1Matrix_zero_eq]; decide
  · rw [betaCount_example1Matrix_one_eq]; decide

/-- Real expected number of column draws to recover strand `i` of `example1Matrix F` equals
`23 / 12`. -/
theorem toReal_tauExpMatrix_example1Matrix (F : Type*) [Field F] (i : Fin 2) :
    (tauExpMatrix (example1Matrix F) i).toReal = 23 / 12 := by
  rw [toReal_tauExpMatrix_eq_one_add_sum_beta (rank_example1Matrix F) i]
  have hIco : Finset.Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hIco]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    betaCount_example1Matrix_one, betaCount_example1Matrix_two,
    betaCount_example1Matrix_three, betaCount_example1Matrix_four]
  norm_num [Nat.choose]

/-- Expected number of column draws to recover strand `i` of `example1Matrix F` in `ℝ≥0∞` equals
`23 / 12`. -/
@[simp]
theorem tauExpMatrix_example1Matrix (F : Type*) [Field F] (i : Fin 2) :
    tauExpMatrix (example1Matrix F) i = (23 : ℝ≥0∞) / 12 := by
  rw [← ENNReal.ofReal_toReal (tauExpMatrix_ne_top_of_rank_eq (rank_example1Matrix F) i),
    toReal_tauExpMatrix_example1Matrix, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Worst-case expected number of column draws for `example1Matrix F` equals `23 / 12`. -/
@[simp]
theorem TmaxMatrix_example1Matrix (F : Type*) [Field F] :
    TmaxMatrix (example1Matrix F) = (23 : ℝ≥0∞) / 12 := by
  rw [TmaxMatrix_def]
  simp [tauExpMatrix_example1Matrix]

/-- For `example1Matrix F`, the worst-case expected number of column draws is strictly below `2`. -/
theorem TmaxMatrix_example1Matrix_lt_two (F : Type*) [Field F] :
    TmaxMatrix (example1Matrix F) < 2 := by
  rw [TmaxMatrix_example1Matrix]
  have h12 : (12 : ℝ≥0∞) ≠ 0 := by norm_num
  have h12_top : (12 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [ENNReal.div_lt_iff (Or.inl h12) (Or.inl h12_top)]
  norm_num

/-- Over any field `F`, `TqnField F 5 2 ≤ 23 / 12`. -/
theorem TqnField_five_two_le (F : Type*) [Field F] :
    TqnField F 5 2 ≤ (23 : ℝ≥0∞) / 12 :=
  (TqnField_le_of_rank_eq (rank_example1Matrix F)).trans_eq (TmaxMatrix_example1Matrix F)

/-- Over any field `F`, `TqnField F 5 2 < 2`. -/
theorem TqnField_five_two_lt_two (F : Type*) [Field F] :
    TqnField F 5 2 < 2 :=
  (TqnField_five_two_le F).trans_lt (by
    rw [← TmaxMatrix_example1Matrix F]
    exact TmaxMatrix_example1Matrix_lt_two F)

/-- For every prime power `q`, `T_q(5, 2) ≤ 23 / 12`. -/
theorem Tqn_five_two_le {q : ℕ} (hq : IsPrimePow q) :
    Tqn q 5 2 ≤ (23 : ℝ≥0∞) / 12 := by
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, m, hp, hm, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  let F : Type := GaloisField p m
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m hm.ne'
  exact (Tqn_le_TqnField hcard).trans (TqnField_five_two_le F)

/-- For every prime power `q`, `T_q(5, 2) < 2`. -/
theorem Tqn_five_two_lt_two {q : ℕ} (hq : IsPrimePow q) :
    Tqn q 5 2 < 2 :=
  (Tqn_five_two_le hq).trans_lt (by
    rw [← TmaxMatrix_example1Matrix (GaloisField 2 1)]
    exact TmaxMatrix_example1Matrix_lt_two (GaloisField 2 1))

end Papers.arxiv_2501_12274
