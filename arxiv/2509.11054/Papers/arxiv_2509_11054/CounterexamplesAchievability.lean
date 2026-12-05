module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Y. Chen, "Rate-Distortion Limits for
   Multimodal Retrieval: Theory, Optimal Codes, and Finite-Sample Guarantees", arXiv:2509.11054
   (v1), https://arxiv.org/abs/2509.11054v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11054.Defs
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Probability.Control.TeamControl.EmpiricalFiber

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.ProbabilityMassFunction.Finite
import Papers.arxiv_2509_11054.Counterexamples

/-!
# Achievability, Rademacher, Stability, and Concentration Counterexamples

Concrete, non-degenerate counterexamples on canonical carriers illustrating the exact mathematical
boundaries of seven achievability, generalization, decoder-stability, codebook-entropy, and
empirical-entropy-concentration statements in `arXiv:2509.11054v1`, together with a joint
non-vacuity witness for the standing assumptions of `thm:achievability`:
- Counterexample 3 (`sec:achievability`): Ceiling bit-allocation sum `∑ R_m ≤ R` fails for
  `M = 2`, `R = 1` (`R_1 + R_2 = 2 > 1`).
- Counterexample 4 (`lem:rad-bound`): Unrestricted-partition Rademacher bound fails for
  `M = 1, K_1 = 2` (`1/4`).
- Counterexample 5 (`thm:achievability`): Under arbitrary joint laws with uniform `Fin 4` target
  marginal `P.snd`, zero embeddings force distortion `23/48`; under ALL standing hypotheses,
  constant unit-norm embeddings `E k = ![1]` under `X = (Y, Y)` still force `23/48 > D⋆ + C/n`
  (`disproof_thm_achievability`), while orthonormal `E` satisfies all standing hypotheses and
  achieves `0` distortion (`achievability_standing_hypotheses_nonvacuity`).
- Counterexample 8 (`sec/X_suppl.tex:118-124`, Step S4): 1-Lipschitz codeword claim fails for
  unit-norm `E = ![![1], ![-1]]` at `c₁ = ![δ], c₂ = ![-δ]`, jumping distortion by `1/2`.
- Counterexample 9 (`sec/X_suppl.tex:118-130`, Step S4): Temperature stability fails across tie
  `τ₀ = ![1, 2]`.
- Counterexample 11 (`eq:contrastive-gap`): Contrastive unit-norm codebook entropy
  `H(C) ≤ d log √(eπ)` is violated by `9` unit vectors in `ℝ²` (`log 9 > log(eπ)`).
- Counterexample 12 (`eq:entropy-concentration`, `sec/X_suppl.tex:26-32`): Empirical entropy
  concentration fails at `n = 4`, `α = Fin 64`, `t = log 16` (probability `1` vs. bound
  `2 exp(-8/9) < 1`).

## Main declarations

- `Papers.arxiv_2509_11054.counterexample_bit_allocation_ceiling_sum`
- `Papers.arxiv_2509_11054.counterexample_unrestricted_partition_rademacher`
- `Papers.arxiv_2509_11054.counterexample_zero_embedding_achievability`,
  `Papers.arxiv_2509_11054.counterexample_zero_embedding_adaptiveDecoder`,
  `Papers.arxiv_2509_11054.disproof_thm_achievability`,
  `Papers.arxiv_2509_11054.achievability_standing_hypotheses_nonvacuity`
- `Papers.arxiv_2509_11054.counterexample_ranking_decoder_not_lipschitz`,
  `Papers.arxiv_2509_11054.disproof_ranking_decoder_lipschitz`
- `Papers.arxiv_2509_11054.counterexample_argmax_temperature_not_lipschitz`
- `Papers.arxiv_2509_11054.counterexample_unit_norm_codebook_entropy`
- `Papers.arxiv_2509_11054.counterexample_eq_entropy_concentration`

## Source correspondence

Corresponds to `sec/1_intro.tex` (`\label{eq:contrastive-gap}`
lines 205–207), `sec/2_formatting.tex`, and
`sec/X_suppl.tex` (`\label{eq:entropy-concentration}` lines 26–32,
Step S4 lines 118–130).

## Formalization notes

See `Papers/arxiv_2509_11054/README.md` (`## Formalization Notes`) for detailed analysis of all
source discrepancies formalized here and their repaired counterparts in the main modules, and
`Papers/arxiv_2509_11054/Counterexamples.lean` for converse, skew-coefficient, cell-probability,
top-1 Fano, and zero-distortion rate counterexamples.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory
open PaperLib

namespace Papers.arxiv_2509_11054

/-! ### Counterexample 3: Bit-allocation ceiling sum exceeding budget R -/

section BitAllocationCounterexample

/-- **Counterexample to $H(C) = \sum_m R_m \le R$ (`sec:achievability`)**:
For $M = 2$ equal-entropy modalities ($\widehat{H}_1 = \widehat{H}_2 = \log 2$) and budget $R = 1$,
each modality receives
$R_m = \lceil (\widehat{H}_m / \sum_j \widehat{H}_j) R \rceil = \lceil 1/2 \rceil = 1$,
so $\sum_{m=1}^2 R_m = 2 > 1 = R$. -/
theorem counterexample_bit_allocation_ceiling_sum :
    let H : Fin 2 → ℝ := fun _ ↦ Real.log 2
    (∀ m : Fin 2, entropyBitAllocation H 1 m = 1) ∧
      (∑ m : Fin 2, (entropyBitAllocation H 1 m : ℝ)) = 2 ∧
      (1 : ℝ) < ∑ m : Fin 2, (entropyBitAllocation H 1 m : ℝ) := by
  intro H
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hm : ∀ m : Fin 2, entropyBitAllocation H 1 m = 1 := fun m ↦ by
    rw [entropyBitAllocation_def, Fin.sum_univ_two]
    dsimp [H]
    rw [show Real.log 2 / (Real.log 2 + Real.log 2) * 1 = (2 : ℝ)⁻¹ by field_simp; ring]
    norm_num
  have hsum : (∑ m : Fin 2, (entropyBitAllocation H 1 m : ℝ)) = 2 := by
    rw [Fin.sum_univ_two, hm 0, hm 1]; norm_num
  exact ⟨hm, hsum, by linarith⟩

end BitAllocationCounterexample

/-! ### Counterexample 4: Unrestricted-partition Rademacher complexity -/

section PartitionRademacherCounterexample

/-- **Counterexample to `lem:rad-bound` when partitions vary freely**:
For $M = 1$, $K_1 = 2$, $D_{\max} = N = 2$, and sample $S_i = (i, 0) \in \mathrm{Fin}\,n \times
\mathrm{Fin}\,2$ ($n \ge 1$), varying the $2$-cell partition of $\mathrm{Fin}\,n$ shatters every
sign vector $\varepsilon \in \{\pm 1\}^n$, yielding empirical Rademacher complexity $1/4$
independent of $n$. -/
theorem counterexample_unrestricted_partition_rademacher (n : ℕ) [NeZero n] :
    let S : Fin n → Fin n × Fin 2 := fun i ↦ (i, 0)
    let ℒ : Set (Fin n × Fin 2 → ℝ) :=
      {ℓ | ∃ B : Fin n → Bool, ∀ z : Fin n × Fin 2,
        ℓ z = if B z.1 then (1 : ℝ) / 2 else 0}
    empiricalRademacherComplexity ℒ S = 1 / 4 := by
  intro S ℒ
  let _ := Classical.decEq (Fin n)
  rw [empiricalRademacherComplexity_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hinner : ∀ ε : Fin n → ℤˣ,
      sSup ((fun f : Fin n × Fin 2 → ℝ ↦
        (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i)) '' ℒ) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if ε i = 1 then (1 : ℝ) / 2 else 0 := fun ε ↦ by
    refine le_antisymm (csSup_le ⟨_, ⟨fun _ ↦ 0, ⟨fun _ ↦ false, fun _ ↦ rfl⟩, rfl⟩⟩ ?_)
        (le_csSup ⟨1, ?_⟩ ?_)
    · rintro _ ⟨f, ⟨B, hB⟩, rfl⟩
      rw [Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      rw [hB (S i)]
      rcases Int.units_eq_one_or (ε i) with h | h <;> cases B (S i).1 <;> simp [h]
    · rintro _ ⟨f, ⟨B, hB⟩, rfl⟩
      rw [Fintype.card_fin]
      have hsum_le : ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i) ≤ (n : ℝ) := by
        calc ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i)
            ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [hB (S i)]
              rcases Int.units_eq_one_or (ε i) with h | h <;> cases B (S i).1 <;> norm_num [h]
          _ = (n : ℝ) := by simp
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'
    · refine ⟨fun z ↦ if decide (ε z.1 = 1) then (1 : ℝ) / 2 else 0,
        ⟨fun i ↦ decide (ε i = 1), fun _ ↦ rfl⟩, ?_⟩
      rw [Fintype.card_fin]
      exact congr_arg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [S, h])
  simp_rw [hinner]
  rw [← Finset.mul_expect, Finset.expect_sum_comm (f := fun (ε : Fin n → ℤˣ) (i : Fin n) ↦
    if ε i = 1 then (1 : ℝ) / 2 else 0)]
  have hcoord : ∀ i : Fin n,
      (𝔼 ε : Fin n → ℤˣ, if ε i = 1 then (1 : ℝ) / 2 else 0) = 1 / 4 := fun i ↦ by
    let e : ℤˣ × ({ j : Fin n // j ≠ i } → ℤˣ) ≃ (Fin n → ℤˣ) :=
      (Equiv.piSplitAt i (fun _ : Fin n ↦ ℤˣ)).symm
    rw [← Fintype.expect_equiv e _ _ fun _ ↦ rfl, ← Finset.univ_product_univ,
      Finset.expect_product]
    simp_rw [show ∀ p : ℤˣ × ({ j : Fin n // j ≠ i } → ℤˣ), e p i = p.1 from fun p ↦ by
        dsimp [e]; simp [Equiv.piSplitAt_symm_apply],
      Fintype.expect_const, Finset.expect_eq_sum_div_card (s := (Finset.univ : Finset ℤˣ)),
      show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
      Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1),
      show ({1, -1} : Finset ℤˣ).card = 2 by decide]
    norm_num
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end PartitionRademacherCounterexample

/-! ### Counterexample 5: Unconstrained-embedding asymptotic achievability -/

section AchievabilityCounterexample

private lemma scoreRankingPerm_const {N : ℕ} (s₀ : ℝ) :
    scoreRankingPerm (fun _ : Fin N ↦ s₀) = 1 := by
  rw [scoreRankingPerm_eq_of_order_iff (score₁ := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ by simp),
    scoreRankingPerm_zero]

/-- **Counterexample to unconstrained-embedding achievability (`thm:achievability`)**:
For any joint query-document law `P : Measure (𝒳 × Fin 4)` whose document marginal `P.snd` is
uniform over `Fin 4`, every constant identity-permutation decoder `g(c) = 1 ∈ \mathfrak{S}_4`
yields expected distortion `23 / 48`, whereas `rankingFanoBound 4 D < 10` for all `D ∈ [0, 1]`. -/
theorem counterexample_zero_embedding_achievability :
    (∀ D ∈ Set.Icc (0 : ℝ) 1, rankingFanoBound 4 D < 10) ∧
      (∀ (𝒳 : Type*) [MeasurableSpace 𝒳] (P : Measure (𝒳 × Fin 4))
        [IsProbabilityMeasure P],
        P.snd = (PMF.uniformFintype (Fin 4)).toMeasure →
        ∀ (C : Type*) [Fintype C] (f : 𝒳 → PMF C),
          retrievalExpectedDistortion P f (fun _ ↦ (1 : Equiv.Perm (Fin 4))) = 23 / 48) := by
  refine ⟨fun D hD ↦ ?_, fun 𝒳 _ P _ h_snd C _ f ↦ ?_⟩
  · rw [rankingFanoBound_def]
    have hbin : 0 ≤ Real.binEntropy D := Real.binEntropy_nonneg hD.1 hD.2
    norm_num
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h1m : 0 ≤ (1 - D) * Real.log 3 := mul_nonneg (by linarith [hD.2]) hlog3
    have hlog4 : Real.log 4 ≤ 3 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  · rw [retrievalExpectedDistortion_def]
    have hinner : ∀ z : 𝒳 × Fin 4,
        (∑ c : C, (f z.1 c).toReal * rankingDistortion (1 : Equiv.Perm (Fin 4)) z.2) =
          rankingDistortion (1 : Equiv.Perm (Fin 4)) z.2 := fun z ↦ by
      rw [← Finset.sum_mul, (f z.1).sum_toReal_eq_one, one_mul]
    simp_rw [hinner]
    have hm : Measurable (fun y : Fin 4 ↦ rankingDistortion (1 : Equiv.Perm (Fin 4)) y) :=
      Measurable.of_discrete
    have hmap := integral_map (μ := P) measurable_snd.aemeasurable hm.aestronglyMeasurable
    rw [← Measure.snd, h_snd, uniform_fin4_expected_one_perm] at hmap
    exact hmap.symm

/-- Specialization of zero-embedding unachievability (`thm:achievability`) to the canonical
`adaptiveRankingDecoder`: for any joint law `P` with uniform `Fin 4` target marginal `P.snd`,
when $E(Y^{(k)}) \equiv 0$, `adaptiveRankingDecoder` returns `1` and achieves expected distortion
`23 / 48`. -/
theorem counterexample_zero_embedding_adaptiveDecoder
    {M d : ℕ} (modOf : Fin 4 → Fin M) (τ : Fin M → ℝ)
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × Fin 4)) [IsProbabilityMeasure P]
    (h_snd : P.snd = (PMF.uniformFintype (Fin 4)).toMeasure)
    {C : Type*} [Fintype C] (f : 𝒳 → PMF C) (codeVec : C → Fin d → ℝ) :
    retrievalExpectedDistortion P f
      (fun c ↦ adaptiveRankingDecoder (fun _ _ ↦ (0 : ℝ)) modOf τ (codeVec c)) = 23 / 48 := by
  simp_rw [adaptiveRankingDecoder_zero_embed]
  exact counterexample_zero_embedding_achievability.2 𝒳 P h_snd C f

private def diagFourJointPMF : PMF ((∀ _ : Fin 2, Fin 4) × Fin 4) :=
  (PMF.uniformFintype (Fin 4)).map (fun y : Fin 4 ↦ ((fun _ : Fin 2 ↦ y), y))

private lemma diagFourJointPMF_props :
    diagFourJointPMF.toMeasure =
        (PMF.uniformFintype (Fin 4)).toMeasure.map
          (fun y : Fin 4 ↦ ((fun _ : Fin 2 ↦ y), y)) ∧
      diagFourJointPMF.toMeasure.snd = (PMF.uniformFintype (Fin 4)).toMeasure ∧
      diagFourJointPMF.toMeasure.fst.toPMF =
        (PMF.uniformFintype (Fin 4)).map (fun y : Fin 4 ↦ fun _ : Fin 2 ↦ y) ∧
      shannonEntropyRVReal Prod.fst diagFourJointPMF.toMeasure = Real.log 4 ∧
      shannonEntropyRVReal Prod.snd diagFourJointPMF.toMeasure = Real.log 4 ∧
      entropyImbalance diagFourJointPMF.toMeasure.fst = 0 := by
  have hmeas : diagFourJointPMF.toMeasure =
      (PMF.uniformFintype (Fin 4)).toMeasure.map
        (fun y : Fin 4 ↦ ((fun _ : Fin 2 ↦ y), y)) := by
    rw [diagFourJointPMF, PMF.toMeasure_map _ _ Measurable.of_discrete]
  have hsnd : diagFourJointPMF.toMeasure.snd = (PMF.uniformFintype (Fin 4)).toMeasure := by
    rw [Measure.snd, hmeas, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.map_id
  have hfst : diagFourJointPMF.toMeasure.fst.toPMF =
      (PMF.uniformFintype (Fin 4)).map (fun y : Fin 4 ↦ fun _ : Fin 2 ↦ y) := by
    refine PMF.toMeasure_inj.1 ?_
    rw [Measure.toPMF_toMeasure, Measure.fst, hmeas,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      PMF.toMeasure_map _ _ Measurable.of_discrete]
    rfl
  have hHfst : shannonEntropyRVReal Prod.fst diagFourJointPMF.toMeasure = Real.log 4 := by
    have hinj : Function.Injective (fun y : Fin 4 ↦ fun _ : Fin 2 ↦ y) :=
      fun _ _ h ↦ congrFun h 0
    rw [shannonEntropyRVReal_def, ← Measure.fst, ← diagFourJointPMF.toMeasure.fst.toPMF_toMeasure,
      shannonEntropyReal_toMeasure, hfst, pmfShannonEntropyReal_map_of_injective _ hinj,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    norm_num
  have hHsnd : shannonEntropyRVReal Prod.snd diagFourJointPMF.toMeasure = Real.log 4 := by
    rw [shannonEntropyRVReal_def, ← Measure.snd, hsnd, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    norm_num
  have hm : ∀ m : Fin 2, modalityMarginalEntropy diagFourJointPMF.toMeasure.fst m = Real.log 4 := by
    intro m
    have hmap : diagFourJointPMF.toMeasure.fst.map (fun x : ∀ _ : Fin 2, Fin 4 ↦ x m) =
        (PMF.uniformFintype (Fin 4)).toMeasure := by
      rw [Measure.fst, hmeas, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      exact Measure.map_id
    rw [modalityMarginalEntropy_def, shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    norm_num
  have himb : entropyImbalance diagFourJointPMF.toMeasure.fst = 0 := by
    have hbal : balancedEntropy diagFourJointPMF.toMeasure.fst = Real.log 4 := by
      rw [balancedEntropy_def, Fin.sum_univ_two, hm 0, hm 1]; norm_num
    rw [entropyImbalance_def, Fin.sum_univ_two, hm 0, hm 1, hbal]; norm_num
  exact ⟨hmeas, hsnd, hfst, hHfst, hHsnd, himb⟩

/-- Direct negation disproof of asymptotic achievability (`thm:achievability`) under ALL standing
hypotheses (`M ≥ 2`, `d ≥ 1`, `N ≥ 2`, unit-norm embeddings `E`, positive temperatures `τ`,
`0 < R ≤ H(X)`, `0 ≤ Dstar ≤ 1`, `2 Dstar ≤ 1 - 1/N`, and `repairedRankingFanoBound + κ ΔH = R`):
under the correlated law `X = (Y, Y)` with `Y ~ Unif(Fin 4)` and constant unit-norm embeddings
`E k = ![1]` in `ℝ¹`, `adaptiveRankingDecoder` returns `1` for every `(C, f, codeVec)`, incurring
distortion `23 / 48 > Dstar + C_err / n` for sufficiently large `n`. -/
theorem disproof_thm_achievability :
    ¬ (∀ (M d N : ℕ), 2 ≤ M → 1 ≤ d → 2 ≤ N → ∀ [NeZero N]
        (𝒳 : Fin M → Type) [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
        [∀ m, MeasurableSingletonClass (𝒳 m)]
        (P : Measure ((∀ m : Fin M, 𝒳 m) × Fin N)) [IsProbabilityMeasure P]
        (E : Fin N → Fin d → ℝ), (∀ k : Fin N, ∑ i : Fin d, E k i ^ 2 = 1) →
        ∀ (modOf : Fin N → Fin M) (τ : Fin M → ℝ), (∀ m : Fin M, 0 < τ m) →
        ∀ (R : ℝ), 0 < R → R ≤ shannonEntropyRVReal Prod.fst P →
        ∀ (Dstar : ℝ), Dstar ∈ Set.Icc (0 : ℝ) 1 → 2 * Dstar ≤ 1 - 1 / (N : ℝ) →
        repairedRankingFanoBound N (shannonEntropyRVReal Prod.snd P) Dstar +
          modalitySkewCoeff P.fst * entropyImbalance P.fst = R →
        ∃ (C : Type) (_ : Fintype C) (f : (∀ m : Fin M, 𝒳 m) → PMF C)
          (codeVec : C → Fin d → ℝ) (C_err : ℝ),
          0 ≤ C_err ∧ retrievalEncoderMutualInfo P f ≤ R ∧
            ∀ n : ℕ, 1 ≤ n →
              retrievalExpectedDistortion P f
                (fun c ↦ adaptiveRankingDecoder E modOf τ (codeVec c)) ≤
                Dstar + C_err / (n : ℝ)) := by
  intro h
  obtain ⟨_, hsnd, _, hHfst, hHsnd, himb⟩ := diagFourJointPMF_props
  let P := diagFourJointPMF.toMeasure
  let E : Fin 4 → Fin 1 → ℝ := fun _ ↦ ![1]
  let modOf : Fin 4 → Fin 2 := fun _ ↦ 0
  let τ : Fin 2 → ℝ := ![1, 1]
  have hDstar_eq :
      repairedRankingFanoBound 4 (shannonEntropyRVReal Prod.snd P) 0 +
        modalitySkewCoeff P.fst * entropyImbalance P.fst = Real.log 4 := by
    rw [repairedRankingFanoBound_def, hHsnd, himb]; simp
  obtain ⟨C, _, f, codeVec, C_err, hC_err, -, hdist⟩ :=
    h 2 1 4 (le_refl 2) (le_refl 1) (by omega) (fun _ ↦ Fin 4) P E (fun _ ↦ by simp [E])
      modOf τ (fun m ↦ by fin_cases m <;> norm_num [τ]) (Real.log 4) (Real.log_pos (by norm_num))
      (by rw [hHfst]) 0 ⟨le_rfl, zero_le_one⟩ (by norm_num) hDstar_eq
  have hdec : ∀ c : C, adaptiveRankingDecoder E modOf τ (codeVec c) = 1 := fun c ↦ by
    have hscore_eq : adaptiveDecoderScore E modOf τ (codeVec c) = fun _ ↦ codeVec c 0 := by
      ext k
      change (∑ i : Fin 1, codeVec c i * E k i) / τ (modOf k) = codeVec c 0
      simp [E, modOf, τ]
    change scoreRankingPerm (adaptiveDecoderScore E modOf τ (codeVec c)) = 1
    rw [hscore_eq, scoreRankingPerm_const]
  have hval : retrievalExpectedDistortion P f
      (fun c ↦ adaptiveRankingDecoder E modOf τ (codeVec c)) = 23 / 48 := by
    simp_rw [hdec]
    exact counterexample_zero_embedding_achievability.{0, 0}.2 (∀ _ : Fin 2, Fin 4) P hsnd C f
  let n : ℕ := Nat.ceil (48 * C_err) + 1
  have hn1 : 1 ≤ n := by omega
  have hbound := hdist n hn1
  rw [hval] at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hceil : (48 : ℝ) * C_err < (n : ℝ) := by
    have hc := Nat.le_ceil (48 * C_err)
    have hsucc : (n : ℝ) = (Nat.ceil (48 * C_err) : ℝ) + 1 := by
      simp [n, Nat.cast_add, Nat.cast_one]
    linarith
  have hdiv : C_err / (n : ℝ) < 1 / 48 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]; linarith
  linarith

/-- Non-vacuity witness for all standing hypotheses of `thm:achievability`: on the correlated
`M = 2, N = 4` law `X = (Y, Y)`, `Y ~ Unif(Fin 4)`, orthonormal embeddings
`E k i = if k = i then 1 else 0`, `τ = ![1, 1]`, `R = log 4`, and `Dstar = 0` satisfy every
standing hypothesis and achieve `retrievalExpectedDistortion = 0 ≤ 0` and
`retrievalEncoderMutualInfo = log 4 ≤ R`. -/
theorem achievability_standing_hypotheses_nonvacuity :
    ∃ (P : Measure ((∀ _ : Fin 2, Fin 4) × Fin 4)) (_ : IsProbabilityMeasure P)
      (E : Fin 4 → Fin 4 → ℝ) (modOf : Fin 4 → Fin 2) (τ : Fin 2 → ℝ) (R Dstar : ℝ)
      (f : (∀ _ : Fin 2, Fin 4) → PMF (Fin 4)) (codeVec : Fin 4 → Fin 4 → ℝ),
      P = (PMF.uniformFintype (Fin 4)).toMeasure.map
          (fun y : Fin 4 ↦ ((fun _ : Fin 2 ↦ y), y)) ∧
        E = (fun k i ↦ if k = i then (1 : ℝ) else 0) ∧
        τ = ![1, 1] ∧ R = Real.log 4 ∧ Dstar = 0 ∧
        (∀ j k : Fin 4, ∑ i : Fin 4, E j i * E k i = if j = k then 1 else 0) ∧
        (∀ k : Fin 4, ∑ i : Fin 4, E k i ^ 2 = 1) ∧
        (∀ m : Fin 2, 0 < τ m) ∧ 0 < R ∧ R ≤ shannonEntropyRVReal Prod.fst P ∧
        Dstar ∈ Set.Icc (0 : ℝ) 1 ∧ 2 * Dstar ≤ 1 - 1 / (4 : ℝ) ∧
        repairedRankingFanoBound 4 (shannonEntropyRVReal Prod.snd P) Dstar +
          modalitySkewCoeff P.fst * entropyImbalance P.fst = R ∧
        retrievalEncoderMutualInfo P f = Real.log 4 ∧ retrievalEncoderMutualInfo P f ≤ R ∧
        retrievalExpectedDistortion P f
          (fun c ↦ adaptiveRankingDecoder E modOf τ (codeVec c)) = 0 ∧
        retrievalExpectedDistortion P f
          (fun c ↦ adaptiveRankingDecoder E modOf τ (codeVec c)) ≤ Dstar := by
  obtain ⟨hP_eq, _, hfst_pmf, hHfst, hHsnd, himb⟩ := diagFourJointPMF_props
  let P : Measure ((∀ _ : Fin 2, Fin 4) × Fin 4) := diagFourJointPMF.toMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let E : Fin 4 → Fin 4 → ℝ := fun k i ↦ if k = i then 1 else 0
  let modOf : Fin 4 → Fin 2 := fun _ ↦ 0
  let τ : Fin 2 → ℝ := ![1, 1]
  let f : (∀ _ : Fin 2, Fin 4) → PMF (Fin 4) := fun x ↦ PMF.pure (x 0)
  let codeVec : Fin 4 → Fin 4 → ℝ := fun c i ↦ if c = i then 1 else 0
  have hortho : ∀ j k : Fin 4, ∑ i : Fin 4, E j i * E k i = if j = k then 1 else 0 := fun j k ↦ by
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k
      · simp [E, hjk]
      · simp [E, hjk, Ne.symm hjk]
    · exact fun i _ hij ↦ by simp [E, hij.symm]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  have hnorm : ∀ k : Fin 4, ∑ i : Fin 4, E k i ^ 2 = 1 := fun k ↦ by
    have hkk := hortho k k
    simp only [↓reduceIte] at hkk
    convert hkk using 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hout : channelOutputPMF P.fst.toPMF f = PMF.uniformFintype (Fin 4) := by
    rw [channelOutputPMF_def, hfst_pmf, PMF.bind_map,
      show ((fun x : ∀ _ : Fin 2, Fin 4 ↦ f x) ∘ fun y : Fin 4 ↦ fun _ : Fin 2 ↦ y) = PMF.pure
        by ext y c; simp [f], PMF.bind_pure]
  have hmi : retrievalEncoderMutualInfo P f = Real.log 4 := by
    rw [retrievalEncoderMutualInfo_def, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    simp [f, pmfShannonEntropyReal_pure]
  have hscore : ∀ c k : Fin 4,
      adaptiveDecoderScore E modOf τ (codeVec c) k = if k = c then 1 else 0 := fun c k ↦ by
    change (∑ i : Fin 4, codeVec c i * E k i) / τ (modOf k) = if k = c then 1 else 0
    rw [show τ (modOf k) = 1 by simp [τ, modOf], div_one, Finset.sum_eq_single c]
    · by_cases hkc : k = c <;> simp [E, codeVec, hkc]
    · exact fun i _ hic ↦ by simp [codeVec, hic.symm]
    · exact fun hc ↦ False.elim (hc (Finset.mem_univ c))
  have htop0 : ∀ c : Fin 4, Tuple.sortDesc (adaptiveDecoderScore E modOf τ (codeVec c)) 0 = c :=
    fun c ↦ by
      by_contra hne
      obtain ⟨j, hj⟩ := (Tuple.sortDesc (adaptiveDecoderScore E modOf τ (codeVec c))).surjective c
      have hant := Tuple.antitone_sortDesc (adaptiveDecoderScore E modOf τ (codeVec c))
        (Fin.zero_le j)
      dsimp only [Function.comp_apply] at hant
      rw [hj, hscore, hscore] at hant
      simp [hne] at hant
      norm_num at hant
  have hdist_zero : ∀ c : Fin 4,
      rankingDistortion (adaptiveRankingDecoder E modOf τ (codeVec c)) c = 0 := fun c ↦ by
    rw [rankingDistortion_eq_zero_iff]
    have hsymm : (Tuple.sortDesc (adaptiveDecoderScore E modOf τ (codeVec c))).symm c = 0 := by
      rw [Equiv.symm_apply_eq]; exact (htop0 c).symm
    change
      (((Tuple.sortDesc (adaptiveDecoderScore E modOf τ (codeVec c))).symm c : Fin 4) : ℕ) = 0
    simp [hsymm]
  have hdist : retrievalExpectedDistortion P f
      (fun c ↦ adaptiveRankingDecoder E modOf τ (codeVec c)) = 0 := by
    rw [retrievalExpectedDistortion_def, show P = (PMF.uniformFintype (Fin 4)).toMeasure.map
        (fun y : Fin 4 ↦ ((fun _ : Fin 2 ↦ y), y)) from hP_eq,
      integral_map Measurable.of_discrete.aemeasurable Integrable.of_finite.aestronglyMeasurable]
    have hzero : ∀ y : Fin 4,
        (∑ c : Fin 4, (f (fun _ ↦ y) c).toReal *
          rankingDistortion (adaptiveRankingDecoder E modOf τ (codeVec c)) y) = 0 := fun y ↦ by
      rw [Finset.sum_eq_single y]
      · simp [hdist_zero y]
      · exact fun c _ hcy ↦ by simp [f, PMF.pure_apply, hcy]
      · exact fun hy ↦ False.elim (hy (Finset.mem_univ y))
    simp [hzero]
  refine ⟨P, hP, E, modOf, τ, Real.log 4, 0, f, codeVec, hP_eq, rfl, rfl, rfl, rfl, hortho,
    hnorm, fun m ↦ by fin_cases m <;> norm_num [τ], Real.log_pos (by norm_num),
    by rw [hHfst], ⟨le_rfl, zero_le_one⟩, by norm_num, ?_, hmi, hmi.le, hdist, hdist.le⟩
  rw [repairedRankingFanoBound_def, hHsnd, himb]; simp

end AchievabilityCounterexample

/-! ### Counterexample 8: Ranking loss not 1-Lipschitz in codeword (`sec/X_suppl.tex` S4) -/

section RankingDecoderNotLipschitzCounterexample

/-- **Counterexample to 1-Lipschitz loss in the codeword (`sec/X_suppl.tex:118-121`, Step S4)**:
For unit-norm document embeddings `E 0 = ![1]`, `E 1 = ![-1]` in `ℝ¹` and temperature `τ = 1`,
every `δ > 0` yields codewords `c₁ = ![δ]` and `c₂ = ![-δ]` at distance `2 δ` that flip the
score ordering between documents `0` and `1`, switching `adaptiveRankingDecoder` from `1` to
`Equiv.swap 0 1` and producing a discontinuous distortion jump of `1 / 2` at `y = 0`, independent
of `δ`. -/
theorem counterexample_ranking_decoder_not_lipschitz :
    let E : Fin 2 → Fin 1 → ℝ := ![ ![1], ![-1] ]
    let τ : ℝ := 1
    (∀ y : Fin 2, ∑ j : Fin 1, E y j ^ 2 = 1) ∧
      ∀ δ : ℝ, 0 < δ →
        let c₁ : Fin 1 → ℝ := ![δ]
        let c₂ : Fin 1 → ℝ := ![-δ]
        |c₁ 0 - c₂ 0| = 2 * δ ∧
          (∑ j : Fin 1, c₁ j * E 1 j) / τ < (∑ j : Fin 1, c₁ j * E 0 j) / τ ∧
          (∑ j : Fin 1, c₂ j * E 0 j) / τ < (∑ j : Fin 1, c₂ j * E 1 j) / τ ∧
          adaptiveRankingDecoder (M := 1) E (fun _ ↦ 0) (fun _ ↦ τ) c₁ = 1 ∧
          adaptiveRankingDecoder (M := 1) E (fun _ ↦ 0) (fun _ ↦ τ) c₂ = Equiv.swap 0 1 ∧
          |rankingDistortion (1 : Equiv.Perm (Fin 2)) 0 -
            rankingDistortion (Equiv.swap (0 : Fin 2) 1) 0| = 1 / 2 := by
  intro E τ
  refine ⟨fun y ↦ by fin_cases y <;> simp [E], fun δ hδ ↦ ?_⟩
  intro c₁ c₂
  have hdist : |c₁ 0 - c₂ 0| = 2 * δ := by
    simp only [c₁, c₂, Matrix.cons_val_zero]
    rw [show δ - -δ = 2 * δ by ring, abs_of_pos (by linarith)]
  have h1 : (∑ j : Fin 1, c₁ j * E 1 j) / τ < (∑ j : Fin 1, c₁ j * E 0 j) / τ := by
    simp only [c₁, E, τ, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; linarith
  have h2 : (∑ j : Fin 1, c₂ j * E 0 j) / τ < (∑ j : Fin 1, c₂ j * E 1 j) / τ := by
    simp only [c₂, E, τ, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; linarith
  have hjmp :
      |rankingDistortion (1 : Equiv.Perm (Fin 2)) 0 -
        rankingDistortion (Equiv.swap (0 : Fin 2) 1) 0| = 1 / 2 := by
    rw [rankingDistortion_def, rankingDistortion_def, reciprocalRank_def, reciprocalRank_def,
      Equiv.Perm.one_apply, Equiv.swap_apply_left, Fin.val_zero, Fin.val_one]; norm_num
  exact ⟨hdist, h1, h2, scoreRankingPerm_fin_two_of_gt h1, scoreRankingPerm_fin_two_of_lt h2, hjmp⟩

/-- Direct negation disproof of Lipschitz continuity of `adaptiveRankingDecoder` distortion in the
codeword (`sec/X_suppl.tex:118-121`, Step S4). -/
theorem disproof_ranking_decoder_lipschitz :
    ¬ (∃ L : ℝ, ∀ (E : Fin 2 → Fin 1 → ℝ) (τ : ℝ),
        (∀ y : Fin 2, ∑ j : Fin 1, E y j ^ 2 = 1) → 0 < τ →
        ∀ c₁ c₂ : Fin 1 → ℝ,
          |rankingDistortion (adaptiveRankingDecoder (M := 1) E (fun _ ↦ 0) (fun _ ↦ τ) c₁) 0 -
            rankingDistortion
              (adaptiveRankingDecoder (M := 1) E (fun _ ↦ 0) (fun _ ↦ τ) c₂) 0| ≤
            L * |c₁ 0 - c₂ 0|) := by
  rintro ⟨L, hL⟩
  set δ : ℝ := 1 / (8 * (|L| + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨hnorm, hspec⟩ := counterexample_ranking_decoder_not_lipschitz
  obtain ⟨hdist, _, _, hdec1, hdec2, hjmp⟩ := hspec δ hδ
  have hbound := hL ![ ![1], ![-1] ] 1 hnorm zero_lt_one ![δ] ![-δ]
  rw [hdec1, hdec2, hjmp, hdist] at hbound
  have hL_le : L * (2 * δ) ≤ |L| * (2 * δ) :=
    mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
  have hprod : |L| * (2 * δ) < 1 / 2 := by
    have hpos : 0 < |L| + 1 := by positivity
    rw [show |L| * (2 * δ) = |L| / (4 * (|L| + 1)) by dsimp [δ]; field_simp; ring,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [abs_nonneg L]
  linarith

end RankingDecoderNotLipschitzCounterexample

/-! ### Counterexample 9: Temperature-tie discontinuity of `adaptiveRankingDecoder` -/

section TemperatureTieDiscontinuityCounterexample

/-- **Counterexample to temperature Lipschitz stability across a score tie (`sec/X_suppl.tex`
Step S4)**:
For fixed unit-norm embeddings `E = ![ ![1, 0], ![0, 1] ]` with `modOf = ![0, 1]` and fixed
codeword `c = ![1, 2]`, the temperature vector `τ₀ = ![1, 2]` creates a score tie between
documents `0` and `1`. For any `0 < δ < 1`, perturbing `τ` to `τ₁ = ![1, 2 + δ]` vs.
`τ₂ = ![1, 2 - δ]` (at distance `|τ₁ 1 - τ₂ 1| = 2 δ`) flips `adaptiveRankingDecoder E modOf τ₁ c`
from `1` to `Equiv.swap 0 1`, jumping `rankingDistortion ... 0` by `1 / 2`. -/
theorem counterexample_argmax_temperature_not_lipschitz :
    let E : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
    let modOf : Fin 2 → Fin 2 := ![0, 1]
    let c : Fin 2 → ℝ := ![1, 2]
    let τ₀ : Fin 2 → ℝ := ![1, 2]
    (∀ y : Fin 2, ∑ j : Fin 2, E y j ^ 2 = 1) ∧
      adaptiveDecoderScore E modOf τ₀ c 0 = adaptiveDecoderScore E modOf τ₀ c 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        let τ₁ : Fin 2 → ℝ := ![1, 2 + δ]
        let τ₂ : Fin 2 → ℝ := ![1, 2 - δ]
        (∀ m : Fin 2, 0 < τ₁ m ∧ 0 < τ₂ m) ∧
          |τ₁ 1 - τ₂ 1| = 2 * δ ∧
          adaptiveRankingDecoder E modOf τ₁ c = 1 ∧
          adaptiveRankingDecoder E modOf τ₂ c = Equiv.swap 0 1 ∧
          |rankingDistortion (adaptiveRankingDecoder E modOf τ₁ c) 0 -
            rankingDistortion (adaptiveRankingDecoder E modOf τ₂ c) 0| = 1 / 2 := by
  intro E modOf c τ₀
  have hnorm : ∀ y : Fin 2, ∑ j : Fin 2, E y j ^ 2 = 1 := fun y ↦ by
    fin_cases y <;> simp [E, Fin.sum_univ_two]
  have htie : adaptiveDecoderScore E modOf τ₀ c 0 = adaptiveDecoderScore E modOf τ₀ c 1 := by
    change (∑ i : Fin 2, c i * E 0 i) / τ₀ (modOf 0) =
      (∑ i : Fin 2, c i * E 1 i) / τ₀ (modOf 1)
    simp only [Fin.sum_univ_two, E, modOf, c, τ₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  refine ⟨hnorm, htie, fun δ hδ0 hδ1 ↦ ?_⟩
  intro τ₁ τ₂
  have hpos : ∀ m : Fin 2, 0 < τ₁ m ∧ 0 < τ₂ m := by
    refine Fin.forall_fin_two.mpr ⟨⟨by simp [τ₁], by simp [τ₂]⟩, ⟨?_, ?_⟩⟩
    · simp only [τ₁, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · simp only [τ₂, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  have hdist : |τ₁ 1 - τ₂ 1| = 2 * δ := by
    simp only [τ₁, τ₂, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (2 + δ) - (2 - δ) = 2 * δ by ring, abs_of_pos (by linarith)]
  have hs1 : adaptiveDecoderScore E modOf τ₁ c 1 < adaptiveDecoderScore E modOf τ₁ c 0 := by
    change (∑ i : Fin 2, c i * E 1 i) / τ₁ (modOf 1) <
      (∑ i : Fin 2, c i * E 0 i) / τ₁ (modOf 0)
    simp only [Fin.sum_univ_two, E, modOf, c, τ₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, mul_one, div_one]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hs2 : adaptiveDecoderScore E modOf τ₂ c 0 < adaptiveDecoderScore E modOf τ₂ c 1 := by
    change (∑ i : Fin 2, c i * E 0 i) / τ₂ (modOf 0) <
      (∑ i : Fin 2, c i * E 1 i) / τ₂ (modOf 1)
    simp only [Fin.sum_univ_two, E, modOf, c, τ₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, mul_one, div_one]
    exact (one_lt_div (by linarith)).mpr (by linarith)
  have hdec1 : adaptiveRankingDecoder E modOf τ₁ c = 1 := scoreRankingPerm_fin_two_of_gt hs1
  have hdec2 : adaptiveRankingDecoder E modOf τ₂ c = Equiv.swap 0 1 :=
    scoreRankingPerm_fin_two_of_lt hs2
  have hjmp :
      |rankingDistortion (adaptiveRankingDecoder E modOf τ₁ c) 0 -
        rankingDistortion (adaptiveRankingDecoder E modOf τ₂ c) 0| = 1 / 2 := by
    rw [hdec1, hdec2, rankingDistortion_def, rankingDistortion_def, reciprocalRank_def,
      reciprocalRank_def, Equiv.Perm.one_apply, Equiv.swap_apply_left, Fin.val_zero, Fin.val_one]
    norm_num
  exact ⟨hpos, hdist, hdec1, hdec2, hjmp⟩

end TemperatureTieDiscontinuityCounterexample

/-! ### Counterexample 11: Unit-norm discrete codebook entropy bound (`eq:contrastive-gap`) -/

section UnitNormCodebookEntropyCounterexample

/-- **Counterexample to $H(C) \le d \log \sqrt{e \pi}$ (`sec/1_intro.tex:205-207`,
`eq:contrastive-gap`)**:
In dimension $d = 2$, the $9$ equally spaced unit-norm vectors
$q_j = (\cos(2\pi j / 9), \sin(2\pi j / 9)) \in \mathbb{R}^2$ satisfy $\sum_i q_{j, i}^2 = 1$,
while the uniform deterministic encoder `enc = id` on `Fin 9 × Fin 2` achieves discrete rate
$I(X; C) = H(C) = \log 9 > \log(e \pi) = 2 \log \sqrt{e \pi}$. -/
theorem counterexample_unit_norm_codebook_entropy :
    let q : Fin 9 → Fin 2 → ℝ := fun j ↦
      ![Real.cos (2 * Real.pi * (j : ℝ) / 9), Real.sin (2 * Real.pi * (j : ℝ) / 9)]
    let enc : Fin 9 → Fin 9 := id
    let P : Measure (Fin 9 × Fin 2) :=
      (PMF.uniformFintype (Fin 9)).toMeasure.prod (PMF.uniformFintype (Fin 2)).toMeasure
    (∀ j : Fin 9, ∑ i : Fin 2, q j i ^ 2 = 1) ∧
      (2 : ℝ) * Real.log (Real.sqrt (Real.exp 1 * Real.pi)) <
        retrievalEncoderMutualInfo P (fun x ↦ PMF.pure (enc x)) := by
  intro q enc P
  have hnorm : ∀ j : Fin 9, ∑ i : Fin 2, q j i ^ 2 = 1 := fun j ↦ by
    simp only [q, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact Real.cos_sq_add_sin_sq _
  have hmi : retrievalEncoderMutualInfo P (fun x ↦ PMF.pure (enc x)) = Real.log 9 := by
    rw [retrievalEncoderMutualInfo_def]
    have hid : (fun x : Fin 9 ↦ PMF.pure (enc x)) = fun x ↦ PMF.pure x := rfl
    have hfst : P.fst = (PMF.uniformFintype (Fin 9)).toMeasure := Measure.fst_prod
    rw [hid, channelMutualInfoNat_idChannel, ← shannonEntropyReal_toMeasure,
      Measure.toPMF_toMeasure,
      hfst, shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
      Fintype.card_fin]
    norm_num
  have hlt : (2 : ℝ) * Real.log (Real.sqrt (Real.exp 1 * Real.pi)) < Real.log 9 := by
    rw [Real.log_sqrt (mul_nonneg (Real.exp_pos 1).le Real.pi_pos.le)]
    have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hprod : Real.exp 1 * Real.pi < 9 := by
      nlinarith [Real.exp_pos 1, Real.pi_pos]
    have hlog : Real.log (Real.exp 1 * Real.pi) < Real.log 9 :=
      Real.log_lt_log (mul_pos (Real.exp_pos 1) Real.pi_pos) hprod
    linarith
  exact ⟨hnorm, hmi ▸ hlt⟩

end UnitNormCodebookEntropyCounterexample

/-! ### Counterexample 12: Empirical entropy concentration (`eq:entropy-concentration`) -/

section EntropyConcentrationCounterexample

/-- **Counterexample to Paninski's empirical entropy concentration bound
(`eq:entropy-concentration`, `sec/X_suppl.tex:26-32`)**:
For sample size $n = 4$, alphabet $\mathcal{A} = \mathrm{Fin}\,64$, uniform $p$, and $t = \log 16$,
every empirical PMF on $4$ samples has support of size at most $4$ and hence entropy $\le \log 4$,
so $|\widehat{H} - H| \ge \log 64 - \log 4 = \log 16$ almost surely (measure $1$), whereas the
claimed bound evaluates to $2 \exp(-4 (\log 16)^2 / (2 (\log 64)^2)) = 2 e^{-8/9} < 1$. -/
theorem counterexample_eq_entropy_concentration :
    let p : PMF (Fin 64) := PMF.uniformFintype (Fin 64)
    0 < Real.log 16 ∧
      (Measure.pi fun _ : Fin 4 ↦ p.toMeasure).real
        {x : Fin 4 → Fin 64 |
          Real.log 16 ≤
            |pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF x) -
              pmfShannonEntropyReal p|} = 1 ∧
      2 * Real.exp (-((4 : ℝ) * (Real.log 16) ^ 2) / (2 * (Real.log (64 : ℝ)) ^ 2)) < 1 ∧
      2 * Real.exp (-((4 : ℝ) * (Real.log 16) ^ 2) / (2 * (Real.log (64 : ℝ)) ^ 2)) <
        (Measure.pi fun _ : Fin 4 ↦ p.toMeasure).real
          {x : Fin 4 → Fin 64 |
            Real.log 16 ≤
              |pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF x) -
                pmfShannonEntropyReal p|} := by
  intro p
  have hp_ent : pmfShannonEntropyReal p = Real.log 64 := by
    rw [(pmfShannonEntropyReal_eq_log_card_iff p).mpr rfl, Fintype.card_fin]; norm_num
  have h_all : ∀ x : Fin 4 → Fin 64,
      Real.log 16 ≤
        |pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF x) - pmfShannonEntropyReal p| := by
    intro x
    let S : Finset (Fin 64) := Finset.univ.image x
    have hS_pos : 0 < S.card :=
      Finset.card_pos.mpr ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_univ 0)⟩
    have hS_le : S.card ≤ 4 := Finset.card_image_le.trans (by simp)
    have hzero : ∀ a : Fin 64, a ∉ S → ProbabilityTheory.empiricalPMF x a = 0 := fun a ha ↦ by
      have hcnt : ProbabilityTheory.empiricalCount x a = 0 :=
        (ProbabilityTheory.empiricalCount_eq_zero_iff x a).mpr fun i hxi ↦
          ha (hxi ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
      simp [ProbabilityTheory.empiricalPMF_apply, ProbabilityTheory.empiricalDist_apply, hcnt]
    have hsum_q : ∑ a : {a : Fin 64 // a ∈ S}, ProbabilityTheory.empiricalPMF x a.1 = 1 := by
      rw [Finset.sum_coe_sort S (fun a ↦ ProbabilityTheory.empiricalPMF x a),
        Finset.sum_subset (Finset.subset_univ S) (fun a _ ha ↦ hzero a ha)]
      exact (tsum_fintype (f := fun a ↦ ProbabilityTheory.empiricalPMF x a)
        (L := SummationFilter.unconditional _)).symm.trans
        (ProbabilityTheory.empiricalPMF x).tsum_coe
    let q : PMF {a : Fin 64 // a ∈ S} :=
      PMF.ofFintype (fun a ↦ ProbabilityTheory.empiricalPMF x a.1) hsum_q
    have hmap_q : q.map Subtype.val = ProbabilityTheory.empiricalPMF x := by
      ext a
      rw [PMF.map_apply, tsum_fintype]
      by_cases ha : a ∈ S
      · rw [Finset.sum_eq_single ⟨a, ha⟩]
        · simp [q, PMF.ofFintype_apply]
        · exact fun b _ hb ↦ by simp [show a ≠ b.1 from fun h ↦ hb (Subtype.ext h.symm)]
        · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
      · rw [hzero a ha, Finset.sum_eq_zero]
        exact fun b _ ↦ by simp [show a ≠ b.1 from fun h ↦ ha (h ▸ b.2)]
    have hent_le : pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF x) ≤ Real.log 4 := by
      rw [← hmap_q, pmfShannonEntropyReal_map_of_injective q Subtype.val_injective]
      refine (pmfShannonEntropyReal_le_log_card q).trans ?_
      rw [Fintype.card_coe]
      exact Real.log_le_log (by exact_mod_cast hS_pos) (by exact_mod_cast hS_le)
    have hlog64 : Real.log (64 : ℝ) = Real.log 16 + Real.log 4 := by
      rw [show (64 : ℝ) = 16 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hdiff : Real.log 16 ≤
        pmfShannonEntropyReal p - pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF x) := by
      rw [hp_ent]; linarith
    exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hprob : (Measure.pi fun _ : Fin 4 ↦ p.toMeasure).real
      {x : Fin 4 → Fin 64 |
        Real.log 16 ≤
          |pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF x) -
            pmfShannonEntropyReal p|} = 1 := by
    have hset : {x : Fin 4 → Fin 64 | Real.log 16 ≤
        |pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF x) - pmfShannonEntropyReal p|} =
        Set.univ := Set.eq_univ_iff_forall.mpr h_all
    rw [hset, probReal_univ]
  have hrhs_lt : 2 * Real.exp (-((4 : ℝ) * (Real.log 16) ^ 2) / (2 * (Real.log (64 : ℝ)) ^ 2)) <
      1 := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; ring
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [show -((4 : ℝ) * (Real.log 16) ^ 2) / (2 * (Real.log (64 : ℝ)) ^ 2) = -(8 / 9) by
        rw [h16, h64]; field_simp; norm_num,
      Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
    have hpow : (2 : ℝ) ^ 9 < (Real.exp (8 / 9 : ℝ)) ^ 9 := by
      rw [← Real.exp_nat_mul, show (9 : ℕ) * (8 / 9 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      have he8 : (2.7 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      linarith [show (2 : ℝ) ^ 9 < (2.7 : ℝ) ^ 8 by norm_num]
    exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp hpow
  exact ⟨Real.log_pos (by norm_num), hprob, hrhs_lt, hprob ▸ hrhs_lt⟩

end EntropyConcentrationCounterexample

end Papers.arxiv_2509_11054

end
