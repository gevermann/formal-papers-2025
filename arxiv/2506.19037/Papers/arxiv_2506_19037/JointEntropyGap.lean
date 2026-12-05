module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Haim Permuter, Eliya
   Nachmani, "Plan for Speed: Dilated Scheduling for Masked Diffusion Language Models",
   arXiv:2506.19037 (v1), https://arxiv.org/abs/2506.19037v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.MarkovChain
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Papers.arxiv_2506_19037.FastMixingMI
public import Papers.arxiv_2506_19037.PlannerObjective
public import Papers.arxiv_2506_19037.Schedule

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Joint Entropy Gap Bounds and End-to-End DUS Surrogate Tightness

Formalizes Lemma `lemma:joint_entropy_bound` (`eq:joint_entropy_bound`, Appendix
`app:joint_entropy_restate_proof`) from Luxembourg, Permuter, and Nachmani
(`arXiv:2506.19037v1`), together with the end-to-end entropy gap bound along the DUS schedule
for fast-mixing VLMCs.

## Main declarations

- `condMutualInfoRVReal_le_toReal_mutualInfoRV_prod`: unconditional upper bound
  `I(U; V | W) ≤ I(U; (V, W))` for finite discrete random variables.
- `entropyGap_le_of_fastMixing_sep`, `entropyGap_le_of_fastMixing_past`: geometric upper bounds
  `Δ(I; X_U) ≤ ((|I| - 1 : ℕ) : ℝ) * C * ρ ^ d` for `d`-separated blocks `I` conditioned on
  either a separated context `U` (`d ≤ |u - i|`) or a strictly past context `U` (`u < i`).
- `jointEntropy_sub_marginals_eps_of_fastMixing_sep`,
  `jointEntropy_sub_marginals_eps_of_fastMixing_past`: the `∀ ε > 0, ∃ D_ε` threshold form of
  `lemma:joint_entropy_bound` (`eq:joint_entropy_bound`).
- `dus_round_entropyGap_le`, `dus_round_entropyGap_two_pow_le`,
  `dus_round_surrogate_excess_le`: end-to-end DUS + fast-mixing VLMC bounds on `entropyGap` and
  `parallelMarginalsLoss - idealJointLoss`.

## Source correspondence

- `lemma:joint_entropy_bound` (`eq:joint_entropy_bound`), Appendix `app:joint_entropy_restate_proof`
  (`arXiv:2506.19037v1`, lines 458–468, 863–915), combined with `sec:dus` (`eq:dus_settings`,
  `eq:dus_process`) and `cor:gap_minimization_principle`.

## Formalization Notes

- As printed, `lemma:joint_entropy_bound` leaves the conditioning state `S_t` unconstrained and
  asserts a bound across arbitrary realizations of `S_t` (line 876); both are false in general
  (witnessed in `ErrataWitnesses.lean`). Conditioning on `S_t = X_U` for a separated or past
  context set `U` repairs the statement with sharp constant `(|I| - 1) * C * ρ ^ d`.
-/

public section

namespace Papers.arxiv_2506_19037

open MeasureTheory InformationTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Conditional Mutual Information Bound -/

/-- For finite-alphabet random variables `U, V, W`, conditional mutual information satisfies
`I(U; V | W) ≤ I(U; (V, W))`. -/
theorem condMutualInfoRVReal_le_toReal_mutualInfoRV_prod {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P ≤ (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal := by
  have h1 : condMutualInfoRVReal U V W P =
      condEntropyRVReal U W P - condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P :=
    condMutualInfoRVReal_eq_cond_sub hU hV hW
  have h2 : condEntropyRVReal U W P ≤ shannonEntropyRVReal U P :=
    condEntropyRVReal_le_shannonEntropyRVReal hU hW
  have h3 : (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal =
      shannonEntropyRVReal U P - condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hV.prodMk hW)
  linarith

/-! ### 2. Repaired `lemma:joint_entropy_bound` for Separated and Past Contexts -/

private lemma entropyGap_le_of_cond_sep {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t, Measurable (X t)) {C ρ : ℝ}
    (hblock : ∀ (j : ℤ) (W : Finset ℤ) (d : ℕ), 1 ≤ d →
      (∀ w ∈ W, d ≤ Int.natAbs (w - j)) →
        (mutualInfoRV (X j) (coordBlock (fun t ↦ X t) W) P).toReal ≤ C * ρ ^ d)
    {I U : Finset ℤ} {d : ℕ} (hd1 : 1 ≤ d)
    (hI_sep : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → d ≤ Int.natAbs (i₁ - i₂))
    (hU_cond : (∀ u ∈ U, ∀ i ∈ I, d ≤ Int.natAbs (u - i)) ∨ (∀ u ∈ U, ∀ i ∈ I, u < i)) :
    entropyGap X P I (coordBlock (fun i ↦ X i) U) ≤
      ((I.card - 1 : ℕ) : ℝ) * C * ρ ^ d := by
  classical
  let _ : DiscreteMeasurableSpace V := MeasurableSingletonClass.toDiscreteMeasurableSpace
  let l : List ℤ := I.sort (· ≤ ·)
  have hnodup : l.Nodup := I.sort_nodup _
  have hl : l.toFinset = I := I.sort_toFinset _
  have hsort : l.SortedLT := I.sortedLT_sort
  have hlen : l.length = I.card := I.length_sort _
  have hS : AEMeasurable (coordBlock (fun i ↦ X i) U) P :=
    aemeasurable_coordBlock (fun i ↦ (hX i).aemeasurable) U
  rw [entropyGap_eq_sum_condMutualInfo X P (fun i ↦ (hX i).aemeasurable) hS I l hnodup hl]
  have hpair_lt : ∀ a b (ha : a < l.length) (hb : b < l.length), a < b → l[a] < l[b] :=
    List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hsort)
  have hterm : ∀ j : Fin (l.length - 1),
      condMutualInfoRVReal (X l[j.1 + 1]) (fun ω (r : Fin (j.1 + 1)) ↦ X l[r.1] ω)
        (coordBlock (fun i ↦ X i) U) P ≤ C * ρ ^ d := by
    intro j
    have hj_lt : j.1 + 1 < l.length := by omega
    let i_next : ℤ := l[j.1 + 1]
    have hi_next_mem : i_next ∈ I := (I.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_lt)
    let pref : Finset ℤ := Finset.univ.image fun r : Fin (j.1 + 1) ↦ l[r.1]
    let W : Finset ℤ := U ∪ pref
    have hsep_W : ∀ w ∈ W, d ≤ Int.natAbs (w - i_next) := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwU | hwP
      · rcases hU_cond with hU_sep | hU_lt
        · exact hU_sep w hwU i_next hi_next_mem
        · have hj_len : j.1 < l.length := by omega
          have h0_len : 0 < l.length := by omega
          have hl0_mem : l[0] ∈ I := (I.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_len)
          have hlj_mem : l[j.1] ∈ I := (I.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_len)
          have hl0_le_lj : l[0] ≤ l[j.1] := by
            rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
            · simp [hj0]
            · exact (hpair_lt 0 j.1 h0_len hj_len hj_pos).le
          have hlj_lt_next : l[j.1] < i_next := hpair_lt j.1 (j.1 + 1) hj_len hj_lt (by omega)
          have hsep_j : d ≤ Int.natAbs (l[j.1] - i_next) :=
            hI_sep l[j.1] hlj_mem i_next hi_next_mem hlj_lt_next.ne
          have hw_lt_l0 : w < l[0] := hU_lt w hwU l[0] hl0_mem
          omega
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hwP
        have hr_lt : r.1 < l.length := by omega
        have hlr_mem : l[r.1] ∈ I := (I.mem_sort (· ≤ ·)).mp (List.getElem_mem hr_lt)
        have hlr_lt_next : l[r.1] < i_next := hpair_lt r.1 (j.1 + 1) hr_lt hj_lt r.isLt
        exact hI_sep l[r.1] hlr_mem i_next hi_next_mem hlr_lt_next.ne
    have hcmi := condMutualInfoRVReal_le_toReal_mutualInfoRV_prod
      (X i_next) (fun ω (r : Fin (j.1 + 1)) ↦ X l[r.1] ω)
      (coordBlock (fun i ↦ X i) U) P
      (hX i_next).aemeasurable (AEMeasurable.of_eval fun r ↦ (hX l[r.1]).aemeasurable) hS
    let g : (∀ _ : W, V) → (Fin (j.1 + 1) → V) × (∀ _ : U, V) := fun y ↦
      (fun r ↦ y ⟨l[r.1], Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩,
        fun u ↦ y ⟨u.1, Finset.mem_union_left _ u.2⟩)
    have hg : Measurable g := Measurable.prodMk
      (Measurable.of_eval fun r ↦ measurable_pi_apply _)
      (Measurable.of_eval fun u ↦ measurable_pi_apply _)
    have hcomp : g ∘ coordBlock (fun t ↦ X t) W =
        fun ω ↦ ((fun r : Fin (j.1 + 1) ↦ X l[r.1] ω), coordBlock (fun i ↦ X i) U ω) := rfl
    have hDPI := mutualInfoRV_comp_le (P := P) (hX i_next).aemeasurable
      (measurable_coordBlock hX W).aemeasurable measurable_id hg
    rw [Function.id_comp, hcomp] at hDPI
    have hne_top : mutualInfoRV (X i_next) (coordBlock (fun t ↦ X t) W) P ≠ ∞ := by
      rw [mutualInfoRV_def]
      exact mutualInfo_ne_top_of_fintype _
    exact hcmi.trans ((ENNReal.toReal_mono hne_top hDPI).trans (hblock i_next W d hd1 hsep_W))
  calc ∑ j : Fin (l.length - 1),
        condMutualInfoRVReal (X l[j.1 + 1]) (fun ω (r : Fin (j.1 + 1)) ↦ X l[r.1] ω)
          (coordBlock (fun i ↦ X i) U) P
      ≤ ∑ _j : Fin (l.length - 1), (C * ρ ^ d) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((I.card - 1 : ℕ) : ℝ) * (C * ρ ^ d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlen]
    _ = ((I.card - 1 : ℕ) : ℝ) * C * ρ ^ d := by ring

/-- Quantitative entropy gap bound under `IsFastMixingVLMC` when the active indices `I` are
pairwise `d`-separated (`1 ≤ d`) and the revealed context `U` is `d`-separated from `I`. -/
theorem entropyGap_le_of_fastMixing_sep {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    (hX : ∀ t, Measurable (X t)) (hVLMC : IsFastMixingVLMC X P L) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (I U : Finset ℤ) (d : ℕ), 1 ≤ d →
        (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → d ≤ Int.natAbs (i₁ - i₂)) →
        (∀ u ∈ U, ∀ i ∈ I, d ≤ Int.natAbs (u - i)) →
          entropyGap X P I (coordBlock (fun i ↦ X i) U) ≤
            ((I.card - 1 : ℕ) : ℝ) * C * ρ ^ d := by
  obtain ⟨C, hC, ρ, hρ, hblock⟩ := hVLMC.exists_block_mi_bound hX
  exact ⟨C, hC, ρ, hρ, fun I U d hd1 hI hU ↦
    entropyGap_le_of_cond_sep hX hblock hd1 hI (Or.inl hU)⟩

/-- Quantitative entropy gap bound under `IsFastMixingVLMC` when the active indices `I` are
pairwise `d`-separated (`1 ≤ d`) and the revealed context `U` lies strictly to the left of `I`
(`∀ u ∈ U, ∀ i ∈ I, u < i`), even when `min I` sits immediately adjacent to `max U`. -/
theorem entropyGap_le_of_fastMixing_past {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    (hX : ∀ t, Measurable (X t)) (hVLMC : IsFastMixingVLMC X P L) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (I U : Finset ℤ) (d : ℕ), 1 ≤ d →
        (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → d ≤ Int.natAbs (i₁ - i₂)) →
        (∀ u ∈ U, ∀ i ∈ I, u < i) →
          entropyGap X P I (coordBlock (fun i ↦ X i) U) ≤
            ((I.card - 1 : ℕ) : ℝ) * C * ρ ^ d := by
  obtain ⟨C, hC, ρ, hρ, hblock⟩ := hVLMC.exists_block_mi_bound hX
  exact ⟨C, hC, ρ, hρ, fun I U d hd1 hI hU ↦
    entropyGap_le_of_cond_sep hX hblock hd1 hI (Or.inr hU)⟩

private lemma exists_threshold_mul_pow_le {C ρ : ℝ} (hC : 0 ≤ C) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ d : ℕ, D ≤ d → ((k : ℝ) * C) * ρ ^ d ≤ ε := by
  have htend : Tendsto (fun d : ℕ ↦ ((k : ℝ) * C) * ρ ^ d) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul
      ((k : ℝ) * C)
  obtain ⟨D₀, hD₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨max 1 D₀, le_max_left 1 D₀, fun d hd ↦ ?_⟩
  have hbd := hD₀ d ((le_max_right 1 D₀).trans hd)
  rw [Real.dist_eq, sub_zero] at hbd
  have hnn : 0 ≤ ((k : ℝ) * C) * ρ ^ d :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hC) (pow_nonneg hρ.1.le d)
  rw [abs_of_nonneg hnn] at hbd
  exact hbd.le

/-- Repaired asymptotic `lemma:joint_entropy_bound` (`eq:joint_entropy_bound`) for a revealed
context `S_t = coordBlock X U` separated from `I` by at least `d`. -/
theorem jointEntropy_sub_marginals_eps_of_fastMixing_sep {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    (hX : ∀ t, Measurable (X t)) (hVLMC : IsFastMixingVLMC X P L)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧
      ∀ (I U : Finset ℤ) (d : ℕ), I.card ≤ k → D ≤ d →
        (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → d ≤ Int.natAbs (i₁ - i₂)) →
        (∀ u ∈ U, ∀ i ∈ I, d ≤ Int.natAbs (u - i)) →
          (∑ i ∈ I, condEntropyRVReal (X i) (coordBlock (fun r ↦ X r) U) P) - ε ≤
            condEntropyRVReal (coordBlock (fun r ↦ X r) I)
              (coordBlock (fun r ↦ X r) U) P := by
  obtain ⟨C, hC, ρ, hρ, hgap⟩ := entropyGap_le_of_fastMixing_sep hX hVLMC
  obtain ⟨D, hD1, hD⟩ := exists_threshold_mul_pow_le hC hρ k hε
  refine ⟨D, hD1, fun I U d hcard hd hI hU ↦ ?_⟩
  have h1 := hgap I U d (hD1.trans hd) hI hU
  have hcard_le : ((I.card - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.sub_le I.card 1).trans hcard
  have h2 : ((I.card - 1 : ℕ) : ℝ) * C * ρ ^ d ≤ ((k : ℝ) * C) * ρ ^ d := by
    have hCρ : 0 ≤ C * ρ ^ d := mul_nonneg hC (pow_nonneg hρ.1.le d)
    calc ((I.card - 1 : ℕ) : ℝ) * C * ρ ^ d
        = ((I.card - 1 : ℕ) : ℝ) * (C * ρ ^ d) := by ring
      _ ≤ (k : ℝ) * (C * ρ ^ d) := mul_le_mul_of_nonneg_right hcard_le hCρ
      _ = ((k : ℝ) * C) * ρ ^ d := by ring
  have h3 := (h1.trans h2).trans (hD d hd)
  rw [entropyGap_def] at h3
  linarith

/-- Repaired asymptotic `lemma:joint_entropy_bound` (`eq:joint_entropy_bound`) for a strictly
past revealed context `S_t = coordBlock X U` (`∀ u ∈ U, ∀ i ∈ I, u < i`). -/
theorem jointEntropy_sub_marginals_eps_of_fastMixing_past {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    (hX : ∀ t, Measurable (X t)) (hVLMC : IsFastMixingVLMC X P L)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧
      ∀ (I U : Finset ℤ) (d : ℕ), I.card ≤ k → D ≤ d →
        (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → d ≤ Int.natAbs (i₁ - i₂)) →
        (∀ u ∈ U, ∀ i ∈ I, u < i) →
          (∑ i ∈ I, condEntropyRVReal (X i) (coordBlock (fun r ↦ X r) U) P) - ε ≤
            condEntropyRVReal (coordBlock (fun r ↦ X r) I)
              (coordBlock (fun r ↦ X r) U) P := by
  obtain ⟨C, hC, ρ, hρ, hgap⟩ := entropyGap_le_of_fastMixing_past hX hVLMC
  obtain ⟨D, hD1, hD⟩ := exists_threshold_mul_pow_le hC hρ k hε
  refine ⟨D, hD1, fun I U d hcard hd hI hU ↦ ?_⟩
  have h1 := hgap I U d (hD1.trans hd) hI hU
  have hcard_le : ((I.card - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.sub_le I.card 1).trans hcard
  have h2 : ((I.card - 1 : ℕ) : ℝ) * C * ρ ^ d ≤ ((k : ℝ) * C) * ρ ^ d := by
    have hCρ : 0 ≤ C * ρ ^ d := mul_nonneg hC (pow_nonneg hρ.1.le d)
    calc ((I.card - 1 : ℕ) : ℝ) * C * ρ ^ d
        = ((I.card - 1 : ℕ) : ℝ) * (C * ρ ^ d) := by ring
      _ ≤ (k : ℝ) * (C * ρ ^ d) := mul_le_mul_of_nonneg_right hcard_le hCρ
      _ = ((k : ℝ) * C) * ρ ^ d := by ring
  have h3 := (h1.trans h2).trans (hD d hd)
  rw [entropyGap_def] at h3
  linarith

/-! ### 3. End-to-End DUS + Fast-Mixing VLMC Entropy Gap Bounds -/

/-- **End-to-end DUS + fast-mixing VLMC entropy gap bound**: under `IsFastMixingVLMC X P L`,
for any binary-power block size `B = 2 ^ R`, round `1 ≤ t ≤ R`, and arbitrary past prefix/prompt
context `U₀ ⊆ {p | p < 1}`, revealing the DUS batch `I = dusBatch (2 ^ R) 2 t` given
`U = U₀ ∪ dusUnmasked (2 ^ R) 2 (t - 1)` incurs entropy gap at most
`((|I| - 1 : ℕ) : ℝ) * C * ρ ^ (2 ^ (R - t))`. -/
theorem dus_round_entropyGap_le {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    (hX : ∀ t, Measurable (X t)) (hVLMC : IsFastMixingVLMC X P L) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (R t : ℕ) (U₀ : Finset ℤ), 1 ≤ t → t ≤ R → (∀ p ∈ U₀, p < 1) →
        entropyGap X P ((dusBatch (2 ^ R) 2 t).image (Nat.cast : ℕ → ℤ))
          (coordBlock (fun i ↦ X i)
            (U₀ ∪ (dusUnmasked (2 ^ R) 2 (t - 1)).image (Nat.cast : ℕ → ℤ))) ≤
          (((dusBatch (2 ^ R) 2 t).card - 1 : ℕ) : ℝ) * C * ρ ^ (2 ^ (R - t)) := by
  obtain ⟨C, hC, ρ, hρ, hblock⟩ := hVLMC.exists_block_mi_bound hX
  refine ⟨C, hC, ρ, hρ, fun R t U₀ ht htR hU₀ ↦ ?_⟩
  let I : Finset ℤ := (dusBatch (2 ^ R) 2 t).image (Nat.cast : ℕ → ℤ)
  let U : Finset ℤ := U₀ ∪ (dusUnmasked (2 ^ R) 2 (t - 1)).image (Nat.cast : ℕ → ℤ)
  let d : ℕ := 2 ^ (R - t)
  have hd1 : 1 ≤ d := Nat.one_le_pow _ _ (by decide)
  have hstep : dusStepSize (2 ^ R) 2 t = d := by
    simpa [d] using dusStepSize_pow_eq (a := 2) (R := R) (t := t) (by decide) htR
  have hI_card : I.card = (dusBatch (2 ^ R) 2 t).card :=
    Finset.card_image_of_injective _ Nat.cast_injective
  have hI_sep : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → d ≤ Int.natAbs (i₁ - i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hi₂
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg Nat.cast h)
    rw [dusBatch_def] at hx₁ hx₂
    have hsp := dusBatchBy_pairwise_spacing (B := 2 ^ R) (s := dusStepSize (2 ^ R) 2)
      ht hx₁ hx₂ hx_ne
    change dusStepSize (2 ^ R) 2 t ≤ Int.natAbs ((x₁ : ℤ) - x₂) at hsp
    rwa [hstep] at hsp
  have hU_cond : (∀ u ∈ U, ∀ i ∈ I, d ≤ Int.natAbs (u - i)) ∨ (∀ u ∈ U, ∀ i ∈ I, u < i) := by
    by_cases ht1 : t = 1
    · right
      intro u hu i hi
      have hU_empty : dusUnmasked (2 ^ R) 2 (t - 1) = ∅ := by
        rw [ht1, Nat.sub_self, dusUnmasked_def, dusUnmaskedBy_zero]
      have hu0 : u ∈ U₀ := by
        simpa [U, hU_empty] using hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      rw [dusBatch_def] at hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (dusBatchBy_subset_Icc _ _ _ hx)).1
      have := hU₀ u hu0
      omega
    · left
      have ht2 : 2 ≤ t := by omega
      intro u hu i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      rcases Finset.mem_union.mp hu with hu0 | hu_unm
      · have hp := hU₀ u hu0
        have hsp := dusBatch_two_pow_sep_past_of_two_le ht2 htR hx hp
        rw [hstep] at hsp
        omega
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu_unm
        have hsp := dusBatch_two_pow_sep_unmasked ht htR hx hy
        rw [hstep] at hsp
        omega
  have hgap := entropyGap_le_of_cond_sep hX hblock hd1 hI_sep hU_cond
  simpa only [hI_card] using hgap

/-- Explicit binary-power DUS entropy gap bound substituting the exact batch cardinality
(`2` at `t = 1` and `2 ^ (t - 1)` for `2 ≤ t ≤ R`). -/
theorem dus_round_entropyGap_two_pow_le {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    (hX : ∀ t, Measurable (X t)) (hVLMC : IsFastMixingVLMC X P L) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (R t : ℕ) (U₀ : Finset ℤ), 1 ≤ t → t ≤ R → (∀ p ∈ U₀, p < 1) →
        entropyGap X P ((dusBatch (2 ^ R) 2 t).image (Nat.cast : ℕ → ℤ))
          (coordBlock (fun i ↦ X i)
            (U₀ ∪ (dusUnmasked (2 ^ R) 2 (t - 1)).image (Nat.cast : ℕ → ℤ))) ≤
          ((if t = 1 then 1 else 2 ^ (t - 1) - 1 : ℕ) : ℝ) * C * ρ ^ (2 ^ (R - t)) := by
  obtain ⟨C, hC, ρ, hρ, hround⟩ := dus_round_entropyGap_le hX hVLMC
  refine ⟨C, hC, ρ, hρ, fun R t U₀ ht htR hU₀ ↦ ?_⟩
  have h := hround R t U₀ ht htR hU₀
  by_cases ht1 : t = 1
  · subst ht1
    simpa only [ite_true, card_dusBatch_two_pow_one htR] using h
  · have ht2 : 2 ≤ t := by omega
    simpa only [ht1, ite_false, card_dusBatch_two_pow ht2 htR] using h

/-- End-to-end bound on the planner surrogate excess
`parallelMarginalsLoss - idealJointLoss` along DUS round `t` (`1 ≤ t ≤ R`). -/
theorem dus_round_surrogate_excess_le {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    (hX : ∀ t, Measurable (X t)) (hVLMC : IsFastMixingVLMC X P L) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (R t : ℕ) (U₀ : Finset ℤ), 1 ≤ t → t ≤ R → (∀ p ∈ U₀, p < 1) →
        parallelMarginalsLoss X P (fun i ↦ (hX i).aemeasurable)
            (aemeasurable_coordBlock (fun i ↦ (hX i).aemeasurable)
              (U₀ ∪ (dusUnmasked (2 ^ R) 2 (t - 1)).image (Nat.cast : ℕ → ℤ)))
            ((dusBatch (2 ^ R) 2 t).image (Nat.cast : ℕ → ℤ)) -
          idealJointLoss X P ((dusBatch (2 ^ R) 2 t).image (Nat.cast : ℕ → ℤ))
            (coordBlock (fun i ↦ X i)
              (U₀ ∪ (dusUnmasked (2 ^ R) 2 (t - 1)).image (Nat.cast : ℕ → ℤ))) ≤
          (((dusBatch (2 ^ R) 2 t).card - 1 : ℕ) : ℝ) * C * ρ ^ (2 ^ (R - t)) := by
  obtain ⟨C, hC, ρ, hρ, hround⟩ := dus_round_entropyGap_le hX hVLMC
  refine ⟨C, hC, ρ, hρ, fun R t U₀ ht htR hU₀ ↦ ?_⟩
  rw [← entropyGap_eq_parallelMarginalsLoss_sub_idealJointLoss X P
    (fun i ↦ (hX i).aemeasurable) (aemeasurable_coordBlock (fun i ↦ (hX i).aemeasurable) _) _]
  exact hround R t U₀ ht htR hU₀

end Papers.arxiv_2506_19037
