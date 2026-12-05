module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Julia Böttcher, Jasmin Katz,
   "Bounds for Hypergraph Universality", arXiv:2511.23341, https://arxiv.org/abs/2511.23341.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23341.CandidateLemma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity

/-!
# Pseudorandomness Lemma for `Γ(r, n, D)` (`arXiv:2511.23341`)

This module formalizes **Lemma 4.5** (`lem:pseudorandom`, `main.tex:308-315, 500-546`) of Allen,
Böttcher, and Katz, *Bounds for Hypergraph Universality* (`arXiv:2511.23341`):

- `lem_pseudorandom`: for `D, r ≥ 2`, the random block model `Γ(r, n, D)` asymptotically almost
  surely satisfies the pseudorandomness lower bound `eq:lem` for every `1 ≤ t ≤ n`, every
  well-behaved multi-set `ℬ` of size `t`, and every block `k` and sub-block `j`.

The proof follows Section 5 (`main.tex:500-546`): the first block `k = 0` holds almost surely from
unit-probability edges, blocks `k ≥ 1` reduce deterministically to the regime `t · α(n, D, k) < 1/2`
by trimming `ℬ` to a sub-multiset of size `t'`, fixed `(t, ℬ, k, j)` concentrates via Lemma 5.1
(`lem_cand_for_some`), disjoint-edge-block independence, and the lower Chernoff bound
(`chernoff_lower`), and a union bound over all valid `(t, k, j, ℬ)` concludes.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_23341

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Private analytic and measure-theoretic helpers -/

private lemma log2_le_two_mul {x : ℝ} (hx : 0 < x) : log2 x ≤ 2 * x := by
  rw [log2_eq_div]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

private lemma log2_ge_four_of_ge_16 {n : ℕ} (hn : 16 ≤ n) : (4 : ℝ) ≤ log2 (n : ℝ) := by
  have hcast : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  simpa [log2_def] using hle

private lemma log2_log2_ge_two_of_ge_16 {n : ℕ} (hn : 16 ≤ n) :
    (2 : ℝ) ≤ log2 (log2 (n : ℝ)) := by
  have hcast : (2 : ℝ) ^ (2 : ℕ) ≤ log2 (n : ℝ) := by
    norm_num; linarith [log2_ge_four_of_ge_16 hn]
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  simpa [log2_def] using hle

private lemma tendsto_log2_nat : Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
  tendsto_log2_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log2_log2_nat :
    Tendsto (fun n : ℕ => log2 (log2 (n : ℝ))) atTop atTop :=
  tendsto_log2_atTop.comp tendsto_log2_nat

private lemma tendsto_log2_pow_div_rpow_zero {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => (log2 (n : ℝ)) ^ k / (n : ℝ) ^ c) atTop (nhds 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hbase : Tendsto (fun x : ℝ => log2 x / x ^ (c / (k : ℝ))) atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop (div_pos hc hk_pos)).tendsto_div_nhds_zero
    have h1 := h0.div_const (Real.log 2)
    rw [zero_div] at h1
    exact h1.congr fun x => by rw [log2_eq_div]; ring
  have hpow := hbase.pow k
  rw [zero_pow hk] at hpow
  refine (hpow.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Function.comp_apply, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (c / (k : ℝ))),
    ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ c hk_pos.ne']

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

private lemma measureReal_union_le' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s t : Set α) : μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  rw [Measure.real, Measure.real, Measure.real,
    ← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
    (measure_union_le s t)

private lemma measureReal_biUnion_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  simp_rw [Measure.real]
  rw [← ENNReal.toReal_sum fun i _ => measure_ne_top μ (f i)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ (f i))
    (measure_biUnion_finset_le s f)

/-! ### Local abbreviations, measurability, and first-block event -/

private noncomputable def alphaFactor (n D : ℕ) (k : Fin (numBlocks n D)) : ℝ :=
  (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D * (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)

private def condHolds (r n D t : ℕ) (ℬ : Fin t → Finset (Finset (BlockVertex r n D)))
    (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n))
    (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)) : Prop :=
  min (1 / 16 : ℝ) ((t : ℝ) / 4 * alphaFactor n D k) * ((subBlockSet r n D k j).card : ℝ) ≤
    (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ)

private def goodEvent (r n D : ℕ) : Set (TauCeti.UniformHypergraph r (BlockVertex r n D)) :=
  {Γ | ∀ (t : ℕ), 1 ≤ t → t ≤ n →
    ∀ (ℬ : Fin t → Finset (Finset (BlockVertex r n D))), IsWellBehaved r n D ℬ →
      ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
        condHolds r n D t ℬ k j Γ}

private lemma measurableSet_exists_subset_link {r n D t : ℕ}
    (ℬ : Fin t → Finset (Finset (BlockVertex r n D))) (u : BlockVertex r n D) :
    MeasurableSet {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) |
      ∃ i : Fin t, ℬ i ⊆ link Γ u} := by
  have hEq : {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) |
      ∃ i : Fin t, ℬ i ⊆ link Γ u} =
      ⋃ i : Fin t, ⋂ b ∈ ℬ i,
        ({Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | u ∉ b} ∩
          {Γ | insert u b ∈ Γ.edges}) := by
    ext Γ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff,
      Finset.subset_iff, mem_link_iff]
  rw [hEq]
  refine MeasurableSet.iUnion fun i => MeasurableSet.biInter (ℬ i).countable_toSet fun b _ => ?_
  exact MeasurableSet.inter (MeasurableSet.const _) (measurableSet_mem_edges (insert u b))

private lemma measurableSet_condHolds {r n D t : ℕ}
    (ℬ : Fin t → Finset (Finset (BlockVertex r n D)))
    (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)) :
    MeasurableSet {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) |
      condHolds r n D t ℬ k j Γ} := by
  have hcard_eq :
      (fun Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) =>
        (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ)) =
      fun Γ => ∑ u ∈ subBlockSet r n D k j,
        ({H : TauCeti.UniformHypergraph r (BlockVertex r n D) |
          ∃ i : Fin t, ℬ i ⊆ link H u}).indicator (fun _ => (1 : ℝ)) Γ := by
    ext Γ
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : ∃ i : Fin t, ℬ i ⊆ link Γ u <;> simp [Set.indicator, hu]
  have hmeas : Measurable (fun Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) =>
      (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ)) := by
    rw [hcard_eq]
    exact Finset.measurable_sum _ fun u _ =>
      measurable_const.indicator (measurableSet_exists_subset_link ℬ u)
  exact measurableSet_le measurable_const hmeas

private lemma measurableSet_goodEvent (r n D : ℕ) : MeasurableSet (goodEvent r n D) := by
  have hEq : goodEvent r n D =
      ⋂ t : ℕ, ⋂ (_ : 1 ≤ t), ⋂ (_ : t ≤ n),
        ⋂ ℬ : Fin t → Finset (Finset (BlockVertex r n D)),
          ⋂ (_ : IsWellBehaved r n D ℬ),
            ⋂ k : Fin (numBlocks n D), ⋂ j : Fin (numSubBlocks n),
              {Γ | condHolds r n D t ℬ k j Γ} := by
    ext Γ
    simp [goodEvent]
  rw [hEq]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun ℬ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun j => measurableSet_condHolds ℬ k j

private lemma card_sdiff_familyVertices_ge {r n D t : ℕ}
    {ℬ : Fin t → Finset (Finset (BlockVertex r n D))} (hℬ : IsWellBehaved r n D ℬ)
    (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)) :
    (1 / 2 : ℝ) * ((subBlockSet r n D k j).card : ℝ) ≤
      (((subBlockSet r n D k j) \ familyVertices ℬ).card : ℝ) := by
  have hwb3 := (isWellBehaved_def r n D ℬ ▸ hℬ).2.2.2 k j
  have hadd : ((subBlockSet r n D k j) \ familyVertices ℬ).card +
      (familyVertices ℬ ∩ subBlockSet r n D k j).card = (subBlockSet r n D k j).card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter (subBlockSet r n D k j) (familyVertices ℬ)
  have hcast : (((subBlockSet r n D k j) \ familyVertices ℬ).card : ℝ) +
      ((familyVertices ℬ ∩ subBlockSet r n D k j).card : ℝ) =
        ((subBlockSet r n D k j).card : ℝ) := by
    exact_mod_cast hadd
  linarith

private def allFullEdges (r n D : ℕ) : Set (TauCeti.UniformHypergraph r (BlockVertex r n D)) :=
  {Γ | ∀ e : Finset (BlockVertex r n D), e.card = r → (edgeProb r n D e : ℝ) = 1 → e ∈ Γ.edges}

private lemma measureReal_compl_allFullEdges_eq_zero (r n D : ℕ) :
    (randomBlockMeasure r n D).real (allFullEdges r n D)ᶜ = 0 := by
  classical
  set μ := randomBlockMeasure r n D
  set S : Finset (Finset (BlockVertex r n D)) :=
    univ.filter fun e => e.card = r ∧ (edgeProb r n D e : ℝ) = 1
  have hsub : (allFullEdges r n D)ᶜ ⊆
      ⋃ e ∈ S, {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | e ∉ Γ.edges} := by
    intro Γ hΓ
    simp only [allFullEdges, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hΓ
    rcases hΓ with ⟨e, hcard, hprob, hnot⟩
    exact Set.mem_iUnion₂.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hcard, hprob⟩, hnot⟩
  have hnull : μ (allFullEdges r n D)ᶜ = 0 := by
    refine measure_mono_null hsub ((measure_biUnion_null_iff S.countable_toSet).mpr fun e he => ?_)
    rcases (mem_filter.mp he).2 with ⟨hcard, hprob⟩
    have hmem1 : μ {Γ | e ∈ Γ.edges} = 1 := by
      rw [show μ = randomBlockMeasure r n D from rfl, randomBlockMeasure_def,
        inhomRandomMeasure_mem_edge _ hcard, hprob, ENNReal.ofReal_one]
    have hcompl : {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | e ∉ Γ.edges} =
        {Γ | e ∈ Γ.edges}ᶜ := rfl
    rw [hcompl, measure_compl (measurableSet_mem_edges e) (measure_ne_top _ _), measure_univ, hmem1]
    simp
  rw [Measure.real, hnull, ENNReal.toReal_zero]

private lemma condHolds_of_block_zero {r n D t : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) (hn : 16 ≤ n)
    (ht1 : 1 ≤ t) {ℬ : Fin t → Finset (Finset (BlockVertex r n D))} (hℬ : IsWellBehaved r n D ℬ)
    {k : Fin (numBlocks n D)} (hk0 : k.1 = 0) (j : Fin (numSubBlocks n))
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)} (hΓ : Γ ∈ allFullEdges r n D) :
    condHolds r n D t ℬ k j Γ := by
  have hsub : (subBlockSet r n D k j) \ familyVertices ℬ ⊆
      (subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u := by
    intro u hu
    rcases mem_sdiff.mp hu with ⟨huW, huNot⟩
    refine mem_filter.mpr ⟨huW, ⟨0, by omega⟩, fun b hb => ?_⟩
    have hub : u ∉ b := fun h =>
      huNot (mem_familyVertices_iff.mpr ⟨⟨0, by omega⟩, mem_linkVertices_iff.mpr ⟨b, hb, h⟩⟩)
    have hbcard : b.card = r - 1 := (isWellBehaved_def r n D ℬ ▸ hℬ).1 ⟨0, by omega⟩ b hb
    have hins_card : (insert u b).card = r := by
      rw [card_insert_of_notMem hub, hbcard]; omega
    have hu0 : u.1.1 = 0 := by rw [(mem_subBlockSet_iff.mp huW).1, hk0]
    have hprob : (edgeProb r n D (insert u b) : ℝ) = 1 :=
      edgeProb_eq_one_of_mem_first_block hr hD hn (mem_insert_self u b) hu0
    exact mem_link_iff.mpr ⟨hub, hΓ (insert u b) hins_card hprob⟩
  have hcard_le : (((subBlockSet r n D k j) \ familyVertices ℬ).card : ℝ) ≤
      (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hU_ge := card_sdiff_familyVertices_ge hℬ k j
  have hmin_le : min (1 / 16 : ℝ) ((t : ℝ) / 4 * alphaFactor n D k) ≤ 1 / 2 :=
    (min_le_left _ _).trans (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hmin_le (Nat.cast_nonneg (subBlockSet r n D k j).card)
  exact hmul.trans (hU_ge.trans hcard_le)

/-! ### Reduction to small `t` for `k ≥ 1` -/

private lemma alphaFactor_bounds_eventually {D : ℕ} (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Fin (numBlocks n D), 1 ≤ k.1 →
      0 < alphaFactor n D k ∧ alphaFactor n D k < 1 / 4 := by
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (log2 (n : ℝ)) ^ (D + 2) / (n : ℝ) ^ (1 / 2 : ℝ) < 1 / (4 * (2 : ℝ) ^ D) :=
    (tendsto_log2_pow_div_rpow_zero (by norm_num) (by omega)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 16, hsmall] with n hn16 hsm
  intro k hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < log2 (n : ℝ) := by linarith [log2_ge_four_of_ge_16 hn16]
  have hll_pos : 0 < log2 (log2 (n : ℝ)) := by linarith [log2_log2_ge_two_of_ge_16 hn16]
  have hpos : 0 < alphaFactor n D k := by
    unfold alphaFactor
    have hrpow : 0 < (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) := Real.rpow_pos_of_pos hn_pos _
    positivity
  refine ⟨hpos, ?_⟩
  have hexp_le : (D : ℝ) ^ (-(k.1 : ℤ)) - 1 ≤ -(1 / 2 : ℝ) := by
    have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hDk : (2 : ℝ) ≤ (D : ℝ) ^ k.1 :=
      hD_ge2.trans (le_self_pow₀ (by linarith) (by omega))
    rw [zpow_neg, zpow_natCast]
    have hinv : ((D : ℝ) ^ k.1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hDk
    linarith
  have hrpow_le : (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) ≤ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_le
  have hll_pow : (log2 (log2 (n : ℝ))) ^ D ≤ (2 : ℝ) ^ D * (log2 (n : ℝ)) ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hll_pos.le (log2_le_two_mul hlogn_pos) D
  have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  calc
    alphaFactor n D k
        = (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
            (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) := rfl
    _ ≤ (log2 (n : ℝ)) ^ 2 * ((2 : ℝ) ^ D * (log2 (n : ℝ)) ^ D) *
          ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        have h1 : (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D ≤
            (log2 (n : ℝ)) ^ 2 * ((2 : ℝ) ^ D * (log2 (n : ℝ)) ^ D) := by gcongr
        exact mul_le_mul h1 hrpow_le (Real.rpow_nonneg hn_pos.le _) (by positivity)
    _ = (2 : ℝ) ^ D * ((log2 (n : ℝ)) ^ (D + 2) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [pow_add]; ring
    _ < (2 : ℝ) ^ D * (1 / (4 * (2 : ℝ) ^ D)) := mul_lt_mul_of_pos_left hsm h2D_pos
    _ = 1 / 4 := by field_simp [h2D_pos.ne']

private lemma condHolds_of_small_t {r n D : ℕ} {k : Fin (numBlocks n D)} {j : Fin (numSubBlocks n)}
    (hα_pos : 0 < alphaFactor n D k) (hα_lt : alphaFactor n D k < 1 / 4)
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)}
    (hsmall : ∀ (t' : ℕ), 1 ≤ t' → t' ≤ n →
      ∀ (ℬ' : Fin t' → Finset (Finset (BlockVertex r n D))), IsWellBehaved r n D ℬ' →
        (t' : ℝ) * alphaFactor n D k < 1 / 2 → condHolds r n D t' ℬ' k j Γ)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    {ℬ : Fin t → Finset (Finset (BlockVertex r n D))} (hℬ : IsWellBehaved r n D ℬ) :
    condHolds r n D t ℬ k j Γ := by
  by_cases hlt : (t : ℝ) * alphaFactor n D k < 1 / 2
  · exact hsmall t ht1 htn ℬ hℬ hlt
  · push Not at hlt
    let t' : ℕ := Nat.floor (1 / (4 * alphaFactor n D k)) + 1
    have ht'1 : 1 ≤ t' := Nat.succ_pos _
    have hgt_q : 1 / 4 < (t' : ℝ) * alphaFactor n D k := by
      have hfl : 1 / (4 * alphaFactor n D k) < (t' : ℝ) := by
        dsimp only [t']; push_cast; exact Nat.lt_floor_add_one _
      have hmul := mul_lt_mul_of_pos_right hfl hα_pos
      have heq : 1 / (4 * alphaFactor n D k) * alphaFactor n D k = 1 / 4 := by
        field_simp [hα_pos.ne']
      linarith
    have hlt_h : (t' : ℝ) * alphaFactor n D k < 1 / 2 := by
      have hfl : (t' : ℝ) ≤ 1 / (4 * alphaFactor n D k) + 1 := by
        dsimp only [t']; push_cast
        linarith [Nat.floor_le (show (0 : ℝ) ≤ 1 / (4 * alphaFactor n D k) by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hfl hα_pos.le
      have heq : (1 / (4 * alphaFactor n D k) + 1) * alphaFactor n D k =
          1 / 4 + alphaFactor n D k := by field_simp [hα_pos.ne']
      linarith
    have ht'_lt : t' < t := by
      have hreal : (t' : ℝ) < (t : ℝ) := lt_of_mul_lt_mul_right (by linarith) hα_pos.le
      exact_mod_cast hreal
    let f : Fin t' → Fin t := Fin.castLE (le_of_lt ht'_lt)
    let ℬ' : Fin t' → Finset (Finset (BlockVertex r n D)) := ℬ ∘ f
    have hℬ' : IsWellBehaved r n D ℬ' := isWellBehaved_comp_inj hℬ (Fin.castLE_injective _)
    have hhold' := hsmall t' ht'1 (le_trans (le_of_lt ht'_lt) htn) ℬ' hℬ' hlt_h
    unfold condHolds at hhold' ⊢
    rw [min_eq_left (by linarith)] at hhold'
    have hsub : (subBlockSet r n D k j).filter (fun u => ∃ i : Fin t', ℬ' i ⊆ link Γ u) ⊆
        (subBlockSet r n D k j).filter (fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u) := by
      intro u hu
      rcases mem_filter.mp hu with ⟨huW, i, hi⟩
      exact mem_filter.mpr ⟨huW, f i, hi⟩
    have hcard_le :
        (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t', ℬ' i ⊆ link Γ u).card : ℝ) ≤
        (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hmin_le : min (1 / 16 : ℝ) ((t : ℝ) / 4 * alphaFactor n D k) ≤ 1 / 16 := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hmin_le (Nat.cast_nonneg (subBlockSet r n D k j).card)
    exact hmul.trans (hhold'.trans hcard_le)

/-! ### Independence and Chernoff bound for fixed `(t, ℬ, k, j)` -/

private lemma iIndepFun_link_indicators {r n D t : ℕ}
    (ℬ : Fin t → Finset (Finset (BlockVertex r n D)))
    (U : Finset (BlockVertex r n D)) (hU : ∀ u ∈ U, u ∉ familyVertices ℬ) :
    iIndepFun (fun (u : U) (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)) =>
      ({H : TauCeti.UniformHypergraph r (BlockVertex r n D) |
        ∃ i : Fin t, ℬ i ⊆ link H u.1}).indicator (fun _ => (1 : ℝ)) Γ)
      (randomBlockMeasure r n D) := by
  classical
  let allB : Finset (Finset (BlockVertex r n D)) := (univ : Finset (Fin t)).biUnion ℬ
  let S : U → Finset (Finset (BlockVertex r n D)) := fun u => allB.image (insert u.1)
  have hS : Pairwise (Function.onFun Disjoint S) := by
    intro u₁ u₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_image.mp he₁ with ⟨b₁, hb₁, rfl⟩
    rcases mem_image.mp he₂ with ⟨b₂, hb₂, hEq⟩
    have hu₁_mem : u₁.1 ∈ insert u₂.1 b₂ := hEq ▸ mem_insert_self u₁.1 b₁
    rcases mem_insert.mp hu₁_mem with hEq_u | hu₁_b₂
    · exact hne (Subtype.ext hEq_u)
    · rcases mem_biUnion.mp hb₂ with ⟨i₂, _, hb₂i⟩
      exact hU u₁.1 u₁.2
        (mem_familyVertices_iff.mpr ⟨i₂, mem_linkVertices_iff.mpr ⟨b₂, hb₂i, hu₁_b₂⟩⟩)
  have hind := iIndepFun_edges_inter_inhomRandomMeasure (r := r) (edgeProb r n D) hS
  let g : U → Finset (Finset (BlockVertex r n D)) → ℝ := fun u F =>
    if ∃ i : Fin t, (ℬ i).image (insert u.1) ⊆ F then 1 else 0
  have hcomp := hind.comp g fun _ => measurable_of_finite _
  have heq : (fun u : U => g u ∘ fun Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) =>
      Γ.edges ∩ S u) =
      fun (u : U) (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)) =>
        ({H : TauCeti.UniformHypergraph r (BlockVertex r n D) |
          ∃ i : Fin t, ℬ i ⊆ link H u.1}).indicator (fun _ => (1 : ℝ)) Γ := by
    ext u Γ
    simp only [Function.comp_apply, g, Set.indicator, Set.mem_ofPred_eq]
    have hiff : (∃ i : Fin t, (ℬ i).image (insert u.1) ⊆ Γ.edges ∩ S u) ↔
        (∃ i : Fin t, ℬ i ⊆ link Γ u.1) := by
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, fun b hb => ?_⟩
        have hub : u.1 ∉ b := fun h =>
          hU u.1 u.2 (mem_familyVertices_iff.mpr ⟨i, mem_linkVertices_iff.mpr ⟨b, hb, h⟩⟩)
        have hins : insert u.1 b ∈ Γ.edges := (mem_inter.mp (hi (mem_image_of_mem _ hb))).1
        exact mem_link_iff.mpr ⟨hub, hins⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, fun e he => ?_⟩
        rcases mem_image.mp he with ⟨b, hb, rfl⟩
        have hins : insert u.1 b ∈ Γ.edges := (mem_link_iff.mp (hi hb)).2
        have hSmem : insert u.1 b ∈ S u :=
          mem_image_of_mem _ (mem_biUnion.mpr ⟨i, mem_univ i, hb⟩)
        exact mem_inter.mpr ⟨hins, hSmem⟩
    simp only [hiff]
  rw [randomBlockMeasure_def, ← heq]
  exact hcomp

private lemma failure_prob_fixed_le {r n D t : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) (hn : 16 ≤ n)
    (ht1 : 1 ≤ t) {ℬ : Fin t → Finset (Finset (BlockVertex r n D))} (hℬ : IsWellBehaved r n D ℬ)
    {k : Fin (numBlocks n D)} (j : Fin (numSubBlocks n))
    (hsmall : (t : ℝ) * alphaFactor n D k < 1 / 2)
    (hsub_ge : (blockSize r n D (k.1 + 1) : ℝ) / (2 * log2 (n : ℝ)) ≤
      ((subBlockSet r n D k j).card : ℝ))
    (hcand : ∀ v : BlockVertex r n D, v.1 = k → v ∉ familyVertices ℬ →
      min (1 / 2 : ℝ) ((t : ℝ) * alphaFactor n D k) ≤
        (randomBlockMeasure r n D).real {Γ | ∃ i : Fin t, ℬ i ⊆ link Γ v}) :
    (randomBlockMeasure r n D).real {Γ | ¬ condHolds r n D t ℬ k j Γ} ≤
      (n : ℝ) ^ (-((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D)) := by
  classical
  set μ := randomBlockMeasure r n D
  set U : Finset (BlockVertex r n D) := subBlockSet r n D k j \ familyVertices ℬ
  have hU_notMem : ∀ u ∈ U, u ∉ familyVertices ℬ := fun u hu => (mem_sdiff.mp hu).2
  let X : U → TauCeti.UniformHypergraph r (BlockVertex r n D) → ℝ := fun u Γ =>
    ({H : TauCeti.UniformHypergraph r (BlockVertex r n D) |
      ∃ i : Fin t, ℬ i ⊆ link H u.1}).indicator (fun _ => (1 : ℝ)) Γ
  have hind : iIndepFun X μ := iIndepFun_link_indicators ℬ U hU_notMem
  have hmeasX : ∀ u : U, AEMeasurable (X u) μ := fun u =>
    (measurable_const.indicator (measurableSet_exists_subset_link ℬ u.1)).aemeasurable
  have h01 : ∀ u : U, ∀ᵐ Γ ∂μ, X u Γ ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    Filter.Eventually.of_forall fun Γ => by
      by_cases h : ∃ i : Fin t, ℬ i ⊆ link Γ u.1 <;> simp [X, Set.indicator, h]
  set μSum : ℝ := ∑ u : U, μ[X u]
  have hEX_ge : ∀ u : U, (t : ℝ) * alphaFactor n D k ≤ μ[X u] := fun u => by
    have hint : μ[X u] = μ.real {Γ | ∃ i : Fin t, ℬ i ⊆ link Γ u.1} := by
      change ∫ Γ, _ ∂μ = _
      rw [integral_indicator_const _ (measurableSet_exists_subset_link ℬ u.1), smul_eq_mul, mul_one]
    rw [hint]
    have hc := hcand u.1 (mem_subBlockSet_iff.mp (mem_sdiff.mp u.2).1).1 (mem_sdiff.mp u.2).2
    rwa [min_eq_right (le_of_lt hsmall)] at hc
  have hα_nn : 0 ≤ alphaFactor n D k := by
    unfold alphaFactor
    have hlogn : 0 ≤ log2 (n : ℝ) := by linarith [log2_ge_four_of_ge_16 hn]
    have hll : 0 ≤ log2 (log2 (n : ℝ)) := by linarith [log2_log2_ge_two_of_ge_16 hn]
    have hrpow : 0 ≤ (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) :=
      Real.rpow_nonneg (Nat.cast_nonneg n) _
    positivity
  have hμSum_ge_W : (1 / 2 : ℝ) * ((subBlockSet r n D k j).card : ℝ) *
      ((t : ℝ) * alphaFactor n D k) ≤ μSum := by
    have h1 : (U.card : ℝ) * ((t : ℝ) * alphaFactor n D k) ≤ μSum := by
      calc
        (U.card : ℝ) * ((t : ℝ) * alphaFactor n D k)
            = ∑ _u : U, ((t : ℝ) * alphaFactor n D k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ u : U, μ[X u] := Finset.sum_le_sum fun u _ => hEX_ge u
    have h2 := card_sdiff_familyVertices_ge hℬ k j
    exact (mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg t) hα_nn)).trans h1
  have hfail_sub : {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) |
      ¬ condHolds r n D t ℬ k j Γ} ⊆
      {Γ | ∑ u : U, X u Γ ≤ (1 - 1 / 2 : ℝ) * μSum} := by
    intro Γ hΓ
    have hlt : (((subBlockSet r n D k j).filter fun u =>
        ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ) <
        min (1 / 16 : ℝ) ((t : ℝ) / 4 * alphaFactor n D k) *
          ((subBlockSet r n D k j).card : ℝ) := not_le.mp hΓ
    have hmin_le : min (1 / 16 : ℝ) ((t : ℝ) / 4 * alphaFactor n D k) ≤
        (t : ℝ) / 4 * alphaFactor n D k := min_le_right _ _
    have hlt2 : (((subBlockSet r n D k j).filter fun u =>
        ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ) <
        (t : ℝ) / 4 * alphaFactor n D k * ((subBlockSet r n D k j).card : ℝ) :=
      lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hmin_le (Nat.cast_nonneg _))
    have hsum_eq : ∑ u : U, X u Γ =
        ((U.filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ) := by
      rw [← Finset.sum_boole, ← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : ∃ i : Fin t, ℬ i ⊆ link Γ u.1 <;> simp [X, Set.indicator, h]
    have hsum_le : ∑ u : U, X u Γ ≤
        (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ) := by
      rw [hsum_eq]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ sdiff_subset)
    change ∑ u : U, X u Γ ≤ (1 - 1 / 2 : ℝ) * μSum
    linarith
  have hch := chernoff_lower hind (s := (univ : Finset U)) (δ := 1 / 2)
    (fun u _ => hmeasX u) (fun u _ => h01 u) (by norm_num)
  have hexp_bound : (t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * Real.log (n : ℝ) ≤
      (1 / 8 : ℝ) * μSum := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_pos : 0 < log2 (n : ℝ) := by linarith [log2_ge_four_of_ge_16 hn]
    have hll_nn : 0 ≤ (log2 (log2 (n : ℝ))) ^ D :=
      pow_nonneg (by linarith [log2_log2_ge_two_of_ge_16 hn]) D
    have hdk1_pos : 0 < delta n D (k.1 + 1) := delta_pos (by omega) (by omega) _
    have hW_lb : 50 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) /
        (delta n D (k.1 + 1) * log2 (n : ℝ)) ≤ ((subBlockSet r n D k j).card : ℝ) := by
      have hb := le_blockSize r n D (k.1 + 1)
      have hdiv := div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2 * log2 (n : ℝ))
      refine (le_of_eq ?_).trans (hdiv.trans hsub_ge)
      field_simp [hdk1_pos.ne', hlogn_pos.ne']; ring
    have hrpow_ge1 : (1 : ℝ) ≤
        (n : ℝ) * (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) / delta n D (k.1 + 1) := by
      rw [delta_of_ne_zero (Nat.succ_ne_zero k.1)]
      have hnum : (n : ℝ) * (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) =
          (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ))) := by
        rw [← Real.rpow_one_add' hn_pos.le]
        · ring_nf
        · rw [add_sub_cancel, zpow_neg, zpow_natCast]
          exact ne_of_gt (by positivity)
      rw [hnum, ← Real.rpow_sub hn_pos]
      refine Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) ?_
      rw [sub_nonneg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ D)) (Nat.le_succ k.1))
    have hconst_ge1 : (1 : ℝ) ≤ (50 / 16 : ℝ) * (3 : ℝ) ^ D * (r : ℝ) := by
      have h3D : (1 : ℝ) ≤ (3 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      nlinarith
    have hlog_le : Real.log (n : ℝ) ≤ log2 (n : ℝ) :=
      log_le_log2 (by exact_mod_cast (by omega : 1 ≤ n))
    have hstep : ((50 / 16 : ℝ) * (3 : ℝ) ^ D * (r : ℝ)) *
        ((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * log2 (n : ℝ)) *
        ((n : ℝ) * (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) / delta n D (k.1 + 1)) ≤
        (1 / 8 : ℝ) * μSum := by
      have hmul := mul_le_mul_of_nonneg_right hW_lb (mul_nonneg (Nat.cast_nonneg t) hα_nn)
      have h16 : (1 / 16 : ℝ) *
          (50 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / (delta n D (k.1 + 1) * log2 (n : ℝ)) *
            ((t : ℝ) * alphaFactor n D k)) ≤ (1 / 8 : ℝ) * μSum := by linarith
      refine (le_of_eq ?_).trans h16
      unfold alphaFactor
      field_simp [hdk1_pos.ne', hlogn_pos.ne']
    have htll_nn : 0 ≤ (t : ℝ) * (log2 (log2 (n : ℝ))) ^ D := by positivity
    have hprod1 : (t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * Real.log (n : ℝ) ≤
        ((50 / 16 : ℝ) * (3 : ℝ) ^ D * (r : ℝ)) *
          ((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * log2 (n : ℝ)) := by
      have h1 : (t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * Real.log (n : ℝ) ≤
          (t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * log2 (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le htll_nn
      nlinarith [mul_nonneg htll_nn hlogn_pos.le]
    have hprod2 : ((50 / 16 : ℝ) * (3 : ℝ) ^ D * (r : ℝ)) *
        ((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * log2 (n : ℝ)) ≤
        ((50 / 16 : ℝ) * (3 : ℝ) ^ D * (r : ℝ)) *
          ((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * log2 (n : ℝ)) *
          ((n : ℝ) * (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) / delta n D (k.1 + 1)) := by
      have hnn : 0 ≤ ((50 / 16 : ℝ) * (3 : ℝ) ^ D * (r : ℝ)) *
          ((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * log2 (n : ℝ)) := by positivity
      nlinarith
    exact hprod1.trans (hprod2.trans hstep)
  have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) * μSum) ≤
      (n : ℝ) ^ (-((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D)) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -((1 / 2 : ℝ) ^ 2 / 2) * μSum = -((1 / 8 : ℝ) * μSum) := by ring
    have h2 : Real.log (n : ℝ) * -((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D) =
        -((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D * Real.log (n : ℝ)) := by ring
    linarith
  exact (measureReal_mono hfail_sub).trans (hch.trans hexp_le)

/-! ### Counting valid families `ℬ` -/

private noncomputable def validFamilies (r n D t : ℕ) :
    Finset (Fin t → Finset (Finset (BlockVertex r n D))) := by
  classical
  exact univ.filter fun ℬ =>
    (∀ i : Fin t, ∀ b ∈ ℬ i, b.card = r - 1) ∧ (∀ i : Fin t, (ℬ i).card ≤ D)

private lemma one_add_pow_le_succ_pow (M k : ℕ) (hk : 1 ≤ k) :
    1 + M ^ k ≤ (M + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, pow_one, add_comm]
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    have h1 : (1 + M ^ k) * (M + 1) ≤ (M + 1) ^ k * (M + 1) := Nat.mul_le_mul_right _ ih
    have h2 : 1 + M ^ k * M ≤ (1 + M ^ k) * (M + 1) := by
      have : (1 + M ^ k) * (M + 1) = M ^ k * M + M ^ k + M + 1 := by ring
      omega
    exact h2.trans h1

private lemma card_validFamilies_le (r n D t : ℕ) :
    (validFamilies r n D t).card ≤
      (1 + (Fintype.card (BlockVertex r n D)).choose (r - 1)) ^ (D * t) := by
  classical
  let Edges : Finset (Finset (BlockVertex r n D)) :=
    (univ : Finset (BlockVertex r n D)).powersetCard (r - 1)
  let Opt := Option {b : Finset (BlockVertex r n D) // b ∈ Edges}
  let decode : (Fin t → Fin D → Opt) → (Fin t → Finset (Finset (BlockVertex r n D))) :=
    fun F i => (univ : Finset (Fin D)).biUnion fun d =>
      match F i d with
      | none => ∅
      | some b => {b.1}
  have hsub : validFamilies r n D t ⊆ (univ : Finset (Fin t → Fin D → Opt)).image decode := by
    intro ℬ hℬ
    rcases (mem_filter.mp hℬ).2 with ⟨hcard, hD_le⟩
    let F : Fin t → Fin D → Opt := fun i d =>
      if hd : d.1 < (ℬ i).card then
        let b := (ℬ i).equivFin.symm ⟨d.1, hd⟩
        some ⟨b.1, mem_powersetCard.mpr ⟨subset_univ _, hcard i b.1 b.2⟩⟩
      else none
    refine mem_image.mpr ⟨F, mem_univ _, funext fun i => ?_⟩
    ext b
    simp only [decode, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨d, hd⟩
      dsimp only [F] at hd
      split_ifs at hd with hlt
      · simp only [mem_singleton] at hd
        rw [hd]
        exact ((ℬ i).equivFin.symm ⟨d.1, hlt⟩).2
      · simp at hd
    · intro hb
      let idx := (ℬ i).equivFin ⟨b, hb⟩
      let d : Fin D := ⟨idx.1, lt_of_lt_of_le idx.2 (hD_le i)⟩
      refine ⟨d, ?_⟩
      dsimp only [F]
      have hlt : d.1 < (ℬ i).card := idx.2
      simp only [hlt, ↓reduceDIte, mem_singleton]
      have hval : (⟨d.1, hlt⟩ : Fin (ℬ i).card) = idx := rfl
      rw [hval]
      change b = ((ℬ i).equivFin.symm ((ℬ i).equivFin ⟨b, hb⟩)).1
      simp
  calc
    (validFamilies r n D t).card
        ≤ ((univ : Finset (Fin t → Fin D → Opt)).image decode).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin t → Fin D → Opt)).card := Finset.card_image_le
    _ = (1 + (Fintype.card (BlockVertex r n D)).choose (r - 1)) ^ (D * t) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_option, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, ← pow_mul, add_comm]

private lemma card_validFamilies_le_pow_eventually {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      ((validFamilies r n D t).card : ℝ) ≤ (n : ℝ) ^ ((r * D * t : ℕ) : ℝ) := by
  let C : ℕ := 200 * 3 ^ D * r
  filter_upwards [card_blockVertex_le_eventually hr hD, eventually_ge_atTop ((C + 1) ^ (r - 1)),
    eventually_ge_atTop 1] with n hM hnC hn1
  intro t
  set M := Fintype.card (BlockVertex r n D)
  have hch : M.choose (r - 1) ≤ M ^ (r - 1) := by
    have h1 : M.choose (r - 1) ≤ (r - 1).factorial * M.choose (r - 1) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact h1.trans (Nat.descFactorial_le_pow M (r - 1))
  have hbase : 1 + M.choose (r - 1) ≤ n ^ r := by
    calc
      1 + M.choose (r - 1) ≤ 1 + M ^ (r - 1) := Nat.add_le_add_left hch 1
      _ ≤ (M + 1) ^ (r - 1) := one_add_pow_le_succ_pow M (r - 1) (by omega)
      _ ≤ ((C + 1) * n) ^ (r - 1) := by
        refine Nat.pow_le_pow_left ?_ (r - 1)
        have : C * n + 1 ≤ (C + 1) * n := by rw [add_mul, one_mul]; omega
        exact (Nat.add_le_add_right hM 1).trans this
      _ = (C + 1) ^ (r - 1) * n ^ (r - 1) := Nat.mul_pow (C + 1) n (r - 1)
      _ ≤ n * n ^ (r - 1) := Nat.mul_le_mul_right _ hnC
      _ = n ^ r := by conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hnat : (validFamilies r n D t).card ≤ n ^ (r * D * t) := by
    calc
      (validFamilies r n D t).card
          ≤ (1 + M.choose (r - 1)) ^ (D * t) := card_validFamilies_le r n D t
      _ ≤ (n ^ r) ^ (D * t) := Nat.pow_le_pow_left hbase (D * t)
      _ = n ^ (r * D * t) := by rw [← pow_mul, mul_assoc]
  rw [Real.rpow_natCast]
  exact_mod_cast hnat

/-! ### Main theorem: Lemma 4.5 (`lem:pseudorandom`) -/

/-- **Lemma 4.5** (`lem:pseudorandom`, `main.tex:308-315`): for `D, r ≥ 2`, the random block model
`Γ(r, n, D)` asymptotically almost surely satisfies the pseudorandomness lower bound `eq:lem` for
every `1 ≤ t ≤ n`, every well-behaved multi-set `ℬ` of size `t`, and every block `k` and
sub-block `j`. -/
theorem lem_pseudorandom {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    Tendsto (fun n : ℕ => (randomBlockMeasure r n D).real
      {Γ | ∀ (t : ℕ), 1 ≤ t → t ≤ n →
        ∀ (ℬ : Fin t → Finset (Finset (BlockVertex r n D))), IsWellBehaved r n D ℬ →
          ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
            min (1 / 16 : ℝ)
              ((t : ℝ) / 4 * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
                (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) *
              ((subBlockSet r n D k j).card : ℝ) ≤
            (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ)})
      atTop (nhds 1) := by
  classical
  have hlow : Tendsto (fun n : ℕ => 1 - ((n : ℝ)⁻¹)) atTop (nhds 1) := by
    simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hll_big : ∀ᶠ n : ℕ in atTop, ((r * D + 4 : ℕ) : ℝ) ≤ log2 (log2 (n : ℝ)) :=
    tendsto_log2_log2_nat.eventually (eventually_ge_atTop _)
  have hlog_sq : ∀ᶠ n : ℕ in atTop, (log2 (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 : ℝ) ≤ 1 / 2 :=
    (tendsto_log2_pow_div_rpow_zero (by norm_num) (by norm_num)).eventually
      (ge_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 16, modelprops_a hD, subBlockSet_card_ge_eventually hr hD,
      lem_cand_for_some hr hD, alphaFactor_bounds_eventually hD,
      card_validFamilies_le_pow_eventually hr hD, hll_big, hlog_sq] with
      n hn16 ⟨_, hNub, _, _⟩ hsub_ge hcand hα_bds hcard_vf hll_ge hlog2_le
    set μ := randomBlockMeasure r n D
    have hgood_eq :
        {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) |
          ∀ (t : ℕ), 1 ≤ t → t ≤ n →
            ∀ (ℬ : Fin t → Finset (Finset (BlockVertex r n D))), IsWellBehaved r n D ℬ →
              ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
                min (1 / 16 : ℝ)
                  ((t : ℝ) / 4 * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
                    (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) *
                  ((subBlockSet r n D k j).card : ℝ) ≤
                (((subBlockSet r n D k j).filter
                  fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ)} = goodEvent r n D := by
      ext Γ
      simp only [goodEvent, condHolds, alphaFactor, Set.mem_ofPred_eq]
      refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun ℬ => forall_congr' fun _ =>
          forall_congr' fun k => forall_congr' fun j => ?_
      have hring : (t : ℝ) / 4 * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
          (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) =
          (t : ℝ) / 4 * ((log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
            (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) := by ring
      rw [hring]
    change 1 - (n : ℝ)⁻¹ ≤ μ.real _
    rw [hgood_eq]
    have hcompl : μ.real (goodEvent r n D) = 1 - μ.real (goodEvent r n D)ᶜ := by
      have := probReal_compl_eq_one_sub (μ := μ) (measurableSet_goodEvent r n D)
      linarith
    rw [hcompl]
    suffices hbad : μ.real (goodEvent r n D)ᶜ ≤ (n : ℝ)⁻¹ by linarith
    let ks : Finset (Fin (numBlocks n D)) := univ.filter fun k => 1 ≤ k.1
    let smallVF : ∀ (t : ℕ), Fin (numBlocks n D) →
        Finset (Fin t → Finset (Finset (BlockVertex r n D))) := fun t k =>
      (validFamilies r n D t).filter fun ℬ =>
        IsWellBehaved r n D ℬ ∧ (t : ℝ) * alphaFactor n D k < 1 / 2
    have hbad_sub : (goodEvent r n D)ᶜ ⊆
        (allFullEdges r n D)ᶜ ∪
          ⋃ t ∈ Icc 1 n, ⋃ k ∈ ks, ⋃ j ∈ (univ : Finset (Fin (numSubBlocks n))),
            ⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ} := by
      intro Γ hΓ
      by_cases hfull : Γ ∈ allFullEdges r n D
      · right
        simp only [goodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hΓ
        rcases hΓ with ⟨t, ht1, htn, ℬ, hℬ, k, j, hfail⟩
        have hk1 : 1 ≤ k.1 := by
          by_contra hk0
          exact hfail (condHolds_of_block_zero hr hD hn16 ht1 hℬ (by omega) j hfull)
        have hnot_all : ¬(∀ (t' : ℕ), 1 ≤ t' → t' ≤ n →
            ∀ (ℬ' : Fin t' → Finset (Finset (BlockVertex r n D))), IsWellBehaved r n D ℬ' →
              (t' : ℝ) * alphaFactor n D k < 1 / 2 → condHolds r n D t' ℬ' k j Γ) := fun hall =>
          hfail (condHolds_of_small_t (hα_bds k hk1).1 (hα_bds k hk1).2 hall ht1 htn hℬ)
        push Not at hnot_all
        rcases hnot_all with ⟨t', ht'1, ht'n, ℬ', hℬ', hsm', hfail'⟩
        have hℬ'_vf : ℬ' ∈ validFamilies r n D t' := by
          have hdef := isWellBehaved_def r n D ℬ' ▸ hℬ'
          exact mem_filter.mpr ⟨mem_univ _, hdef.1, hdef.2.1⟩
        exact Set.mem_iUnion₂.mpr ⟨t', mem_Icc.mpr ⟨ht'1, ht'n⟩,
          Set.mem_iUnion₂.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk1⟩,
            Set.mem_iUnion₂.mpr ⟨j, mem_univ _,
              Set.mem_iUnion₂.mpr ⟨ℬ', mem_filter.mpr ⟨hℬ'_vf, hℬ', hsm'⟩, hfail'⟩⟩⟩⟩
      · exact Or.inl hfull
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn_pos : 0 < log2 (n : ℝ) := by linarith [log2_ge_four_of_ge_16 hn16]
    have hll_ge2 : (2 : ℝ) ≤ log2 (log2 (n : ℝ)) := log2_log2_ge_two_of_ge_16 hn16
    have hll_pow_ge : ((r * D + 4 : ℕ) : ℝ) ≤ (log2 (log2 (n : ℝ))) ^ D :=
      hll_ge.trans (le_self_pow₀ (by linarith) (by omega))
    have hlog_prod_le_n : log2 (log2 (n : ℝ)) * log2 (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_one] at hlog2_le
      have hsq_le : 2 * (log2 (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
        have := (div_le_iff₀ hn_pos).mp hlog2_le
        linarith
      have hll_le := log2_le_two_mul hlogn_pos
      have hmul := mul_le_mul_of_nonneg_right hll_le hlogn_pos.le
      linarith [show 2 * log2 (n : ℝ) * log2 (n : ℝ) = 2 * (log2 (n : ℝ)) ^ 2 by ring]
    have hterm_t : ∀ t ∈ Icc 1 n,
        μ.real (⋃ k ∈ ks, ⋃ j ∈ (univ : Finset (Fin (numSubBlocks n))),
          ⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ}) ≤ (n : ℝ) ^ (-3 : ℝ) := by
      intro t ht
      rcases mem_Icc.mp ht with ⟨ht1, htn⟩
      have hinner_k : ∀ k ∈ ks, ∀ j ∈ (univ : Finset (Fin (numSubBlocks n))),
          μ.real (⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ}) ≤
            (n : ℝ) ^ (-4 : ℝ) := by
        intro k hk j _
        have hk1 : 1 ≤ k.1 := (mem_filter.mp hk).2
        have hcand_k : ∀ (ℬ : Fin t → Finset (Finset (BlockVertex r n D))),
            IsWellBehaved r n D ℬ → ∀ v : BlockVertex r n D, v.1 = k → v ∉ familyVertices ℬ →
              min (1 / 2 : ℝ) ((t : ℝ) * alphaFactor n D k) ≤
                μ.real {Γ | ∃ i : Fin t, ℬ i ⊆ link Γ v} := fun ℬ hℬ v hv1 hv2 => by
          have hc := hcand t ht1 htn ℬ hℬ k v hv1 hv2
          have hring : (t : ℝ) * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
              (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) = (t : ℝ) * alphaFactor n D k := by
            unfold alphaFactor; ring
          rwa [hring] at hc
        calc
          μ.real (⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ})
              ≤ ∑ ℬ ∈ smallVF t k, μ.real {Γ | ¬ condHolds r n D t ℬ k j Γ} :=
            measureReal_biUnion_le μ _ _
          _ ≤ ∑ _ℬ ∈ smallVF t k, (n : ℝ) ^ (-((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D)) := by
            refine Finset.sum_le_sum fun ℬ hℬ => ?_
            rcases (mem_filter.mp hℬ).2 with ⟨hwb, hsm⟩
            exact failure_prob_fixed_le hr hD hn16 ht1 hwb j hsm (hsub_ge k j)
              (hcand_k ℬ hwb)
          _ = ((smallVF t k).card : ℝ) * (n : ℝ) ^ (-((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((validFamilies r n D t).card : ℝ) *
                (n : ℝ) ^ (-((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D)) := by
            gcongr
            exact filter_subset _ _
          _ ≤ (n : ℝ) ^ ((r * D * t : ℕ) : ℝ) *
                (n : ℝ) ^ (-((t : ℝ) * (log2 (log2 (n : ℝ))) ^ D)) := by
            gcongr
            exact hcard_vf t
          _ = (n : ℝ) ^ (((r * D * t : ℕ) : ℝ) - (t : ℝ) * (log2 (log2 (n : ℝ))) ^ D) := by
            rw [← Real.rpow_add hn_pos, ← sub_eq_add_neg]
          _ ≤ (n : ℝ) ^ (-4 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
            push_cast at hll_pow_ge ⊢
            have ht1_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
            nlinarith
      calc
        μ.real (⋃ k ∈ ks, ⋃ j ∈ (univ : Finset (Fin (numSubBlocks n))),
            ⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ})
            ≤ ∑ k ∈ ks, μ.real (⋃ j ∈ (univ : Finset (Fin (numSubBlocks n))),
                ⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ}) :=
          measureReal_biUnion_le μ _ _
        _ ≤ ∑ k ∈ ks, ∑ j ∈ (univ : Finset (Fin (numSubBlocks n))),
              μ.real (⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ}) :=
          Finset.sum_le_sum fun k _ => measureReal_biUnion_le μ _ _
        _ ≤ ∑ _k ∈ ks, ∑ _j ∈ (univ : Finset (Fin (numSubBlocks n))), (n : ℝ) ^ (-4 : ℝ) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => hinner_k k hk j hj
        _ = (ks.card : ℝ) * (numSubBlocks n : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        _ ≤ log2 (log2 (n : ℝ)) * log2 (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by
          have hks_le : (ks.card : ℝ) ≤ log2 (log2 (n : ℝ)) := by
            have h1 : (ks.card : ℝ) ≤ (numBlocks n D : ℝ) := by
              have : ks.card ≤ (univ : Finset (Fin (numBlocks n D))).card :=
                Finset.card_le_card (filter_subset _ _)
              simpa [Finset.card_univ, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr this
            exact h1.trans (le_of_lt hNub)
          have hsb_le : (numSubBlocks n : ℝ) ≤ log2 (n : ℝ) := numSubBlocks_le_log2 (by omega)
          have hmul : (ks.card : ℝ) * (numSubBlocks n : ℝ) ≤ log2 (log2 (n : ℝ)) * log2 (n : ℝ) :=
            mul_le_mul hks_le hsb_le (Nat.cast_nonneg _) (by linarith)
          exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_prod_le_n (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-3 : ℝ) := by
          rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
    calc
      μ.real (goodEvent r n D)ᶜ
          ≤ μ.real ((allFullEdges r n D)ᶜ ∪
              ⋃ t ∈ Icc 1 n, ⋃ k ∈ ks, ⋃ j ∈ (univ : Finset (Fin (numSubBlocks n))),
                ⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ}) :=
        measureReal_mono hbad_sub
      _ ≤ μ.real (allFullEdges r n D)ᶜ +
            μ.real (⋃ t ∈ Icc 1 n, ⋃ k ∈ ks, ⋃ j ∈ (univ : Finset (Fin (numSubBlocks n))),
              ⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ}) :=
        measureReal_union_le' μ _ _
      _ = μ.real (⋃ t ∈ Icc 1 n, ⋃ k ∈ ks, ⋃ j ∈ (univ : Finset (Fin (numSubBlocks n))),
            ⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ}) := by
        rw [show μ.real (allFullEdges r n D)ᶜ = 0 from measureReal_compl_allFullEdges_eq_zero r n D,
          zero_add]
      _ ≤ ∑ t ∈ Icc 1 n,
            μ.real (⋃ k ∈ ks, ⋃ j ∈ (univ : Finset (Fin (numSubBlocks n))),
              ⋃ ℬ ∈ smallVF t k, {Γ | ¬ condHolds r n D t ℬ k j Γ}) :=
        measureReal_biUnion_le μ _ _
      _ ≤ ∑ _t ∈ Icc 1 n, (n : ℝ) ^ (-3 : ℝ) := Finset.sum_le_sum hterm_t
      _ = (n : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = (n : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
      _ ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      _ = (n : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
  · exact Filter.Eventually.of_forall fun n => measureReal_le_one_of_prob _ _

end Papers.arxiv_2511_23341
