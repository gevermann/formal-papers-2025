module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Fogel, Meir Feder, "Leave-One-Out
   Learning with Log-Loss", arXiv:2511.12718 (v1), https://arxiv.org/abs/2511.12718v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2511_12718.Defs

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Deterministic Hypothesis Classes and One-Inclusion Graph Regret Bounds

Complete formalization of the deterministic binary leave-one-out learning theory on one-inclusion
graphs from `arXiv:2511.12718v1` under standard Lean axioms.

## Main declarations

- `looRegret_eq_bot_of_not_isRealizable`, `looRegret_eq_top_of_isRealizable`,
  `looRegret_eq_coe_of_isRealizable`, `worstCaseLooRegret_eq_iSup_realizableSeq`: exact reduction
  of deterministic leave-one-out regret to realizable outcome sequences.
- `feature_ne_of_adj_coord`, `IsValidEdgeAssignment`, `edgeLearner`,
  `looRegret_edgeLearner_eq_sum_neighbors`: repeated-feature separation and edge-probability
  learner construction without feature-injectivity assumptions.
- `card_realizableSeq_barrierThresholdClass_fin_four`,
  `connected_oneInclusionGraph_barrierThresholdClass_fin_four`: 5-vertex path-graph benchmark on
  `barrierThresholdClass` for strictly increasing 4-point sequences.
- `exists_isMinimaxLooOptimal_of_isDeterministicClass`,
  `deterministic_minimax_is_equalizer_of_connected`: compactness existence of minimax-optimal
  learners and equalizer property on connected one-inclusion graphs.
- `HasSubgraphMinDegreeLe`, `deterministic_minimax_le_of_subgraph_minDegree`,
  `deterministic_minimax_asymptotic_of_subgraph_minDegree`: recursive outer-layer peeling regret
  bounds under bounded subgraph minimal degree.
- `hasSubgraphMinDegreeLe_two_mul_of_hasBinaryVCDimLe`, `deterministic_minimax_le_of_vcDim`,
  `deterministic_minimax_asymptotic_of_vcDim`: Haussler–Littlestone–Warmuth density bridge and
  VC-dimension regret bounds.
- `deterministic_minimax_le_mul_log_two_of_maxDegree`,
  `deterministic_minimax_le_div_of_maxDegree`: uniform `1 / 2` edge-assignment regret bounds under
  bounded maximum degree.

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/realizable_hypothesis_classes.tex:1-24` (Figure 1):
  `looRegret_eq_bot_of_not_isRealizable`, `edgeLearner`,
  `card_realizableSeq_barrierThresholdClass_fin_four`,
  `connected_oneInclusionGraph_barrierThresholdClass_fin_four`.
- `sections/realizable_hypothesis_classes.tex:27-30`,
  `appendix_sections/deterministic_hypothesis_class.tex:6-15` (Theorem 4):
  `exists_isMinimaxLooOptimal_of_isDeterministicClass`,
  `deterministic_minimax_is_equalizer_of_connected`.
- `sections/realizable_hypothesis_classes.tex:40-46`,
  `appendix_sections/deterministic_hypothesis_class.tex:25-62` (Theorem 5, Table I):
  `HasSubgraphMinDegreeLe`, `deterministic_minimax_le_of_subgraph_minDegree`,
  `deterministic_minimax_asymptotic_of_subgraph_minDegree`.
- `sections/realizable_hypothesis_classes.tex:55-61`,
  `appendix_sections/deterministic_hypothesis_class.tex:71-74` (Corollary 1):
  `hasSubgraphMinDegreeLe_two_mul_of_hasBinaryVCDimLe`, `deterministic_minimax_le_of_vcDim`,
  `deterministic_minimax_asymptotic_of_vcDim`.
- `sections/realizable_hypothesis_classes.tex:67-73`,
  `appendix_sections/deterministic_hypothesis_class.tex:84-86` (Theorem 6):
  `deterministic_minimax_le_mul_log_two_of_maxDegree`,
  `deterministic_minimax_le_div_of_maxDegree`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Asymptotics Convexity Finset Filter ProbabilityTheory Real Set
open scoped BigOperators Topology

/-! ### 1. Deterministic Realizability, Leave-One-Out Regret, and Edge-Probability Learners -/

private lemma bool_eq_of_ne_of_ne {b₀ b₁ b₂ : Bool} (h₁ : b₀ ≠ b₁) (h₂ : b₀ ≠ b₂) : b₁ = b₂ := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> trivial

/-- Every deterministic conditional hypothesis assigns weight `1` to a unique outcome at each
feature `x₀`. -/
theorem existsUnique_weights_eq_one_of_isDeterministicHyp {X Y : Type*}
    {θ : CondHypothesis X Y} (hθ : IsDeterministicHyp θ) (x₀ : X) :
    ∃! y : Y, (θ x₀).weights y = 1 := by
  classical
  have htot := (θ x₀).total
  have hex : ∃ y : Y, (θ x₀).weights y = 1 := by
    by_contra hno; push Not at hno
    have hzero : (θ x₀).weights = 0 := by
      ext y; exact (isDeterministicHyp_iff.mp hθ x₀ y).resolve_right (hno y)
    rw [hzero, Finsupp.sum_zero_index] at htot; norm_num at htot
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨y₀, hy₀, fun y₁ hy₁ ↦ by_contra fun hne ↦ ?_⟩
  have hsub : ({y₁, y₀} : Finset Y) ⊆ (θ x₀).weights.support := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · simp [hy₁]
    · rw [Finset.mem_singleton.mp hz']; simp [hy₀]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ (θ x₀).weights_nonneg z
  rw [Finset.sum_pair hne, hy₁, hy₀] at hle
  have hsum_eq : ∑ z ∈ (θ x₀).weights.support, (θ x₀).weights z = 1 := htot
  linarith

/-- For a deterministic hypothesis class, `IsRealizable Θ x y` holds iff some `θ ∈ Θ` assigns
probability `1` to `y t` at every coordinate `t`. -/
theorem isRealizable_iff_forall_weights_eq_one {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) {x : Fin N → X} {y : Fin N → Y} :
    IsRealizable Θ x y ↔ ∃ θ ∈ Θ, ∀ t : Fin N, (θ (x t)).weights (y t) = 1 := by
  classical
  rw [isRealizable_iff]
  refine ⟨fun ⟨θ, hθmem, hprod⟩ ↦ ⟨θ, hθmem, fun t ↦ ?_⟩,
    fun ⟨θ, hθmem, hall⟩ ↦ ⟨θ, hθmem, Finset.prod_eq_one fun t _ ↦ hall t⟩⟩
  rcases isDeterministicHyp_iff.mp (isDeterministicClass_iff.mp hΘ θ hθmem) (x t) (y t) with
    h0 | h1
  · linarith [Finset.prod_eq_zero (f := fun s ↦ (θ (x s)).weights (y s)) (Finset.mem_univ t) h0]
  · exact h1

/-- Every nonempty deterministic hypothesis class admits at least one realizable outcome sequence
on any feature tuple `x`. -/
theorem nonempty_realizableSeq_of_nonempty {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hne : Θ.Nonempty)
    (x : Fin N → X) : Nonempty (RealizableSeq Θ x) := by
  obtain ⟨θ, hθmem⟩ := hne
  have hdet := isDeterministicClass_iff.mp hΘ θ hθmem
  refine ⟨⟨fun t ↦ (existsUnique_weights_eq_one_of_isDeterministicHyp hdet (x t)).choose, ?_⟩⟩
  rw [isRealizable_iff_forall_weights_eq_one hΘ]
  exact ⟨θ, hθmem, fun t ↦
    (existsUnique_weights_eq_one_of_isDeterministicHyp hdet (x t)).choose_spec.1⟩

/-- If `y` is realizable by a deterministic class `Θ` on `x` and `x s = x t`, then `y s = y t`. -/
theorem realizable_eq_of_feature_eq {N : ℕ} {X Y : Type*} {Θ : Set (CondHypothesis X Y)}
    (hΘ : IsDeterministicClass Θ) {x : Fin N → X} {y : Fin N → Y} (hy : IsRealizable Θ x y)
    {s t : Fin N} (hx : x s = x t) : y s = y t := by
  obtain ⟨θ, hθmem, hall⟩ := (isRealizable_iff_forall_weights_eq_one hΘ).mp hy
  exact (existsUnique_weights_eq_one_of_isDeterministicHyp
    (isDeterministicClass_iff.mp hΘ θ hθmem) (x s)).unique (hall s) (hx ▸ hall t)

/-- Non-realizable sequences incur leave-one-out regret `⊥` against any deterministic class. -/
theorem looRegret_eq_bot_of_not_isRealizable {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} {y : Fin N → Y} (hy : ¬ IsRealizable Θ x y) (q : LooLearner N X Y) :
    looRegret x y Θ q = ⊥ := by
  rw [looRegret_def, sSup_eq_bot]
  rintro _ ⟨θ, hθmem, rfl⟩
  rw [isRealizable_iff_forall_weights_eq_one hΘ] at hy; push Not at hy
  obtain ⟨t, ht⟩ := hy θ hθmem
  exact hypLooRegret_eq_bot_of_zero (by omega) x y θ q
    ⟨t, (isDeterministicHyp_iff.mp (isDeterministicClass_iff.mp hΘ θ hθmem) (x t) (y t)
      ).resolve_right ht⟩

/-- A realizable sequence incurs leave-one-out regret `⊤` whenever the learner assigns weight `0`
to some realized coordinate. -/
theorem looRegret_eq_top_of_isRealizable {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} {y : Fin N → Y} (hy : IsRealizable Θ x y) (q : LooLearner N X Y)
    (hq0 : ∃ t : Fin N, (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) = 0) :
    looRegret x y Θ q = ⊤ := by
  obtain ⟨θ₀, hθ₀mem, hall₀⟩ := (isRealizable_iff_forall_weights_eq_one hΘ).mp hy
  rw [looRegret_def, eq_top_iff]
  have htop := hypLooRegret_eq_top_of_q_zero (by omega) x y θ₀ q
    (fun t ↦ by rw [hall₀ t]; exact zero_lt_one) hq0
  rw [← htop]; exact le_sSup ⟨θ₀, hθ₀mem, rfl⟩

/-- Finite average negative log-loss formula for `looRegret` on a realizable sequence when all
leave-one-out learner weights along the sequence are strictly positive. -/
theorem looRegret_eq_coe_of_isRealizable {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} {y : Fin N → Y} (hy : IsRealizable Θ x y) (q : LooLearner N X Y)
    (hqpos : ∀ t : Fin N, 0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) :
    looRegret x y Θ q = ((((N : ℝ)⁻¹ * ∑ t : Fin N,
      -Real.log ((q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))) : ℝ) : EReal) := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨θ₀, hθ₀mem, hall₀⟩ := (isRealizable_iff_forall_weights_eq_one hΘ).mp hy
  have hval : ∀ θ ∈ Θ, (∀ t : Fin N, (θ (x t)).weights (y t) = 1) → hypLooRegret x y θ q =
      ((((N : ℝ)⁻¹ * ∑ t : Fin N,
        -Real.log ((q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))) : ℝ) : EReal) := by
    intro θ _ hall
    rw [hypLooRegret_eq_coe_of_pos hN0 x y θ q (fun t ↦ by rw [hall t]; exact zero_lt_one) hqpos,
      ← EReal.coe_mul]
    congr 2; exact Finset.sum_congr rfl fun t _ ↦ by rw [hall t, one_div, Real.log_inv]
  rw [looRegret_def]
  refine le_antisymm (sSup_le_iff.mpr ?_)
    (by rw [← hval θ₀ hθ₀mem hall₀]; exact le_sSup ⟨θ₀, hθ₀mem, rfl⟩)
  rintro _ ⟨θ, hθmem, rfl⟩; dsimp only
  by_cases h0 : ∃ t : Fin N, (θ (x t)).weights (y t) = 0
  · rw [hypLooRegret_eq_bot_of_zero hN0 x y θ q h0]; exact bot_le
  · push Not at h0
    exact (hval θ hθmem fun t ↦ (isDeterministicHyp_iff.mp
      (isDeterministicClass_iff.mp hΘ θ hθmem) (x t) (y t)).resolve_left (h0 t)).le

/-- Realizable sequences always incur nonnegative leave-one-out regret against a deterministic
hypothesis class. -/
theorem looRegret_nonneg_of_isRealizable {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} {y : Fin N → Y} (hy : IsRealizable Θ x y) (q : LooLearner N X Y) :
    (0 : EReal) ≤ looRegret x y Θ q := by
  by_cases hq0 : ∃ t : Fin N, (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) = 0
  · rw [looRegret_eq_top_of_isRealizable hΘ hN hy q hq0]; exact le_top
  · push Not at hq0
    have hqpos : ∀ t : Fin N, 0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) :=
      fun t ↦ lt_of_le_of_ne ((q _ _).weights_nonneg _) (hq0 t).symm
    rw [looRegret_eq_coe_of_isRealizable hΘ hN hy q hqpos, EReal.coe_nonneg]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
      neg_nonneg.mpr (Real.log_nonpos (hqpos t).le (stdSimplex_weights_le_one _ _)))

/-- Worst-case leave-one-out regret reduces to the supremum over realizable outcome sequences. -/
theorem worstCaseLooRegret_eq_iSup_realizableSeq {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} (q : LooLearner N X Y) :
    worstCaseLooRegret x Θ q = ⨆ u : RealizableSeq Θ x, looRegret x u.1 Θ q := by
  rw [worstCaseLooRegret_def]
  refine le_antisymm (iSup_le fun y ↦ ?_)
    (iSup_le fun u ↦ le_iSup (fun y ↦ looRegret x y Θ q) u.1)
  by_cases hy : IsRealizable Θ x y
  · exact le_iSup (fun u : RealizableSeq Θ x ↦ looRegret x u.1 Θ q) ⟨y, hy⟩
  · rw [looRegret_eq_bot_of_not_isRealizable hΘ hN hy q]; exact bot_le

/-- Minimax leave-one-out regret is nonnegative whenever at least one outcome sequence is
realizable. -/
theorem minimaxLooRegret_nonneg_of_realizable {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} [hR : Nonempty (RealizableSeq Θ x)] :
    (0 : EReal) ≤ minimaxLooRegret x Θ := by
  let ⟨u₀⟩ := hR; rw [minimaxLooRegret_def]
  exact le_iInf fun q ↦ (looRegret_nonneg_of_isRealizable hΘ hN u₀.2 q).trans
    (by rw [worstCaseLooRegret_def]; exact le_iSup (fun y ↦ looRegret x y Θ q) u₀.1)

/-- On a finite outcome space, deterministic minimax regret lies in `[0, log |Y|]`. -/
theorem minimaxLooRegret_coe_toReal {N : ℕ} {X Y : Type*} [Fintype Y]
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} [hR : Nonempty (RealizableSeq Θ x)] :
    (minimaxLooRegretReal x Θ : EReal) = minimaxLooRegret x Θ ∧ 0 ≤ minimaxLooRegretReal x Θ ∧
      minimaxLooRegretReal x Θ ≤ Real.log (Fintype.card Y : ℝ) := by
  let ⟨u₀⟩ := hR; have _hY : Nonempty Y := ⟨u₀.1 ⟨0, by omega⟩⟩
  have h0 : (0 : EReal) ≤ minimaxLooRegret x Θ := minimaxLooRegret_nonneg_of_realizable hΘ hN
  have htop := minimaxLooRegret_le_log_card hN x Θ
  have hne_bot : minimaxLooRegret x Θ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0
  have hne_top := ne_top_of_le_ne_top (EReal.coe_ne_top (Real.log (Fintype.card Y : ℝ))) htop
  rw [minimaxLooRegretReal_def]
  exact ⟨EReal.coe_toReal hne_top hne_bot, EReal.toReal_nonneg h0,
    by simpa using EReal.toReal_le_toReal htop hne_bot (EReal.coe_ne_top _)⟩

/-- Helper reducing a real upper bound on `minimaxLooRegretReal` to exhibiting a single learner
whose regret on all realizable sequences is at most `B`. -/
theorem minimaxLooRegretReal_le_of_exists_learner {N : ℕ} {X Y : Type*} [Finite Y]
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} [Nonempty (RealizableSeq Θ x)] {B : ℝ}
    (hq : ∃ q : LooLearner N X Y, ∀ u : RealizableSeq Θ x, looRegret x u.1 Θ q ≤ (B : EReal)) :
    minimaxLooRegretReal x Θ ≤ B := by
  cases nonempty_fintype Y; obtain ⟨q, hqbound⟩ := hq
  have hw : worstCaseLooRegret x Θ q ≤ (B : EReal) := by
    rw [worstCaseLooRegret_eq_iSup_realizableSeq hΘ hN q]; exact iSup_le hqbound
  have hmin : minimaxLooRegret x Θ ≤ (B : EReal) := by
    rw [minimaxLooRegret_def]; exact iInf_le_of_le q hw
  rwa [← (minimaxLooRegret_coe_toReal hΘ hN (x := x)).1, EReal.coe_le_coe_iff] at hmin

/-- Two tuples have identical `leaveOneOut` at coordinate `t` iff they agree at every `s ≠ t`. -/
theorem leaveOneOut_eq_iff {α : Type*} {N : ℕ} {z₁ z₂ : Fin N → α} {t : Fin N} :
    leaveOneOut z₁ t = leaveOneOut z₂ t ↔ ∀ s : Fin N, s ≠ t → z₁ s = z₂ s := by
  refine ⟨fun h s hst ↦ ?_, fun h ↦ ?_⟩
  · by_cases hlt : s.1 < t.1
    · simpa [leaveOneOut_apply, hlt] using congr_fun h ⟨s.1, by omega⟩
    · have hgt : t.1 < s.1 := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) fun heq ↦
        hst (Fin.ext heq.symm)
      have hnotlt : ¬ (s.1 - 1 < t.1) := by omega
      have hsub : s.1 - 1 + 1 = s.1 := by omega
      simpa [leaveOneOut_apply, hnotlt, hsub] using congr_fun h ⟨s.1 - 1, by omega⟩
  · ext i; simp only [leaveOneOut_apply]; refine h _ fun heq ↦ ?_
    have hv := congrArg Fin.val heq; dsimp only at hv; split_ifs at hv <;> omega

/-- Equality of paired leave-one-out contexts reduces to equality of `leaveOneOut` on outcomes. -/
theorem leaveOneOut_pairedSeq_eq_iff {N : ℕ} {X Y : Type*} {x : Fin N → X}
    {y₁ y₂ : Fin N → Y} {t : Fin N} :
    leaveOneOut (pairedSeq x y₁) t = leaveOneOut (pairedSeq x y₂) t ↔
      leaveOneOut y₁ t = leaveOneOut y₂ t := by
  simp only [leaveOneOut_eq_iff, pairedSeq_apply, Prod.mk.injEq, true_and]

/-- Two vertices of `oneInclusionGraph Θ x` are adjacent iff they differ at a unique coordinate
`t` and have identical `leaveOneOut` outside `t`. -/
theorem oneInclusionGraph_adj_iff_exists_coord {N : ℕ} {X Y : Type*} [DecidableEq Y]
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {u v : RealizableSeq Θ x} :
    (oneInclusionGraph Θ x).Adj u v ↔
      ∃ t : Fin N, u.1 t ≠ v.1 t ∧ leaveOneOut u.1 t = leaveOneOut v.1 t := by
  rw [oneInclusionGraph_adj, hammingDist, Finset.card_eq_one]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨t, hdiff, hrest⟩ ↦ ⟨t, ?_⟩⟩
  · have hmem : t ∈ Finset.univ.filter (fun s : Fin N ↦ u.1 s ≠ v.1 s) :=
      ht ▸ Finset.mem_singleton_self t
    refine ⟨t, (Finset.mem_filter.mp hmem).2, leaveOneOut_eq_iff.mpr fun s hst ↦ ?_⟩
    exact by_contra fun hne ↦
      hst (Finset.mem_singleton.mp (ht ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩))
  · ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hne ↦ by_contra fun hst ↦ hne (leaveOneOut_eq_iff.mp hrest s hst),
      fun hst ↦ hst ▸ hdiff⟩

/-- If two realizable sequences `u` and `v` of a deterministic hypothesis class differ at
coordinate `t` and agree outside `t`, then `x t` is distinct from `x s` for every `s ≠ t`. -/
theorem feature_ne_of_adj_coord {N : ℕ} {X Y : Type*} {Θ : Set (CondHypothesis X Y)}
    (hΘ : IsDeterministicClass Θ) {x : Fin N → X} {u v : RealizableSeq Θ x} {t : Fin N}
    (hdiff : u.1 t ≠ v.1 t) (hrest : leaveOneOut u.1 t = leaveOneOut v.1 t) {s : Fin N}
    (hst : s ≠ t) : x s ≠ x t := fun hxs ↦
  hdiff ((realizable_eq_of_feature_eq hΘ u.2 hxs).symm.trans
    ((leaveOneOut_eq_iff.mp hrest s hst).trans (realizable_eq_of_feature_eq hΘ v.2 hxs)))

private def edgeCoord {N : ℕ} {X Y : Type*} [DecidableEq Y]
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {u v : RealizableSeq Θ x}
    (hadj : (oneInclusionGraph Θ x).Adj u v) : Fin N :=
  (oneInclusionGraph_adj_iff_exists_coord.mp hadj).choose

private lemma edgeCoord_spec {N : ℕ} {X Y : Type*} [DecidableEq Y]
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {u v : RealizableSeq Θ x}
    (hadj : (oneInclusionGraph Θ x).Adj u v) :
    u.1 (edgeCoord hadj) ≠ v.1 (edgeCoord hadj) ∧
      leaveOneOut u.1 (edgeCoord hadj) = leaveOneOut v.1 (edgeCoord hadj) :=
  (oneInclusionGraph_adj_iff_exists_coord.mp hadj).choose_spec

private lemma edgeCoord_eq_of_ne {N : ℕ} {X Y : Type*} [DecidableEq Y]
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {u v : RealizableSeq Θ x}
    (hadj : (oneInclusionGraph Θ x).Adj u v) {t : Fin N} (ht : u.1 t ≠ v.1 t) :
    edgeCoord hadj = t :=
  by_contra fun hne ↦ ht (leaveOneOut_eq_iff.mp (edgeCoord_spec hadj).2 t (Ne.symm hne))

private lemma edgeCoord_symm {N : ℕ} {X Y : Type*} [DecidableEq Y]
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {u v : RealizableSeq Θ x}
    (hadj : (oneInclusionGraph Θ x).Adj u v) : edgeCoord hadj.symm = edgeCoord hadj :=
  edgeCoord_eq_of_ne hadj.symm (edgeCoord_spec hadj).1.symm

private lemma eq_of_leaveOneOut_eq_of_apply_eq {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {u v : RealizableSeq Θ x} {t : Fin N}
    (hloo : leaveOneOut u.1 t = leaveOneOut v.1 t) (ht : u.1 t = v.1 t) : u = v := by
  ext s; exact if hst : s = t then hst ▸ ht else leaveOneOut_eq_iff.mp hloo s hst

/-- Every vertex in the binary one-inclusion graph has degree at most `N`. -/
theorem degree_oneInclusionGraph_le {N : ℕ} {X : Type*} (Θ : Set (CondHypothesis X Bool))
    (x : Fin N → X) [Fintype (RealizableSeq Θ x)] [DecidableRel (oneInclusionGraph Θ x).Adj]
    (u : RealizableSeq Θ x) : (oneInclusionGraph Θ x).degree u ≤ N := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : {v // v ∈ (oneInclusionGraph Θ x).neighborFinset u} → Fin N :=
    fun v ↦ edgeCoord ((SimpleGraph.mem_neighborFinset _ _ _).mp v.2)
  have hinj : Function.Injective f := fun v₁ v₂ hfeq ↦ by
    have hadj₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp v₁.2
    have hadj₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp v₂.2
    have ht₁ : u.1 (f v₁) ≠ v₁.1.1 (f v₁) := (edgeCoord_spec hadj₁).1
    have ht₂ : u.1 (f v₁) ≠ v₂.1.1 (f v₁) := by
      have h := (edgeCoord_spec hadj₂).1
      change u.1 (f v₂) ≠ v₂.1.1 (f v₂) at h; rwa [← hfeq] at h
    have hloo₁ : leaveOneOut u.1 (f v₁) = leaveOneOut v₁.1.1 (f v₁) := (edgeCoord_spec hadj₁).2
    have hloo₂ : leaveOneOut u.1 (f v₁) = leaveOneOut v₂.1.1 (f v₁) := by
      have h := (edgeCoord_spec hadj₂).2
      change leaveOneOut u.1 (f v₂) = leaveOneOut v₂.1.1 (f v₂) at h; rwa [← hfeq] at h
    exact Subtype.ext (eq_of_leaveOneOut_eq_of_apply_eq (hloo₁.symm.trans hloo₂)
      (bool_eq_of_ne_of_ne ht₁ ht₂))
  have hcard := Fintype.card_le_of_injective f hinj
  rwa [Fintype.card_coe, Fintype.card_fin] at hcard

/-- Valid edge-probability assignment on `oneInclusionGraph Θ x`: assigns nonnegative weights
summing to `1` across each undirected edge `{u, v}`. -/
def IsValidEdgeAssignment {N : ℕ} {X : Type*} (Θ : Set (CondHypothesis X Bool))
    (x : Fin N → X) (P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ) : Prop :=
  (∀ u v, (oneInclusionGraph Θ x).Adj u v → 0 ≤ P u v) ∧
    (∀ u v, (oneInclusionGraph Θ x).Adj u v → P u v + P v u = 1)

@[simp]
theorem isValidEdgeAssignment_iff {N : ℕ} {X : Type*} {Θ : Set (CondHypothesis X Bool)}
    {x : Fin N → X} {P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ} :
    IsValidEdgeAssignment Θ x P ↔
      (∀ u v, (oneInclusionGraph Θ x).Adj u v → 0 ≤ P u v) ∧
        (∀ u v, (oneInclusionGraph Θ x).Adj u v → P u v + P v u = 1) := Iff.rfl

private def fiberLearnerStep {N : ℕ} {X : Type*} (Θ : Set (CondHypothesis X Bool))
    (x : Fin N → X) (P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ)
    (hP : IsValidEdgeAssignment Θ x P) (t₀ : Fin N) (y₀ : Fin (N - 1) → Bool) :
    StdSimplex ℝ Bool := by
  classical
  exact if hall : ∀ b : Bool, ∃ v : RealizableSeq Θ x, leaveOneOut v.1 t₀ = y₀ ∧ v.1 t₀ = b then
    have hadj : ∀ b : Bool,
        (oneInclusionGraph Θ x).Adj (hall b).choose (hall (!b)).choose := fun b ↦
      oneInclusionGraph_adj_iff_exists_coord.mpr
        ⟨t₀, by simp [(hall b).choose_spec.2, (hall (!b)).choose_spec.2],
          (hall b).choose_spec.1.trans (hall (!b)).choose_spec.1.symm⟩
    mkStdSimplex (fun b ↦ P (hall b).choose (hall (!b)).choose) (fun b ↦ hP.1 _ _ (hadj b))
      (by simpa [Fintype.sum_bool] using hP.2 _ _ (hadj true))
  else if hex : ∃ v : RealizableSeq Θ x, leaveOneOut v.1 t₀ = y₀ then
    diracSimplex (hex.choose.1 t₀)
  else uniformSimplex Bool

/-- Leave-one-out learner induced by an edge-probability assignment `P` on `oneInclusionGraph Θ x`
for an arbitrary feature sequence `x` (handling repeated features without injectivity). -/
def edgeLearner {N : ℕ} {X : Type*} (Θ : Set (CondHypothesis X Bool)) (x : Fin N → X)
    (P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ) (hP : IsValidEdgeAssignment Θ x P) :
    LooLearner N X Bool := by
  classical
  exact fun xTest w ↦
    if hrep : ∃ i : Fin (N - 1), (w i).1 = xTest then diracSimplex (w hrep.choose).2
    else if huniq : ∃ t : Fin N, x t = xTest ∧ ∀ s : Fin N, x s = xTest → s = t then
      fiberLearnerStep Θ x P hP huniq.choose (fun i ↦ (w i).2)
    else uniformSimplex Bool

private lemma fiberLearnerStep_weights_raw {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} {x : Fin N → X}
    {P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ} (hP : IsValidEdgeAssignment Θ x P)
    (u : RealizableSeq Θ x) (t : Fin N) :
    (fiberLearnerStep Θ x P hP t (leaveOneOut u.1 t)).weights (u.1 t) = (by
      classical
      exact if hall : ∀ b : Bool,
          ∃ v : RealizableSeq Θ x, leaveOneOut v.1 t = leaveOneOut u.1 t ∧ v.1 t = b then
        P (hall (u.1 t)).choose (hall (!u.1 t)).choose
      else if hex : ∃ v : RealizableSeq Θ x, leaveOneOut v.1 t = leaveOneOut u.1 t then
        (diracSimplex (hex.choose.1 t)).weights (u.1 t)
      else (uniformSimplex Bool).weights (u.1 t)) := by
  classical
  dsimp only [fiberLearnerStep]; split_ifs; exacts [mkStdSimplex_weights_apply _ _ _ _, rfl, rfl]

/-- When `u` and `v` are adjacent in `oneInclusionGraph Θ x` along coordinate `t`, `edgeLearner`
assigns weight `P u v` to `u.1 t`. -/
theorem edgeLearner_weights_of_adj {N : ℕ} {X : Type*} {Θ : Set (CondHypothesis X Bool)}
    (hΘ : IsDeterministicClass Θ) {x : Fin N → X}
    {P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ} (hP : IsValidEdgeAssignment Θ x P)
    {u v : RealizableSeq Θ x} {t : Fin N} (hdiff : u.1 t ≠ v.1 t)
    (hrest : leaveOneOut u.1 t = leaveOneOut v.1 t) :
    (edgeLearner Θ x P hP (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) = P u v := by
  classical
  let w := leaveOneOut (pairedSeq x u.1) t
  have hy₀ : (fun i ↦ (w i).2) = leaveOneOut u.1 t := by ext i; simp [w]
  have hnorep : ¬ ∃ i : Fin (N - 1), (w i).1 = x t := by
    rintro ⟨i, hi⟩
    let s : Fin N := ⟨if i.1 < t.1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩
    have hst : s ≠ t := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp only [s] at hv; split_ifs at hv <;> omega
    exact feature_ne_of_adj_coord hΘ hdiff hrest hst (by simpa [w, s, leaveOneOut_apply] using hi)
  have huniq : ∃ t' : Fin N, x t' = x t ∧ ∀ s : Fin N, x s = x t → s = t' :=
    ⟨t, rfl, fun s hs ↦ by_contra fun hst ↦ feature_ne_of_adj_coord hΘ hdiff hrest hst hs⟩
  have ht₀ : huniq.choose = t := (huniq.choose_spec.2 t rfl).symm
  change (edgeLearner Θ x P hP (x t) w).weights (u.1 t) = P u v
  dsimp only [edgeLearner]; simp only [hnorep, huniq, ↓reduceDIte, ht₀, hy₀]
  rw [fiberLearnerStep_weights_raw hP u t]
  have hall : ∀ b : Bool,
      ∃ z : RealizableSeq Θ x, leaveOneOut z.1 t = leaveOneOut u.1 t ∧ z.1 t = b := fun b ↦
    if hbu : b = u.1 t then ⟨u, rfl, hbu.symm⟩
    else ⟨v, hrest.symm, (bool_eq_of_ne_of_ne (Ne.symm hbu) hdiff).symm⟩
  split_ifs
  have hu_eq : (hall (u.1 t)).choose = u :=
    eq_of_leaveOneOut_eq_of_apply_eq (hall (u.1 t)).choose_spec.1 (hall (u.1 t)).choose_spec.2
  have hv_eq : (hall (!u.1 t)).choose = v :=
    eq_of_leaveOneOut_eq_of_apply_eq ((hall (!u.1 t)).choose_spec.1.trans hrest)
      (bool_eq_of_ne_of_ne (by rw [(hall (!u.1 t)).choose_spec.2]; simp) hdiff)
  rw [hu_eq, hv_eq]

/-- When `u` has no neighbor in `oneInclusionGraph Θ x` along coordinate `t`, `edgeLearner`
assigns deterministic weight `1` to `u.1 t`. -/
theorem edgeLearner_weights_of_no_adj {N : ℕ} {X : Type*} {Θ : Set (CondHypothesis X Bool)}
    (hΘ : IsDeterministicClass Θ) {x : Fin N → X}
    {P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ} (hP : IsValidEdgeAssignment Θ x P)
    {u : RealizableSeq Θ x} {t : Fin N}
    (hnbr : ¬ ∃ v : RealizableSeq Θ x, u.1 t ≠ v.1 t ∧ leaveOneOut u.1 t = leaveOneOut v.1 t) :
    (edgeLearner Θ x P hP (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) = 1 := by
  classical
  let w := leaveOneOut (pairedSeq x u.1) t
  have hy₀ : (fun i ↦ (w i).2) = leaveOneOut u.1 t := by ext i; simp [w]
  change (edgeLearner Θ x P hP (x t) w).weights (u.1 t) = 1; dsimp only [edgeLearner]
  by_cases hrep : ∃ i : Fin (N - 1), (w i).1 = x t
  · simp only [hrep, ↓reduceDIte]; let i₀ := hrep.choose
    let s : Fin N := ⟨if i₀.1 < t.1 then i₀.1 else i₀.1 + 1, by split_ifs <;> omega⟩
    have hxs : x s = x t := by simpa [w, s, leaveOneOut_apply, i₀] using hrep.choose_spec
    have hus : (w i₀).2 = u.1 s := by simp [w, s, leaveOneOut_apply, i₀]
    rw [hus, realizable_eq_of_feature_eq hΘ u.2 hxs, diracSimplex_weights_self]
  · have huniq : ∃ t' : Fin N, x t' = x t ∧ ∀ s : Fin N, x s = x t → s = t' := by
      refine ⟨t, rfl, fun s hs ↦ by_contra fun hst ↦ hrep ?_⟩
      by_cases hlt : s.1 < t.1
      · exact ⟨⟨s.1, by omega⟩, by simpa [w, leaveOneOut_apply, hlt] using hs⟩
      · have hgt : t.1 < s.1 := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) fun heq ↦
          hst (Fin.ext heq.symm)
        have hnotlt : ¬ (s.1 - 1 < t.1) := by omega
        have hsub : s.1 - 1 + 1 = s.1 := by omega
        exact ⟨⟨s.1 - 1, by omega⟩, by simpa [w, leaveOneOut_apply, hnotlt, hsub] using hs⟩
    have ht₀ : huniq.choose = t := (huniq.choose_spec.2 t rfl).symm
    simp only [hrep, huniq, ↓reduceDIte, ht₀, hy₀]; rw [fiberLearnerStep_weights_raw hP u t]
    have hnot_all : ¬ ∀ b : Bool,
        ∃ z : RealizableSeq Θ x, leaveOneOut z.1 t = leaveOneOut u.1 t ∧ z.1 t = b := by
      intro hall; have hz := (hall (!u.1 t)).choose_spec
      exact hnbr ⟨(hall (!u.1 t)).choose, by rw [hz.2]; simp, hz.1.symm⟩
    have hex : ∃ z : RealizableSeq Θ x, leaveOneOut z.1 t = leaveOneOut u.1 t := ⟨u, rfl⟩
    split_ifs
    rw [show hex.choose.1 t = u.1 t from
      by_contra fun hne ↦ hnbr ⟨hex.choose, Ne.symm hne, hex.choose_spec.symm⟩,
      diracSimplex_weights_self]

/-- Leave-one-out regret of `edgeLearner` at a realizable sequence `u` when all edge weights are
strictly positive equals the average of `-log (P u v)` over neighbors `v` in
`oneInclusionGraph Θ x`. -/
theorem looRegret_edgeLearner_eq_sum_neighbors {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} [Fintype (RealizableSeq Θ x)] [DecidableRel (oneInclusionGraph Θ x).Adj]
    {P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ} (hP : IsValidEdgeAssignment Θ x P)
    (hpos : ∀ u v, (oneInclusionGraph Θ x).Adj u v → 0 < P u v) (u : RealizableSeq Θ x) :
    looRegret x u.1 Θ (edgeLearner Θ x P hP) =
      ((((N : ℝ)⁻¹ * ∑ v ∈ (oneInclusionGraph Θ x).neighborFinset u,
        -Real.log (P u v)) : ℝ) : EReal) := by
  classical
  have hwt_pos : ∀ t : Fin N,
      0 < (edgeLearner Θ x P hP (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) := by
    intro t
    by_cases hnbr : ∃ v : RealizableSeq Θ x, u.1 t ≠ v.1 t ∧ leaveOneOut u.1 t = leaveOneOut v.1 t
    · obtain ⟨v, hdiff, hrest⟩ := hnbr
      rw [edgeLearner_weights_of_adj hΘ hP hdiff hrest]
      exact hpos u v (oneInclusionGraph_adj_iff_exists_coord.mpr ⟨t, hdiff, hrest⟩)
    · rw [edgeLearner_weights_of_no_adj hΘ hP hnbr]; exact zero_lt_one
  rw [looRegret_eq_coe_of_isRealizable hΘ hN u.2 (edgeLearner Θ x P hP) hwt_pos]; congr 2
  let S : Finset (Fin N) := Finset.univ.filter fun t : Fin N ↦
    ∃ v : RealizableSeq Θ x, u.1 t ≠ v.1 t ∧ leaveOneOut u.1 t = leaveOneOut v.1 t
  have hsum_S : (∑ t : Fin N, -Real.log ((edgeLearner Θ x P hP (x t)
        (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t))) =
      ∑ t ∈ S, -Real.log ((edgeLearner Θ x P hP (x t)
        (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun t _ htS ↦ ?_).symm
    have hnot : ¬ ∃ v : RealizableSeq Θ x,
        u.1 t ≠ v.1 t ∧ leaveOneOut u.1 t = leaveOneOut v.1 t := by simpa [S] using htS
    rw [edgeLearner_weights_of_no_adj hΘ hP hnot, Real.log_one, neg_zero]
  rw [hsum_S]
  refine Finset.sum_bij (fun t ht ↦ (Finset.mem_filter.mp ht).2.choose) ?_ ?_ ?_ ?_
  · intro t ht; have hc := (Finset.mem_filter.mp ht).2.choose_spec
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (oneInclusionGraph_adj_iff_exists_coord.mpr ⟨t, hc.1, hc.2⟩)
  · intro t₁ ht₁ t₂ ht₂ hveq
    have hc₁ := (Finset.mem_filter.mp ht₁).2.choose_spec
    have hc₂ := hveq ▸ (Finset.mem_filter.mp ht₂).2.choose_spec
    exact by_contra fun hne ↦ hc₁.1 (leaveOneOut_eq_iff.mp hc₂.2 t₁ hne)
  · intro v hv
    obtain ⟨t, hdiff, hrest⟩ :=
      oneInclusionGraph_adj_iff_exists_coord.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨v, hdiff, hrest⟩⟩
    have hc := (Finset.mem_filter.mp htS).2.choose_spec
    exact ⟨t, htS, eq_of_leaveOneOut_eq_of_apply_eq (hc.2.symm.trans hrest)
      (bool_eq_of_ne_of_ne hc.1 hdiff)⟩
  · intro t ht; have hc := (Finset.mem_filter.mp ht).2.choose_spec
    rw [edgeLearner_weights_of_adj hΘ hP hc.1 hc.2]

/-! ### 1b. Concrete Benchmark: 1-Dimensional Barrier Thresholds on 4 Ordered Points -/

/-- `barrierThresholdClass` is a deterministic hypothesis class. -/
theorem isDeterministicClass_barrierThresholdClass :
    IsDeterministicClass barrierThresholdClass := by
  rw [isDeterministicClass_iff]
  intro h hh; obtain ⟨θ, rfl⟩ := mem_barrierThresholdClass_iff.mp hh
  exact isDeterministicHyp_deterministicHypOfFn _

private def barrierVertex {x : Fin 4 → ℝ} (hx : StrictMono x) (i : Fin 5) :
    RealizableSeq barrierThresholdClass x :=
  ⟨fun t : Fin 4 ↦ decide (i.1 ≤ t.1), by
    rw [isRealizable_iff_forall_weights_eq_one isDeterministicClass_barrierThresholdClass]
    let θ : ℝ := if h0 : i.1 = 0 then x 0 - 1 else x ⟨i.1 - 1, by omega⟩
    refine ⟨_, mem_barrierThresholdClass_iff.mpr ⟨θ, rfl⟩, fun t ↦ ?_⟩
    have heq : decide (i.1 ≤ t.1) = decide (θ < x t) := by
      by_cases h0 : i.1 = 0
      · have hle : x 0 ≤ x t := hx.monotone (Fin.zero_le t)
        have hlt : θ < x t := by simp only [θ, h0, ↓reduceDIte]; linarith
        simp [h0, hlt]
      · simp only [θ, h0, ↓reduceDIte]; by_cases hit : i.1 ≤ t.1
        · simp [hit, hx (Fin.mk_lt_of_lt_val (by omega) : (⟨i.1 - 1, by omega⟩ : Fin 4) < t)]
        · have hj : t ≤ (⟨i.1 - 1, by omega⟩ : Fin 4) :=
            Fin.le_iff_val_le_val.mpr (by dsimp only; omega)
          simp [hit, not_lt.mpr (hx.monotone hj)]
    rw [heq]; exact deterministicHypOfFn_weights_self _ _⟩

private noncomputable def barrierVertexEquiv {x : Fin 4 → ℝ} (hx : StrictMono x) :
    Fin 5 ≃ RealizableSeq barrierThresholdClass x := by
  refine Equiv.ofBijective (barrierVertex hx) ⟨fun i j hij ↦ ?_, fun u ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have ht := congr_fun (congrArg Subtype.val hij) ⟨i.1, by omega⟩
      simp only [barrierVertex, le_refl, decide_true] at ht
      rw [decide_eq_false (by omega : ¬ j.1 ≤ i.1)] at ht; exact Bool.noConfusion ht
    · have ht := congr_fun (congrArg Subtype.val hij) ⟨j.1, by omega⟩
      simp only [barrierVertex, le_refl, decide_true] at ht
      rw [decide_eq_false (by omega : ¬ i.1 ≤ j.1)] at ht; exact Bool.noConfusion ht
  · obtain ⟨h, hh, hall⟩ :=
      (isRealizable_iff_forall_weights_eq_one isDeterministicClass_barrierThresholdClass).mp u.2
    obtain ⟨θ, rfl⟩ := mem_barrierThresholdClass_iff.mp hh
    have hu_eq : ∀ t : Fin 4, u.1 t = decide (θ < x t) := fun t ↦ by_contra fun hne ↦ by
      linarith [deterministicHypOfFn_weights_ne (fun z : ℝ ↦ decide (θ < z)) (x t) hne, hall t]
    let k : ℕ := #{t : Fin 4 | x t ≤ θ}
    refine ⟨⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (by simp))⟩, ?_⟩
    ext t; rw [hu_eq t]; dsimp only [barrierVertex]
    by_cases hθ : θ < x t
    · have hsub : (Finset.univ.filter fun s : Fin 4 ↦ x s ≤ θ) ⊆
          Finset.univ.filter fun s : Fin 4 ↦ s.1 < t.1 := fun s hs ↦ by
        rw [Finset.mem_filter] at hs ⊢; refine ⟨Finset.mem_univ s, by_contra fun hnot ↦ ?_⟩
        linarith [hx.monotone (Fin.le_iff_val_le_val.mpr (by omega) : t ≤ s), hs.2]
      have hcard_lt : (Finset.univ.filter fun s : Fin 4 ↦ s.1 < t.1).card = t.1 := by
        fin_cases t <;> decide
      rw [decide_eq_true hθ]
      exact decide_eq_true ((Finset.card_le_card hsub).trans_eq hcard_lt)
    · have hsub : (Finset.univ.filter fun s : Fin 4 ↦ s.1 ≤ t.1) ⊆
          Finset.univ.filter fun s : Fin 4 ↦ x s ≤ θ := fun s hs ↦ by
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨Finset.mem_univ s, (hx.monotone (Fin.le_iff_val_le_val.mpr hs.2)).trans
          (not_lt.mp hθ)⟩
      have hcard_le : (Finset.univ.filter fun s : Fin 4 ↦ s.1 ≤ t.1).card = t.1 + 1 := by
        fin_cases t <;> decide
      have hgt : t.1 + 1 ≤ k := hcard_le ▸ Finset.card_le_card hsub
      rw [decide_eq_false hθ]
      exact decide_eq_false (by dsimp only [k] at hgt ⊢; omega)

/-- On any strictly increasing 4-point sequence `x : Fin 4 → ℝ`, `barrierThresholdClass` has
exactly `5` realizable sequences. -/
theorem card_realizableSeq_barrierThresholdClass_fin_four {x : Fin 4 → ℝ} (hx : StrictMono x)
    [Fintype (RealizableSeq barrierThresholdClass x)] :
    Fintype.card (RealizableSeq barrierThresholdClass x) = 5 :=
  (Fintype.card_congr (barrierVertexEquiv hx).symm).trans (Fintype.card_fin 5)

/-- Instance-free `Nat.card` form of the 4-point `barrierThresholdClass` benchmark. -/
theorem natCard_realizableSeq_barrierThresholdClass_fin_four {x : Fin 4 → ℝ}
    (hx : StrictMono x) : Nat.card (RealizableSeq barrierThresholdClass x) = 5 := by
  classical
  rw [Nat.card_eq_fintype_card]; exact card_realizableSeq_barrierThresholdClass_fin_four hx

private lemma barrierVertex_adj_succ {x : Fin 4 → ℝ} (hx : StrictMono x) (k : Fin 4) :
    (oneInclusionGraph barrierThresholdClass x).Adj
      (barrierVertex hx k.castSucc) (barrierVertex hx k.succ) := by
  rw [oneInclusionGraph_adj_iff_exists_coord]
  refine ⟨k, by simp [barrierVertex], leaveOneOut_eq_iff.mpr fun s hsk ↦ ?_⟩
  have hsk_val : s.1 ≠ k.1 := Fin.val_ne_of_ne hsk
  dsimp only [barrierVertex, Fin.val_castSucc, Fin.val_succ]
  exact decide_eq_decide.mpr (by omega)

/-- On any strictly increasing 4-point sequence `x : Fin 4 → ℝ`,
`oneInclusionGraph barrierThresholdClass x` is connected. -/
theorem connected_oneInclusionGraph_barrierThresholdClass_fin_four {x : Fin 4 → ℝ}
    (hx : StrictMono x) : (oneInclusionGraph barrierThresholdClass x).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨barrierVertex hx 0, fun u ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (barrierVertexEquiv hx).surjective u
  change (oneInclusionGraph barrierThresholdClass x).Reachable (barrierVertex hx 0)
    (barrierVertex hx i)
  have h01 := (barrierVertex_adj_succ hx 0).reachable
  have h12 := (barrierVertex_adj_succ hx 1).reachable
  have h23 := (barrierVertex_adj_succ hx 2).reachable
  have h34 := (barrierVertex_adj_succ hx 3).reachable
  fin_cases i; exacts [SimpleGraph.Reachable.refl _, h01, h01.trans h12,
    (h01.trans h12).trans h23, ((h01.trans h12).trans h23).trans h34]

/-! ### 2. Minimax Existence and Equalizer Property on Connected Graphs -/

private def inducedEdgeProb {N : ℕ} {X : Type*} {Θ : Set (CondHypothesis X Bool)}
    {x : Fin N → X} (q : LooLearner N X Bool) (u v : RealizableSeq Θ x) : ℝ := by
  classical
  exact if hadj : (oneInclusionGraph Θ x).Adj u v then
    (q (x (edgeCoord hadj)) (leaveOneOut (pairedSeq x u.1) (edgeCoord hadj))).weights
      (u.1 (edgeCoord hadj))
  else 1 / 2

private lemma inducedEdgeProb_of_adj {N : ℕ} {X : Type*} {Θ : Set (CondHypothesis X Bool)}
    {x : Fin N → X} (q : LooLearner N X Bool) {u v : RealizableSeq Θ x}
    (hadj : (oneInclusionGraph Θ x).Adj u v) :
    inducedEdgeProb q u v =
      (q (x (edgeCoord hadj)) (leaveOneOut (pairedSeq x u.1) (edgeCoord hadj))).weights
        (u.1 (edgeCoord hadj)) := by
  classical
  dsimp only [inducedEdgeProb]; simp only [hadj, ↓reduceDIte]

private lemma inducedEdgeProb_of_not_adj {N : ℕ} {X : Type*} {Θ : Set (CondHypothesis X Bool)}
    {x : Fin N → X} (q : LooLearner N X Bool) {u v : RealizableSeq Θ x}
    (hnadj : ¬ (oneInclusionGraph Θ x).Adj u v) : inducedEdgeProb q u v = 1 / 2 := by
  classical
  dsimp only [inducedEdgeProb]; simp only [hnadj, ↓reduceDIte]

private lemma isValidEdgeAssignment_inducedEdgeProb {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} {x : Fin N → X} (q : LooLearner N X Bool) :
    IsValidEdgeAssignment Θ x (inducedEdgeProb q) := by
  refine ⟨fun u v hadj ↦ ?_, fun u v hadj ↦ ?_⟩
  · rw [inducedEdgeProb_of_adj q hadj]; exact (q _ _).weights_nonneg _
  · rw [inducedEdgeProb_of_adj q hadj, inducedEdgeProb_of_adj q hadj.symm, edgeCoord_symm hadj]
    let t := edgeCoord hadj
    have hctx : leaveOneOut (pairedSeq x v.1) t = leaveOneOut (pairedSeq x u.1) t :=
      leaveOneOut_pairedSeq_eq_iff.mpr (edgeCoord_spec hadj).2.symm
    change (q (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) +
        (q (x t) (leaveOneOut (pairedSeq x v.1) t)).weights (v.1 t) = 1
    rw [hctx]
    let μ := q (x t) (leaveOneOut (pairedSeq x u.1) t)
    have htot : ∑ b : Bool, μ.weights b = 1 := by
      rw [← μ.total, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rw [Fintype.sum_bool] at htot
    have hdiff : u.1 t ≠ v.1 t := (edgeCoord_spec hadj).1
    cases hu : u.1 t <;> cases hv : v.1 t <;> simp_all [μ, add_comm]

private lemma looRegret_edgeLearner_induced_le {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} (q : LooLearner N X Bool) (u : RealizableSeq Θ x) :
    looRegret x u.1 Θ
        (edgeLearner Θ x (inducedEdgeProb q) (isValidEdgeAssignment_inducedEdgeProb q)) ≤
      looRegret x u.1 Θ q := by
  let qE := edgeLearner Θ x (inducedEdgeProb q) (isValidEdgeAssignment_inducedEdgeProb q)
  have hle_wt : ∀ t : Fin N,
      (q (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) ≤
        (qE (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) := fun t ↦ by
    by_cases hnbr : ∃ v : RealizableSeq Θ x, u.1 t ≠ v.1 t ∧ leaveOneOut u.1 t = leaveOneOut v.1 t
    · obtain ⟨v, hdiff, hrest⟩ := hnbr
      have hadj := oneInclusionGraph_adj_iff_exists_coord.mpr ⟨t, hdiff, hrest⟩
      dsimp only [qE]
      rw [edgeLearner_weights_of_adj hΘ _ hdiff hrest, inducedEdgeProb_of_adj q hadj,
        edgeCoord_eq_of_ne hadj hdiff]
    · dsimp only [qE]; rw [edgeLearner_weights_of_no_adj hΘ _ hnbr]
      exact stdSimplex_weights_le_one _ _
  by_cases hq0 : ∃ t : Fin N, (q (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) = 0
  · rw [looRegret_eq_top_of_isRealizable hΘ hN u.2 q hq0]; exact le_top
  · push Not at hq0
    have hqpos : ∀ t : Fin N, 0 < (q (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) :=
      fun t ↦ lt_of_le_of_ne ((q _ _).weights_nonneg _) (hq0 t).symm
    have hqEpos : ∀ t : Fin N, 0 < (qE (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) :=
      fun t ↦ lt_of_lt_of_le (hqpos t) (hle_wt t)
    rw [looRegret_eq_coe_of_isRealizable hΘ hN u.2 qE hqEpos,
      looRegret_eq_coe_of_isRealizable hΘ hN u.2 q hqpos, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
      neg_le_neg (Real.log_le_log (hqpos t) (hle_wt t))) (by positivity)

/-- Existence of a minimax-optimal binary leave-one-out learner for any deterministic hypothesis
class with at least one realizable sequence. -/
theorem exists_isMinimaxLooOptimal_of_isDeterministicClass {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} [hR : Nonempty (RealizableSeq Θ x)] :
    ∃ q : LooLearner N X Bool, IsMinimaxLooOptimal x Θ q := by
  classical
  let Pair := RealizableSeq Θ x × RealizableSeq Θ x
  let δ : ℝ := (2 : ℝ)⁻¹ ^ (N + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ < 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ N + 1)).trans_lt
      (by norm_num)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc δ (1 - δ) := ⟨by linarith, by linarith⟩
  let Box : Set (Pair → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc δ (1 - δ)
  let Sym : Set (Pair → ℝ) :=
    {α | ∀ u v, (oneInclusionGraph Θ x).Adj u v → α (u, v) + α (v, u) = 1}
  have hSym_closed : IsClosed Sym := by
    have heq : Sym = ⋂ u : RealizableSeq Θ x, ⋂ v : RealizableSeq Θ x,
        ⋂ (_ : (oneInclusionGraph Θ x).Adj u v), {α : Pair → ℝ | α (u, v) + α (v, u) = 1} := by
      ext α; simp [Sym]
    rw [heq]; exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply (u, v)).add (continuous_apply (v, u))) continuous_const
  let K : Set (Pair → ℝ) := Box ∩ Sym
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right hSym_closed
  have hhalf_K : (fun _ : Pair ↦ (1 / 2 : ℝ)) ∈ K :=
    ⟨fun _ _ ↦ hhalf_mem, fun _ _ _ ↦ by norm_num⟩
  have hvalid_K : ∀ α ∈ K, IsValidEdgeAssignment Θ x (fun u v ↦ α (u, v)) := fun α hα ↦
    ⟨fun u v _ ↦ le_trans hδ_pos.le (hα.1 (u, v) (Set.mem_univ _)).1, hα.2⟩
  let nodeLoss (u : RealizableSeq Θ x) (α : Pair → ℝ) : ℝ :=
    (N : ℝ)⁻¹ * ∑ v ∈ (oneInclusionGraph Θ x).neighborFinset u, -Real.log (α (u, v))
  let obj : (Pair → ℝ) → ℝ := fun α ↦ Finset.univ.sup' Finset.univ_nonempty fun u ↦ nodeLoss u α
  have hcont : ContinuousOn obj K := by
    refine ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun u _ ↦ continuousOn_const.mul ?_
    have hsum_cont : ∀ S : Finset (RealizableSeq Θ x),
        ContinuousOn (fun α : Pair → ℝ ↦ ∑ v ∈ S, -Real.log (α (u, v))) K := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert v S hv ih =>
        simp only [Finset.sum_insert hv]
        exact ((ContinuousOn.log (continuous_apply (u, v)).continuousOn fun α hα ↦
          ne_of_gt (lt_of_lt_of_le hδ_pos (hα.1 (u, v) (Set.mem_univ _)).1)).neg).add ih
    exact hsum_cont _
  obtain ⟨α₀, hα₀K, hmin⟩ := hK_compact.exists_isMinOn ⟨_, hhalf_K⟩ hcont
  let q₀ := edgeLearner Θ x (fun u v ↦ α₀ (u, v)) (hvalid_K α₀ hα₀K)
  have hworst_of_K : ∀ α (hα : α ∈ K),
      worstCaseLooRegret x Θ (edgeLearner Θ x (fun u v ↦ α (u, v)) (hvalid_K α hα)) =
        (obj α : EReal) := fun α hα ↦ by
    let qα := edgeLearner Θ x (fun u v ↦ α (u, v)) (hvalid_K α hα)
    rw [worstCaseLooRegret_eq_iSup_realizableSeq hΘ hN qα]
    have hreg : ∀ u : RealizableSeq Θ x, looRegret x u.1 Θ qα = (nodeLoss u α : EReal) :=
      fun u ↦ looRegret_edgeLearner_eq_sum_neighbors hΘ hN (hvalid_K α hα)
        (fun u' v' _ ↦ lt_of_lt_of_le hδ_pos (hα.1 (u', v') (Set.mem_univ _)).1) u
    refine le_antisymm (iSup_le fun u ↦ ?_) ?_
    · rw [hreg u, EReal.coe_le_coe_iff]
      exact Finset.le_sup' (fun w : RealizableSeq Θ x ↦ nodeLoss w α) (Finset.mem_univ u)
    · obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun w : RealizableSeq Θ x ↦ nodeLoss w α)
      dsimp only [obj]; rw [hu_max, ← hreg u_max]
      exact le_iSup (fun u : RealizableSeq Θ x ↦ looRegret x u.1 Θ qα) u_max
  have hobj₀_le : obj α₀ ≤ Real.log 2 := by
    refine (hmin hhalf_K).trans (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
    dsimp only [nodeLoss]
    rw [one_div, Real.log_inv, neg_neg, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hdeg : ((oneInclusionGraph Θ x).degree u : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast degree_oneInclusionGraph_le Θ x u
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc (N : ℝ)⁻¹ * ((oneInclusionGraph Θ x).degree u * Real.log 2)
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdeg (Real.log_nonneg (by norm_num))) (by positivity)
      _ = Real.log 2 := inv_mul_cancel_left₀ hN_pos.ne' _
  refine ⟨q₀, ?_⟩
  rw [isMinimaxLooOptimal_iff, minimaxLooRegret_def]
  refine le_antisymm (le_iInf_iff.mpr fun q ↦ ?_) (iInf_le _ q₀)
  rw [hworst_of_K α₀ hα₀K]
  by_cases hall_ge : ∀ u v, (oneInclusionGraph Θ x).Adj u v → δ ≤ inducedEdgeProb q u v
  · let α_q : Pair → ℝ := fun p ↦ inducedEdgeProb q p.1 p.2
    have hα_q_K : α_q ∈ K := by
      refine ⟨fun ⟨u, v⟩ _ ↦ ?_, (isValidEdgeAssignment_inducedEdgeProb q).2⟩
      by_cases hadj : (oneInclusionGraph Θ x).Adj u v
      · have hsum1 := (isValidEdgeAssignment_inducedEdgeProb q).2 u v hadj
        exact ⟨hall_ge u v hadj, by dsimp only [α_q]; linarith [hall_ge v u hadj.symm]⟩
      · dsimp only [α_q]; rw [inducedEdgeProb_of_not_adj q hadj]; exact hhalf_mem
    calc (obj α₀ : EReal) ≤ (obj α_q : EReal) := EReal.coe_le_coe_iff.mpr (hmin hα_q_K)
      _ = worstCaseLooRegret x Θ (edgeLearner Θ x (inducedEdgeProb q)
            (isValidEdgeAssignment_inducedEdgeProb q)) := (hworst_of_K α_q hα_q_K).symm
      _ ≤ worstCaseLooRegret x Θ q := by
          rw [worstCaseLooRegret_eq_iSup_realizableSeq hΘ hN,
            worstCaseLooRegret_eq_iSup_realizableSeq hΘ hN]
          exact iSup_mono fun u ↦ looRegret_edgeLearner_induced_le hΘ hN q u
  · push Not at hall_ge
    obtain ⟨u, v, hadj, hlt_δ⟩ := hall_ge
    have hu_le : looRegret x u.1 Θ q ≤ worstCaseLooRegret x Θ q := by
      rw [worstCaseLooRegret_def]; exact le_iSup (fun y ↦ looRegret x y Θ q) u.1
    refine le_trans ?_ hu_le
    by_cases hq0 : ∃ t : Fin N, (q (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) = 0
    · rw [looRegret_eq_top_of_isRealizable hΘ hN u.2 q hq0]; exact le_top
    · push Not at hq0
      have hqpos : ∀ t : Fin N, 0 < (q (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t) :=
        fun t ↦ lt_of_le_of_ne ((q _ _).weights_nonneg _) (hq0 t).symm
      rw [looRegret_eq_coe_of_isRealizable hΘ hN u.2 q hqpos, EReal.coe_le_coe_iff]
      let t₀ := edgeCoord hadj
      have hwt_eq : (q (x t₀) (leaveOneOut (pairedSeq x u.1) t₀)).weights (u.1 t₀) =
          inducedEdgeProb q u v := (inducedEdgeProb_of_adj q hadj).symm
      have hwt_pos : 0 < inducedEdgeProb q u v := hwt_eq ▸ hqpos t₀
      have hsingle : -Real.log (inducedEdgeProb q u v) ≤ ∑ t : Fin N,
          -Real.log ((q (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t)) := by
        rw [← hwt_eq]
        exact Finset.single_le_sum
          (f := fun t : Fin N ↦
            -Real.log ((q (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t)))
          (fun t _ ↦ neg_nonneg.mpr
            (Real.log_nonpos (hqpos t).le (stdSimplex_weights_le_one _ _)))
          (Finset.mem_univ t₀)
      have hlog_δ : -Real.log δ = ((N : ℝ) + 1) * Real.log 2 := by
        simp only [δ, Real.log_pow, Real.log_inv]; push_cast; ring
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hgt : Real.log 2 ≤ (N : ℝ)⁻¹ * (((N : ℝ) + 1) * Real.log 2) := by
        calc Real.log 2 = (N : ℝ)⁻¹ * ((N : ℝ) * Real.log 2) :=
            (inv_mul_cancel_left₀ hN_pos.ne' _).symm
          _ ≤ (N : ℝ)⁻¹ * (((N : ℝ) + 1) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      calc obj α₀ ≤ Real.log 2 := hobj₀_le
        _ ≤ (N : ℝ)⁻¹ * (-Real.log δ) := by rw [hlog_δ]; exact hgt
        _ ≤ (N : ℝ)⁻¹ * (-Real.log (inducedEdgeProb q u v)) := mul_le_mul_of_nonneg_left
          (neg_le_neg (Real.log_le_log hwt_pos hlt_δ.le)) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ t : Fin N,
            -Real.log ((q (x t) (leaveOneOut (pairedSeq x u.1) t)).weights (u.1 t)) :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)

private lemma exists_adj_boundary_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b : V, G.Adj a b ∧ a ∈ S ∧ b ∉ S := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons u w v hadj p' ih => by_cases hw : w ∈ S; exacts [ih hw hv, ⟨u, w, hadj, hu, hw⟩]

private lemma exists_perturbation_card_max_lt {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} (hconn : (oneInclusionGraph Θ x).Connected) {M : ℝ} {q : LooLearner N X Bool}
    (hle : ∀ w : RealizableSeq Θ x, looRegret x w.1 Θ q ≤ (M : EReal))
    {u₀ v₀ : RealizableSeq Θ x} (hu₀ : looRegret x u₀.1 Θ q = (M : EReal))
    (hv₀ : looRegret x v₀.1 Θ q < (M : EReal)) :
    ∃ q' : LooLearner N X Bool, (∀ w : RealizableSeq Θ x, looRegret x w.1 Θ q' ≤ (M : EReal)) ∧
      {w : RealizableSeq Θ x | looRegret x w.1 Θ q' = (M : EReal)}.ncard <
        {w : RealizableSeq Θ x | looRegret x w.1 Θ q = (M : EReal)}.ncard := by
  classical
  let MaxSet : Set (RealizableSeq Θ x) := {w | looRegret x w.1 Θ q = (M : EReal)}
  obtain ⟨p_walk⟩ := hconn u₀ v₀
  obtain ⟨u, v, hadj, huMax, hvNotMax⟩ :=
    exists_adj_boundary_of_walk (S := MaxSet) p_walk hu₀ (ne_of_lt hv₀)
  have hv_lt_M : looRegret x v.1 Θ q < (M : EReal) := lt_of_le_of_ne (hle v) hvNotMax
  have hpos_wt : ∀ (w : RealizableSeq Θ x) (s : Fin N),
      0 < (q (x s) (leaveOneOut (pairedSeq x w.1) s)).weights (w.1 s) := fun w s ↦ by
    by_contra hnp
    have h0 : (q (x s) (leaveOneOut (pairedSeq x w.1) s)).weights (w.1 s) = 0 :=
      le_antisymm (not_lt.mp hnp) ((q _ _).weights_nonneg _)
    have htop := looRegret_eq_top_of_isRealizable hΘ hN w.2 q ⟨s, h0⟩
    exact EReal.coe_ne_top M (eq_top_iff.mpr (htop ▸ hle w))
  let regReal (q₁ : LooLearner N X Bool) (w : RealizableSeq Θ x) : ℝ :=
    (N : ℝ)⁻¹ * ∑ s : Fin N,
      -Real.log ((q₁ (x s) (leaveOneOut (pairedSeq x w.1) s)).weights (w.1 s))
  have hreg_eq : ∀ w : RealizableSeq Θ x, looRegret x w.1 Θ q = (regReal q w : EReal) :=
    fun w ↦ looRegret_eq_coe_of_isRealizable hΘ hN w.2 q (hpos_wt w)
  have hu_val : regReal q u = M := EReal.coe_eq_coe_iff.mp (by rw [← hreg_eq u]; exact huMax)
  have hv_val : regReal q v < M := EReal.coe_lt_coe_iff.mp (by rw [← hreg_eq v]; exact hv_lt_M)
  let t := edgeCoord hadj
  have hdiff : u.1 t ≠ v.1 t := (edgeCoord_spec hadj).1
  have hrest : leaveOneOut u.1 t = leaveOneOut v.1 t := (edgeCoord_spec hadj).2
  let x₀ := x t; let ctx₀ := leaveOneOut (pairedSeq x u.1) t
  have hctx_v : leaveOneOut (pairedSeq x v.1) t = ctx₀ :=
    leaveOneOut_pairedSeq_eq_iff.mpr hrest.symm
  let p : ℝ := (q x₀ ctx₀).weights (u.1 t)
  have hp_pos : 0 < p := hpos_wt u t
  have hp_sum : p + (q x₀ ctx₀).weights (v.1 t) = 1 := by
    let μ := q x₀ ctx₀
    have htot : ∑ b : Bool, μ.weights b = 1 := by
      rw [← μ.total, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rw [Fintype.sum_bool] at htot
    cases hu_b : u.1 t <;> cases hv_b : v.1 t <;> simp_all [p, μ, add_comm]
  have h1mp_pos : 0 < 1 - p := by
    have hv_pos : 0 < (q x₀ ctx₀).weights (v.1 t) := by rw [← hctx_v]; exact hpos_wt v t
    linarith
  let Δ : ℝ := M - regReal q v; have hΔ_pos : 0 < Δ := sub_pos.mpr hv_val
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : ℝ := Real.exp (-(N : ℝ) * (Δ / 2))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_lt_one : c < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let p' : ℝ := 1 - c * (1 - p)
  have hp_lt_p' : p < p' := by dsimp only [p']; nlinarith
  have hp'_pos : 0 < p' := lt_trans hp_pos hp_lt_p'
  have h1mp'_pos : 0 < 1 - p' := by
    rw [show 1 - p' = c * (1 - p) by dsimp only [p']; ring]; positivity
  let μ' : StdSimplex ℝ Bool := mkStdSimplex (fun b ↦ if b = u.1 t then p' else 1 - p')
    (fun b ↦ by split_ifs <;> linarith) (by rw [Fintype.sum_bool]; cases u.1 t <;> simp)
  let q' : LooLearner N X Bool := fun x' ctx' ↦ if x' = x₀ ∧ ctx' = ctx₀ then μ' else q x' ctx'
  have hpos_wt' : ∀ (w : RealizableSeq Θ x) (s : Fin N),
      0 < (q' (x s) (leaveOneOut (pairedSeq x w.1) s)).weights (w.1 s) := fun w s ↦ by
    dsimp only [q']; split_ifs
    · simp only [μ', mkStdSimplex_weights_apply]; split_ifs <;> linarith
    · exact hpos_wt w s
  have hreg'_eq : ∀ w : RealizableSeq Θ x, looRegret x w.1 Θ q' = (regReal q' w : EReal) :=
    fun w ↦ looRegret_eq_coe_of_isRealizable hΘ hN w.2 q' (hpos_wt' w)
  have hmatch_iff : ∀ (w : RealizableSeq Θ x) (s : Fin N),
      (x s = x₀ ∧ leaveOneOut (pairedSeq x w.1) s = ctx₀) ↔ s = t ∧ (w = u ∨ w = v) := by
    intro w s; refine ⟨fun ⟨hxs, hctxs⟩ ↦ ?_, ?_⟩
    · have hst : s = t := by_contra fun hne ↦ feature_ne_of_adj_coord hΘ hdiff hrest hne hxs
      rcases hst with rfl
      have hwloo : leaveOneOut w.1 t = leaveOneOut u.1 t := leaveOneOut_pairedSeq_eq_iff.mp hctxs
      exact if hwu : w.1 t = u.1 t then ⟨rfl, Or.inl (eq_of_leaveOneOut_eq_of_apply_eq hwloo hwu)⟩
        else ⟨rfl, Or.inr (eq_of_leaveOneOut_eq_of_apply_eq (hwloo.trans hrest)
          (bool_eq_of_ne_of_ne (Ne.symm hwu) hdiff))⟩
    · rintro ⟨rfl, rfl | rfl⟩; exacts [⟨rfl, rfl⟩, ⟨rfl, hctx_v⟩]
  have hother_eq : ∀ w : RealizableSeq Θ x, w ≠ u → w ≠ v →
      looRegret x w.1 Θ q' = looRegret x w.1 Θ q := fun w hwu hwv ↦ by
    rw [hreg'_eq w, hreg_eq w, EReal.coe_eq_coe_iff]; dsimp only [regReal]; congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hnot : ¬ (x s = x₀ ∧ leaveOneOut (pairedSeq x w.1) s = ctx₀) := by
      rw [hmatch_iff]; rintro ⟨_, rfl | rfl⟩ <;> contradiction
    dsimp only [q']; simp [hnot]
  have hu'_lt : looRegret x u.1 Θ q' < (M : EReal) := by
    rw [hreg'_eq u, EReal.coe_lt_coe_iff, ← hu_val]; dsimp only [regReal]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨t, Finset.mem_univ t, ?_⟩)
      (inv_pos.mpr hN_pos)
    · by_cases hst : s = t
      · rcases hst with rfl
        have hcond : x t = x₀ ∧ leaveOneOut (pairedSeq x u.1) t = ctx₀ := ⟨rfl, rfl⟩
        dsimp only [q']; simp only [hcond, and_self, ↓reduceIte, μ', mkStdSimplex_weights_apply]
        exact neg_le_neg (Real.log_le_log hp_pos hp_lt_p'.le)
      · have hnot : ¬ (x s = x₀ ∧ leaveOneOut (pairedSeq x u.1) s = ctx₀) :=
          fun h ↦ hst ((hmatch_iff u s).mp h).1
        dsimp only [q']; simp [hnot]
    · have hcond : x t = x₀ ∧ leaveOneOut (pairedSeq x u.1) t = ctx₀ := ⟨rfl, rfl⟩
      dsimp only [q']; simp only [hcond, and_self, ↓reduceIte, μ', mkStdSimplex_weights_apply]
      exact neg_lt_neg (Real.log_lt_log hp_pos hp_lt_p')
  have hv'_lt : looRegret x v.1 Θ q' < (M : EReal) := by
    rw [hreg'_eq v, EReal.coe_lt_coe_iff]
    have hsum_diff : regReal q' v - regReal q v = Δ / 2 := by
      dsimp only [regReal]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hsingle : (∑ s : Fin N,
          (-Real.log ((q' (x s) (leaveOneOut (pairedSeq x v.1) s)).weights (v.1 s)) -
            -Real.log ((q (x s) (leaveOneOut (pairedSeq x v.1) s)).weights (v.1 s)))) =
          -Real.log (1 - p') - -Real.log (1 - p) := by
        rw [Finset.sum_eq_single t]
        · have hv_wt : (q x₀ ctx₀).weights (v.1 t) = 1 - p := by linarith
          dsimp only [q']; rw [hctx_v]
          have hx₀_eq : x t = x₀ := rfl
          simp only [hx₀_eq, and_self, ↓reduceIte, μ', mkStdSimplex_weights_apply,
            ite_eq_right_iff.mpr fun h : v.1 t = u.1 t ↦ (hdiff h.symm).elim, hv_wt]
        · intro s _ hst
          have hnot : ¬ (x s = x₀ ∧ leaveOneOut (pairedSeq x v.1) s = ctx₀) :=
            fun h ↦ hst ((hmatch_iff v s).mp h).1
          dsimp only [q']; simp [hnot]
        · intro ht_abs; exact (ht_abs (Finset.mem_univ t)).elim
      have hlog_diff : -Real.log (1 - p') - -Real.log (1 - p) = (N : ℝ) * (Δ / 2) := by
        have h1mp'_eq : 1 - p' = c * (1 - p) := by dsimp only [p']; ring
        rw [h1mp'_eq, Real.log_mul hc_pos.ne' h1mp_pos.ne']
        simp only [c, Real.log_exp]; ring
      rw [hsingle, hlog_diff, inv_mul_cancel_left₀ hN_pos.ne']
    linarith
  refine ⟨q', fun w ↦ ?_, ?_⟩
  · by_cases hwu : w = u
    · subst hwu; exact hu'_lt.le
    · by_cases hwv : w = v
      · subst hwv; exact hv'_lt.le
      · rw [hother_eq w hwu hwv]; exact hle w
  · refine Set.ncard_lt_ncard ⟨fun w hw ↦ ?_, fun hsub ↦ (ne_of_lt hu'_lt) (hsub huMax)⟩
      (Set.toFinite _)
    exact (hother_eq w (fun h ↦ (ne_of_lt (h ▸ hu'_lt)) hw)
      (fun h ↦ (ne_of_lt (h ▸ hv'_lt)) hw)).symm.trans hw

/-- If `Θ` is deterministic, `1 ≤ N`, and `oneInclusionGraph Θ x` is connected, every
minimax-optimal binary leave-one-out learner `q` attains equal regret across all realizable
sequences `RealizableSeq Θ x`. -/
theorem deterministic_minimax_is_equalizer_of_connected {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    {x : Fin N → X} (hconn : (oneInclusionGraph Θ x).Connected)
    {q : LooLearner N X Bool} (hq : IsMinimaxLooOptimal x Θ q) :
    ∀ u v : RealizableSeq Θ x, looRegret x u.1 Θ q = looRegret x v.1 Θ q := by
  classical
  have _hR : Nonempty (RealizableSeq Θ x) := hconn.nonempty
  let M : ℝ := minimaxLooRegretReal x Θ
  have hM_coe : (M : EReal) = minimaxLooRegret x Θ :=
    (minimaxLooRegret_coe_toReal hΘ hN (x := x)).1
  have hq_worst : worstCaseLooRegret x Θ q = (M : EReal) :=
    (isMinimaxLooOptimal_iff x Θ q).mp hq |>.trans hM_coe.symm
  have hno_sub : ∀ k : ℕ, ∀ q₁ : LooLearner N X Bool,
      (∀ w : RealizableSeq Θ x, looRegret x w.1 Θ q₁ ≤ (M : EReal)) →
      {w : RealizableSeq Θ x | looRegret x w.1 Θ q₁ = (M : EReal)}.ncard = k →
      k < (Set.univ : Set (RealizableSeq Θ x)).ncard → False := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q₁ hle₁ hcard₁ hk_lt
      by_cases hk0 : k = 0
      · subst hk0
        have hemp := (Set.ncard_eq_zero (s := {w : RealizableSeq Θ x |
          looRegret x w.1 Θ q₁ = (M : EReal)}) (Set.toFinite _)).mp hcard₁
        have hall_lt : ∀ w : RealizableSeq Θ x, looRegret x w.1 Θ q₁ < (M : EReal) := fun w ↦
          lt_of_le_of_ne (hle₁ w) fun heq ↦ Set.notMem_empty w (hemp ▸ heq)
        obtain ⟨w_max, _, hw_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun w : RealizableSeq Θ x ↦ looRegret x w.1 Θ q₁)
        have hsup_eq : worstCaseLooRegret x Θ q₁ = looRegret x w_max.1 Θ q₁ := by
          rw [worstCaseLooRegret_eq_iSup_realizableSeq hΘ hN q₁]
          exact le_antisymm (iSup_le fun w ↦ hw_max ▸
            Finset.le_sup' (fun z : RealizableSeq Θ x ↦ looRegret x z.1 Θ q₁) (Finset.mem_univ w))
            (le_iSup (fun w : RealizableSeq Θ x ↦ looRegret x w.1 Θ q₁) w_max)
        have hlt_min : worstCaseLooRegret x Θ q₁ < minimaxLooRegret x Θ := by
          rw [hsup_eq, ← hM_coe]; exact hall_lt w_max
        exact (not_lt_of_ge (by rw [minimaxLooRegret_def]; exact iInf_le _ q₁)) hlt_min
      · obtain ⟨u₀, hu₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp
          (by omega : 0 < {w : RealizableSeq Θ x | looRegret x w.1 Θ q₁ = (M : EReal)}.ncard)
        have hex_out : ∃ v₀ : RealizableSeq Θ x, looRegret x v₀.1 Θ q₁ ≠ (M : EReal) := by
          by_contra hall_eq; push Not at hall_eq
          have huniv : {w : RealizableSeq Θ x | looRegret x w.1 Θ q₁ = (M : EReal)} = Set.univ :=
            Set.eq_univ_of_forall hall_eq
          rw [huniv] at hcard₁; omega
        obtain ⟨v₀, hv₀_ne⟩ := hex_out
        obtain ⟨q₂, hle₂, hlt₂⟩ := exists_perturbation_card_max_lt hΘ hN hconn hle₁
          hu₀ (lt_of_le_of_ne (hle₁ v₀) hv₀_ne)
        rw [hcard₁] at hlt₂
        exact ih _ hlt₂ q₂ hle₂ rfl (lt_trans hlt₂ hk_lt)
  have hle_q : ∀ w : RealizableSeq Θ x, looRegret x w.1 Θ q ≤ (M : EReal) := fun w ↦ by
    rw [← hq_worst, worstCaseLooRegret_eq_iSup_realizableSeq hΘ hN q]
    exact le_iSup (fun z : RealizableSeq Θ x ↦ looRegret x z.1 Θ q) w
  have hall_M : ∀ w : RealizableSeq Θ x, looRegret x w.1 Θ q = (M : EReal) := fun w ↦
    by_contra fun hw_ne ↦ hno_sub _ q hle_q rfl
      (Set.ncard_lt_ncard ⟨Set.subset_univ _, fun hsub ↦ hw_ne (hsub (Set.mem_univ w))⟩
        (Set.toFinite _))
  intro u v; rw [hall_M u, hall_M v]

/-! ### 3. Subgraph Minimal Degree and Outer-Layer Peeling Regret Bounds -/

/-- Every finite nonempty subgraph `H` of `G` contains a vertex of degree at most `k`. -/
def HasSubgraphMinDegreeLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ H : G.Subgraph, H.verts.Nonempty → H.verts.Finite →
    ∃ (v : V) (hv : v ∈ H.verts), (H.coe.neighborSet ⟨v, hv⟩).ncard ≤ k

@[simp]
theorem hasSubgraphMinDegreeLe_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasSubgraphMinDegreeLe G k ↔
      ∀ H : G.Subgraph, H.verts.Nonempty → H.verts.Finite →
        ∃ (v : V) (hv : v ∈ H.verts), (H.coe.neighborSet ⟨v, hv⟩).ncard ≤ k := Iff.rfl

/-- On a finite vertex type, `HasSubgraphMinDegreeLe G k` is equivalent to every nonempty vertex
finset `s` containing a vertex with at most `k` neighbors inside `s`. -/
theorem hasSubgraphMinDegreeLe_iff_forall_finset {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    HasSubgraphMinDegreeLe G k ↔
      ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, #{w ∈ s | G.Adj v w} ≤ k := by
  cases nonempty_fintype V
  refine ⟨fun h s hs ↦ ?_, fun h H hne _ ↦ ?_⟩
  · let H : G.Subgraph :=
      { verts := (s : Set V)
        Adj := fun u v ↦ u ∈ s ∧ v ∈ s ∧ G.Adj u v
        adj_sub := fun hadj ↦ hadj.2.2
        edge_vert := fun hadj ↦ hadj.1
        symm := ⟨fun _ _ hadj ↦ ⟨hadj.2.1, hadj.1, hadj.2.2.symm⟩⟩ }
    obtain ⟨v, hv, hncard⟩ := h H (Finset.coe_nonempty.mpr hs) s.finite_toSet
    have hv_s : v ∈ s := Finset.mem_coe.mp hv
    have himg : Subtype.val '' H.coe.neighborSet ⟨v, hv⟩ =
        (({w ∈ s | G.Adj v w} : Finset V) : Set V) := by
      ext w
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.Subgraph.coe_adj,
        Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun ⟨⟨z, _⟩, ⟨_, hzs, hadj⟩, hzw⟩ ↦ hzw ▸ ⟨hzs, hadj⟩,
        fun ⟨hws, hadj⟩ ↦ ⟨⟨w, Finset.mem_coe.mpr hws⟩, ⟨hv_s, hws, hadj⟩, rfl⟩⟩
    refine ⟨v, hv_s, ?_⟩
    rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hncard
  · classical
    let s : Finset V := H.verts.toFinset
    obtain ⟨v, hvs, hcard⟩ := h s (Set.toFinset_nonempty.mpr hne)
    have hv : v ∈ H.verts := Set.mem_toFinset.mp hvs
    have hsub : Subtype.val '' H.coe.neighborSet ⟨v, hv⟩ ⊆
        (({w ∈ s | G.Adj v w} : Finset V) : Set V) := by
      rintro _ ⟨⟨w, hw⟩, hadj, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hw, H.adj_sub hadj⟩)
    refine ⟨v, hv, ?_⟩
    calc (H.coe.neighborSet ⟨v, hv⟩).ncard
      _ = (Subtype.val '' H.coe.neighborSet ⟨v, hv⟩).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (({w ∈ s | G.Adj v w} : Finset V) : Set V).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = #{w ∈ s | G.Adj v w} := Set.ncard_coe_finset _
      _ ≤ k := hcard

private def outerLayer {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) : Finset V := S.filter fun v ↦ #{w ∈ S | G.Adj v w} ≤ k

private def peelRemaining {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : ℕ → Finset V
  | 0 => Finset.univ
  | r + 1 => peelRemaining G k r \ outerLayer G k (peelRemaining G k r)

private lemma peelRemaining_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    peelRemaining G k r₂ ⊆ peelRemaining G k r₁ := by
  induction hle with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih => exact Finset.sdiff_subset.trans ih

private lemma card_peelRemaining_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, #{w ∈ s | G.Adj v w} ≤ k) (r : ℕ) :
    #(peelRemaining G k r) ≤ Fintype.card V - r := by
  induction r with
  | zero => simp [peelRemaining]
  | succ r ih =>
    by_cases hne : (peelRemaining G k r).Nonempty
    · obtain ⟨v, hv, hdeg⟩ := hk _ hne
      have hv_out : v ∈ outerLayer G k (peelRemaining G k r) := Finset.mem_filter.mpr ⟨hv, hdeg⟩
      have hsub : peelRemaining G k (r + 1) ⊆ (peelRemaining G k r).erase v := fun w hw ↦ by
        rw [peelRemaining, Finset.mem_sdiff] at hw
        exact Finset.mem_erase.mpr ⟨fun h ↦ hw.2 (h ▸ hv_out), hw.1⟩
      have hlt : #(peelRemaining G k (r + 1)) ≤ #(peelRemaining G k r) - 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hv)
      have hpos : 0 < #(peelRemaining G k r) := Finset.card_pos.mpr hne
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [peelRemaining, hne]

private lemma exists_notMem_peelRemaining_succ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, #{w ∈ s | G.Adj v w} ≤ k) (v : V) :
    ∃ r : ℕ, v ∉ peelRemaining G k (r + 1) := by
  refine ⟨Fintype.card V, ?_⟩
  have hle := card_peelRemaining_le hk (Fintype.card V + 1)
  simp [Finset.card_eq_zero.mp (by omega : #(peelRemaining G k (Fintype.card V + 1)) = 0)]

private def peelLayer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, #{w ∈ s | G.Adj v w} ≤ k) (v : V) : ℕ := by
  classical exact Nat.find (exists_notMem_peelRemaining_succ hk v)

private lemma mem_peelRemaining_iff_peelLayer_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, #{w ∈ s | G.Adj v w} ≤ k)
    (v : V) (r : ℕ) : v ∈ peelRemaining G k r ↔ r ≤ peelLayer hk v := by
  classical
  dsimp only [peelLayer]
  refine ⟨fun hv ↦ by_contra fun hlt ↦ Nat.find_spec (exists_notMem_peelRemaining_succ hk v)
    (peelRemaining_antitone G k (by omega) hv), fun hle ↦ ?_⟩
  rcases r with _ | r'
  · exact Finset.mem_univ v
  · exact by_contra fun hnot ↦
      Nat.find_min (exists_notMem_peelRemaining_succ hk v) (by omega) hnot

private lemma card_neighbors_peelLayer_ge_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, #{w ∈ s | G.Adj v w} ≤ k) (v : V) :
    #{w ∈ G.neighborFinset v | peelLayer hk v ≤ peelLayer hk w} ≤ k := by
  let r := peelLayer hk v
  have hvr : v ∈ peelRemaining G k r := (mem_peelRemaining_iff_peelLayer_le hk v r).mpr le_rfl
  have hv_not : v ∉ peelRemaining G k (r + 1) := by
    classical exact Nat.find_spec (exists_notMem_peelRemaining_succ hk v)
  have hv_out : v ∈ outerLayer G k (peelRemaining G k r) :=
    by_contra fun hno ↦ hv_not (Finset.mem_sdiff.mpr ⟨hvr, hno⟩)
  have hfilt_eq : {w ∈ G.neighborFinset v | r ≤ peelLayer hk w} =
      {w ∈ peelRemaining G k r | G.Adj v w} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset,
      mem_peelRemaining_iff_peelLayer_le hk w r, and_comm]
  exact hfilt_eq ▸ (Finset.mem_filter.mp hv_out).2

/-- If every subgraph of `oneInclusionGraph Θ x` has minimal degree at most `k`, recursive
outer-layer peeling achieves `minimaxLooRegretReal x Θ ≤ k * log N / N - log (1 - 1 / N)`
for all `2 ≤ N`. -/
theorem deterministic_minimax_le_of_subgraph_minDegree {N k : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 2 ≤ N)
    (hne : Θ.Nonempty) {x : Fin N → X}
    (hk : HasSubgraphMinDegreeLe (oneInclusionGraph Θ x) k) :
    minimaxLooRegretReal x Θ ≤
      (k : ℝ) * Real.log (N : ℝ) / (N : ℝ) - Real.log (1 - 1 / (N : ℝ)) := by
  classical
  have _hR : Nonempty (RealizableSeq Θ x) := nonempty_realizableSeq_of_nonempty hΘ hne x
  have hN1 : 1 ≤ N := by omega
  have hk_fin : ∀ s : Finset (RealizableSeq Θ x), s.Nonempty →
      ∃ v ∈ s, #{w ∈ s | (oneInclusionGraph Θ x).Adj v w} ≤ k :=
    hasSubgraphMinDegreeLe_iff_forall_finset.mp hk
  let L := peelLayer hk_fin
  let P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ := fun u v ↦
    if L u < L v then 1 / (N : ℝ) else if L v < L u then 1 - 1 / (N : ℝ) else 1 / 2
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have h1m_pos : 0 < 1 - 1 / (N : ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hN_real]
  have hpos_P : ∀ u v : RealizableSeq Θ x, 0 < P u v := fun u v ↦ by
    dsimp only [P]; split_ifs <;> positivity
  have hP_valid : IsValidEdgeAssignment Θ x P := by
    refine ⟨fun u v _ ↦ (hpos_P u v).le, fun u v _ ↦ ?_⟩
    dsimp only [P]; split_ifs <;> linarith
  refine minimaxLooRegretReal_le_of_exists_learner hΘ hN1
    ⟨edgeLearner Θ x P hP_valid, fun u ↦ ?_⟩
  rw [looRegret_edgeLearner_eq_sum_neighbors hΘ hN1 hP_valid
    (fun u' v' _ ↦ hpos_P u' v') u, EReal.coe_le_coe_iff]
  let S_ge := ((oneInclusionGraph Θ x).neighborFinset u).filter fun v ↦ L u ≤ L v
  let S_lt := ((oneInclusionGraph Θ x).neighborFinset u).filter fun v ↦ L v < L u
  have hsplit : (∑ v ∈ (oneInclusionGraph Θ x).neighborFinset u, -Real.log (P u v)) =
      (∑ v ∈ S_ge, -Real.log (P u v)) + (∑ v ∈ S_lt, -Real.log (P u v)) := by
    have hunion : S_ge ∪ S_lt = (oneInclusionGraph Θ x).neighborFinset u := by
      ext v; simp only [S_ge, S_lt, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hv ↦ (le_or_gt (L u) (L v)).imp (fun h ↦ ⟨hv, h⟩) (fun h ↦ ⟨hv, h⟩)⟩
    have hdisj : Disjoint S_ge S_lt := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← Finset.sum_union hdisj, hunion]
  have hge_bound : (∑ v ∈ S_ge, -Real.log (P u v)) ≤ (k : ℝ) * Real.log (N : ℝ) := by
    have hterm : ∀ v ∈ S_ge, -Real.log (P u v) ≤ Real.log (N : ℝ) := fun v hv ↦ by
      have hle : L u ≤ L v := (Finset.mem_filter.mp hv).2
      dsimp only [P]; by_cases hlt : L u < L v
      · simp only [hlt, ↓reduceIte, one_div, Real.log_inv, neg_neg, le_rfl]
      · have heq : L u = L v := by omega
        simp only [heq, lt_self_iff_false, ↓reduceIte, one_div, Real.log_inv, neg_neg]
        exact Real.log_le_log (by norm_num) hN_real
    have hcard_le : (S_ge.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast card_neighbors_peelLayer_ge_le hk_fin u
    calc (∑ v ∈ S_ge, -Real.log (P u v))
      _ ≤ ∑ _v ∈ S_ge, Real.log (N : ℝ) := Finset.sum_le_sum hterm
      _ = (S_ge.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_le (Real.log_nonneg (by linarith))
  have hlt_bound : (∑ v ∈ S_lt, -Real.log (P u v)) ≤
      (N : ℝ) * (-Real.log (1 - 1 / (N : ℝ))) := by
    have hterm_eq : ∀ v ∈ S_lt, -Real.log (P u v) = -Real.log (1 - 1 / (N : ℝ)) := fun v hv ↦ by
      have hlt : L v < L u := (Finset.mem_filter.mp hv).2
      dsimp only [P]; split_ifs <;> first | omega | rfl
    have hcard_le : (S_lt.card : ℝ) ≤ (N : ℝ) := by
      have h1 : S_lt.card ≤ ((oneInclusionGraph Θ x).neighborFinset u).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      exact_mod_cast h1.trans (degree_oneInclusionGraph_le Θ x u)
    have hloss_nonneg : 0 ≤ -Real.log (1 - 1 / (N : ℝ)) :=
      neg_nonneg.mpr (Real.log_nonpos h1m_pos.le (by linarith [one_div_nonneg.mpr hN_pos.le]))
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le hloss_nonneg
  rw [hsplit]
  calc (N : ℝ)⁻¹ * ((∑ v ∈ S_ge, -Real.log (P u v)) + (∑ v ∈ S_lt, -Real.log (P u v)))
    _ ≤ (N : ℝ)⁻¹ * ((k : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (-Real.log (1 - 1 / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (add_le_add hge_bound hlt_bound) (by positivity)
    _ = (k : ℝ) * Real.log (N : ℝ) / (N : ℝ) - Real.log (1 - 1 / (N : ℝ)) := by
          field_simp [hN_pos.ne']; ring

private lemma neg_log_one_sub_inv_isLittleO :
    (fun N : ℕ ↦ -Real.log (1 - 1 / (N : ℝ))) =o[Filter.atTop]
      (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc; rw [Filter.eventually_atTop]
  refine ⟨max 2 ⌈Real.exp (2 / c)⌉₊, fun N hN ↦ ?_⟩
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hexp_le : Real.exp (2 / c) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have h2_le : 2 ≤ c * Real.log (N : ℝ) := by
    have hlog_ge : 2 / c ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp (2 / c)]; exact Real.log_le_log (Real.exp_pos _) hexp_le
    have := mul_le_mul_of_nonneg_left hlog_ge hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have h1m_eq : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by field_simp
  have h1m_pos : 0 < 1 - 1 / (N : ℝ) := by rw [h1m_eq]; positivity
  have hnonneg : 0 ≤ -Real.log (1 - 1 / (N : ℝ)) :=
    neg_nonneg.mpr (Real.log_nonpos h1m_pos.le (by linarith [one_div_nonneg.mpr hN_pos.le]))
  have hupper_2divN : -Real.log (1 - 1 / (N : ℝ)) ≤ 2 / (N : ℝ) := by
    have hinv : (1 - 1 / (N : ℝ))⁻¹ = (N : ℝ) / ((N : ℝ) - 1) := by rw [h1m_eq, inv_div]
    rw [← Real.log_inv, hinv]
    calc Real.log ((N : ℝ) / ((N : ℝ) - 1))
      _ ≤ (N : ℝ) / ((N : ℝ) - 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / ((N : ℝ) - 1) := by field_simp; ring
      _ ≤ 2 / (N : ℝ) := by rw [div_le_div_iff₀ hN1_pos hN_pos]; linarith
  rw [Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (div_pos (Real.log_pos (by linarith)) hN_pos).le]
  calc -Real.log (1 - 1 / (N : ℝ)) ≤ 2 / (N : ℝ) := hupper_2divN
    _ ≤ (c * Real.log (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right h2_le hN_pos.le
    _ = c * (Real.log (N : ℝ) / (N : ℝ)) := mul_div_assoc c _ _

/-- For any nonempty deterministic class `Θ` and sequence of feature tuples `x N : Fin N → X`
whose one-inclusion subgraphs have minimal degree at most `k`,
`minimaxLooRegretReal (x N) Θ ≤ k * log N / N + o(log N / N)`. -/
theorem deterministic_minimax_asymptotic_of_subgraph_minDegree {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hne : Θ.Nonempty)
    (k : ℕ) (x : ∀ N : ℕ, Fin N → X)
    (hk : ∀ N : ℕ, HasSubgraphMinDegreeLe (oneInclusionGraph Θ (x N)) k) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ N ≥ 2, minimaxLooRegretReal (x N) Θ ≤ (k : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N :=
  ⟨fun N ↦ -Real.log (1 - 1 / (N : ℝ)), neg_log_one_sub_inv_isLittleO, fun N hN ↦ by
    simpa [sub_eq_add_neg] using deterministic_minimax_le_of_subgraph_minDegree hΘ hN hne (hk N)⟩

/-! ### 4. Vapnik–Chervonenkis Dimension Density Bridge and Regret Corollaries -/

private lemma vcDim_tupleTrace_le_of_hasVCDimLe {X : Type*} {N d : ℕ} {𝒞 : Set (Set X)}
    (hvc : ProbabilityTheory.HasVCDimLe 𝒞 d) (x : Fin N → X) :
    (ProbabilityTheory.tupleTrace 𝒞 x).vcDim ≤ d := by
  classical
  rw [Finset.vcDim]; refine Finset.sup_le fun I hI ↦ ?_
  by_contra! hgt
  have hshatI : (ProbabilityTheory.tupleTrace 𝒞 x).Shatters I := Finset.mem_shatterer.mp hI
  have hinj : Set.InjOn x (I : Set (Fin N)) := fun i hi j hj hxeq ↦ by
    by_contra hij
    obtain ⟨A, hA, hIA⟩ := hshatI (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hi))
    obtain ⟨C, _, hC⟩ := ProbabilityTheory.mem_tupleTrace_iff.mp hA
    have hiA : i ∈ A := (Finset.mem_inter.mp (hIA.symm ▸ Finset.mem_singleton_self i)).2
    have hjI : j ∈ I ∩ A := Finset.mem_inter.mpr
      ⟨Finset.mem_coe.mp hj, (hC j).mpr (hxeq ▸ (hC i).mp hiA)⟩
    rw [hIA, Finset.mem_singleton] at hjI; exact hij hjI.symm
  have hshatS : ProbabilityTheory.ShattersSet 𝒞 ((I.image x : Finset X) : Set X) := fun T hT ↦ by
    obtain ⟨A, hA, hIA⟩ := hshatI (Finset.filter_subset (fun k ↦ x k ∈ T) I)
    obtain ⟨C, hC, hCiff⟩ := ProbabilityTheory.mem_tupleTrace_iff.mp hA
    refine ⟨C, hC, Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hyS, hyC⟩
      obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyS)
      have hkIA : k ∈ I ∩ A := Finset.mem_inter.mpr ⟨hkI, (hCiff k).mpr hyC⟩
      rw [hIA] at hkIA; exact (Finset.mem_filter.mp hkIA).2
    · intro y hyT
      obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hyT))
      have hkIA : k ∈ I ∩ A := by rw [hIA]; exact Finset.mem_filter.mpr ⟨hkI, hyT⟩
      exact ⟨hT hyT, (hCiff k).mp (Finset.mem_inter.mp hkIA).2⟩
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq
    (show d + 1 ≤ (I.image x).card by rw [Finset.card_image_of_injOn hinj]; omega)
  exact ProbabilityTheory.hasVCDimLe_iff.mp hvc S₀ hS₀card
    (hshatS.mono_right (Finset.coe_subset.mpr hS₀sub))

/-- Haussler–Littlestone–Warmuth subgraph minimal-degree bound: if a deterministic binary
hypothesis class `Θ` has VC-dimension at most `d`, every subgraph of `oneInclusionGraph Θ x`
has minimal degree at most `2 * d`. -/
theorem hasSubgraphMinDegreeLe_two_mul_of_hasBinaryVCDimLe {N d : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ)
    (hvc : HasBinaryVCDimLe Θ d) (x : Fin N → X) :
    HasSubgraphMinDegreeLe (oneInclusionGraph Θ x) (2 * d) := by
  classical
  rw [hasSubgraphMinDegreeLe_iff_forall_finset]; intro s hs
  let supp : RealizableSeq Θ x → Finset (Fin N) :=
    fun u ↦ Finset.univ.filter fun t : Fin N ↦ u.1 t = true
  have hsupp_inj : Function.Injective supp := fun u v heq ↦ by
    ext t; have hmem := Finset.ext_iff.mp heq t
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hu : u.1 t <;> cases hv : v.1 t <;> simp_all
  let 𝒜 : Finset (Finset (Fin N)) := s.image supp
  have h𝒜_sub : 𝒜 ⊆ ProbabilityTheory.tupleTrace (positiveFamily Θ) x := fun A hA ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨θ, hθmem, hall⟩ := (isRealizable_iff_forall_weights_eq_one hΘ).mp u.2
    refine ProbabilityTheory.mem_tupleTrace_iff.mpr
      ⟨positiveRegion θ, mem_positiveFamily_iff.mpr ⟨θ, hθmem, rfl⟩, fun t ↦ ?_⟩
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, mem_positiveRegion_iff]
    exact ⟨fun hut ↦ hut ▸ hall t, fun hwt1 ↦
      (existsUnique_weights_eq_one_of_isDeterministicHyp
        (isDeterministicClass_iff.mp hΘ θ hθmem) (x t)).unique (hall t) hwt1⟩
  have h𝒜_vc : 𝒜.vcDim ≤ d := (Finset.vcDim_mono h𝒜_sub).trans
    (vcDim_tupleTrace_le_of_hasVCDimLe (hasBinaryVCDimLe_iff.mp hvc) x)
  have hsymm_eq : ∀ u v : RealizableSeq Θ x,
      #(symmDiff (supp u) (supp v)) = hammingDist u.1 v.1 := fun u v ↦ by
    rw [hammingDist]; congr 1; ext t
    simp only [Finset.mem_symmDiff, supp, Finset.mem_filter, Finset.mem_univ, true_and]
    cases u.1 t <;> cases v.1 t <;> decide
  have hsum_deg : (∑ u ∈ s, #{v ∈ s | (oneInclusionGraph Θ x).Adj u v}) =
      #(Finset.unitDistPairs 𝒜) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ (supp p.1, supp p.2)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp; rw [Finset.mem_sigma, Finset.mem_filter] at hp
      exact Finset.mem_unitDistPairs.mpr ⟨Finset.mem_image_of_mem supp hp.1,
        Finset.mem_image_of_mem supp hp.2.1,
        (hsymm_eq u v).trans (oneInclusionGraph_adj.mp hp.2.2)⟩
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq; rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨h1, h2⟩
      exact Sigma.ext (hsupp_inj h1) (heq_of_eq (hsupp_inj h2))
    · rintro ⟨A, B⟩ hp; rcases Finset.mem_unitDistPairs.mp hp with ⟨hA, hB, hdist⟩
      obtain ⟨u, hus, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨v, hvs, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨hus, Finset.mem_filter.mpr
        ⟨hvs, oneInclusionGraph_adj.mpr ((hsymm_eq u v).symm.trans hdist)⟩⟩, rfl⟩
  have htotal : (∑ u ∈ s, #{v ∈ s | (oneInclusionGraph Θ x).Adj u v}) ≤ 2 * d * #s := by
    rw [hsum_deg]; exact (Finset.card_unitDistPairs_le_two_mul_vcDim_mul 𝒜).trans
      (by rw [Finset.card_image_of_injective s hsupp_inj]
          exact Nat.mul_le_mul_right #s (Nat.mul_le_mul_left 2 h𝒜_vc))
  by_contra hno; push Not at hno
  have hlower : #s * (2 * d + 1) ≤ ∑ u ∈ s, #{v ∈ s | (oneInclusionGraph Θ x).Adj u v} := by
    calc #s * (2 * d + 1) = ∑ _u ∈ s, (2 * d + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ s, #{v ∈ s | (oneInclusionGraph Θ x).Adj u v} := Finset.sum_le_sum hno
  have hs_pos : 0 < #s := Finset.card_pos.mpr hs
  nlinarith

/-- Non-asymptotic VC-dimension bound: for any nonempty deterministic class `Θ` of VC-dimension
at most `d` and any `x : Fin N → X` with `2 ≤ N`,
`minimaxLooRegretReal x Θ ≤ (2 * d) * log N / N - log (1 - 1 / N)`. -/
theorem deterministic_minimax_le_of_vcDim {N d : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 2 ≤ N)
    (hne : Θ.Nonempty) (hvc : HasBinaryVCDimLe Θ d) (x : Fin N → X) :
    minimaxLooRegretReal x Θ ≤
      (2 * d : ℝ) * Real.log (N : ℝ) / (N : ℝ) - Real.log (1 - 1 / (N : ℝ)) := by
  simpa [Nat.cast_mul] using deterministic_minimax_le_of_subgraph_minDegree hΘ hN hne
    (hasSubgraphMinDegreeLe_two_mul_of_hasBinaryVCDimLe hΘ hvc x)

/-- Asymptotic VC-dimension bound: there exists a universal remainder `r = o(log N / N)`
(independent of `X`, `Θ`, and `x`) with `minimaxLooRegretReal x Θ ≤ (2 * d) * log N / N + r N`
for every nonempty deterministic class `Θ` of VC-dimension at most `d` and `x : Fin N → X`. -/
theorem deterministic_minimax_asymptotic_of_vcDim.{u} (d : ℕ) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ N ≥ 2, ∀ (X : Type u) (Θ : Set (CondHypothesis X Bool)) (x : Fin N → X),
        IsDeterministicClass Θ → Θ.Nonempty → HasBinaryVCDimLe Θ d →
          minimaxLooRegretReal x Θ ≤ (2 * d : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N :=
  ⟨fun N ↦ -Real.log (1 - 1 / (N : ℝ)), neg_log_one_sub_inv_isLittleO, fun _ hN _ _ x hΘ hne hvc ↦
    by simpa [sub_eq_add_neg] using deterministic_minimax_le_of_vcDim hΘ hN hne hvc x⟩

/-! ### 5. Bounded Maximum Degree Regret Bounds -/

/-- Assigning probability `1 / 2` to every edge of `oneInclusionGraph Θ x` bounds
`minimaxLooRegretReal x Θ` by `k * log 2 / N` whenever all vertex degrees are at most `k`. -/
theorem deterministic_minimax_le_mul_log_two_of_maxDegree {N k : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    (hne : Θ.Nonempty) {x : Fin N → X}
    [Fintype (RealizableSeq Θ x)] [DecidableRel (oneInclusionGraph Θ x).Adj]
    (hdeg : ∀ u : RealizableSeq Θ x, (oneInclusionGraph Θ x).degree u ≤ k) :
    minimaxLooRegretReal x Θ ≤ (k : ℝ) * Real.log 2 / (N : ℝ) := by
  have _hR : Nonempty (RealizableSeq Θ x) := nonempty_realizableSeq_of_nonempty hΘ hne x
  let P : RealizableSeq Θ x → RealizableSeq Θ x → ℝ := fun _ _ ↦ 1 / 2
  have hP : IsValidEdgeAssignment Θ x P :=
    ⟨fun _ _ _ ↦ by norm_num [P], fun _ _ _ ↦ by norm_num [P]⟩
  refine minimaxLooRegretReal_le_of_exists_learner hΘ hN ⟨edgeLearner Θ x P hP, fun u ↦ ?_⟩
  rw [looRegret_edgeLearner_eq_sum_neighbors hΘ hN hP (fun _ _ _ ↦ by norm_num [P]) u,
    EReal.coe_le_coe_iff]
  dsimp only [P]; rw [one_div, Real.log_inv, neg_neg, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hu_le : ((oneInclusionGraph Θ x).degree u : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdeg u
  calc (N : ℝ)⁻¹ * (((oneInclusionGraph Θ x).degree u : ℝ) * Real.log 2)
    _ ≤ (N : ℝ)⁻¹ * ((k : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu_le (Real.log_nonneg (by norm_num))) (by positivity)
    _ = (k : ℝ) * Real.log 2 / (N : ℝ) := by ring

/-- If every vertex of `oneInclusionGraph Θ x` has degree at most `k`, then
`minimaxLooRegretReal x Θ ≤ k / N`. -/
theorem deterministic_minimax_le_div_of_maxDegree {N k : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    (hne : Θ.Nonempty) {x : Fin N → X}
    [Fintype (RealizableSeq Θ x)] [DecidableRel (oneInclusionGraph Θ x).Adj]
    (hdeg : ∀ u : RealizableSeq Θ x, (oneInclusionGraph Θ x).degree u ≤ k) :
    minimaxLooRegretReal x Θ ≤ (k : ℝ) / (N : ℝ) := by
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  exact (deterministic_minimax_le_mul_log_two_of_maxDegree hΘ hN hne hdeg).trans
    (div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
      (by positivity))

/-- Instance-free `Set.ncard` form of the bounded maximum-degree regret bound: if every vertex of
`oneInclusionGraph Θ x` has at most `k` neighbors, `minimaxLooRegretReal x Θ ≤ k / N`
(and `≤ k * log 2 / N`). -/
theorem deterministic_minimax_le_of_neighborSet_ncard_le {N k : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 1 ≤ N)
    (hne : Θ.Nonempty) {x : Fin N → X}
    (hdeg : ∀ u : RealizableSeq Θ x, ((oneInclusionGraph Θ x).neighborSet u).ncard ≤ k) :
    minimaxLooRegretReal x Θ ≤ (k : ℝ) * Real.log 2 / (N : ℝ) ∧
      minimaxLooRegretReal x Θ ≤ (k : ℝ) / (N : ℝ) := by
  classical
  have hdeg' : ∀ u : RealizableSeq Θ x, (oneInclusionGraph Θ x).degree u ≤ k := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
    exact hdeg u
  exact ⟨deterministic_minimax_le_mul_log_two_of_maxDegree hΘ hN hne hdeg',
    deterministic_minimax_le_div_of_maxDegree hΘ hN hne hdeg'⟩

end Papers.arxiv_2511_12718
