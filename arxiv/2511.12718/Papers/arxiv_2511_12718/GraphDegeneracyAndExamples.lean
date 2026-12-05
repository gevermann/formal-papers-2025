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

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2511_12718.DeterministicGraph
public import Papers.arxiv_2511_12718.LowerBoundAndMulticlass

import Mathlib.Data.Set.Card

/-!
# Canonical Graph Degeneracy Bridges, Boundary Cases, and Structural Witnesses

Connects the one-inclusion graph and hypergraph regret theory of `arXiv:2511.12718v1` to the
reusable `SimpleGraph.IsSubgraphDegenerate`, `SimpleGraph.degeneracy`, and `Hypergraph.trace`
APIs, removes the `1 ≤ N` hypothesis in Theorem 4, and provides concrete non-degenerate
witnesses and sharp degree/edge counts for Figures 1 and 2, Section VI, and Theorem 8.

## Main declarations

- `hasSubgraphMinDegreeLe_iff_isSubgraphDegenerate`, `hasSubgraphMinDegreeLe_iff_degeneracy_le`,
  `isSubgraphDegenerate_oneInclusionGraph_two_mul_vcDim`,
  `degeneracy_oneInclusionGraph_le_two_mul_vcDim`,
  `deterministic_minimax_le_of_isSubgraphDegenerate`, `deterministic_minimax_le_of_degeneracy`,
  `deterministic_minimax_asymptotic_of_isSubgraphDegenerate_uniform`: canonical bridges to
  `SimpleGraph.IsSubgraphDegenerate` and `SimpleGraph.degeneracy`.
- `exists_isMinimaxLooOptimal_of_isDeterministicClass_all_N`,
  `deterministic_minimax_is_equalizer_of_connected_all_N`: full `N : ℕ` forms of Theorem 4
  including `N = 0`.
- `ncard_edgeSet_oneInclusionGraph_barrierThresholdClass_fin_four`,
  `exists_nontrivial_deterministic_graph_witness`: exact 4-edge count and non-degenerate witness
  for Figure 1, Theorems 4–6, and Corollary 1.
- `degree_lt_dUniqueValuesClass`, `degree_weightOne_dUniqueValuesClass_two_five`,
  `isSubgraphDegenerate_oneInclusionGraph_dUniqueValuesClass`,
  `degeneracy_oneInclusionGraph_dUniqueValuesClass_le`,
  `minimaxLooRegretReal_dUniqueValuesClass_asymptotic_le`: middle-layer degrees and sharp
  `d`-degeneracy asymptotic regret bound for `dUniqueValuesClass d` (Figure 2 and Section VI).
- `mem_oneInclusionHypergraphOfSet_edgeSet_iff_mem_trace`,
  `multiclass_hypergraph_avg_degree_regret_bound_uniform`,
  `exists_nontrivial_multiclass_hypergraph_avg_degree_witness`: `Hypergraph.trace` bridge,
  uniform Theorem 8 asymptotic bound, and `m = 3` witness.

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/realizable_hypothesis_classes.tex:1-96` (Figures 1–2, Theorems 4–7, Corollary 1),
- `sections/multiclasss.tex` (Theorem 8 `\label{theorem_multiclass}`), and
- `appendix_sections/deterministic_hypothesis_class.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Asymptotics Convexity Finset Filter ProbabilityTheory Real Set
open scoped BigOperators Hypergraph Topology

/-! ### 1. Canonical Graph Degeneracy Bridges -/

/-- `HasSubgraphMinDegreeLe G k` coincides with `SimpleGraph.IsSubgraphDegenerate G k` on any
vertex type `V`. -/
theorem hasSubgraphMinDegreeLe_iff_isSubgraphDegenerate {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasSubgraphMinDegreeLe G k ↔ G.IsSubgraphDegenerate k := by
  rw [hasSubgraphMinDegreeLe_iff, SimpleGraph.isSubgraphDegenerate_iff]
  refine ⟨fun h S hSfin hSne ↦ ?_, fun h H hne hfin ↦ ?_⟩
  · let H : G.Subgraph :=
      { verts := S
        Adj := fun u v ↦ u ∈ S ∧ v ∈ S ∧ G.Adj u v
        adj_sub := fun hadj ↦ hadj.2.2
        edge_vert := fun hadj ↦ hadj.1
        symm := ⟨fun _ _ hadj ↦ ⟨hadj.2.1, hadj.1, hadj.2.2.symm⟩⟩ }
    obtain ⟨v, hv, hncard⟩ := h H hSne hSfin
    have himg : Subtype.val '' H.coe.neighborSet ⟨v, hv⟩ = {w ∈ S | G.Adj v w} := by
      ext w
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.Subgraph.coe_adj]
      exact ⟨fun ⟨⟨z, _⟩, ⟨_, hzs, hadj⟩, hzw⟩ ↦ hzw ▸ ⟨hzs, hadj⟩,
        fun ⟨hws, hadj⟩ ↦ ⟨⟨w, hws⟩, ⟨hv, hws, hadj⟩, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg] at hncard
    exact ⟨v, hv, hncard⟩
  · obtain ⟨v, hv, hncard⟩ := h H.verts hfin hne
    have hsub : Subtype.val '' H.coe.neighborSet ⟨v, hv⟩ ⊆ {w ∈ H.verts | G.Adj v w} := by
      rintro _ ⟨⟨w, hw⟩, hadj, rfl⟩
      exact ⟨hw, H.adj_sub hadj⟩
    refine ⟨v, hv, ?_⟩
    calc (H.coe.neighborSet ⟨v, hv⟩).ncard
      _ = (Subtype.val '' H.coe.neighborSet ⟨v, hv⟩).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ {w ∈ H.verts | G.Adj v w}.ncard :=
            Set.ncard_le_ncard hsub (hfin.subset fun _ hw ↦ hw.1)
      _ ≤ k := hncard

/-- On a finite vertex type, `HasSubgraphMinDegreeLe G k` is equivalent to
`G.degeneracy ≤ k`. -/
theorem hasSubgraphMinDegreeLe_iff_degeneracy_le {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ)
    :
    HasSubgraphMinDegreeLe G k ↔ G.degeneracy ≤ k :=
  (hasSubgraphMinDegreeLe_iff_isSubgraphDegenerate G k).trans
    SimpleGraph.degeneracy_le_iff_of_finite.symm

/-- If a deterministic binary class `Θ` has VC-dimension at most `d`, its one-inclusion graph is
`(2 * d)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_oneInclusionGraph_two_mul_vcDim {N d : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ)
    (hvc : HasBinaryVCDimLe Θ d) (x : Fin N → X) :
    (oneInclusionGraph Θ x).IsSubgraphDegenerate (2 * d) :=
  (hasSubgraphMinDegreeLe_iff_isSubgraphDegenerate _ _).mp
    (hasSubgraphMinDegreeLe_two_mul_of_hasBinaryVCDimLe hΘ hvc x)

/-- If a deterministic binary class `Θ` has VC-dimension at most `d`, its one-inclusion graph has
degeneracy at most `2 * d`. -/
theorem degeneracy_oneInclusionGraph_le_two_mul_vcDim {N d : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ)
    (hvc : HasBinaryVCDimLe Θ d) (x : Fin N → X) :
    (oneInclusionGraph Θ x).degeneracy ≤ 2 * d :=
  (isSubgraphDegenerate_oneInclusionGraph_two_mul_vcDim hΘ hvc x).degeneracy_le

/-- Non-asymptotic minimax regret bound parameterized by `SimpleGraph.IsSubgraphDegenerate`. -/
theorem deterministic_minimax_le_of_isSubgraphDegenerate {N k : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 2 ≤ N)
    (hne : Θ.Nonempty) {x : Fin N → X} (hk : (oneInclusionGraph Θ x).IsSubgraphDegenerate k) :
    minimaxLooRegretReal x Θ ≤
      (k : ℝ) * Real.log (N : ℝ) / (N : ℝ) - Real.log (1 - 1 / (N : ℝ)) :=
  deterministic_minimax_le_of_subgraph_minDegree hΘ hN hne
    ((hasSubgraphMinDegreeLe_iff_isSubgraphDegenerate _ _).mpr hk)

/-- Non-asymptotic minimax regret bound parameterized by the exact graph degeneracy invariant
`(oneInclusionGraph Θ x).degeneracy`. -/
theorem deterministic_minimax_le_of_degeneracy {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) (hN : 2 ≤ N)
    (hne : Θ.Nonempty) (x : Fin N → X) :
    minimaxLooRegretReal x Θ ≤
      ((oneInclusionGraph Θ x).degeneracy : ℝ) * Real.log (N : ℝ) / (N : ℝ) -
        Real.log (1 - 1 / (N : ℝ)) :=
  deterministic_minimax_le_of_isSubgraphDegenerate hΘ hN hne
    (oneInclusionGraph Θ x).isSubgraphDegenerate_degeneracy_of_finite

private lemma neg_log_one_sub_inv_isLittleO_aux :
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

/-- Uniform asymptotic minimax regret bound over all `k`-subgraph-degenerate deterministic
hypothesis classes in universe `u`. -/
theorem deterministic_minimax_asymptotic_of_isSubgraphDegenerate_uniform.{u} (k : ℕ) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ N ≥ 2, ∀ (X : Type u) (Θ : Set (CondHypothesis X Bool)) (x : Fin N → X),
        IsDeterministicClass Θ → Θ.Nonempty → (oneInclusionGraph Θ x).IsSubgraphDegenerate k →
          minimaxLooRegretReal x Θ ≤ (k : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N :=
  ⟨fun N ↦ -Real.log (1 - 1 / (N : ℝ)), neg_log_one_sub_inv_isLittleO_aux,
    fun _ hN _ _ _ hΘ hne hk ↦ by
      simpa [sub_eq_add_neg] using deterministic_minimax_le_of_isSubgraphDegenerate hΘ hN hne hk⟩

/-! ### 2. Boundary `N = 0` Removal for Theorem 4 -/

/-- Existence of a minimax-optimal binary leave-one-out learner for every `N : ℕ` (including
`N = 0`). -/
theorem exists_isMinimaxLooOptimal_of_isDeterministicClass_all_N {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ)
    {x : Fin N → X} [hR : Nonempty (RealizableSeq Θ x)] :
    ∃ q : LooLearner N X Bool, IsMinimaxLooOptimal x Θ q := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨⟨y₀, hy₀⟩⟩ := hR
    obtain ⟨θ₀, hθ₀, _⟩ := isRealizable_iff.mp hy₀
    have hloo0 : ∀ (q : LooLearner 0 X Bool) (y : Fin 0 → Bool), looRegret x y Θ q = 0 := by
      intro q y
      have hy : y = y₀ := Subsingleton.elim y y₀
      subst hy
      have himgq : (fun θ ↦ hypLooRegret x y θ q) '' Θ = {0} := by
        ext z; simp only [Set.mem_image, hypLooRegret_zero_len, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨θ₀, hθ₀, h.symm⟩⟩
      rw [looRegret_def, himgq, csSup_singleton]
    let q₀ : LooLearner 0 X Bool := fun _ _ ↦ uniformSimplex Bool
    refine ⟨q₀, ?_⟩
    rw [isMinimaxLooOptimal_iff, minimaxLooRegret_def]
    have hworst : ∀ q : LooLearner 0 X Bool, worstCaseLooRegret x Θ q = 0 := fun q ↦ by
      rw [worstCaseLooRegret_def]; simp_rw [hloo0 q]; exact ciSup_const
    simp_rw [hworst]; exact ciInf_const.symm
  · exact exists_isMinimaxLooOptimal_of_isDeterministicClass hΘ hN

/-- Equalizer property of minimax-optimal binary leave-one-out learners on connected
one-inclusion graphs for every `N : ℕ` (including `N = 0`). -/
theorem deterministic_minimax_is_equalizer_of_connected_all_N {N : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ)
    {x : Fin N → X} (hconn : (oneInclusionGraph Θ x).Connected)
    {q : LooLearner N X Bool} (hq : IsMinimaxLooOptimal x Θ q) :
    ∀ u v : RealizableSeq Θ x, looRegret x u.1 Θ q = looRegret x v.1 Θ q := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro u v
    have huv : u.1 = v.1 := Subsingleton.elim u.1 v.1
    rw [huv]
  · exact deterministic_minimax_is_equalizer_of_connected hΘ hN hconn hq

/-! ### 3. Figure 1 (`barrierThresholdClass`, `n = 4`) Exact Edge Count and Witness -/

private def barrierVert4 {x : Fin 4 → ℝ} (hx : StrictMono x) (i : Fin 5) :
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

private lemma barrierVert4_injective {x : Fin 4 → ℝ} (hx : StrictMono x) :
    Function.Injective (barrierVert4 hx) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have ht := congr_fun (congrArg Subtype.val hij) ⟨i.1, by omega⟩
    simp only [barrierVert4, le_refl, decide_true] at ht
    rw [decide_eq_false (by omega : ¬ j.1 ≤ i.1)] at ht; exact Bool.noConfusion ht
  · have ht := congr_fun (congrArg Subtype.val hij) ⟨j.1, by omega⟩
    simp only [barrierVert4, le_refl, decide_true] at ht
    rw [decide_eq_false (by omega : ¬ i.1 ≤ j.1)] at ht; exact Bool.noConfusion ht

private lemma barrierVert4_surjective {x : Fin 4 → ℝ} (hx : StrictMono x) :
    Function.Surjective (barrierVert4 hx) := by
  intro u
  obtain ⟨h, hh, hall⟩ :=
    (isRealizable_iff_forall_weights_eq_one isDeterministicClass_barrierThresholdClass).mp u.2
  obtain ⟨θ, rfl⟩ := mem_barrierThresholdClass_iff.mp hh
  have hu_eq : ∀ t : Fin 4, u.1 t = decide (θ < x t) := fun t ↦ by_contra fun hne ↦ by
    linarith [deterministicHypOfFn_weights_ne (fun z : ℝ ↦ decide (θ < z)) (x t) hne, hall t]
  let k : ℕ := #{t : Fin 4 | x t ≤ θ}
  refine ⟨⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (by simp))⟩, ?_⟩
  ext t; rw [hu_eq t]; dsimp only [barrierVert4]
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

private lemma card_filter_decide_le_iff (a b : Fin 5) :
    #{t : Fin 4 | decide (a.1 ≤ t.1) ≠ decide (b.1 ≤ t.1)} = 1 ↔
      b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma barrierVert4_adj_iff {x : Fin 4 → ℝ} (hx : StrictMono x) (i j : Fin 5) :
    (oneInclusionGraph barrierThresholdClass x).Adj (barrierVert4 hx i) (barrierVert4 hx j) ↔
      j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 := by
  rw [oneInclusionGraph_adj]
  exact card_filter_decide_le_iff i j

/-- On any strictly increasing 4-point sequence `x : Fin 4 → ℝ`,
`oneInclusionGraph barrierThresholdClass x` has exactly `4` edges (forming a path on `5`
vertices, Figure 1). -/
theorem ncard_edgeSet_oneInclusionGraph_barrierThresholdClass_fin_four
    {x : Fin 4 → ℝ} (hx : StrictMono x) :
    (oneInclusionGraph barrierThresholdClass x).edgeSet.ncard = 4 := by
  let f : Fin 4 → Sym2 (RealizableSeq barrierThresholdClass x) :=
    fun k ↦ s(barrierVert4 hx k.castSucc, barrierVert4 hx k.succ)
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_injective 4 (barrierVert4_injective hx h1)
    · have hv1 := congrArg Fin.val (barrierVert4_injective hx h1)
      have hv2 := congrArg Fin.val (barrierVert4_injective hx h2)
      dsimp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega
  have hrange : (oneInclusionGraph barrierThresholdClass x).edgeSet = Set.range f := by
    ext e
    induction e with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet, Set.mem_range]
      refine ⟨fun hadj ↦ ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := barrierVert4_surjective hx u
        obtain ⟨j, rfl⟩ := barrierVert4_surjective hx v
        rcases (barrierVert4_adj_iff hx i j).mp hadj with hij | hji
        · refine ⟨⟨i.1, by omega⟩, ?_⟩
          have hi : (⟨i.1, by omega⟩ : Fin 4).castSucc = i := Fin.ext rfl
          have hj : (⟨i.1, by omega⟩ : Fin 4).succ = j := Fin.ext hij.symm
          simp only [f, hi, hj]
        · refine ⟨⟨j.1, by omega⟩, ?_⟩
          have hj : (⟨j.1, by omega⟩ : Fin 4).castSucc = j := Fin.ext rfl
          have hi : (⟨j.1, by omega⟩ : Fin 4).succ = i := Fin.ext hji.symm
          simp only [f, hi, hj, Sym2.eq_swap]
      · rintro ⟨k, heq⟩
        have hadj : (oneInclusionGraph barrierThresholdClass x).Adj
            (barrierVert4 hx k.castSucc) (barrierVert4 hx k.succ) :=
          (barrierVert4_adj_iff hx k.castSucc k.succ).mpr (Or.inl rfl)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma hasBinaryVCDimLe_barrierThresholdClass :
    HasBinaryVCDimLe barrierThresholdClass 1 := by
  classical
  rw [hasBinaryVCDimLe_iff, ProbabilityTheory.hasVCDimLe_iff]
  intro S hScard hshat
  obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  let z : ℝ := if a < b then a else b
  have hzS : z ∈ S := by dsimp only [z]; split_ifs <;> assumption
  obtain ⟨C, hC, hSC⟩ := ProbabilityTheory.shattersSet_iff.mp hshat
    (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hzS))
  obtain ⟨h, hh, rfl⟩ := mem_positiveFamily_iff.mp hC
  obtain ⟨θ, rfl⟩ := mem_barrierThresholdClass_iff.mp hh
  by_cases hlt : a < b
  · simp only [z, hlt, ↓reduceIte] at hSC
    have ha_mem : a ∈ (S : Set ℝ) ∩ positiveRegion _ := hSC.symm ▸ Set.mem_singleton a
    have hb_nmem : b ∉ (S : Set ℝ) ∩ positiveRegion _ := fun hb ↦
      hab (Set.mem_singleton_iff.mp (hSC ▸ hb)).symm
    have hθa : θ < a := by simpa [mem_positiveRegion_iff, deterministicHypOfFn_weights_apply,
      ite_eq_left_iff] using ha_mem.2
    have hθb : ¬ (θ < b) := fun hθb ↦ hb_nmem ⟨Finset.mem_coe.mpr hbS, by
      simp [mem_positiveRegion_iff, deterministicHypOfFn_weights_apply, hθb]⟩
    linarith
  · simp only [z, hlt, ↓reduceIte] at hSC
    have hb_mem : b ∈ (S : Set ℝ) ∩ positiveRegion _ := hSC.symm ▸ Set.mem_singleton b
    have ha_nmem : a ∉ (S : Set ℝ) ∩ positiveRegion _ := fun ha ↦
      hab (Set.mem_singleton_iff.mp (hSC ▸ ha))
    have hθb : θ < b := by simpa [mem_positiveRegion_iff, deterministicHypOfFn_weights_apply,
      ite_eq_left_iff] using hb_mem.2
    have hθa : ¬ (θ < a) := fun hθa ↦ ha_nmem ⟨Finset.mem_coe.mpr haS, by
      simp [mem_positiveRegion_iff, deterministicHypOfFn_weights_apply, hθa]⟩
    have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
    linarith

/-- Non-degenerate joint-hypothesis witness on `Fin 4` realizing all hypotheses of Theorems 4, 5,
6, and Corollary 1 simultaneously with exact degeneracy `1` and maximum degree `2`. -/
theorem exists_nontrivial_deterministic_graph_witness :
    ∃ (X : Type) (Θ : Set (CondHypothesis X Bool)) (x : Fin 4 → X),
      IsDeterministicClass Θ ∧ Θ.Nonempty ∧ (oneInclusionGraph Θ x).Connected ∧
        (oneInclusionGraph Θ x).IsSubgraphDegenerate 1 ∧ (oneInclusionGraph Θ x).degeneracy = 1 ∧
        HasBinaryVCDimLe Θ 1 ∧
          ∀ u : RealizableSeq Θ x, ((oneInclusionGraph Θ x).neighborSet u).ncard ≤ 2 := by
  let x : Fin 4 → ℝ := fun t ↦ (t.1 : ℝ)
  have hx : StrictMono x := fun _ _ hab ↦ Nat.cast_lt.mpr hab
  let G := oneInclusionGraph barrierThresholdClass x
  have hdeg1 : G.IsSubgraphDegenerate 1 := by
    intro S _ hSne
    classical
    let T : Finset (Fin 5) := (Finset.univ : Finset (Fin 5)).filter fun i ↦ barrierVert4 hx i ∈ S
    have hTne : T.Nonempty := by
      obtain ⟨u, huS⟩ := hSne
      obtain ⟨i, rfl⟩ := barrierVert4_surjective hx u
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩⟩
    let imax : Fin 5 := T.max' hTne
    have himax_mem : barrierVert4 hx imax ∈ S :=
      (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
    refine ⟨barrierVert4 hx imax, himax_mem, ?_⟩
    have hsub : {w ∈ S | G.Adj (barrierVert4 hx imax) w} ⊆
        {barrierVert4 hx ⟨imax.1 - 1, by omega⟩} := by
      rintro w ⟨hwS, hadj⟩
      obtain ⟨j, rfl⟩ := barrierVert4_surjective hx w
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩
      have hjle : j ≤ imax := Finset.le_max' T j hjT
      rcases (barrierVert4_adj_iff hx imax j).mp hadj with h1 | h2
      · exfalso; have : j.1 ≤ imax.1 := hjle; omega
      · rw [Set.mem_singleton_iff]
        exact congrArg (barrierVert4 hx) (Fin.ext (by dsimp only; omega))
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
  have hdegen : G.degeneracy = 1 := by
    refine le_antisymm hdeg1.degeneracy_le (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
    have hbot : G = ⊥ := SimpleGraph.degeneracy_eq_zero_iff_of_finite.mp h0
    have he4 := ncard_edgeSet_oneInclusionGraph_barrierThresholdClass_fin_four hx
    rw [show oneInclusionGraph barrierThresholdClass x = G from rfl, hbot] at he4
    simp at he4
  have hmaxdeg : ∀ u : RealizableSeq barrierThresholdClass x, (G.neighborSet u).ncard ≤ 2 := by
    intro u
    obtain ⟨i, rfl⟩ := barrierVert4_surjective hx u
    let p₁ := barrierVert4 hx ⟨i.1 - 1, by omega⟩
    let p₂ := barrierVert4 hx ⟨min (i.1 + 1) 4, by omega⟩
    have hsub : G.neighborSet (barrierVert4 hx i) ⊆ ({p₁, p₂} : Set _) := by
      intro w hw
      obtain ⟨j, rfl⟩ := barrierVert4_surjective hx w
      rcases (barrierVert4_adj_iff hx i j).mp (SimpleGraph.mem_neighborSet _ _ _ |>.mp hw) with
        h1 | h2
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
          (congrArg (barrierVert4 hx) (Fin.ext (by dsimp only; omega))))
      · exact Set.mem_insert_iff.mpr (Or.inl
          (congrArg (barrierVert4 hx) (Fin.ext (by dsimp only; omega))))
    exact (Set.ncard_le_ncard hsub ((Set.finite_singleton p₂).insert p₁)).trans
      (Set.ncard_insert_le p₁ {p₂} |>.trans (by simp))
  exact ⟨ℝ, barrierThresholdClass, x, isDeterministicClass_barrierThresholdClass,
    ⟨_, mem_barrierThresholdClass_iff.mpr ⟨0, rfl⟩⟩,
    connected_oneInclusionGraph_barrierThresholdClass_fin_four hx,
    hdeg1, hdegen, hasBinaryVCDimLe_barrierThresholdClass, hmaxdeg⟩

/-! ### 4. Figure 2 (`dUniqueValuesClass 2`, `N = 5`) Middle-Layer Degree and Section VI Bound -/

private lemma hammingDist_bool_eq_one_iff' {N : ℕ} {u v : Fin N → Bool} :
    hammingDist u v = 1 ↔ ∃ t : Fin N, v = Function.update u t (!u t) := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (h : #{t : Fin N | u t ≠ v t} = 1)
    refine ⟨t, funext fun s ↦ ?_⟩; by_cases hst : s = t
    · subst hst; have hne : u s ≠ v s := (Finset.mem_filter.mp
        (by simp [ht] : s ∈ ({s : Fin N | u s ≠ v s} : Finset (Fin N)))).2
      rw [Function.update_self]; cases hu : u s <;> cases hv : v s <;> simp_all
    · rw [Function.update_of_ne hst]; by_contra hne
      have hmem : s ∈ ({r : Fin N | u r ≠ v r} : Finset (Fin N)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, Ne.symm hne⟩
      rw [ht, Finset.mem_singleton] at hmem; exact hst hmem
  · subst ht; have heq : ({s : Fin N | u s ≠ Function.update u t (!u t) s} : Finset (Fin N)) =
      {t} := by ext s; by_cases hst : s = t <;> simp [hst]
    simpa [hammingDist] using congrArg Finset.card heq

/-- Every realizable sequence with strictly fewer than `d` positive entries has degree `N` in the
one-inclusion graph of `dUniqueValuesClass d` on an injective feature sequence. -/
theorem degree_lt_dUniqueValuesClass {d N : ℕ} {x : Fin N → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) (u : RealizableSeq (dUniqueValuesClass d) x)
    (hw : #{t : Fin N | u.1 t = true} < d)
    [Fintype (RealizableSeq (dUniqueValuesClass d) x)]
    [DecidableRel (oneInclusionGraph (dUniqueValuesClass d) x).Adj] :
    (oneInclusionGraph (dUniqueValuesClass d) x).degree u = N := by
  classical
  let T : Finset (Fin N) := {t : Fin N | u.1 t = true}
  have hTcard : #T < d := hw
  let f : Fin N ↪ RealizableSeq (dUniqueValuesClass d) x :=
    ⟨fun t ↦ ⟨Function.update u.1 t (!u.1 t),
      (isRealizable_dUniqueValuesClass_iff hx).mpr (by
        by_cases hut : u.1 t = true
        · have heq : ({s : Fin N | Function.update u.1 t (!u.1 t) s = true} : Finset (Fin N)) =
              T.erase t := by ext s; by_cases hst : s = t <;> simp [T, hst, hut]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hut⟩)]
          omega
        · have huf : u.1 t = false := Bool.eq_false_iff.mpr hut
          have heq : ({s : Fin N | Function.update u.1 t (!u.1 t) s = true} : Finset (Fin N)) =
              insert t T := by ext s; by_cases hst : s = t <;> simp [T, hst, huf]
          rw [heq, Finset.card_insert_of_notMem (by simp [T, huf])]; omega)⟩,
    fun t₁ t₂ h ↦ by
      have hval := congrArg (fun v ↦ v.1 t₁) h; dsimp only at hval
      rw [Function.update_self] at hval; by_contra hne
      rw [Function.update_of_ne hne] at hval
      cases hu : u.1 t₁ <;> simp [hu] at hval⟩
  have hset :
      (oneInclusionGraph (dUniqueValuesClass d) x).neighborFinset u = Finset.univ.map f := by
    ext v; rw [SimpleGraph.mem_neighborFinset, oneInclusionGraph_adj, hammingDist_bool_eq_one_iff',
      Finset.mem_map]
    exact ⟨fun ⟨t, hv⟩ ↦ ⟨t, Finset.mem_univ t, Subtype.ext (by
        change Function.update u.1 t (!u.1 t) = v.1; exact hv.symm)⟩,
      fun ⟨t, _, hv⟩ ↦ ⟨t, by subst hv; rfl⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_map, Finset.card_fin]

/-- For `d = 2` and `N = 5` (Figure 2), every middle-layer realizable sequence of weight `1`
has degree `5`. -/
theorem degree_weightOne_dUniqueValuesClass_two_five {x : Fin 5 → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) (u : RealizableSeq (dUniqueValuesClass 2) x)
    (hw : #{t : Fin 5 | u.1 t = true} = 1)
    [Fintype (RealizableSeq (dUniqueValuesClass 2) x)]
    [DecidableRel (oneInclusionGraph (dUniqueValuesClass 2) x).Adj] :
    (oneInclusionGraph (dUniqueValuesClass 2) x).degree u = 5 :=
  degree_lt_dUniqueValuesClass hx u (by omega)

/-- For every `d, N : ℕ` and injective `x : Fin N → [0, 1]`, the one-inclusion graph of
`dUniqueValuesClass d` is `d`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_oneInclusionGraph_dUniqueValuesClass (d N : ℕ)
    {x : Fin N → Set.Icc (0 : ℝ) 1} (hx : Function.Injective x) :
    (oneInclusionGraph (dUniqueValuesClass d) x).IsSubgraphDegenerate d := by
  classical
  exact SimpleGraph.isSubgraphDegenerate_iff_forall_induce_minDegree.mpr fun S hS ↦
    minDegree_induce_dUniqueValuesClass_le hx (Finset.coe_nonempty.mpr hS)

/-- For every `d, N : ℕ` and injective `x : Fin N → [0, 1]`, the one-inclusion graph of
`dUniqueValuesClass d` has degeneracy at most `d`. -/
theorem degeneracy_oneInclusionGraph_dUniqueValuesClass_le (d N : ℕ)
    {x : Fin N → Set.Icc (0 : ℝ) 1} (hx : Function.Injective x) :
    (oneInclusionGraph (dUniqueValuesClass d) x).degeneracy ≤ d :=
  (isSubgraphDegenerate_oneInclusionGraph_dUniqueValuesClass d N hx).degeneracy_le

/-- Section VI concluding remark: because `oneInclusionGraph (dUniqueValuesClass d) x` is
`d`-degenerate (half of the general `2 * d` VC-dimension bound), Theorem 5 yields the sharp
asymptotic upper bound `d * log N / N + o(log N / N)`. -/
theorem minimaxLooRegretReal_dUniqueValuesClass_asymptotic_le (d : ℕ) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ N ≥ 2, ∀ x : Fin N → Set.Icc (0 : ℝ) 1, Function.Injective x →
        minimaxLooRegretReal x (dUniqueValuesClass d) ≤
          (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N := by
  have hne : (dUniqueValuesClass d).Nonempty := by
    classical
    exact ⟨deterministicHypOfFn (fun z ↦ decide (∃ i : Fin d, z = ⟨0, le_rfl, zero_le_one⟩)),
      mem_dUniqueValuesClass_iff.mpr ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩, rfl⟩⟩
  refine ⟨fun N ↦ -Real.log (1 - 1 / (N : ℝ)), neg_log_one_sub_inv_isLittleO_aux,
    fun N hN x hx ↦ ?_⟩
  simpa [sub_eq_add_neg] using deterministic_minimax_le_of_isSubgraphDegenerate
    (isDeterministicClass_dUniqueValuesClass d) hN hne
    (isSubgraphDegenerate_oneInclusionGraph_dUniqueValuesClass d N hx)

/-! ### 5. Canonical `Hypergraph.trace` Bridge and Multi-Class Theorem 8 Witness -/

/-- For any subset `W ⊆ {y | IsRealizable Θ x y}`, the hyperedges of
`oneInclusionHypergraphOfSet W` are precisely the hyperedges of the canonical trace hypergraph
`(oneInclusionHypergraph Θ x).trace W` of cardinality at least `2`. -/
theorem mem_oneInclusionHypergraphOfSet_edgeSet_iff_mem_trace {N m : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X (Fin m))} {x : Fin N → X} {W : Set (Fin N → Fin m)}
    (hW : W ⊆ {y | IsRealizable Θ x y}) {e : Set (Fin N → Fin m)} :
    e ∈ E(oneInclusionHypergraphOfSet W) ↔
      e ∈ E((oneInclusionHypergraph Θ x).trace W) ∧ 2 ≤ e.ncard := by
  refine ⟨fun he ↦ ?_, fun ⟨htrace, h2⟩ ↦ ?_⟩
  · obtain ⟨_, h2, t, u, rfl⟩ := mem_oneInclusionHypergraphOfSet_edgeSet.mp he
    let f : Set (Fin N → Fin m) := {y | IsRealizable Θ x y ∧ leaveOneOut y t = u}
    have hfw : f ∩ W = {y ∈ W | leaveOneOut y t = u} := by
      ext y; simp only [f, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hloo⟩, hyW⟩ ↦ ⟨hyW, hloo⟩, fun ⟨hyW, hloo⟩ ↦ ⟨⟨hW hyW, hloo⟩, hyW⟩⟩
    have hne : (f ∩ W).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hfw]; omega)
    have hf_edge : f ∈ E(oneInclusionHypergraph Θ x) := by
      rw [oneInclusionHypergraph_def, mem_oneInclusionHypergraphOfSet_edgeSet]
      refine ⟨fun _ h ↦ h.1, ?_, t, u, rfl⟩
      calc 2 ≤ (f ∩ W).ncard := by rw [hfw]; exact h2
        _ ≤ f.ncard := Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite f)
    exact ⟨Hypergraph.mem_trace_edgeSet_iff.mpr ⟨f, hf_edge, hne, hfw⟩, h2⟩
  · obtain ⟨f, hf, _, rfl⟩ := Hypergraph.mem_trace_edgeSet_iff.mp htrace
    rw [oneInclusionHypergraph_def, mem_oneInclusionHypergraphOfSet_edgeSet] at hf
    obtain ⟨_, _, t, u, rfl⟩ := hf
    have hfw : {y | y ∈ {y | IsRealizable Θ x y} ∧ leaveOneOut y t = u} ∩ W =
        {y ∈ W | leaveOneOut y t = u} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hloo⟩, hyW⟩ ↦ ⟨hyW, hloo⟩, fun ⟨hyW, hloo⟩ ↦ ⟨⟨hW hyW, hloo⟩, hyW⟩⟩
    rw [hfw] at h2 ⊢
    exact mem_oneInclusionHypergraphOfSet_edgeSet.mpr ⟨fun _ h ↦ h.1, h2, t, u, rfl⟩

private lemma two_mul_log_ge_one_of_ge_three_aux {N : ℕ} (hN : 3 ≤ N) :
    1 ≤ 2 * Real.log (N : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (1 / 2))
    rw [← Real.exp_add] at hm; norm_num at hm; linarith
  have h3 : Real.exp 1 ≤ 4 := by
    have hm := mul_le_mul h2 h2 (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.exp_add] at hm; norm_num at hm; exact hm
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog := Real.log_le_log (Real.exp_pos 1) (by nlinarith : Real.exp 1 ≤ (N : ℝ) ^ 2)
  rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; exact hlog

/-- Uniform asymptotic Theorem 8 bound: there exists a remainder `r = o(log N / N)` depending
only on `(m, μ)` that bounds `minimaxLooRegretReal x Θ` uniformly across all `X : Type u`, all
deterministic nonempty `Θ`, and all `x : Fin N → X` with `HasSubhypergraphAvgDegreeLe Θ x μ`. -/
theorem multiclass_hypergraph_avg_degree_regret_bound_uniform.{u} (m : ℕ) (hm : 1 ≤ m)
    (μ : ℝ) (hμ0 : 0 ≤ μ) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ N ≥ 2, ∀ (X : Type u) (Θ : Set (CondHypothesis X (Fin m))) (x : Fin N → X),
        IsDeterministicClass Θ → Θ.Nonempty → HasSubhypergraphAvgDegreeLe Θ x μ →
          minimaxLooRegretReal x Θ ≤ μ * Real.log (N : ℝ) / (N : ℝ) + r N := by
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨fun _ ↦ 0, Asymptotics.isLittleO_zero _ _, fun N hN X Θ x hdet hΘ _ ↦ ?_⟩
    rw [multiclass_minimaxLooRegretReal_one (by omega) hdet hΘ x, add_zero]
    exact div_nonneg (mul_nonneg hμ0 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
      (by positivity)
  · have hm2 : 2 ≤ m := by omega
    let r : ℕ → ℝ := fun N ↦
      if 2 ≤ N then μ * Real.log ((m - 1 : ℕ) : ℝ) / (N : ℝ) - Real.log (1 - 1 / (N : ℝ)) else 0
    refine ⟨r, ?_, fun N hN X Θ x hdet hΘ hdeg ↦ ?_⟩
    · rw [Asymptotics.isLittleO_iff_tendsto']
      · have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        have ht1 : Tendsto (fun N : ℕ ↦ μ * Real.log ((m - 1 : ℕ) : ℝ) / Real.log (N : ℝ))
            Filter.atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_top
        have ht2 : Tendsto
            (fun N : ℕ ↦ (-Real.log (1 - 1 / (N : ℝ)) * (N : ℝ)) / Real.log (N : ℝ))
            Filter.atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (tendsto_const_nhds (x := (2 : ℝ)).div_atTop hlog_top) ?_ ?_ <;>
            filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
          · have h1N : 0 < 1 - 1 / (N : ℝ) := by
              have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
              linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) this]
            exact div_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos h1N.le
              (by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]))) (by positivity))
              (by linarith [two_mul_log_ge_one_of_ge_three_aux hN3])
          · have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
            have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
            have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
            have hub : -Real.log (1 - 1 / (N : ℝ)) ≤ 1 / ((N : ℝ) - 1) := by
              rw [show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp,
                ← Real.log_inv, inv_div]
              exact (Real.log_le_sub_one_of_pos (div_pos hNpos hNm1)).trans
                (le_of_eq (by field_simp; ring))
            exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hub hNpos.le).trans
              (by rw [one_div_mul_eq_div, div_le_iff₀ hNm1]; linarith))
              (by linarith [two_mul_log_ge_one_of_ge_three_aux hN3])
        have ht12 := ht1.add ht2; rw [add_zero] at ht12; refine ht12.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log (N : ℝ) := by
          linarith [two_mul_log_ge_one_of_ge_three_aux hN3]
        dsimp only [r]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (by omega)).elim]
        field_simp [hNpos.ne', hlog_pos.ne']; ring
      · filter_upwards [Filter.eventually_ge_atTop 3] with N hN3 hzero
        exact absurd hzero (div_pos (by linarith [two_mul_log_ge_one_of_ge_three_aux hN3])
          (Nat.cast_pos.mpr (by omega))).ne'
    · have hbd := multiclass_hypergraph_avg_degree_nonasymptotic hm2 hN hdet hΘ hdeg
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [r]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hN).elim]
      rw [Real.log_mul hm1_pos.ne' hNpos.ne'] at hbd; linarith [show
        μ * (Real.log ((m - 1 : ℕ) : ℝ) + Real.log (N : ℝ)) / (N : ℝ) =
        μ * Real.log (N : ℝ) / (N : ℝ) + μ * Real.log ((m - 1 : ℕ) : ℝ) / (N : ℝ) by ring]

/-- Non-degenerate multi-class witness (`m = 3`) for every `N ≥ 2`: constructs a deterministic
hypothesis class whose one-inclusion hypergraph contains a `3`-element hyperedge while
satisfying `HasSubhypergraphAvgDegreeLe Θ x 1` and `hypergraphAvgDegree = 1`. -/
theorem exists_nontrivial_multiclass_hypergraph_avg_degree_witness (N : ℕ) (hN : 2 ≤ N) :
    ∃ (X : Type) (Θ : Set (CondHypothesis X (Fin 3))) (x : Fin N → X),
      IsDeterministicClass Θ ∧ Θ.Nonempty ∧
        (∃ e ∈ E(oneInclusionHypergraph Θ x), e.ncard = 3) ∧
        HasSubhypergraphAvgDegreeLe Θ x 1 ∧
        hypergraphAvgDegree (oneInclusionHypergraph Θ x) = 1 := by
  let ySeq : Fin 3 → (Fin N → Fin 3) := fun c t ↦ if t.1 = 0 then c else 0
  let Θ : Set (CondHypothesis (Fin N) (Fin 3)) := Set.range fun c ↦ deterministicHypOfFn (ySeq c)
  have hdet : IsDeterministicClass Θ := by
    rw [isDeterministicClass_iff]
    rintro _ ⟨c, rfl⟩; exact isDeterministicHyp_deterministicHypOfFn _
  have hΘne : Θ.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hy_inj : Function.Injective ySeq := fun c₁ c₂ h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    simpa [ySeq] using h0
  have hreal_eq : {y : Fin N → Fin 3 | IsRealizable Θ id y} = Set.range ySeq := by
    ext y
    rw [Set.mem_ofPred_eq, isRealizable_iff_forall_weights_eq_one hdet, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨c, rfl⟩, hall⟩
      refine ⟨c, funext fun t ↦ by_contra fun hne ↦ ?_⟩
      have ht := hall t
      dsimp only [id] at ht
      linarith [deterministicHypOfFn_weights_ne (ySeq c) t (Ne.symm hne), ht]
    · rintro ⟨c, rfl⟩
      exact ⟨deterministicHypOfFn (ySeq c), ⟨c, rfl⟩,
        fun t ↦ deterministicHypOfFn_weights_self (ySeq c) t⟩
  have hloo_zero : ∀ c : Fin 3,
      leaveOneOut (ySeq c) ⟨0, by omega⟩ = fun _ : Fin (N - 1) ↦ (0 : Fin 3) := by
    intro c; ext i; simp [leaveOneOut_apply, ySeq]
  have hedge_sub : ∀ {W : Set (Fin N → Fin 3)}, W ⊆ Set.range ySeq →
      E(oneInclusionHypergraphOfSet W) ⊆ {W} := by
    intro W hW e he
    obtain ⟨_, h2, t, u, rfl⟩ := mem_oneInclusionHypergraphOfSet_edgeSet.mp he
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ :=
      (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < {y ∈ W | leaveOneOut y t = u}.ncard)
    obtain ⟨c₁, rfl⟩ := hW hy₁.1
    obtain ⟨c₂, rfl⟩ := hW hy₂.1
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg ySeq h)
    have ht0 : t = ⟨0, by omega⟩ := by
      by_contra ht_ne
      have hs0 : (⟨0, by omega⟩ : Fin N) ≠ t := fun h ↦ ht_ne h.symm
      have h0 := leaveOneOut_eq_iff.mp (hy₁.2.trans hy₂.2.symm) ⟨0, by omega⟩ hs0
      exact hc_ne (by simpa [ySeq] using h0)
    rw [ht0] at hy₁ ⊢
    have hu0 : u = fun _ : Fin (N - 1) ↦ (0 : Fin 3) := hy₁.2.symm.trans (hloo_zero c₁)
    rw [Set.mem_singleton_iff]
    ext y; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hyW
    obtain ⟨c, rfl⟩ := hW hyW
    exact (hloo_zero c).trans hu0.symm
  have hsub_deg : HasSubhypergraphAvgDegreeLe Θ id 1 := by
    rw [hasSubhypergraphAvgDegreeLe_iff]
    intro W hWne hWsub
    rw [hreal_eq] at hWsub
    have hfin : (V(oneInclusionHypergraphOfSet W)).Finite := Set.toFinite _
    let F := hfin.toFinset
    have hFne : F.Nonempty :=
      (Set.Finite.toFinset_nonempty hfin).mpr (by rwa [oneInclusionHypergraphOfSet_vertexSet])
    rw [hypergraphAvgDegree_of_finite _ hfin,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hFne.card_pos.ne']
    have hdeg_le : ∀ v ∈ F, ((oneInclusionHypergraphOfSet W).degree v : ℝ) ≤ 1 := by
      intro v _
      have hinc : (oneInclusionHypergraphOfSet W).incEdges v ⊆ {W} :=
        fun e he ↦ hedge_sub hWsub he.1
      have hd : (oneInclusionHypergraphOfSet W).degree v ≤ 1 := by
        rw [Hypergraph.degree_def]
        exact (Set.ncard_le_ncard hinc (Set.finite_singleton W)).trans_eq (Set.ncard_singleton W)
      exact_mod_cast hd
    have hsum : ∑ v ∈ F, ((oneInclusionHypergraphOfSet W).degree v : ℝ) ≤ (F.card : ℝ) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul F _ (1 : ℝ) hdeg_le
    exact (div_le_one (Nat.cast_pos.mpr hFne.card_pos)).mpr hsum
  have hW₀_edge : Set.range ySeq ∈ E(oneInclusionHypergraph Θ id) := by
    rw [oneInclusionHypergraph_def, hreal_eq, mem_oneInclusionHypergraphOfSet_edgeSet]
    refine ⟨Set.Subset.rfl, ?_, ⟨0, by omega⟩, fun _ ↦ (0 : Fin 3), ?_⟩
    · rw [Set.ncard_range_of_injective hy_inj, Nat.card_fin]; omega
    · ext y; simp only [Set.mem_ofPred_eq, iff_self_and]
      rintro ⟨c, rfl⟩; exact hloo_zero c
  have havg1 : hypergraphAvgDegree (oneInclusionHypergraph Θ id) = 1 := by
    have hfin : (V(oneInclusionHypergraph Θ id)).Finite := Set.toFinite _
    let F := hfin.toFinset
    have hFne : F.Nonempty := by
      refine (Set.Finite.toFinset_nonempty hfin).mpr ⟨ySeq 0, ?_⟩
      rw [oneInclusionHypergraph_def, oneInclusionHypergraphOfSet_vertexSet, hreal_eq]
      exact ⟨0, rfl⟩
    rw [hypergraphAvgDegree_of_finite _ hfin,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hFne.card_pos.ne']
    have hdeg_eq : ∀ v ∈ F, ((oneInclusionHypergraph Θ id).degree v : ℝ) = 1 := by
      intro v hv
      have hv_mem : v ∈ Set.range ySeq := by
        have := (Set.Finite.mem_toFinset hfin).mp hv
        rwa [oneInclusionHypergraph_def, oneInclusionHypergraphOfSet_vertexSet, hreal_eq] at this
      have hinc : (oneInclusionHypergraph Θ id).incEdges v = {Set.range ySeq} := by
        ext e; rw [Hypergraph.mem_incEdges_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨he, _⟩ ↦ ?_, fun he ↦ he ▸ ⟨hW₀_edge, hv_mem⟩⟩
        rw [oneInclusionHypergraph_def, hreal_eq] at he
        exact Set.mem_singleton_iff.mp (hedge_sub Set.Subset.rfl he)
      rw [Hypergraph.degree_def, hinc, Set.ncard_singleton, Nat.cast_one]
    rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self (Nat.cast_ne_zero.mpr hFne.card_pos.ne')]
  refine ⟨Fin N, Θ, id, hdet, hΘne,
    ⟨Set.range ySeq, hW₀_edge, by rw [Set.ncard_range_of_injective hy_inj, Nat.card_fin]⟩,
    hsub_deg, havg1⟩

end Papers.arxiv_2511_12718
