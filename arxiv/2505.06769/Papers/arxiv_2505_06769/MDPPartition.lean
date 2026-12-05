module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Mahdi JafariRaviz,
   Raimundo Saona, Jakub Svoboda, "Value Iteration with Guessing for Markov Chains and Markov
   Decision Processes", arXiv:2505.06769, https://arxiv.org/abs/2505.06769, DOI:
   https://doi.org/10.1007/978-3-031-90653-4_11. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_06769/README.md.
-/

public import PaperLib.Probability.MarkovChain.AbsorbingPathLaw
public import Papers.arxiv_2505_06769.MarkovChainVI

/-!
# Appendix A: Partition of MDPs and Slow Interval Value Iteration Counterexample

This module formalizes Appendix A (`main.tex:1113–1181`) of `arXiv:2505.06769` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Formalization Note 5 counterexample (`partition_mdp_literal_item2_counterexample`)** and
  **Proposition 1 (`\label{Result: Partition of MDPs}`, `mdp_state_partition`)**: BFS state-space
  partition `{S_k}_{k=0}^K`, exponential hitting bound `(1 - δ_min ^ K) ^ t` under a BFS positional
  strategy, and universal probability-`1` reachability under every positional strategy.
* **Example 1 (`slowChainMDP`, `counter_example_figure.pdf`)** and **formal refutation
  `not_appendix_claim_ivi_partition_bound`** of the Appendix A `Claim` (`main.tex:1137–1141`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_06769

open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology

section AppendixAPartitionAndCounterexample

/-- **Formalization Note 5 Counterexample (`main.tex:1128`)**: in Proposition 1 Item 2, writing the
target-reaching event `∃ t' ≤ K * t, ω t' ∈ T` instead of the non-reaching event
`∀ t' ≤ K * t, ω t' ∉ T` fails at `s ∈ T, t = 1` (`1 > 1 - δ_min ^ K = 0`). -/
theorem partition_mdp_literal_item2_counterexample :
    ∃ (P : MDP (Fin 1)) (T : Set (Fin 1)),
      T.Nonempty ∧ P.IsContracting T ∧
      ∀ (K : ℕ), 1 ≤ K → ∀ σ : P.Strategy,
        (1 - P.minTransProb ^ K) ^ 1 <
          (pathLaw (P.inducedChain σ) 0).real {ω : ℕ → Fin 1 | ∃ t' ≤ K * 1, ω t' ∈ T} := by
  let P : MDP (Fin 1) :=
    { isProb := fun _ ↦ false
      edges := fun _ ↦ {0}
      prob := fun _ ↦ PMF.pure 0
      edges_nonempty := fun _ ↦ ⟨0, rfl⟩
      edges_prob_iff := fun _ hx ↦ by simp at hx }
  have hC : P.IsContracting ({0} : Set (Fin 1)) := fun _ x ↦ by
    fin_cases x; exact reachesSet_of_mem rfl
  have hmin : P.minTransProb = 1 :=
    MDP.minTransProb_eq_one_of_forall_not_isProb fun _ ↦ rfl
  refine ⟨P, {0}, ⟨0, rfl⟩, hC, fun K _ σ ↦ ?_⟩
  have huniv : {ω : ℕ → Fin 1 | ∃ t' ≤ K * 1, ω t' ∈ ({0} : Set (Fin 1))} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ ⟨0, Nat.zero_le _, Subsingleton.elim (ω 0) 0⟩
  have hreal1 : (pathLaw (P.inducedChain σ) 0).real Set.univ = 1 := by
    simp [MeasureTheory.Measure.real]
  rw [hmin, one_pow, sub_self, pow_one, huniv, hreal1]
  exact zero_lt_one

/-- Cumulative BFS edge-distance sets `mdpBfsCumulative P T k` from `T` (`main.tex:1121–1132`). -/
@[expose] def mdpBfsCumulative {S : Type*} [Fintype S] (P : MDP S) (T : Set S) : ℕ → Finset S
  | 0 => by classical exact Finset.univ.filter (· ∈ T)
  | k + 1 => by
    classical
    let Ak := mdpBfsCumulative P T k
    exact Ak ∪ Finset.univ.filter fun s ↦ ∃ s' ∈ Ak, s' ∈ P.edges s

/-- Zero-step cumulative BFS set equals the target set `T`. -/
@[simp] theorem mem_mdpBfsCumulative_zero {S : Type*} [Fintype S] {P : MDP S} {T : Set S} {x : S} :
    x ∈ mdpBfsCumulative P T 0 ↔ x ∈ T := by
  classical
  simp [mdpBfsCumulative]

/-- Successor step of `mdpBfsCumulative`: already in step `k` or has an outgoing edge into step
`k`. -/
theorem mem_mdpBfsCumulative_succ {S : Type*} [Fintype S] {P : MDP S} {T : Set S} {k : ℕ} {x : S} :
    x ∈ mdpBfsCumulative P T (k + 1) ↔
      x ∈ mdpBfsCumulative P T k ∨ ∃ y ∈ mdpBfsCumulative P T k, y ∈ P.edges x := by
  classical
  simp [mdpBfsCumulative]

/-- Partition cells `mdpPartitionSet P T k` (`S_0 = T`, `S_{k+1} = A_{k+1} \ A_k`,
`main.tex:1126, 1174`). -/
@[expose] def mdpPartitionSet {S : Type*} [Fintype S] (P : MDP S) (T : Set S) : ℕ → Finset S
  | 0 => mdpBfsCumulative P T 0
  | k + 1 => by classical exact mdpBfsCumulative P T (k + 1) \ mdpBfsCumulative P T k

/-- **Proposition 1 (`\label{Result: Partition of MDPs}`, `main.tex:1121–1132`)**:
for any contracting MDP `P` with nonempty target set `T` (`S_0`), let `S_k := mdpPartitionSet P T k`
and `K` be the maximum index `≤ |S|` with `S_k` nonempty (or `0`). Then:
1. `{S_k : 0 ≤ k ≤ K}` partitions `S`, `S_0 = T`, and every `s ∈ S_k` (`1 ≤ k ≤ K`) has an outgoing
   edge to `S_{k - 1}` (in particular, every probabilistic `s ∈ S_k ∩ S_p` transitions with positive
   probability `(P.prob s s').toReal > 0` into `⋃_{k' < k} S_{k'}`);
2. There exists a positional strategy `σ` such that for all `t : ℕ` and `s : S`, the probability of
   not having reached `T` within `K * t` steps is at most `(1 - δ_min ^ K) ^ t`; and
3. For every starting state `s : S` and positional strategy `σ`, `pathLaw (P.inducedChain σ) s`
   eventually reaches `T` with probability `1`. -/
theorem mdp_state_partition {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : MDP S} {T : Set S} (_hNE : T.Nonempty) (hC : P.IsContracting T) :
    ∃ K ≤ Fintype.card S,
      (∀ s : S, s ∈ mdpPartitionSet P T 0 ↔ s ∈ T) ∧
      ((Finset.Iic K : Set ℕ).PairwiseDisjoint (mdpPartitionSet P T)) ∧
      (∀ s : S, ∃ k ≤ K, s ∈ mdpPartitionSet P T k) ∧
      (∀ k ∈ Finset.Icc 1 K, ∀ s ∈ mdpPartitionSet P T k,
        (∃ s' ∈ mdpPartitionSet P T (k - 1), s' ∈ P.edges s) ∧
        (P.isProb s = true →
          ∃ k' < k, ∃ s' ∈ mdpPartitionSet P T k', 0 < (P.prob s s').toReal)) ∧
      (∃ σ : P.Strategy, ∀ (t : ℕ) (s : S),
        (pathLaw (P.inducedChain σ) s).real {ω : ℕ → S | ∀ t' ≤ K * t, ω t' ∉ T} ≤
          (1 - P.minTransProb ^ K) ^ t) ∧
      (∀ (s : S) (σ : P.Strategy),
        pathLaw (P.inducedChain σ) s {ω : ℕ → S | ∃ t : ℕ, ω t ∈ T} = 1) := by
  classical
  let A := mdpBfsCumulative P T
  let Sp := mdpPartitionSet P T
  have hA_mono : ∀ k, A k ⊆ A (k + 1) := fun k x hx ↦ Finset.mem_union_left _ hx
  have hA_le : ∀ {j k}, j ≤ k → A j ⊆ A k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m _ ih => exact ih.trans (hA_mono m)
  -- Every state reaches `T` along edges of `P`, hence lies in `A (Fintype.card S)`!
  have hA_univ : A (Fintype.card S) = Finset.univ := by
    have hstab : ∃ k₀ ≤ Fintype.card S, A k₀ = A (k₀ + 1) := by
      by_contra! hgrow
      have hcard : ∀ k ≤ Fintype.card S + 1, k ≤ (A k).card := by
        intro k hk
        induction k with
        | zero => exact Nat.zero_le _
        | succ m ih =>
          have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hA_mono m,
            hgrow m (by omega)⟩)
          have := ih (by omega); omega
      have := hcard (Fintype.card S + 1) le_rfl
      have := Finset.card_le_univ (A (Fintype.card S + 1))
      omega
    rcases hstab with ⟨k₀, hk₀, hAk₀⟩
    have hAk₀_univ : A k₀ = Finset.univ := by
      refine Finset.eq_univ_of_forall fun s₀ ↦ ?_
      let σ₀ := Classical.arbitrary P.Strategy
      rcases hC σ₀ s₀ with ⟨t, htT, hpath⟩
      have hback : ∀ x, Relation.ReflTransGen (fun a b ↦ P.inducedChain σ₀ a b ≠ 0) x t →
          t ∈ A k₀ → x ∈ A k₀ := by
        intro x hxt
        induction hxt using Relation.ReflTransGen.head_induction_on with
        | refl => exact id
        | @head a b hab _ ih =>
          intro htA
          have hbA := ih htA
          have hedge : b ∈ P.edges a := by
            cases hpa : P.isProb a
            · have hb_eq : b = σ₀.choose a := by
                by_contra hne; simp [hpa, PMF.pure_apply, hne] at hab
              rw [hb_eq]; exact σ₀.choose_mem a hpa
            · exact (P.edges_prob_iff a hpa b).mpr (by simpa [hpa] using hab)
          have ha1 : a ∈ A (k₀ + 1) := Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨b, hbA, hedge⟩⟩)
          rwa [← hAk₀] at ha1
      exact hback s₀ hpath (hA_le (Nat.zero_le k₀) (by simp [A, mdpBfsCumulative, htT]))
    exact Finset.eq_univ_of_forall fun s ↦ hA_le hk₀ (hAk₀_univ ▸ Finset.mem_univ s)
  -- Decompose `A K = (Finset.Iic K).biUnion Sp` for `K = Fintype.card S` (or largest nonempty `Sp
  -- k`).
  have hbiUnion : ∀ m : ℕ, (Finset.Iic m).biUnion Sp = A m := by
    intro m
    induction m with
    | zero => simp [Sp, A, mdpPartitionSet]
    | succ m ih =>
      have hIic : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
        ext j; simp [Nat.le_succ_iff, or_comm]
      rw [hIic, Finset.biUnion_insert, ih]
      ext x
      simp only [Finset.mem_union, Sp, mdpPartitionSet, Finset.mem_sdiff]
      have hsub := hA_mono m (x := x)
      tauto
  let K := ((Finset.Iic (Fintype.card S)).filter fun k ↦ (Sp k).Nonempty).sup id
  have hK_le : K ≤ Fintype.card S := Finset.sup_le fun k hk ↦
    Finset.mem_Iic.mp (Finset.mem_filter.mp hk).1
  have hSp_empty_gt : ∀ j, K < j → j ≤ Fintype.card S → Sp j = ∅ := by
    intro j hjK hjN
    by_contra hne_j
    have hmem : j ∈ (Finset.Iic (Fintype.card S)).filter fun k ↦ (Sp k).Nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hjN, Finset.nonempty_iff_ne_empty.mpr hne_j⟩
    have : j ≤ K := Finset.le_sup (f := id) hmem
    omega
  have hAK_univ : (Finset.Iic K).biUnion Sp = Finset.univ := by
    rw [← hA_univ, ← hbiUnion (Fintype.card S)]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Iic]
    refine ⟨fun ⟨j, hjK, hxj⟩ ↦ ⟨j, hjK.trans hK_le, hxj⟩, fun ⟨j, hjN, hxj⟩ ↦ ?_⟩
    by_cases hjK : j ≤ K
    · exact ⟨j, hjK, hxj⟩
    · rw [hSp_empty_gt j (by omega) hjN] at hxj
      simp at hxj
  have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (Sp i) (Sp j) := by
    intro i j hlt
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hxi_A : x ∈ A i := by
      cases i with
      | zero => exact hxi
      | succ i' => exact (Finset.mem_sdiff.mp hxi).1
    have hj_pos : j = (j - 1) + 1 := by omega
    rw [hj_pos] at hxj
    exact (Finset.mem_sdiff.mp hxj).2 (hA_le (by omega : i ≤ j - 1) hxi_A)
  have hdisj : (Finset.Iic K : Set ℕ).PairwiseDisjoint Sp := by
    intro i _ j _ hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt_disj hlt
    · exact absurd rfl hij
    · exact (hlt_disj hgt).symm
  have hpred : ∀ k ≥ 1, ∀ s ∈ Sp k, ∃ s' ∈ Sp (k - 1), s' ∈ P.edges s := by
    intro k hk s hs
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq] at hs
    rcases Finset.mem_sdiff.mp hs with ⟨hs_succ, hs_not⟩
    rcases Finset.mem_union.mp hs_succ with h_in | h_filt
    · exact absurd h_in hs_not
    · rcases (Finset.mem_filter.mp h_filt).2 with ⟨s', hs'_A, hs'_edge⟩
      refine ⟨s', ?_, hs'_edge⟩
      cases hk1 : k - 1 with
      | zero => simpa [Sp, mdpPartitionSet, hk1] using hs'_A
      | succ m =>
        rw [hk1] at hs'_A hs_not
        refine Finset.mem_sdiff.mpr ⟨hs'_A, fun hs'_m ↦ hs_not ?_⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨s', hs'_m,
          hs'_edge⟩⟩)
  -- Construct BFS strategy `σ_bfs` stepping from `Sp k` into `Sp (k - 1)`!
  have hne_l : ∀ s : S, ((Finset.Iic K).filter fun k ↦ s ∈ Sp k).Nonempty := fun s ↦ by
    rcases Finset.mem_biUnion.mp (hAK_univ ▸ Finset.mem_univ s) with ⟨k, hk, hsk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hsk⟩⟩
  let layerOf : S → ℕ := fun s ↦ ((Finset.Iic K).filter fun k ↦ s ∈ Sp k).min' (hne_l s)
  have hlayer_mem : ∀ s : S, layerOf s ≤ K ∧ s ∈ Sp (layerOf s) := fun s ↦ by
    have hm := Finset.min'_mem ((Finset.Iic K).filter fun k ↦ s ∈ Sp k) (hne_l s)
    exact ⟨Finset.mem_Iic.mp (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  let σ_bfs : P.Strategy :=
    { choose := fun s ↦
        if h : 1 ≤ layerOf s ∧ P.isProb s = false then
          (hpred (layerOf s) h.1 s (hlayer_mem s).2).choose
        else if P.isProb s = true then s
        else (P.edges_nonempty s).some
      choose_mem := fun s hs ↦ by
        by_cases hl1 : 1 ≤ layerOf s
        · simp [hl1, hs, (hpred (layerOf s) hl1 s (hlayer_mem s).2).choose_spec.2]
        · simp [hl1, hs, (P.edges_nonempty s).some_mem]
      choose_prob := fun s hs ↦ by simp [hs] }
  -- Every state in `Sp j` (`j ≤ K`) reaches `T` in `≤ j` steps under `P.inducedChain σ_bfs`!
  have hreach_bfs : ∀ j ≤ K, ∀ s ∈ Sp j,
      ReachInSteps (P.inducedChain σ_bfs) (ellZero (P.inducedChain σ_bfs) T) j s := by
    intro j
    induction j with
    | zero =>
      intro _ s hs0
      rw [ellZero_eq_of_allReachSet (hC σ_bfs)]
      exact (Finset.mem_filter.mp hs0).2
    | succ m ih =>
      intro hmK s hsm
      have hlay_eq : layerOf s = m + 1 := by
        obtain ⟨hlK, hmem_l⟩ := hlayer_mem s
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_Iic.mpr hlK) (Finset.mem_Iic.mpr hmK) hne)
          hmem_l hsm
      cases hps : P.isProb s
      · have hch_mem : σ_bfs.choose s ∈ Sp m := by
          have hl1 : 1 ≤ layerOf s := by omega
          have hspec := (hpred (layerOf s) hl1 s (hlayer_mem s).2).choose_spec.1
          simp only [σ_bfs, hl1, hps, and_self, dite_true]
          simpa [hlay_eq] using hspec
        refine Or.inr ⟨σ_bfs.choose s, ?_, ih (by omega) _ hch_mem⟩
        simp [hps]
      · obtain ⟨s', hs'_Sp, hs'_edge⟩ := hpred (m + 1) (by omega) s hsm
        refine Or.inr ⟨s', ?_, ih (by omega) s' hs'_Sp⟩
        simpa [hps] using (P.edges_prob_iff s hps s').mp hs'_edge
  have hnum_bfs : numLevels (P.inducedChain σ_bfs) T ≤ K := by
    refine Finset.sup_le fun s _ ↦ ?_
    obtain ⟨hlK, hmem_l⟩ := hlayer_mem s
    have hle_l : levelIndex (P.inducedChain σ_bfs) T s ≤ layerOf s :=
      levelIndex_le_of_reachInSteps (P.inducedChain σ_bfs) T
        (hreach_bfs (layerOf s) hlK s hmem_l)
    exact hle_l.trans hlK
  refine ⟨K, hK_le, fun s ↦ by simp [mdpPartitionSet, mdpBfsCumulative], hdisj,
    fun s ↦ ⟨layerOf s, (hlayer_mem s).1, (hlayer_mem s).2⟩,
    ?_, ⟨σ_bfs, fun t s ↦ ?_⟩, fun s σ ↦ pathLaw_eventually_mem_eq_one (hC σ) s⟩
  · intro k hk s hs
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨s', hs'_Sp, hs'_edge⟩ := hpred k hk1 s hs
    refine ⟨⟨s', hs'_Sp, hs'_edge⟩, fun hps ↦ ⟨k - 1, by omega, s', hs'_Sp, ?_⟩⟩
    exact ENNReal.toReal_pos ((P.edges_prob_iff s hps s').mp hs'_edge) ((P.prob s).apply_ne_top s')
  · rw [pathLaw_real_avoid_eq_survivalSet]
    have hmin_le := P.minTransProb_le_minPosProb_inducedChain σ_bfs
    have hsurv_K : ∀ x, survivalSet (P.inducedChain σ_bfs) T K x ≤ 1 - P.minTransProb ^ K := by
      intro x
      have hx_le : levelIndex (P.inducedChain σ_bfs) T x ≤ K :=
        (levelIndex_le_numLevels _ _ x).trans hnum_bfs
      have h1 := (survivalSet_antitone (P.inducedChain σ_bfs) T x hx_le).trans
        (survivalSet_le_one_sub_pow_levelIndex (hC σ_bfs) (s := x) rfl)
      have hp1 : P.minTransProb ^ K ≤ P.minTransProb ^ levelIndex (P.inducedChain σ_bfs) T x :=
        pow_le_pow_of_le_one P.minTransProb_pos.le P.minTransProb_le_one hx_le
      have hp2 : P.minTransProb ^ levelIndex (P.inducedChain σ_bfs) T x ≤
          (minPosProb (P.inducedChain σ_bfs)) ^ levelIndex (P.inducedChain σ_bfs) T x :=
        pow_le_pow_left₀ P.minTransProb_pos.le hmin_le _
      linarith
    induction t generalizing s with
    | zero => simpa using survivalSet_le_one (P.inducedChain σ_bfs) T 0 s
    | succ t ih =>
      rw [Nat.mul_succ]
      calc survivalSet (P.inducedChain σ_bfs) T (K * t + K) s
          ≤ (1 - P.minTransProb ^ K) * survivalSet (P.inducedChain σ_bfs) T (K * t) s :=
            survivalSet_add_le hsurv_K (K * t) s
        _ ≤ (1 - P.minTransProb ^ K) * (1 - P.minTransProb ^ K) ^ t :=
            mul_le_mul_of_nonneg_left (ih s)
              (sub_nonneg.mpr (pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one))
        _ = (1 - P.minTransProb ^ K) ^ (t + 1) := (pow_succ' _ _).symm

/-- State space of **Example 1 (`Figure 1`, `counter_example_figure.pdf`, `main.tex:1152–1176`)**,
parameterized by chain length `N + 2` (`2 * (N + 2) + 3` states). -/
inductive SlowState (n : ℕ) where
  | target : SlowState n
  | sink : SlowState n
  | shortcut : SlowState n
  | dec : Fin (n + 2) → SlowState n
  | prob : Fin (n + 2) → SlowState n
  deriving DecidableEq

instance (n : ℕ) : Fintype (SlowState n) :=
  Fintype.ofEquiv (Bool ⊕ Unit ⊕ Fin (n + 2) ⊕ Fin (n + 2))
    { toFun := fun x ↦ match x with
        | .inl true => .target
        | .inl false => .sink
        | .inr (.inl ()) => .shortcut
        | .inr (.inr (.inl i)) => .dec i
        | .inr (.inr (.inr i)) => .prob i
      invFun := fun s ↦ match s with
        | .target => .inl true
        | .sink => .inl false
        | .shortcut => .inr (.inl ())
        | .dec i => .inr (.inr (.inl i))
        | .prob i => .inr (.inr (.inr i))
      left_inv := fun x ↦ by rcases x with (_ | _) | ⟨⟩ | i | i <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Uniform two-point distribution assigning probability `1 / 2` to each of `a ≠ b`. -/
@[expose] def pairPMF {α : Type*} [DecidableEq α] (a b : α) (hne : a ≠ b) : PMF α :=
  ⟨fun x ↦ if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0, by
    have h1 := (hasSum_ite_eq a (1 / 2 : ℝ≥0∞)).add (hasSum_ite_eq b (1 / 2 : ℝ≥0∞))
    rw [ENNReal.add_halves] at h1
    refine h1.congr_fun fun x ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hne]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]⟩

/-- Evaluation of `pairPMF` at any state `x`. -/
@[simp] theorem pairPMF_apply {α : Type*} [DecidableEq α] (a b : α) (hne : a ≠ b) (x : α) :
    pairPMF a b hne x = if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0 :=
  rfl

/-- **Example 1 (`slowChainMDP n`, `main.tex:1152–1176`, `counter_example_figure.pdf`)**:
alternating chain of `n + 2` decision states `dec i` and `n + 2` probabilistic states `prob i`
together with `target`, `sink`, and `shortcut`. -/
@[expose] def slowChainMDP (n : ℕ) : MDP (SlowState n) where
  isProb s := match s with
    | .shortcut => true
    | .prob _ => true
    | _ => false
  edges s := match s with
    | .target => {.target}
    | .sink => {.sink}
    | .shortcut => {.target, .sink}
    | .dec i => {.shortcut, .prob i}
    | .prob i =>
      if h : i.1 ≤ n then {.dec ⟨i.1 + 1, by omega⟩, .dec 0}
      else {.target, .dec 0}
  prob s := match s with
    | .shortcut => pairPMF .target .sink (by nofun)
    | .prob i =>
      if h : i.1 ≤ n then
        pairPMF (.dec ⟨i.1 + 1, by omega⟩) (.dec 0) (by
          intro heq; injection heq with h'; have := congrArg Fin.val h'; dsimp at this; omega)
      else
        pairPMF .target (.dec 0) (by nofun)
    | s => PMF.pure s
  edges_nonempty s := by
    cases s with
    | prob i => by_cases h : i.1 ≤ n <;> simp [h]
    | _ => simp
  edges_prob_iff s hs y := by
    cases s with
    | target => simp at hs
    | sink => simp at hs
    | dec _ => simp at hs
    | shortcut => simp; tauto
    | prob i =>
      by_cases h : i.1 ≤ n <;> (simp [h]; tauto)

/-- Reachability objective on `slowChainMDP n` (`target` has weight `1`, `sink` has weight `0`). -/
@[expose] def slowChainObj (n : ℕ) : ReachObj (slowChainMDP n) where
  target := {.target, .sink}
  target_nonempty := ⟨.target, Or.inl rfl⟩
  target_absorbing s hs := by
    rcases hs with rfl | rfl <;> rfl
  weight s := if s = .target then 1 else 0
  weight_nonneg s _ := by split_ifs <;> norm_num

/-- **Refutation of the Appendix A `Claim` (`\label{Figure: slow}`, `main.tex:1137–1180`)**:
Every `slowChainMDP n` is contracting, has `minTransProb = 1 / 2`, and has BFS partition depth at
most `K = 3` (4 partition sets `S_0, S_1, S_2, S_3`, independent of `n`), yet for ALL `t ≤ 2 * n +
3`
iterations of Interval Value Iteration, the lower Reachability iterate at `dec 0` remains `≤ 1 / 2`
while `valReach (dec 0) = 1` (error `≥ 1 / 2 > 1 / 4`). Consequently, NO iteration bound depending
solely on `(K, δ_min, ε)` (in particular `K * ⌈ε / |log(1 - δ_min ^ K)|⌉`) can guarantee
`ε`-convergence of IVI on contracting MDPs! -/
theorem not_appendix_claim_ivi_partition_bound :
    ¬ (∀ (B : ℕ) (n : ℕ),
        let P := slowChainMDP n
        let obj := slowChainObj n
        let l_B := (reachBellmanMDP P obj.target obj.weight)^[B] (initialLowerReach obj)
        let u_B := (reachBellmanMDP P obj.target obj.weight)^[B] (initialUpperReach obj)
        P.IsContracting obj.target ∧ P.minTransProb = 1 / 2 ∧
          mdpBfsCumulative P obj.target 3 = Finset.univ →
          ‖u_B - l_B‖ ≤ 1 / 4) ∧
      ∀ (n : ℕ),
        let P := slowChainMDP n
        let obj := slowChainObj n
        P.IsContracting obj.target ∧ P.minTransProb = 1 / 2 ∧
          mdpBfsCumulative P obj.target 3 = Finset.univ ∧
          valReach P obj (.dec ⟨0, by omega⟩) = 1 ∧
          ∀ t ≤ 2 * n + 3,
            1 / 2 ≤ valReach P obj (.dec ⟨0, by omega⟩) -
              (reachBellmanMDP P obj.target obj.weight)^[t] (initialLowerReach obj)
                (.dec ⟨0, by omega⟩) := by
  have hmain : ∀ (n : ℕ),
      let P := slowChainMDP n
      let obj := slowChainObj n
      P.IsContracting obj.target ∧ P.minTransProb = 1 / 2 ∧
        mdpBfsCumulative P obj.target 3 = Finset.univ ∧
        valReach P obj (.dec ⟨0, by omega⟩) = 1 ∧
        ∀ t ≤ 2 * n + 3,
          1 / 2 ≤ valReach P obj (.dec ⟨0, by omega⟩) -
            (reachBellmanMDP P obj.target obj.weight)^[t] (initialLowerReach obj)
              (.dec ⟨0, by omega⟩) := by
    intro n
    set P := slowChainMDP n
    set obj := slowChainObj n
    -- 1. `P.IsContracting obj.target`:
    have hC : P.IsContracting obj.target := by
      intro σ
      -- First show `dec 0` reaches `obj.target`: either some `j` has `σ(dec j) = shortcut`, or all
      -- `j` have `σ(dec j) = prob j`!
      have hdec_step : ∀ i : Fin (n + 2),
          σ.choose (.dec i) = .shortcut ∨ σ.choose (.dec i) = .prob i := fun i ↦
        σ.choose_mem (.dec i) rfl
      have hchain_reach : ∀ k : ℕ, (hk : k < n + 2) →
          (∀ j : Fin (n + 2), j.1 ≥ k → σ.choose (.dec j) = .prob j) →
          ReachesSet (P.inducedChain σ) obj.target (.dec ⟨k, hk⟩) := by
        intro k hk hall
        induction hrem : (n + 1 - k) generalizing k with
        | zero =>
          have hk_top : k = n + 1 := by omega
          subst hk_top
          have hch := hall ⟨n + 1, hk⟩ le_rfl
          have hlt : ¬ (n + 1 ≤ n) := by omega
          refine reachesSet_of_step (s' := .prob ⟨n + 1, hk⟩)
            (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [hch]) ?_
          exact reachesSet_of_step (s' := .target)
            (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP, hlt])
            (reachesSet_of_mem (Or.inl rfl))
        | succ m ih =>
          have hk_le : k ≤ n := by omega
          have hk_lt : k + 1 < n + 2 := by omega
          have hch := hall ⟨k, hk⟩ le_rfl
          refine reachesSet_of_step (s' := .prob ⟨k, hk⟩)
            (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [hch]) ?_
          refine reachesSet_of_step (s' := .dec ⟨k + 1, hk_lt⟩)
            (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP, hk_le]) ?_
          exact ih (k + 1) hk_lt (fun j hj ↦ hall j (by omega)) (by omega)
      have hdec0 : ReachesSet (P.inducedChain σ) obj.target (.dec 0) := by
        classical
        by_cases hex : ∃ j : Fin (n + 2), σ.choose (.dec j) = .shortcut
        · -- Pick smallest `j₀` with `σ(dec j₀) = shortcut`!
          let S_sc := Finset.univ.filter fun j : Fin (n + 2) ↦ σ.choose (.dec j) = .shortcut
          have hne : S_sc.Nonempty := hex.elim fun j hj ↦ ⟨j, by simp [S_sc, hj]⟩
          let j₀ := S_sc.min' hne
          have hj₀_sc : σ.choose (.dec j₀) = .shortcut :=
            (Finset.mem_filter.mp (Finset.min'_mem S_sc hne)).2
          have hj₀_min : ∀ i : Fin (n + 2), i.1 < j₀.1 → σ.choose (.dec i) = .prob i := by
            intro i hi
            rcases hdec_step i with hsc | hpr
            · have : j₀ ≤ i := Finset.min'_le S_sc i (by simp [S_sc, hsc])
              omega
            · exact hpr
          suffices ∀ m ≤ j₀.1, ReachesSet (P.inducedChain σ) obj.target
              (.dec ⟨j₀.1 - m, by omega⟩) by
            have h0 : (⟨j₀.1 - j₀.1, by omega⟩ : Fin (n + 2)) = 0 := by ext; simp
            simpa [h0] using this j₀.1 le_rfl
          intro m
          induction m with
          | zero =>
            intro _
            have heq : (⟨j₀.1 - 0, by omega⟩ : Fin (n + 2)) = j₀ := by ext; simp
            rw [heq]
            refine reachesSet_of_step (s' := SlowState.shortcut)
              (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [hj₀_sc]) ?_
            exact reachesSet_of_step (s' := SlowState.target)
              (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP])
              (reachesSet_of_mem (Or.inl rfl))
          | succ m ihm =>
            intro hm_le
            set idx : Fin (n + 2) := ⟨j₀.1 - (m + 1), by omega⟩
            have hle_n : idx.1 ≤ n := by dsimp [idx]; omega
            have hlt : idx.1 + 1 < n + 2 := by dsimp [idx]; omega
            have hpr := hj₀_min idx (by dsimp [idx]; omega)
            refine reachesSet_of_step (s' := .prob idx)
              (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [hpr]) ?_
            have hnext : (⟨idx.1 + 1, hlt⟩ : Fin (n + 2)) = ⟨j₀.1 - m, by omega⟩ := by
              ext; dsimp [idx]; omega
            refine reachesSet_of_step (s' := .dec ⟨idx.1 + 1, hlt⟩)
              (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP, hle_n]) ?_
            rw [hnext]
            exact ihm (by omega)
        · push Not at hex
          exact hchain_reach 0 (by omega) fun j _ ↦
            (hdec_step j).resolve_left (hex j)
      intro x
      cases x with
      | target => exact reachesSet_of_mem (Or.inl rfl)
      | sink => exact reachesSet_of_mem (Or.inr rfl)
      | shortcut =>
        exact reachesSet_of_step (s' := .target)
          (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP])
          (reachesSet_of_mem (Or.inl rfl))
      | prob i =>
        by_cases hlt : i.1 ≤ n
        · exact reachesSet_of_step (s' := .dec 0)
            (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP, hlt]) hdec0
        · exact reachesSet_of_step (s' := .target)
            (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP, hlt])
            (reachesSet_of_mem (Or.inl rfl))
      | dec i =>
        rcases hdec_step i with hsc | hpr
        · refine reachesSet_of_step (s' := .shortcut)
            (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [hsc]) ?_
          exact reachesSet_of_step (s' := .target)
            (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP])
            (reachesSet_of_mem (Or.inl rfl))
        · refine reachesSet_of_step (s' := .prob i)
            (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [hpr]) ?_
          by_cases hlt : i.1 ≤ n
          · exact reachesSet_of_step (s' := .dec 0)
              (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP, hlt]) hdec0
          · exact reachesSet_of_step (s' := .target)
              (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, slowChainMDP, hlt])
              (reachesSet_of_mem (Or.inl rfl))
    -- 2. `P.minTransProb = 1 / 2`:
    have hmin : P.minTransProb = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · have hle := P.minTransProb_le_prob (s := .shortcut) (s' := .target) rfl
          (by simp [P, slowChainMDP])
        simpa [P, slowChainMDP] using hle
      · refine MDP.le_minTransProb (by norm_num) fun a b hpa hnz ↦ ?_
        cases a with
        | target => simp [P, slowChainMDP] at hpa
        | sink => simp [P, slowChainMDP] at hpa
        | dec _ => simp [P, slowChainMDP] at hpa
        | shortcut =>
          simp only [P, slowChainMDP, pairPMF_apply] at hnz ⊢
          split_ifs at hnz with hmem
          · rw [ite_eq_left hmem]; norm_num
          · exact absurd rfl hnz
        | prob i =>
          by_cases hlt : i.1 ≤ n
          · simp only [P, slowChainMDP, hlt, ↓reduceDIte, pairPMF_apply] at hnz ⊢
            split_ifs at hnz with hmem
            · rw [ite_eq_left hmem]; norm_num
            · exact absurd rfl hnz
          · simp only [P, slowChainMDP, hlt, ↓reduceDIte, pairPMF_apply] at hnz ⊢
            split_ifs at hnz with hmem
            · rw [ite_eq_left hmem]; norm_num
            · exact absurd rfl hnz
    -- 3. `mdpBfsCumulative P obj.target 3 = Finset.univ` (`K ≤ 3`!):
    have hbfs3 : mdpBfsCumulative P obj.target 3 = Finset.univ := by
      have htarget_0 : SlowState.target ∈ mdpBfsCumulative P obj.target 0 := by
        simp [obj, slowChainObj]
      have hsink_0 : SlowState.sink ∈ mdpBfsCumulative P obj.target 0 := by
        simp [obj, slowChainObj]
      have hsc_1 : SlowState.shortcut ∈ mdpBfsCumulative P obj.target 1 :=
        mem_mdpBfsCumulative_succ.mpr (Or.inr ⟨.target, htarget_0, by simp [P, slowChainMDP]⟩)
      have hdec_2 : ∀ i : Fin (n + 2), SlowState.dec i ∈ mdpBfsCumulative P obj.target 2 :=
        fun i ↦ mem_mdpBfsCumulative_succ.mpr
          (Or.inr ⟨.shortcut, hsc_1, by simp [P, slowChainMDP]⟩)
      refine Finset.eq_univ_of_forall fun x ↦ ?_
      cases x with
      | target =>
        exact mem_mdpBfsCumulative_succ.mpr (Or.inl (mem_mdpBfsCumulative_succ.mpr
          (Or.inl (mem_mdpBfsCumulative_succ.mpr (Or.inl htarget_0)))))
      | sink =>
        exact mem_mdpBfsCumulative_succ.mpr (Or.inl (mem_mdpBfsCumulative_succ.mpr
          (Or.inl (mem_mdpBfsCumulative_succ.mpr (Or.inl hsink_0)))))
      | shortcut =>
        exact mem_mdpBfsCumulative_succ.mpr (Or.inl (mem_mdpBfsCumulative_succ.mpr (Or.inl hsc_1)))
      | dec i =>
        exact mem_mdpBfsCumulative_succ.mpr (Or.inl (hdec_2 i))
      | prob i =>
        refine mem_mdpBfsCumulative_succ.mpr (Or.inr ⟨.dec 0, hdec_2 0, ?_⟩)
        by_cases hlt : i.1 ≤ n <;> simp [P, slowChainMDP, hlt]
    -- 4. `valReach P obj (.dec 0) = 1` via exact Bellman fixed point `vStar`:
    let vStar : SlowState n → ℝ := fun x ↦ match x with
      | .target => 1
      | .sink => 0
      | .shortcut => 1 / 2
      | .dec _ => 1
      | .prob _ => 1
    have hvStar_fix : reachBellmanMDP P obj.target obj.weight vStar = vStar := by
      ext x
      cases x with
      | target => simp [obj, slowChainObj, vStar]
      | sink => simp [obj, slowChainObj, vStar]
      | shortcut =>
        have hnotT : SlowState.shortcut ∉ obj.target := by simp [obj, slowChainObj]
        rw [reachBellmanMDP_of_notMem_isProb P obj.weight vStar hnotT rfl]
        simp only [P, slowChainMDP, vStar]
        have hne_ts : (SlowState.target : SlowState n) ≠ .sink := by nofun
        have hsum : (∑ s' : SlowState n,
            (pairPMF SlowState.target SlowState.sink hne_ts s').toReal * vStar s') =
            (pairPMF SlowState.target SlowState.sink hne_ts SlowState.target).toReal * 1 +
              (pairPMF SlowState.target SlowState.sink hne_ts SlowState.sink).toReal * 0 := by
          rw [← Finset.sum_subset (s₁ := {.target, .sink}) (Finset.subset_univ _)]
          · simp [Finset.sum_pair hne_ts, vStar]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            simp [hz.1, hz.2]
        rw [hsum]
        simp [hne_ts]
      | dec i =>
        have hnotT : SlowState.dec i ∉ obj.target := by simp [obj, slowChainObj]
        have hmax : P.maxEdge vStar (.dec i) = 1 := by
          refine le_antisymm ?_ ?_
          · obtain ⟨s', hs', heq⟩ := P.exists_mem_edges_eq_maxEdge vStar (.dec i)
            rw [← heq]
            rcases (by simpa [P, slowChainMDP] using hs' : s' = .shortcut ∨ s' = .prob i) with
              rfl | rfl <;> norm_num [vStar]
          · simpa [vStar] using P.le_maxEdge vStar (s := .dec i) (s' := .prob i)
              (by simp [P, slowChainMDP])
        rw [reachBellmanMDP_of_notMem_not_isProb P obj.weight vStar hnotT rfl, hmax]
      | prob i =>
        have hnotT : SlowState.prob i ∉ obj.target := by simp [obj, slowChainObj]
        rw [reachBellmanMDP_of_notMem_isProb P obj.weight vStar hnotT rfl]
        by_cases hlt : i.1 ≤ n
        · let a : SlowState n := .dec ⟨i.1 + 1, by omega⟩
          let b : SlowState n := .dec 0
          have hab : a ≠ b := by
            dsimp [a, b]; intro h; injection h with h'; have := congrArg Fin.val h'
            dsimp at this; omega
          have hsum : (∑ s' : SlowState n, (P.prob (.prob i) s').toReal * vStar s') =
              (pairPMF a b hab a).toReal * 1 + (pairPMF a b hab b).toReal * 1 := by
            rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
            · simp [Finset.sum_pair hab, P, slowChainMDP, hlt, a, b, vStar]
            · intro z _ hz
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              simp [P, slowChainMDP, hlt, a, b, hz.1, hz.2]
          rw [hsum]
          simp [vStar]; norm_num
        · let a : SlowState n := .target
          let b : SlowState n := .dec 0
          have hab : a ≠ b := by dsimp [a, b]; nofun
          have hsum : (∑ s' : SlowState n, (P.prob (.prob i) s').toReal * vStar s') =
              (pairPMF a b hab a).toReal * 1 + (pairPMF a b hab b).toReal * 1 := by
            rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
            · simp [Finset.sum_pair hab, P, slowChainMDP, hlt, a, b, vStar]
            · intro z _ hz
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              simp [P, slowChainMDP, hlt, a, b, hz.1, hz.2]
          rw [hsum]
          simp [vStar]; norm_num
    have hval_eq : valReach P obj = vStar :=
      ((valReach_isFixedPt_and_optimalStrategy hC).2.1 vStar hvStar_fix).symm
    -- 5. Wave-propagation bound `l_t (.dec 0) ≤ 1 / 2` for all `t ≤ 2 * n + 3`!
    let lt := fun t ↦ (reachBellmanMDP P obj.target obj.weight)^[t] (initialLowerReach obj)
    have hwave : ∀ t ≤ 2 * n + 3,
        lt t .shortcut ≤ 1 / 2 ∧
        (∀ i : Fin (n + 2), t ≤ 2 * (n + 1 - i.1) + 1 → lt t (.dec i) ≤ 1 / 2) ∧
        (∀ i : Fin (n + 2), t ≤ 2 * (n + 1 - i.1) → lt t (.prob i) ≤ 1 / 2) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨by simp [lt, obj, slowChainObj],
          fun i _ ↦ by simp [lt, obj, slowChainObj],
          fun i _ ↦ by simp [lt, obj, slowChainObj]⟩
      | succ t ih =>
        intro ht_le
        obtain ⟨hsc_t, hdec_t, hprob_t⟩ := ih (by omega)
        have hlt_T : lt t .target ≤ 1 ∧ lt t .sink ≤ 0 := by
          cases t with
          | zero => simp [lt, obj, slowChainObj]
          | succ m =>
            simp [lt, Function.iterate_succ_apply', obj, slowChainObj]
        refine ⟨?_, ?_, ?_⟩
        · have hnotT : SlowState.shortcut ∉ obj.target := by simp [obj, slowChainObj]
          simp only [lt, Function.iterate_succ_apply',
            reachBellmanMDP_of_notMem_isProb P obj.weight _ hnotT rfl]
          have hne_ts : (SlowState.target : SlowState n) ≠ .sink := by nofun
          have hsum : (∑ s' : SlowState n, (P.prob .shortcut s').toReal * lt t s') =
              (1 / 2 : ℝ) * lt t .target + (1 / 2 : ℝ) * lt t .sink := by
            rw [← Finset.sum_subset (s₁ := {.target, .sink}) (Finset.subset_univ _)]
            · simp [Finset.sum_pair hne_ts, P, slowChainMDP]
            · intro z _ hz
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              simp [P, slowChainMDP, hz.1, hz.2]
          rw [hsum]
          linarith [hlt_T.1, hlt_T.2]
        · intro i hi
          have hnotT : SlowState.dec i ∉ obj.target := by simp [obj, slowChainObj]
          simp only [lt, Function.iterate_succ_apply',
            reachBellmanMDP_of_notMem_not_isProb P obj.weight _ hnotT rfl]
          obtain ⟨s', hs', heq⟩ := P.exists_mem_edges_eq_maxEdge (lt t) (.dec i)
          rw [← heq]
          rcases (by simpa [P, slowChainMDP] using hs' : s' = .shortcut ∨ s' = .prob i) with
            rfl | rfl
          · exact hsc_t
          · exact hprob_t i (by omega)
        · intro i hi
          have hlt_i : i.1 ≤ n := by omega
          have hnotT : SlowState.prob i ∉ obj.target := by simp [obj, slowChainObj]
          simp only [lt, Function.iterate_succ_apply',
            reachBellmanMDP_of_notMem_isProb P obj.weight _ hnotT rfl]
          let a : SlowState n := .dec ⟨i.1 + 1, by omega⟩
          let b : SlowState n := .dec 0
          have hab : a ≠ b := by
            dsimp [a, b]; intro h; injection h with h'; have := congrArg Fin.val h'
            dsimp at this; omega
          have hsum : (∑ s' : SlowState n, (P.prob (.prob i) s').toReal * lt t s') =
              (1 / 2 : ℝ) * lt t a + (1 / 2 : ℝ) * lt t b := by
            rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
            · simp [Finset.sum_pair hab, P, slowChainMDP, hlt_i, a, b]
            · intro z _ hz
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              simp [P, slowChainMDP, hlt_i, a, b, hz.1, hz.2]
          rw [hsum]
          have ha_le : lt t a ≤ 1 / 2 := hdec_t ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
          have hb_le : lt t b ≤ 1 / 2 := hdec_t 0 (by dsimp; omega)
          linarith
    have hv1 : valReach P obj (.dec ⟨0, by omega⟩) = 1 := by simp [hval_eq, vStar]
    refine ⟨hC, hmin, hbfs3, hv1, fun t ht ↦ ?_⟩
    have hl_le := (hwave t ht).2.1 ⟨0, by omega⟩ (by dsimp; omega)
    rw [hv1]
    linarith
  refine ⟨fun hall ↦ ?_, hmain⟩
  -- Instantiate `B` at the explicit claim bound `3 * Nat.ceil ((1 / 4) / |Real.log (1 - (1 / 2) ^
  -- 3)|)`,
  -- and pick `n := B` so `B ≤ 2 * B + 3`!
  let B₀ : ℕ := 3 * Nat.ceil ((1 / 4 : ℝ) / |Real.log (1 - (1 / 2 : ℝ) ^ 3)|)
  obtain ⟨hC, hmin, hbfs, _, hslow⟩ := hmain B₀
  have hclaim := hall B₀ B₀ ⟨hC, hmin, hbfs⟩
  have hfix := (valReach_isFixedPt_and_optimalStrategy hC).1
  have hall_m : ∀ k x, valReach (slowChainMDP B₀) (slowChainObj B₀) x ≤
      (reachBellmanMDP (slowChainMDP B₀) (slowChainObj B₀).target
        (slowChainObj B₀).weight)^[k] (initialUpperReach (slowChainObj B₀)) x := by
    intro k
    induction k with
    | zero => exact fun x ↦ (initialReach_brackets_val hC x).2
    | succ k ihk =>
      intro x
      rw [← hfix, Function.iterate_succ_apply']
      exact reachBellmanMDP_mono ihk x
  have hu_ge_val := hall_m B₀ (.dec ⟨0, by omega⟩)
  have hpt := (le_abs_self _).trans ((norm_le_pi_norm _ (.dec ⟨0, by omega⟩)).trans hclaim)
  simp only [Pi.sub_apply] at hpt
  have hsl := hslow B₀ (by omega)
  linarith

end AppendixAPartitionAndCounterexample

end Papers.arxiv_2505_06769
