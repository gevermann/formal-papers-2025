module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Nafar, Michael Römer, Lin Xie, "A
   Clustering-Based Variable Ordering Framework for Relaxed Decision Diagrams for Maximum
   Weighted Independent Set Problem", arXiv:2512.15198 (v1), https://arxiv.org/abs/2512.15198v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15198.DecisionDiagram

/-!
# Decision Diagrams for the Maximum Weighted Independent Set Problem

Formalizes the Maximum Weighted Independent Set Problem (MWISP), its dynamic programming (DP)
formulation, `SortObj` layer relaxation and restriction, state equivalence, and layer-width bounds
from Sections 2.1, 3.3, and 4 of Nafar, Römer, and Xie (`arXiv:2512.15198v1`):

- MWISP weight `mwispWeight`, canonical optimal value `SimpleGraph.maxIndepSetWeight`, MISP
  specialization `maxIndepSetWeight_const_one`, and ordered binary encoding (`selectionOfOrder`,
  `mwispFeasibleSet`, `mwispObjectiveFn`, `mwisp_probOptVal_eq_toDual_maxIndepSetWeight`,
  `misp_probOptVal_eq_toDual_indepNum`).
- DP formulation `mwispDP` over `σ : Fin n ≃ V`, exact MDD correspondence (`mwispDP_feasibleSet_eq`,
  `mwispDP_objectiveFn_eq`, `mwispDP_exactMDD_isExact`, `mwispDP_exactMDD_shortestValue_eq`,
  `mispDP_exactMDD_shortestValue_eq`), and union merge soundness (`mwisp_union_merge_valid`).
- `SortObj` relaxation (`sortObjRelax`, `sortObjTarget`, `sortObjRelaxVal`,
  `mwispSortObjRelaxedLayers`, `mwispSortObjRelaxedMDD`, `mwispPartialObjRelaxedMDD`,
  `sortObjRelax_kept_score_ge`, `sortObjRelax_merged_mem_and_subset`) and restriction
  (`sortObjRestrict`, `mwispSortObjRestrictedMDD`, `nonIncreasingWeightOrder`,
  `mwispRestrictedWeightSortedMDD`, `sortObjRestrict_kept_score_ge`), with width bounds and
  dual/primal bounds (`mwispSortObjRelaxedMDD_shortestValue_le`,
  `mwispSortObjRelaxedMDD_path_reward_ge`, `mwispPartialObjRelaxedMDD_shortestValue_le`,
  `mwispSortObjRestrictedMDD_dual_bound`, `mwispRestrictedWeightSortedMDD_dual_bound`).
- Reduced MWISP diagrams and Lemma 1: `mwisp_state_equiv_iff`,
  `IsReducedMWISPLayer.injective`, `mwispDP_suffix_equiv_iff`, `mwispUnrelaxedLayer_isReduced`.
- Bottom-up (Lemma 2) and top-down (Lemma 3) width
  bounds (`mwisp_subset_layers_card_le_two_pow_half`, `mwisp_dd_max_width_le`,
  `mwispSortObjRelaxedLayers_subset_unfixedVars`, `mwispSortObjRelaxedMDD_width_le_two_pow_half`,
  `mwispSortObjRestrictedMDD_width_le_two_pow_half`), `mwispDP_exactMDD_width_le`, and exactness
  thresholds (`_of_two_pow_half_le`, `_of_le_two_mul_log_add_one`, `_of_le_two_mul_clog_two_pow`,
  `_of_lt_two_mul_clog` for `mwisp_dd_exact`, `mwispSortObjRelaxedMDD`,
  `mwispPartialObjRelaxedMDD`, and `mwispSortObjRestrictedMDD`).

## Formalization notes

In Section 3.3 (line 390), the paper states that any MWISP DD with `n ≤ 2 * ⌈log₂ W⌉` variables
never exceeds maximum width `W`. When `W` is not a power of `2` (e.g., `W = 3, n = 4`),
`n ≤ 2 * ⌈log₂ W⌉` allows `2 ^ (n / 2) > W` (`4 > 3`). Here we formalize the sharp threshold
`n ≤ 2 * ⌊log₂ W⌋ + 1` (`*_of_le_two_mul_log_add_one`), the strict inequality `n < 2 * ⌈log₂ W⌉`
(`*_of_lt_two_mul_clog`), and the power-of-two case `n ≤ 2 * ⌈log₂ (2 ^ k)⌉`
(`mwisp_dd_exact_of_le_two_mul_clog_two_pow`).
-/

public section

namespace Papers.arxiv_2512_15198

open Optimization Optimization.DecisionDiagram

/-! ### MWISP Weight and Canonical `SimpleGraph.maxIndepSetWeight` -/

section MWISPWeight
variable {V : Type*}

/-- Definitional equality for `mwispWeight`. -/
lemma mwispWeight_def (w : V → ℕ) (I : Finset V) : mwispWeight w I = ∑ v ∈ I, w v := rfl
@[simp] lemma mwispWeight_empty (w : V → ℕ) : mwispWeight w ∅ = 0 := Finset.sum_empty
@[simp] lemma mwispWeight_singleton (w : V → ℕ) (v : V) : mwispWeight w {v} = w v :=
  Finset.sum_singleton w v

/-- Every independent set `I` has weight at most `G.maxIndepSetWeight w`. -/
theorem mwispWeight_le_maxIndepSetWeight [Finite V] {G : SimpleGraph V} (w : V → ℕ)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) : mwispWeight w I ≤ G.maxIndepSetWeight w :=
  hI.sum_le_maxIndepSetWeight w

/-- There exists an independent set achieving `G.maxIndepSetWeight w`. -/
theorem exists_isIndepSet_mwispWeight_eq [Finite V] (G : SimpleGraph V) (w : V → ℕ) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ mwispWeight w I = G.maxIndepSetWeight w :=
  G.exists_isIndepSet_sum_eq_maxIndepSetWeight w

/-- For unit vertex weights `fun _ ↦ 1`, `G.maxIndepSetWeight` coincides with `G.indepNum`. -/
theorem maxIndepSetWeight_const_one [Finite V] (G : SimpleGraph V) :
    G.maxIndepSetWeight (fun _ ↦ 1) = G.indepNum := G.maxIndepSetWeight_one

end MWISPWeight

/-! ### Binary Order Encoding and Canonical `probOptVal` -/

section OrderEncoding
variable {V : Type*} [DecidableEq V]

lemma selectionOfOrder_def {n : ℕ} (σ : Fin n ≃ V) (x : Fin n → Bool) :
    selectionOfOrder σ x = (Finset.univ.filter (fun i : Fin n ↦ x i = true)).image σ := rfl

lemma mwispObjectiveFn_apply {n : ℕ} (w : V → ℕ) (σ : Fin n ≃ V) (x : Fin n → Bool) :
    mwispObjectiveFn w σ x = mwispWeight w (selectionOfOrder σ x) := rfl

@[simp]
lemma mem_selectionOfOrder_iff {n : ℕ} (σ : Fin n ≃ V) (x : Fin n → Bool) (v : V) :
    v ∈ selectionOfOrder σ x ↔ x (σ.symm v) = true := by
  simp only [selectionOfOrder_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h, hEq⟩ ↦ hEq ▸ (by simpa using h), fun h ↦ ⟨σ.symm v, h, σ.apply_symm_apply v⟩⟩

/-- `selectionOfOrder σ x` is independent in `G` iff no two `true`-assigned indices correspond
to adjacent vertices. -/
theorem selectionOfOrder_isIndepSet_iff {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V)
    (x : Fin n → Bool) :
    G.IsIndepSet (selectionOfOrder σ x : Set V) ↔
      ∀ i j : Fin n, i ≠ j → x i = true → x j = true → ¬ G.Adj (σ i) (σ j) := by
  rw [SimpleGraph.isIndepSet_iff]
  refine ⟨fun h i j hij hxi hxj ↦ h (by simp [hxi]) (by simp [hxj]) (σ.injective.ne hij),
    fun h u hu v hv huv hadj ↦ ?_⟩
  rw [Finset.mem_coe, mem_selectionOfOrder_iff] at hu hv
  exact h (σ.symm u) (σ.symm v) (σ.symm.injective.ne huv) hu hv (by simp [hadj])

/-- Weight of `selectionOfOrder σ x` expressed as a sum over `Fin n`. -/
theorem mwispWeight_selectionOfOrder {n : ℕ} (w : V → ℕ) (σ : Fin n ≃ V) (x : Fin n → Bool) :
    mwispWeight w (selectionOfOrder σ x) = ∑ i : Fin n, if x i = true then w (σ i) else 0 := by
  rw [mwispWeight_def, selectionOfOrder_def,
    Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h), Finset.sum_filter]

/-- Every subset of `V` is realized by `selectionOfOrder σ`. -/
theorem selectionOfOrder_surjective {n : ℕ} (σ : Fin n ≃ V) :
    Function.Surjective (selectionOfOrder σ) := fun I ↦
  ⟨fun i ↦ decide (σ i ∈ I), by ext v; simp⟩

/-- The dualized `probOptVal` of the binary MWISP encoding coincides with
`G.maxIndepSetWeight w`. -/
theorem mwisp_probOptVal_eq_toDual_maxIndepSetWeight {n : ℕ} (G : SimpleGraph V) (w : V → ℕ)
    (σ : Fin n ≃ V) :
    probOptVal (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) =
      ((OrderDual.toDual (G.maxIndepSetWeight w) : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
  let _ : Finite V := Finite.of_equiv (Fin n) σ
  refine probOptVal_eq_of_isGLB ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [mem_mwispFeasibleSet_iff] at hx
    exact WithTop.coe_le_coe.mpr
      (OrderDual.toDual_le_toDual.mpr (mwispWeight_le_maxIndepSetWeight w hx))
  · obtain ⟨I, hI, hIw⟩ := exists_isIndepSet_mwispWeight_eq G w
    obtain ⟨x, rfl⟩ := selectionOfOrder_surjective σ I
    exact hb ⟨x, (mem_mwispFeasibleSet_iff G σ x).mpr hI,
      by rw [Function.comp_apply, mwispObjectiveFn_apply, hIw]⟩

/-- The dualized `probOptVal` of the binary MISP encoding (unit weights) coincides with
`G.indepNum`. -/
theorem misp_probOptVal_eq_toDual_indepNum {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V) :
    probOptVal (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn (fun _ ↦ 1) σ) =
      ((OrderDual.toDual G.indepNum : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
  let _ : Finite V := Finite.of_equiv (Fin n) σ
  rw [mwisp_probOptVal_eq_toDual_maxIndepSetWeight, maxIndepSetWeight_const_one]
end OrderEncoding

/-! ### Dynamic Programming Formulation and Union Merge Soundness -/

section PrefixHelpers
variable {V : Type*} [DecidableEq V]

/-- Vertices selected among the first `k` decisions `x : Fin k → Bool`. -/
@[expose] def mwispPrefixChosen {n : ℕ} (σ : Fin n ≃ V) {k : ℕ} (hk : k ≤ n)
    (x : Fin k → Bool) : Finset V :=
  (Finset.univ.filter (fun i : Fin k ↦ x i = true)).image
    (fun i ↦ σ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)

/-- Vertices processed during the first `k` layers under ordering `σ : Fin n ≃ V`. -/
@[expose] def mwispPrefixProcessed {n : ℕ} (σ : Fin n ≃ V) (k : ℕ) : Finset V :=
  (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)).image σ
private lemma mwispPrefixProcessed_succ {n : ℕ} (σ : Fin n ≃ V) {k : ℕ} (hk : k < n) :
    mwispPrefixProcessed σ (k + 1) = insert (σ ⟨k, hk⟩) (mwispPrefixProcessed σ k) := by
  ext u; simp only [mwispPrefixProcessed, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, h⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun h' ↦ Or.inr ⟨j, h', h⟩)
    (fun h' ↦ Or.inl (h ▸ congrArg σ (Fin.ext h'))), fun h ↦ h.elim
    (fun h' ↦ ⟨⟨k, hk⟩, Nat.lt_succ_self k, h'.symm⟩)
    fun ⟨j, hj, h'⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, h'⟩⟩
private lemma notMem_mwispPrefixProcessed {n : ℕ} (σ : Fin n ≃ V) {k : ℕ} (hk : k < n) :
    σ ⟨k, hk⟩ ∉ mwispPrefixProcessed σ k := by
  simp only [mwispPrefixProcessed, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, not_exists, not_and]
  intro j hj hEq; have : j.1 = k := congrArg Fin.val (σ.injective hEq); omega
private lemma mwispPrefixChosen_subset_processed {n : ℕ} (σ : Fin n ≃ V) {k : ℕ} (hk : k ≤ n)
    (x : Fin k → Bool) : mwispPrefixChosen σ hk x ⊆ mwispPrefixProcessed σ k := by
  intro u hu; simp only [mwispPrefixChosen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu; rcases hu with ⟨i, _, rfl⟩
  exact Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
private lemma mwispPrefixChosen_succ_false {n : ℕ} (σ : Fin n ≃ V) {k : ℕ} (hk : k + 1 ≤ n)
    (x : Fin (k + 1) → Bool) (hlast : x (Fin.last k) = false) :
    mwispPrefixChosen σ hk x =
      mwispPrefixChosen σ (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc) := by
  ext u; simp only [mwispPrefixChosen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]; refine ⟨fun ⟨i, hxi, hu⟩ ↦ ?_, fun ⟨j, hxj, hu⟩ ↦ ⟨j.castSucc, hxj, hu⟩⟩
  by_cases hi : i = Fin.last k
  · subst hi; simp [hlast] at hxi
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; exact ⟨j, hxi, hu⟩
private lemma mwispPrefixChosen_succ_true {n : ℕ} (σ : Fin n ≃ V) {k : ℕ} (hk : k + 1 ≤ n)
    (x : Fin (k + 1) → Bool) (hlast : x (Fin.last k) = true) :
    mwispPrefixChosen σ hk x = insert (σ ⟨k, hk⟩)
      (mwispPrefixChosen σ (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)) := by
  ext u; simp only [mwispPrefixChosen, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]; refine ⟨fun ⟨i, hxi, hu⟩ ↦ ?_, fun h ↦ h.elim
    (fun h' ↦ ⟨Fin.last k, hlast, h'.symm⟩) fun ⟨j, hxj, hu⟩ ↦ ⟨j.castSucc, hxj, hu⟩⟩
  by_cases hi : i = Fin.last k
  · subst hi; exact Or.inl hu.symm
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; exact Or.inr ⟨j, hxi, hu⟩
private lemma mwispPrefixChosen_eq_selectionOfOrder {n : ℕ} (σ : Fin n ≃ V) (x : Fin n → Bool) :
    mwispPrefixChosen σ le_rfl x = selectionOfOrder σ x := rfl
end PrefixHelpers

section MWISPDP
variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp] lemma mwispDP_initState {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    (σ : Fin n ≃ V) : (mwispDP G w σ).initState = Finset.univ := rfl
@[simp] lemma mwispDP_feasibleActions {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (k : Fin n) (S : Finset V) :
    (mwispDP G w σ).feasibleActions k S = if σ k ∈ S then {false, true} else {false} := rfl
@[simp] lemma mwispDP_transition {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    (σ : Fin n ≃ V) (k : Fin n) (S : Finset V) (d : Bool) : (mwispDP G w σ).transition k S d =
      if d then (S.erase (σ k)) \ G.neighborFinset (σ k) else S.erase (σ k) := rfl
@[simp] lemma mwispDP_reward {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    (σ : Fin n ≃ V) (k : Fin n) (S : Finset V) (d : Bool) :
    (mwispDP G w σ).reward k S d = (if d then w (σ k) else 0) := rfl
private lemma mem_mwispDP_feasibleActions_iff {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (k : Fin n) (S : Finset V) (d : Bool) :
    d ∈ (mwispDP G w σ).feasibleActions k S ↔ (d = true → σ k ∈ S) := by
  rw [mwispDP_feasibleActions]; cases d <;> split_ifs <;> simp_all

/-- Prefix invariant of `mwispDP`: after `k` decisions `x : Fin k → Bool`, the state consists of
all vertices neither among the first `k` ordered variables nor selected/adjacent to selected
vertices, the reward equals the weight of the selected prefix, and prefix validity holds iff
the selected prefix is independent in `G`. -/
theorem mwispDP_runPrefix_spec {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (k : ℕ) (hk : k ≤ n) (x : Fin k → Bool) :
    ((mwispDP G w σ).runPrefix k hk x).1 =
        Finset.univ \ (mwispPrefixProcessed σ k ∪ mwispPrefixChosen σ hk x ∪
          (mwispPrefixChosen σ hk x).biUnion (fun u ↦ G.neighborFinset u)) ∧
      ((mwispDP G w σ).runPrefix k hk x).2.1 = mwispWeight w (mwispPrefixChosen σ hk x) ∧
      (((mwispDP G w σ).runPrefix k hk x).2.2 ↔
        G.IsIndepSet (mwispPrefixChosen σ hk x : Set V)) := by
  induction k with
  | zero =>
      refine ⟨by rw [DPFormulation.runPrefix_zero, mwispDP_initState]
                 ext v; simp [mwispPrefixProcessed, mwispPrefixChosen],
        by simp [DPFormulation.runPrefix_zero, mwispPrefixChosen, mwispWeight_def],
        by simp [DPFormulation.runPrefix_zero, mwispPrefixChosen]⟩
  | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      obtain ⟨hstate, hrew, hvalid⟩ := ih hk' (fun i ↦ x i.castSucc)
      have hproc := mwispPrefixProcessed_succ σ hk; have hvk_np := notMem_mwispPrefixProcessed σ hk
      have hvk_nc : σ ⟨k, hk⟩ ∉ mwispPrefixChosen σ hk' (fun i ↦ x i.castSucc) :=
        fun h ↦ hvk_np (mwispPrefixChosen_subset_processed σ hk' _ h)
      cases hlast : x (Fin.last k)
      · have hch := mwispPrefixChosen_succ_false σ hk x hlast
        refine ⟨?_, by rw [DPFormulation.runPrefix_succ]; simp [hrew, hch, mwispDP_reward, hlast],
          by rw [DPFormulation.runPrefix_succ]; dsimp only
             rw [hvalid, hch, mem_mwispDP_feasibleActions_iff]; simp [hlast]⟩
        rw [DPFormulation.runPrefix_succ]; dsimp only; rw [hstate, hproc, hch]
        simp only [mwispDP_transition, hlast, Bool.false_eq_true, ↓reduceIte]; ext u
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_insert]; tauto
      · have hch := mwispPrefixChosen_succ_true σ hk x hlast
        refine ⟨?_, ?_, ?_⟩
        · rw [DPFormulation.runPrefix_succ]; dsimp only
          rw [hstate, hproc, hch, Finset.biUnion_insert]
          simp only [mwispDP_transition, hlast, ↓reduceIte]; ext u
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_insert]; tauto
        · rw [DPFormulation.runPrefix_succ]; dsimp only
          simp only [hrew, hch, mwispDP_reward, hlast, ↓reduceIte]
          rw [mwispWeight_def, mwispWeight_def, Finset.sum_insert hvk_nc]; omega
        · rw [DPFormulation.runPrefix_succ]; dsimp only
          rw [hvalid, mem_mwispDP_feasibleActions_iff, hstate, hch]
          simp only [hlast, forall_true_left, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, not_or,
            not_exists, not_and]
          let S₀ := mwispPrefixChosen σ hk' (fun i ↦ x i.castSucc)
          have hiff : G.IsIndepSet ((insert (σ ⟨k, hk⟩) S₀ : Finset V) : Set V) ↔
              G.IsIndepSet (S₀ : Set V) ∧ ∀ u ∈ S₀, ¬ G.Adj u (σ ⟨k, hk⟩) := by
            rw [SimpleGraph.isIndepSet_iff, SimpleGraph.isIndepSet_iff, Finset.coe_insert]
            refine ⟨fun hall ↦ ⟨fun u hu v hv huv hadj ↦ hall (Or.inr hu) (Or.inr hv) huv hadj,
                fun u hu hadj ↦ hall (Or.inr hu) (Or.inl rfl) (fun hEq ↦ hvk_nc (hEq ▸ hu))
                  hadj⟩, fun ⟨hind, hno⟩ u hu v hv huv hadj ↦ ?_⟩
            rcases hu with rfl | hu <;> rcases hv with rfl | hv
            exacts [huv rfl, hno v hv hadj.symm, hno u hu hadj, hind hu hv huv hadj]
          rw [hiff]; exact ⟨fun ⟨hi, ⟨_, hn⟩⟩ ↦ ⟨hi, hn⟩,
            fun ⟨hi, hn⟩ ↦ ⟨hi, ⟨⟨hvk_np, hvk_nc⟩, hn⟩⟩⟩

/-- Feasible assignments of `mwispDP G w σ` coincide with `mwispFeasibleSet G σ`. -/
theorem mwispDP_feasibleSet_eq {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    (σ : Fin n ≃ V) : (mwispDP G w σ).feasibleSet = mwispFeasibleSet G σ := by
  ext x; obtain ⟨_, _, hvalid⟩ := mwispDP_runPrefix_spec G w σ n le_rfl x
  rwa [DPFormulation.mem_feasibleSet_iff, mem_mwispFeasibleSet_iff,
    ← mwispPrefixChosen_eq_selectionOfOrder σ x]

/-- Objective function of `mwispDP G w σ` coincides with `mwispObjectiveFn w σ`. -/
theorem mwispDP_objectiveFn_eq {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    (σ : Fin n ≃ V) : (mwispDP G w σ).objectiveFn = mwispObjectiveFn w σ := by
  ext x; obtain ⟨_, hrew, _⟩ := mwispDP_runPrefix_spec G w σ n le_rfl x
  rwa [DPFormulation.objectiveFn_def, mwispObjectiveFn_apply,
    ← mwispPrefixChosen_eq_selectionOfOrder]

/-- Every complete decision sequence in `mwispDP` ends at the empty state `∅`. -/
theorem mwispDP_terminal_state {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    (σ : Fin n ≃ V) (x : Fin n → Bool) : ((mwispDP G w σ).runPrefix n le_rfl x).1 = ∅ := by
  obtain ⟨hstate, _, _⟩ := mwispDP_runPrefix_spec G w σ n le_rfl x; rw [hstate]; ext v
  simp only [mwispPrefixProcessed, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, Finset.mem_filter, Finset.notMem_empty, iff_false, not_not]
  exact Or.inl (Or.inl ⟨σ.symm v, (σ.symm v).2, σ.apply_symm_apply v⟩)

/-- `(mwispDP G w σ).exactMDD` is an exact MDD for MWISP. -/
theorem mwispDP_exactMDD_isExact {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    (σ : Fin n ≃ V) : (mwispDP G w σ).exactMDD.IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) := by
  rw [← mwispDP_feasibleSet_eq G w σ, ← mwispDP_objectiveFn_eq G w σ]
  exact (mwispDP G w σ).exactMDD_isExact

/-- Shortest-path value of `(mwispDP G w σ).exactMDD` equals the dualized
`G.maxIndepSetWeight w`. -/
theorem mwispDP_exactMDD_shortestValue_eq {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) :
    (mwispDP G w σ).exactMDD.shortestValue =
      ((OrderDual.toDual (G.maxIndepSetWeight w) : ℕᵒᵈ) : WithTop ℕᵒᵈ) :=
  (isExact_shortestValue_eq_probOptVal (mwispDP_exactMDD_isExact G w σ)).trans
    (mwisp_probOptVal_eq_toDual_maxIndepSetWeight G w σ)

/-- Shortest-path value of `(mwispDP G (fun _ ↦ 1) σ).exactMDD` equals the dualized
independence number `G.indepNum`. -/
theorem mispDP_exactMDD_shortestValue_eq {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) :
    (mwispDP G (fun _ ↦ 1) σ).exactMDD.shortestValue =
      ((OrderDual.toDual G.indepNum : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
  rw [mwispDP_exactMDD_shortestValue_eq, maxIndepSetWeight_const_one]

/-- Monotonicity of `mwispDP.runSuffix` with respect to state inclusion `S₁ ⊆ S₂`. -/
theorem mwispDP_runSuffix_mono {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (start rem : ℕ) (hsr : start + rem ≤ n)
    {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) (y : Fin rem → Bool)
    (hfeas : ((mwispDP G w σ).runSuffix start rem hsr S₁ y).2.2) :
    ((mwispDP G w σ).runSuffix start rem hsr S₂ y).2.2 ∧
      ((mwispDP G w σ).runSuffix start rem hsr S₁ y).2.1 =
        ((mwispDP G w σ).runSuffix start rem hsr S₂ y).2.1 := by
  induction rem generalizing start S₁ S₂ with
  | zero => simp [DPFormulation.runSuffix_zero]
  | succ rem ih =>
      simp only [DPFormulation.runSuffix_succ, mem_mwispDP_feasibleActions_iff] at hfeas ⊢
      have hts : (mwispDP G w σ).transition ⟨start, Nat.lt_of_lt_of_le (by omega) hsr⟩ S₁ (y 0) ⊆
          (mwispDP G w σ).transition ⟨start, Nat.lt_of_lt_of_le (by omega) hsr⟩ S₂ (y 0) := by
        simp only [mwispDP_transition]; cases y 0
        exacts [Finset.erase_subset_erase _ hsub,
          Finset.sdiff_subset_sdiff (Finset.erase_subset_erase _ hsub) Finset.Subset.rfl]
      obtain ⟨hrest2, hrew2⟩ := ih (start + 1) (by omega) hts (fun i ↦ y i.succ) hfeas.2
      exact ⟨⟨fun hy0 ↦ hsub (hfeas.1 hy0), hrest2⟩, congrArg (_ + ·) hrew2⟩

/-- Subset inclusion `S₁ ⊆ S₂` implies stepwise state dominance in `mwispDP`. -/
theorem mwispDP_stepDominatesAt_of_subset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (k : ℕ) {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    (mwispDP G w σ).StepDominatesAt k S₁ S₂ :=
  DPFormulation.stepDominatesAt_of_feasibleDominatesAt_of_reward_eq (fun _ _ _ _ ↦ rfl)
    ((DPFormulation.feasibleDominatesAt_iff _ _ _ _).mpr fun rem hkr y hy ↦
      (mwispDP_runSuffix_mono G w σ k rem hkr hsub y hy).1)

/-- Union `S₁ ∪ S₂` is a valid state-merge operator for relaxed DDs of MWISP (Section 2.1). -/
theorem mwisp_union_merge_valid {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) : (mwispDP G w σ).ValidMergeOperator (· ∪ ·) := by
  rw [DPFormulation.validMergeOperator_iff]
  exact fun k _ _ ↦ ⟨mwispDP_stepDominatesAt_of_subset G w σ k Finset.subset_union_left,
    mwispDP_stepDominatesAt_of_subset G w σ k Finset.subset_union_right⟩
end MWISPDP

/-! ### `SortObj` Layer Relaxation and Restriction (Section 4) -/

section SortObj
variable {V : Type*} [DecidableEq V]

/-- `sortObjRelax` leaves layers of width at most `W` unchanged. -/
lemma sortObjRelax_of_card_le {W : ℕ} (score : Finset V → ℕ) {L : Finset (Finset V)}
    (hL : L.card ≤ W) : sortObjRelax W score L = L := by rw [sortObjRelax_def, ite_eq_left hL]

/-- Width bound for `sortObjRelax`: for `1 ≤ W`, `(sortObjRelax W score L).card ≤ W`. -/
theorem card_sortObjRelax_le {W : ℕ} (hW : 1 ≤ W) (score : Finset V → ℕ)
    (L : Finset (Finset V)) : (sortObjRelax W score L).card ≤ W := by
  rw [sortObjRelax_def]; split_ifs with hL
  · exact hL
  · dsimp only; set sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
    have hkept : (sorted.take (W - 1)).toFinset.card ≤ W - 1 :=
      (List.toFinset_card_le _).trans (List.length_take_le _ _)
    have hunion := Finset.card_union_le (sorted.take (W - 1)).toFinset
      {(sorted.drop (W - 1)).foldl (· ∪ ·) ∅}
    rw [Finset.card_singleton] at hunion; omega
private lemma subset_foldl_union {α : Type*} [DecidableEq α] (l : List (Finset α))
    (init : Finset α) {S : Finset α} (hS : S ∈ l) : S ⊆ l.foldl (· ∪ ·) init := by
  have hmono : ∀ (es : List (Finset α)) (a : Finset α), a ⊆ es.foldl (· ∪ ·) a := fun es ↦ by
    induction es with
    | nil => exact fun _ ↦ Finset.Subset.rfl
    | cons _ _ ih => exact fun _ ↦ Finset.subset_union_left.trans (ih _)
  induction l generalizing init with
  | nil => simp at hS
  | cons _ tl ih =>
      simp only [List.foldl_cons]; rcases List.mem_cons.mp hS with rfl | htl
      exacts [Finset.subset_union_right.trans (hmono tl _), ih _ htl]

/-- Every state `S ∈ L` is contained in at least one state of `sortObjRelax W score L`. -/
theorem subset_of_mem_sortObjRelax (W : ℕ) (score : Finset V → ℕ)
    (L : Finset (Finset V)) {S : Finset V} (hS : S ∈ L) :
    ∃ S' ∈ sortObjRelax W score L, S ⊆ S' := by
  rw [sortObjRelax_def]; split_ifs with hL
  · exact ⟨S, hS, Finset.Subset.rfl⟩
  · dsimp only; set sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
    have hmem : S ∈ sorted := (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr hS)
    rw [← List.take_append_drop (W - 1) sorted, List.mem_append] at hmem
    rcases hmem with hkept | hrest
    · exact ⟨S, Finset.mem_union_left _ (List.mem_toFinset.mpr hkept), Finset.Subset.rfl⟩
    · exact ⟨(sorted.drop (W - 1)).foldl (· ∪ ·) ∅,
        Finset.mem_union_right _ (Finset.mem_singleton_self _), subset_foldl_union _ ∅ hrest⟩
omit [DecidableEq V] in
private lemma pairwise_mergeSort_score_ge (score : Finset V → ℕ) (l : List (Finset V)) :
    List.Pairwise (fun S₁ S₂ ↦ score S₂ ≤ score S₁)
      (l.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))) :=
  let _ : Std.Total (fun S₁ S₂ ↦ score S₂ ≤ score S₁) := ⟨fun _ _ ↦ le_total _ _⟩
  let _ : IsTrans (Finset V) (fun S₁ S₂ ↦ score S₂ ≤ score S₁) := ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁⟩
  List.pairwise_mergeSort' (fun S₁ S₂ ↦ score S₂ ≤ score S₁) l

omit [DecidableEq V] in
/-- In `sortObjRelax W score L`, every retained state among the top `W - 1` states has `score`
at least as large as every merged state in `sorted.drop (W - 1)`. -/
theorem sortObjRelax_kept_score_ge {W : ℕ} (score : Finset V → ℕ) (L : Finset (Finset V)) :
    let sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
    ∀ S ∈ sorted.take (W - 1), ∀ T ∈ sorted.drop (W - 1), score T ≤ score S := by
  intro sorted S hS T hT
  have hp : List.Pairwise (fun S₁ S₂ ↦ score S₂ ≤ score S₁)
      (sorted.take (W - 1) ++ sorted.drop (W - 1)) := by
    rw [List.take_append_drop]; exact pairwise_mergeSort_score_ge score L.toList
  exact (List.pairwise_append.mp hp).2.2 S hS T hT

/-- When `W < L.card`, the union-merged state `(sorted.drop (W - 1)).foldl (· ∪ ·) ∅` belongs
to `sortObjRelax W score L` and contains every merged state `T ∈ sorted.drop (W - 1)`. -/
theorem sortObjRelax_merged_mem_and_subset {W : ℕ} (score : Finset V → ℕ) (L : Finset (Finset V))
    (hgt : W < L.card) :
    let sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
    (sorted.drop (W - 1)).foldl (· ∪ ·) ∅ ∈ sortObjRelax W score L ∧
      ∀ T ∈ sorted.drop (W - 1), T ⊆ (sorted.drop (W - 1)).foldl (· ∪ ·) ∅ := by
  intro sorted; refine ⟨?_, fun T hT ↦ subset_foldl_union _ ∅ hT⟩
  rw [sortObjRelax_def, ite_eq_right (Nat.not_le.mpr hgt)]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- Faithful `SortObj` arc redirection predicate: when `t ∈ L`, redirects `t` to itself if
`L.card ≤ W` or `t` lies in the top `W - 1` states by `score`, and otherwise redirects `t` to the
merged union state `(sorted.drop (W - 1)).foldl (· ∪ ·) ∅`. -/
noncomputable def sortObjTarget (W : ℕ) (score : Finset V → ℕ)
    (L : Finset (Finset V)) (t s' : Finset V) : Bool :=
  if t ∈ L then if L.card ≤ W then decide (t = s') else
    let sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
    if t ∈ (sorted.take (W - 1)).toFinset then decide (t = s')
    else decide (s' = (sorted.drop (W - 1)).foldl (· ∪ ·) ∅)
  else false
lemma sortObjTarget_def (W : ℕ) (score : Finset V → ℕ)
    (L : Finset (Finset V)) (t s' : Finset V) :
    sortObjTarget W score L t s' = if t ∈ L then if L.card ≤ W then decide (t = s') else
      let sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
      if t ∈ (sorted.take (W - 1)).toFinset then decide (t = s')
      else decide (s' = (sorted.drop (W - 1)).foldl (· ∪ ·) ∅) else false := by rfl

/-- Any state `s'` targeted from `t` by `sortObjTarget W score L` satisfies `t ∈ L` and
`t ⊆ s'`. -/
theorem sortObjTarget_subset {W : ℕ} {score : Finset V → ℕ} {L : Finset (Finset V)}
    {t s' : Finset V} (h : sortObjTarget W score L t s' = true) : t ∈ L ∧ t ⊆ s' := by
  rw [sortObjTarget_def] at h; split_ifs at h with ht hL
  · rw [decide_eq_true_eq] at h; exact ⟨ht, h ▸ Finset.Subset.rfl⟩
  · dsimp only at h
    set sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
    split_ifs at h with hkept
    · rw [decide_eq_true_eq] at h; exact ⟨ht, h ▸ Finset.Subset.rfl⟩
    · rw [decide_eq_true_eq] at h; subst h
      have hmem : t ∈ sorted := (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr ht)
      rw [← List.take_append_drop (W - 1) sorted, List.mem_append] at hmem
      exact ⟨ht, subset_foldl_union _ ∅
        (hmem.elim (fun htake ↦ absurd (List.mem_toFinset.mpr htake) hkept) id)⟩

/-- Every state `t ∈ L` has a target state `s' ∈ sortObjRelax W score L` with
`sortObjTarget W score L t s' = true`. -/
theorem exists_sortObjTarget (W : ℕ) (score : Finset V → ℕ) (L : Finset (Finset V))
    {t : Finset V} (ht : t ∈ L) :
    ∃ s' ∈ sortObjRelax W score L, sortObjTarget W score L t s' = true := by
  rw [sortObjRelax_def]; by_cases hL : L.card ≤ W
  · exact ⟨t, by rwa [ite_eq_left hL],
      by rw [sortObjTarget_def, ite_eq_left ht, ite_eq_left hL, decide_eq_true_eq]⟩
  · dsimp only; rw [ite_eq_right hL]
    set sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
    by_cases hkept : t ∈ (sorted.take (W - 1)).toFinset
    · exact ⟨t, Finset.mem_union_left _ hkept, by rw [sortObjTarget_def, ite_eq_left ht,
        ite_eq_right hL, ite_eq_left hkept, decide_eq_true_eq]⟩
    · exact ⟨(sorted.drop (W - 1)).foldl (· ∪ ·) ∅,
        Finset.mem_union_right _ (Finset.mem_singleton_self _), by rw [sortObjTarget_def,
          ite_eq_left ht, ite_eq_right hL, ite_eq_right hkept, decide_eq_true_eq]⟩

lemma sortObjTarget_eq_decide_of_card_le {W : ℕ} (score : Finset V → ℕ)
    {L : Finset (Finset V)} (hL : L.card ≤ W) {t s' : Finset V} (ht : t ∈ L) :
    sortObjTarget W score L t s' = decide (t = s') := by
  rw [sortObjTarget_def, ite_eq_left ht, ite_eq_left hL]
private lemma foldl_union_subset {α : Type*} [DecidableEq α] (l : List (Finset α))
    (init : Finset α) {A : Finset α} (hinit : init ⊆ A) (hl : ∀ S ∈ l, S ⊆ A) :
    l.foldl (· ∪ ·) init ⊆ A := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      exact ih _ (Finset.union_subset hinit (hl hd List.mem_cons_self))
        (fun S hS ↦ hl S (List.mem_cons_of_mem _ hS))
private lemma subset_of_mem_sortObjRelax_subset (W : ℕ) (score : Finset V → ℕ)
    {L : Finset (Finset V)} {A : Finset V} (hL : ∀ S ∈ L, S ⊆ A)
    {S' : Finset V} (hS' : S' ∈ sortObjRelax W score L) : S' ⊆ A := by
  rw [sortObjRelax_def] at hS'; split_ifs at hS' with hcard
  · exact hL S' hS'
  · rcases Finset.mem_union.mp hS' with hkept | hmerged
    · exact hL S' (Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp
        ((List.take_append_drop (W - 1) _).symm ▸
          List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hkept)))))
    · rw [Finset.mem_singleton] at hmerged; subst hmerged
      exact foldl_union_subset _ ∅ (Finset.empty_subset _) fun T hT ↦ hL T
        (Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp
          ((List.take_append_drop (W - 1) _).symm ▸ List.mem_append.mpr (Or.inr hT))))

/-- Partial objective score after `SortObj` relaxation: retains `score u` on kept states and
takes the maximum over merged states (and `u` itself if kept) on the union node. -/
noncomputable def sortObjRelaxVal (W : ℕ) (score : Finset V → ℕ)
    (L : Finset (Finset V)) (u : Finset V) : ℕ :=
  if L.card ≤ W then score u else
    let sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
    let merged := (sorted.drop (W - 1)).foldl (· ∪ ·) ∅
    let mergedVal := (sorted.drop (W - 1)).toFinset.sup score
    if u = merged then
      if u ∈ (sorted.take (W - 1)).toFinset then max (score u) mergedVal else mergedVal
    else score u
lemma sortObjRelaxVal_def (W : ℕ) (score : Finset V → ℕ) (L : Finset (Finset V)) (u : Finset V) :
    sortObjRelaxVal W score L u = if L.card ≤ W then score u else
      let sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
      let merged := (sorted.drop (W - 1)).foldl (· ∪ ·) ∅
      let mergedVal := (sorted.drop (W - 1)).toFinset.sup score
      if u = merged then
        if u ∈ (sorted.take (W - 1)).toFinset then max (score u) mergedVal else mergedVal
      else score u := by rfl

/-- `SortObj` layer restriction operator: sorts states `S ∈ L` by non-increasing score `score S`
and retains the top `W` states. -/
noncomputable def sortObjRestrict (W : ℕ) (score : Finset V → ℕ)
    (L : Finset (Finset V)) : Finset (Finset V) :=
  if L.card ≤ W then L
  else (L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁)) |>.take W).toFinset
lemma sortObjRestrict_def (W : ℕ) (score : Finset V → ℕ) (L : Finset (Finset V)) :
    sortObjRestrict W score L = if L.card ≤ W then L else
      (L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁)) |>.take W).toFinset := by rfl

/-- `sortObjRestrict` leaves layers of width at most `W` unchanged. -/
lemma sortObjRestrict_of_card_le {W : ℕ} (score : Finset V → ℕ) {L : Finset (Finset V)}
    (hL : L.card ≤ W) : sortObjRestrict W score L = L := by rw [sortObjRestrict_def, ite_eq_left hL]

/-- Width bound for `sortObjRestrict`: `(sortObjRestrict W score L).card ≤ W`. -/
theorem card_sortObjRestrict_le (W : ℕ) (score : Finset V → ℕ) (L : Finset (Finset V)) :
    (sortObjRestrict W score L).card ≤ W := by
  rw [sortObjRestrict_def]; split_ifs with hL
  exacts [hL, (List.toFinset_card_le _).trans (List.length_take_le _ _)]

/-- In `sortObjRestrict W score L`, every retained state `S ∈ sortObjRestrict W score L` has
`score` at least as large as every discarded state `T ∈ L \ sortObjRestrict W score L`. -/
theorem sortObjRestrict_kept_score_ge {W : ℕ} (score : Finset V → ℕ) (L : Finset (Finset V))
    (hgt : W < L.card) :
    ∀ S ∈ sortObjRestrict W score L, ∀ T ∈ L \ sortObjRestrict W score L, score T ≤ score S := by
  rw [sortObjRestrict_def, ite_eq_right (Nat.not_le.mpr hgt)]
  set sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
  intro S hS T hT; rw [List.mem_toFinset] at hS; rw [Finset.mem_sdiff, List.mem_toFinset] at hT
  have hT_s : T ∈ sorted := (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr hT.1)
  rw [← List.take_append_drop W sorted, List.mem_append] at hT_s
  have hp : List.Pairwise (fun S₁ S₂ ↦ score S₂ ≤ score S₁) (sorted.take W ++ sorted.drop W) := by
    rw [List.take_append_drop]; exact pairwise_mergeSort_score_ge score L.toList
  exact (List.pairwise_append.mp hp).2.2 S hS T (hT_s.elim (fun h ↦ absurd h hT.2) id)

section MWISPSortObjMDD
variable [Fintype V]
private lemma mwisp_idxOf_injOn {α : Type*} [DecidableEq α] (s : Finset α) :
    Set.InjOn (fun a ↦ s.toList.idxOf a) (s : Set α) := fun _ ha _ hb heq ↦ by
  have hga := List.getElem_idxOf (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr ha))
  have hgb := List.getElem_idxOf (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hb))
  rw [← hga, ← hgb]; simp only [heq]
private lemma sortObjTarget_stepDom {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Fin n → Finset V → ℕ)
    (nextOf : Fin n → Finset (Finset V)) (k : Fin n) (t s' : Finset V)
    (h : (if k.1 + 1 < n then sortObjTarget W (score k) (nextOf k) t s' else true) = true) :
    (mwispDP G w σ).StepDominatesAt (k.1 + 1) t s' := by
  by_cases hlt : k.1 + 1 < n
  · rw [ite_eq_left hlt] at h
    exact mwispDP_stepDominatesAt_of_subset G w σ (k.1 + 1) (sortObjTarget_subset h).2
  · rw [show k.1 + 1 = n by have := k.isLt; omega]; exact DPFormulation.stepDominatesAt_last _ _ _

/-- Step-dominance validity of `sortObjRelax W score` for `mwispDP`. -/
theorem sortObjRelax_step_valid {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ)
    (k : Fin n) (L : Finset (Finset V)) (S : Finset V) (hS : S ∈ L) :
    ∃ S' ∈ (if W < L.card then sortObjRelax W score L else L),
      (mwispDP G w σ).StepDominatesAt (k.1 + 1) S S' := by
  split_ifs with hgt
  · obtain ⟨S', hS', hsub⟩ := subset_of_mem_sortObjRelax W score L hS
    exact ⟨S', hS', mwispDP_stepDominatesAt_of_subset G w σ (k.1 + 1) hsub⟩
  · exact ⟨S, hS, DPFormulation.StepDominatesAt.refl _ _ _⟩

/-- Valid relaxed layers for `mwispDP` compiled top-down with `sortObjRelax W score`. -/
@[expose] noncomputable def mwispSortObjRelaxedLayers {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) :
    ValidRelaxedLayers (mwispDP G w σ) :=
  ValidRelaxedLayers.ofCompileTopDown (mwispDP G w σ) W (sortObjRelax W score)
    (sortObjRelax_step_valid G w σ W score) ∅
private lemma buildLayerStates_eq {n : ℕ} {State R : Type*} (dp : DPFormulation n State R)
    [DecidableEq State] (W : ℕ) (reduce : Finset State → Finset State) (k : Fin n)
    (L : Finset State) :
    dp.buildLayerStates W reduce k L = if W < (dp.rawNextStates k L).card
      then reduce (dp.rawNextStates k L) else dp.rawNextStates k L := rfl
private lemma buildLayerStates_sortObjRelax {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) (k : Fin n)
    (L : Finset (Finset V)) :
    (mwispDP G w σ).buildLayerStates W (sortObjRelax W score) k L =
      sortObjRelax W score ((mwispDP G w σ).rawNextStates k L) := by
  rw [buildLayerStates_eq]; split_ifs with hgt
  exacts [rfl, (sortObjRelax_of_card_le score (Nat.not_lt.mp hgt)).symm]
private lemma mwispSortObjRelaxedLayers_lt {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) {i : Fin (n + 1)}
    (hlt : i.1 < n) : (mwispSortObjRelaxedLayers G w σ W score).layers i =
      (mwispDP G w σ).compileTopDownStates W (sortObjRelax W score) i.1 (Nat.le_of_lt hlt) :=
  dite_eq_left hlt
private lemma mwispSortObjRelaxedLayers_ge {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) {i : Fin (n + 1)}
    (hlt : ¬ i.1 < n) : (mwispSortObjRelaxedLayers G w σ W score).layers i =
      {if n = 0 then (mwispDP G w σ).initState else ∅} :=
  dite_eq_right hlt
private lemma mwispSortObjRelaxedLayers_succ {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) {k : Fin n} (hlt : k.1 + 1 < n) :
    (mwispSortObjRelaxedLayers G w σ W score).layers k.succ =
      (mwispDP G w σ).buildLayerStates W (sortObjRelax W score) k
        ((mwispSortObjRelaxedLayers G w σ W score).layers k.castSucc) := by
  rw [mwispSortObjRelaxedLayers_lt G w σ W score (by simp only [Fin.val_succ]; exact hlt),
    mwispSortObjRelaxedLayers_lt G w σ W score k.isLt]
  exact (mwispDP G w σ).compileTopDownStates_succ W (sortObjRelax W score) k.1 (Nat.le_of_lt hlt)
private lemma mwispSortObjRelaxedLayers_card_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW : 1 ≤ W) (score : Finset V → ℕ) (i : Fin (n + 1)) :
    ((mwispSortObjRelaxedLayers G w σ W score).layers i).card ≤ W := by
  by_cases hlt : i.1 < n
  · rw [mwispSortObjRelaxedLayers_lt G w σ W score hlt]
    exact (mwispDP G w σ).compileTopDownStates_card_le W hW _
      (card_sortObjRelax_le hW score) i.1 (Nat.le_of_lt hlt)
  · rw [mwispSortObjRelaxedLayers_ge G w σ W score hlt, Finset.card_singleton]; exact hW
private lemma sortObj_toMDDWith_isRelaxed {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (VRL : ValidRelaxedLayers (mwispDP G w σ))
    (scoreOf : Fin n → Finset V → ℕ) (LOf : Fin n → Finset (Finset V))
    (hcast : ∀ k : Fin n, VRL.layers k.castSucc = LOf k)
    (hsucc : ∀ k : Fin n, k.1 + 1 < n → VRL.layers k.succ =
      sortObjRelax W (scoreOf k) ((mwispDP G w σ).rawNextStates k (LOf k))) :
    (VRL.toMDDWith (fun i s ↦ (VRL.layers i).toList.idxOf s) (fun k t s' ↦
      if k.1 + 1 < n then sortObjTarget W (scoreOf k) ((mwispDP G w σ).rawNextStates k (LOf k)) t s'
      else true)).IsRelaxed (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) := by
  rw [← mwispDP_feasibleSet_eq G w σ, ← mwispDP_objectiveFn_eq G w σ]
  refine ValidRelaxedLayers.toMDDWith_isRelaxed _ _ _ (sortObjTarget_stepDom G w σ W scoreOf _)
    fun k s hs d hd ↦ ?_
  have ht := RecursiveFormulation.mem_rawNextStates_iff.mpr ⟨s, hcast k ▸ hs, d, hd, rfl⟩
  by_cases hlt : k.1 + 1 < n
  · obtain ⟨s', hs'_m, htar⟩ := exists_sortObjTarget W (scoreOf k) _ ht
    exact ⟨s', by rw [hsucc k hlt]; exact hs'_m, by rw [ite_eq_left hlt]; exact htar⟩
  · have hlast : k.succ = Fin.last n :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have := k.isLt; omega)
    exact ⟨VRL.terminalState, by rw [hlast, VRL.terminal_eq]; exact Finset.mem_singleton_self _,
      by rw [ite_eq_right hlt]⟩

/-- Relaxed `MDD` compiled from `mwispSortObjRelaxedLayers` with faithful `sortObjTarget` arc
redirection. -/
@[expose] noncomputable def mwispSortObjRelaxedMDD {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) :
    MDD n Bool ℕᵒᵈ :=
  let VRL := mwispSortObjRelaxedLayers G w σ W score
  VRL.toMDDWith (fun i s ↦ (VRL.layers i).toList.idxOf s) (fun k t s' ↦ if k.1 + 1 < n then
    sortObjTarget W score ((mwispDP G w σ).rawNextStates k (VRL.layers k.castSucc)) t s' else true)

/-- `mwispSortObjRelaxedMDD` is a relaxed MDD for MWISP. -/
theorem mwispSortObjRelaxedMDD_isRelaxed {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) :
    (mwispSortObjRelaxedMDD G w σ W score).IsRelaxed
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  sortObj_toMDDWith_isRelaxed G w σ W _ _ _ (fun _ ↦ rfl) fun k hlt ↦ by
    rw [mwispSortObjRelaxedLayers_succ G w σ W score hlt, buildLayerStates_sortObjRelax]

/-- Width bound for `mwispSortObjRelaxedMDD` (`1 ≤ W`). -/
theorem mwispSortObjRelaxedMDD_width_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW : 1 ≤ W) (score : Finset V → ℕ) :
    (mwispSortObjRelaxedMDD G w σ W score).width ≤ W := by
  dsimp only [mwispSortObjRelaxedMDD]
  exact ValidRelaxedLayers.toMDDWith_width_le _ _ _
    (mwispSortObjRelaxedLayers_card_le G w σ hW score)

/-- Dual upper bound on `G.maxIndepSetWeight w` from `mwispSortObjRelaxedMDD`. -/
theorem mwispSortObjRelaxedMDD_shortestValue_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) :
    (mwispSortObjRelaxedMDD G w σ W score).shortestValue ≤
      ((OrderDual.toDual (G.maxIndepSetWeight w) : ℕᵒᵈ) : WithTop ℕᵒᵈ) :=
  (isRelaxed_dual_bound (mwispSortObjRelaxedMDD_isRelaxed G w σ W score)).2.1.trans_eq
    (mwisp_probOptVal_eq_toDual_maxIndepSetWeight G w σ)

/-- Every `r-t` path `p` in `mwispSortObjRelaxedMDD` whose binary assignment is an independent set
in `G` has path weight at least `mwispObjectiveFn w σ (pathAssign p)`. -/
theorem mwispSortObjRelaxedMDD_path_reward_ge {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ)
    {hFull : (mwispSortObjRelaxedMDD G w σ W score).IsFull}
    (p : Quiver.Path (mwispSortObjRelaxedMDD G w σ W score).rootNode
      (mwispSortObjRelaxedMDD G w σ W score).termNode)
    (hx : (mwispSortObjRelaxedMDD G w σ W score).pathAssign hFull p ∈ mwispFeasibleSet G σ) :
    mwispObjectiveFn w σ ((mwispSortObjRelaxedMDD G w σ W score).pathAssign hFull p) ≤
      OrderDual.ofDual (p.addWeight (mwispSortObjRelaxedMDD G w σ W score).arcWeight) := by
  rw [← mwispDP_objectiveFn_eq G w σ]; rw [← mwispDP_feasibleSet_eq G w σ] at hx
  dsimp only [mwispSortObjRelaxedMDD] at p hx ⊢
  exact ValidRelaxedLayers.toMDDWith_path_reward_ge _ _ _ (fun i ↦ mwisp_idxOf_injOn _)
    (sortObjTarget_stepDom G w σ W (fun _ ↦ score) _) p hx

/-- Raw longest-prefix objective value reaching state `t` from layer `(L, val)` at step `k`. -/
noncomputable def mwispPartialObjRawVal {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (k : Fin n) (L : Finset (Finset V))
    (val : Finset V → ℕ) (t : Finset V) : ℕ :=
  L.sup fun s ↦ ((mwispDP G w σ).feasibleActions k s).sup fun d ↦
    if (mwispDP G w σ).transition k s d = t then val s + (mwispDP G w σ).reward k s d else 0
lemma mwispPartialObjRawVal_def {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (k : Fin n) (L : Finset (Finset V))
    (val : Finset V → ℕ) (t : Finset V) :
    mwispPartialObjRawVal G w σ k L val t = L.sup fun s ↦ ((mwispDP G w σ).feasibleActions k s).sup
      fun d ↦ if (mwispDP G w σ).transition k s d = t then val s + (mwispDP G w σ).reward k s d
      else 0 := by rfl

/-- Single layer-step of Section 4 `SortObj` compilation using dynamic partial objective values. -/
noncomputable def mwispPartialObjStep {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (k : Fin n)
    (lv : Finset (Finset V) × (Finset V → ℕ)) : Finset (Finset V) × (Finset V → ℕ) :=
  let next := (mwispDP G w σ).rawNextStates k lv.1
  let rawVal := mwispPartialObjRawVal G w σ k lv.1 lv.2
  (sortObjRelax W rawVal next, sortObjRelaxVal W rawVal next)
lemma mwispPartialObjStep_def {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    (σ : Fin n ≃ V) (W : ℕ) (k : Fin n) (lv : Finset (Finset V) × (Finset V → ℕ)) :
    mwispPartialObjStep G w σ W k lv = (sortObjRelax W (mwispPartialObjRawVal G w σ k lv.1 lv.2)
      ((mwispDP G w σ).rawNextStates k lv.1), sortObjRelaxVal W
      (mwispPartialObjRawVal G w σ k lv.1 lv.2) ((mwispDP G w σ).rawNextStates k lv.1)) := by rfl

/-- Dynamic top-down `(L_m, val_m)` compilation tracking partial objective values from the root
(Section 4, `main.tex:405`). -/
noncomputable def mwispPartialObjLayersVal {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) : (m : ℕ) → m ≤ n → Finset (Finset V) × (Finset V → ℕ)
  | 0, _ => ({Finset.univ}, fun _ ↦ 0)
  | m + 1, hm => mwispPartialObjStep G w σ W ⟨m, hm⟩
      (mwispPartialObjLayersVal G w σ W m (Nat.le_of_succ_le hm))
@[simp] lemma mwispPartialObjLayersVal_zero {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (h0 : 0 ≤ n) :
    mwispPartialObjLayersVal G w σ W 0 h0 = ({Finset.univ}, fun _ ↦ 0) := by rfl
@[simp] lemma mwispPartialObjLayersVal_succ {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W m : ℕ) (hm : m + 1 ≤ n) :
    mwispPartialObjLayersVal G w σ W (m + 1) hm = mwispPartialObjStep G w σ W ⟨m, hm⟩
      (mwispPartialObjLayersVal G w σ W m (Nat.le_of_succ_le hm)) := by rfl

/-- Valid relaxed layers for `mwispDP` compiled with Section 4 dynamic partial-objective
`SortObj`. -/
@[expose] noncomputable def mwispPartialObjRelaxedLayers {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) :
    ValidRelaxedLayers (mwispDP G w σ) where
  layers m := if hlt : m.1 < n then (mwispPartialObjLayersVal G w σ W m.1 (Nat.le_of_lt hlt)).1
    else {if n = 0 then (mwispDP G w σ).initState else ∅}
  terminalState := if n = 0 then (mwispDP G w σ).initState else ∅
  root_eq := by
    by_cases hn : 0 < n
    · simp only [Fin.val_zero, hn, ↓reduceDIte, mwispPartialObjLayersVal_zero, mwispDP_initState]
    · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn; simp
  terminal_eq := by simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
  step_valid k s hs d hd := by
    have hs' : s ∈ (mwispPartialObjLayersVal G w σ W k.1 (Nat.le_of_lt k.isLt)).1 := by
      simpa [k.isLt] using hs
    by_cases hlt : k.1 + 1 < n
    · let lv := mwispPartialObjLayersVal G w σ W k.1 (Nat.le_of_lt k.isLt)
      obtain ⟨s', hs'_m, hsub⟩ := subset_of_mem_sortObjRelax W
        (mwispPartialObjRawVal G w σ k lv.1 lv.2) _
        (RecursiveFormulation.mem_rawNextStates_iff.mpr ⟨s, hs', d, hd, rfl⟩)
      exact ⟨s', by rwa [dite_eq_left (by simp only [Fin.val_succ]; exact hlt)],
        mwispDP_stepDominatesAt_of_subset G w σ (k.1 + 1) hsub⟩
    · refine ⟨if n = 0 then (mwispDP G w σ).initState else ∅, ?_, ?_⟩
      · rw [show k.succ = Fin.last n from Fin.ext (by
          simp only [Fin.val_succ, Fin.val_last]; have := k.isLt; omega),
          dite_eq_right (by simp)]; exact Finset.mem_singleton_self _
      · rw [show k.1 + 1 = n by have := k.isLt; omega]
        exact DPFormulation.stepDominatesAt_last _ _ _
private lemma mwispPartialObjRelaxedLayers_castSucc {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (k : Fin n) :
    (mwispPartialObjRelaxedLayers G w σ W).layers k.castSucc =
      (mwispPartialObjLayersVal G w σ W k.1 (Nat.le_of_lt k.isLt)).1 := by
  dsimp only [mwispPartialObjRelaxedLayers]
  rw [dite_eq_left (by simp only [Fin.val_castSucc]; exact k.isLt)]; rfl
private lemma mwispPartialObjRelaxedLayers_succ {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) {k : Fin n} (hlt : k.1 + 1 < n) :
    (mwispPartialObjRelaxedLayers G w σ W).layers k.succ =
      let lv := mwispPartialObjLayersVal G w σ W k.1 (Nat.le_of_lt k.isLt)
      sortObjRelax W (mwispPartialObjRawVal G w σ k lv.1 lv.2)
        ((mwispDP G w σ).rawNextStates k lv.1) := by
  dsimp only [mwispPartialObjRelaxedLayers]
  rw [dite_eq_left (by simp only [Fin.val_succ]; exact hlt)]
  simp only [Fin.val_succ, mwispPartialObjLayersVal_succ, mwispPartialObjStep_def]

/-- Section 4 relaxed `MDD` using dynamic partial-objective `SortObj` selection (`rawVal`) and
`sortObjTarget` arc redirection. -/
@[expose] noncomputable def mwispPartialObjRelaxedMDD {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) : MDD n Bool ℕᵒᵈ :=
  let VRL := mwispPartialObjRelaxedLayers G w σ W
  VRL.toMDDWith (fun i s ↦ (VRL.layers i).toList.idxOf s) (fun k t s' ↦ if k.1 + 1 < n then
    let lv := mwispPartialObjLayersVal G w σ W k.1 (Nat.le_of_lt k.isLt)
    sortObjTarget W (mwispPartialObjRawVal G w σ k lv.1 lv.2)
      ((mwispDP G w σ).rawNextStates k lv.1) t s' else true)

/-- `mwispPartialObjRelaxedMDD` is a relaxed MDD for MWISP. -/
theorem mwispPartialObjRelaxedMDD_isRelaxed {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) :
    (mwispPartialObjRelaxedMDD G w σ W).IsRelaxed
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  sortObj_toMDDWith_isRelaxed G w σ W _ _ _ (mwispPartialObjRelaxedLayers_castSucc G w σ W)
    fun _ hlt ↦ mwispPartialObjRelaxedLayers_succ G w σ W hlt

/-- Width bound for `mwispPartialObjRelaxedMDD` (`1 ≤ W`). -/
theorem mwispPartialObjRelaxedMDD_width_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW : 1 ≤ W) :
    (mwispPartialObjRelaxedMDD G w σ W).width ≤ W := by
  have hcard : ∀ (m : ℕ) (hm : m ≤ n), (mwispPartialObjLayersVal G w σ W m hm).1.card ≤ W := by
    intro m hm; cases m with
    | zero => rw [mwispPartialObjLayersVal_zero, Finset.card_singleton]; exact hW
    | succ _ => rw [mwispPartialObjLayersVal_succ, mwispPartialObjStep_def]
                exact card_sortObjRelax_le hW _ _
  dsimp only [mwispPartialObjRelaxedMDD]
  refine ValidRelaxedLayers.toMDDWith_width_le _ _ _ fun i ↦ ?_
  dsimp only [mwispPartialObjRelaxedLayers]; by_cases hlt : i.1 < n
  · rw [dite_eq_left hlt]; exact hcard i.1 (Nat.le_of_lt hlt)
  · rw [dite_eq_right hlt, Finset.card_singleton]; exact hW

/-- Dual upper bound on `G.maxIndepSetWeight w` from `mwispPartialObjRelaxedMDD`. -/
theorem mwispPartialObjRelaxedMDD_shortestValue_le {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) :
    (mwispPartialObjRelaxedMDD G w σ W).shortestValue ≤
      ((OrderDual.toDual (G.maxIndepSetWeight w) : ℕᵒᵈ) : WithTop ℕᵒᵈ) :=
  (isRelaxed_dual_bound (mwispPartialObjRelaxedMDD_isRelaxed G w σ W)).2.1.trans_eq
    (mwisp_probOptVal_eq_toDual_maxIndepSetWeight G w σ)

/-- Restricted `MDD` compiled top-down with `sortObjRestrict W score`. -/
@[expose] noncomputable def mwispSortObjRestrictedMDD {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) :
    MDD n Bool ℕᵒᵈ := (mwispDP G w σ).restrictMDD W (fun _ ↦ sortObjRestrict W score)

/-- `mwispSortObjRestrictedMDD` is a restricted MDD for MWISP. -/
theorem mwispSortObjRestrictedMDD_isRestricted {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) :
    (mwispSortObjRestrictedMDD G w σ W score).IsRestricted
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) := by
  rw [← mwispDP_feasibleSet_eq G w σ, ← mwispDP_objectiveFn_eq G w σ]
  exact (mwispDP G w σ).restrictMDD_isRestricted W (fun _ ↦ sortObjRestrict W score)

/-- Width bound for `mwispSortObjRestrictedMDD` (`1 ≤ W`). -/
theorem mwispSortObjRestrictedMDD_width_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW : 1 ≤ W) (score : Finset V → ℕ) :
    (mwispSortObjRestrictedMDD G w σ W score).width ≤ W :=
  (mwispDP G w σ).restrictMDD_width_le hW _ (fun _ L ↦ card_sortObjRestrict_le W score L)

/-- Primal lower bound on `G.maxIndepSetWeight w` from `mwispSortObjRestrictedMDD`
(in `WithTop ℕᵒᵈ`, `toDual OPT ≤ shortestValue`). -/
theorem mwispSortObjRestrictedMDD_dual_bound {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) :
    ((OrderDual.toDual (G.maxIndepSetWeight w) : ℕᵒᵈ) : WithTop ℕᵒᵈ) ≤
      (mwispSortObjRestrictedMDD G w σ W score).shortestValue :=
  (mwisp_probOptVal_eq_toDual_maxIndepSetWeight G w σ).symm.trans_le
    (isRestricted_primal_bound (mwispSortObjRestrictedMDD_isRestricted G w σ W score)).2
end MWISPSortObjMDD
end SortObj

section WeightSortedRestricted
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Variable ordering `Fin (Fintype.card V) ≃ V` sorting vertices by non-increasing weight
(Section 4, `main.tex:405`). -/
noncomputable def nonIncreasingWeightOrder (w : V → ℕ) : Fin (Fintype.card V) ≃ V :=
  let sorted := (Finset.univ : Finset V).toList.mergeSort (fun u v ↦ decide (w v ≤ w u))
  have hp : sorted.Perm (Finset.univ : Finset V).toList := List.mergeSort_perm _ _
  have hlen : sorted.length = Fintype.card V :=
    hp.length_eq.trans ((Finset.length_toList _).trans Finset.card_univ)
  { toFun := fun i ↦ sorted[i.1]'(hlen.symm ▸ i.isLt)
    invFun := fun v ↦ ⟨sorted.idxOf v, hlen ▸ List.idxOf_lt_length_of_mem
      (hp.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v)))⟩
    left_inv := fun i ↦ Fin.ext <| by
      simp [(hp.nodup_iff.mpr (Finset.nodup_toList _)).idxOf_getElem]
    right_inv := fun v ↦ List.getElem_idxOf (List.idxOf_lt_length_of_mem
      (hp.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v)))) }
lemma nonIncreasingWeightOrder_apply (w : V → ℕ) (i : Fin (Fintype.card V)) :
    nonIncreasingWeightOrder w i =
      ((Finset.univ : Finset V).toList.mergeSort (fun u v ↦ decide (w v ≤ w u)))[i.1]'(by
        rw [(List.mergeSort_perm _ _).length_eq, Finset.length_toList, Finset.card_univ]
        exact i.isLt) := by rfl

/-- `nonIncreasingWeightOrder w` arranges vertices in non-increasing weight order. -/
theorem nonIncreasingWeightOrder_antitone (w : V → ℕ) :
    ∀ i j : Fin (Fintype.card V), i ≤ j →
      w (nonIncreasingWeightOrder w j) ≤ w (nonIncreasingWeightOrder w i) := by
  intro i j hij; rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hp : List.Pairwise (fun u v ↦ w v ≤ w u)
        ((Finset.univ : Finset V).toList.mergeSort (fun u v ↦ decide (w v ≤ w u))) :=
      let _ : Std.Total (fun u v : V ↦ w v ≤ w u) := ⟨fun _ _ ↦ le_total _ _⟩
      let _ : IsTrans V (fun u v ↦ w v ≤ w u) := ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁⟩
      List.pairwise_mergeSort' (fun u v ↦ w v ≤ w u) (Finset.univ : Finset V).toList
    rw [nonIncreasingWeightOrder_apply, nonIncreasingWeightOrder_apply]
    exact List.pairwise_iff_getElem.mp hp i.1 j.1 _ _ hlt

/-- Section 4 restricted `MDD` using the non-increasing weight variable ordering
`nonIncreasingWeightOrder w`. -/
@[expose] noncomputable def mwispRestrictedWeightSortedMDD (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (W : ℕ) (score : Finset V → ℕ) :
    MDD (Fintype.card V) Bool ℕᵒᵈ :=
  mwispSortObjRestrictedMDD G w (nonIncreasingWeightOrder w) W score
/-- `mwispRestrictedWeightSortedMDD` is a restricted MDD for MWISP. -/
theorem mwispRestrictedWeightSortedMDD_isRestricted (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (W : ℕ) (score : Finset V → ℕ) :
    (mwispRestrictedWeightSortedMDD G w W score).IsRestricted
      (mwispFeasibleSet G (nonIncreasingWeightOrder w))
      (OrderDual.toDual ∘ mwispObjectiveFn w (nonIncreasingWeightOrder w)) :=
  mwispSortObjRestrictedMDD_isRestricted G w (nonIncreasingWeightOrder w) W score
/-- Width bound for `mwispRestrictedWeightSortedMDD` (`1 ≤ W`). -/
theorem mwispRestrictedWeightSortedMDD_width_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) {W : ℕ} (hW : 1 ≤ W) (score : Finset V → ℕ) :
    (mwispRestrictedWeightSortedMDD G w W score).width ≤ W :=
  mwispSortObjRestrictedMDD_width_le G w (nonIncreasingWeightOrder w) hW score
/-- Primal lower bound on `G.maxIndepSetWeight w` from `mwispRestrictedWeightSortedMDD`. -/
theorem mwispRestrictedWeightSortedMDD_dual_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (W : ℕ) (score : Finset V → ℕ) :
    ((OrderDual.toDual (G.maxIndepSetWeight w) : ℕᵒᵈ) : WithTop ℕᵒᵈ) ≤
      (mwispRestrictedWeightSortedMDD G w W score).shortestValue :=
  mwispSortObjRestrictedMDD_dual_bound G w (nonIncreasingWeightOrder w) W score
end WeightSortedRestricted

/-! ### Reduced Decision Diagrams and State Equivalence for MWISP (Lemma 1) -/

section ReducedMWISP
variable {V : Type*}

/-- Lemma 1: two MWISP states `S` and `S'` are equivalent iff `S = S'`. -/
theorem mwisp_state_equiv_iff (G : SimpleGraph V) (S S' : Finset V) :
    IsMWISPEquivalentStates G S S' ↔ S = S' := by
  rw [isMWISPEquivalentStates_iff]; refine ⟨fun heq ↦ Finset.ext fun v ↦ ?_, by rintro rfl; rfl⟩
  have hs : G.IsIndepSet ({v} : Set V) :=
    (SimpleGraph.isIndepSet_iff _).mpr (Set.pairwise_singleton _ _)
  have hv : ({v} : Finset V) ∈ mwispCompletions G S ↔ ({v} : Finset V) ∈ mwispCompletions G S' :=
    by rw [heq]
  simp only [mem_mwispCompletions_iff, Finset.coe_singleton, Set.singleton_subset_iff,
    Finset.mem_coe] at hv
  exact ⟨fun h ↦ (hv.mp ⟨h, hs⟩).1, fun h ↦ (hv.mpr ⟨h, hs⟩).1⟩

/-- In a reduced MWISP layer, distinct nodes have distinct vertex-subset states. -/
theorem IsReducedMWISPLayer.injective {G : SimpleGraph V} {α : Type*}
    {stateOf : α → Finset V} (hred : IsReducedMWISPLayer G stateOf) :
    Function.Injective stateOf := by
  rw [isReducedMWISPLayer_iff] at hred
  exact fun u v huv ↦ hred u v ((mwisp_state_equiv_iff G _ _).mpr huv)

lemma unfixedVars_def [DecidableEq V] {n : ℕ} (σ : Fin n ≃ V) (m : ℕ) :
    unfixedVars σ m = (Finset.univ.filter (fun j : Fin n ↦ m ≤ j.1)).image σ := rfl

section SuffixEquiv
variable [Fintype V] [DecidableEq V]
private lemma mwispDP_runSuffix_all_false {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (start rem : ℕ) (hsr : start + rem ≤ n) (S : Finset V)
    (y : Fin rem → Bool) (hy : ∀ i, y i = false) :
    ((mwispDP G w σ).runSuffix start rem hsr S y).2.2 := by
  induction rem generalizing start S with
  | zero => rw [DPFormulation.runSuffix_zero]; trivial
  | succ _ ih =>
      rw [DPFormulation.runSuffix_succ]; exact ⟨by
        rw [mem_mwispDP_feasibleActions_iff, hy 0]; exact nofun,
        ih (start + 1) (by omega) _ (fun i ↦ y i.succ) (fun i ↦ hy i.succ)⟩
private lemma mwispDP_runSuffix_singleton_true {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (start rem : ℕ) (hsr : start + rem ≤ n) (S : Finset V)
    (t : Fin rem) : ((mwispDP G w σ).runSuffix start rem hsr S (fun i ↦ decide (i = t))).2.2 ↔
      σ ⟨start + t.1, by omega⟩ ∈ S := by
  induction rem generalizing start S with
  | zero => exact Fin.elim0 t
  | succ rem ih =>
      rw [DPFormulation.runSuffix_succ]; dsimp only; rw [mem_mwispDP_feasibleActions_iff]
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
      · simp only [decide_true, forall_true_left, Fin.val_zero, add_zero]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mwispDP_runSuffix_all_false G w σ _ _ (by omega) _ _
          fun i ↦ decide_eq_false (Fin.succ_ne_zero i)⟩⟩
      · have hseq : (fun i : Fin rem ↦ decide (i.succ = t'.succ)) =
            (fun i : Fin rem ↦ decide (i = t')) := by ext i; simp [Fin.succ_inj]
        simp only [decide_eq_false (Fin.succ_ne_zero t').symm, Bool.false_eq_true,
          IsEmpty.forall_iff, true_and, mwispDP_transition, ↓reduceIte, hseq]
        rw [ih (start + 1) (by omega) (S.erase (σ ⟨start, by omega⟩)) t']
        have hne : σ ⟨start + (t'.1 + 1), by omega⟩ ≠ σ ⟨start, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (σ.injective h); simp at this
        simp only [Fin.val_succ, Finset.mem_erase, add_assoc, Nat.add_comm 1 t'.1]
        exact and_iff_right hne

/-- For states `S, S' ⊆ unfixedVars σ k`, identical suffix feasibility in `mwispDP`
characterizes state equality `S = S'`. -/
theorem mwispDP_suffix_equiv_iff {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) {k : ℕ} (hk : k ≤ n) {S S' : Finset V}
    (hS : S ⊆ unfixedVars σ k) (hS' : S' ⊆ unfixedVars σ k) :
    (∀ y : Fin (n - k) → Bool, ((mwispDP G w σ).runSuffix k (n - k) (by omega) S y).2.2 ↔
      ((mwispDP G w σ).runSuffix k (n - k) (by omega) S' y).2.2) ↔ S = S' := by
  refine ⟨fun heq ↦ Finset.ext fun v ↦ ?_, by rintro rfl _; rfl⟩
  by_cases hv : v ∈ unfixedVars σ k
  · rw [unfixedVars_def, Finset.mem_image] at hv; obtain ⟨j, hj, rfl⟩ := hv
    have hkj : k ≤ j.1 := (Finset.mem_filter.mp hj).2
    let t : Fin (n - k) := ⟨j.1 - k, by omega⟩
    have hy := heq (fun i ↦ decide (i = t))
    rw [mwispDP_runSuffix_singleton_true, mwispDP_runSuffix_singleton_true] at hy
    rwa [show (⟨k + t.1, by omega⟩ : Fin n) = j from Fin.ext (by simp [t]; omega)] at hy
  · exact ⟨fun h ↦ absurd (hS h) hv, fun h ↦ absurd (hS' h) hv⟩

/-- Definition 1 state equivalence `IsEquivalentStatesAt` on `mwispDP` characterizes `S = S'`. -/
theorem mwispDP_isEquivalentStatesAt_iff {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) {k : ℕ} (hk : k ≤ n) {S S' : Finset V}
    (hS : S ⊆ unfixedVars σ k) (hS' : S' ⊆ unfixedVars σ k) :
    (mwispDP G w σ).IsEquivalentStatesAt k hk S S' ↔ S = S' := by
  rw [DPFormulation.isEquivalentStatesAt_iff]; exact mwispDP_suffix_equiv_iff G w σ hk hS hS'
end SuffixEquiv
end ReducedMWISP

/-! ### Bottom-Up and Top-Down Layer Width Bounds (Lemmas 2 & 3) -/

section UnfixedVars
variable {V : Type*} [DecidableEq V]

/-- Cardinality of `unfixedVars σ m` equals `n - m`. -/
theorem card_unfixedVars {n : ℕ} (σ : Fin n ≃ V) (m : ℕ) : (unfixedVars σ m).card = n - m := by
  rw [unfixedVars_def, Finset.card_image_of_injective _ σ.injective, ← Nat.card_Ico m n]
  exact Finset.card_bij (fun (j : Fin n) _ ↦ j.1)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦ ⟨⟨x, (Finset.mem_Ico.mp hx).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hx).1⟩, rfl⟩

/-- General reduced-layer bound (Lemma 2): any reduced MWISP layer `α` whose states lie in
`unfixedVars σ (n - z)` has at most `2 ^ z` nodes. -/
theorem card_le_two_pow_of_isReducedMWISPLayer {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V)
    {α : Type*} [Fintype α] {stateOf : α → Finset V}
    (hred : IsReducedMWISPLayer G stateOf) (z : ℕ) (hz : z ≤ n)
    (hsub : ∀ u : α, stateOf u ⊆ unfixedVars σ (n - z)) : Fintype.card α ≤ 2 ^ z := by
  let f : α → ↥((unfixedVars σ (n - z)).powerset) :=
    fun u ↦ ⟨stateOf u, Finset.mem_powerset.mpr (hsub u)⟩
  calc Fintype.card α ≤ Fintype.card ↥((unfixedVars σ (n - z)).powerset) :=
        Fintype.card_le_of_injective f fun _ _ h ↦ hred.injective (congrArg Subtype.val h)
    _ = 2 ^ (unfixedVars σ (n - z)).card := by rw [Fintype.card_coe, Finset.card_powerset]
    _ = 2 ^ z := by rw [card_unfixedVars]; congr 1; omega
end UnfixedVars

section LayerGrowth
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unrelaxed top-down layer state set for MWISP along variable ordering `σ : Fin n ≃ V`. -/
@[expose] def mwispUnrelaxedLayer {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) : (m : ℕ) → m ≤ n → Finset (Finset V)
  | 0, _ => {Finset.univ}
  | m + 1, hm => (mwispDP G (fun _ ↦ 0) σ).rawNextStates ⟨m, hm⟩
      (mwispUnrelaxedLayer G σ m (Nat.le_of_succ_le hm))

/-- Every unrelaxed MWISP layer is reduced. -/
theorem mwispUnrelaxedLayer_isReduced {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) (m : ℕ) (hm : m ≤ n) :
    IsReducedMWISPLayer G (Subtype.val : ↥(mwispUnrelaxedLayer G σ m hm) → Finset V) := by
  rw [isReducedMWISPLayer_iff]; exact fun u v h ↦ Subtype.ext ((mwisp_state_equiv_iff G _ _).mp h)
private lemma mwispDP_rawNextStates_weight_indep {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (k : Fin n) (L : Finset (Finset V)) :
    (mwispDP G w σ).rawNextStates k L = (mwispDP G (fun _ ↦ 0) σ).rawNextStates k L := by
  ext S'
  rw [RecursiveFormulation.mem_rawNextStates_iff, RecursiveFormulation.mem_rawNextStates_iff]
  simp only [mwispDP_feasibleActions, mwispDP_transition]

/-- `compileTopDownStates` with `id` relaxation coincides with `mwispUnrelaxedLayer` for any
weight function `w`. -/
theorem mwispDP_compileTopDownStates_id_eq {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W m : ℕ) (hm : m ≤ n) :
    (mwispDP G w σ).compileTopDownStates W id m hm = mwispUnrelaxedLayer G σ m hm := by
  induction m with
  | zero => rfl
  | succ m ih => rw [DPFormulation.compileTopDownStates_succ, buildLayerStates_eq, id_eq,
      ite_self, ih (Nat.le_of_succ_le hm), mwispDP_rawNextStates_weight_indep]; rfl
private lemma univ_subset_unfixedVars_zero {n : ℕ} (σ : Fin n ≃ V) :
    Finset.univ ⊆ unfixedVars σ 0 := fun v _ ↦ by
  rw [unfixedVars_def]; exact Finset.mem_image.mpr ⟨σ.symm v, by simp, σ.apply_symm_apply v⟩
private lemma subset_unfixedVars_of_mem_rawNextStates {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {m : ℕ} (hm : m < n)
    {L : Finset (Finset V)} (hL : ∀ S ∈ L, S ⊆ unfixedVars σ m)
    {T : Finset V} (hT : T ∈ (mwispDP G w σ).rawNextStates ⟨m, hm⟩ L) :
    T ⊆ unfixedVars σ (m + 1) := by
  rw [RecursiveFormulation.mem_rawNextStates_iff] at hT
  rcases hT with ⟨S, hS, d, _, rfl⟩; intro v hv
  have hpair : v ≠ σ ⟨m, hm⟩ ∧ v ∈ S := by
    simp only [mwispDP_transition] at hv; cases d <;> simp_all
  have hv_u := hL S hS hpair.2; rw [unfixedVars_def] at hv_u ⊢
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv_u ⊢
  rcases hv_u with ⟨j, hmj, rfl⟩
  exact ⟨j, by have h : j.1 ≠ m := fun h' ↦ hpair.1 (congrArg σ (Fin.ext h')); omega, rfl⟩

/-- Every state in `mwispUnrelaxedLayer G σ m hm` is a subset of `unfixedVars σ m`. -/
theorem subset_unfixedVars_of_mem_mwispUnrelaxedLayer {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (m : ℕ) (hm : m ≤ n)
    {S : Finset V} (hS : S ∈ mwispUnrelaxedLayer G σ m hm) : S ⊆ unfixedVars σ m := by
  induction m generalizing S with
  | zero => exact (Finset.mem_singleton.mp hS) ▸ univ_subset_unfixedVars_zero σ
  | succ _ ih => exact subset_unfixedVars_of_mem_rawNextStates G _ σ hm (fun _ h ↦ ih _ h) hS

/-- Every unrelaxed MWISP layer is reduced (`DPFormulation.IsReducedLayer`). -/
theorem mwispUnrelaxedLayer_isReduced_dp {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (m : ℕ) (hm : m ≤ n) : (mwispDP G w σ).IsReducedLayer m hm
      (Subtype.val : ↥(mwispUnrelaxedLayer G σ m hm) → Finset V) :=
  (DPFormulation.isReducedLayer_iff _ _ _ _).mpr fun u v h ↦ Subtype.ext
    ((mwispDP_isEquivalentStatesAt_iff G w σ hm (subset_unfixedVars_of_mem_mwispUnrelaxedLayer
      G σ m hm u.2) (subset_unfixedVars_of_mem_mwispUnrelaxedLayer G σ m hm v.2)).mp h)

/-- Lemma 2: in bottom-up view (`z ≤ n` steps from the terminal layer),
layer `n - z` of a reduced MWISP decision diagram contains at most `2 ^ z` states. -/
theorem mwisp_layer_card_le_two_pow_bottom_up {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (z : ℕ) (hz : z ≤ n) :
    (mwispUnrelaxedLayer G σ (n - z) (Nat.sub_le n z)).card ≤ 2 ^ z := by
  simpa only [Fintype.card_coe] using
    card_le_two_pow_of_isReducedMWISPLayer G σ (mwispUnrelaxedLayer_isReduced G σ _ _) z hz
      (fun u ↦ subset_unfixedVars_of_mem_mwispUnrelaxedLayer G σ _ _ u.2)

/-- Top-down growth bound (Section 3.3, eq. (1) first inequality): layer `m` contains at most
`2 ^ m` states. -/
theorem mwisp_layer_card_le_two_pow_top_down {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (m : ℕ) (hm : m ≤ n) :
    (mwispUnrelaxedLayer G σ m hm).card ≤ 2 ^ m := by
  induction m with
  | zero => simp [mwispUnrelaxedLayer]
  | succ m ih =>
      exact (DPFormulation.card_rawNextStates_le_two_mul _ _ _).trans
        ((Nat.mul_le_mul_left 2 (ih (Nat.le_of_succ_le hm))).trans_eq Nat.pow_succ'.symm)

/-- General reduced-layer width bound (Lemma 3): any sequence of
distinct-state layers `L m hm ⊆ unfixedVars σ m` starting from `{Finset.univ}` whose width at
most doubles at each step has cardinality at most `2 ^ (n / 2)` at every layer `m ≤ n`. -/
theorem mwisp_subset_layers_card_le_two_pow_half {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V)
    (L : (m : ℕ) → m ≤ n → Finset (Finset V)) (h0 : L 0 (Nat.zero_le n) = {Finset.univ})
    (hstep : ∀ (m : ℕ) (hm : m < n), (L (m + 1) hm).card ≤ 2 * (L m (Nat.le_of_lt hm)).card)
    (hsub : ∀ (m : ℕ) (hm : m ≤ n), ∀ S ∈ L m hm, S ⊆ unfixedVars σ m)
    (m : ℕ) (hm : m ≤ n) : (L m hm).card ≤ 2 ^ (n / 2) := by
  have htd : ∀ (k : ℕ) (hk : k ≤ n), (L k hk).card ≤ 2 ^ k := fun k ↦ by
    induction k with
    | zero =>
        exact fun _ ↦ by
          rw [show L 0 _ = L 0 (Nat.zero_le n) from rfl, h0, Finset.card_singleton]; norm_num
    | succ k ih =>
        exact fun hk ↦ (hstep k hk).trans ((Nat.mul_le_mul_left 2
          (ih (Nat.le_of_succ_le hk))).trans_eq Nat.pow_succ'.symm)
  have hred : IsReducedMWISPLayer G (Subtype.val : ↥(L m hm) → Finset V) := by
    rw [isReducedMWISPLayer_iff]
    exact fun _ _ h ↦ Subtype.ext ((mwisp_state_equiv_iff G _ _).mp h)
  have hbu : (L m hm).card ≤ 2 ^ (n - m) := by
    simpa only [Fintype.card_coe] using card_le_two_pow_of_isReducedMWISPLayer G σ hred (n - m)
      (Nat.sub_le n m) fun u ↦ by rw [Nat.sub_sub_self hm]; exact hsub m hm u.1 u.2
  rcases le_total m (n - m) with _ | _
  exacts [(htd m hm).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    hbu.trans (Nat.pow_le_pow_right (by omega) (by omega))]

/-- Lemma 3: the width of every layer in a MWISP decision diagram on `n`
vertices does not exceed `2 ^ (n / 2)`. -/
theorem mwisp_dd_max_width_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) (m : ℕ) (hm : m ≤ n) :
    (mwispUnrelaxedLayer G σ m hm).card ≤ 2 ^ (n / 2) :=
  mwisp_subset_layers_card_le_two_pow_half G σ (mwispUnrelaxedLayer G σ) rfl
    (fun k hk ↦ DPFormulation.card_rawNextStates_le_two_mul _ ⟨k, hk⟩ _)
    (fun k hk _ hS ↦ subset_unfixedVars_of_mem_mwispUnrelaxedLayer G σ k hk hS) m hm

/-- Width of `(mwispDP G w σ).exactMDD` is at most `2 ^ (n / 2)`. -/
theorem mwispDP_exactMDD_width_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) : (mwispDP G w σ).exactMDD.width ≤ 2 ^ (n / 2) :=
  (mwispDP G w σ).exactMDD_width_le Nat.one_le_two_pow fun m hm ↦ by
    rw [mwispDP_compileTopDownStates_id_eq G w σ _ m (Nat.le_of_lt hm),
      mwispDP_rawNextStates_weight_indep]; exact mwisp_dd_max_width_le G σ (m + 1) hm

/-- Exactness under width bound `2 ^ (n / 2) ≤ W`: top-down compilation with width limit `W`
never triggers relaxation and produces the exact MWISP decision diagram. -/
theorem mwisp_dd_exact_of_two_pow_half_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (hW : 2 ^ (n / 2) ≤ W)
    (relax : Finset (Finset V) → Finset (Finset V)) (m : ℕ) (hm : m ≤ n) :
    (mwispDP G w σ).compileTopDownStates W relax m hm = mwispUnrelaxedLayer G σ m hm := by
  rw [← mwispDP_compileTopDownStates_id_eq G w σ W m hm]
  refine DPFormulation.compileTopDownStates_eq_unrelaxed_of_card_le _ W relax (fun k hk ↦ ?_) m hm
  rw [mwispDP_compileTopDownStates_id_eq G w σ W k (Nat.le_of_lt hk),
    mwispDP_rawNextStates_weight_indep]; exact (mwisp_dd_max_width_le G σ (k + 1) hk).trans hW
private lemma two_pow_half_le_log {n W : ℕ} (hW1 : 1 ≤ W) (hn : n ≤ 2 * Nat.log 2 W + 1) :
    2 ^ (n / 2) ≤ W :=
  (Nat.pow_le_pow_right (by omega) (by omega : n / 2 ≤ Nat.log 2 W)).trans
    (Nat.pow_log_le_self 2 (by omega))

/-- Whenever `n < 2 * Nat.clog 2 W`, the half-depth width bound satisfies `2 ^ (n / 2) < W`. -/
lemma two_pow_half_lt_of_lt_two_mul_clog {n W : ℕ} (hn : n < 2 * Nat.clog 2 W) : 2 ^ (n / 2) < W :=
  by by_contra! hle; have := (Nat.clog_le_iff_le_pow (by decide)).mpr hle; omega

/-- Sharp logarithmic exactness criterion for general `1 ≤ W`: if `n ≤ 2 * Nat.log 2 W + 1`, then
`2 ^ (n / 2) ≤ W` and top-down compilation with width `W` is exact. -/
theorem mwisp_dd_exact_of_le_two_mul_log_add_one {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (hW1 : 1 ≤ W) (hn : n ≤ 2 * Nat.log 2 W + 1)
    (relax : Finset (Finset V) → Finset (Finset V)) (m : ℕ) (hm : m ≤ n) :
    (mwispDP G w σ).compileTopDownStates W relax m hm = mwispUnrelaxedLayer G σ m hm :=
  mwisp_dd_exact_of_two_pow_half_le G w σ W (two_pow_half_le_log hW1 hn) relax m hm
/-- Power-of-two exactness criterion: when `W = 2 ^ k` is a power of `2` and `n ≤ 2 * ⌈log₂ W⌉`
(`n ≤ 2 * Nat.clog 2 W`), top-down compilation with width `W` is exact. -/
theorem mwisp_dd_exact_of_le_two_mul_clog_two_pow {n k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (hn : n ≤ 2 * Nat.clog 2 (2 ^ k))
    (relax : Finset (Finset V) → Finset (Finset V)) (m : ℕ) (hm : m ≤ n) :
    (mwispDP G w σ).compileTopDownStates (2 ^ k) relax m hm = mwispUnrelaxedLayer G σ m hm := by
  refine mwisp_dd_exact_of_two_pow_half_le G w σ (2 ^ k) ?_ relax m hm
  rw [Nat.clog_pow 2 k (by omega)] at hn; exact Nat.pow_le_pow_right (by omega) (by omega)
/-- Strict logarithmic exactness criterion: whenever `n < 2 * Nat.clog 2 W`, `2 ^ (n / 2) < W`
and top-down compilation with width `W` never triggers relaxation. -/
theorem mwisp_dd_exact_of_lt_two_mul_clog {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (hn : n < 2 * Nat.clog 2 W)
    (relax : Finset (Finset V) → Finset (Finset V)) (m : ℕ) (hm : m ≤ n) :
    (mwispDP G w σ).compileTopDownStates W relax m hm = mwispUnrelaxedLayer G σ m hm :=
  mwisp_dd_exact_of_two_pow_half_le G w σ W (two_pow_half_lt_of_lt_two_mul_clog hn).le relax m hm

/-- Width of `(mwispDP G w σ).exactMDD` is at most `W` whenever `1 ≤ W` and
`n ≤ 2 * Nat.log 2 W + 1`. -/
theorem mwispDP_exactMDD_width_le_of_le_two_mul_log_add_one {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW1 : 1 ≤ W)
    (hn : n ≤ 2 * Nat.log 2 W + 1) : (mwispDP G w σ).exactMDD.width ≤ W :=
  (mwispDP_exactMDD_width_le G w σ).trans (two_pow_half_le_log hW1 hn)
/-- Width of `(mwispDP G w σ).exactMDD` is strictly less than `W` whenever
`n < 2 * Nat.clog 2 W`. -/
theorem mwispDP_exactMDD_width_lt_of_lt_two_mul_clog {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hn : n < 2 * Nat.clog 2 W) :
    (mwispDP G w σ).exactMDD.width < W :=
  (mwispDP_exactMDD_width_le G w σ).trans_lt (two_pow_half_lt_of_lt_two_mul_clog hn)
private theorem sortObj_toMDDWith_isExact {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (VRL : ValidRelaxedLayers (mwispDP G w σ))
    (scoreOf : Fin n → Finset V → ℕ) (LOf : Fin n → Finset (Finset V))
    (hcast : ∀ k : Fin n, VRL.layers k.castSucc = LOf k)
    (hsucc : ∀ k : Fin n, k.1 + 1 < n → VRL.layers k.succ =
      sortObjRelax W (scoreOf k) ((mwispDP G w σ).rawNextStates k (LOf k)))
    (hnext : ∀ k : Fin n, ((mwispDP G w σ).rawNextStates k (LOf k)).card ≤ W) :
    (VRL.toMDDWith (fun i s ↦ (VRL.layers i).toList.idxOf s) (fun k t s' ↦ if k.1 + 1 < n then
      sortObjTarget W (scoreOf k) ((mwispDP G w σ).rawNextStates k (LOf k)) t s' else true)).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) := by
  rw [← mwispDP_feasibleSet_eq G w σ, ← mwispDP_objectiveFn_eq G w σ]
  refine ValidRelaxedLayers.isExact_of_eq _ _ _ (fun i ↦ mwisp_idxOf_injOn _)
    (sortObjTarget_stepDom G w σ W scoreOf _) (fun k s hs d hd ↦ ?_) fun k hlt s hs d hd s' _ h ↦ ?_
  · have ht := RecursiveFormulation.mem_rawNextStates_iff.mpr ⟨s, hcast k ▸ hs, d, hd, rfl⟩
    by_cases hlt : k.1 + 1 < n
    · exact ⟨_, by rw [hsucc k hlt, sortObjRelax_of_card_le _ (hnext k)]; exact ht,
        by rw [ite_eq_left hlt, sortObjTarget_eq_decide_of_card_le _ (hnext k) ht,
          decide_eq_true_eq]⟩
    · refine ⟨VRL.terminalState, ?_, by rw [ite_eq_right hlt]⟩
      rw [show k.succ = Fin.last n from Fin.ext (by
        simp only [Fin.val_succ, Fin.val_last]; have := k.isLt; omega), VRL.terminal_eq]
      exact Finset.mem_singleton_self _
  · have ht := RecursiveFormulation.mem_rawNextStates_iff.mpr ⟨s, hcast k ▸ hs, d, hd, rfl⟩
    rw [ite_eq_left hlt, sortObjTarget_eq_decide_of_card_le _ (hnext k) ht,
      decide_eq_true_eq] at h; exact h.symm
private theorem mwispSortObjRelaxedMDD_isExact_of_two_pow_half_le {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hhalf : 2 ^ (n / 2) ≤ W)
    (score : Finset V → ℕ) : (mwispSortObjRelaxedMDD G w σ W score).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  sortObj_toMDDWith_isExact G w σ W _ _ _ (fun _ ↦ rfl)
    (fun k hlt ↦ by rw [mwispSortObjRelaxedLayers_succ G w σ W score hlt,
      buildLayerStates_sortObjRelax]) fun k ↦ by
      rw [mwispSortObjRelaxedLayers_lt G w σ W score k.isLt,
        mwisp_dd_exact_of_two_pow_half_le G w σ W hhalf, mwispDP_rawNextStates_weight_indep]
      exact (mwisp_dd_max_width_le G σ (k.1 + 1) k.isLt).trans hhalf

/-- Exactness of `mwispSortObjRelaxedMDD` whenever `1 ≤ W` and `n ≤ 2 * Nat.log 2 W + 1`. -/
theorem mwispSortObjRelaxedMDD_isExact_of_le_two_mul_log_add_one {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW1 : 1 ≤ W)
    (hn : n ≤ 2 * Nat.log 2 W + 1) (score : Finset V → ℕ) :
    (mwispSortObjRelaxedMDD G w σ W score).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  mwispSortObjRelaxedMDD_isExact_of_two_pow_half_le G w σ (two_pow_half_le_log hW1 hn) score
/-- Exactness of `mwispSortObjRelaxedMDD` whenever `n < 2 * Nat.clog 2 W`. -/
theorem mwispSortObjRelaxedMDD_isExact_of_lt_two_mul_clog {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hn : n < 2 * Nat.clog 2 W)
    (score : Finset V → ℕ) : (mwispSortObjRelaxedMDD G w σ W score).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  mwispSortObjRelaxedMDD_isExact_of_two_pow_half_le G w σ
    (two_pow_half_lt_of_lt_two_mul_clog hn).le score
private lemma mwispPartialObjLayersVal_eq_unrelaxed {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hhalf : 2 ^ (n / 2) ≤ W) : ∀ (m : ℕ) (hm : m ≤ n),
      (mwispPartialObjLayersVal G w σ W m hm).1 = mwispUnrelaxedLayer G σ m hm := fun m ↦ by
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm; rw [mwispPartialObjLayersVal_succ, mwispPartialObjStep_def,
        ih (Nat.le_of_succ_le hm), mwispDP_rawNextStates_weight_indep]
      exact sortObjRelax_of_card_le _ ((mwisp_dd_max_width_le G σ (m + 1) hm).trans hhalf)
private theorem mwispPartialObjRelaxedMDD_isExact_of_two_pow_half_le {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hhalf : 2 ^ (n / 2) ≤ W) :
    (mwispPartialObjRelaxedMDD G w σ W).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  sortObj_toMDDWith_isExact G w σ W _ _ _ (mwispPartialObjRelaxedLayers_castSucc G w σ W)
    (fun _ hlt ↦ mwispPartialObjRelaxedLayers_succ G w σ W hlt) fun k ↦ by
      rw [mwispPartialObjLayersVal_eq_unrelaxed G w σ hhalf k.1 (Nat.le_of_lt k.isLt),
        mwispDP_rawNextStates_weight_indep]
      exact (mwisp_dd_max_width_le G σ (k.1 + 1) k.isLt).trans hhalf

/-- Exactness of `mwispPartialObjRelaxedMDD` whenever `1 ≤ W` and `n ≤ 2 * Nat.log 2 W + 1`. -/
theorem mwispPartialObjRelaxedMDD_isExact_of_le_two_mul_log_add_one {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW1 : 1 ≤ W)
    (hn : n ≤ 2 * Nat.log 2 W + 1) : (mwispPartialObjRelaxedMDD G w σ W).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  mwispPartialObjRelaxedMDD_isExact_of_two_pow_half_le G w σ (two_pow_half_le_log hW1 hn)
/-- Exactness of `mwispPartialObjRelaxedMDD` whenever `n < 2 * Nat.clog 2 W`. -/
theorem mwispPartialObjRelaxedMDD_isExact_of_lt_two_mul_clog {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hn : n < 2 * Nat.clog 2 W) :
    (mwispPartialObjRelaxedMDD G w σ W).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  mwispPartialObjRelaxedMDD_isExact_of_two_pow_half_le G w σ
    (two_pow_half_lt_of_lt_two_mul_clog hn).le
private theorem mwispSortObjRestrictedMDD_isExact_of_two_pow_half_le {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hhalf : 2 ^ (n / 2) ≤ W)
    (score : Finset V → ℕ) : (mwispSortObjRestrictedMDD G w σ W score).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) := by
  rw [← mwispDP_feasibleSet_eq G w σ, ← mwispDP_objectiveFn_eq G w σ]
  refine (mwispDP G w σ).restrictMDD_isExact_of_card_le W (fun _ ↦ sortObjRestrict W score)
    fun m hm ↦ ?_
  rw [mwispDP_compileTopDownStates_id_eq G w σ W m (Nat.le_of_lt (Nat.lt_of_succ_lt hm)),
    mwispDP_rawNextStates_weight_indep]
  exact (mwisp_dd_max_width_le G σ (m + 1) (Nat.lt_of_succ_lt hm)).trans hhalf

/-- Exactness of `mwispSortObjRestrictedMDD` whenever `1 ≤ W` and
`n ≤ 2 * Nat.log 2 W + 1`. -/
theorem mwispSortObjRestrictedMDD_isExact_of_le_two_mul_log_add_one {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW1 : 1 ≤ W)
    (hn : n ≤ 2 * Nat.log 2 W + 1) (score : Finset V → ℕ) :
    (mwispSortObjRestrictedMDD G w σ W score).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  mwispSortObjRestrictedMDD_isExact_of_two_pow_half_le G w σ (two_pow_half_le_log hW1 hn) score
/-- Exactness of `mwispSortObjRestrictedMDD` whenever `n < 2 * Nat.clog 2 W`. -/
theorem mwispSortObjRestrictedMDD_isExact_of_lt_two_mul_clog {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hn : n < 2 * Nat.clog 2 W)
    (score : Finset V → ℕ) : (mwispSortObjRestrictedMDD G w σ W score).IsExact
      (mwispFeasibleSet G σ) (OrderDual.toDual ∘ mwispObjectiveFn w σ) :=
  mwispSortObjRestrictedMDD_isExact_of_two_pow_half_le G w σ
    (two_pow_half_lt_of_lt_two_mul_clog hn).le score

/-- Every state at layer `m` of `mwispSortObjRelaxedLayers` is a subset of `unfixedVars σ m.1`
(and equals `∅` at `Fin.last n`). -/
theorem mwispSortObjRelaxedLayers_subset_unfixedVars {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ)
    (m : Fin (n + 1)) {S : Finset V}
    (hS : S ∈ (mwispSortObjRelaxedLayers G w σ W score).layers m) : S ⊆ unfixedVars σ m.1 := by
  have hcomp : ∀ (k : ℕ) (hk : k ≤ n) {T : Finset V},
      T ∈ (mwispDP G w σ).compileTopDownStates W (sortObjRelax W score) k hk →
      T ⊆ unfixedVars σ k := fun k ↦ by
    induction k with
    | zero =>
        intro _ T hT; rw [DPFormulation.compileTopDownStates_zero, Finset.mem_singleton] at hT
        exact hT ▸ univ_subset_unfixedVars_zero σ
    | succ _ ih =>
        intro hk T hT
        rw [DPFormulation.compileTopDownStates_succ, buildLayerStates_sortObjRelax] at hT
        exact subset_of_mem_sortObjRelax_subset W score
          (fun _ hN ↦ subset_unfixedVars_of_mem_rawNextStates G w σ hk (fun _ h ↦ ih _ h) hN) hT
  by_cases hlt : m.1 < n
  · rw [mwispSortObjRelaxedLayers_lt G w σ W score hlt] at hS
    exact hcomp m.1 (Nat.le_of_lt hlt) hS
  · rw [mwispSortObjRelaxedLayers_ge G w σ W score hlt, Finset.mem_singleton] at hS; subst hS
    split_ifs with hn; exacts [fun v _ ↦ Fin.elim0 (hn ▸ σ.symm v), Finset.empty_subset _]

/-- At the terminal layer `Fin.last n`, every state in `mwispSortObjRelaxedLayers` is `∅`. -/
theorem mwispSortObjRelaxedLayers_last_eq_empty {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ)
    {S : Finset V}
    (hS : S ∈ (mwispSortObjRelaxedLayers G w σ W score).layers (Fin.last n)) : S = ∅ :=
  Finset.subset_empty.mp ((mwispSortObjRelaxedLayers_subset_unfixedVars G w σ W score
    (Fin.last n) hS).trans fun _ hv ↦ by
      rw [Fin.val_last, unfixedVars_def, Finset.mem_image] at hv
      rcases hv with ⟨j, hj, _⟩; rw [Finset.mem_filter] at hj; have := j.isLt; omega)
private lemma mwisp_dp_layers_card_le_two_pow_half {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (F : (m : ℕ) → m ≤ n → Finset (Finset V))
    (h0 : F 0 (Nat.zero_le n) = {Finset.univ})
    (hstep : ∀ (m : ℕ) (hm : m + 1 < n), (F (m + 1) (Nat.le_of_lt hm)).card ≤
      ((mwispDP G w σ).rawNextStates ⟨m, Nat.lt_of_succ_lt hm⟩
        (F m (Nat.le_of_lt (Nat.lt_of_succ_lt hm)))).card)
    (hsub : ∀ (m : ℕ) (hm : m ≤ n), m < n → ∀ S ∈ F m hm, S ⊆ unfixedVars σ m)
    (m : ℕ) (hm : m ≤ n) (hlt : m < n) : (F m hm).card ≤ 2 ^ (n / 2) := by
  let L : (k : ℕ) → k ≤ n → Finset (Finset V) := fun k hk ↦ if k < n then F k hk else ∅
  have hres := mwisp_subset_layers_card_le_two_pow_half G σ L
    (by dsimp only [L]; rw [ite_eq_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt), h0])
    (fun k hk ↦ by
      dsimp only [L]; rw [ite_eq_left hk]; by_cases hlt' : k + 1 < n
      · rw [ite_eq_left hlt']
        exact (hstep k hlt').trans (DPFormulation.card_rawNextStates_le_two_mul _ ⟨k, hk⟩ _)
      · rw [ite_eq_right hlt', Finset.card_empty]; exact Nat.zero_le _)
    (fun k hk S hS ↦ by
      dsimp only [L] at hS; by_cases hk' : k < n
      · rw [ite_eq_left hk'] at hS; exact hsub k hk hk' S hS
      · rw [ite_eq_right hk'] at hS; simp at hS) m hm
  dsimp only [L] at hres; rwa [ite_eq_left hlt] at hres

/-- Lemma 2/3 width bound for `mwispSortObjRelaxedMDD` (`1 ≤ W`): `width ≤ 2 ^ (n / 2)`. -/
theorem mwispSortObjRelaxedMDD_width_le_two_pow_half {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW : 1 ≤ W)
    (score : Finset V → ℕ) : (mwispSortObjRelaxedMDD G w σ W score).width ≤ 2 ^ (n / 2) := by
  dsimp only [mwispSortObjRelaxedMDD]; refine ValidRelaxedLayers.toMDDWith_width_le _ _ _ fun i ↦ ?_
  by_cases hlt : i.1 < n
  · refine mwisp_dp_layers_card_le_two_pow_half G w σ
      (fun m hm ↦ (mwispSortObjRelaxedLayers G w σ W score).layers ⟨m, Nat.lt_succ_of_le hm⟩)
      (mwispSortObjRelaxedLayers G w σ W score).root_eq (fun m hm ↦ ?_)
      (fun m hm _ _ hS ↦ mwispSortObjRelaxedLayers_subset_unfixedVars G w σ W score
        ⟨m, Nat.lt_succ_of_le hm⟩ hS) i.1 (Nat.le_of_lt_succ i.isLt) hlt
    change ((mwispSortObjRelaxedLayers G w σ W score).layers
      (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n).succ).card ≤ _
    rw [mwispSortObjRelaxedLayers_succ G w σ W score hm, buildLayerStates_eq]; split_ifs with hgt
    exacts [(card_sortObjRelax_le hW score _).trans (le_of_lt hgt), le_rfl]
  · rw [show i = Fin.last n from Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega),
      (mwispSortObjRelaxedLayers G w σ W score).terminal_eq, Finset.card_singleton]
    exact Nat.one_le_two_pow
private lemma restrictLayers_succ {n : ℕ} {State R : Type*} (dp : DPFormulation n State R)
    [DecidableEq State] (W : ℕ) (restrict : Fin n → Finset State → Finset State)
    {m : ℕ} (hm : m + 1 ≤ n) :
    dp.restrictLayers W restrict (m + 1) hm = if m + 1 < n then
      let next := dp.rawNextStates ⟨m, hm⟩ (dp.restrictLayers W restrict m (Nat.le_of_succ_le hm))
      if W < next.card then restrict ⟨m, hm⟩ next else next else {dp.initState} := by rfl
private lemma restrictMDD_nodes {n : ℕ} {State R : Type*} (dp : DPFormulation n State R)
    [DecidableEq State] (W : ℕ) (restrict : Fin n → Finset State → Finset State)
    (i : Fin (n + 1)) : (dp.restrictMDD W restrict).nodes i =
      (dp.restrictLayers W restrict i.1 (Nat.le_of_lt_succ i.isLt)).image (fun s ↦
        (dp.restrictLayers W restrict i.1 (Nat.le_of_lt_succ i.isLt)).toList.idxOf s) := rfl

/-- Lemma 2/3 width bound for `mwispSortObjRestrictedMDD`: `width ≤ 2 ^ (n / 2)`. -/
theorem mwispSortObjRestrictedMDD_width_le_two_pow_half {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ) (score : Finset V → ℕ) :
    (mwispSortObjRestrictedMDD G w σ W score).width ≤ 2 ^ (n / 2) := by
  rw [mwispSortObjRestrictedMDD, MDD.width_def]; refine Finset.sup_le fun i _ ↦ ?_
  rw [MDD.layerWidth_def, restrictMDD_nodes]
  refine Finset.card_image_le.trans ?_; by_cases hlt : i.1 < n
  · refine mwisp_dp_layers_card_le_two_pow_half G w σ
      ((mwispDP G w σ).restrictLayers W (fun _ ↦ sortObjRestrict W score)) rfl
      (fun m hm ↦ ?_) (fun m ↦ ?_) i.1 (Nat.le_of_lt_succ i.isLt) hlt
    · rw [restrictLayers_succ, ite_eq_left hm]; dsimp only; split_ifs with hgt
      exacts [(card_sortObjRestrict_le W score _).trans (le_of_lt hgt), le_rfl]
    · induction m with
      | zero =>
          intro _ _ S hS; change S ∈ {(mwispDP G w σ).initState} at hS
          rw [Finset.mem_singleton, mwispDP_initState] at hS
          exact hS ▸ univ_subset_unfixedVars_zero σ
      | succ k ih =>
          intro hm hm' S hS; rw [restrictLayers_succ, ite_eq_left hm'] at hS; dsimp only at hS
          refine subset_unfixedVars_of_mem_rawNextStates G w σ hm (fun _ hT ↦
            ih (Nat.le_of_succ_le hm) (Nat.lt_of_succ_lt hm') _ hT) ?_
          split_ifs at hS with hgt
          · rw [sortObjRestrict_def, ite_eq_right (Nat.not_le.mpr hgt), List.mem_toFinset] at hS
            exact Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp
              ((List.take_append_drop W _).symm ▸ List.mem_append.mpr (Or.inl hS)))
          · exact hS
  · have hni : i.1 = n := by have := i.isLt; omega
    have hlast : ∀ (m : ℕ) (hm : m ≤ n), m = n → ((mwispDP G w σ).restrictLayers W
        (fun _ ↦ sortObjRestrict W score) m hm).card = 1 := by
      intro m hm hmn; cases m with
      | zero => exact Finset.card_singleton (mwispDP G w σ).initState
      | succ _ => rw [restrictLayers_succ, ite_eq_right (by omega), Finset.card_singleton]
    rw [hlast i.1 (Nat.le_of_lt_succ i.isLt) hni]; exact Nat.one_le_two_pow

/-- Every state in `(mwispPartialObjLayersVal G w σ W m hm).1` lies in `unfixedVars σ m`. -/
theorem mwispPartialObjLayersVal_subset_unfixedVars {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W m : ℕ) (hm : m ≤ n) {S : Finset V}
    (hS : S ∈ (mwispPartialObjLayersVal G w σ W m hm).1) : S ⊆ unfixedVars σ m := by
  induction m generalizing S with
  | zero => exact (Finset.mem_singleton.mp hS) ▸ univ_subset_unfixedVars_zero σ
  | succ _ ih =>
      rw [mwispPartialObjLayersVal_succ, mwispPartialObjStep_def] at hS
      exact subset_of_mem_sortObjRelax_subset W _ (fun _ hN ↦
        subset_unfixedVars_of_mem_rawNextStates G w σ hm (fun _ hT ↦ ih _ hT) hN) hS

/-- Lemma 2/3 width bound for `mwispPartialObjRelaxedMDD` (`1 ≤ W`): `width ≤ 2 ^ (n / 2)`. -/
theorem mwispPartialObjRelaxedMDD_width_le_two_pow_half {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) {W : ℕ} (hW : 1 ≤ W) :
    (mwispPartialObjRelaxedMDD G w σ W).width ≤ 2 ^ (n / 2) := by
  dsimp only [mwispPartialObjRelaxedMDD]; refine ValidRelaxedLayers.toMDDWith_width_le _ _ _ ?_
  intro i; dsimp only [mwispPartialObjRelaxedLayers]; by_cases hlt : i.1 < n
  · rw [dite_eq_left hlt]; refine mwisp_dp_layers_card_le_two_pow_half G w σ
      (fun m hm ↦ (mwispPartialObjLayersVal G w σ W m hm).1) rfl (fun m hm ↦ ?_)
      (fun m hm _ _ hS ↦ mwispPartialObjLayersVal_subset_unfixedVars G w σ W m hm hS)
      i.1 (Nat.le_of_lt_succ i.isLt) hlt
    rw [mwispPartialObjLayersVal_succ, mwispPartialObjStep_def]
    rcases le_or_gt ((mwispDP G w σ).rawNextStates ⟨m, _⟩ _).card W with h | h
    exacts [by rw [sortObjRelax_of_card_le _ h], (card_sortObjRelax_le hW _ _).trans h.le]
  · rw [dite_eq_right hlt, Finset.card_singleton]; exact Nat.one_le_two_pow
end LayerGrowth

end Papers.arxiv_2512_15198
