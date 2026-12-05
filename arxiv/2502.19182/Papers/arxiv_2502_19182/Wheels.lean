module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S,
   "Erd\H{o}s Conjecture and AR-Labeling", arXiv:2502.19182 (v1), https://arxiv.org/abs/2502.19182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19182.Bounds
public import PaperLib.Combinatorics.FailedZeroForcing.Products

import PaperLib.Combinatorics.Additive.SumDistinctBitmask
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# $AR$-Index and Characterization of Wheel Graphs

Formalizes the wheel-graph theorem and corollary of Arun J Manattu and Aparna Lakshmanan S,
*Erdős Conjecture and $AR$-Labeling* (`arXiv:2502.19182v1`), stated on the canonical wheel graph
carrier `SimpleGraph.wheelGraph (n - 1)` on `Option (Fin (n - 1))` (hub `none` and $(n - 1)$-cycle
`some i`) under standard Lean axioms:

* `card_edgeFinset_wheelGraph`, `maxDegree_wheelGraph`: exact edge count `2 * k` and maximum
  degree `k` of `SimpleGraph.wheelGraph k` for `3 ≤ k`.
* `isARGraph_wheelGraph_three`, `isARGraph_wheelGraph_four`, `arIndex_wheelGraph_five`,
  `arIndex_wheelGraph_six`: certified $AR$-labelings for $W_4$, $W_5$, $W_6$, and $W_7$ via
  `Nat.checkListSD`.
* `arIndex_wheelGraph`, `arIndex_wheelGraph_pred`: $ARI(W_n) = ES(n - 1)$ for all $n > 5$, proved
  for $n \ge 8$ using the Erdős–Moser growth bound $6(n-1) < ES(n-1)$, optimal spoke labeling from
  $ES(n-1)$, and two-case rim greedy labeling via the degree-3 criterion.
* `isARGraph_wheelGraph_iff`, `isARGraph_wheelGraph_pred_iff`: the only $AR$-wheels are $W_4$ and
  $W_5$.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-level errata).
-/

public section

namespace Papers.arxiv_2502_19182

open SimpleGraph Finset

section WheelStructure

private lemma fin_one_val_eq_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (1 : Fin k).val = 1 := by
  change (Fin.ofNat k 1).val = 1
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

private lemma fin_add_one_ne_self {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    i + 1 ≠ i := by
  intro h
  have h0 : (1 : Fin k) = 0 := add_eq_left.mp h
  have hv := congrArg Fin.val h0
  rw [fin_one_val_eq_one hk, Fin.val_zero] at hv
  omega

private lemma fin_sub_one_ne_self {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    i - 1 ≠ i := by
  intro h
  have h1 : i = i + 1 := eq_add_of_sub_eq h
  exact fin_add_one_ne_self hk i h1.symm

private lemma fin_sub_one_ne_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    i - 1 ≠ i + 1 := by
  intro h
  have h1 : i = i + (1 + 1) := by rw [← add_assoc]; exact eq_add_of_sub_eq h
  have h0 : (1 + 1 : Fin k) = 0 := left_eq_add.mp h1
  have hv := congrArg Fin.val h0
  rw [Fin.val_add, fin_one_val_eq_one hk, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma cycleGraph_adj_iff_of_three_le {k : ℕ} [NeZero k] (hk : 3 ≤ k) {i j : Fin k} :
    (SimpleGraph.cycleGraph k).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  have h1 : (1 : Fin k).val = 1 := fin_one_val_eq_one hk
  rw [SimpleGraph.cycleGraph_adj']
  have hsub1 : (i - j).val = 1 ↔ i = j + 1 := by
    rw [← h1, ← Fin.ext_iff, sub_eq_iff_eq_add, add_comm 1 j]
  have hsub2 : (j - i).val = 1 ↔ j = i + 1 := by
    rw [← h1, ← Fin.ext_iff, sub_eq_iff_eq_add, add_comm 1 i]
  rw [hsub1, hsub2, or_comm]

private def wheelGraphEdgeToFun (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    Fin k ⊕ Fin k → (SimpleGraph.wheelGraph k).edgeSet
  | .inl i => ⟨s(none, some i), SimpleGraph.wheelGraph_adj_none_some k i⟩
  | .inr i => ⟨s(some i, some (i + 1)),
      (SimpleGraph.wheelGraph_adj_some_some k i (i + 1)).2
        ((cycleGraph_adj_iff_of_three_le hk).2 (Or.inl rfl))⟩

private lemma wheelGraphEdgeToFun_bijective (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    Function.Bijective (wheelGraphEdgeToFun k hk) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    have hval : (wheelGraphEdgeToFun k hk a).1 = (wheelGraphEdgeToFun k hk b).1 :=
      congrArg Subtype.val h
    rcases a with i | i <;> rcases b with j | j
    · simp only [wheelGraphEdgeToFun, Sym2.eq_iff] at hval
      rcases hval with ⟨_, hij⟩ | ⟨hnone, _⟩
      · exact congrArg Sum.inl (Option.some.inj hij)
      · cases hnone
    · simp only [wheelGraphEdgeToFun] at hval
      have hmem : (none : Option (Fin k)) ∈ s(some j, some (j + 1)) := by
        rw [← hval]
        exact Sym2.mem_mk_left _ _
      simp at hmem
    · simp only [wheelGraphEdgeToFun] at hval
      have hmem : (none : Option (Fin k)) ∈ s(some i, some (i + 1)) := by
        rw [hval]
        exact Sym2.mem_mk_left _ _
      simp at hmem
    · simp only [wheelGraphEdgeToFun, Sym2.eq_iff] at hval
      rcases hval with ⟨hij, _⟩ | ⟨h1, h2⟩
      · exact congrArg Sum.inr (Option.some.inj hij)
      · have hij1 : i = j + 1 := Option.some.inj h1
        have hij2 : i + 1 = j := Option.some.inj h2
        have hsub : j - 1 = j + 1 := sub_eq_iff_eq_add.mpr (by rw [← hij1, ← hij2])
        exact False.elim (fin_sub_one_ne_add_one hk j hsub)
  · rintro ⟨⟨u, v⟩, huv⟩
    rcases u with _ | i <;> rcases v with _ | j
    · exact False.elim (SimpleGraph.wheelGraph_adj_none_none k huv)
    · exact ⟨.inl j, Subtype.ext rfl⟩
    · exact ⟨.inl i, Subtype.ext Sym2.eq_swap⟩
    · rw [SimpleGraph.mem_edgeSet, SimpleGraph.wheelGraph_adj_some_some,
        cycleGraph_adj_iff_of_three_le hk] at huv
      rcases huv with rfl | rfl
      · exact ⟨.inr i, Subtype.ext rfl⟩
      · exact ⟨.inr j, Subtype.ext Sym2.eq_swap⟩

private noncomputable def wheelGraphEdgeEquiv (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    Fin k ⊕ Fin k ≃ (SimpleGraph.wheelGraph k).edgeSet :=
  Equiv.ofBijective (wheelGraphEdgeToFun k hk) (wheelGraphEdgeToFun_bijective k hk)

private noncomputable def spokeEdge (k : ℕ) [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    (SimpleGraph.wheelGraph k).edgeSet :=
  wheelGraphEdgeEquiv k hk (.inl i)

private noncomputable def rimEdge (k : ℕ) [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    (SimpleGraph.wheelGraph k).edgeSet :=
  wheelGraphEdgeEquiv k hk (.inr i)

private lemma spokeEdge_val (k : ℕ) [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    (spokeEdge k hk i).1 = s(none, some i) := by
  rw [spokeEdge, wheelGraphEdgeEquiv, Equiv.ofBijective_apply]
  rfl

private lemma rimEdge_val (k : ℕ) [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    (rimEdge k hk i).1 = s(some i, some (i + 1)) := by
  rw [rimEdge, wheelGraphEdgeEquiv, Equiv.ofBijective_apply]
  rfl

private lemma spokeEdge_ne_rimEdge (k : ℕ) [NeZero k] (hk : 3 ≤ k) (i j : Fin k) :
    spokeEdge k hk i ≠ rimEdge k hk j := by
  intro h
  have h' := (wheelGraphEdgeEquiv k hk).injective h
  cases h'

private lemma rimEdge_injective (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    Function.Injective (rimEdge k hk) := by
  intro i j h
  have h' := (wheelGraphEdgeEquiv k hk).injective h
  exact Sum.inr.inj h'

private lemma spokeEdge_injective (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    Function.Injective (spokeEdge k hk) := by
  intro i j h
  have h' := (wheelGraphEdgeEquiv k hk).injective h
  exact Sum.inl.inj h'

private lemma incidentEdges_wheelGraph_none (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    incidentEdges (SimpleGraph.wheelGraph k) none = Finset.univ.image (spokeEdge k hk) := by
  ext e
  rw [mem_incidentEdges, Finset.mem_image]
  constructor
  · intro he
    obtain ⟨x, rfl⟩ := (wheelGraphEdgeEquiv k hk).surjective e
    cases x with
    | inl i => exact ⟨i, Finset.mem_univ i, rfl⟩
    | inr i =>
      change (none : Option (Fin k)) ∈ (rimEdge k hk i).1 at he
      rw [rimEdge_val] at he
      simp at he
  · rintro ⟨i, _, rfl⟩
    rw [spokeEdge_val]
    exact Sym2.mem_mk_left _ _

private lemma incidentEdges_wheelGraph_some (k : ℕ) [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    incidentEdges (SimpleGraph.wheelGraph k) (some i) =
      {spokeEdge k hk i, rimEdge k hk (i - 1), rimEdge k hk i} := by
  ext e
  rw [mem_incidentEdges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro he
    obtain ⟨x, rfl⟩ := (wheelGraphEdgeEquiv k hk).surjective e
    cases x with
    | inl j =>
      change some i ∈ (spokeEdge k hk j).1 at he
      rw [spokeEdge_val, Sym2.mem_iff] at he
      rcases he with h | h
      · cases h
      · exact Or.inl (congrArg (spokeEdge k hk) (Option.some.inj h).symm)
    | inr j =>
      change some i ∈ (rimEdge k hk j).1 at he
      rw [rimEdge_val, Sym2.mem_iff] at he
      rcases he with h | h
      · exact Or.inr (Or.inr (congrArg (rimEdge k hk) (Option.some.inj h).symm))
      · have hij : i = j + 1 := Option.some.inj h
        have hj : j = i - 1 := eq_sub_of_add_eq hij.symm
        exact Or.inr (Or.inl (congrArg (rimEdge k hk) hj))
  · rintro (rfl | rfl | rfl)
    · rw [spokeEdge_val]
      exact Sym2.mem_mk_right _ _
    · rw [rimEdge_val, sub_add_cancel]
      exact Sym2.mem_mk_right _ _
    · rw [rimEdge_val]
      exact Sym2.mem_mk_left _ _

/-- The wheel graph `SimpleGraph.wheelGraph k` (`k ≥ 3`) has `2 * k` edges. -/
theorem card_edgeFinset_wheelGraph (k : ℕ) (hk : 3 ≤ k) :
    (SimpleGraph.wheelGraph k).edgeFinset.card = 2 * k := by
  have : NeZero k := ⟨by omega⟩
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (wheelGraphEdgeEquiv k hk),
    Fintype.card_sum, Fintype.card_fin]
  omega

/-- The wheel graph `SimpleGraph.wheelGraph k` (`k ≥ 3`) has maximum degree `k`. -/
theorem maxDegree_wheelGraph (k : ℕ) (hk : 3 ≤ k) :
    (SimpleGraph.wheelGraph k).maxDegree = k := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hdeg_none : (SimpleGraph.wheelGraph k).degree none = k := by
    rw [← card_incidentEdges_eq_degree, incidentEdges_wheelGraph_none k hk,
      Finset.card_image_of_injective _ (spokeEdge_injective k hk), Finset.card_univ,
      Fintype.card_fin]
  have hdeg_some : ∀ i : Fin k, (SimpleGraph.wheelGraph k).degree (some i) = 3 := by
    intro i
    have h12 : spokeEdge k hk i ≠ rimEdge k hk (i - 1) := spokeEdge_ne_rimEdge k hk i (i - 1)
    have h13 : spokeEdge k hk i ≠ rimEdge k hk i := spokeEdge_ne_rimEdge k hk i i
    have h23 : rimEdge k hk (i - 1) ≠ rimEdge k hk i :=
      fun h ↦ fin_sub_one_ne_self hk i (rimEdge_injective k hk h)
    rw [← card_incidentEdges_eq_degree, incidentEdges_wheelGraph_some k hk i,
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  apply le_antisymm
  · refine (SimpleGraph.wheelGraph k).maxDegree_le_of_forall_degree_le k fun v ↦ ?_
    cases v with
    | none => exact hdeg_none.le
    | some i =>
      rw [hdeg_some i]
      exact hk
  · have hle := (SimpleGraph.wheelGraph k).degree_le_maxDegree none
    rwa [hdeg_none] at hle

end WheelStructure

section GeneralWheelLabeling

private noncomputable def wheelLabel (k : ℕ) [NeZero k] (hk : 3 ≤ k) (sp rim : Fin k → ℕ) :
    (SimpleGraph.wheelGraph k).EdgeLabeling ℕ :=
  fun e ↦ match (wheelGraphEdgeEquiv k hk).symm e with
    | .inl i => sp i
    | .inr i => rim i

private lemma wheelLabel_spoke (k : ℕ) [NeZero k] (hk : 3 ≤ k) (sp rim : Fin k → ℕ)
    (i : Fin k) :
    wheelLabel k hk sp rim (spokeEdge k hk i) = sp i := by
  simp [wheelLabel, spokeEdge]

private lemma wheelLabel_rim (k : ℕ) [NeZero k] (hk : 3 ≤ k) (sp rim : Fin k → ℕ) (i : Fin k) :
    wheelLabel k hk sp rim (rimEdge k hk i) = rim i := by
  simp [wheelLabel, rimEdge]

private lemma wheelLabel_injective {k : ℕ} [NeZero k] (hk : 3 ≤ k) {sp rim : Fin k → ℕ}
    (hsp : Function.Injective sp) (hrim : Function.Injective rim)
    (hdisj : ∀ i j : Fin k, sp i ≠ rim j) :
    Function.Injective (wheelLabel k hk sp rim) := by
  intro e₁ e₂ heq
  dsimp only [wheelLabel] at heq
  cases h1 : (wheelGraphEdgeEquiv k hk).symm e₁ with
  | inl i₁ =>
    cases h2 : (wheelGraphEdgeEquiv k hk).symm e₂ with
    | inl i₂ =>
      rw [h1, h2] at heq
      dsimp only at heq
      have hi : i₁ = i₂ := hsp heq
      exact (wheelGraphEdgeEquiv k hk).symm.injective (h1.trans (hi ▸ h2.symm))
    | inr i₂ =>
      rw [h1, h2] at heq
      exact False.elim (hdisj i₁ i₂ heq)
  | inr i₁ =>
    cases h2 : (wheelGraphEdgeEquiv k hk).symm e₂ with
    | inl i₂ =>
      rw [h1, h2] at heq
      exact False.elim (hdisj i₂ i₁ heq.symm)
    | inr i₂ =>
      rw [h1, h2] at heq
      dsimp only at heq
      have hi : i₁ = i₂ := hrim heq
      exact (wheelGraphEdgeEquiv k hk).symm.injective (h1.trans (hi ▸ h2.symm))

private lemma isKBoundedARLabeling_wheelLabel {k M : ℕ} [NeZero k] (hk : 3 ≤ k)
    {sp rim : Fin k → ℕ}
    (hsp_inj : Function.Injective sp) (hrim_inj : Function.Injective rim)
    (hdisj : ∀ i j : Fin k, sp i ≠ rim j)
    (hsp_bnd : ∀ i : Fin k, 1 ≤ sp i ∧ sp i ≤ M)
    (hrim_bnd : ∀ i : Fin k, 1 ≤ rim i ∧ rim i ≤ M)
    (hsp_sd : (Finset.univ.image sp).HasDistinctSubsetSums)
    (htri : ∀ i : Fin k,
      sp i + rim (i - 1) ≠ rim i ∧ Int.natAbs ((sp i : ℤ) - (rim (i - 1) : ℤ)) ≠ rim i) :
    IsKBoundedARLabeling (SimpleGraph.wheelGraph k) M (wheelLabel k hk sp rim) := by
  classical
  have hinj : Function.Injective (wheelLabel k hk sp rim) :=
    wheelLabel_injective hk hsp_inj hrim_inj hdisj
  refine ⟨⟨hinj, fun v ↦ ?_⟩, fun e ↦ ?_⟩
  · cases v with
    | none =>
      rw [isARVertex_iff_hasDistinctSubsetSums_of_injective hinj]
      have himg : (incidentEdges (SimpleGraph.wheelGraph k) none).image
          (fun e ↦ wheelLabel k hk sp rim e) = Finset.univ.image sp := by
        rw [incidentEdges_wheelGraph_none k hk, Finset.image_image]
        refine Finset.image_congr fun i _ ↦ ?_
        exact wheelLabel_spoke k hk sp rim i
      rwa [himg]
    | some i =>
      have h12 : spokeEdge k hk i ≠ rimEdge k hk (i - 1) := spokeEdge_ne_rimEdge k hk i (i - 1)
      have h23 : rimEdge k hk (i - 1) ≠ rimEdge k hk i :=
        fun h ↦ fin_sub_one_ne_self hk i (rimEdge_injective k hk h)
      have h13 : spokeEdge k hk i ≠ rimEdge k hk i := spokeEdge_ne_rimEdge k hk i i
      rw [isARVertex_triple_iff (SimpleGraph.wheelGraph k)
        (incidentEdges_wheelGraph_some k hk i) h12 h23 h13 hinj.injOn
        (by rw [wheelLabel_spoke]; exact (hsp_bnd i).1)
        (by rw [wheelLabel_rim]; exact (hrim_bnd (i - 1)).1)
        (by rw [wheelLabel_rim]; exact (hrim_bnd i).1)]
      rw [wheelLabel_spoke, wheelLabel_rim, wheelLabel_rim]
      exact htri i
  · dsimp only [wheelLabel]
    cases (wheelGraphEdgeEquiv k hk).symm e with
    | inl i => exact hsp_bnd i
    | inr i => exact hrim_bnd i

private lemma isKBoundedARLabeling_wheelLabel_list {k M : ℕ} [NeZero k] (hk : 3 ≤ k)
    (spL rimL : List ℕ) (hsp_len : spL.length = k) (hrim_len : rimL.length = k)
    (hnodup : (spL ++ rimL).Nodup)
    (hbnd : ∀ x ∈ spL ++ rimL, 1 ≤ x ∧ x ≤ M)
    (hsd : Nat.checkListSD 1 spL = true)
    (htri : ∀ i : Fin k,
      spL[i.1]'(by rw [hsp_len]; exact i.2) +
          rimL[(i - 1).1]'(by rw [hrim_len]; exact (i - 1).2) ≠
        rimL[i.1]'(by rw [hrim_len]; exact i.2) ∧
      Int.natAbs ((spL[i.1]'(by rw [hsp_len]; exact i.2) : ℤ) -
        (rimL[(i - 1).1]'(by rw [hrim_len]; exact (i - 1).2) : ℤ)) ≠
        rimL[i.1]'(by rw [hrim_len]; exact i.2)) :
    ∃ f : (SimpleGraph.wheelGraph k).EdgeLabeling ℕ,
      IsKBoundedARLabeling (SimpleGraph.wheelGraph k) M f := by
  let sp : Fin k → ℕ := fun i ↦ spL[i.1]'(by rw [hsp_len]; exact i.2)
  let rim : Fin k → ℕ := fun i ↦ rimL[i.1]'(by rw [hrim_len]; exact i.2)
  obtain ⟨hsp_nd, hrim_nd, hdisjL⟩ := List.nodup_append.1 hnodup
  have hsp_inj : Function.Injective sp := fun i j h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hsp_nd).1 h)
  have hrim_inj : Function.Injective rim := fun i j h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hrim_nd).1 h)
  have hdisj : ∀ i j : Fin k, sp i ≠ rim j := fun i j h ↦
    hdisjL (sp i) (List.getElem_mem _) (rim j) (List.getElem_mem _) h
  have hsp_bnd : ∀ i : Fin k, 1 ≤ sp i ∧ sp i ≤ M := fun i ↦
    hbnd (sp i) (List.mem_append_left _ (List.getElem_mem _))
  have hrim_bnd : ∀ i : Fin k, 1 ≤ rim i ∧ rim i ≤ M := fun i ↦
    hbnd (rim i) (List.mem_append_right _ (List.getElem_mem _))
  have hsp_sd : (Finset.univ.image sp).HasDistinctSubsetSums := by
    have himg : Finset.univ.image sp = spL.toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨i, rfl⟩
        exact List.getElem_mem _
      · intro hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hx
        exact ⟨⟨idx, hsp_len ▸ hidx⟩, rfl⟩
    rw [himg]
    exact (Nat.hasDistinctSubsetSums_of_checkListSD hsd).1
  exact ⟨wheelLabel k hk sp rim,
    isKBoundedARLabeling_wheelLabel hk hsp_inj hrim_inj hdisj hsp_bnd hrim_bnd hsp_sd htri⟩

end GeneralWheelLabeling

section SmallWitnesses

/-- The wheel graph $W_4 = \mathrm{wheelGraph}\,3$ is an $AR$-graph. -/
theorem isARGraph_wheelGraph_three : IsARGraph (SimpleGraph.wheelGraph 3) := by
  rw [isARGraph_iff, card_edgeFinset_wheelGraph 3 (by decide)]
  exact isKBoundedARLabeling_wheelLabel_list (M := 6) (by decide) [6, 5, 4] [3, 1, 2] rfl rfl
    (by decide) (by decide) (by decide) (by decide)

/-- The wheel graph $W_5 = \mathrm{wheelGraph}\,4$ is an $AR$-graph. -/
theorem isARGraph_wheelGraph_four : IsARGraph (SimpleGraph.wheelGraph 4) := by
  rw [isARGraph_iff, card_edgeFinset_wheelGraph 4 (by decide)]
  exact isKBoundedARLabeling_wheelLabel_list (M := 8) (by decide) [6, 4, 8, 1] [3, 2, 7, 5]
    rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- Exact $AR$-index $ARI(W_6) = ES(5) = 13$. -/
theorem arIndex_wheelGraph_five : arIndex (SimpleGraph.wheelGraph 5) = Nat.esSeq 5 := by
  have hup : arIndex (SimpleGraph.wheelGraph 5) ≤ Nat.esSeq 5 := by
    rw [Nat.esSeq_five]
    obtain ⟨f, hf⟩ := isKBoundedARLabeling_wheelLabel_list (M := 13) (by decide)
      [6, 13, 11, 12, 3] [2, 7, 5, 10, 9] rfl rfl (by decide) (by decide) (by decide) (by decide)
    exact arIndex_le hf
  have hlow : Nat.esSeq 5 ≤ arIndex (SimpleGraph.wheelGraph 5) := by
    classical
    have h := esSeq_maxDegree_le_arIndex (SimpleGraph.wheelGraph 5)
    rwa [maxDegree_wheelGraph 5 (by decide)] at h
  exact le_antisymm hup hlow

/-- Exact $AR$-index $ARI(W_7) = ES(6) = 24$. -/
theorem arIndex_wheelGraph_six : arIndex (SimpleGraph.wheelGraph 6) = Nat.esSeq 6 := by
  have hup : arIndex (SimpleGraph.wheelGraph 6) ≤ Nat.esSeq 6 := by
    rw [Nat.esSeq_six]
    obtain ⟨f, hf⟩ := isKBoundedARLabeling_wheelLabel_list (M := 24) (by decide)
      [11, 17, 22, 20, 24, 23] [12, 2, 18, 7, 8, 10] rfl rfl
      (by decide) (by decide) (by decide) (by decide)
    exact arIndex_le hf
  have hlow : Nat.esSeq 6 ≤ arIndex (SimpleGraph.wheelGraph 6) := by
    classical
    have h := esSeq_maxDegree_le_arIndex (SimpleGraph.wheelGraph 6)
    rwa [maxDegree_wheelGraph 6 (by decide)] at h
  exact le_antisymm hup hlow

end SmallWitnesses

section GrowthBounds

private lemma six_mul_sq_add_one_lt_two_pow {k : ℕ} (hk : 9 ≤ k) :
    6 * k ^ 2 + 1 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hstep : 6 * (k + 1) ^ 2 + 1 ≤ 2 * (6 * k ^ 2 + 1) := by
      have hsq : 12 * k + 5 ≤ 6 * k ^ 2 := by
        have h1 : 12 * k + 5 ≤ 6 * 9 * k := by omega
        have h2 : 6 * 9 * k ≤ 6 * k * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left 6 hk)
        have h3 : 6 * k * k = 6 * k ^ 2 := by ring
        omega
      have hexp : 6 * (k + 1) ^ 2 + 1 = 6 * k ^ 2 + 12 * k + 7 := by ring
      omega
    omega

private lemma six_mul_lt_esSeq {k : ℕ} (hk : 7 ≤ k) : 6 * k < Nat.esSeq k := by
  by_cases h7 : k = 7
  · subst h7
    rw [Nat.esSeq_seven]
    decide
  · by_cases h8 : k = 8
    · subst h8
      by_contra hle
      have hle48 : Nat.esSeq 8 ≤ 48 := by omega
      have hem := Nat.four_pow_sub_one_le_three_mul_topSqSum_esSeq 8
      have htop : Nat.topSqSum (Nat.esSeq 8) 8 ≤ Nat.topSqSum 48 8 :=
        Nat.topSqSum_mono_left hle48
      have hnum : 3 * Nat.topSqSum 48 8 < 4 ^ 8 - 1 := by decide
      omega
    · have hk9 : 9 ≤ k := by omega
      have h1 : 6 * k ^ 2 + 1 < 2 ^ k := six_mul_sq_add_one_lt_two_pow hk9
      have h2 : 2 ^ k - 1 ≤ k * Nat.esSeq k := Nat.two_pow_sub_one_le_mul_esSeq k
      have h3 : k * (6 * k) = 6 * k ^ 2 := by ring
      have hmul : k * (6 * k) < k * Nat.esSeq k := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul

private lemma two_mul_lt_esSeq {k : ℕ} (hk : 5 ≤ k) : 2 * k < Nat.esSeq k := by
  by_cases h5 : k = 5
  · subst h5; rw [Nat.esSeq_five]; decide
  · by_cases h6 : k = 6
    · subst h6; rw [Nat.esSeq_six]; decide
    · have h6k := six_mul_lt_esSeq (by omega : 7 ≤ k)
      omega

end GrowthBounds

section GreedyRim

private def RimPartialOK {k : ℕ} [NeZero k] (M : ℕ) (sp rim : Fin k → ℕ)
    (S : Finset (Fin k)) : Prop :=
  (S : Set (Fin k)).InjOn rim ∧
  (∀ i ∈ S, ∀ j : Fin k, rim i ≠ sp j) ∧
  (∀ i ∈ S, 1 ≤ rim i ∧ rim i ≤ M) ∧
  (∀ v : Fin k, v - 1 ∈ S → v ∈ S →
    sp v + rim (v - 1) ≠ rim v ∧ Int.natAbs ((sp v : ℤ) - (rim (v - 1) : ℤ)) ≠ rim v)

private lemma rimPartialOK_empty {k : ℕ} [NeZero k] (M : ℕ) (sp rim : Fin k → ℕ) :
    RimPartialOK M sp rim ∅ := by
  refine ⟨by simp, fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi,
    fun _ hv ↦ by simp at hv⟩

private lemma exists_extend_rimPartial {k : ℕ} [NeZero k] (hk : 3 ≤ k) {M : ℕ}
    (hM : 2 * k + 3 < M) {sp : Fin k → ℕ} {S : Finset (Fin k)} {rim : Fin k → ℕ}
    (hS : RimPartialOK M sp rim S) {j : Fin k} (hj : j ∉ S) :
    ∃ z : ℕ, RimPartialOK M sp (fun i ↦ if i = j then z else rim i) (insert j S) := by
  classical
  let usedSp : Finset ℕ := Finset.univ.image sp
  let usedRim : Finset ℕ := S.image rim
  let forbL : Finset ℕ :=
    if j - 1 ∈ S then {sp j + rim (j - 1), Int.natAbs ((sp j : ℤ) - (rim (j - 1) : ℤ))}
    else ∅
  let forbR : Finset ℕ :=
    if j + 1 ∈ S then
      {sp (j + 1) + rim (j + 1), Int.natAbs ((sp (j + 1) : ℤ) - (rim (j + 1) : ℤ))}
    else ∅
  let bad : Finset ℕ := usedSp ∪ usedRim ∪ forbL ∪ forbR
  have hcard_sp : usedSp.card ≤ k :=
    (Finset.card_image_le).trans (by simp)
  have hcard_S : S.card ≤ k - 1 := by
    have hlt : S.card < (Finset.univ : Finset (Fin k)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun h ↦ hj (h ▸ Finset.mem_univ j))
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  have hcard_rim : usedRim.card ≤ k - 1 := (Finset.card_image_le).trans hcard_S
  have hcard_L : forbL.card ≤ 2 := by
    dsimp only [forbL]
    split_ifs <;> simp [Finset.card_le_two]
  have hcard_R : forbR.card ≤ 2 := by
    dsimp only [forbR]
    split_ifs <;> simp [Finset.card_le_two]
  have hcard_bad : bad.card ≤ 2 * k + 3 := by
    have h1 : bad.card ≤ (usedSp ∪ usedRim ∪ forbL).card + forbR.card := Finset.card_union_le _ _
    have h2 : (usedSp ∪ usedRim ∪ forbL).card ≤ (usedSp ∪ usedRim).card + forbL.card :=
      Finset.card_union_le _ _
    have h3 : (usedSp ∪ usedRim).card ≤ usedSp.card + usedRim.card := Finset.card_union_le _ _
    omega
  have hnot_sub : ¬ Finset.Icc 1 M ⊆ bad := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega
  obtain ⟨z, hz_icc, hz_bad⟩ := Finset.not_subset.1 hnot_sub
  have hz_sp : z ∉ usedSp := fun h ↦ hz_bad (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ h)))
  have hz_rim : z ∉ usedRim := fun h ↦ hz_bad (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ h)))
  have hz_L : z ∉ forbL := fun h ↦ hz_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hz_R : z ∉ forbR := fun h ↦ hz_bad (Finset.mem_union_right _ h)
  let rim' : Fin k → ℕ := fun i ↦ if i = j then z else rim i
  have hrim'_j : rim' j = z := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hrim'_ne : ∀ {x : Fin k}, x ≠ j → rim' x = rim x :=
    fun h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h
  suffices h : RimPartialOK M sp rim' (insert j S) from ⟨z, h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | haS <;> rcases hb with rfl | hbS
    · rfl
    · have hne : b ≠ a := fun h ↦ hj (h ▸ hbS)
      rw [hrim'_j, hrim'_ne hne] at heq
      exact False.elim (hz_rim (heq ▸ Finset.mem_image_of_mem _ hbS))
    · have hne : a ≠ b := fun h ↦ hj (h ▸ haS)
      rw [hrim'_j, hrim'_ne hne] at heq
      exact False.elim (hz_rim (heq.symm ▸ Finset.mem_image_of_mem _ haS))
    · have ha' : a ≠ j := fun h ↦ hj (h ▸ haS)
      have hb' : b ≠ j := fun h ↦ hj (h ▸ hbS)
      rw [hrim'_ne ha', hrim'_ne hb'] at heq
      exact hS.1 haS hbS heq
  · intro i hi u
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hiS
    · rw [hrim'_j]
      intro hzu
      exact hz_sp (Finset.mem_image.2 ⟨u, Finset.mem_univ u, hzu.symm⟩)
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hiS)
      rw [hrim'_ne hne]
      exact hS.2.1 i hiS u
  · intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hiS
    · rw [hrim'_j]
      exact Finset.mem_Icc.1 hz_icc
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hiS)
      rw [hrim'_ne hne]
      exact hS.2.2.1 i hiS
  · intro v hv1 hv2
    rw [Finset.mem_insert] at hv1 hv2
    by_cases hvj : v = j
    · subst hvj
      have hv1ne : v - 1 ≠ v := fin_sub_one_ne_self hk v
      have hv1S : v - 1 ∈ S := hv1.resolve_left hv1ne
      have hforb : forbL =
          {sp v + rim (v - 1), Int.natAbs ((sp v : ℤ) - (rim (v - 1) : ℤ))} :=
        ite_eq_left_iff.mpr fun h ↦ absurd hv1S h
      rw [hforb, Finset.mem_insert, Finset.mem_singleton] at hz_L
      push Not at hz_L
      rw [hrim'_j, hrim'_ne hv1ne]
      exact ⟨hz_L.1.symm, hz_L.2.symm⟩
    · by_cases hv1j : v - 1 = j
      · have hv_eq : v = j + 1 := eq_add_of_sub_eq hv1j
        subst hv_eq
        have hvne : j + 1 ≠ j := fin_add_one_ne_self hk j
        have hvS : j + 1 ∈ S := hv2.resolve_left hvne
        have hforb : forbR =
            {sp (j + 1) + rim (j + 1), Int.natAbs ((sp (j + 1) : ℤ) - (rim (j + 1) : ℤ))} :=
          ite_eq_left_iff.mpr fun h ↦ absurd hvS h
        rw [hforb, Finset.mem_insert, Finset.mem_singleton] at hz_R
        push Not at hz_R
        rw [add_sub_cancel_right, hrim'_j, hrim'_ne hvne]
        rcases hz_R with ⟨hneq1, hneq2⟩
        refine ⟨?_, ?_⟩
        · intro heq
          have h1 : (sp (j + 1) : ℤ) - (rim (j + 1) : ℤ) = -(z : ℤ) := by omega
          have h2 : Int.natAbs ((sp (j + 1) : ℤ) - (rim (j + 1) : ℤ)) = z := by
            rw [h1, Int.natAbs_neg, Int.natAbs_natCast]
          exact hneq2 h2.symm
        · intro heq
          rcases Int.natAbs_eq ((sp (j + 1) : ℤ) - (z : ℤ)) with h | h
          · have hsub : (sp (j + 1) : ℤ) - (rim (j + 1) : ℤ) = (z : ℤ) := by omega
            have h2 : Int.natAbs ((sp (j + 1) : ℤ) - (rim (j + 1) : ℤ)) = z := by
              rw [hsub, Int.natAbs_natCast]
            exact hneq2 h2.symm
          · have hadd : z = sp (j + 1) + rim (j + 1) := by omega
            exact hneq1 hadd
      · have hv1S : v - 1 ∈ S := hv1.resolve_left hv1j
        have hvS : v ∈ S := hv2.resolve_left hvj
        rw [hrim'_ne hv1j, hrim'_ne hvj]
        exact hS.2.2.2 v hv1S hvS

private lemma exists_rimPartial_union {k : ℕ} [NeZero k] (hk : 3 ≤ k) {M : ℕ}
    (hM : 2 * k + 3 < M) {sp : Fin k → ℕ} {S T : Finset (Fin k)} {rim : Fin k → ℕ}
    (hS : RimPartialOK M sp rim S) :
    ∃ rim' : Fin k → ℕ, RimPartialOK M sp rim' (S ∪ T) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨rim, by simpa using hS⟩
  | @insert j T' hj ih =>
    obtain ⟨rim', hrim'⟩ := ih
    by_cases hjS : j ∈ S ∪ T'
    · have hun : S ∪ insert j T' = S ∪ T' := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hx | rfl | hx)
          · exact Or.inl hx
          · exact Finset.mem_union.1 hjS
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      exact ⟨rim', hun ▸ hrim'⟩
    · have hun : S ∪ insert j T' = insert j (S ∪ T') := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      obtain ⟨z, hz⟩ := exists_extend_rimPartial hk hM hrim' hjS
      exact ⟨_, hun ▸ hz⟩

end GreedyRim

section MainTheorems

private lemma arIndex_wheelGraph_ge_seven {k : ℕ} (hk : 7 ≤ k) :
    arIndex (SimpleGraph.wheelGraph k) = Nat.esSeq k := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hM : 2 * k + 3 < Nat.esSeq k := by
    have h6k := six_mul_lt_esSeq hk
    omega
  obtain ⟨A, hAsub, hAcard, hAsd⟩ := Nat.exists_hasDistinctSubsetSums_esSeq k
  let eA : Fin k ≃ A := Fintype.equivOfCardEq (by simp [hAcard])
  let sp : Fin k → ℕ := fun i ↦ (eA i).1
  have hsp_inj : Function.Injective sp := fun i j h ↦ eA.injective (Subtype.ext h)
  have hsp_bnd : ∀ i : Fin k, 1 ≤ sp i ∧ sp i ≤ Nat.esSeq k := fun i ↦
    Finset.mem_Icc.1 (hAsub (eA i).2)
  have hsp_sd : (Finset.univ.image sp).HasDistinctSubsetSums := by
    have himg : Finset.univ.image sp = A := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (eA i).2
      · intro hx
        exact ⟨eA.symm ⟨x, hx⟩, congrArg Subtype.val (eA.apply_symm_apply ⟨x, hx⟩)⟩
    rwa [himg]
  have hrim_full : ∃ rim : Fin k → ℕ, RimPartialOK (Nat.esSeq k) sp rim Finset.univ := by
    have h0 : RimPartialOK (Nat.esSeq k) sp (fun _ ↦ 0) ∅ :=
      rimPartialOK_empty (Nat.esSeq k) sp (fun _ ↦ 0)
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · let M1 : Finset (Fin k) := Finset.univ.filter fun i ↦ i.1 % 2 = 0
      let M2 : Finset (Fin k) := Finset.univ.filter fun i ↦ i.1 % 2 = 1
      obtain ⟨rim1, hrim1⟩ := exists_rimPartial_union (by omega : 3 ≤ k) hM (T := M1) h0
      obtain ⟨rim2, hrim2⟩ := exists_rimPartial_union (by omega : 3 ≤ k) hM (T := M2) hrim1
      have huniv : ∅ ∪ M1 ∪ M2 = (Finset.univ : Finset (Fin k)) := by
        ext i
        simp only [M1, M2, Finset.empty_union, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        omega
      exact ⟨rim2, huniv ▸ hrim2⟩
    · let M1 : Finset (Fin k) := Finset.univ.filter fun i ↦ i.1 % 2 = 0 ∧ i.1 + 1 < k
      let br : Finset (Fin k) := {⟨k - 1, by omega⟩}
      let M2 : Finset (Fin k) := Finset.univ.filter fun i ↦ i.1 % 2 = 1
      obtain ⟨rim1, hrim1⟩ := exists_rimPartial_union (by omega : 3 ≤ k) hM (T := M1) h0
      obtain ⟨rimB, hrimB⟩ := exists_rimPartial_union (by omega : 3 ≤ k) hM (T := br) hrim1
      obtain ⟨rim2, hrim2⟩ := exists_rimPartial_union (by omega : 3 ≤ k) hM (T := M2) hrimB
      have huniv : ∅ ∪ M1 ∪ br ∪ M2 = (Finset.univ : Finset (Fin k)) := by
        ext i
        simp only [M1, br, M2, Finset.empty_union, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, Finset.mem_univ, true_and, iff_true, Fin.ext_iff]
        omega
      exact ⟨rim2, huniv ▸ hrim2⟩
  obtain ⟨rim, hrim_ok⟩ := hrim_full
  have hrim_inj : Function.Injective rim := fun a b h ↦
    hrim_ok.1 (Finset.mem_univ a) (Finset.mem_univ b) h
  have hdisj : ∀ i j : Fin k, sp i ≠ rim j := fun i j h ↦
    hrim_ok.2.1 j (Finset.mem_univ j) i h.symm
  have hrim_bnd : ∀ i : Fin k, 1 ≤ rim i ∧ rim i ≤ Nat.esSeq k := fun i ↦
    hrim_ok.2.2.1 i (Finset.mem_univ i)
  have htri : ∀ i : Fin k,
      sp i + rim (i - 1) ≠ rim i ∧ Int.natAbs ((sp i : ℤ) - (rim (i - 1) : ℤ)) ≠ rim i :=
    fun i ↦ hrim_ok.2.2.2 i (Finset.mem_univ (i - 1)) (Finset.mem_univ i)
  have hup : arIndex (SimpleGraph.wheelGraph k) ≤ Nat.esSeq k :=
    arIndex_le (isKBoundedARLabeling_wheelLabel (by omega : 3 ≤ k) hsp_inj hrim_inj hdisj
      hsp_bnd hrim_bnd hsp_sd htri)
  have hlow : Nat.esSeq k ≤ arIndex (SimpleGraph.wheelGraph k) := by
    have h := esSeq_maxDegree_le_arIndex (SimpleGraph.wheelGraph k)
    rwa [maxDegree_wheelGraph k (by omega)] at h
  exact le_antisymm hup hlow

/-- For every `k ≥ 5`, the $AR$-index of `SimpleGraph.wheelGraph k` equals `Nat.esSeq k`. -/
theorem arIndex_wheelGraph {k : ℕ} (hk : 5 ≤ k) :
    arIndex (SimpleGraph.wheelGraph k) = Nat.esSeq k := by
  by_cases h5 : k = 5
  · subst h5; exact arIndex_wheelGraph_five
  · by_cases h6 : k = 6
    · subst h6; exact arIndex_wheelGraph_six
    · exact arIndex_wheelGraph_ge_seven (by omega)

/-- For every `n > 5`, the $AR$-index of the $n$-vertex wheel graph
`SimpleGraph.wheelGraph (n - 1)` equals `Nat.esSeq (n - 1)`. -/
theorem arIndex_wheelGraph_pred {n : ℕ} (hn : 5 < n) :
    arIndex (SimpleGraph.wheelGraph (n - 1)) = Nat.esSeq (n - 1) :=
  arIndex_wheelGraph (by omega)

/-- For `k ≥ 3`, `SimpleGraph.wheelGraph k` is an $AR$-graph if and only if `k = 3 ∨ k = 4`. -/
theorem isARGraph_wheelGraph_iff {k : ℕ} (hk : 3 ≤ k) :
    IsARGraph (SimpleGraph.wheelGraph k) ↔ k = 3 ∨ k = 4 := by
  constructor
  · intro hG
    by_contra! hne
    have hk5 : 5 ≤ k := by omega
    classical
    refine not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree (SimpleGraph.wheelGraph k) ?_ hG
    rw [card_edgeFinset_wheelGraph k hk, maxDegree_wheelGraph k hk]
    exact two_mul_lt_esSeq hk5
  · rintro (rfl | rfl)
    · exact isARGraph_wheelGraph_three
    · exact isARGraph_wheelGraph_four

/-- For `n ≥ 4`, the $n$-vertex wheel graph `SimpleGraph.wheelGraph (n - 1)` is an $AR$-graph if
and only if `n = 4 ∨ n = 5`. -/
theorem isARGraph_wheelGraph_pred_iff {n : ℕ} (hn : 4 ≤ n) :
    IsARGraph (SimpleGraph.wheelGraph (n - 1)) ↔ n = 4 ∨ n = 5 := by
  have hk : 3 ≤ n - 1 := by omega
  rw [isARGraph_wheelGraph_iff hk]
  omega

end MainTheorems

end Papers.arxiv_2502_19182
