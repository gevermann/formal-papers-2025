module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Prasanna Ramakrishnan,
   "Fair metric distortion for matching with preferences", arXiv:2510.05460,
   https://arxiv.org/abs/2510.05460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05460.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Max-Distortion Lower Bounds and Tree Upper Bound (Section 5, Discussion, and Appendix C)

Formalization of Section 5 (`main.tex:452-497`), the Discussion Conjecture (`main.tex:507-509`),
and Appendix C (`main.tex:688-791`) of *Fair metric distortion for matching with preferences*
(`arXiv:2510.05460`).

## Main results

* `Papers.arxiv_2510_05460.lowerBoundProfile8_maxDistortion_ge_seven`: on the 8-agent tree
  instance `lowerBoundProfile8` (induced by Figure 4), every perfect matching has worst-case
  max-distortion at least `7`.
* `Papers.arxiv_2510_05460.deterministic_maxDistortion_lower_bound`
  (`thm:max-distortion-lower-bounds`, `main.tex:455-457`): for every `n ≥ 8`, every deterministic
  matching mechanism has worst-case max-distortion at least `7`.
* `Papers.arxiv_2510_05460.treeInstance_maxDistortion_le_seven` (`prop:ub-tree`,
  `main.tex:471-496`): for every tree instance satisfying Properties (i) and (ii) and every
  consistent metric `d`, every perfect matching has max-distortion at most `7`.
* `Papers.arxiv_2510_05460.lowerBoundProfile8_maxDistortion_eq_seven`: tightness witness
  showing every perfect matching on `lowerBoundProfile8` has worst-case max-distortion
  *exactly* `7`.
* `Papers.arxiv_2510_05460.fig5_raw_inconsistent_with_fig4`: formalization-note witness
  showing the unedited 15-edge graph of Figure 5 (`main.tex:763-783`) has distance `3` between
  `a_8` and `b_5` vs. distance `1` between `a_8` and `b_8`, contradicting Figure 4 (`13 < 14`).
* `Papers.arxiv_2510_05460.ConstantMaxDistortionConjecture`: statement of the open conjecture
  (`main.tex:507-509`), together with `constantMaxDistortionConjecture_ge_seven`.
-/

public section

namespace Papers.arxiv_2510_05460

open Finset
open scoped ENNReal

/-! ### Proposition 5.2 (`prop:ub-tree`, `main.tex:471-496`) -/

/-- The left/right subtree partition of a tree instance (`main.tex:461-469`) with `n ≥ 4`:
`leftAgents ∪ rightAgents` partitions the `n` agents, `leftItems ∪ rightItems ∪ {rootChild,
rootItem}` partitions the `n` items, and each binary subtree has one fewer internal node (item)
than leaves (agents). -/
structure TreePartition (n : ℕ) where
  /-- Agents (leaves) in the left subtree rooted at `ℓ`. -/
  leftAgents : Finset (Fin n)
  /-- Agents (leaves) in the right subtree rooted at `r`. -/
  rightAgents : Finset (Fin n)
  /-- Items (internal nodes) in the left subtree rooted at `ℓ` (including `ℓ`). -/
  leftItems : Finset (Fin n)
  /-- Items (internal nodes) in the right subtree rooted at `r` (including `r`). -/
  rightItems : Finset (Fin n)
  /-- The binary-tree root item `v`, parent of `ℓ` and `r`. -/
  rootChild : Fin n
  /-- The top root item `u`, parent of `v`. -/
  rootItem : Fin n
  /-- Left and right agent subtrees are disjoint. -/
  agents_disjoint : Disjoint leftAgents rightAgents
  /-- Left and right agent subtrees cover all agents. -/
  agents_union : leftAgents ∪ rightAgents = Finset.univ
  /-- Left and right item subtrees are disjoint. -/
  items_disjoint : Disjoint leftItems rightItems
  /-- `v` is not in the left subtree. -/
  rootChild_notMem_left : rootChild ∉ leftItems
  /-- `v` is not in the right subtree. -/
  rootChild_notMem_right : rootChild ∉ rightItems
  /-- `u` is not in the left subtree. -/
  rootItem_notMem_left : rootItem ∉ leftItems
  /-- `u` is not in the right subtree. -/
  rootItem_notMem_right : rootItem ∉ rightItems
  /-- `v` and `u` are distinct items. -/
  rootChild_ne_rootItem : rootChild ≠ rootItem
  /-- Every item lies in `B_ℓ`, `B_r`, `{v}`, or `{u}`. -/
  items_cover : ∀ b : Fin n,
    b ∈ leftItems ∨ b ∈ rightItems ∨ b = rootChild ∨ b = rootItem
  /-- The left subtree contains at least one item (`ℓ ∈ B_ℓ`). -/
  leftItems_nonempty : leftItems.Nonempty
  /-- The right subtree contains at least one item (`r ∈ B_r`). -/
  rightItems_nonempty : rightItems.Nonempty
  /-- In a binary tree, `|B_ℓ| + 1 = |A_ℓ|`. -/
  card_left : leftItems.card + 1 = leftAgents.card
  /-- In a binary tree, `|B_r| + 1 = |A_r|`. -/
  card_right : rightItems.card + 1 = rightAgents.card

/-- Properties (i) and (ii) of a tree instance (`main.tex:466-469`). -/
structure SatisfiesTreeProps {n : ℕ} (T : TreePartition n) (σ : Profile n) : Prop where
  /-- Property (i) for left-subtree agents: every item in `B_ℓ ∪ {v}` is preferred over `u`. -/
  prop1_left : ∀ a ∈ T.leftAgents, ∀ b : Fin n,
    (b ∈ T.leftItems ∨ b = T.rootChild) → (σ a).symm b ≤ (σ a).symm T.rootItem
  /-- Property (i) for right-subtree agents: every item in `B_r ∪ {v}` is preferred over `u`. -/
  prop1_right : ∀ a ∈ T.rightAgents, ∀ b : Fin n,
    (b ∈ T.rightItems ∨ b = T.rootChild) → (σ a).symm b ≤ (σ a).symm T.rootItem
  /-- Property (ii) for left-subtree agents: every item in `B_ℓ` is preferred over every item
  in `B_r`. -/
  prop2_left : ∀ a ∈ T.leftAgents, ∀ b ∈ T.leftItems, ∀ b' ∈ T.rightItems,
    (σ a).symm b ≤ (σ a).symm b'
  /-- Property (ii) for right-subtree agents: every item in `B_r` is preferred over every item
  in `B_ℓ`. -/
  prop2_right : ∀ a ∈ T.rightAgents, ∀ b' ∈ T.rightItems, ∀ b ∈ T.leftItems,
    (σ a).symm b' ≤ (σ a).symm b

/-- Swapping left and right subtrees of a `TreePartition`. -/
private def TreePartition.swap {n : ℕ} (T : TreePartition n) : TreePartition n where
  leftAgents := T.rightAgents
  rightAgents := T.leftAgents
  leftItems := T.rightItems
  rightItems := T.leftItems
  rootChild := T.rootChild
  rootItem := T.rootItem
  agents_disjoint := T.agents_disjoint.symm
  agents_union := by rw [Finset.union_comm, T.agents_union]
  items_disjoint := T.items_disjoint.symm
  rootChild_notMem_left := T.rootChild_notMem_right
  rootChild_notMem_right := T.rootChild_notMem_left
  rootItem_notMem_left := T.rootItem_notMem_right
  rootItem_notMem_right := T.rootItem_notMem_left
  rootChild_ne_rootItem := T.rootChild_ne_rootItem
  items_cover b := by
    rcases T.items_cover b with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  leftItems_nonempty := T.rightItems_nonempty
  rightItems_nonempty := T.leftItems_nonempty
  card_left := T.card_right
  card_right := T.card_left

private theorem SatisfiesTreeProps.swap {n : ℕ} {T : TreePartition n} {σ : Profile n}
    (h : SatisfiesTreeProps T σ) : SatisfiesTreeProps T.swap σ where
  prop1_left := h.prop1_right
  prop1_right := h.prop1_left
  prop2_left := h.prop2_right
  prop2_right := h.prop2_left

/-- Core lemma for Proposition 5.2 assuming `Mopt.symm u ∈ T.leftAgents`:
every pair of items lies within distance `6 * topKCost 1 d Mopt`. -/
private theorem itemItemDist_le_six_of_left {n : ℕ} (hn : 1 ≤ n)
    (T : TreePartition n) {σ : Profile n} (hT : SatisfiesTreeProps T σ)
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (hd : IsConsistent d σ)
    (Mopt : Equiv.Perm (Fin n)) (haL : Mopt.symm T.rootItem ∈ T.leftAgents)
    (b₁ b₂ : Fin n) :
    itemItemDist d b₁ b₂ ≤ 6 * topKCost 1 d Mopt := by
  let aL : Fin n := Mopt.symm T.rootItem
  have hMaL : Mopt aL = T.rootItem := Mopt.apply_symm_apply T.rootItem
  let O : ℝ := topKCost 1 d Mopt
  have hO_a : ∀ a : Fin n, agentDist d a (Mopt a) ≤ O :=
    fun a ↦ agentDist_le_topKCost_one hn d Mopt a
  have hdu : agentDist d aL T.rootItem ≤ O := by
    rw [← hMaL]; exact hO_a aL
  -- Step 1: Pigeonhole yields `aR ∈ T.rightAgents` with `Mopt aR ∈ B_ℓ ∪ {v}`.
  have hex_aR : ∃ aR ∈ T.rightAgents,
      Mopt aR ∈ T.leftItems ∨ Mopt aR = T.rootChild := by
    by_contra hno
    push Not at hno
    let S : Finset (Fin n) := insert T.rootChild T.leftItems
    have hS_card : S.card = T.leftAgents.card := by
      rw [Finset.card_insert_of_notMem T.rootChild_notMem_left, T.card_left]
    have hsub : S.image Mopt.symm ⊆ T.leftAgents.erase aL := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨b, hbS, rfl⟩
      have hb_or : b ∈ T.leftItems ∨ b = T.rootChild := by
        rw [Finset.mem_insert] at hbS
        exact hbS.symm
      have hne_aL : Mopt.symm b ≠ aL := by
        intro heq
        have hbu : b = T.rootItem := by
          have := congrArg Mopt heq
          simpa [hMaL] using this
        rcases hb_or with hbL | hbv
        · exact T.rootItem_notMem_left (hbu ▸ hbL)
        · exact T.rootChild_ne_rootItem (hbv.symm.trans hbu)
      have ha_mem : Mopt.symm b ∈ T.leftAgents := by
        have hunion : Mopt.symm b ∈ T.leftAgents ∪ T.rightAgents := by
          rw [T.agents_union]; exact Finset.mem_univ _
        rw [Finset.mem_union] at hunion
        rcases hunion with hL | hR
        · exact hL
        · have hnot := hno (Mopt.symm b) hR
          rw [Mopt.apply_symm_apply] at hnot
          rcases hb_or with hbL | hbv
          · exact absurd hbL hnot.1
          · exact absurd hbv hnot.2
      exact Finset.mem_erase.mpr ⟨hne_aL, ha_mem⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Mopt.symm.injective, hS_card,
      Finset.card_erase_of_mem haL] at hcard_le
    have hpos : 0 < T.leftAgents.card := Finset.card_pos.mpr ⟨aL, haL⟩
    omega
  rcases hex_aR with ⟨aR, haR_mem, haR_img⟩
  -- Step 2: Every `b ∈ B_ℓ ∪ {v, u}` has `d(b, Mopt aR) ≤ 2 O`.
  have hdaL_b : ∀ b : Fin n, (b ∈ T.leftItems ∨ b = T.rootChild ∨ b = T.rootItem) →
      agentDist d aL b ≤ O := by
    intro b hb
    rcases hb with hbL | hbv | hbu
    · exact (hd.le_of_rank_le (hT.prop1_left aL haL b (Or.inl hbL))).trans hdu
    · exact (hd.le_of_rank_le (hT.prop1_left aL haL b (Or.inr hbv))).trans hdu
    · rw [hbu]; exact hdu
  have hdaL_MaR : agentDist d aL (Mopt aR) ≤ O :=
    hdaL_b (Mopt aR) (by
      rcases haR_img with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
  have hleft_to_MaR : ∀ b : Fin n, (b ∈ T.leftItems ∨ b = T.rootChild ∨ b = T.rootItem) →
      itemItemDist d b (Mopt aR) ≤ 2 * O := by
    intro b hb
    have htri := itemItemDist_le_add_agent d b aL (Mopt aR)
    have h1 := hdaL_b b hb
    linarith
  -- Step 3: Every `b' ∈ B_r` has `d(aR, b') ≤ 3 O` and `d(b', Mopt aR) ≤ 4 O`.
  obtain ⟨b₀, hb₀⟩ := T.leftItems_nonempty
  have hright_to_aR : ∀ b' ∈ T.rightItems, agentDist d aR b' ≤ 3 * O := by
    intro b' hb'
    have hpref : agentDist d aR b' ≤ agentDist d aR b₀ :=
      hd.le_of_rank_le (hT.prop2_right aR haR_mem b' hb' b₀ hb₀)
    have htri : agentDist d aR b₀ ≤ agentDist d aR (Mopt aR) + itemItemDist d (Mopt aR) b₀ :=
      agentDist_le_add_itemItem d aR (Mopt aR) b₀
    have hcomm : itemItemDist d (Mopt aR) b₀ = itemItemDist d b₀ (Mopt aR) :=
      itemItemDist_comm d (Mopt aR) b₀
    have h1 := hleft_to_MaR b₀ (Or.inl hb₀)
    have h2 := hO_a aR
    linarith
  have hright_to_MaR : ∀ b' ∈ T.rightItems, itemItemDist d b' (Mopt aR) ≤ 4 * O := by
    intro b' hb'
    have htri := itemItemDist_le_add_agent d b' aR (Mopt aR)
    have h1 := hright_to_aR b' hb'
    have h2 := hO_a aR
    linarith
  -- Step 4: Case split on `b₁, b₂ ∈ (B_ℓ ∪ {v, u}) ∪ B_r`.
  have hcase : ∀ b : Fin n,
      (b ∈ T.leftItems ∨ b = T.rootChild ∨ b = T.rootItem) ∨ b ∈ T.rightItems := by
    intro b
    rcases T.items_cover b with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
  have hO_nn : 0 ≤ O := topKCost_nonneg 1 d Mopt
  rcases hcase b₁ with h1 | h1 <;> rcases hcase b₂ with h2 | h2
  · have htri := itemItemDist_triangle d b₁ (Mopt aR) b₂
    rw [itemItemDist_comm d (Mopt aR) b₂] at htri
    linarith [hleft_to_MaR b₁ h1, hleft_to_MaR b₂ h2]
  · have htri := itemItemDist_triangle d b₁ (Mopt aR) b₂
    rw [itemItemDist_comm d (Mopt aR) b₂] at htri
    linarith [hleft_to_MaR b₁ h1, hright_to_MaR b₂ h2]
  · have htri := itemItemDist_triangle d b₁ (Mopt aR) b₂
    rw [itemItemDist_comm d (Mopt aR) b₂] at htri
    linarith [hright_to_MaR b₁ h1, hleft_to_MaR b₂ h2]
  · -- Both `b₁, b₂ ∈ B_r`: route through `aR` for `3 O + 3 O = 6 O`.
    have htri := itemItemDist_le_add_agent d b₁ aR b₂
    linarith [hright_to_aR b₁ h1, hright_to_aR b₂ h2]

/-- **Proposition 5.2 (`prop:ub-tree`, `main.tex:471-496`)**:
for any tree instance satisfying Properties (i) and (ii), any consistent pseudometric `d`,
and any perfect matching `M`, the max-distortion of `M` under `d` is at most `7`. -/
theorem treeInstance_maxDistortion_le_seven {n : ℕ} (T : TreePartition n)
    {σ : Profile n} (hT : SatisfiesTreeProps T σ)
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (hd : IsConsistent d σ)
    (M : Equiv.Perm (Fin n)) :
    topKDistortion 1 M d ≤ 7 := by
  have hn : 1 ≤ n := by
    obtain ⟨b, _⟩ := T.leftItems_nonempty
    exact Fin.pos b
  rw [show (7 : ℝ≥0∞) = ENNReal.ofReal 7 by norm_num, topKDistortion_le_ofReal_iff (by norm_num)]
  obtain ⟨Mopt, hMopt⟩ := exists_optTopKCost 1 d
  rw [← hMopt, topKCost_one_le_iff hn]
  have hitem : ∀ b₁ b₂ : Fin n, itemItemDist d b₁ b₂ ≤ 6 * topKCost 1 d Mopt := by
    have hunion : Mopt.symm T.rootItem ∈ T.leftAgents ∪ T.rightAgents := by
      rw [T.agents_union]; exact Finset.mem_univ _
    rw [Finset.mem_union] at hunion
    rcases hunion with haL | haR
    · exact itemItemDist_le_six_of_left hn T hT hd Mopt haL
    · exact itemItemDist_le_six_of_left hn T.swap hT.swap hd Mopt haR
  intro a
  have htri := agentDist_le_add_itemItem d a (Mopt a) (M a)
  have h1 := agentDist_le_topKCost_one hn d Mopt a
  have h2 := hitem (Mopt a) (M a)
  linarith

/-- Instance-level corollary of Proposition 5.2 (`prop:ub-tree`): every perfect matching on a
tree instance satisfying Properties (i) and (ii) has worst-case max-distortion at most `7`. -/
theorem treeInstance_worstCaseMaxDistortion_le_seven {n : ℕ} (T : TreePartition n)
    {σ : Profile n} (hT : SatisfiesTreeProps T σ) (M : Equiv.Perm (Fin n)) :
    worstCaseTopKDistortion 1 M σ ≤ 7 := by
  rw [worstCaseTopKDistortion_le_iff]
  intro d hd
  exact treeInstance_maxDistortion_le_seven T hT hd M

/-! ### Theorem 5.1 (`thm:max-distortion-lower-bounds`, `main.tex:455-457`, Appendix C) -/

/-- The 8-agent preference profile induced by Figure 4 (`fig:lower-bound-pref`, `main.tex:698-737`),
with opposite tie-breaking on `{b_5, b_7}` for `(a_3, a_4)` and on `{b_1, b_3}` for `(a_7, a_8)`
(0-indexed: `a_1..a_8` are `0..7` and `b_1..b_8` are `0..7`). -/
private def lb8PrefFun (a r : Fin 8) : Fin 8 :=
  match a.val, r.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2 | 0, 4 => 7 | 0, 5 => 5 | 0, 6 => 6 | 0, _ => 4
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 7 | 1, 5 => 5 | 1, 6 => 6 | 1, _ => 4
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 0 | 2, 4 => 7 | 2, 5 => 5 | 2, 6 => 4 | 2, _ => 6
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 7 | 3, 5 => 5 | 3, 6 => 6 | 3, _ => 4
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 3 | 4, 3 => 6 | 4, 4 => 7 | 4, 5 => 1 | 4, 6 => 2 | 4, _ => 0
  | 5, 0 => 4 | 5, 1 => 5 | 5, 2 => 3 | 5, 3 => 6 | 5, 4 => 7 | 5, 5 => 1 | 5, 6 => 2 | 5, _ => 0
  | 6, 0 => 6 | 6, 1 => 5 | 6, 2 => 3 | 6, 3 => 4 | 6, 4 => 7 | 6, 5 => 1 | 6, 6 => 0 | 6, _ => 2
  | _, 0 => 6 | _, 1 => 5 | _, 2 => 3 | _, 3 => 4 | _, 4 => 7 | _, 5 => 1 | _, 6 => 2 | _, _ => 0

private def lb8RankFun (a b : Fin 8) : Fin 8 :=
  match a.val, b.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2 | 0, 4 => 7 | 0, 5 => 5 | 0, 6 => 6 | 0, _ => 4
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 7 | 1, 5 => 5 | 1, 6 => 6 | 1, _ => 4
  | 2, 0 => 3 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 6 | 2, 5 => 5 | 2, 6 => 7 | 2, _ => 4
  | 3, 0 => 3 | 3, 1 => 1 | 3, 2 => 0 | 3, 3 => 2 | 3, 4 => 7 | 3, 5 => 5 | 3, 6 => 6 | 3, _ => 4
  | 4, 0 => 7 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 3 | 4, _ => 4
  | 5, 0 => 7 | 5, 1 => 5 | 5, 2 => 6 | 5, 3 => 2 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 3 | 5, _ => 4
  | 6, 0 => 6 | 6, 1 => 5 | 6, 2 => 7 | 6, 3 => 2 | 6, 4 => 3 | 6, 5 => 1 | 6, 6 => 0 | 6, _ => 4
  | _, 0 => 7 | _, 1 => 5 | _, 2 => 6 | _, 3 => 2 | _, 4 => 3 | _, 5 => 1 | _, 6 => 0 | _, _ => 4

private theorem lb8_left_inv : ∀ a r : Fin 8, lb8RankFun a (lb8PrefFun a r) = r := by
  decide

private theorem lb8_right_inv : ∀ a b : Fin 8, lb8PrefFun a (lb8RankFun a b) = b := by
  decide

/-- The 8-agent ordinal matching problem instance `lowerBoundProfile8` induced by the weighted
binary tree in Figure 4 (`fig:lower-bound-pref`, `main.tex:698-737`). -/
def lowerBoundProfile8 : Profile 8 :=
  fun a ↦ ⟨lb8PrefFun a, lb8RankFun a, lb8_left_inv a, lb8_right_inv a⟩

/-- Agent-to-item distance matrix of the base hard metric `d_1` (Figure 5 augmented with edge
`(a_8, b_5)` of weight `1` and distance-`5` cross-edges `(a_5, b_1), (a_6, b_1), (a_7, b_1)`). -/
private def d1AB (i j : Fin 8) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 5 | 0, 3 => 5 | 0, 4 => 7 | 0, 5 => 7 | 0, 6 => 7 | 0, _ => 7
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 3 | 1, 4 => 5 | 1, 5 => 5 | 1, 6 => 5 | 1, _ => 5
  | 2, 0 => 5 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 3 | 2, 4 => 5 | 2, 5 => 5 | 2, 6 => 5 | 2, _ => 5
  | 3, 0 => 3 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 3 | 3, 5 => 3 | 3, 6 => 3 | 3, _ => 3
  | 4, 0 => 5 | 4, 1 => 5 | 4, 2 => 5 | 4, 3 => 3 | 4, 4 => 1 | 4, 5 => 3 | 4, 6 => 3 | 4, _ => 3
  | 5, 0 => 5 | 5, 1 => 5 | 5, 2 => 5 | 5, 3 => 3 | 5, 4 => 1 | 5, 5 => 1 | 5, 6 => 3 | 5, _ => 3
  | 6, 0 => 5 | 6, 1 => 5 | 6, 2 => 5 | 6, 3 => 3 | 6, 4 => 3 | 6, 5 => 3 | 6, 6 => 1 | 6, _ => 3
  | _, 0 => 5 | _, 1 => 3 | _, 2 => 3 | _, 3 => 1 | _, 4 => 1 | _, 5 => 1 | _, 6 => 1 | _, _ => 1

/-- Item-to-item distance matrix of the base hard metric `d_1`. -/
private def d1BB (i j : Fin 8) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 4 | 0, 3 => 4 | 0, 4 => 6 | 0, 5 => 6 | 0, 6 => 6 | 0, _ => 6
  | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 2 | 1, 4 => 4 | 1, 5 => 4 | 1, 6 => 4 | 1, _ => 4
  | 2, 0 => 4 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 4 | 2, 5 => 4 | 2, 6 => 4 | 2, _ => 4
  | 3, 0 => 4 | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 2 | 3, 6 => 2 | 3, _ => 2
  | 4, 0 => 6 | 4, 1 => 4 | 4, 2 => 4 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 2 | 4, 6 => 2 | 4, _ => 2
  | 5, 0 => 6 | 5, 1 => 4 | 5, 2 => 4 | 5, 3 => 2 | 5, 4 => 2 | 5, 5 => 0 | 5, 6 => 2 | 5, _ => 2
  | 6, 0 => 6 | 6, 1 => 4 | 6, 2 => 4 | 6, 3 => 2 | 6, 4 => 2 | 6, 5 => 2 | 6, 6 => 0 | 6, _ => 2
  | _, 0 => 6 | _, 1 => 4 | _, 2 => 4 | _, 3 => 2 | _, 4 => 2 | _, 5 => 2 | _, 6 => 2 | _, _ => 0

private theorem d1BB_diag : ∀ k : Fin 8, d1BB k k = 0 := by decide

private theorem d1AB_diag : ∀ i : Fin 8, d1AB i i = 1 := by decide

private theorem d1_lip_aux (i : Fin 8) :
    ∀ k j : Fin 8, (d1AB i j : ℤ) - (d1BB k j : ℤ) ≤ (d1AB i k : ℤ) ∧
      (d1BB k j : ℤ) - (d1AB i j : ℤ) ≤ (d1AB i k : ℤ) := by
  fin_cases i <;> decide

private theorem d1AB_le_seven : ∀ i j : Fin 8, d1AB i j ≤ 7 := by decide

private theorem d1BB_le_six : ∀ i j : Fin 8, d1BB i j ≤ 6 := by decide

/-- Isometric embedding of the base hard metric `d_1` into `(Fin 8 → ℝ)` (sup norm `ℓ_∞^8`). -/
private def d1Embed : Fin 8 ⊕ Fin 8 → (Fin 8 → ℝ)
  | Sum.inl i => fun j ↦ (d1AB i j : ℝ)
  | Sum.inr k => fun j ↦ (d1BB k j : ℝ)

/-- Base hard metric `d_1` realized via `PseudoMetricSpace.induced d1Embed`. -/
@[instance_reducible]
private def baseHardMetric : PseudoMetricSpace (Fin 8 ⊕ Fin 8) :=
  PseudoMetricSpace.induced d1Embed inferInstance

private theorem agentDist_baseHardMetric (i k : Fin 8) :
    agentDist baseHardMetric i k = (d1AB i k : ℝ) := by
  rw [baseHardMetric, agentDist_induced]
  apply le_antisymm
  · rw [dist_pi_le_iff (Nat.cast_nonneg _)]
    intro j
    rw [Real.dist_eq]
    have hlip := d1_lip_aux i k j
    have h1 : (d1AB i j : ℝ) - (d1BB k j : ℝ) ≤ (d1AB i k : ℝ) := by exact_mod_cast hlip.1
    have h2 : (d1BB k j : ℝ) - (d1AB i j : ℝ) ≤ (d1AB i k : ℝ) := by exact_mod_cast hlip.2
    simp only [d1Embed]
    exact abs_le.mpr ⟨by linarith, h1⟩
  · have hle := dist_le_pi_dist (d1Embed (Sum.inl i)) (d1Embed (Sum.inr k)) k
    rw [Real.dist_eq] at hle
    simpa [d1Embed, d1BB_diag k] using hle

/-- Diameter bound on `baseHardMetric`: all pairwise distances in `d_1` are at most `8`. -/
private theorem dist_baseHardMetric_le_eight (x y : Fin 8 ⊕ Fin 8) :
    @dist (Fin 8 ⊕ Fin 8) baseHardMetric.toDist x y ≤ 8 := by
  change dist (d1Embed x) (d1Embed y) ≤ 8
  rw [dist_pi_le_iff (by norm_num)]
  intro j
  rw [Real.dist_eq]
  have hbd : ∀ z : Fin 8 ⊕ Fin 8, 0 ≤ d1Embed z j ∧ d1Embed z j ≤ 7 := by
    intro z
    cases z with
    | inl i =>
      simp only [d1Embed]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast d1AB_le_seven i j⟩
    | inr k =>
      simp only [d1Embed]
      have h7 : d1BB k j ≤ 7 := (d1BB_le_six k j).trans (by norm_num)
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast h7⟩
  exact abs_le.mpr ⟨by linarith [(hbd x).1, (hbd y).2], by linarith [(hbd x).2, (hbd y).1]⟩

/-- Tree-symmetry permutations of agents mapping `r ↦ 0` (`inv` of `0 ↦ r`). -/
private def symAgentInv (r a : Fin 8) : Fin 8 :=
  match r.val, a.val with
  | 0, _ => a
  | 1, 0 => 1 | 1, 1 => 0 | 1, _ => a
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 4 | 2, 5 => 5 | 2, 6 => 7 | 2, _ => 6
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 4 | 3, 5 => 5 | 3, 6 => 7 | 3, _ => 6
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 7 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, _ => 3
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 2 | 5, _ => 3
  | 6, 0 => 4 | 6, 1 => 5 | 6, 2 => 7 | 6, 3 => 6 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, _ => 1
  | _, 0 => 4 | _, 1 => 5 | _, 2 => 7 | _, 3 => 6 | _, 4 => 2 | _, 5 => 3 | _, 6 => 1 | _, _ => 0

private def symAgentFwd (r a : Fin 8) : Fin 8 :=
  match r.val, a.val with
  | 0, _ => a
  | 1, 0 => 1 | 1, 1 => 0 | 1, _ => a
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 4 | 2, 5 => 5 | 2, 6 => 7 | 2, _ => 6
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 4 | 3, 5 => 5 | 3, 6 => 7 | 3, _ => 6
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 7 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, _ => 3
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 2 | 5, _ => 3
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 0 | 6, 5 => 1 | 6, 6 => 3 | 6, _ => 2
  | _, 0 => 7 | _, 1 => 6 | _, 2 => 4 | _, 3 => 5 | _, 4 => 0 | _, 5 => 1 | _, 6 => 3 | _, _ => 2

/-- Tree-symmetry permutations of items fixing `7` (`b_8`). -/
private def symItemInv (r b : Fin 8) : Fin 8 :=
  match r.val, b.val with
  | 0, _ => b
  | 1, _ => b
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, _ => b
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 0 | 3, _ => b
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 3 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, _ => 7
  | 5, 0 => 4 | 5, 1 => 5 | 5, 2 => 6 | 5, 3 => 3 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 2 | 5, _ => 7
  | 6, 0 => 4 | 6, 1 => 5 | 6, 2 => 6 | 6, 3 => 3 | 6, 4 => 2 | 6, 5 => 1 | 6, 6 => 0 | 6, _ => 7
  | _, 0 => 4 | _, 1 => 5 | _, 2 => 6 | _, 3 => 3 | _, 4 => 2 | _, 5 => 1 | _, 6 => 0 | _, _ => 7

private def symItemFwd (r b : Fin 8) : Fin 8 :=
  match r.val, b.val with
  | 0, _ => b
  | 1, _ => b
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, _ => b
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 0 | 3, _ => b
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 3 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, _ => 7
  | 5, 0 => 4 | 5, 1 => 5 | 5, 2 => 6 | 5, 3 => 3 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 2 | 5, _ => 7
  | 6, 0 => 6 | 6, 1 => 5 | 6, 2 => 4 | 6, 3 => 3 | 6, 4 => 0 | 6, 5 => 1 | 6, 6 => 2 | 6, _ => 7
  | _, 0 => 6 | _, 1 => 5 | _, 2 => 4 | _, 3 => 3 | _, 4 => 0 | _, 5 => 1 | _, 6 => 2 | _, _ => 7

private theorem symAgent_left_inv : ∀ r a : Fin 8, symAgentFwd r (symAgentInv r a) = a := by
  decide

private theorem symAgent_right_inv : ∀ r a : Fin 8, symAgentInv r (symAgentFwd r a) = a := by
  decide

private theorem symItem_left_inv : ∀ r b : Fin 8, symItemFwd r (symItemInv r b) = b := by
  decide

private theorem symItem_right_inv : ∀ r b : Fin 8, symItemInv r (symItemFwd r b) = b := by
  decide

private theorem symAgentInv_self : ∀ r : Fin 8, symAgentInv r r = 0 := by decide

private theorem symItemInv_seven : ∀ r : Fin 8, symItemInv r 7 = 7 := by decide

private theorem hardMetric_consistent_aux (r : Fin 8) :
    ∀ (a : Fin 8) (k : Fin 7),
      d1AB (symAgentInv r a) (symItemInv r (lb8PrefFun a k.castSucc)) ≤
        d1AB (symAgentInv r a) (symItemInv r (lb8PrefFun a k.succ)) := by
  fin_cases r <;> decide

private def symMap (r : Fin 8) : Fin 8 ⊕ Fin 8 → Fin 8 ⊕ Fin 8
  | Sum.inl a => Sum.inl (symAgentInv r a)
  | Sum.inr b => Sum.inr (symItemInv r b)

/-- The `r`-th hard consistent metric `d_r` (`0 ≤ r < 8`) in the family `ℱ`. -/
@[instance_reducible]
def hardMetric8 (r : Fin 8) : PseudoMetricSpace (Fin 8 ⊕ Fin 8) :=
  PseudoMetricSpace.induced (d1Embed ∘ symMap r) inferInstance

private theorem agentDist_hardMetric8 (r a b : Fin 8) :
    agentDist (hardMetric8 r) a b = (d1AB (symAgentInv r a) (symItemInv r b) : ℝ) := by
  rw [hardMetric8, agentDist_induced]
  have h := agentDist_baseHardMetric (symAgentInv r a) (symItemInv r b)
  rw [baseHardMetric, agentDist_induced] at h
  exact h

private theorem dist_hardMetric8_le_eight (r : Fin 8) (x y : Fin 8 ⊕ Fin 8) :
    @dist (Fin 8 ⊕ Fin 8) (hardMetric8 r).toDist x y ≤ 8 :=
  dist_baseHardMetric_le_eight (symMap r x) (symMap r y)

/-- Each metric `hardMetric8 r` is consistent with `lowerBoundProfile8`. -/
theorem isConsistent_hardMetric8 (r : Fin 8) :
    IsConsistent (hardMetric8 r) lowerBoundProfile8 := by
  rw [isConsistent_iff_monotone]
  intro a
  refine Fin.monotone_iff_le_succ.mpr (fun k ↦ ?_)
  change agentDist (hardMetric8 r) a (lb8PrefFun a k.castSucc) ≤
    agentDist (hardMetric8 r) a (lb8PrefFun a k.succ)
  rw [agentDist_hardMetric8, agentDist_hardMetric8]
  exact_mod_cast hardMetric_consistent_aux r a k

private def optPerm8 (r : Fin 8) : Equiv.Perm (Fin 8) where
  toFun a := symItemFwd r (symAgentInv r a)
  invFun b := symAgentFwd r (symItemInv r b)
  left_inv a := by simp [symItem_right_inv, symAgent_left_inv]
  right_inv b := by simp [symAgent_right_inv, symItem_left_inv]

private theorem optTopKCost_hardMetric8_le_one (r : Fin 8) :
    optTopKCost 1 (hardMetric8 r) ≤ 1 := by
  refine (optTopKCost_le 1 (hardMetric8 r) (optPerm8 r)).trans ?_
  rw [topKCost_one_le_iff (by norm_num)]
  intro a
  rw [agentDist_hardMetric8]
  simp only [optPerm8, Equiv.coe_fn_mk, symItem_right_inv, d1AB_diag, Nat.cast_one, le_refl]

/-- **Theorem 5.1 (core `n = 8` instance, `main.tex:455-457` & `689-791`)**:
for every perfect matching `M : Equiv.Perm (Fin 8)`, the worst-case max-distortion on
`lowerBoundProfile8` is at least `7`. -/
theorem lowerBoundProfile8_maxDistortion_ge_seven (M : Equiv.Perm (Fin 8)) :
    7 ≤ worstCaseTopKDistortion 1 M lowerBoundProfile8 := by
  let r : Fin 8 := M.symm 7
  have hMr : M r = 7 := M.apply_symm_apply 7
  refine le_trans ?_ (le_worstCaseTopKDistortion (isConsistent_hardMetric8 r))
  have hcost : (7 : ℝ) ≤ topKCost 1 (hardMetric8 r) M := by
    refine le_trans ?_ (agentDist_le_topKCost_one (by norm_num) (hardMetric8 r) M r)
    rw [hMr, agentDist_hardMetric8, symAgentInv_self, symItemInv_seven]
    norm_num [d1AB]
  have hle := ofReal_div_le_topKDistortion (k := 1) (M := M) (d := hardMetric8 r)
    zero_lt_one hcost (optTopKCost_hardMetric8_le_one r)
  simpa using hle

/-! ### Tightness: `lowerBoundProfile8` is a tree instance satisfying Properties (i) and (ii) -/

/-- The `TreePartition 8` underlying Figure 4 (`leftAgents = {0,1,2,3}`, `rightAgents = {4,5,6,7}`,
`leftItems = {0,1,2}`, `rightItems = {4,5,6}`, `v = 3`, `u = 7`). -/
def lowerBoundTreePartition8 : TreePartition 8 where
  leftAgents := {0, 1, 2, 3}
  rightAgents := {4, 5, 6, 7}
  leftItems := {0, 1, 2}
  rightItems := {4, 5, 6}
  rootChild := 3
  rootItem := 7
  agents_disjoint := by decide
  agents_union := by decide
  items_disjoint := by decide
  rootChild_notMem_left := by decide
  rootChild_notMem_right := by decide
  rootItem_notMem_left := by decide
  rootItem_notMem_right := by decide
  rootChild_ne_rootItem := by decide
  items_cover := by decide
  leftItems_nonempty := ⟨0, by decide⟩
  rightItems_nonempty := ⟨4, by decide⟩
  card_left := by decide
  card_right := by decide

private theorem lb8_prop1_left_aux :
    ∀ a b : Fin 8, a ∈ ({0, 1, 2, 3} : Finset (Fin 8)) →
      (b ∈ ({0, 1, 2} : Finset (Fin 8)) ∨ b = 3) → lb8RankFun a b ≤ lb8RankFun a 7 := by
  decide

private theorem lb8_prop1_right_aux :
    ∀ a b : Fin 8, a ∈ ({4, 5, 6, 7} : Finset (Fin 8)) →
      (b ∈ ({4, 5, 6} : Finset (Fin 8)) ∨ b = 3) → lb8RankFun a b ≤ lb8RankFun a 7 := by
  decide

private theorem lb8_prop2_left_aux (a : Fin 8) :
    ∀ b b' : Fin 8, a ∈ ({0, 1, 2, 3} : Finset (Fin 8)) →
      b ∈ ({0, 1, 2} : Finset (Fin 8)) → b' ∈ ({4, 5, 6} : Finset (Fin 8)) →
      lb8RankFun a b ≤ lb8RankFun a b' := by
  fin_cases a <;> decide

private theorem lb8_prop2_right_aux (a : Fin 8) :
    ∀ b' b : Fin 8, a ∈ ({4, 5, 6, 7} : Finset (Fin 8)) →
      b' ∈ ({4, 5, 6} : Finset (Fin 8)) → b ∈ ({0, 1, 2} : Finset (Fin 8)) →
      lb8RankFun a b' ≤ lb8RankFun a b := by
  fin_cases a <;> decide

/-- `lowerBoundProfile8` satisfies Properties (i) and (ii) of Section 5 (`main.tex:466-469`). -/
theorem lowerBoundProfile8_satisfiesTreeProps :
    SatisfiesTreeProps lowerBoundTreePartition8 lowerBoundProfile8 where
  prop1_left a ha b hb := lb8_prop1_left_aux a b ha hb
  prop1_right a ha b hb := lb8_prop1_right_aux a b ha hb
  prop2_left a ha b hb b' hb' := lb8_prop2_left_aux a b b' ha hb hb'
  prop2_right a ha b' hb' b hb := lb8_prop2_right_aux a b' b ha hb' hb

/-- Exact tightness combining Theorem 5.1 and Proposition 5.2: every perfect matching on
`lowerBoundProfile8` has worst-case max-distortion *equal to* `7`. -/
theorem lowerBoundProfile8_maxDistortion_eq_seven (M : Equiv.Perm (Fin 8)) :
    worstCaseTopKDistortion 1 M lowerBoundProfile8 = 7 :=
  le_antisymm
    (treeInstance_worstCaseMaxDistortion_le_seven lowerBoundTreePartition8
      lowerBoundProfile8_satisfiesTreeProps M)
    (lowerBoundProfile8_maxDistortion_ge_seven M)

/-! ### Padding Theorem 5.1 to every `n ≥ 8` -/

/-- For `n ≥ 8`, pad `lowerBoundProfile8` to `n` agents/items by giving each extra agent `a ≥ 8`
item `a` as its top choice (via the transposition `Equiv.swap ⟨0, _⟩ a`), while each agent `a < 8`
ranks the first 8 items as in `lowerBoundProfile8` followed by `8, ..., n - 1`. -/
private def padPrefPerm {n : ℕ} (hn : 8 ≤ n) (a : Fin n) : Equiv.Perm (Fin n) :=
  if ha : a.val < 8 then
    { toFun := fun r ↦
        if hr : r.val < 8 then ⟨(lowerBoundProfile8 ⟨a.val, ha⟩ ⟨r.val, hr⟩).val, by omega⟩
        else r
      invFun := fun b ↦
        if hb : b.val < 8 then ⟨((lowerBoundProfile8 ⟨a.val, ha⟩).symm ⟨b.val, hb⟩).val, by omega⟩
        else b
      left_inv := fun r ↦ by
        ext
        by_cases hr : r.val < 8
        · have hlt : (lowerBoundProfile8 ⟨a.val, ha⟩ ⟨r.val, hr⟩).val < 8 :=
            (lowerBoundProfile8 ⟨a.val, ha⟩ ⟨r.val, hr⟩).isLt
          simp [hr, hlt]
        · simp [hr]
      right_inv := fun b ↦ by
        ext
        by_cases hb : b.val < 8
        · have hlt : ((lowerBoundProfile8 ⟨a.val, ha⟩).symm ⟨b.val, hb⟩).val < 8 :=
            ((lowerBoundProfile8 ⟨a.val, ha⟩).symm ⟨b.val, hb⟩).isLt
          simp [hb, hlt]
        · simp [hb] }
  else
    Equiv.swap ⟨0, by omega⟩ a

/-- Padded `n`-agent preference profile for `n ≥ 8`. -/
def lowerBoundProfileN (n : ℕ) (hn : 8 ≤ n) : Profile n :=
  fun a ↦ padPrefPerm hn a

private def sumIdx {n : ℕ} : Fin n ⊕ Fin n → Fin n
  | Sum.inl a => a
  | Sum.inr b => b

private def toEight {n : ℕ} : ∀ x : Fin n ⊕ Fin n, (sumIdx x).val < 8 → Fin 8 ⊕ Fin 8
  | Sum.inl a, h => Sum.inl ⟨a.val, h⟩
  | Sum.inr b, h => Sum.inr ⟨b.val, h⟩

/-- Distance function extending `hardMetric8 r` to `Fin n ⊕ Fin n` by placing each pair
`(inl t, inr t)` (`t ≥ 8`) at a separate point at distance `100` from all other points. -/
private def padDist {n : ℕ} (r : Fin 8) (x y : Fin n ⊕ Fin n) : ℝ :=
  if hx : (sumIdx x).val < 8 then
    if hy : (sumIdx y).val < 8 then
      @dist _ (hardMetric8 r).toDist (toEight x hx) (toEight y hy)
    else 100
  else if sumIdx x = sumIdx y then 0 else 100

private theorem padDist_self {n : ℕ} (r : Fin 8) (x : Fin n ⊕ Fin n) :
    padDist r x x = 0 := by
  by_cases hx : (sumIdx x).val < 8
  · simp only [padDist, hx, ↓reduceDIte]
    exact @dist_self _ (hardMetric8 r) _
  · simp [padDist, hx]

private theorem padDist_comm {n : ℕ} (r : Fin 8) (x y : Fin n ⊕ Fin n) :
    padDist r x y = padDist r y x := by
  unfold padDist
  by_cases hx : (sumIdx x).val < 8 <;> by_cases hy : (sumIdx y).val < 8
  · simp only [hx, hy, ↓reduceDIte]
    exact @dist_comm _ (hardMetric8 r) _ _
  · have hne : sumIdx y ≠ sumIdx x := fun h ↦ hy (h ▸ hx)
    simp [hx, hy, hne]
  · have hne : sumIdx x ≠ sumIdx y := fun h ↦ hx (h ▸ hy)
    simp [hx, hy, hne]
  · simp only [hx, hy, ↓reduceDIte, eq_comm]

private theorem padDist_nonneg {n : ℕ} (r : Fin 8) (x y : Fin n ⊕ Fin n) :
    0 ≤ padDist r x y := by
  unfold padDist
  split_ifs
  · exact @dist_nonneg _ (hardMetric8 r) _ _
  · norm_num
  · norm_num
  · norm_num

private theorem padDist_triangle {n : ℕ} (r : Fin 8) (x y z : Fin n ⊕ Fin n) :
    padDist r x z ≤ padDist r x y + padDist r y z := by
  by_cases hx : (sumIdx x).val < 8 <;>
  by_cases hy : (sumIdx y).val < 8 <;>
  by_cases hz : (sumIdx z).val < 8
  · simp only [padDist, hx, hy, hz, ↓reduceDIte]
    exact @dist_triangle _ (hardMetric8 r) _ _ _
  · simp only [padDist, hx, hy, hz, ↓reduceDIte]
    linarith [@dist_nonneg _ (hardMetric8 r) (toEight x hx) (toEight y hy)]
  · simp only [padDist, hx, hy, hz, ↓reduceDIte]
    have hne : sumIdx y ≠ sumIdx z := fun h ↦ hy (h ▸ hz)
    simp only [hne, ↓reduceIte]
    linarith [dist_hardMetric8_le_eight r (toEight x hx) (toEight z hz)]
  · simp only [padDist, hx, hy, hz, ↓reduceDIte]
    have hnn := padDist_nonneg r y z
    simp only [padDist, hy, ↓reduceDIte] at hnn
    linarith
  · have h1 : sumIdx x ≠ sumIdx y := fun h ↦ hx (h ▸ hy)
    have h2 : sumIdx x ≠ sumIdx z := fun h ↦ hx (h ▸ hz)
    simp only [padDist, hx, hy, hz, h1, h2, ↓reduceDIte, ↓reduceIte]
    linarith [@dist_nonneg _ (hardMetric8 r) (toEight y hy) (toEight z hz)]
  · by_cases hxz : sumIdx x = sumIdx z
    · have h1 : sumIdx z ≠ sumIdx y := fun h ↦ hz (h ▸ hy)
      simp only [padDist, hy, hz, ↓reduceDIte, hxz, h1, ↓reduceIte]
      norm_num
    · have h1 : sumIdx x ≠ sumIdx y := fun h ↦ hx (h ▸ hy)
      simp only [padDist, hx, hy, hz, ↓reduceDIte, h1, hxz, ↓reduceIte]
      norm_num
  · have h2 : sumIdx y ≠ sumIdx z := fun h ↦ hy (h ▸ hz)
    have h3 : sumIdx x ≠ sumIdx z := fun h ↦ hx (h ▸ hz)
    simp only [padDist, hx, hy, h2, h3, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> norm_num
  · by_cases hxz : sumIdx x = sumIdx z
    · simp only [padDist, hy, hxz, ↓reduceDIte, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases hxy : sumIdx x = sumIdx y
      · have hyz : sumIdx y ≠ sumIdx z := fun h ↦ hxz (hxy.trans h)
        simp only [padDist, hy, hxy, hyz, ↓reduceDIte, ↓reduceIte]
        norm_num
      · simp only [padDist, hy, hxz, hxy, ↓reduceDIte, ↓reduceIte]
        split_ifs <;> norm_num

@[instance_reducible]
private def hardMetricN {n : ℕ} (r : Fin 8) : PseudoMetricSpace (Fin n ⊕ Fin n) :=
  mkPseudoMetricSpace (padDist r) (padDist_self r) (padDist_comm r) (padDist_triangle r)

private theorem isConsistent_hardMetricN {n : ℕ} (hn : 8 ≤ n) (r : Fin 8) :
    IsConsistent (hardMetricN (n := n) r) (lowerBoundProfileN n hn) := by
  rw [isConsistent_iff]
  intro a b c hlt
  rw [hardMetricN, agentDist_mkPseudoMetricSpace, agentDist_mkPseudoMetricSpace]
  by_cases ha : a.val < 8
  · have hrank_lt : ∀ x : Fin n,
        ((lowerBoundProfileN n hn a).symm x).val =
          if hx : x.val < 8 then ((lowerBoundProfile8 ⟨a.val, ha⟩).symm ⟨x.val, hx⟩).val
          else x.val := by
      intro x
      simp only [lowerBoundProfileN, padPrefPerm, ha, ↓reduceDIte, Equiv.symm_mk,
        Equiv.coe_fn_mk]
      split_ifs <;> rfl
    have hlt_val : ((lowerBoundProfileN n hn a).symm b).val <
        ((lowerBoundProfileN n hn a).symm c).val := hlt
    rw [hrank_lt b, hrank_lt c] at hlt_val
    by_cases hb : b.val < 8 <;> by_cases hc : c.val < 8
    · simp only [padDist, sumIdx, toEight, ha, hb, hc, ↓reduceDIte]
      simp only [hb, hc, ↓reduceDIte] at hlt_val
      rw [← agentDist_eq_dist, ← agentDist_eq_dist]
      exact (isConsistent_iff _ _).mp (isConsistent_hardMetric8 r)
        ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ hlt_val
    · simp only [padDist, sumIdx, toEight, ha, hb, hc, ↓reduceDIte]
      exact (dist_hardMetric8_le_eight r (Sum.inl ⟨a.val, ha⟩) (Sum.inr ⟨b.val, hb⟩)).trans
        (by norm_num)
    · simp only [hb, hc, ↓reduceDIte] at hlt_val
      have h8 : ((lowerBoundProfile8 ⟨a.val, ha⟩).symm ⟨c.val, hc⟩).val < 8 :=
        ((lowerBoundProfile8 ⟨a.val, ha⟩).symm ⟨c.val, hc⟩).isLt
      omega
    · simp only [padDist, sumIdx, ha, hb, hc, ↓reduceDIte, le_refl]
  · simp only [padDist, sumIdx, ha, ↓reduceDIte]
    have hc_ne : a ≠ c := by
      intro heq
      subst heq
      have hrank0 : ((lowerBoundProfileN n hn a).symm a).val = 0 := by
        simp [lowerBoundProfileN, padPrefPerm, ha]
      have hlt' : ((lowerBoundProfileN n hn a).symm b).val < 0 := hrank0 ▸ hlt
      omega
    simp only [hc_ne, ↓reduceIte]
    by_cases hab : a = b <;> simp [hab]

private theorem optTopKCost_hardMetricN_le_one {n : ℕ} (hn : 8 ≤ n) (r : Fin 8) :
    optTopKCost 1 (hardMetricN (n := n) r) ≤ 1 := by
  let Mopt : Equiv.Perm (Fin n) :=
    { toFun := fun a ↦
        if ha : a.val < 8 then ⟨(optPerm8 r ⟨a.val, ha⟩).val, by omega⟩ else a
      invFun := fun b ↦
        if hb : b.val < 8 then ⟨((optPerm8 r).symm ⟨b.val, hb⟩).val, by omega⟩ else b
      left_inv := fun a ↦ by
        ext
        by_cases ha : a.val < 8
        · have hlt : (optPerm8 r ⟨a.val, ha⟩).val < 8 := (optPerm8 r ⟨a.val, ha⟩).isLt
          simp [ha, hlt]
        · simp [ha]
      right_inv := fun b ↦ by
        ext
        by_cases hb : b.val < 8
        · have hlt : ((optPerm8 r).symm ⟨b.val, hb⟩).val < 8 := ((optPerm8 r).symm ⟨b.val, hb⟩).isLt
          simp [hb, hlt]
        · simp [hb] }
  refine (optTopKCost_le 1 (hardMetricN (n := n) r) Mopt).trans ?_
  rw [topKCost_one_le_iff (by omega)]
  intro a
  rw [hardMetricN, agentDist_mkPseudoMetricSpace]
  by_cases ha : a.val < 8
  · have hlt : (Mopt a).val < 8 := by simp [Mopt, ha]
    simp only [padDist, sumIdx, toEight, ha, hlt, ↓reduceDIte]
    have hM_eq : (⟨(Mopt a).val, hlt⟩ : Fin 8) = optPerm8 r ⟨a.val, ha⟩ := by
      ext; simp [Mopt, ha]
    rw [hM_eq, ← agentDist_eq_dist, agentDist_hardMetric8]
    simp [optPerm8, symItem_right_inv, d1AB_diag]
  · have hMa : Mopt a = a := by simp [Mopt, ha]
    simp [padDist, sumIdx, ha, hMa]

/-- **Theorem 5.1 (`thm:max-distortion-lower-bounds`, `main.tex:455-457`)**:
for every `n ≥ 8`, every deterministic matching mechanism `mech : Profile n → Equiv.Perm (Fin n)`
has worst-case max-distortion at least `7` (witnessed on `lowerBoundProfileN n hn`, and on
`lowerBoundProfile8` when `n = 8`). -/
theorem deterministic_maxDistortion_lower_bound {n : ℕ} (hn : 8 ≤ n)
    (mech : Profile n → Equiv.Perm (Fin n)) :
    ∃ σ : Profile n, 7 ≤ worstCaseTopKDistortion 1 (mech σ) σ := by
  let σ := lowerBoundProfileN n hn
  let M := mech σ
  let item7 : Fin n := ⟨7, by omega⟩
  let a := M.symm item7
  have hMa : M a = item7 := M.apply_symm_apply item7
  refine ⟨σ, ?_⟩
  by_cases ha : a.val < 8
  · let r : Fin 8 := ⟨a.val, ha⟩
    refine le_trans ?_ (le_worstCaseTopKDistortion (isConsistent_hardMetricN hn r))
    have hcost : (7 : ℝ) ≤ topKCost 1 (hardMetricN (n := n) r) M := by
      refine le_trans ?_ (agentDist_le_topKCost_one (by omega) (hardMetricN (n := n) r) M a)
      rw [hMa, hardMetricN, agentDist_mkPseudoMetricSpace]
      have h7 : item7.val < 8 := by norm_num [item7]
      simp only [padDist, sumIdx, toEight, ha, h7, ↓reduceDIte]
      have h7eq : (⟨item7.val, h7⟩ : Fin 8) = 7 := rfl
      rw [h7eq, ← agentDist_eq_dist, agentDist_hardMetric8, symAgentInv_self, symItemInv_seven]
      norm_num [d1AB]
    have hle := ofReal_div_le_topKDistortion (k := 1) (M := M) (d := hardMetricN (n := n) r)
      zero_lt_one hcost (optTopKCost_hardMetricN_le_one hn r)
    simpa using hle
  · refine le_trans ?_ (le_worstCaseTopKDistortion (isConsistent_hardMetricN hn 0))
    have hcost : (7 : ℝ) ≤ topKCost 1 (hardMetricN (n := n) 0) M := by
      refine le_trans ?_ (agentDist_le_topKCost_one (by omega) (hardMetricN (n := n) 0) M a)
      rw [hMa, hardMetricN, agentDist_mkPseudoMetricSpace]
      have hne : a ≠ item7 := fun h ↦ ha (by rw [h]; norm_num [item7])
      simp only [padDist, sumIdx, ha, hne, ↓reduceDIte, ↓reduceIte]
      norm_num
    have hle := ofReal_div_le_topKDistortion (k := 1) (M := M) (d := hardMetricN (n := n) 0)
      zero_lt_one hcost (optTopKCost_hardMetricN_le_one hn 0)
    simpa using hle

/-! ### Formalization-note witness for Figure 5 (`main.tex:742-787`) -/

/-- Exact 15-edge unweighted graph depicted in Figure 5 (`fig:lower-bound-hard`,
`main.tex:763-783`), before adding the omitted edge `(a_8, b_5)`. Vertices `0..7` represent
agents `a_1..a_8` and vertices `8..15` represent items `b_1..b_8`. -/
private def fig5RawAdj (u v : Fin 16) : Bool :=
  let pair (x y : ℕ) : Bool := (u.val == x && v.val == y) || (u.val == y && v.val == x)
  pair 0 8 || pair 1 8 || pair 1 9 || pair 2 10 ||
  pair 3 10 || pair 3 9 || pair 3 11 || pair 4 12 ||
  pair 5 12 || pair 5 13 || pair 6 14 ||
  pair 7 15 || pair 7 11 || pair 7 13 || pair 7 14

private theorem fig5RawAdj_symm :
    ∀ u v : Fin 16, fig5RawAdj u v = true → fig5RawAdj v u = true := by
  decide

private theorem fig5RawAdj_loopless : ∀ u : Fin 16, ¬ fig5RawAdj u u = true := by
  decide

/-- Exact Figure 5 graph as a `SimpleGraph (Fin 16)`. -/
def fig5RawGraph : SimpleGraph (Fin 16) where
  Adj u v := fig5RawAdj u v = true
  symm := ⟨fun u v h ↦ fig5RawAdj_symm u v h⟩
  loopless := ⟨fun u h ↦ fig5RawAdj_loopless u h⟩

/-- Formalization-note witness (`main.tex:742-787`): in the unedited 15-edge graph of Figure 5,
agent `a_8` (vertex `7`) is adjacent to item `b_8` (vertex `15`, distance `1`), whereas item
`b_5` (vertex `12`) has graph distance `3` from `a_8` (no path of length `< 3` exists).
Consequently `d_1(a_8, b_5) = 3 > 1 = d_1(a_8, b_8)`, violating consistency with Figure 4
(where `d(a_8, b_5) = 13 < 14 = d(a_8, b_8)` and Property (i) requires `a_8` to prefer `b_5`
over `b_8`). -/
theorem fig5_raw_inconsistent_with_fig4 :
    fig5RawGraph.edist 7 15 = 1 ∧ fig5RawGraph.edist 7 12 = 3 := by
  have hadj715 : fig5RawGraph.Adj 7 15 := show fig5RawAdj 7 15 = true by decide
  have hed715 : fig5RawGraph.edist 7 15 = 1 := by
    apply le_antisymm
    · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj715 SimpleGraph.Walk.nil)
    · by_contra hlt
      push Not at hlt
      have h0 : fig5RawGraph.edist 7 15 = 0 := by
        cases h : fig5RawGraph.edist 7 15 with
        | top => simp [h] at hlt
        | coe k =>
          simp only [h, Nat.cast_lt_one] at hlt
          simp [hlt]
      have heq : (7 : Fin 16) = 15 := SimpleGraph.edist_eq_zero_iff.mp h0
      exact absurd heq (by decide)
  have hed712 : fig5RawGraph.edist 7 12 = 3 := by
    have h7_13 : fig5RawGraph.Adj 7 13 := show fig5RawAdj 7 13 = true by decide
    have h13_5 : fig5RawGraph.Adj 13 5 := show fig5RawAdj 13 5 = true by decide
    have h5_12 : fig5RawGraph.Adj 5 12 := show fig5RawAdj 5 12 = true by decide
    let hwalk : fig5RawGraph.Walk 7 12 :=
      SimpleGraph.Walk.cons h7_13
        (SimpleGraph.Walk.cons h13_5
          (SimpleGraph.Walk.cons h5_12 SimpleGraph.Walk.nil))
    have hle : fig5RawGraph.edist 7 12 ≤ 3 := by
      simpa [hwalk] using SimpleGraph.edist_le hwalk
    apply le_antisymm hle
    by_contra hlt
    push Not at hlt
    have hreach : ∃ p : fig5RawGraph.Walk 7 12, (p.length : ℕ∞) = fig5RawGraph.edist 7 12 :=
      SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hle)
    rcases hreach with ⟨p, hp⟩
    have hlen_lt : p.length < 3 := by
      have : (p.length : ℕ∞) < (3 : ℕ) := by simpa [hp] using hlt
      exact Nat.cast_lt.mp this
    cases p with
    | cons h1 p1 =>
      rename_i v1
      cases p1 with
      | nil =>
        have hno1 : ¬ fig5RawAdj 7 12 = true := by decide
        exact hno1 h1
      | cons h2 p2 =>
        rename_i v2
        cases p2 with
        | nil =>
          have hno2 : ∀ v : Fin 16, ¬ (fig5RawAdj 7 v = true ∧ fig5RawAdj v 12 = true) := by
            decide
          exact hno2 v1 ⟨h1, h2⟩
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen_lt
          omega
  exact ⟨hed715, hed712⟩

/-! ### Open Conjecture (Section 6 Discussion, `main.tex:507-509`) -/

/-- **Conjecture (Section 6 Discussion, `main.tex:507-509`)**:
there exists an absolute constant `C : ℝ≥0∞` (`C ≠ ⊤`) such that for every `n ≥ 2`, there is a
deterministic matching mechanism guaranteeing worst-case max-distortion at most `C`. -/
def ConstantMaxDistortionConjecture : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ mech : Profile n → Equiv.Perm (Fin n),
    ∀ σ : Profile n, worstCaseTopKDistortion 1 (mech σ) σ ≤ ENNReal.ofReal C

/-- Any constant `C` witnessing `ConstantMaxDistortionConjecture` must satisfy `7 ≤ C`
(immediate consequence of Theorem 5.1). -/
theorem constantMaxDistortionConjecture_ge_seven {C : ℝ}
    (hC : ∀ n : ℕ, 2 ≤ n → ∃ mech : Profile n → Equiv.Perm (Fin n),
      ∀ σ : Profile n, worstCaseTopKDistortion 1 (mech σ) σ ≤ ENNReal.ofReal C) :
    7 ≤ C := by
  obtain ⟨mech, hmech⟩ := hC 8 (by norm_num)
  obtain ⟨σ, h7⟩ := deterministic_maxDistortion_lower_bound (n := 8) le_rfl mech
  have hle : (7 : ℝ≥0∞) ≤ ENNReal.ofReal C := h7.trans (hmech σ)
  rw [show (7 : ℝ≥0∞) = ENNReal.ofReal 7 by norm_num] at hle
  by_contra hlt
  push Not at hlt
  by_cases hC0 : 0 ≤ C
  · exact hlt.not_ge ((ENNReal.ofReal_le_ofReal_iff hC0).mp hle)
  · push Not at hC0
    have hzero : ENNReal.ofReal C = 0 := ENNReal.ofReal_of_nonpos hC0.le
    rw [hzero] at hle
    exact absurd hle (by norm_num)

end Papers.arxiv_2510_05460
