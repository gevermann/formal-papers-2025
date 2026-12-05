module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Tight analysis of the
   primal-dual method for edge-covering pliable set families", arXiv:2504.03910,
   https://arxiv.org/abs/2504.03910. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03910.PliableApprox

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse and $\beta$-Crossing Families: Section 4 and Theorem `t:2`

Formalization of Section 4 (`main.tex:711-925`) and Theorem `t:2` (`main.tex:197-201`) of
`arXiv:2504.03910`:

* Lemma `l:sparse` (`main.tex:731-752`): `sparse_shortcutEdge_weight_five_ends_black` and
  `sparse_shortcutEdge_weight_four_end_black`.
* Corollary `c:bad` (`main.tex:760-768`): `sparse_badPair_properties`.
* Lemma `l:6C` (`main.tex:721-727`): `sparse_core_degree_sum_le_six_mul_card_sub_two` and
  `sparse_core_degree_sum_le_six_mul_card`.
* Lemma `l:5C` (`main.tex:879-921`): `sparse_betaCrossing_core_degree_sum_nat` and
  `sparse_betaCrossing_core_degree_sum_bound`.
* Theorem `t:2` (`main.tex:197-201`): `theorem_2_sparse_six_approx`,
  `theorem_2_sparse_betaCrossing_approx`, and their cover/primal/existential forms.
-/

public section

namespace Papers.arxiv_2504_03910

open Finset

variable {V E : Type*} [Fintype V] [DecidableEq V]

section LemmaSparseAndBad

/-- Lemma `l:sparse` part (i) (`main.tex:731-733`): in the shortcut tree of a sparse
$\gamma$-pliable family, every edge of weight $5$ has both endpoints black. -/
theorem sparse_shortcutEdge_weight_five_ends_black {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    {e : Finset V} (he : e ∈ (shortcutTree hℱ.pliable hℱne hlam hwit).edges)
    (hw5 : (shortcutTree hℱ.pliable hℱne hlam hwit).weight e = 5) :
    let T := shortcutTree hℱ.pliable hℱne hlam hwit
    e ∈ T.isBlack ∧ T.parent e ∈ T.isBlack := by
  intro T
  have hw5' : T.weight e = 5 := hw5
  have hheavy : T.IsHeavy e := BlackWhiteTree.isHeavy_iff.mpr ⟨he, by omega⟩
  obtain ⟨𝒮, hbot, hpar, hw⟩ :=
    shortcutTree_heavy_has_whiteChain hℱ.pliable hℱne hlam hwit hI_core hheavy
  have h𝒮5 : 𝒮.weight hwit = 5 := hw.trans hw5
  obtain ⟨_, haU, hbU, hbotB⟩ := (whiteChain_weight_le_five hℱ hlam hwit hI_core 𝒮).2 h𝒮5
  have hparB := sparse_parent_black_of_top_edge_in_U hℱ hsp hlam hwit hI_core 𝒮 haU hbU
  rw [hbot] at hbotB
  rw [hpar] at hparB
  dsimp only [T]
  rw [shortcutTree_mem_isBlack, shortcutTree_mem_isBlack]
  exact ⟨hbotB, hparB⟩

/-- Lemma `l:sparse` part (ii) (`main.tex:733-734`): in the shortcut tree of a sparse
$\gamma$-pliable family, every edge of weight $4$ has at least one black endpoint. -/
theorem sparse_shortcutEdge_weight_four_end_black {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    {e : Finset V} (he : e ∈ (shortcutTree hℱ.pliable hℱne hlam hwit).edges)
    (hw4 : (shortcutTree hℱ.pliable hℱne hlam hwit).weight e = 4) :
    let T := shortcutTree hℱ.pliable hℱne hlam hwit
    e ∈ T.isBlack ∨ T.parent e ∈ T.isBlack := by
  intro T
  have hw4' : T.weight e = 4 := hw4
  have hheavy : T.IsHeavy e := BlackWhiteTree.isHeavy_iff.mpr ⟨he, by omega⟩
  obtain ⟨𝒮, hbot, hpar, hw⟩ :=
    shortcutTree_heavy_has_whiteChain hℱ.pliable hℱne hlam hwit hI_core hheavy
  have h𝒮4 : 𝒮.weight hwit = 4 := hw.trans hw4
  dsimp only [T]
  rw [shortcutTree_mem_isBlack, shortcutTree_mem_isBlack]
  rcases whiteChain_weight_four_ends hℱ hlam hwit hI_core 𝒮 h𝒮4 with hbotB | ⟨haU, hbU⟩
  · rw [hbot] at hbotB
    exact Or.inl hbotB
  · have hparB := sparse_parent_black_of_top_edge_in_U hℱ hsp hlam hwit hI_core 𝒮 haU hbU
    rw [hpar] at hparB
    exact Or.inr hparB

/-- Corollary `c:bad` (`main.tex:760-768`): in the shortcut tree of a sparse $\gamma$-pliable
family, every bad pair `(e, e')` satisfies:
1. $w(e) \le 4$, $w(e') = 3$, and the parent of `e'` is black;
2. no heavy edge lies strictly between `e` and `e'`. -/
theorem sparse_badPair_properties {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    {e e' : Finset V}
    (hbad : (shortcutTree hℱ.pliable hℱne hlam hwit).IsBadPair e e') :
    let T := shortcutTree hℱ.pliable hℱne hlam hwit
    (T.weight e ≤ 4 ∧ T.weight e' = 3 ∧ T.parent e' ∈ T.isBlack) ∧
    (∀ m, T.IsHeavy m → T.EdgeBelow e m → T.EdgeBelow m e' → False) := by
  intro T
  have hbase := shortcutTree_badPair_properties hℱ hℱne hlam hwit hI_core hbad
  obtain ⟨heH, he'H, _, _⟩ := BlackWhiteTree.isBadPair_iff.mp hbad
  obtain ⟨_, he_w3⟩ := BlackWhiteTree.isHeavy_iff.mp heH
  obtain ⟨_, he'_w3⟩ := BlackWhiteTree.isHeavy_iff.mp he'H
  obtain ⟨𝒮, _, h𝒮_par, h𝒮_w⟩ :=
    shortcutTree_heavy_has_whiteChain hℱ.pliable hℱne hlam hwit hI_core heH
  obtain ⟨𝒮', h𝒮'_bot, h𝒮'_par, h𝒮'_w⟩ :=
    shortcutTree_heavy_has_whiteChain hℱ.pliable hℱne hlam hwit hI_core he'H
  obtain ⟨hbelow, hwb⟩ :=
    shortcutTree_badPair_whiteChains hℱ.pliable hℱne hlam hwit hbad h𝒮_par h𝒮'_bot
  have h12 := badPair_whiteChains_upper_and_lower hℱ hlam hwit hI_core 𝒮 𝒮'
    (h𝒮_w.symm ▸ he_w3) (h𝒮'_w.symm ▸ he'_w3) hbelow hwb
  have hparB := sparse_parent_black_of_top_edge_in_U hℱ hsp hlam hwit hI_core 𝒮'
    h12.1.2.2.2.1 h12.1.2.2.2.2
  rw [h𝒮'_par] at hparB
  have hparB' : T.parent e' ∈ T.isBlack := by
    dsimp only [T]
    rw [shortcutTree_mem_isBlack]
    exact hparB
  exact ⟨⟨hbase.1.1, hbase.1.2.1, hparB'⟩, hbase.2⟩

end LemmaSparseAndBad

section LemmaSixCAndFiveC

/-- Lemma `l:6C` (`main.tex:721-727`, sharp form for nonempty `ℱ`): for a nonempty sparse
$\gamma$-pliable family `ℱ`, an inclusion-minimal cover `I` whose edges each cover some core
satisfies $\sum_{C \in \mathcal{C}} d_I(C) + 2 \le 6 |\mathcal{C}|$. -/
theorem sparse_core_degree_sum_le_six_mul_card_sub_two {ends : E → Sym2 V} {I : Finset E}
    {ℱ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hℱne : ℱ.Nonempty)
    (hmin : IsMinimalCover ends I ℱ)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V)) :
    (∑ C ∈ cores ℱ, cutDeg ends I C) + 2 ≤ 6 * #(cores ℱ) := by
  obtain ⟨ℒ₀, hlam, hwit⟩ := exists_laminar_witnessFamily hℱ.pliable hmin
  let T := shortcutTree hℱ.pliable hℱne hlam hwit
  have htot := shortcutTree_totalWeight_eq hℱ.pliable hℱne hlam hwit
  have hB := shortcutTree_card_blackNodes_le hℱ.pliable hℱne hlam hwit
  have hw5 : ∀ e ∈ T.edges, T.weight e ≤ 5 :=
    fun _ he ↦ shortcutTree_weight_le_five hℱ hℱne hlam hwit hI_core he
  have hw5_par : ∀ e ∈ T.edges, T.weight e = 5 → T.parent e ∈ T.isBlack :=
    fun _ he h5 ↦ (sparse_shortcutEdge_weight_five_ends_black hℱ hsp hℱne hlam hwit hI_core he h5).2
  have hbad_up : ∀ e e', T.IsBadPair e e' → T.weight e' = 3 ∧ T.parent e' ∈ T.isBlack :=
    fun _ _ hbad ↦
      let h := (sparse_badPair_properties hℱ hsp hℱne hlam hwit hI_core hbad).1
      ⟨h.2.1, h.2.2⟩
  obtain ⟨pick, hpick, _⟩ := T.exists_leafAvoiding_pick
  have htok := (T.totalWeight_le_token_bound hw5 hw5_par hbad_up pick hpick).1
  have hBstar_sub : T.chosenBlackNodes pick ⊆ T.blackNodes := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := T.mem_chosenBlackNodes.mp hb
    exact (T.mem_descBlackNoHeavy.mp (hpick e he)).1
  have hBstar_le : #(T.chosenBlackNodes pick) ≤ #T.blackNodes := Finset.card_le_card hBstar_sub
  have hL_le : #T.leaves ≤ #T.blackNodes := T.card_leaves_le_card_black
  dsimp only [T] at htok hBstar_le hL_le
  rw [htot] at htok
  omega

/-- Lemma `l:6C` (`main.tex:721-727`, unconditional form): for any sparse $\gamma$-pliable family
`ℱ`, $\sum_{C \in \mathcal{C}} d_I(C) \le 6 |\mathcal{C}|$. -/
theorem sparse_core_degree_sum_le_six_mul_card {ends : E → Sym2 V} {I : Finset E}
    {ℱ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ)
    (hmin : IsMinimalCover ends I ℱ)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V)) :
    ∑ C ∈ cores ℱ, cutDeg ends I C ≤ 6 * #(cores ℱ) := by
  by_cases hℱne : ℱ.Nonempty
  · have h := sparse_core_degree_sum_le_six_mul_card_sub_two hℱ hsp hℱne hmin hI_core
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hℱne
    subst hℱne
    have hc : cores (∅ : Finset (Finset V)) = ∅ := cores_eq_empty_iff.mpr rfl
    simp [hc]

/-- Lemma `l:5C` (`main.tex:879-921`, sharp division-free $\mathbb{N}$ form for nonempty `ℱ`):
for a nonempty sparse $\gamma$-pliable $\beta$-crossing family `ℱ` (for any $\beta : \mathbb{N}$),
$(\beta + 1) \cdot \left(\sum_{C \in \mathcal{C}} d_I(C) + 2\right) \le (6\beta + 5)|\mathcal{C}|$.
-/
theorem sparse_betaCrossing_core_degree_sum_nat_sub_two {ends : E → Sym2 V} {I : Finset E}
    {ℱ : Finset (Finset V)} {β : ℕ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hβ : IsBetaCrossing β ℱ)
    (hℱne : ℱ.Nonempty) (hmin : IsMinimalCover ends I ℱ)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V)) :
    (β + 1) * ((∑ C ∈ cores ℱ, cutDeg ends I C) + 2) ≤ (6 * β + 5) * #(cores ℱ) := by
  classical
  obtain ⟨ℒ₀, hlam, hwit⟩ := exists_laminar_witnessFamily hℱ.pliable hmin
  let T := shortcutTree hℱ.pliable hℱne hlam hwit
  have htot := shortcutTree_totalWeight_eq hℱ.pliable hℱne hlam hwit
  have hB := shortcutTree_card_blackNodes_le hℱ.pliable hℱne hlam hwit
  have hw5 : ∀ e ∈ T.edges, T.weight e ≤ 5 :=
    fun _ he ↦ shortcutTree_weight_le_five hℱ hℱne hlam hwit hI_core he
  have hw5_par : ∀ e ∈ T.edges, T.weight e = 5 → T.parent e ∈ T.isBlack :=
    fun _ he h5 ↦ (sparse_shortcutEdge_weight_five_ends_black hℱ hsp hℱne hlam hwit hI_core he h5).2
  have hbad_up : ∀ e e', T.IsBadPair e e' → T.weight e' = 3 ∧ T.parent e' ∈ T.isBlack :=
    fun _ _ hbad ↦
      let h := (sparse_badPair_properties hℱ hsp hℱne hlam hwit hI_core hbad).1
      ⟨h.2.1, h.2.2⟩
  obtain ⟨pick, hpick, hleaf_noHeavy⟩ := T.exists_leafAvoiding_pick
  let Bstar := T.chosenBlackNodes pick
  have htok := (T.totalWeight_le_token_bound hw5 hw5_par hbad_up pick hpick).1
  have hBstar_sub : Bstar ⊆ T.blackNodes := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := T.mem_chosenBlackNodes.mp hb
    exact (T.mem_descBlackNoHeavy.mp (hpick e he)).1
  have hLBstar_sub : T.leaves ∪ Bstar ⊆ T.blackNodes :=
    Finset.union_subset T.leaves_subset_blackNodes hBstar_sub
  have htok_5 : T.totalWeight + 2 ≤ 5 * #(cores ℱ) + #(T.leaves ∩ Bstar) := by
    have h1 : #(T.leaves ∪ Bstar) + #(T.leaves ∩ Bstar) = #T.leaves + #Bstar :=
      Finset.card_union_add_card_inter T.leaves Bstar
    have h2 : #(T.leaves ∪ Bstar) ≤ #T.blackNodes := Finset.card_le_card hLBstar_sub
    have h3 : #Bstar ≤ #T.blackNodes := Finset.card_le_card hBstar_sub
    dsimp only [T, Bstar] at htok h1 h2 h3 ⊢
    omega
  -- Consider `Istar = {e ∈ H^* : pick e ∈ T.leaves}` (`main.tex:892`).
  let Istar := T.goodHeavyEdges.filter fun e ↦ pick e ∈ T.leaves
  have hpick_inj : Set.InjOn pick (T.goodHeavyEdges : Set (Finset V)) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe] at he₁ he₂
    by_contra hne
    have hd := T.descBlackNoHeavy_disjoint
      (T.mem_goodHeavyEdges.mp he₁).1 (T.mem_goodHeavyEdges.mp he₂).1 hne
    exact Finset.disjoint_left.mp hd (hpick e₁ he₁) (heq ▸ hpick e₂ he₂)
  have hIstar_card : #Istar = #(T.leaves ∩ Bstar) := by
    have himg : Istar.image pick = T.leaves ∩ Bstar := by
      ext b
      simp only [Istar, Bstar, mem_image, mem_filter, mem_inter, T.mem_chosenBlackNodes]
      constructor
      · rintro ⟨e, ⟨he, hpl⟩, rfl⟩
        exact ⟨hpl, e, he, rfl⟩
      · rintro ⟨hbl, e, he, rfl⟩
        exact ⟨e, ⟨he, hbl⟩, rfl⟩
    rw [← himg]
    exact (Finset.card_image_of_injOn
      (hpick_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
  -- For each `e ∈ Istar`, choose its white chain `𝒮_e`, its top set `topSet e ∈ ℒ₀`,
  -- and a core `coreOf e ∈ cores ℱ` crossing `topSet e`.
  have hex_top_core : ∀ e ∈ Istar,
      ∃ S ∈ ℒ₀, e ⊂ S ∧ S ∈ edgeChainSets ℱ ℒ₀ e ∧ ∃ C ∈ cores ℱ, C.Crosses S := by
    intro e he
    have heGood : e ∈ T.goodHeavyEdges := (mem_filter.mp he).1
    have heHeavy : T.IsHeavy e := (T.mem_goodHeavyEdges.mp heGood).1
    obtain ⟨𝒮, hbot, hpar, hw⟩ :=
      shortcutTree_heavy_has_whiteChain hℱ.pliable hℱne hlam hwit hI_core heHeavy
    have hge3 : 3 ≤ 𝒮.weight hwit := hw.symm ▸ (BlackWhiteTree.isHeavy_iff.mp heHeavy).2
    obtain ⟨C, hC, hcr⟩ := heavy_whiteChain_exists_crossing_core hℱ hlam hwit hI_core 𝒮 hge3
    have hlt : e ⊂ 𝒮.top := by
      have h1 : 𝒮.sets ⟨0, by have := 𝒮.len_pos; omega⟩ ⊂ 𝒮.sets ⟨1, by have := 𝒮.len_pos; omega⟩ :=
        𝒮.sets_strict_step hℱ.pliable hlam hwit.subset ⟨0, 𝒮.len_pos⟩
      have h2 : 𝒮.sets ⟨1, by have := 𝒮.len_pos; omega⟩ ⊆ 𝒮.sets (Fin.last 𝒮.len) :=
        𝒮.sets_mono hℱ.pliable hlam hwit.subset (Fin.le_def.mpr 𝒮.len_pos)
      rw [← hbot, 𝒮.bottom_eq, 𝒮.top_eq]
      exact Finset.ssubset_of_ssubset_of_subset h1 h2
    have htop_ec : 𝒮.top ∈ edgeChainSets ℱ ℒ₀ e := by
      have htop_ne := hℱ.pliable.nonempty_of_mem (hwit.subset 𝒮.top_mem)
      have htop_nu : 𝒮.top ≠ Finset.univ :=
        fun h ↦ hℱ.pliable.univ_notMem (h ▸ hwit.subset 𝒮.top_mem)
      have hpar_spec := laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
        htop_ne htop_nu
      rw [hpar, shortcutTree_parent] at hpar_spec
      exact mem_edgeChainSets.mpr ⟨𝒮.top_mem, hlt.subset, hpar_spec.2.1⟩
    exact ⟨𝒮.top, 𝒮.top_mem, hlt, htop_ec, C, hC, hcr⟩
  let topSet : Finset V → Finset V := fun e ↦
    if h : e ∈ Istar then (hex_top_core e h).choose else ∅
  let coreOf : Finset V → Finset V := fun e ↦
    if h : e ∈ Istar then (hex_top_core e h).choose_spec.2.2.2.choose else ∅
  have htop_spec : ∀ e ∈ Istar,
      topSet e ∈ ℒ₀ ∧ e ⊂ topSet e ∧ topSet e ∈ edgeChainSets ℱ ℒ₀ e ∧
      coreOf e ∈ cores ℱ ∧ (coreOf e).Crosses (topSet e) := by
    intro e he
    simp only [topSet, coreOf, he, ↓reduceDIte]
    have h1 := (hex_top_core e he).choose_spec
    have h2 := h1.2.2.2.choose_spec
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2⟩
  -- Top sets of distinct edges in `Istar` are pairwise disjoint (hence `topSet` is injective).
  have htop_disj : ∀ e₁ ∈ Istar, ∀ e₂ ∈ Istar, e₁ ≠ e₂ → Disjoint (topSet e₁) (topSet e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    have h1 := htop_spec e₁ he₁
    have h2 := htop_spec e₂ he₂
    have hnod := hlam.nestedOrDisjoint h1.1 h2.1
    rw [Finset.nestedOrDisjoint_def] at hnod
    have hnu : Finset.univ ∉ ℒ₀ := fun h ↦ hℱ.pliable.univ_notMem (hwit.subset h)
    have hnot_sub : ∀ a ∈ Istar, ∀ b ∈ Istar, a ≠ b → ¬ topSet a ⊆ topSet b := by
      intro a ha b hb hab hsub
      have ha_sp := htop_spec a ha
      have hb_sp := htop_spec b hb
      have haGood : a ∈ T.goodHeavyEdges := (mem_filter.mp ha).1
      have hbGood : b ∈ T.goodHeavyEdges := (mem_filter.mp hb).1
      have haHeavy : T.IsHeavy a := (T.mem_goodHeavyEdges.mp haGood).1
      have hbHeavy : T.IsHeavy b := (T.mem_goodHeavyEdges.mp hbGood).1
      have haE : a ∈ T.edges := (BlackWhiteTree.isHeavy_iff.mp haHeavy).1
      have hbE : b ∈ T.edges := (BlackWhiteTree.isHeavy_iff.mp hbHeavy).1
      have ha_sh : a ∈ shortcutNodes ℱ ℒ₀ :=
        shortcutTree_nodes hℱ.pliable hℱne hlam hwit ▸ (RootedTree.mem_edges.mp haE).2
      have ha_nu : a ≠ Finset.univ :=
        shortcutTree_root hℱ.pliable hℱne hlam hwit ▸ (RootedTree.mem_edges.mp haE).1
      have hb_sh : b ∈ shortcutNodes ℱ ℒ₀ :=
        shortcutTree_nodes hℱ.pliable hℱne hlam hwit ▸ (RootedTree.mem_edges.mp hbE).2
      have hb_nu : b ≠ Finset.univ :=
        shortcutTree_root hℱ.pliable hℱne hlam hwit ▸ (RootedTree.mem_edges.mp hbE).1
      have ha_sub_topb : a ⊆ topSet b := ha_sp.2.1.subset.trans hsub
      have ha_sub_b : a ⊆ b :=
        shortcut_subset_of_mem_edgeChainSets hℱ.pliable hlam hwit.subset
          hb_sh hb_nu hb_sp.2.2.1 ha_sh ha_sub_topb
      have ha_lt_b : a ⊂ b := Finset.ssubset_iff_subset_ne.mpr ⟨ha_sub_b, hab⟩
      have ha₀ : a ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp ha_sh).1).resolve_left ha_nu
      have hpar_a := laminarParent_spec (isLaminar_shortcutNodes ℱ hlam)
        (univ_mem_shortcutNodes ℱ hnu) (hℱ.pliable.nonempty_of_mem (hwit.subset ha₀)) ha_nu
      have hpa_sub_b : T.parent a ⊆ b := by
        dsimp only [T]
        rw [shortcutTree_parent]
        exact hpar_a.2.2 b hb_sh ha_lt_b
      have hpa_sh : T.parent a ∈ shortcutNodes ℱ ℒ₀ := by
        dsimp only [T]
        rw [shortcutTree_parent]
        exact hpar_a.1
      have hdesc : T.IsDesc (T.parent a) b :=
        (shortcutTree_isDesc_iff hℱ.pliable hℱne hlam hwit).mpr ⟨hpa_sh, hb_sh, hpa_sub_b⟩
      have hbel : T.EdgeBelow a b := BlackWhiteTree.edgeBelow_iff.mpr ⟨haE, hbE, hdesc⟩
      exact hleaf_noHeavy b hbGood (mem_filter.mp hb).2 a haHeavy hbel
    rcases hnod with h12 | h21 | hd
    · exact False.elim (hnot_sub e₁ he₁ e₂ he₂ hne h12)
    · exact False.elim (hnot_sub e₂ he₂ e₁ he₁ (Ne.symm hne) h21)
    · exact hd
  have htop_inj : Set.InjOn topSet (Istar : Set (Finset V)) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe] at he₁ he₂
    by_contra hne
    have hd := htop_disj e₁ he₁ e₂ he₂ hne
    rw [heq] at hd
    obtain ⟨v, hv⟩ := hℱ.pliable.nonempty_of_mem (hwit.subset (htop_spec e₂ he₂).1)
    exact Finset.disjoint_left.mp hd hv hv
  -- Leaf-owned cores `𝒞_L` and crossing cores `𝒞_cross` are disjoint subsets of `cores ℱ`.
  let leafCore : Finset V → Finset V := fun v ↦
    if h : v ∈ T.leaves then (shortcutTree_leaf_subset_core hℱ.pliable hℱne hlam hwit h).choose
    else ∅
  have hleafCore_spec : ∀ v ∈ T.leaves,
      leafCore v ∈ cores ℱ ∧ owner (augLaminar ℒ₀) (leafCore v) = v ∧ leafCore v ⊆ v := by
    intro v hv
    simp only [leafCore, hv, ↓reduceDIte]
    exact (shortcutTree_leaf_subset_core hℱ.pliable hℱne hlam hwit hv).choose_spec
  let 𝒞_L := T.leaves.image leafCore
  let 𝒞_cross := Istar.image coreOf
  have h𝒞L_card : #𝒞_L = #T.leaves := by
    refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
    rw [Finset.mem_coe] at hv₁ hv₂
    have h1 := (hleafCore_spec v₁ hv₁).2.1
    have h2 := (hleafCore_spec v₂ hv₂).2.1
    rw [← h1, ← h2, heq]
  have h𝒞L_sub : 𝒞_L ⊆ cores ℱ := by
    intro C hC
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hC
    exact (hleafCore_spec v hv).1
  have h𝒞cross_sub : 𝒞_cross ⊆ cores ℱ := by
    intro C hC
    obtain ⟨e, he, rfl⟩ := mem_image.mp hC
    exact (htop_spec e he).2.2.2.1
  have h𝒞_disj : Disjoint 𝒞_L 𝒞_cross := by
    rw [Finset.disjoint_left]
    intro C hCL hCc
    obtain ⟨v, hvL, rfl⟩ := mem_image.mp hCL
    obtain ⟨e, heI, hCeq⟩ := mem_image.mp hCc
    have hspL := hleafCore_spec v hvL
    have hspE := htop_spec e heI
    have hcr : (leafCore v).Crosses (topSet e) := hCeq ▸ hspE.2.2.2.2
    obtain ⟨hinter, hdiff, _, _⟩ := Finset.crosses_iff.mp hcr
    have hv_sh : v ∈ shortcutNodes ℱ ℒ₀ :=
      shortcutTree_nodes hℱ.pliable hℱne hlam hwit ▸ (RootedTree.mem_leaves.mp hvL).1
    have hv_aug : v ∈ augLaminar ℒ₀ := (mem_shortcutNodes.mp hv_sh).1
    have htop_aug : topSet e ∈ augLaminar ℒ₀ := mem_augLaminar.mpr (Or.inr hspE.1)
    have hnod := hlam.of_augLaminar.nestedOrDisjoint hv_aug htop_aug
    rw [Finset.nestedOrDisjoint_def] at hnod
    rcases hnod with h1 | h2 | h3
    · obtain ⟨x, hx⟩ := hdiff
      exact (mem_sdiff.mp hx).2 (h1 (hspL.2.2 (mem_sdiff.mp hx).1))
    · have he_lt_v : e ⊂ v := Finset.ssubset_of_ssubset_of_subset hspE.2.1 h2
      have heE : e ∈ T.edges :=
        (BlackWhiteTree.isHeavy_iff.mp (T.mem_goodHeavyEdges.mp (mem_filter.mp heI).1).1).1
      have he_sh : e ∈ shortcutNodes ℱ ℒ₀ :=
        shortcutTree_nodes hℱ.pliable hℱne hlam hwit ▸ (RootedTree.mem_edges.mp heE).2
      have hdesc : T.IsDesc e v :=
        (shortcutTree_isDesc_iff hℱ.pliable hℱne hlam hwit).mpr ⟨he_sh, hv_sh, he_lt_v.subset⟩
      obtain ⟨c, hc, _⟩ :=
        T.exists_unique_child_isDesc hdesc (Finset.ssubset_iff_subset_ne.mp he_lt_v).2
      rw [(RootedTree.mem_leaves.mp hvL).2] at hc
      exact Finset.notMem_empty c hc
    · obtain ⟨x, hx⟩ := hinter
      exact Finset.disjoint_left.mp h3 (hspL.2.2 (mem_inter.mp hx).1) (mem_inter.mp hx).2
  have hsum_cores_le : #T.leaves + #𝒞_cross ≤ #(cores ℱ) := by
    rw [← h𝒞L_card, ← Finset.card_union_of_disjoint h𝒞_disj]
    exact Finset.card_le_card (Finset.union_subset h𝒞L_sub h𝒞cross_sub)
  -- Pigeonhole via `IsBetaCrossing`: `#Istar ≤ β * #𝒞_cross`.
  have hIstar_le : #Istar ≤ β * #𝒞_cross := by
    have hfib : #Istar = ∑ C ∈ 𝒞_cross, #(Istar.filter fun e ↦ coreOf e = C) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [mem_biUnion, mem_filter, 𝒞_cross, mem_image]
        constructor
        · intro he; exact ⟨coreOf e, ⟨e, he, rfl⟩, he, rfl⟩
        · rintro ⟨_, _, he, _⟩; exact he
      · intro C₁ _ C₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hfib]
    calc
      ∑ C ∈ 𝒞_cross, #(Istar.filter fun e ↦ coreOf e = C)
        ≤ ∑ _C ∈ 𝒞_cross, β := by
            refine Finset.sum_le_sum fun C hC ↦ ?_
            let fib := Istar.filter fun e ↦ coreOf e = C
            let 𝒜 := fib.image topSet
            have hfib_card : #fib = #𝒜 :=
              (Finset.card_image_of_injOn
                (htop_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
            rw [hfib_card]
            refine hβ.card_le_self (h𝒞cross_sub hC) ?_ ?_ ?_
            · intro S hS
              obtain ⟨e, he, rfl⟩ := mem_image.mp hS
              exact hwit.subset (htop_spec e (mem_filter.mp he).1).1
            · intro S₁ hS₁ S₂ hS₂ hne
              rw [Finset.mem_coe] at hS₁ hS₂
              obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp hS₁
              obtain ⟨e₂, he₂, rfl⟩ := mem_image.mp hS₂
              have hne_e : e₁ ≠ e₂ := fun h ↦ hne (congrArg topSet h)
              exact htop_disj e₁ (mem_filter.mp he₁).1 e₂ (mem_filter.mp he₂).1 hne_e
            · intro S hS
              obtain ⟨e, he, rfl⟩ := mem_image.mp hS
              have hsp := htop_spec e (mem_filter.mp he).1
              have hCeq : coreOf e = C := (mem_filter.mp he).2
              exact hCeq ▸ hsp.2.2.2.2
      _ = β * #𝒞_cross := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  -- Combine all natural-number bounds.
  have hInter_le_L : #(T.leaves ∩ Bstar) ≤ #T.leaves :=
    Finset.card_le_card Finset.inter_subset_left
  have hInter_beta : (β + 1) * #(T.leaves ∩ Bstar) ≤ β * #(cores ℱ) := by
    have h1 : β * #(T.leaves ∩ Bstar) ≤ β * #T.leaves := Nat.mul_le_mul_left β hInter_le_L
    have h2 : #(T.leaves ∩ Bstar) ≤ β * #𝒞_cross := hIstar_card ▸ hIstar_le
    have h3 : β * #T.leaves + β * #𝒞_cross ≤ β * #(cores ℱ) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left β hsum_cores_le
    nlinarith
  have htot' : T.totalWeight = ∑ C ∈ cores ℱ, cutDeg ends I C := htot
  rw [htot'] at htok_5
  nlinarith

/-- Lemma `l:5C` (`main.tex:879-921`, unconditional division-free $\mathbb{N}$ form): for any
sparse $\gamma$-pliable $\beta$-crossing family `ℱ` (for all $\beta : \mathbb{N}$),
$(\beta + 1) \cdot \sum_{C \in \mathcal{C}} d_I(C) \le (6\beta + 5)|\mathcal{C}|$. -/
theorem sparse_betaCrossing_core_degree_sum_nat {ends : E → Sym2 V} {I : Finset E}
    {ℱ : Finset (Finset V)} {β : ℕ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hβ : IsBetaCrossing β ℱ)
    (hmin : IsMinimalCover ends I ℱ)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V)) :
    (β + 1) * ∑ C ∈ cores ℱ, cutDeg ends I C ≤ (6 * β + 5) * #(cores ℱ) := by
  by_cases hℱne : ℱ.Nonempty
  · have h := sparse_betaCrossing_core_degree_sum_nat_sub_two hℱ hsp hβ hℱne hmin hI_core
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hℱne
    subst hℱne
    have hc : cores (∅ : Finset (Finset V)) = ∅ := cores_eq_empty_iff.mpr rfl
    simp [hc]

/-- Lemma `l:5C` (`main.tex:879-885`, Eq. `(e:5)` in $\mathbb{R}$): for any sparse
$\gamma$-pliable $\beta$-crossing family `ℱ`,
$\sum_{C \in \mathcal{C}} d_I(C) \le \left(6 - \frac{1}{\beta + 1}\right)|\mathcal{C}|$. -/
theorem sparse_betaCrossing_core_degree_sum_bound {ends : E → Sym2 V} {I : Finset E}
    {ℱ : Finset (Finset V)} {β : ℕ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hβ : IsBetaCrossing β ℱ)
    (hmin : IsMinimalCover ends I ℱ)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V)) :
    (∑ C ∈ cores ℱ, (cutDeg ends I C : ℝ)) ≤ (6 - 1 / ((β : ℝ) + 1)) * (#(cores ℱ) : ℝ) := by
  have hnat := sparse_betaCrossing_core_degree_sum_nat hℱ hsp hβ hmin hI_core
  have hreal : (((β + 1) * ∑ C ∈ cores ℱ, cutDeg ends I C : ℕ) : ℝ) ≤
      (((6 * β + 5) * #(cores ℱ) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  have hpos : (0 : ℝ) < (β : ℝ) + 1 := by positivity
  have hratio : (6 : ℝ) - 1 / ((β : ℝ) + 1) = (6 * (β : ℝ) + 5) / ((β : ℝ) + 1) := by
    field_simp
    ring
  rw [hratio, div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

end LemmaSixCAndFiveC

section TheoremTwo

/-- Theorem `t:2` part (i) (`main.tex:197-199`): for any sparse $\gamma$-pliable set family `ℱ`,
the WGMV primal-dual algorithm achieves approximation ratio $6$ relative to the dual LP `(D)`. -/
theorem theorem_2_sparse_six_approx [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (run : WGMVRun ends ℱ c) :
    ∑ e ∈ run.output, c e ≤ 6 * ∑ S ∈ ℱ, run.dual S := by
  refine run.cost_le_mul_dual fun K I hmin hI_core ↦ ?_
  have hnat := sparse_core_degree_sum_le_six_mul_card
    (hℱ.of_residual ends K) (hsp.of_residual ends K) hmin hI_core
  have hreal : ((∑ C ∈ cores (residual ends ℱ K), cutDeg ends I C : ℕ) : ℝ) ≤
      ((6 * #(cores (residual ends ℱ K)) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  exact hreal

/-- Theorem `t:2` part (i) against any integral cover `J*` of `ℱ`. -/
theorem theorem_2_sparse_six_approx_cover [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (run : WGMVRun ends ℱ c)
    {Jstar : Finset E} (hJstar : CoversFamily ends Jstar ℱ) :
    ∑ e ∈ run.output, c e ≤ 6 * ∑ e ∈ Jstar, c e :=
  (theorem_2_sparse_six_approx hℱ hsp run).trans
    (mul_le_mul_of_nonneg_left (weak_duality_cover hJstar run.isDualFeasible) (by norm_num))

/-- Theorem `t:2` part (i) against any fractional primal LP solution `x`. -/
theorem theorem_2_sparse_six_approx_primal [Fintype E] [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (run : WGMVRun ends ℱ c)
    {x : E → ℝ} (hx : IsPrimalFeasible ends ℱ x) :
    ∑ e ∈ run.output, c e ≤ 6 * ∑ e : E, c e * x e :=
  (theorem_2_sparse_six_approx hℱ hsp run).trans
    (mul_le_mul_of_nonneg_left (weak_duality_primal hx run.isDualFeasible) (by norm_num))

/-- Theorem `t:2` part (ii) (`main.tex:199-201`): for any sparse $\gamma$-pliable
$\beta$-crossing set family `ℱ`, the WGMV primal-dual algorithm achieves approximation ratio
$6 - \frac{1}{\beta + 1}$ relative to the dual LP `(D)`. -/
theorem theorem_2_sparse_betaCrossing_approx [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ} {β : ℕ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hβ : IsBetaCrossing β ℱ)
    (run : WGMVRun ends ℱ c) :
    ∑ e ∈ run.output, c e ≤ (6 - 1 / ((β : ℝ) + 1)) * ∑ S ∈ ℱ, run.dual S := by
  refine run.cost_le_mul_dual fun K I hmin hI_core ↦ ?_
  exact sparse_betaCrossing_core_degree_sum_bound
    (hℱ.of_residual ends K) (hsp.of_residual ends K) (hβ.of_residual ends K) hmin hI_core

/-- Nonnegativity of $6 - \frac{1}{\beta + 1}$ for all $\beta : \mathbb{N}$. -/
private theorem six_sub_inv_nonneg (β : ℕ) : (0 : ℝ) ≤ 6 - 1 / ((β : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ (β : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) β]
  have h2 : 1 / ((β : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h1
  linarith

/-- Theorem `t:2` part (ii) against any integral cover `J*` of `ℱ`. -/
theorem theorem_2_sparse_betaCrossing_approx_cover [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ} {β : ℕ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hβ : IsBetaCrossing β ℱ)
    (run : WGMVRun ends ℱ c)
    {Jstar : Finset E} (hJstar : CoversFamily ends Jstar ℱ) :
    ∑ e ∈ run.output, c e ≤ (6 - 1 / ((β : ℝ) + 1)) * ∑ e ∈ Jstar, c e :=
  (theorem_2_sparse_betaCrossing_approx hℱ hsp hβ run).trans
    (mul_le_mul_of_nonneg_left (weak_duality_cover hJstar run.isDualFeasible)
      (six_sub_inv_nonneg β))

/-- Theorem `t:2` part (ii) against any fractional primal LP solution `x`. -/
theorem theorem_2_sparse_betaCrossing_approx_primal [Fintype E] [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ} {β : ℕ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hβ : IsBetaCrossing β ℱ)
    (run : WGMVRun ends ℱ c)
    {x : E → ℝ} (hx : IsPrimalFeasible ends ℱ x) :
    ∑ e ∈ run.output, c e ≤ (6 - 1 / ((β : ℝ) + 1)) * ∑ e : E, c e * x e :=
  (theorem_2_sparse_betaCrossing_approx hℱ hsp hβ run).trans
    (mul_le_mul_of_nonneg_left (weak_duality_primal hx run.isDualFeasible)
      (six_sub_inv_nonneg β))

/-- Existential form of Theorem `t:2` (`main.tex:197-201`). -/
theorem theorem_2_exists_wgmv_sparse_approx [Fintype E] [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ} {β : ℕ}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hβ : IsBetaCrossing β ℱ)
    (hcov : CoversFamily ends Finset.univ ℱ) (hc : ∀ e : E, 0 ≤ c e) :
    ∃ run : WGMVRun ends ℱ c,
      CoversFamily ends run.output ℱ ∧
      ∑ e ∈ run.output, c e ≤ 6 * ∑ S ∈ ℱ, run.dual S ∧
      ∑ e ∈ run.output, c e ≤ (6 - 1 / ((β : ℝ) + 1)) * ∑ S ∈ ℱ, run.dual S ∧
      ∀ x : E → ℝ, IsPrimalFeasible ends ℱ x →
        ∑ e ∈ run.output, c e ≤ (6 - 1 / ((β : ℝ) + 1)) * ∑ e : E, c e * x e := by
  obtain ⟨run⟩ := wgmvRun_exists hcov hc
  exact ⟨run, run.output_coversFamily,
    theorem_2_sparse_six_approx hℱ hsp run,
    theorem_2_sparse_betaCrossing_approx hℱ hsp hβ run,
    fun _ hx ↦ theorem_2_sparse_betaCrossing_approx_primal hℱ hsp hβ run hx⟩

end TheoremTwo

end Papers.arxiv_2504_03910
