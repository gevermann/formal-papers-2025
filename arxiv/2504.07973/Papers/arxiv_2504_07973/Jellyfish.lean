module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel A. N. Vargas, "Dynamical structure of AGM over finite fields with order congruent to
5 mod 8", arXiv:2504.07973 (submission-with-bbl.tex, 2025-03-25),
https://arxiv.org/abs/2504.07973. Original paper copyright (c) 2025 Daniel A. N. Vargas, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_07973/README.md. -/

public import Papers.arxiv_2504_07973.Backtracking
public import Papers.arxiv_2504_07973.Reversal

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Jellyfish Structure, Contravariant Isomorphisms, and Non-Lifting over $\mathbb{F}_{29}$

This module formalizes Section 6, part (5) of Theorems
`\label{3mod4results}`, and `\label{5mod8backtrackingresults}`,
Corollaries `\label{node-reversal}` and `\label{introduction reversal}`, and Remark
`\label{no sigma-lifting}` of Vargas (arXiv:2504.07973) under standard Lean axioms:

1. **Depth-2 Y-shaped jellyfish structure for $q \equiv 5 \bmod 8$**
   (`\label{tentacle colon structure}`, Theorem `\label{5mod8results}` (5), Theorem
   `\label{5mod8backtrackingresults}` (5)):
   `AGM.cycSuccPermFiveModEight`, `AGM.advInfGraphIsoDepthTwoJellyfish`,
   `AGM.backInfGraphIsoDepthTwoJellyfishReverse`, and
   `AGM.advInfGraphIsoBackInfGraphReverse_of_mod_eight_eq_five`.
2. **Depth-1 jellyfish structure for $q \equiv 3 \bmod 4$**
   (Theorem `\label{3mod4results}` (5)):
   `AGM.existsUnique_parent_mem_backSet_one_of_mod_four_eq_three`,
   `AGM.backInfSet_eq_backSet_one_of_mod_four_eq_three`,
   `AGM.existsUnique_adj_backInfGraph_of_mod_four_eq_three`, `AGM.cycSuccPermThreeModFour`,
   `AGM.advInfGraphIsoDepthOneJellyfish`, `AGM.backInfGraphIsoDepthOneJellyfishReverse`, and
   `AGM.advInfGraphIsoBackInfGraphReverse_of_mod_four_eq_three`.
3. **Contravariant isomorphism for odd $q \not\equiv 1 \bmod 8$**
   (Corollaries `\label{node-reversal}` and `\label{introduction reversal}`):
   `AGM.advInfGraphIsoBackInfGraphReverse` and `AGM.backInfGraphReverseIsoAdvInfGraph`.
4. **Non-lifting of the ratio involution $\sigma$ over $\mathbb{F}_{29}$**
   (Remark `\label{no sigma-lifting}`):
   `AGM.not_exists_iso_compatible_with_sigma_f29`.

## Main declarations

- `AGM.cycSuccPermFiveModEight`, `AGM.advInfGraphIsoDepthTwoJellyfish`,
  `AGM.backInfGraphIsoDepthTwoJellyfishReverse`,
  `AGM.advInfGraphIsoBackInfGraphReverse_of_mod_eight_eq_five`
- `AGM.existsUnique_parent_mem_backSet_one_of_mod_four_eq_three`,
  `AGM.backInfSet_eq_backSet_one_of_mod_four_eq_three`,
  `AGM.existsUnique_adj_backInfGraph_of_mod_four_eq_three`, `AGM.cycSuccPermThreeModFour`,
  `AGM.advInfGraphIsoDepthOneJellyfish`, `AGM.backInfGraphIsoDepthOneJellyfishReverse`,
  `AGM.advInfGraphIsoBackInfGraphReverse_of_mod_four_eq_three`
- `AGM.advInfGraphIsoBackInfGraphReverse`, `AGM.backInfGraphReverseIsoAdvInfGraph`
- `AGM.not_exists_iso_compatible_with_sigma_f29`

## Source correspondence

- Compiled TeX source (`submission-with-bbl.tex`):
  - Section 1 Theorem `\label{3mod4results}` (5) (line 246):
    `AGM.advInfGraphIsoDepthOneJellyfish`.
  - Section 1 Theorem `\label{5mod8results}` (5) (line 266) & Section 7.1 (line 797):
    `AGM.advInfGraphIsoDepthTwoJellyfish`.
  - Section 1 Theorem `\label{5mod8backtrackingresults}` (5) (line 293) & Section 7.3 (line 807):
    `AGM.backInfGraphIsoDepthTwoJellyfishReverse`.
  - Section 1 Corollary `\label{introduction reversal}` (lines 307–309) & Section 7.2 (line 802):
    `AGM.backInfGraphReverseIsoAdvInfGraph`, `AGM.advInfGraphIsoBackInfGraphReverse`.
  - Section 6 Theorem `\label{tentacle colon structure}` (lines 723–735):
    `AGM.advInfGraphIsoDepthTwoJellyfish`, `AGM.backInfGraphIsoDepthTwoJellyfishReverse`.
  - Section 6 Corollary `\label{node-reversal}` (lines 741–749):
    `AGM.advInfGraphIsoBackInfGraphReverse`, `AGM.backInfGraphReverseIsoAdvInfGraph`.
  - Section 6 Remark `\label{no sigma-lifting}` (lines 752–783):
    `AGM.not_exists_iso_compatible_with_sigma_f29`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_07973

namespace AGM

/-- Reversal of a digraph isomorphism `D.Iso E` to `D.reverse.Iso E.reverse`. -/
def isoReverse {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.reverse.Iso E.reverse where
  toEquiv := φ.toEquiv
  map_rel_iff' := φ.map_rel_iff

/-- First projection of membership in `cycSet K`. -/
theorem mem_advInfSet_of_cyc {K : Type*} [Field K] {u : nodeSet K} (hu : u ∈ cycSet K) :
    u ∈ advInfSet K :=
  ((mem_cycSet_iff u).mp hu).1

/-- Second projection of membership in `cycSet K`. -/
theorem mem_backInfSet_of_cyc {K : Type*} [Field K] {u : nodeSet K} (hu : u ∈ cycSet K) :
    u ∈ backInfSet K :=
  ((mem_cycSet_iff u).mp hu).2

/-- Package a cycle-successor permutation on `cycSet K` from unique forward and backward steps on
`advInfSet K` and `backInfSet K`. -/
noncomputable def cycPermOfUniqueStep {K : Type*} [Field K]
    (hadv_uniq : ∀ u : advInfSet K, ∃! v : advInfSet K, (advInfGraph K).Adj u v)
    (hback_uniq : ∀ u : backInfSet K, ∃! v : backInfSet K, (backInfGraph K).Adj v u)
    (hback_step : ∀ {x y : nodeSet K}, (graph K).Adj x y → x ∈ backInfSet K → y ∈ backInfSet K)
    (hadv_step : ∀ {x y : nodeSet K}, (graph K).Adj x y → y ∈ advInfSet K → x ∈ advInfSet K) :
    Equiv.Perm (cycSet K) where
  toFun c :=
    let v := Classical.choose (hadv_uniq ⟨c.1, mem_advInfSet_of_cyc c.2⟩)
    have hv : (graph K).Adj c.1 v.1 :=
      (graph_adj c.1 v.1).mpr ((advInfGraph_adj ⟨c.1, mem_advInfSet_of_cyc c.2⟩ v).mp
        (Classical.choose_spec (hadv_uniq ⟨c.1, mem_advInfSet_of_cyc c.2⟩)).1)
    ⟨v.1, (mem_cycSet_iff v.1).mpr ⟨v.2, hback_step hv (mem_backInfSet_of_cyc c.2)⟩⟩
  invFun c :=
    let p := Classical.choose (hback_uniq ⟨c.1, mem_backInfSet_of_cyc c.2⟩)
    have hp : (graph K).Adj p.1 c.1 :=
      (graph_adj p.1 c.1).mpr ((backInfGraph_adj p ⟨c.1, mem_backInfSet_of_cyc c.2⟩).mp
        (Classical.choose_spec (hback_uniq ⟨c.1, mem_backInfSet_of_cyc c.2⟩)).1)
    ⟨p.1, (mem_cycSet_iff p.1).mpr ⟨hadv_step hp (mem_advInfSet_of_cyc c.2), p.2⟩⟩
  left_inv c := by
    dsimp only
    let v := Classical.choose (hadv_uniq ⟨c.1, mem_advInfSet_of_cyc c.2⟩)
    have hv : (graph K).Adj c.1 v.1 :=
      (graph_adj c.1 v.1).mpr ((advInfGraph_adj ⟨c.1, mem_advInfSet_of_cyc c.2⟩ v).mp
        (Classical.choose_spec (hadv_uniq ⟨c.1, mem_advInfSet_of_cyc c.2⟩)).1)
    let vb : backInfSet K := ⟨v.1, hback_step hv (mem_backInfSet_of_cyc c.2)⟩
    have huniq := (Classical.choose_spec (hback_uniq vb)).2 ⟨c.1, mem_backInfSet_of_cyc c.2⟩
      ((backInfGraph_adj ⟨c.1, mem_backInfSet_of_cyc c.2⟩ vb).mpr ((graph_adj c.1 v.1).mp hv))
    exact Subtype.ext (congrArg Subtype.val huniq).symm
  right_inv c := by
    dsimp only
    let p := Classical.choose (hback_uniq ⟨c.1, mem_backInfSet_of_cyc c.2⟩)
    have hp : (graph K).Adj p.1 c.1 :=
      (graph_adj p.1 c.1).mpr ((backInfGraph_adj p ⟨c.1, mem_backInfSet_of_cyc c.2⟩).mp
        (Classical.choose_spec (hback_uniq ⟨c.1, mem_backInfSet_of_cyc c.2⟩)).1)
    let pa : advInfSet K := ⟨p.1, hadv_step hp (mem_advInfSet_of_cyc c.2)⟩
    have huniq := (Classical.choose_spec (hadv_uniq pa)).2 ⟨c.1, mem_advInfSet_of_cyc c.2⟩
      ((advInfGraph_adj pa ⟨c.1, mem_advInfSet_of_cyc c.2⟩).mpr ((graph_adj p.1 c.1).mp hp))
    exact Subtype.ext (congrArg Subtype.val huniq).symm

/-! ### Depth-2 Y-Shaped Jellyfish Structure for $q \equiv 5 \bmod 8$ -/

section FiveModEightJellyfish

variable {F : Type*} [Field F] [Finite F]

theorem mem_backInfSet_of_adj_fiveModEight (hq : Nat.card F % 8 = 5)
    {x y : nodeSet F} (hxy : (graph F).Adj x y) (hx : x ∈ backInfSet F) : y ∈ backInfSet F := by
  rw [backInfSet_eq_backSet_two_of_mod_eight_eq_five hq] at hx ⊢
  exact (mem_backSet_succ_iff 1 y).mpr
    ⟨x, Digraph.backSet_antitone (graph F) (by decide : 1 ≤ 2) hx, hxy⟩

theorem mem_advInfSet_of_adj_fiveModEight (hq : Nat.card F % 8 = 5)
    {x y : nodeSet F} (hxy : (graph F).Adj x y) (hy : y ∈ advInfSet F) : x ∈ advInfSet F := by
  rw [advInfSet_eq_advSet_two_of_mod_eight_eq_five hq] at hy ⊢
  exact (mem_advSet_succ_iff 1 x).mpr
    ⟨y, Digraph.advSet_succ_subset (graph F) 1 hy, hxy⟩

theorem uniq_child_fiveModEight (hq : Nat.card F % 8 = 5) {u v₁ v₂ : nodeSet F}
    (huv₁ : (graph F).Adj u v₁) (hv₁ : v₁ ∈ advInfSet F)
    (huv₂ : (graph F).Adj u v₂) (hv₂ : v₂ ∈ advInfSet F) : v₁ = v₂ := by
  have hu : u ∈ advInfSet F := mem_advInfSet_of_adj_fiveModEight hq huv₁ hv₁
  have h := (Classical.choose_spec
    (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq ⟨u, hu⟩)).2
  exact congrArg Subtype.val
    ((h ⟨v₁, hv₁⟩ ((advInfGraph_adj ⟨u, hu⟩ ⟨v₁, hv₁⟩).mpr ((graph_adj u v₁).mp huv₁))).trans
      (h ⟨v₂, hv₂⟩ ((advInfGraph_adj ⟨u, hu⟩ ⟨v₂, hv₂⟩).mpr ((graph_adj u v₂).mp huv₂))).symm)

theorem uniq_parent_fiveModEight (hq : Nat.card F % 8 = 5) {u v₁ v₂ : nodeSet F}
    (hv₁u : (graph F).Adj v₁ u) (hv₁ : v₁ ∈ backInfSet F)
    (hv₂u : (graph F).Adj v₂ u) (hv₂ : v₂ ∈ backInfSet F) : v₁ = v₂ := by
  have hu : u ∈ backInfSet F := mem_backInfSet_of_adj_fiveModEight hq hv₁u hv₁
  have h := (Classical.choose_spec
    (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq ⟨u, hu⟩)).2
  exact congrArg Subtype.val
    ((h ⟨v₁, hv₁⟩ ((backInfGraph_adj ⟨v₁, hv₁⟩ ⟨u, hu⟩).mpr ((graph_adj v₁ u).mp hv₁u))).trans
      (h ⟨v₂, hv₂⟩ ((backInfGraph_adj ⟨v₂, hv₂⟩ ⟨u, hu⟩).mpr ((graph_adj v₂ u).mp hv₂u))).symm)

/-- For `q ≡ 5 (mod 8)`, the cyclic nodes `S_{\mathbb{F}_q}^{\mathrm{cyc}}` form disjoint simple
cycles under the cycle-successor permutation `cycSuccPermFiveModEight hq`. -/
noncomputable def cycSuccPermFiveModEight (hq : Nat.card F % 8 = 5) :
    Equiv.Perm (cycSet F) :=
  cycPermOfUniqueStep
    (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq)
    (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq)
    (mem_backInfSet_of_adj_fiveModEight hq)
    (mem_advInfSet_of_adj_fiveModEight hq)

theorem cycSuccPermFiveModEight_adj (hq : Nat.card F % 8 = 5) (c : cycSet F) :
    (graph F).Adj c.1 (cycSuccPermFiveModEight hq c).1 :=
  (graph_adj c.1 _).mpr ((advInfGraph_adj ⟨c.1, mem_advInfSet_of_cyc c.2⟩ _).mp
    (Classical.choose_spec
      (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq
        ⟨c.1, mem_advInfSet_of_cyc c.2⟩)).1)

theorem cycSuccPermFiveModEight_symm_adj (hq : Nat.card F % 8 = 5) (c : cycSet F) :
    (graph F).Adj ((cycSuccPermFiveModEight hq).symm c).1 c.1 :=
  (graph_adj _ c.1).mpr ((backInfGraph_adj _ ⟨c.1, mem_backInfSet_of_cyc c.2⟩).mp
    (Classical.choose_spec
      (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq
        ⟨c.1, mem_backInfSet_of_cyc c.2⟩)).1)

theorem eq_cycSuccPermFiveModEight_of_adj (hq : Nat.card F % 8 = 5) {c : cycSet F}
    {v : nodeSet F} (hcv : (graph F).Adj c.1 v) (hv : v ∈ advInfSet F) :
    v = (cycSuccPermFiveModEight hq c).1 :=
  uniq_child_fiveModEight hq hcv hv (cycSuccPermFiveModEight_adj hq c)
    (mem_advInfSet_of_cyc (cycSuccPermFiveModEight hq c).2)

theorem eq_cycSuccPermFiveModEight_symm_of_adj (hq : Nat.card F % 8 = 5) {c : cycSet F}
    {v : nodeSet F} (hvc : (graph F).Adj v c.1) (hv : v ∈ backInfSet F) :
    v = ((cycSuccPermFiveModEight hq).symm c).1 :=
  uniq_parent_fiveModEight hq hvc hv (cycSuccPermFiveModEight_symm_adj hq c)
    (mem_backInfSet_of_cyc ((cycSuccPermFiveModEight hq).symm c).2)

/-- The depth-1 tentacle stem `swapNode ((cycSuccPermFiveModEight hq).symm c).1` attached to
`c : cycSet F` when `q ≡ 5 (mod 8)`. -/
noncomputable def tentacleStemFiveModEight (hq : Nat.card F % 8 = 5) (c : cycSet F) :
    advInfSet F :=
  let p₀ := ((cycSuccPermFiveModEight hq).symm c).1
  ⟨swapNode p₀, mem_advInfSet_of_adj_fiveModEight hq
    ((adj_swapNode_iff p₀ c.1).mpr (cycSuccPermFiveModEight_symm_adj hq c))
    (mem_advInfSet_of_cyc c.2)⟩

theorem tentacleStemFiveModEight_mem_backSet_one (hq : Nat.card F % 8 = 5) (c : cycSet F) :
    (tentacleStemFiveModEight hq c).1 ∈ backSet F 1 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hneg1_sq : IsSquare (-1 : F) := isSquare_neg_one_of_mod_four_eq_one (by omega)
  let p₀ := ((cycSuccPermFiveModEight hq).symm c).1
  have hp₀_back2 : p₀ ∈ backSet F 2 :=
    (Set.ext_iff.mp (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq) _).mp
      (mem_backInfSet_of_cyc ((cycSuccPermFiveModEight hq).symm c).2)
  exact (swapNode_mem_backSet_one_iff hneg1_sq p₀).mpr
    (Digraph.backSet_antitone (graph F) (by decide : 1 ≤ 2) hp₀_back2)

/-- Explicit bijection `cycSet F × Fin 4 → advInfSet F` enumerating the bell-head cycles (`0`),
depth-1 tentacle stems (`1`), and depth-0 tentacle leaves (`2, 3`) for `q ≡ 5 (mod 8)`. -/
noncomputable def depthTwoTentacleMap (hq : Nat.card F % 8 = 5) :
    cycSet F × Fin 4 → advInfSet F
  | (c, ⟨0, _⟩) => ⟨c.1, mem_advInfSet_of_cyc c.2⟩
  | (c, ⟨1, _⟩) => tentacleStemFiveModEight hq c
  | (c, ⟨2, _⟩) =>
    have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
    let g₀ := Classical.choose ((mem_backSet_succ_iff 0
      (tentacleStemFiveModEight hq c).1).mp (tentacleStemFiveModEight_mem_backSet_one hq c))
    have hg₀ : (graph F).Adj g₀ (tentacleStemFiveModEight hq c).1 :=
      (Classical.choose_spec ((mem_backSet_succ_iff 0
        (tentacleStemFiveModEight hq c).1).mp (tentacleStemFiveModEight_mem_backSet_one hq c))).2
    ⟨g₀, mem_advInfSet_of_adj_fiveModEight hq hg₀ (tentacleStemFiveModEight hq c).2⟩
  | (c, ⟨3, _⟩) =>
    have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
    let g₀ := Classical.choose ((mem_backSet_succ_iff 0
      (tentacleStemFiveModEight hq c).1).mp (tentacleStemFiveModEight_mem_backSet_one hq c))
    have hg₀ : (graph F).Adj g₀ (tentacleStemFiveModEight hq c).1 :=
      (Classical.choose_spec ((mem_backSet_succ_iff 0
        (tentacleStemFiveModEight hq c).1).mp (tentacleStemFiveModEight_mem_backSet_one hq c))).2
    ⟨swapNode g₀, mem_advInfSet_of_adj_fiveModEight hq
      ((adj_swapNode_iff g₀ _).mpr hg₀) (tentacleStemFiveModEight hq c).2⟩

private theorem depthTwoTentacleMap_props (hq : Nat.card F % 8 = 5) (c : cycSet F) :
    ((depthTwoTentacleMap hq (c, 0)).1 ∈ backSet F 2 ∧
      (depthTwoTentacleMap hq (c, 1)).1 ∈ backSet F 1 ∧
      (depthTwoTentacleMap hq (c, 1)).1 ∉ backSet F 2 ∧
      (depthTwoTentacleMap hq (c, 2)).1 ∉ backSet F 1 ∧
      (depthTwoTentacleMap hq (c, 3)).1 ∉ backSet F 1) ∧
    ((graph F).Adj (depthTwoTentacleMap hq (c, 1)).1 (depthTwoTentacleMap hq (c, 0)).1 ∧
      (graph F).Adj (depthTwoTentacleMap hq (c, 2)).1 (depthTwoTentacleMap hq (c, 1)).1 ∧
      (graph F).Adj (depthTwoTentacleMap hq (c, 3)).1 (depthTwoTentacleMap hq (c, 1)).1) := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hneg1_sq : IsSquare (-1 : F) := isSquare_neg_one_of_mod_four_eq_one (by omega)
  have hneg1_n4 : ¬ IsFourthPower (-1 : F) := not_isFourthPower_neg_one_of_mod_eight_eq_five hq
  let p₀ := ((cycSuccPermFiveModEight hq).symm c).1
  have hp₀_b2 : p₀ ∈ backSet F 2 :=
    (Set.ext_iff.mp (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq) _).mp
      (mem_backInfSet_of_cyc ((cycSuccPermFiveModEight hq).symm c).2)
  have hp₁_b1 : (tentacleStemFiveModEight hq c).1 ∈ backSet F 1 :=
    tentacleStemFiveModEight_mem_backSet_one hq c
  have hp₁_nb2 : (tentacleStemFiveModEight hq c).1 ∉ backSet F 2 := fun h2 ↦
    swapNode_ne_self p₀ (not_both_parents_mem_backSet_two hneg1_n4
      ((adj_swapNode_iff p₀ c.1).mpr (cycSuccPermFiveModEight_symm_adj hq c))
      (cycSuccPermFiveModEight_symm_adj hq c) h2 hp₀_b2)
  have hg₀_adj : (graph F).Adj (depthTwoTentacleMap hq (c, 2)).1
      (tentacleStemFiveModEight hq c).1 :=
    (Classical.choose_spec ((mem_backSet_succ_iff 0
      (tentacleStemFiveModEight hq c).1).mp hp₁_b1)).2
  have hg₀_nb1 : (depthTwoTentacleMap hq (c, 2)).1 ∉ backSet F 1 := fun h1 ↦
    hp₁_nb2 ⟨_, h1, hg₀_adj⟩
  refine ⟨⟨(Set.ext_iff.mp (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq) _).mp
    (mem_backInfSet_of_cyc c.2), hp₁_b1, hp₁_nb2, hg₀_nb1,
    fun h1 ↦ hg₀_nb1 ((swapNode_mem_backSet_one_iff hneg1_sq _).mp h1)⟩,
    (adj_swapNode_iff p₀ c.1).mpr (cycSuccPermFiveModEight_symm_adj hq c), hg₀_adj,
    (adj_swapNode_iff _ _).mpr hg₀_adj⟩

theorem depthTwoTentacleMap_bijective (hq : Nat.card F % 8 = 5) :
    Function.Bijective (depthTwoTentacleMap hq) := by
  constructor
  · rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
    have hval : (depthTwoTentacleMap hq (c₁, i₁)).1 = (depthTwoTentacleMap hq (c₂, i₂)).1 :=
      congrArg Subtype.val heq
    obtain ⟨⟨hc₁0, hc₁1, hc₁1n, hc₁2, hc₁3⟩, ha₁1, ha₁2, ha₁3⟩ := depthTwoTentacleMap_props hq c₁
    obtain ⟨⟨hc₂0, hc₂1, hc₂1n, hc₂2, hc₂3⟩, ha₂1, ha₂2, ha₂3⟩ := depthTwoTentacleMap_props hq c₂
    have hpar1 : ∀ {x y : nodeSet F}, (graph F).Adj x (depthTwoTentacleMap hq (c₁, 1)).1 →
        (graph F).Adj y (depthTwoTentacleMap hq (c₂, 1)).1 → x = y → c₁ = c₂ := by
      intro x y hx hy hxy
      have hp : (depthTwoTentacleMap hq (c₁, 1)).1 = (depthTwoTentacleMap hq (c₂, 1)).1 :=
        uniq_child_fiveModEight hq hx (depthTwoTentacleMap hq (c₁, 1)).2
          (hxy ▸ hy) (depthTwoTentacleMap hq (c₂, 1)).2
      exact Subtype.ext (uniq_child_fiveModEight hq ha₁1 (mem_advInfSet_of_cyc c₁.2)
        (hp ▸ ha₂1) (mem_advInfSet_of_cyc c₂.2))
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
    · exact Prod.ext (Subtype.ext hval) rfl
    · rw [hval] at hc₁0; exact absurd hc₁0 hc₂1n
    · rw [hval] at hc₁0
      exact absurd (Digraph.backSet_antitone (graph F) (by decide : 1 ≤ 2) hc₁0) hc₂2
    · rw [hval] at hc₁0
      exact absurd (Digraph.backSet_antitone (graph F) (by decide : 1 ≤ 2) hc₁0) hc₂3
    · rw [← hval] at hc₂0; exact absurd hc₂0 hc₁1n
    · rw [hval] at ha₁1
      exact Prod.ext (Subtype.ext (uniq_child_fiveModEight hq ha₁1 (mem_advInfSet_of_cyc c₁.2)
        ha₂1 (mem_advInfSet_of_cyc c₂.2))) rfl
    · rw [hval] at hc₁1; exact absurd hc₁1 hc₂2
    · rw [hval] at hc₁1; exact absurd hc₁1 hc₂3
    · rw [hval] at hc₁2
      exact absurd (Digraph.backSet_antitone (graph F) (by decide : 1 ≤ 2) hc₂0) hc₁2
    · rw [← hval] at hc₂1; exact absurd hc₂1 hc₁2
    · exact Prod.ext (hpar1 ha₁2 ha₂2 hval) rfl
    · have hc := hpar1 ha₁2 ha₂3 hval; subst hc
      exact absurd hval.symm (swapNode_ne_self (depthTwoTentacleMap hq (c₁, 2)).1)
    · rw [hval] at hc₁3
      exact absurd (Digraph.backSet_antitone (graph F) (by decide : 1 ≤ 2) hc₂0) hc₁3
    · rw [← hval] at hc₂1; exact absurd hc₂1 hc₁3
    · have hc := hpar1 ha₁3 ha₂2 hval; subst hc
      exact absurd hval (swapNode_ne_self (depthTwoTentacleMap hq (c₁, 2)).1)
    · exact Prod.ext (hpar1 ha₁3 ha₂3 hval) rfl
  · intro u
    by_cases hu_b2 : u.1 ∈ backSet F 2
    · exact ⟨(⟨u.1, (mem_cycSet_iff u.1).mpr
        ⟨u.2, (Set.ext_iff.mp (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq) _).mpr
          hu_b2⟩⟩, 0),
        Subtype.ext rfl⟩
    · let v := Classical.choose (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq u)
      have huv : (graph F).Adj u.1 v.1 := (graph_adj u.1 v.1).mpr ((advInfGraph_adj u v).mp
        (Classical.choose_spec (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq u)).1)
      by_cases hv_b2 : v.1 ∈ backSet F 2
      · let c : cycSet F := ⟨v.1, (mem_cycSet_iff v.1).mpr
          ⟨v.2, (Set.ext_iff.mp (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq) _).mpr hv_b2⟩⟩
        rcases (adj_parent_iff_eq_or_eq_swap (cycSuccPermFiveModEight_symm_adj hq c)).mp huv with
          heq | hswap
        · exact absurd (heq ▸ (Set.ext_iff.mp
            (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq) _).mp
            (mem_backInfSet_of_cyc ((cycSuccPermFiveModEight hq).symm c).2)) hu_b2
        · exact ⟨(c, 1), Subtype.ext hswap.symm⟩
      · let w := Classical.choose (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq v)
        have hvw : (graph F).Adj v.1 w.1 := (graph_adj v.1 w.1).mpr ((advInfGraph_adj v w).mp
          (Classical.choose_spec (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq v)).1)
        let c : cycSet F := ⟨w.1, (mem_cycSet_iff w.1).mpr
          ⟨w.2, (Set.ext_iff.mp (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq) _).mpr
            ⟨v.1, ⟨u.1, trivial, huv⟩, hvw⟩⟩⟩
        have hv_p₁ : v.1 = (depthTwoTentacleMap hq (c, 1)).1 := by
          rcases (adj_parent_iff_eq_or_eq_swap (cycSuccPermFiveModEight_symm_adj hq c)).mp hvw with
            heq | hswap
          · exact absurd (heq ▸ (Set.ext_iff.mp
              (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq) _).mp
              (mem_backInfSet_of_cyc ((cycSuccPermFiveModEight hq).symm c).2)) hv_b2
          · exact hswap
        rcases (adj_parent_iff_eq_or_eq_swap (depthTwoTentacleMap_props hq c).2.2.1).mp
            (hv_p₁ ▸ huv) with hu_eq | hu_swap
        · exact ⟨(c, 2), Subtype.ext hu_eq.symm⟩
        · exact ⟨(c, 3), Subtype.ext hu_swap.symm⟩

/-- **Theorem `\label{tentacle colon structure}` (first half) & Theorem
`\label{5mod8results}` (5)**: for `q ≡ 5 (mod 8)`,
`F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` is isomorphic as a directed graph to
`depthTwoJellyfish (cycSuccPermFiveModEight hq)`. -/
noncomputable def advInfGraphIsoDepthTwoJellyfish (hq : Nat.card F % 8 = 5) :
    (advInfGraph F).Iso (depthTwoJellyfish (cycSuccPermFiveModEight hq)) :=
  RelIso.symm
    { toEquiv := Equiv.ofBijective (depthTwoTentacleMap hq) (depthTwoTentacleMap_bijective hq)
      map_rel_iff' := by
        rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
        simp only [Equiv.ofBijective_apply, advInfGraph_adj]
        have hinj := (depthTwoTentacleMap_bijective hq).1
        obtain ⟨_, ha1, ha2, ha3⟩ := depthTwoTentacleMap_props hq c₁
        constructor
        · intro hadj
          fin_cases i₁
          · have h0 : (depthTwoTentacleMap hq (c₁, (fun i ↦ i) ⟨0, by decide⟩)).1 = c₁.1 := rfl
            rw [h0] at hadj
            have hpair := @hinj (c₂, i₂) (cycSuccPermFiveModEight hq c₁, 0)
              (Subtype.ext (uniq_child_fiveModEight hq hadj
                (depthTwoTentacleMap hq (c₂, i₂)).2 (cycSuccPermFiveModEight_adj hq c₁)
                (mem_advInfSet_of_cyc (cycSuccPermFiveModEight hq c₁).2)))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthTwoJellyfish_adj]
          · have h1 : (depthTwoTentacleMap hq (c₁, (fun i ↦ i) ⟨1, by decide⟩)).1 =
                (depthTwoTentacleMap hq (c₁, 1)).1 := rfl
            rw [h1] at hadj
            have hpair := hinj (Subtype.ext (uniq_child_fiveModEight hq hadj
              (depthTwoTentacleMap hq (c₂, i₂)).2 ha1 (mem_advInfSet_of_cyc c₁.2)))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthTwoJellyfish_adj]
          · have h2 : (depthTwoTentacleMap hq (c₁, (fun i ↦ i) ⟨2, by decide⟩)).1 =
                (depthTwoTentacleMap hq (c₁, 2)).1 := rfl
            rw [h2] at hadj
            have hpair := hinj (Subtype.ext (uniq_child_fiveModEight hq hadj
              (depthTwoTentacleMap hq (c₂, i₂)).2 ha2 (depthTwoTentacleMap hq (c₁, 1)).2))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthTwoJellyfish_adj]
          · have h3 : (depthTwoTentacleMap hq (c₁, (fun i ↦ i) ⟨3, by decide⟩)).1 =
                (depthTwoTentacleMap hq (c₁, 3)).1 := rfl
            rw [h3] at hadj
            have hpair := hinj (Subtype.ext (uniq_child_fiveModEight hq hadj
              (depthTwoTentacleMap hq (c₂, i₂)).2 ha3 (depthTwoTentacleMap hq (c₁, 1)).2))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthTwoJellyfish_adj]
        · intro hadj
          simp only [depthTwoJellyfish_adj, Prod.mk.injEq] at hadj
          rcases hadj with ⟨hi₁, rfl, hi₂⟩ | ⟨hi₁, rfl, hi₂⟩ | ⟨hi₁, rfl, hi₂⟩
          · subst hi₁ hi₂; exact cycSuccPermFiveModEight_adj hq c₁
          · subst hi₁ hi₂; exact ha1
          · subst hi₂; rcases hi₁ with rfl | rfl <;> assumption }

/-- The depth-1 colon stem (unique non-cyclic child of `c : cycSet F`) when `q ≡ 5 (mod 8)`. -/
noncomputable def colonStemFiveModEight (hq : Nat.card F % 8 = 5) (c : cycSet F) :
    backInfSet F :=
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  let s₁ := Classical.choose (neg_child_mem_and_adj (cycSuccPermFiveModEight_adj hq c))
  have hs₁ : (graph F).Adj c.1 s₁ :=
    (Classical.choose_spec (neg_child_mem_and_adj (cycSuccPermFiveModEight_adj hq c))).2.1
  ⟨s₁, mem_backInfSet_of_adj_fiveModEight hq hs₁ (mem_backInfSet_of_cyc c.2)⟩

theorem colonStemFiveModEight_mem_advSet_one (hq : Nat.card F % 8 = 5) (c : cycSet F) :
    (colonStemFiveModEight hq c).1 ∈ advSet F 1 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hneg1_sq : IsSquare (-1 : F) := isSquare_neg_one_of_mod_four_eq_one (by omega)
  have hc_a2 : c.1 ∈ advSet F 2 :=
    (Set.ext_iff.mp (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq) _).mp
      (mem_advInfSet_of_cyc c.2)
  exact children_mem_advSet_one_of_mem_advSet_two hneg1_sq hc_a2
    (Classical.choose_spec (neg_child_mem_and_adj (cycSuccPermFiveModEight_adj hq c))).2.1

/-- Explicit bijection `cycSet F × Fin 4 → backInfSet F` enumerating the bell-head cycles (`0`),
depth-1 colon stems (`1`), and depth-0 colon leaves (`2, 3`) for `q ≡ 5 (mod 8)`. -/
noncomputable def depthTwoColonMap (hq : Nat.card F % 8 = 5) :
    cycSet F × Fin 4 → backInfSet F
  | (c, ⟨0, _⟩) => ⟨c.1, mem_backInfSet_of_cyc c.2⟩
  | (c, ⟨1, _⟩) => colonStemFiveModEight hq c
  | (c, ⟨2, _⟩) =>
    have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
    let l₀ := Classical.choose ((mem_advSet_succ_iff 0
      (colonStemFiveModEight hq c).1).mp (colonStemFiveModEight_mem_advSet_one hq c))
    have hl₀ : (graph F).Adj (colonStemFiveModEight hq c).1 l₀ :=
      (Classical.choose_spec ((mem_advSet_succ_iff 0
        (colonStemFiveModEight hq c).1).mp (colonStemFiveModEight_mem_advSet_one hq c))).2
    ⟨l₀, mem_backInfSet_of_adj_fiveModEight hq hl₀ (colonStemFiveModEight hq c).2⟩
  | (c, ⟨3, _⟩) =>
    have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
    let l₀ := Classical.choose ((mem_advSet_succ_iff 0
      (colonStemFiveModEight hq c).1).mp (colonStemFiveModEight_mem_advSet_one hq c))
    have hl₀ : (graph F).Adj (colonStemFiveModEight hq c).1 l₀ :=
      (Classical.choose_spec ((mem_advSet_succ_iff 0
        (colonStemFiveModEight hq c).1).mp (colonStemFiveModEight_mem_advSet_one hq c))).2
    let l₁ := Classical.choose (neg_child_mem_and_adj hl₀)
    have hl₁ : (graph F).Adj (colonStemFiveModEight hq c).1 l₁ :=
      (Classical.choose_spec (neg_child_mem_and_adj hl₀)).2.1
    ⟨l₁, mem_backInfSet_of_adj_fiveModEight hq hl₁ (colonStemFiveModEight hq c).2⟩

private theorem depthTwoColonMap_props (hq : Nat.card F % 8 = 5) (c : cycSet F) :
    ((depthTwoColonMap hq (c, 0)).1 ∈ advSet F 2 ∧
      (depthTwoColonMap hq (c, 1)).1 ∈ advSet F 1 ∧
      (depthTwoColonMap hq (c, 1)).1 ∉ advSet F 2 ∧
      (depthTwoColonMap hq (c, 2)).1 ∉ advSet F 1 ∧
      (depthTwoColonMap hq (c, 3)).1 ∉ advSet F 1) ∧
    ((graph F).Adj (depthTwoColonMap hq (c, 0)).1 (depthTwoColonMap hq (c, 1)).1 ∧
      (graph F).Adj (depthTwoColonMap hq (c, 1)).1 (depthTwoColonMap hq (c, 2)).1 ∧
      (graph F).Adj (depthTwoColonMap hq (c, 1)).1 (depthTwoColonMap hq (c, 3)).1) ∧
    (depthTwoColonMap hq (c, 3)).1 ≠ (depthTwoColonMap hq (c, 2)).1 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hneg1_n4 : ¬ IsFourthPower (-1 : F) := not_isFourthPower_neg_one_of_mod_eight_eq_five hq
  have hc_a2 : c.1 ∈ advSet F 2 :=
    (Set.ext_iff.mp (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq) _).mp
      (mem_advInfSet_of_cyc c.2)
  have hc'_a2 : (cycSuccPermFiveModEight hq c).1 ∈ advSet F 2 :=
    (Set.ext_iff.mp (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq) _).mp
      (mem_advInfSet_of_cyc (cycSuccPermFiveModEight hq c).2)
  have hs₁_spec := Classical.choose_spec (neg_child_mem_and_adj (cycSuccPermFiveModEight_adj hq c))
  have hs₁_a1 : (colonStemFiveModEight hq c).1 ∈ advSet F 1 :=
    colonStemFiveModEight_mem_advSet_one hq c
  have hs₁_na2 : (colonStemFiveModEight hq c).1 ∉ advSet F 2 := fun h2 ↦
    hs₁_spec.2.2 (not_both_children_mem_advSet_two hneg1_n4
      hs₁_spec.2.1 (cycSuccPermFiveModEight_adj hq c) h2 hc'_a2)
  have hl₀_adj : (graph F).Adj (colonStemFiveModEight hq c).1
      (depthTwoColonMap hq (c, 2)).1 :=
    (Classical.choose_spec ((mem_advSet_succ_iff 0
      (colonStemFiveModEight hq c).1).mp hs₁_a1)).2
  have hl₁_spec := Classical.choose_spec (neg_child_mem_and_adj hl₀_adj)
  exact ⟨⟨hc_a2, hs₁_a1, hs₁_na2, fun h1 ↦ hs₁_na2 ⟨_, h1, hl₀_adj⟩,
      fun h1 ↦ hs₁_na2 ⟨_, h1, hl₁_spec.2.1⟩⟩,
    ⟨hs₁_spec.2.1, hl₀_adj, hl₁_spec.2.1⟩, hl₁_spec.2.2⟩

theorem depthTwoColonMap_bijective (hq : Nat.card F % 8 = 5) :
    Function.Bijective (depthTwoColonMap hq) := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  constructor
  · rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
    have hval : (depthTwoColonMap hq (c₁, i₁)).1 = (depthTwoColonMap hq (c₂, i₂)).1 :=
      congrArg Subtype.val heq
    obtain ⟨⟨hc₁0, hc₁1, hc₁1n, hc₁2, hc₁3⟩, ⟨ha₁1, ha₁2, ha₁3⟩, hne₁⟩ :=
      depthTwoColonMap_props hq c₁
    obtain ⟨⟨hc₂0, hc₂1, hc₂1n, hc₂2, hc₂3⟩, ⟨ha₂1, ha₂2, ha₂3⟩, _⟩ :=
      depthTwoColonMap_props hq c₂
    have hpar1 : ∀ {x y : nodeSet F}, (graph F).Adj (depthTwoColonMap hq (c₁, 1)).1 x →
        (graph F).Adj (depthTwoColonMap hq (c₂, 1)).1 y → x = y → c₁ = c₂ := by
      intro x y hx hy hxy
      have hs : (depthTwoColonMap hq (c₁, 1)).1 = (depthTwoColonMap hq (c₂, 1)).1 :=
        uniq_parent_fiveModEight hq hx (depthTwoColonMap hq (c₁, 1)).2
          (hxy ▸ hy) (depthTwoColonMap hq (c₂, 1)).2
      exact Subtype.ext (uniq_parent_fiveModEight hq ha₁1 (mem_backInfSet_of_cyc c₁.2)
        (hs ▸ ha₂1) (mem_backInfSet_of_cyc c₂.2))
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
    · exact Prod.ext (Subtype.ext hval) rfl
    · rw [hval] at hc₁0; exact absurd hc₁0 hc₂1n
    · rw [hval] at hc₁0
      exact absurd (Digraph.advSet_succ_subset (graph F) 1 hc₁0) hc₂2
    · rw [hval] at hc₁0
      exact absurd (Digraph.advSet_succ_subset (graph F) 1 hc₁0) hc₂3
    · rw [← hval] at hc₂0; exact absurd hc₂0 hc₁1n
    · rw [hval] at ha₁1
      exact Prod.ext (Subtype.ext (uniq_parent_fiveModEight hq ha₁1 (mem_backInfSet_of_cyc c₁.2)
        ha₂1 (mem_backInfSet_of_cyc c₂.2))) rfl
    · rw [hval] at hc₁1; exact absurd hc₁1 hc₂2
    · rw [hval] at hc₁1; exact absurd hc₁1 hc₂3
    · rw [hval] at hc₁2
      exact absurd (Digraph.advSet_succ_subset (graph F) 1 hc₂0) hc₁2
    · rw [← hval] at hc₂1; exact absurd hc₂1 hc₁2
    · exact Prod.ext (hpar1 ha₁2 ha₂2 hval) rfl
    · have hc := hpar1 ha₁2 ha₂3 hval; subst hc
      exact absurd hval.symm hne₁
    · rw [hval] at hc₁3
      exact absurd (Digraph.advSet_succ_subset (graph F) 1 hc₂0) hc₁3
    · rw [← hval] at hc₂1; exact absurd hc₂1 hc₁3
    · have hc := hpar1 ha₁3 ha₂2 hval; subst hc
      exact absurd hval hne₁
    · exact Prod.ext (hpar1 ha₁3 ha₂3 hval) rfl
  · intro u
    by_cases hu_a2 : u.1 ∈ advSet F 2
    · exact ⟨(⟨u.1, (mem_cycSet_iff u.1).mpr
        ⟨(Set.ext_iff.mp (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq) _).mpr hu_a2, u.2⟩⟩, 0),
        Subtype.ext rfl⟩
    · let v := Classical.choose (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq u)
      have hvu : (graph F).Adj v.1 u.1 := (graph_adj v.1 u.1).mpr ((backInfGraph_adj v u).mp
        (Classical.choose_spec (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq u)).1)
      by_cases hv_a2 : v.1 ∈ advSet F 2
      · let c : cycSet F := ⟨v.1, (mem_cycSet_iff v.1).mpr
          ⟨(Set.ext_iff.mp (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq) _).mpr hv_a2, v.2⟩⟩
        have hs₁_spec := Classical.choose_spec
          (neg_child_mem_and_adj (cycSuccPermFiveModEight_adj hq c))
        rcases (adj_iff_eq_or_eq_neg (cycSuccPermFiveModEight_adj hq c)).mp hvu with heq | hneg
        · exact absurd (heq ▸ (Set.ext_iff.mp
            (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq) _).mp
            (mem_advInfSet_of_cyc (cycSuccPermFiveModEight hq c).2)) hu_a2
        · exact ⟨(c, 1), Subtype.ext (Subtype.ext (hs₁_spec.1.trans hneg.symm))⟩
      · let w := Classical.choose (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq v)
        have hwv : (graph F).Adj w.1 v.1 := (graph_adj w.1 v.1).mpr ((backInfGraph_adj w v).mp
          (Classical.choose_spec (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq v)).1)
        let c : cycSet F := ⟨w.1, (mem_cycSet_iff w.1).mpr
          ⟨(Set.ext_iff.mp (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq) _).mpr
            ⟨v.1, ⟨u.1, trivial, hvu⟩, hwv⟩, w.2⟩⟩
        have hs₁_spec := Classical.choose_spec
          (neg_child_mem_and_adj (cycSuccPermFiveModEight_adj hq c))
        have hv_s₁ : v.1 = (depthTwoColonMap hq (c, 1)).1 := by
          rcases (adj_iff_eq_or_eq_neg (cycSuccPermFiveModEight_adj hq c)).mp hwv with heq | hneg
          · exact absurd (heq ▸ (Set.ext_iff.mp
              (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq) _).mp
              (mem_advInfSet_of_cyc (cycSuccPermFiveModEight hq c).2)) hv_a2
          · exact Subtype.ext (hneg.trans hs₁_spec.1.symm)
        obtain ⟨_, ⟨_, hl₀_adj, _⟩, _⟩ := depthTwoColonMap_props hq c
        have hl₁_spec := Classical.choose_spec (neg_child_mem_and_adj hl₀_adj)
        rcases (adj_iff_eq_or_eq_neg hl₀_adj).mp (hv_s₁ ▸ hvu) with hu_eq | hu_neg
        · exact ⟨(c, 2), Subtype.ext hu_eq.symm⟩
        · exact ⟨(c, 3), Subtype.ext (Subtype.ext (hl₁_spec.1.trans hu_neg.symm))⟩

/-- Auxiliary isomorphism `backInfGraph F ≃ (depthTwoJellyfish σ⁻¹).reverse` for
`q ≡ 5 (mod 8)`. -/
noncomputable def backInfGraphIsoDepthTwoJellyfishInvReverse (hq : Nat.card F % 8 = 5) :
    (backInfGraph F).Iso (depthTwoJellyfish (cycSuccPermFiveModEight hq)⁻¹).reverse :=
  RelIso.symm
    { toEquiv := Equiv.ofBijective (depthTwoColonMap hq) (depthTwoColonMap_bijective hq)
      map_rel_iff' := by
        rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
        simp only [Equiv.ofBijective_apply, Digraph.reverse_adj, backInfGraph_adj]
        have hinj := (depthTwoColonMap_bijective hq).1
        obtain ⟨_, ⟨ha1, ha2, ha3⟩, _⟩ := depthTwoColonMap_props hq c₂
        constructor
        · intro hadj
          fin_cases i₂
          · have h0 : (depthTwoColonMap hq (c₂, (fun i ↦ i) ⟨0, by decide⟩)).1 = c₂.1 := rfl
            rw [h0] at hadj
            have hpair := @hinj (c₁, i₁) ((cycSuccPermFiveModEight hq).symm c₂, 0)
              (Subtype.ext (uniq_parent_fiveModEight hq hadj
                (depthTwoColonMap hq (c₁, i₁)).2 (cycSuccPermFiveModEight_symm_adj hq c₂)
                (mem_backInfSet_of_cyc ((cycSuccPermFiveModEight hq).symm c₂).2)))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthTwoJellyfish_adj]
          · have h1 : (depthTwoColonMap hq (c₂, (fun i ↦ i) ⟨1, by decide⟩)).1 =
                (depthTwoColonMap hq (c₂, 1)).1 := rfl
            rw [h1] at hadj
            have hpair := hinj (Subtype.ext (uniq_parent_fiveModEight hq hadj
              (depthTwoColonMap hq (c₁, i₁)).2 ha1 (mem_backInfSet_of_cyc c₂.2)))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthTwoJellyfish_adj]
          · have h2 : (depthTwoColonMap hq (c₂, (fun i ↦ i) ⟨2, by decide⟩)).1 =
                (depthTwoColonMap hq (c₂, 2)).1 := rfl
            rw [h2] at hadj
            have hpair := hinj (Subtype.ext (uniq_parent_fiveModEight hq hadj
              (depthTwoColonMap hq (c₁, i₁)).2 ha2 (depthTwoColonMap hq (c₂, 1)).2))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthTwoJellyfish_adj]
          · have h3 : (depthTwoColonMap hq (c₂, (fun i ↦ i) ⟨3, by decide⟩)).1 =
                (depthTwoColonMap hq (c₂, 3)).1 := rfl
            rw [h3] at hadj
            have hpair := hinj (Subtype.ext (uniq_parent_fiveModEight hq hadj
              (depthTwoColonMap hq (c₁, i₁)).2 ha3 (depthTwoColonMap hq (c₂, 1)).2))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthTwoJellyfish_adj]
        · intro hadj
          simp only [depthTwoJellyfish_adj, Prod.mk.injEq] at hadj
          rcases hadj with ⟨hi₂, rfl, hi₁⟩ | ⟨hi₂, rfl, hi₁⟩ | ⟨hi₂, rfl, hi₁⟩
          · subst hi₁ hi₂; exact cycSuccPermFiveModEight_symm_adj hq c₂
          · subst hi₁ hi₂; exact ha1
          · subst hi₁; rcases hi₂ with rfl | rfl <;> assumption }

/-- **Theorem `\label{tentacle colon structure}` (second half) & Theorem
`\label{5mod8backtrackingresults}` (5)**: for `q ≡ 5 (mod 8)`,
`F_{\mathbb{F}_q}^{\mathrm{back}_\infty}` is isomorphic to
`(depthTwoJellyfish (cycSuccPermFiveModEight hq)).reverse`. -/
noncomputable def backInfGraphIsoDepthTwoJellyfishReverse (hq : Nat.card F % 8 = 5) :
    (backInfGraph F).Iso (depthTwoJellyfish (cycSuccPermFiveModEight hq)).reverse :=
  (backInfGraphIsoDepthTwoJellyfishInvReverse hq).trans
    (isoReverse (depthTwoJellyfishIsoInv (cycSuccPermFiveModEight hq)).symm)

/-- **Corollary `\label{node-reversal}` (`q ≡ 5 (mod 8)` case)**:
`F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` is isomorphic to
`(F_{\mathbb{F}_q}^{\mathrm{back}_\infty}).reverse`. -/
noncomputable def advInfGraphIsoBackInfGraphReverse_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) :
    (advInfGraph F).Iso (backInfGraph F).reverse :=
  (advInfGraphIsoDepthTwoJellyfish hq).trans
    (isoReverse (backInfGraphIsoDepthTwoJellyfishReverse hq).symm)

end FiveModEightJellyfish

/-! ### Depth-1 Jellyfish Structure for $q \equiv 3 \bmod 4$ -/

section ThreeModFourJellyfish

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)`, backtracking on `S_F^{\mathrm{back}_1}` is
unique (every node in `S_F^{\mathrm{back}_1}` has a unique parent in `S_F^{\mathrm{back}_1}`). -/
theorem existsUnique_parent_mem_backSet_one_of_mod_four_eq_three
    (hq : Nat.card F % 4 = 3) {u : nodeSet F} (hu : u ∈ backSet F 1) :
    ∃! v : nodeSet F, (graph F).Adj v u ∧ v ∈ backSet F 1 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hns : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_mod_four_eq_three hq
  obtain ⟨v, _, hvu⟩ := hu
  let v' := swapNode v
  have hv'u : (graph F).Adj v' u := (adj_swapNode_iff v u).mpr hvu
  have hv_nz : v.1.1 ^ 2 - v.1.2 ^ 2 ≠ 0 := by
    have hnz := (mem_nodeSet_iff v.1).mp v.2
    rw [show v.1.1 ^ 2 - v.1.2 ^ 2 = (v.1.1 + v.1.2) * (v.1.1 - v.1.2) by ring]
    exact mul_ne_zero hnz.2.2.1 hnz.2.2.2
  have hv_or : IsSquare (v.1.1 ^ 2 - v.1.2 ^ 2) ∨ IsSquare (v'.1.1 ^ 2 - v'.1.2 ^ 2) := by
    have h1 : v'.1.1 ^ 2 - v'.1.2 ^ 2 = (-1 : F) * (v.1.1 ^ 2 - v.1.2 ^ 2) := by
      simp only [v', swapNode_fst, swapNode_snd]; ring
    by_cases hv_sq : IsSquare (v.1.1 ^ 2 - v.1.2 ^ 2)
    · exact .inl hv_sq
    · right
      let _ : Fintype F := Fintype.ofFinite F
      have hF : ringChar F ≠ 2 :=
        TauCeti.FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (by omega))
      rw [h1, FiniteField.isSquare_iff hF (mul_ne_zero (by simp) hv_nz), mul_pow]
      have hm1_pow : (-1 : F) ^ (Fintype.card F / 2) = -1 := by
        simpa [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_div_two_eq_neg_one hns
      have hv_pow : (v.1.1 ^ 2 - v.1.2 ^ 2) ^ (Fintype.card F / 2) = -1 := by
        simpa [Nat.card_eq_fintype_card] using
          TauCeti.FiniteField.pow_card_div_two_eq_neg_one hv_sq
      rw [hm1_pow, hv_pow]; ring
  have huniq : ∀ w₁ w₂ : nodeSet F, (graph F).Adj w₁ u → w₁ ∈ backSet F 1 →
      (graph F).Adj w₂ u → w₂ ∈ backSet F 1 → w₁ = w₂ := by
    intro w₁ w₂ hw₁u hw₁ hw₂u hw₂
    by_contra hne
    rcases (adj_parent_iff_eq_or_eq_swap hw₁u).mp hw₂u with rfl | rfl
    · exact hne rfl
    · rw [mem_backSet_one_iff] at hw₁ hw₂
      simp only [swapNode_fst, swapNode_snd] at hw₂
      have hw1_nz : w₁.1.1 ^ 2 - w₁.1.2 ^ 2 ≠ 0 := by
        have hnz := (mem_nodeSet_iff w₁.1).mp w₁.2
        rw [show w₁.1.1 ^ 2 - w₁.1.2 ^ 2 = (w₁.1.1 + w₁.1.2) * (w₁.1.1 - w₁.1.2) by ring]
        exact mul_ne_zero hnz.2.2.1 hnz.2.2.2
      obtain ⟨x, hx⟩ := hw₁
      obtain ⟨y, hy⟩ := hw₂
      refine hns ⟨y / x, ?_⟩
      calc (-1 : F) = (w₁.1.2 ^ 2 - w₁.1.1 ^ 2) / (w₁.1.1 ^ 2 - w₁.1.2 ^ 2) := by
            rw [show w₁.1.2 ^ 2 - w₁.1.1 ^ 2 = (-1 : F) * (w₁.1.1 ^ 2 - w₁.1.2 ^ 2) by ring,
              mul_div_cancel_right₀ _ hw1_nz]
        _ = (y * y) / (x * x) := by rw [← hy, ← hx]
        _ = (y / x) * (y / x) := by ring
  rcases hv_or with hv_sq | hv'_sq
  · exact ⟨v, ⟨hvu, (mem_backSet_one_iff v).mpr hv_sq⟩,
      fun w ⟨hwu, hw⟩ ↦ huniq w v hwu hw hvu ((mem_backSet_one_iff v).mpr hv_sq)⟩
  · exact ⟨v', ⟨hv'u, (mem_backSet_one_iff v').mpr hv'_sq⟩,
      fun w ⟨hwu, hw⟩ ↦ huniq w v' hwu hw hv'u ((mem_backSet_one_iff v').mpr hv'_sq)⟩

/-- For `q ≡ 3 (mod 4)`, `S_{\mathbb{F}_q}^{\mathrm{back}_\infty} =
S_{\mathbb{F}_q}^{\mathrm{back}_1}`. -/
theorem backInfSet_eq_backSet_one_of_mod_four_eq_three (hq : Nat.card F % 4 = 3) :
    backInfSet F = backSet F 1 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  refine Digraph.backInfSet_eq_backSet_of_forall_adj (D := graph F) fun u hu ↦ ?_
  obtain ⟨v, ⟨hvu, hv1⟩, -⟩ := existsUnique_parent_mem_backSet_one_of_mod_four_eq_three hq hu
  exact ⟨v, hv1, hvu⟩

/-- For `q ≡ 3 (mod 4)`, every node in `F_{\mathbb{F}_q}^{\mathrm{back}_\infty}` has a unique
parent in `F_{\mathbb{F}_q}^{\mathrm{back}_\infty}`. -/
theorem existsUnique_adj_backInfGraph_of_mod_four_eq_three (hq : Nat.card F % 4 = 3)
    (u : backInfSet F) : ∃! v : backInfSet F, (backInfGraph F).Adj v u := by
  have heq := Set.ext_iff.mp (backInfSet_eq_backSet_one_of_mod_four_eq_three hq)
  have hu1 : u.1 ∈ backSet F 1 := (heq u.1).mp u.2
  obtain ⟨v, ⟨hvu, hv1⟩, huniq⟩ := existsUnique_parent_mem_backSet_one_of_mod_four_eq_three hq hu1
  refine ⟨⟨v, (heq v).mpr hv1⟩, (backInfGraph_adj _ _).mpr ((graph_adj v u.1).mp hvu),
    fun w hw ↦ ?_⟩
  exact Subtype.ext
    (huniq w.1 ⟨(graph_adj w.1 u.1).mpr ((backInfGraph_adj _ _).mp hw), (heq w.1).mp w.2⟩)

theorem mem_backInfSet_of_adj_threeModFour (hq : Nat.card F % 4 = 3)
    {x y : nodeSet F} (hxy : (graph F).Adj x y) : y ∈ backInfSet F := by
  rw [backInfSet_eq_backSet_one_of_mod_four_eq_three hq]; exact ⟨x, trivial, hxy⟩

theorem mem_advInfSet_of_adj_threeModFour (hq : Nat.card F % 4 = 3)
    {x y : nodeSet F} (hxy : (graph F).Adj x y) : x ∈ advInfSet F := by
  rw [advInfSet_eq_advSet_one_of_mod_four_eq_three hq]; exact ⟨y, trivial, hxy⟩

theorem uniq_child_threeModFour (hq : Nat.card F % 4 = 3) {u v₁ v₂ : nodeSet F}
    (huv₁ : (graph F).Adj u v₁) (hv₁ : v₁ ∈ advInfSet F)
    (huv₂ : (graph F).Adj u v₂) (hv₂ : v₂ ∈ advInfSet F) : v₁ = v₂ := by
  have hu : u ∈ advInfSet F := mem_advInfSet_of_adj_threeModFour hq huv₁
  have h := (Classical.choose_spec
    (existsUnique_adj_advInfGraph_of_mod_four_eq_three hq ⟨u, hu⟩)).2
  exact congrArg Subtype.val
    ((h ⟨v₁, hv₁⟩ ((advInfGraph_adj ⟨u, hu⟩ ⟨v₁, hv₁⟩).mpr ((graph_adj u v₁).mp huv₁))).trans
      (h ⟨v₂, hv₂⟩ ((advInfGraph_adj ⟨u, hu⟩ ⟨v₂, hv₂⟩).mpr ((graph_adj u v₂).mp huv₂))).symm)

theorem uniq_parent_threeModFour (hq : Nat.card F % 4 = 3) {u v₁ v₂ : nodeSet F}
    (hv₁u : (graph F).Adj v₁ u) (hv₁ : v₁ ∈ backInfSet F)
    (hv₂u : (graph F).Adj v₂ u) (hv₂ : v₂ ∈ backInfSet F) : v₁ = v₂ := by
  have hu : u ∈ backInfSet F := mem_backInfSet_of_adj_threeModFour hq hv₁u
  have h := (Classical.choose_spec
    (existsUnique_adj_backInfGraph_of_mod_four_eq_three hq ⟨u, hu⟩)).2
  exact congrArg Subtype.val
    ((h ⟨v₁, hv₁⟩ ((backInfGraph_adj ⟨v₁, hv₁⟩ ⟨u, hu⟩).mpr ((graph_adj v₁ u).mp hv₁u))).trans
      (h ⟨v₂, hv₂⟩ ((backInfGraph_adj ⟨v₂, hv₂⟩ ⟨u, hu⟩).mpr ((graph_adj v₂ u).mp hv₂u))).symm)

/-- For `q ≡ 3 (mod 4)`, the cyclic nodes `S_{\mathbb{F}_q}^{\mathrm{cyc}}` form disjoint simple
cycles under the cycle-successor permutation `cycSuccPermThreeModFour hq`. -/
noncomputable def cycSuccPermThreeModFour (hq : Nat.card F % 4 = 3) :
    Equiv.Perm (cycSet F) :=
  cycPermOfUniqueStep
    (existsUnique_adj_advInfGraph_of_mod_four_eq_three hq)
    (existsUnique_adj_backInfGraph_of_mod_four_eq_three hq)
    (fun h _ ↦ mem_backInfSet_of_adj_threeModFour hq h)
    (fun h _ ↦ mem_advInfSet_of_adj_threeModFour hq h)

theorem cycSuccPermThreeModFour_adj (hq : Nat.card F % 4 = 3) (c : cycSet F) :
    (graph F).Adj c.1 (cycSuccPermThreeModFour hq c).1 :=
  (graph_adj c.1 _).mpr ((advInfGraph_adj ⟨c.1, mem_advInfSet_of_cyc c.2⟩ _).mp
    (Classical.choose_spec
      (existsUnique_adj_advInfGraph_of_mod_four_eq_three hq
        ⟨c.1, mem_advInfSet_of_cyc c.2⟩)).1)

theorem cycSuccPermThreeModFour_symm_adj (hq : Nat.card F % 4 = 3) (c : cycSet F) :
    (graph F).Adj ((cycSuccPermThreeModFour hq).symm c).1 c.1 :=
  (graph_adj _ c.1).mpr ((backInfGraph_adj _ ⟨c.1, mem_backInfSet_of_cyc c.2⟩).mp
    (Classical.choose_spec
      (existsUnique_adj_backInfGraph_of_mod_four_eq_three hq
        ⟨c.1, mem_backInfSet_of_cyc c.2⟩)).1)

/-- Explicit bijection `cycSet F × Bool → advInfSet F` enumerating the bell-head cycles (`false`)
and length-1 tentacles (`true`) for `q ≡ 3 (mod 4)`. -/
noncomputable def depthOneTentacleMap (hq : Nat.card F % 4 = 3) :
    cycSet F × Bool → advInfSet F
  | (c, false) => ⟨c.1, mem_advInfSet_of_cyc c.2⟩
  | (c, true) =>
    let p₀ := ((cycSuccPermThreeModFour hq).symm c).1
    ⟨swapNode p₀, mem_advInfSet_of_adj_threeModFour hq
      ((adj_swapNode_iff p₀ c.1).mpr (cycSuccPermThreeModFour_symm_adj hq c))⟩

theorem depthOneTentacleMap_bijective (hq : Nat.card F % 4 = 3) :
    Function.Bijective (depthOneTentacleMap hq) := by
  have hp₁_nb : ∀ c : cycSet F, (depthOneTentacleMap hq (c, true)).1 ∉ backSet F 1 := by
    intro c h1
    let p₀ := ((cycSuccPermThreeModFour hq).symm c).1
    obtain ⟨_, _, huniq⟩ := existsUnique_parent_mem_backSet_one_of_mod_four_eq_three hq
      ((Set.ext_iff.mp (backInfSet_eq_backSet_one_of_mod_four_eq_three hq) _).mp
        (mem_backInfSet_of_cyc c.2))
    exact swapNode_ne_self p₀ ((huniq (swapNode p₀)
      ⟨(adj_swapNode_iff p₀ c.1).mpr (cycSuccPermThreeModFour_symm_adj hq c), h1⟩).trans
      (huniq p₀ ⟨cycSuccPermThreeModFour_symm_adj hq c,
        (Set.ext_iff.mp (backInfSet_eq_backSet_one_of_mod_four_eq_three hq) _).mp
          (mem_backInfSet_of_cyc ((cycSuccPermThreeModFour hq).symm c).2)⟩).symm)
  constructor
  · rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ heq
    have hval : (depthOneTentacleMap hq (c₁, b₁)).1 = (depthOneTentacleMap hq (c₂, b₂)).1 :=
      congrArg Subtype.val heq
    cases b₁ <;> cases b₂
    · exact Prod.ext (Subtype.ext hval) rfl
    · have hb := (Set.ext_iff.mp (backInfSet_eq_backSet_one_of_mod_four_eq_three hq) _).mp
        (mem_backInfSet_of_cyc c₁.2)
      change (depthOneTentacleMap hq (c₁, false)).1 ∈ backSet F 1 at hb
      rw [hval] at hb
      exact absurd hb (hp₁_nb c₂)
    · have hb := (Set.ext_iff.mp (backInfSet_eq_backSet_one_of_mod_four_eq_three hq) _).mp
        (mem_backInfSet_of_cyc c₂.2)
      change (depthOneTentacleMap hq (c₂, false)).1 ∈ backSet F 1 at hb
      rw [← hval] at hb
      exact absurd hb (hp₁_nb c₁)
    · dsimp only [depthOneTentacleMap] at hval
      have ha₂ : (graph F).Adj (depthOneTentacleMap hq (c₁, true)).1 c₂.1 := by
        dsimp only [depthOneTentacleMap]
        rw [hval]
        exact (adj_swapNode_iff _ c₂.1).mpr (cycSuccPermThreeModFour_symm_adj hq c₂)
      exact Prod.ext (Subtype.ext (uniq_child_threeModFour hq
        ((adj_swapNode_iff _ c₁.1).mpr (cycSuccPermThreeModFour_symm_adj hq c₁))
        (mem_advInfSet_of_cyc c₁.2) ha₂ (mem_advInfSet_of_cyc c₂.2))) rfl
  · intro u
    by_cases hu_b : u.1 ∈ backSet F 1
    · exact ⟨(⟨u.1, (mem_cycSet_iff u.1).mpr
        ⟨u.2, (Set.ext_iff.mp (backInfSet_eq_backSet_one_of_mod_four_eq_three hq) _).mpr hu_b⟩⟩,
        false), Subtype.ext rfl⟩
    · let v := Classical.choose (existsUnique_adj_advInfGraph_of_mod_four_eq_three hq u)
      have huv : (graph F).Adj u.1 v.1 := (graph_adj u.1 v.1).mpr ((advInfGraph_adj u v).mp
        (Classical.choose_spec (existsUnique_adj_advInfGraph_of_mod_four_eq_three hq u)).1)
      let c : cycSet F := ⟨v.1, (mem_cycSet_iff v.1).mpr
        ⟨v.2, mem_backInfSet_of_adj_threeModFour hq huv⟩⟩
      rcases (adj_parent_iff_eq_or_eq_swap (cycSuccPermThreeModFour_symm_adj hq c)).mp huv with
        heq | hswap
      · exact absurd (heq ▸ (Set.ext_iff.mp
          (backInfSet_eq_backSet_one_of_mod_four_eq_three hq) _).mp
          (mem_backInfSet_of_cyc ((cycSuccPermThreeModFour hq).symm c).2)) hu_b
      · exact ⟨(c, true), Subtype.ext hswap.symm⟩

/-- **Theorem `\label{3mod4results}` (5)**: for `q ≡ 3 (mod 4)`,
`F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` is isomorphic to
`depthOneJellyfish (cycSuccPermThreeModFour hq)`. -/
noncomputable def advInfGraphIsoDepthOneJellyfish (hq : Nat.card F % 4 = 3) :
    (advInfGraph F).Iso (depthOneJellyfish (cycSuccPermThreeModFour hq)) :=
  RelIso.symm
    { toEquiv := Equiv.ofBijective (depthOneTentacleMap hq) (depthOneTentacleMap_bijective hq)
      map_rel_iff' := by
        rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
        simp only [Equiv.ofBijective_apply, advInfGraph_adj]
        have hinj := (depthOneTentacleMap_bijective hq).1
        constructor
        · intro hadj
          cases b₁
          · have h0 : (depthOneTentacleMap hq (c₁, false)).1 = c₁.1 := rfl
            rw [h0] at hadj
            have hpair := @hinj (c₂, b₂) (cycSuccPermThreeModFour hq c₁, false)
              (Subtype.ext (uniq_child_threeModFour hq hadj
                (depthOneTentacleMap hq (c₂, b₂)).2 (cycSuccPermThreeModFour_adj hq c₁)
                (mem_advInfSet_of_cyc (cycSuccPermThreeModFour hq c₁).2)))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthOneJellyfish_adj]
          · have h1 : (depthOneTentacleMap hq (c₁, true)).1 =
                swapNode ((cycSuccPermThreeModFour hq).symm c₁).1 := rfl
            rw [h1] at hadj
            have hpair := @hinj (c₂, b₂) (c₁, false)
              (Subtype.ext (uniq_child_threeModFour hq hadj
                (depthOneTentacleMap hq (c₂, b₂)).2
                ((adj_swapNode_iff _ c₁.1).mpr (cycSuccPermThreeModFour_symm_adj hq c₁))
                (mem_advInfSet_of_cyc c₁.2)))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthOneJellyfish_adj]
        · intro hadj
          simp only [depthOneJellyfish_adj, Prod.mk.injEq] at hadj
          rcases hadj with ⟨hb₁, hc, hb₂⟩ | ⟨hb₁, hc, hb₂⟩
          · subst hb₁ hb₂ hc; exact cycSuccPermThreeModFour_adj hq c₁
          · subst hb₁ hb₂ hc
            exact (adj_swapNode_iff _ c₂.1).mpr (cycSuccPermThreeModFour_symm_adj hq c₂) }

/-- Explicit bijection `cycSet F × Bool → backInfSet F` enumerating the bell-head cycles (`false`)
and length-1 colons (`true`) for `q ≡ 3 (mod 4)`. -/
noncomputable def depthOneColonMap (hq : Nat.card F % 4 = 3) :
    cycSet F × Bool → backInfSet F
  | (c, false) => ⟨c.1, mem_backInfSet_of_cyc c.2⟩
  | (c, true) =>
    have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
    let s₁ := Classical.choose (neg_child_mem_and_adj (cycSuccPermThreeModFour_adj hq c))
    have hs₁ : (graph F).Adj c.1 s₁ :=
      (Classical.choose_spec (neg_child_mem_and_adj (cycSuccPermThreeModFour_adj hq c))).2.1
    ⟨s₁, mem_backInfSet_of_adj_threeModFour hq hs₁⟩

theorem depthOneColonMap_bijective (hq : Nat.card F % 4 = 3) :
    Function.Bijective (depthOneColonMap hq) := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hs₁_na : ∀ c : cycSet F, (depthOneColonMap hq (c, true)).1 ∉ advSet F 1 := by
    intro c h1
    have hs₁_spec := Classical.choose_spec
      (neg_child_mem_and_adj (cycSuccPermThreeModFour_adj hq c))
    obtain ⟨_, _, huniq⟩ := existsUnique_child_mem_advSet_one_of_mod_four_eq_three hq
      ((Set.ext_iff.mp (advInfSet_eq_advSet_one_of_mod_four_eq_three hq) _).mp
        (mem_advInfSet_of_cyc c.2))
    exact hs₁_spec.2.2 ((huniq _ ⟨hs₁_spec.2.1, h1⟩).trans
      (huniq _ ⟨cycSuccPermThreeModFour_adj hq c,
        (Set.ext_iff.mp (advInfSet_eq_advSet_one_of_mod_four_eq_three hq) _).mp
          (mem_advInfSet_of_cyc (cycSuccPermThreeModFour hq c).2)⟩).symm)
  constructor
  · rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ heq
    have hval : (depthOneColonMap hq (c₁, b₁)).1 = (depthOneColonMap hq (c₂, b₂)).1 :=
      congrArg Subtype.val heq
    cases b₁ <;> cases b₂
    · exact Prod.ext (Subtype.ext hval) rfl
    · have ha := (Set.ext_iff.mp (advInfSet_eq_advSet_one_of_mod_four_eq_three hq) _).mp
        (mem_advInfSet_of_cyc c₁.2)
      change (depthOneColonMap hq (c₁, false)).1 ∈ advSet F 1 at ha
      rw [hval] at ha
      exact absurd ha (hs₁_na c₂)
    · have ha := (Set.ext_iff.mp (advInfSet_eq_advSet_one_of_mod_four_eq_three hq) _).mp
        (mem_advInfSet_of_cyc c₂.2)
      change (depthOneColonMap hq (c₂, false)).1 ∈ advSet F 1 at ha
      rw [← hval] at ha
      exact absurd ha (hs₁_na c₁)
    · have ha₁ : (graph F).Adj c₁.1 (depthOneColonMap hq (c₁, true)).1 :=
        (Classical.choose_spec (neg_child_mem_and_adj (cycSuccPermThreeModFour_adj hq c₁))).2.1
      have ha₂ : (graph F).Adj c₂.1 (depthOneColonMap hq (c₁, true)).1 := by
        rw [hval]
        exact (Classical.choose_spec
          (neg_child_mem_and_adj (cycSuccPermThreeModFour_adj hq c₂))).2.1
      exact Prod.ext (Subtype.ext (uniq_parent_threeModFour hq ha₁ (mem_backInfSet_of_cyc c₁.2)
        ha₂ (mem_backInfSet_of_cyc c₂.2))) rfl
  · intro u
    by_cases hu_a : u.1 ∈ advSet F 1
    · exact ⟨(⟨u.1, (mem_cycSet_iff u.1).mpr
        ⟨(Set.ext_iff.mp (advInfSet_eq_advSet_one_of_mod_four_eq_three hq) _).mpr hu_a, u.2⟩⟩,
        false), Subtype.ext rfl⟩
    · let v := Classical.choose (existsUnique_adj_backInfGraph_of_mod_four_eq_three hq u)
      have hvu : (graph F).Adj v.1 u.1 := (graph_adj v.1 u.1).mpr ((backInfGraph_adj v u).mp
        (Classical.choose_spec (existsUnique_adj_backInfGraph_of_mod_four_eq_three hq u)).1)
      let c : cycSet F := ⟨v.1, (mem_cycSet_iff v.1).mpr
        ⟨mem_advInfSet_of_adj_threeModFour hq hvu, v.2⟩⟩
      have hs₁_spec := Classical.choose_spec
        (neg_child_mem_and_adj (cycSuccPermThreeModFour_adj hq c))
      rcases (adj_iff_eq_or_eq_neg (cycSuccPermThreeModFour_adj hq c)).mp hvu with heq | hneg
      · exact absurd (heq ▸ (Set.ext_iff.mp
          (advInfSet_eq_advSet_one_of_mod_four_eq_three hq) _).mp
          (mem_advInfSet_of_cyc (cycSuccPermThreeModFour hq c).2)) hu_a
      · exact ⟨(c, true), Subtype.ext (Subtype.ext (hs₁_spec.1.trans hneg.symm))⟩

/-- Auxiliary isomorphism `backInfGraph F ≃ (depthOneJellyfish σ⁻¹).reverse` for
`q ≡ 3 (mod 4)`. -/
noncomputable def backInfGraphIsoDepthOneJellyfishInvReverse (hq : Nat.card F % 4 = 3) :
    (backInfGraph F).Iso (depthOneJellyfish (cycSuccPermThreeModFour hq)⁻¹).reverse :=
  RelIso.symm
    { toEquiv := Equiv.ofBijective (depthOneColonMap hq) (depthOneColonMap_bijective hq)
      map_rel_iff' := by
        have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
        rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
        simp only [Equiv.ofBijective_apply, Digraph.reverse_adj, backInfGraph_adj]
        have hinj := (depthOneColonMap_bijective hq).1
        constructor
        · intro hadj
          cases b₂
          · have h0 : (depthOneColonMap hq (c₂, false)).1 = c₂.1 := rfl
            rw [h0] at hadj
            have hpair := @hinj (c₁, b₁) ((cycSuccPermThreeModFour hq).symm c₂, false)
              (Subtype.ext (uniq_parent_threeModFour hq hadj
                (depthOneColonMap hq (c₁, b₁)).2 (cycSuccPermThreeModFour_symm_adj hq c₂)
                (mem_backInfSet_of_cyc ((cycSuccPermThreeModFour hq).symm c₂).2)))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthOneJellyfish_adj]
          · have hs₁ : (graph F).Adj c₂.1 (depthOneColonMap hq (c₂, true)).1 :=
              (Classical.choose_spec
                (neg_child_mem_and_adj (cycSuccPermThreeModFour_adj hq c₂))).2.1
            have hpair := @hinj (c₁, b₁) (c₂, false)
              (Subtype.ext (uniq_parent_threeModFour hq hadj
                (depthOneColonMap hq (c₁, b₁)).2 hs₁ (mem_backInfSet_of_cyc c₂.2)))
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simp [depthOneJellyfish_adj]
        · intro hadj
          simp only [depthOneJellyfish_adj, Prod.mk.injEq] at hadj
          rcases hadj with ⟨hb₂, hc, hb₁⟩ | ⟨hb₂, hc, hb₁⟩
          · subst hb₁ hb₂ hc; exact cycSuccPermThreeModFour_symm_adj hq c₂
          · subst hb₁ hb₂ hc
            exact (Classical.choose_spec
              (neg_child_mem_and_adj (cycSuccPermThreeModFour_adj hq c₁))).2.1 }

/-- For `q ≡ 3 (mod 4)`, `F_{\mathbb{F}_q}^{\mathrm{back}_\infty}` is isomorphic to
`(depthOneJellyfish (cycSuccPermThreeModFour hq)).reverse`. -/
noncomputable def backInfGraphIsoDepthOneJellyfishReverse (hq : Nat.card F % 4 = 3) :
    (backInfGraph F).Iso (depthOneJellyfish (cycSuccPermThreeModFour hq)).reverse :=
  (backInfGraphIsoDepthOneJellyfishInvReverse hq).trans
    (isoReverse (depthOneJellyfishIsoInv (cycSuccPermThreeModFour hq)).symm)

/-- **Corollary `\label{node-reversal}` (`q ≡ 3 (mod 4)` case)**:
`F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` is isomorphic to
`(F_{\mathbb{F}_q}^{\mathrm{back}_\infty}).reverse`. -/
noncomputable def advInfGraphIsoBackInfGraphReverse_of_mod_four_eq_three
    (hq : Nat.card F % 4 = 3) :
    (advInfGraph F).Iso (backInfGraph F).reverse :=
  (advInfGraphIsoDepthOneJellyfish hq).trans
    (isoReverse (backInfGraphIsoDepthOneJellyfishReverse hq).symm)

end ThreeModFourJellyfish

/-! ### Node-Level Contravariant Isomorphism for Odd $q \not\equiv 1 \bmod 8$ -/

section NodeReversal

/-- **Corollary `\label{node-reversal}`**: for every finite field `F` of odd order `q` with
`q ≢ 1 (mod 8)`, `F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` is isomorphic to the arc-reversal
`(F_{\mathbb{F}_q}^{\mathrm{back}_\infty}).reverse`. -/
noncomputable def advInfGraphIsoBackInfGraphReverse {F : Type*} [Field F] [Finite F]
    (hq_odd : Nat.card F % 2 = 1) (hq_not1 : Nat.card F % 8 ≠ 1) :
    (advInfGraph F).Iso (backInfGraph F).reverse :=
  if h5 : Nat.card F % 8 = 5 then
    advInfGraphIsoBackInfGraphReverse_of_mod_eight_eq_five h5
  else
    advInfGraphIsoBackInfGraphReverse_of_mod_four_eq_three (by omega)

/-- **Corollary `\label{introduction reversal}`**: for every finite field `F` of odd order `q`
with `q ≢ 1 (mod 8)`, `(F_{\mathbb{F}_q}^{\mathrm{back}_\infty}).reverse` is isomorphic as a
directed graph to `F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}`. -/
noncomputable def backInfGraphReverseIsoAdvInfGraph {F : Type*} [Field F] [Finite F]
    (hq_odd : Nat.card F % 2 = 1) (hq_not1 : Nat.card F % 8 ≠ 1) :
    (backInfGraph F).reverse.Iso (advInfGraph F) :=
  (advInfGraphIsoBackInfGraphReverse hq_odd hq_not1).symm

end NodeReversal

/-! ### Non-Lifting of $\sigma$ over $\mathbb{F}_{29}$ -/

section NoSigmaLifting

private lemma mem_cycSet_of_iso_reverse {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 8 = 5) (τ : (advInfGraph F).Iso (backInfGraph F).reverse)
    (c : cycSet F) : (τ ⟨c.1, mem_advInfSet_of_cyc c.2⟩).1 ∈ cycSet F := by
  refine (mem_cycSet_iff _).mpr ⟨?_, (τ ⟨c.1, mem_advInfSet_of_cyc c.2⟩).2⟩
  rw [Set.ext_iff.mp (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq)]
  have hc_b2 : c.1 ∈ backSet F 2 :=
    (Set.ext_iff.mp (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq) _).mp
      (mem_backInfSet_of_cyc c.2)
  obtain ⟨u₁, hu₁_b1, hu₁c⟩ := (mem_backSet_succ_iff 1 c.1).mp hc_b2
  obtain ⟨u₂, -, hu₂u₁⟩ := (mem_backSet_succ_iff 0 u₁).mp hu₁_b1
  have hu₁_a : u₁ ∈ advInfSet F :=
    mem_advInfSet_of_adj_fiveModEight hq hu₁c (mem_advInfSet_of_cyc c.2)
  have hu₂_a : u₂ ∈ advInfSet F := mem_advInfSet_of_adj_fiveModEight hq hu₂u₁ hu₁_a
  have h1 : (graph F).Adj (τ ⟨c.1, mem_advInfSet_of_cyc c.2⟩).1 (τ ⟨u₁, hu₁_a⟩).1 :=
    (graph_adj _ _).mpr ((backInfGraph_adj _ _).mp
      (τ.map_rel_iff.mpr ((advInfGraph_adj ⟨u₁, hu₁_a⟩ ⟨c.1, mem_advInfSet_of_cyc c.2⟩).mpr
        ((graph_adj u₁ c.1).mp hu₁c))))
  have h2 : (graph F).Adj (τ ⟨u₁, hu₁_a⟩).1 (τ ⟨u₂, hu₂_a⟩).1 :=
    (graph_adj _ _).mpr ((backInfGraph_adj _ _).mp
      (τ.map_rel_iff.mpr ((advInfGraph_adj ⟨u₂, hu₂_a⟩ ⟨u₁, hu₁_a⟩).mpr
        ((graph_adj u₂ u₁).mp hu₂u₁))))
  exact ⟨_, ⟨_, trivial, h2⟩, h1⟩

private lemma cycSucc_pow_seven_fixed_iff_of_iso_reverse {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 8 = 5) (τ : (advInfGraph F).Iso (backInfGraph F).reverse)
    (c : cycSet F) :
    ((cycSuccPermFiveModEight hq ^ 7)
        ⟨(τ ⟨c.1, mem_advInfSet_of_cyc c.2⟩).1, mem_cycSet_of_iso_reverse hq τ c⟩ =
      ⟨(τ ⟨c.1, mem_advInfSet_of_cyc c.2⟩).1, mem_cycSet_of_iso_reverse hq τ c⟩) ↔
      (cycSuccPermFiveModEight hq ^ 7) c = c := by
  let σ := cycSuccPermFiveModEight hq
  have hpow : ∀ (n : ℕ) (x : cycSet F),
      (τ ⟨((σ ^ n) x).1, mem_advInfSet_of_cyc ((σ ^ n) x).2⟩).1 =
        (((σ⁻¹) ^ n) ⟨(τ ⟨x.1, mem_advInfSet_of_cyc x.2⟩).1,
          mem_cycSet_of_iso_reverse hq τ x⟩).1 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      have hstep : (τ ⟨(σ x).1, mem_advInfSet_of_cyc (σ x).2⟩).1 =
          (σ⁻¹ ⟨(τ ⟨x.1, mem_advInfSet_of_cyc x.2⟩).1, mem_cycSet_of_iso_reverse hq τ x⟩).1 := by
        have hadj : (graph F).Adj (τ ⟨(σ x).1, mem_advInfSet_of_cyc (σ x).2⟩).1
            (τ ⟨x.1, mem_advInfSet_of_cyc x.2⟩).1 :=
          (graph_adj _ _).mpr ((backInfGraph_adj _ _).mp
            (τ.map_rel_iff.mpr
              ((advInfGraph_adj ⟨x.1, mem_advInfSet_of_cyc x.2⟩
                ⟨(σ x).1, mem_advInfSet_of_cyc (σ x).2⟩).mpr
                ((graph_adj x.1 (σ x).1).mp (cycSuccPermFiveModEight_adj hq x)))))
        exact eq_cycSuccPermFiveModEight_symm_of_adj hq hadj
          (τ ⟨(σ x).1, mem_advInfSet_of_cyc (σ x).2⟩).2
      rw [pow_succ, Equiv.Perm.mul_apply, ih (σ x), pow_succ, Equiv.Perm.mul_apply]
      congr 2
      exact Subtype.ext hstep
  let d : cycSet F := ⟨(τ ⟨c.1, mem_advInfSet_of_cyc c.2⟩).1, mem_cycSet_of_iso_reverse hq τ c⟩
  have h7 := hpow 7 c
  have hinv7 : (σ ^ 7) d = d ↔ ((σ⁻¹) ^ 7) d = d := by
    constructor <;> intro h
    · have h' := congrArg (fun x : cycSet F ↦ ((σ⁻¹) ^ 7) x) h
      rwa [← Equiv.Perm.mul_apply, ← (Commute.inv_left (Commute.refl σ)).mul_pow,
        inv_mul_cancel, one_pow, Equiv.Perm.one_apply, eq_comm] at h'
    · have h' := congrArg (fun x : cycSet F ↦ (σ ^ 7) x) h
      rwa [← Equiv.Perm.mul_apply, ← (Commute.inv_right (Commute.refl σ)).mul_pow,
        mul_inv_cancel, one_pow, Equiv.Perm.one_apply, eq_comm] at h'
  rw [hinv7]
  refine ⟨fun hd ↦ ?_, fun hc ↦ Subtype.ext ?_⟩
  · have hsub : (⟨((σ ^ 7) c).1, mem_advInfSet_of_cyc ((σ ^ 7) c).2⟩ : advInfSet F) =
        ⟨c.1, mem_advInfSet_of_cyc c.2⟩ :=
      τ.injective (Subtype.ext (h7.trans (congrArg Subtype.val hd)))
    have hval : ((σ ^ 7) c).1 = c.1 := congrArg (fun z : advInfSet F ↦ z.1) hsub
    exact Subtype.ext hval
  · rw [← h7]
    have hval : ((σ ^ 7) c).1 = c.1 := congrArg (fun z : cycSet F ↦ z.1) hc
    congr 2
    exact Subtype.ext hval

private lemma zmod29_18_ne_zero : (18 : ZMod 29) ≠ 0 := by decide
private lemma zmod29_6_ne_zero : (6 : ZMod 29) ≠ 0 := by decide
private lemma zmod29_7_ne_zero : (7 : ZMod 29) ≠ 0 := by decide
private lemma zmod29_neg5_ne_zero : (-5 : ZMod 29) ≠ 0 := by decide
private lemma zmod29_25_ne_zero : (25 : ZMod 29) ≠ 0 := by decide
private lemma zmod29_20_ne_zero : (20 : ZMod 29) ≠ 0 := by decide
private lemma zmod29_21_ne_zero : (21 : ZMod 29) ≠ 0 := by decide
private lemma zmod29_neg19_ne_zero : (-19 : ZMod 29) ≠ 0 := by decide
private lemma zmod29_pow28 : (18 : ZMod 29) ^ 28 = 1 := by decide
private lemma zmod29_pow7 : (25 : ZMod 29) ^ 7 = 1 := by decide
private lemma zmod29_18_pow7_ne_one : (18 : ZMod 29) ^ 7 ≠ 1 := by decide
private lemma zmod29_36_eq_7 : (36 : ZMod 29) = 7 := by decide
private lemma zmod29_11664_eq_6 : (11664 : ZMod 29) = 6 := by decide
private lemma zmod29_50_eq_21 : (50 : ZMod 29) = 21 := by decide
private lemma zmod29_250000_eq_20 : (250000 : ZMod 29) = 20 := by decide

private lemma f29_const_ratio_cyc (h29 : Fact (Nat.Prime 29)) (hq : Nat.card (ZMod 29) % 8 = 5)
    {r m a₀ : ZMod 29} {period : ℕ} (hper : 0 < period) (hm : m ≠ 0) (ha₀ : a₀ ≠ 0)
    (hr : r ≠ 0) (hrp : 1 + r ≠ 0) (hrm : 1 - r ≠ 0)
    (hstep_eq : ∀ a : ZMod 29, Step (ZMod 29) (a, r * a) (m * a, r * (m * a)))
    (hm_pow : m ^ period = 1) :
    ∃ c : cycSet (ZMod 29), c.1.1 = (a₀, r * a₀) ∧
      ∀ k : ℕ, ((cycSuccPermFiveModEight hq ^ k) c).1.1 = (m ^ k * a₀, r * (m ^ k * a₀)) := by
  let pt : ℕ → nodeSet (ZMod 29) := fun n ↦
    ⟨(m ^ n * a₀, r * (m ^ n * a₀)), by
      have hp : m ^ n * a₀ ≠ 0 := mul_ne_zero (pow_ne_zero n hm) ha₀
      refine ⟨hp, mul_ne_zero hr hp, ?_, ?_⟩
      · rw [show m ^ n * a₀ + r * (m ^ n * a₀) = (1 + r) * (m ^ n * a₀) by ring]
        exact mul_ne_zero hrp hp
      · rw [show m ^ n * a₀ - r * (m ^ n * a₀) = (1 - r) * (m ^ n * a₀) by ring]
        exact mul_ne_zero hrm hp⟩
  have hstep : ∀ n : ℕ, (graph (ZMod 29)).Adj (pt n) (pt (n + 1)) := by
    intro n
    have hs := hstep_eq (m ^ n * a₀)
    have h1 : m ^ (n + 1) * a₀ = m * (m ^ n * a₀) := by ring
    change Step (ZMod 29) (m ^ n * a₀, r * (m ^ n * a₀))
      (m ^ (n + 1) * a₀, r * (m ^ (n + 1) * a₀))
    rw [h1]; exact hs
  have hadv : ∀ n : ℕ, pt n ∈ advInfSet (ZMod 29) := by
    intro n; rw [mem_advInfSet_iff]; intro k
    induction k generalizing n with
    | zero => trivial
    | succ d ih => exact ⟨pt (n + 1), ih (n + 1), hstep n⟩
  have hback : ∀ n : ℕ, pt n ∈ backInfSet (ZMod 29) := by
    intro n; rw [mem_backInfSet_iff]; intro k
    induction k generalizing n with
    | zero => trivial
    | succ d ih =>
      have hper_eq : pt (n + period) = pt n := by
        apply Subtype.ext
        have hp : m ^ (n + period) * a₀ = m ^ n * a₀ := by rw [pow_add, hm_pow, mul_one]
        exact Prod.ext hp (by simp [pt, hp])
      rw [← hper_eq]
      have hpred : (n + period - 1) + 1 = n + period := by omega
      exact ⟨pt (n + period - 1), ih _, hpred ▸ hstep (n + period - 1)⟩
  let cseq : ℕ → cycSet (ZMod 29) := fun n ↦ ⟨pt n, (mem_cycSet_iff _).mpr ⟨hadv n, hback n⟩⟩
  have hpow : ∀ k : ℕ, (cycSuccPermFiveModEight hq ^ k) (cseq 0) = cseq k := by
    intro k
    induction k with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact Subtype.ext
        (eq_cycSuccPermFiveModEight_of_adj hq (hstep d) (hadv (d + 1))).symm
  refine ⟨cseq 0, by simp [cseq, pt], fun k ↦ ?_⟩
  rw [hpow k]

/-- **Remark `\label{no sigma-lifting}`**: over `𝔽₂₉`, no contravariant digraph isomorphism
`τ : (advInfGraph (ZMod 29)).Iso (backInfGraph (ZMod 29)).reverse` can lift the ratio involution
`σ(k) = (1 - k)/(1 + k)`: nodes of ratio `6` lie on a `28`-cycle while nodes of ratio `σ(6) = 20`
lie on `7`-cycles, and `τ` must preserve cycle lengths. -/
theorem not_exists_iso_compatible_with_sigma_f29 :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    let _ : NeZero (2 : ZMod 29) := ⟨by decide⟩
    ¬ ∃ τ : (advInfGraph (ZMod 29)).Iso (backInfGraph (ZMod 29)).reverse,
      ∀ u : advInfSet (ZMod 29),
        ratioOfNode (τ u).1 = sigmaEquiv (ZMod 29) (ratioOfNode u.1) := by
  intro h29 _
  have hq : Nat.card (ZMod 29) % 8 = 5 := by rw [Nat.card_zmod]
  rintro ⟨τ, hcompat⟩
  obtain ⟨c₀, hc₀_val, hc₀_orb⟩ := f29_const_ratio_cyc h29 hq (r := 6) (m := 18) (a₀ := 1)
    (period := 28) (by decide) zmod29_18_ne_zero one_ne_zero zmod29_6_ne_zero
    (by rw [show (1 + 6 : ZMod 29) = 7 by norm_num]; exact zmod29_7_ne_zero)
    (by rw [show (1 - 6 : ZMod 29) = -5 by norm_num]; exact zmod29_neg5_ne_zero)
    (fun a ↦ ⟨by calc 2 * (18 * a) = 36 * a := by ring
          _ = 7 * a := by rw [zmod29_36_eq_7]
          _ = a + 6 * a := by ring,
      by calc (6 * (18 * a)) ^ 2 = 11664 * a ^ 2 := by ring
          _ = 6 * a ^ 2 := by rw [zmod29_11664_eq_6]
          _ = a * (6 * a) := by ring⟩)
    zmod29_pow28
  have hr₀ : (ratioOfNode c₀.1 : ZMod 29) = 6 := by
    rw [ratioOfNode_coe, hc₀_val]; norm_num
  let d₀ : cycSet (ZMod 29) :=
    ⟨(τ ⟨c₀.1, mem_advInfSet_of_cyc c₀.2⟩).1, mem_cycSet_of_iso_reverse hq τ c₀⟩
  have hrd₀ : (ratioOfNode d₀.1 : ZMod 29) = 20 := by
    have h1 := congrArg Subtype.val (hcompat ⟨c₀.1, mem_advInfSet_of_cyc c₀.2⟩)
    change (ratioOfNode d₀.1 : ZMod 29) = (1 - (ratioOfNode c₀.1 : ZMod 29)) /
      (1 + (ratioOfNode c₀.1 : ZMod 29)) at h1
    rw [hr₀, show (1 - 6 : ZMod 29) = -5 by norm_num,
      show (1 + 6 : ZMod 29) = 7 by norm_num] at h1
    exact h1.trans ((div_eq_iff zmod29_7_ne_zero).mpr (by decide))
  have ha0 : d₀.1.1.1 ≠ 0 := ((mem_nodeSet_iff d₀.1.1).mp d₀.1.2).1
  have hb_eq : d₀.1.1.2 = 20 * d₀.1.1.1 := by
    calc d₀.1.1.2 = (d₀.1.1.2 / d₀.1.1.1) * d₀.1.1.1 := (div_mul_cancel₀ _ ha0).symm
      _ = 20 * d₀.1.1.1 := by rw [show d₀.1.1.2 / d₀.1.1.1 = 20 from hrd₀]
  obtain ⟨d₁, hd₁_val, hd₁_orb⟩ := f29_const_ratio_cyc h29 hq (r := 20) (m := 25)
    (a₀ := d₀.1.1.1) (period := 7) (by decide) zmod29_25_ne_zero ha0 zmod29_20_ne_zero
    (by rw [show (1 + 20 : ZMod 29) = 21 by norm_num]; exact zmod29_21_ne_zero)
    (by rw [show (1 - 20 : ZMod 29) = -19 by norm_num]; exact zmod29_neg19_ne_zero)
    (fun a ↦ ⟨by calc 2 * (25 * a) = 50 * a := by ring
          _ = 21 * a := by rw [zmod29_50_eq_21]
          _ = a + 20 * a := by ring,
      by calc (20 * (25 * a)) ^ 2 = 250000 * a ^ 2 := by ring
          _ = 20 * a ^ 2 := by rw [zmod29_250000_eq_20]
          _ = a * (20 * a) := by ring⟩)
    zmod29_pow7
  have hd_eq : d₁ = d₀ := Subtype.ext (Subtype.ext (hd₁_val.trans (Prod.ext rfl hb_eq.symm)))
  have hd₀_fix : (cycSuccPermFiveModEight hq ^ 7) d₀ = d₀ := by
    rw [← hd_eq]
    apply Subtype.ext; apply Subtype.ext
    rw [hd₁_orb 7, hd₁_val, zmod29_pow7, one_mul]
  have hc₀_fix := (cycSucc_pow_seven_fixed_iff_of_iso_reverse hq τ c₀).mp hd₀_fix
  have h7 := congrArg (fun z : cycSet (ZMod 29) ↦ z.1.1.1) hc₀_fix
  rw [hc₀_orb 7, hc₀_val, mul_one] at h7
  exact zmod29_18_pow7_ne_one h7

end NoSigmaLifting

end AGM

end Papers.arxiv_2504_07973

end
