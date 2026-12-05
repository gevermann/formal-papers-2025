module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S, "An
   edge labeling of graphs from Rados partition regularity condition", arXiv:2502.11760,
   https://arxiv.org/abs/2502.11760v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11760.Concluding
public import Papers.arxiv_2502_11760.PerfectTrees

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Perfect Binary Trees and Generalized Glued Binary Trees

Formalizes the binary-tree and generalized glued binary-tree theorems from Section 6 of Manattu
and Lakshmanan S (`arXiv:2502.11760v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), proving that:

1. Every perfect binary tree `perfectTree r 2` ($T_{r,2}$) and `SimpleGraph.perfectBinaryTree r`
   is an AR-graph for every depth `r : ℕ`, via an explicit alternating-direction edge labeling
   `binaryTreeEdgeLabel` (`r ≥ 2`) with a support-level parity swap when $5 \mid (3 \cdot 2^{r-1}
   - 3)$ (i.e. $r \equiv 1 \pmod 4$, $r \ge 5$).
2. The complete bipartite graphs `completeBipartiteGraph (Fin 2) (Fin 3)` ($K_{2,3}$) and
   `completeBipartiteGraph (Fin 2) (Fin 4)` ($K_{2,4}$) (together with their swapped forms) are
   AR-graphs.
3. Every generalized glued binary tree `gluedTree r 2 n` ($GT_{r,2}^{(n)}$) with `n ≤ 4` is an
   AR-graph for every depth `r : ℕ`.

## Main declarations

- `Papers.arxiv_2502_11760.binaryTreeEdgeLabel`: Canonical AR-labeling map on `TreeEdgeParam r 2`
  for `2 ≤ r`.
- `Papers.arxiv_2502_11760.binaryTreeEdgeLabel_injective`,
  `Papers.arxiv_2502_11760.binaryTreeEdgeLabel_bounds`,
  `Papers.arxiv_2502_11760.binaryTreeEdgeLabel_leafEdgeParam`,
  `Papers.arxiv_2502_11760.binaryTreeEdgeLabel_parent_zero`,
  `Papers.arxiv_2502_11760.binaryTreeEdgeLabel_parent_one`,
  `Papers.arxiv_2502_11760.isARLabelingWithBound_binaryTreeEdgeLabel`: Injectivity, bounds,
  pendant/support-parent formulas, and AR-labeling verification for `binaryTreeEdgeLabel`.
- `Papers.arxiv_2502_11760.isARGraph_perfectTree_two`: Every `perfectTree r 2` is an AR-graph.
- `Papers.arxiv_2502_11760.isARGraph_perfectBinaryTree`: Every `SimpleGraph.perfectBinaryTree r`
  is an AR-graph.
- `Papers.arxiv_2502_11760.isARGraph_completeBipartiteGraph_three_two`,
  `Papers.arxiv_2502_11760.isARGraph_completeBipartiteGraph_two_three`,
  `Papers.arxiv_2502_11760.isARGraph_completeBipartiteGraph_four_two`,
  `Papers.arxiv_2502_11760.isARGraph_completeBipartiteGraph_two_four`: AR-graph theorems for
  $K_{2,3}$ and $K_{2,4}$.
- `Papers.arxiv_2502_11760.isARGraph_gluedTree_two`: Every `gluedTree r 2 n` with `n ≤ 4` is an
  AR-graph.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:383-405`: Perfect binary trees $T_{r,2}$ (`binaryTreeEdgeLabel`,
  `isARLabelingWithBound_binaryTreeEdgeLabel`, `isARGraph_perfectTree_two`,
  `isARGraph_perfectBinaryTree`).
- `An_Edge_Labeling_arxiv.tex:407-434`: Complete bipartite graphs $K_{2,3}$, $K_{2,4}$ and
  generalized glued binary trees $GT_{r,2}^{(n)}$ for $n \le 4$
  (`isARGraph_completeBipartiteGraph_two_three`, `isARGraph_completeBipartiteGraph_two_four`,
  `isARGraph_gluedTree_two`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

/-! ### Internal Tree-Edge Child-Word Helpers -/

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma treeVertex_ext {r t : ℕ} {d₁ d₂ : Fin (r + 1)} {w₁ : Fin d₁.val → Fin t}
    {w₂ : Fin d₂.val → Fin t} (hd : d₁.val = d₂.val)
    (hw : ∀ i : Fin d₁.val, w₁ i = w₂ ⟨i.val, hd ▸ i.isLt⟩) :
    (⟨d₁, w₁⟩ : TreeVertex r t) = ⟨d₂, w₂⟩ := by
  have hd' : d₁ = d₂ := Fin.ext hd
  subst hd'
  congr
  funext i
  exact hw i

private lemma treeVertex_snd_congr {r t : ℕ} {v₁ v₂ : TreeVertex r t} (h : v₁ = v₂)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < v₁.1.val) (hj₂ : j₂ < v₂.1.val) (hj : j₁ = j₂) :
    v₁.2 ⟨j₁, hj₁⟩ = v₂.2 ⟨j₂, hj₂⟩ := by
  subst h
  subst hj
  rfl

private lemma wordIndex_congr_len {t m n : ℕ} (h : m = n) (u : Fin m → Fin t)
    (v : Fin n → Fin t) (huv : ∀ i : Fin m, u i = v ⟨i.val, h ▸ i.isLt⟩) :
    wordIndex u = wordIndex v := by
  subst h
  congr 1
  funext i
  exact huv i

private lemma treeEdgeChild_injective (r t : ℕ) : Function.Injective (@treeEdgeChild r t) := by
  intro p₁ p₂ hc
  obtain ⟨ht1d, ht1w⟩ := (isTreeChild_def _ _).mp (isTreeChild_treeEdge p₁)
  obtain ⟨ht2d, ht2w⟩ := (isTreeChild_def _ _).mp (isTreeChild_treeEdge p₂)
  have hcd : (treeEdgeChild p₁).1.val = (treeEdgeChild p₂).1.val :=
    congrArg (fun v : TreeVertex r t ↦ v.1.val) hc
  have hpd : (treeEdgeParent p₁).1.val = (treeEdgeParent p₂).1.val := by omega
  have hp : treeEdgeParent p₁ = treeEdgeParent p₂ := by
    refine treeVertex_ext hpd fun i ↦ ?_
    exact (ht1w i).symm.trans
      ((treeVertex_snd_congr hc _ _ rfl).trans (ht2w ⟨i.val, hpd ▸ i.isLt⟩))
  exact treeEdge_injective r t (Subtype.ext (by rw [treeEdge_val, treeEdge_val, hp, hc]))

private lemma treeEdgeChild_inj_on_wordIndex {r t : ℕ} {p₁ p₂ : TreeEdgeParam r t}
    (hd : p₁.1.val = p₂.1.val)
    (hw : wordIndex (treeEdgeChild p₁).2 = wordIndex (treeEdgeChild p₂).2) :
    p₁ = p₂ := by
  apply treeEdgeChild_injective r t
  have hcd : (treeEdgeChild p₁).1.val = (treeEdgeChild p₂).1.val := by
    rw [treeEdgeChild_depth, treeEdgeChild_depth, hd]
  rcases h1 : treeEdgeChild p₁ with ⟨d₁, w₁⟩
  rcases h2 : treeEdgeChild p₂ with ⟨d₂, w₂⟩
  rw [h1, h2] at hcd hw
  have hd' : d₁ = d₂ := Fin.ext hcd
  subst hd'
  have heq : w₁ = w₂ := wordIndex_injective hw
  subst heq
  rfl

private lemma parentEdgeParam_depth {r t : ℕ} {d : Fin (r + 1)} (hd : 0 < d.val)
    (u : Fin d.val → Fin t) :
    (parentEdgeParam hd u).1.val = d.val - 1 := by
  have h1 := treeEdgeChild_depth (parentEdgeParam hd u)
  rw [treeEdgeChild_parentEdgeParam hd u] at h1
  dsimp at h1
  omega

private lemma wordIndex_treeEdgeChild_parent {r t : ℕ} {d : Fin (r + 1)} (hd : 0 < d.val)
    (u : Fin d.val → Fin t) :
    wordIndex (treeEdgeChild (parentEdgeParam hd u)).2 = wordIndex u := by
  rw [treeEdgeChild_parentEdgeParam hd u]

private lemma leafEdgeParam_depth {r t : ℕ} (hr : 1 ≤ r) (w : Fin r → Fin t) :
    (leafEdgeParam hr w).1.val = r - 1 := by
  have h1 := treeEdgeChild_depth (leafEdgeParam hr w)
  rw [treeEdgeChild_leafEdgeParam hr w] at h1
  dsimp at h1
  omega

private lemma wordIndex_treeEdgeChild_leaf {r t : ℕ} (hr : 1 ≤ r) (w : Fin r → Fin t) :
    wordIndex (treeEdgeChild (leafEdgeParam hr w)).2 = wordIndex w := by
  rw [treeEdgeChild_leafEdgeParam hr w]

private lemma childEdgeParam_depth {r t : ℕ} {d : Fin (r + 1)} (hd : d.val < r)
    (u : Fin d.val → Fin t) (a : Fin t) :
    (childEdgeParam hd u a).1.val = d.val := by
  have h1 := treeEdgeParent_depth (childEdgeParam hd u a)
  rw [treeEdgeParent_childEdgeParam hd u a] at h1
  exact h1.symm

private lemma childEdgeParam_two_ne {r : ℕ} {d : Fin (r + 1)} (hd : d.val < r)
    (u : Fin d.val → Fin 2) :
    childEdgeParam hd u 0 ≠ childEdgeParam hd u 1 := by
  classical
  let φ : TreeEdgeParam r 2 → ℕ := fun p ↦ (Fintype.equivFin (TreeEdgeParam r 2) p).val
  have hφ : Function.Injective φ :=
    Fin.val_injective.comp (Fintype.equivFin (TreeEdgeParam r 2)).injective
  have hinj : Function.Injective (mkPerfectTreeLabeling φ) :=
    mkPerfectTreeLabeling_injective.mpr hφ
  have hr1 : 1 ≤ r := by omega
  intro hce
  have himg : (univ.image fun a : Fin 2 ↦ φ (childEdgeParam hd u a)).card ≤ 1 := by
    refine (card_le_card (t := {φ (childEdgeParam hd u 0)}) fun x hx ↦ ?_).trans
      (by rw [card_singleton])
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    rcases fin_two_cases a with rfl | rfl
    · exact mem_singleton_self _
    · rw [← hce]; exact mem_singleton_self _
  by_cases hd0 : d.val = 0
  · have hcard := card_incidentLabelFinset hinj ⟨d, u⟩
    rw [degree_perfectTree_root hr1 hd0 u,
      incidentLabelFinset_perfectTree_root hr1 φ hd0 u] at hcard
    omega
  · have hdpos : 0 < d.val := Nat.pos_of_ne_zero hd0
    have hcard := card_incidentLabelFinset hinj ⟨d, u⟩
    rw [degree_perfectTree_interior hdpos hd u,
      incidentLabelFinset_perfectTree_interior φ hdpos hd u] at hcard
    have hle := card_insert_le (φ (parentEdgeParam hdpos u))
      (univ.image fun a : Fin 2 ↦ φ (childEdgeParam hd u a))
    omega

private lemma childWord_childEdgeParam_pair_aux {r : ℕ} {d : Fin (r + 1)} (hd : d.val < r)
    (u : Fin d.val → Fin 2) (a : Fin 2) :
    let w : Fin (d.val + 1) → Fin 2 := fun i ↦
      (treeEdgeChild (childEdgeParam hd u a)).2
        ⟨i.val, by rw [treeEdgeChild_depth, childEdgeParam_depth]; exact i.isLt⟩
    wordIndex (treeEdgeChild (childEdgeParam hd u a)).2 =
      2 * wordIndex u + (w (Fin.last d.val)).val := by
  intro w
  have hlen : (treeEdgeChild (childEdgeParam hd u a)).1.val = d.val + 1 := by
    rw [treeEdgeChild_depth, childEdgeParam_depth]
  have hwi : wordIndex (treeEdgeChild (childEdgeParam hd u a)).2 = wordIndex w :=
    wordIndex_congr_len hlen _ w fun _ ↦ rfl
  rw [hwi, wordIndex_succ]
  have hinit : Fin.init w = u := by
    funext i
    have htc := isTreeChild_treeEdge (childEdgeParam hd u a)
    rw [treeEdgeParent_childEdgeParam] at htc
    exact ((isTreeChild_def _ _).mp htc).2 i
  rw [hinit]

private lemma wordIndex_childEdgeParam_pair {r : ℕ} {d : Fin (r + 1)} (hd : d.val < r)
    (u : Fin d.val → Fin 2) :
    ({wordIndex (treeEdgeChild (childEdgeParam hd u 0)).2,
      wordIndex (treeEdgeChild (childEdgeParam hd u 1)).2} : Finset ℕ) =
      {2 * wordIndex u, 2 * wordIndex u + 1} := by
  let w : Fin 2 → Fin (d.val + 1) → Fin 2 := fun a i ↦
    (treeEdgeChild (childEdgeParam hd u a)).2
      ⟨i.val, by rw [treeEdgeChild_depth, childEdgeParam_depth]; exact i.isLt⟩
  have hne_p : childEdgeParam hd u 0 ≠ childEdgeParam hd u 1 := childEdgeParam_two_ne hd u
  have hne_w : w 0 ≠ w 1 := by
    intro hw
    apply hne_p
    apply treeEdgeChild_injective r 2
    have hcd : (treeEdgeChild (childEdgeParam hd u 0)).1.val =
        (treeEdgeChild (childEdgeParam hd u 1)).1.val := by
      rw [treeEdgeChild_depth, treeEdgeChild_depth, childEdgeParam_depth, childEdgeParam_depth]
    refine treeVertex_ext hcd fun i ↦ ?_
    have hi : i.val < d.val + 1 :=
      lt_of_lt_of_eq i.isLt (by rw [treeEdgeChild_depth, childEdgeParam_depth])
    exact congrFun hw ⟨i.val, hi⟩
  have hinit : Fin.init (w 0) = Fin.init (w 1) := by
    have h0 := isTreeChild_treeEdge (childEdgeParam hd u 0)
    have h1 := isTreeChild_treeEdge (childEdgeParam hd u 1)
    rw [treeEdgeParent_childEdgeParam] at h0 h1
    funext i
    exact (((isTreeChild_def _ _).mp h0).2 i).trans (((isTreeChild_def _ _).mp h1).2 i).symm
  have hlast : w 0 (Fin.last d.val) ≠ w 1 (Fin.last d.val) := fun h ↦
    hne_w (by rw [← Fin.snoc_init_self (w 0), ← Fin.snoc_init_self (w 1), hinit, h])
  rw [childWord_childEdgeParam_pair_aux hd u 0, childWord_childEdgeParam_pair_aux hd u 1]
  change ({2 * wordIndex u + (w 0 (Fin.last d.val)).val,
    2 * wordIndex u + (w 1 (Fin.last d.val)).val} : Finset ℕ) = _
  rcases fin_two_cases (w 0 (Fin.last d.val)) with h0 | h0 <;>
    rcases fin_two_cases (w 1 (Fin.last d.val)) with h1 | h1
  · exact False.elim (hlast (h0.trans h1.symm))
  · simp [h0, h1]
  · simp [h0, h1, Finset.pair_comm]
  · exact False.elim (hlast (h0.trans h1.symm))

/-! ### Perfect Binary Trees $T_{r,2}$ -/

private def supportSwapPivot (r : ℕ) : ℕ :=
  (3 * 2 ^ (r - 1) - 3) / 5

private lemma supportSwapPivot_spec {r : ℕ} (hr : 2 ≤ r) (hdiv : 5 ∣ 3 * 2 ^ (r - 1) - 3) :
    5 ≤ r ∧ 5 * supportSwapPivot r + 3 = 3 * 2 ^ (r - 1) ∧ 9 ≤ supportSwapPivot r ∧
      supportSwapPivot r < 2 ^ (r - 1) ∧ Odd (supportSwapPivot r) := by
  have hge5 : 5 ≤ r := by
    by_contra hlt
    rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl <;> revert hdiv <;> decide
  have hpow16 : 16 ≤ 2 ^ (r - 1) := by
    calc 16 = 2 ^ 4 := by ring
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : 5 * supportSwapPivot r = 3 * 2 ^ (r - 1) - 3 := Nat.mul_div_cancel' hdiv
  have heven : 2 ∣ 2 ^ (r - 1) := by
    rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  rcases heven with ⟨q, hq⟩
  exact ⟨hge5, by omega, by omega, by omega, ⟨(supportSwapPivot r - 1) / 2, by omega⟩⟩

private def adjustedLevelIndex (r : ℕ) (hr : 2 ≤ r) (d y : ℕ) : ℕ :=
  let _ := Nat.lt_of_lt_of_le (by decide : 0 < 2) hr
  if 5 ∣ 3 * 2 ^ (r - 1) - 3 ∧ d = r - 2 then
    let x₀ := supportSwapPivot r
    if y = x₀ then x₀ - 1 else if y = x₀ - 1 then x₀ else y
  else
    y

private def binaryLevelBase (r d : ℕ) : ℕ :=
  2 ^ (r + 1) - 2 ^ (d + 2)

private def levelLabel (r : ℕ) (hr : 2 ≤ r) (d y : ℕ) : ℕ :=
  let y' := adjustedLevelIndex r hr d y
  let β := binaryLevelBase r d
  if Even (r - 1 - d) then β + y' + 1 else β + (2 ^ (d + 1) - y')

/-- Canonical alternating-direction AR-labeling map on `TreeEdgeParam r 2` (`2 ≤ r`), with a
support-level parity swap whenever $5 \mid (3 \cdot 2^{r-1} - 3)$ (i.e. $r \equiv 1 \pmod 4$,
$r \ge 5$). -/
def binaryTreeEdgeLabel (r : ℕ) (hr : 2 ≤ r) (p : TreeEdgeParam r 2) : ℕ :=
  levelLabel r hr p.1.val (wordIndex (treeEdgeChild p).2)

private lemma adjustedLevelIndex_lt {r : ℕ} (hr : 2 ≤ r) {d y : ℕ} (hd : d < r)
    (hy : y < 2 ^ (d + 1)) : adjustedLevelIndex r hr d y < 2 ^ (d + 1) := by
  dsimp only [adjustedLevelIndex]
  split_ifs with hcond
  · obtain ⟨_, _, _, hlt, _⟩ := supportSwapPivot_spec hr hcond.1
    rw [hcond.2, show r - 2 + 1 = r - 1 by omega]; omega
  · obtain ⟨_, _, _, hlt, _⟩ := supportSwapPivot_spec hr hcond.1
    rw [hcond.2, show r - 2 + 1 = r - 1 by omega]; exact hlt
  · exact hy
  · exact hy

private lemma adjustedLevelIndex_inj {r : ℕ} (hr : 2 ≤ r) {d y₁ y₂ : ℕ}
    (h : adjustedLevelIndex r hr d y₁ = adjustedLevelIndex r hr d y₂) : y₁ = y₂ := by
  dsimp only [adjustedLevelIndex] at h
  by_cases hcond : 5 ∣ 3 * 2 ^ (r - 1) - 3 ∧ d = r - 2
  · simp only [hcond] at h
    obtain ⟨_, _, hge9, _, _⟩ := supportSwapPivot_spec hr hcond.1
    split_ifs at h <;> omega
  · simpa [hcond] using h

private lemma levelLabel_mem_Icc {r : ℕ} (hr : 2 ≤ r) {d y : ℕ} (hd : d < r)
    (hy : y < 2 ^ (d + 1)) :
    binaryLevelBase r d + 1 ≤ levelLabel r hr d y ∧
      levelLabel r hr d y ≤ 2 ^ (r + 1) - 2 ^ (d + 1) := by
  have hy' := adjustedLevelIndex_lt hr hd hy
  have hpow : 2 ^ (d + 2) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdbl : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
  dsimp only [levelLabel, binaryLevelBase]
  split_ifs <;> omega

private lemma levelLabel_inj_on_level {r : ℕ} (hr : 2 ≤ r) {d y₁ y₂ : ℕ} (hd : d < r)
    (hy₁ : y₁ < 2 ^ (d + 1)) (hy₂ : y₂ < 2 ^ (d + 1))
    (h : levelLabel r hr d y₁ = levelLabel r hr d y₂) : y₁ = y₂ := by
  have h1 := adjustedLevelIndex_lt hr hd hy₁
  have h2 := adjustedLevelIndex_lt hr hd hy₂
  dsimp only [levelLabel] at h
  split_ifs at h
  · exact adjustedLevelIndex_inj hr (d := d) (by omega)
  · exact adjustedLevelIndex_inj hr (d := d) (by omega)

private lemma wordIndex_treeEdgeChild_lt {r t : ℕ} (ht : 1 ≤ t) (p : TreeEdgeParam r t) :
    wordIndex (treeEdgeChild p).2 < t ^ (p.1.val + 1) := by
  rw [← treeEdgeChild_depth p]
  exact wordIndex_lt ht (treeEdgeChild p).2

/-- Every edge label assigned by `binaryTreeEdgeLabel r hr` lies in `{1, ..., 2 ^ (r + 1) - 2}`. -/
theorem binaryTreeEdgeLabel_bounds (r : ℕ) (hr : 2 ≤ r) (p : TreeEdgeParam r 2) :
    1 ≤ binaryTreeEdgeLabel r hr p ∧ binaryTreeEdgeLabel r hr p ≤ 2 ^ (r + 1) - 2 := by
  have hIcc := levelLabel_mem_Icc hr p.1.isLt (wordIndex_treeEdgeChild_lt (by omega) p)
  have hpow_hi : 2 ^ (p.1.val + 2) ≤ 2 ^ (r + 1) :=
    Nat.pow_le_pow_right (by omega) (by have := p.1.isLt; omega)
  have hpow_lo : 2 ≤ 2 ^ (p.1.val + 1) := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ (p.1.val + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  dsimp only [binaryTreeEdgeLabel, binaryLevelBase] at hIcc ⊢
  omega

/-- The edge labeling `binaryTreeEdgeLabel r hr` is injective on `TreeEdgeParam r 2`. -/
theorem binaryTreeEdgeLabel_injective (r : ℕ) (hr : 2 ≤ r) :
    Function.Injective (binaryTreeEdgeLabel r hr) := by
  intro p₁ p₂ hp
  have hd_eq : p₁.1.val = p₂.1.val := by
    rcases lt_trichotomy p₁.1.val p₂.1.val with hlt | heq | hgt
    · have h1 := levelLabel_mem_Icc hr p₁.1.isLt (wordIndex_treeEdgeChild_lt (by omega) p₁)
      have h2 := levelLabel_mem_Icc hr p₂.1.isLt (wordIndex_treeEdgeChild_lt (by omega) p₂)
      have hpow : 2 ^ (p₁.1.val + 2) ≤ 2 ^ (p₂.1.val + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpowr : 2 ^ (p₁.1.val + 2) ≤ 2 ^ (r + 1) :=
        Nat.pow_le_pow_right (by omega) (by have := p₁.1.isLt; omega)
      dsimp only [binaryTreeEdgeLabel, binaryLevelBase] at hp h1 h2
      omega
    · exact heq
    · have h1 := levelLabel_mem_Icc hr p₁.1.isLt (wordIndex_treeEdgeChild_lt (by omega) p₁)
      have h2 := levelLabel_mem_Icc hr p₂.1.isLt (wordIndex_treeEdgeChild_lt (by omega) p₂)
      have hpow : 2 ^ (p₂.1.val + 2) ≤ 2 ^ (p₁.1.val + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpowr : 2 ^ (p₂.1.val + 2) ≤ 2 ^ (r + 1) :=
        Nat.pow_le_pow_right (by omega) (by have := p₂.1.isLt; omega)
      dsimp only [binaryTreeEdgeLabel, binaryLevelBase] at hp h1 h2
      omega
  have hwi : wordIndex (treeEdgeChild p₁).2 = wordIndex (treeEdgeChild p₂).2 := by
    dsimp only [binaryTreeEdgeLabel] at hp
    rw [hd_eq] at hp
    exact levelLabel_inj_on_level hr p₂.1.isLt
      (hd_eq ▸ wordIndex_treeEdgeChild_lt (by omega) p₁)
      (wordIndex_treeEdgeChild_lt (by omega) p₂) hp
  exact treeEdgeChild_inj_on_wordIndex hd_eq hwi

/-- Pendant-edge formula: every leaf word `w : Fin r → Fin 2` gets label `wordIndex w + 1`. -/
theorem binaryTreeEdgeLabel_leafEdgeParam (r : ℕ) (hr : 2 ≤ r) (w : Fin r → Fin 2) :
    binaryTreeEdgeLabel r hr (leafEdgeParam (by omega) w) = wordIndex w + 1 := by
  dsimp only [binaryTreeEdgeLabel]
  rw [leafEdgeParam_depth (by omega) w, treeEdgeChild_leafEdgeParam (by omega) w]
  dsimp only [levelLabel, adjustedLevelIndex, binaryLevelBase]
  have hne : r - 1 ≠ r - 2 := by omega
  have hev : Even (r - 1 - (r - 1)) := by simp
  have hbase : 2 ^ (r + 1) - 2 ^ (r - 1 + 2) = 0 := by
    rw [show r - 1 + 2 = r + 1 by omega, Nat.sub_self]
  simp [hne, hbase]

private lemma binaryTreeEdgeLabel_parent_of_lt {r : ℕ} (hr : 2 ≤ r) {u : Fin (r - 1) → Fin 2}
    (hu : wordIndex u < 8) :
    binaryTreeEdgeLabel r hr
      (parentEdgeParam (d := ⟨r - 1, by omega⟩) (by dsimp; omega) u) =
      2 ^ r + 2 ^ (r - 1) - wordIndex u := by
  let d : Fin (r + 1) := ⟨r - 1, by omega⟩
  have hd_pos : 0 < d.val := by dsimp [d]; omega
  have hdv : d.val = r - 1 := rfl
  change binaryTreeEdgeLabel r hr (parentEdgeParam hd_pos u) = _
  dsimp only [binaryTreeEdgeLabel]
  rw [parentEdgeParam_depth hd_pos u, treeEdgeChild_parentEdgeParam hd_pos u]
  dsimp only [d]
  dsimp only [levelLabel, adjustedLevelIndex, binaryLevelBase]
  have hr2 : r - 1 - 1 = r - 2 := by omega
  have hr21 : r - 2 + 1 = r - 1 := by omega
  have hodd : ¬ Even (r - 1 - (r - 2)) := by rw [show r - 1 - (r - 2) = 1 by omega]; decide
  have hadj : (if 5 ∣ 3 * 2 ^ (r - 1) - 3 ∧ r - 2 = r - 2 then
      if wordIndex u = supportSwapPivot r then supportSwapPivot r - 1
      else if wordIndex u = supportSwapPivot r - 1 then supportSwapPivot r else wordIndex u
    else wordIndex u) = wordIndex u := by
    split_ifs with hcond
    · obtain ⟨_, _, hge9, _, _⟩ := supportSwapPivot_spec hr hcond.1; omega
    · obtain ⟨_, _, hge9, _, _⟩ := supportSwapPivot_spec hr hcond.1; omega
    · rfl
    · rfl
  have hbase : 2 ^ (r + 1) - 2 ^ (r - 2 + 2) = 2 ^ r := by
    have hdbl : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    rw [show r - 2 + 2 = r by omega, hdbl, Nat.add_sub_cancel]
  have hlt : wordIndex u < 2 ^ (r - 1) := wordIndex_lt (by omega) u
  rw [hr2, hadj]
  simp only [hodd, ↓reduceIte, hbase, hr21]
  omega

/-- First support-parent edge label (`wordIndex u₀ = 0`): equals `2 ^ r + 2 ^ (r - 1)`. -/
theorem binaryTreeEdgeLabel_parent_zero (r : ℕ) (hr : 2 ≤ r) {u₀ : Fin (r - 1) → Fin 2}
    (hu₀ : wordIndex u₀ = 0) :
    binaryTreeEdgeLabel r hr
      (parentEdgeParam (d := ⟨r - 1, by omega⟩) (by dsimp; omega) u₀) =
      2 ^ r + 2 ^ (r - 1) := by
  rw [binaryTreeEdgeLabel_parent_of_lt hr (by omega), hu₀, Nat.sub_zero]

/-- Second support-parent edge label (`wordIndex u₁ = 1`): equals `2 ^ r + 2 ^ (r - 1) - 1`. -/
theorem binaryTreeEdgeLabel_parent_one (r : ℕ) (hr : 2 ≤ r) {u₁ : Fin (r - 1) → Fin 2}
    (hu₁ : wordIndex u₁ = 1) :
    binaryTreeEdgeLabel r hr
      (parentEdgeParam (d := ⟨r - 1, by omega⟩) (by dsimp; omega) u₁) =
      2 ^ r + 2 ^ (r - 1) - 1 := by
  rw [binaryTreeEdgeLabel_parent_of_lt hr (by omega), hu₁]

private lemma image_child_binaryTreeEdgeLabel {r : ℕ} (hr : 2 ≤ r) {d : Fin (r + 1)}
    (hd : d.val < r) (u : Fin d.val → Fin 2) :
    (univ.image fun a : Fin 2 ↦ binaryTreeEdgeLabel r hr (childEdgeParam hd u a)) =
      {levelLabel r hr d.val (2 * wordIndex u),
       levelLabel r hr d.val (2 * wordIndex u + 1)} := by
  have himg : (univ.image fun a : Fin 2 ↦ binaryTreeEdgeLabel r hr (childEdgeParam hd u a)) =
      ({wordIndex (treeEdgeChild (childEdgeParam hd u 0)).2,
        wordIndex (treeEdgeChild (childEdgeParam hd u 1)).2} : Finset ℕ).image
          (levelLabel r hr d.val) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      rcases fin_two_cases a with rfl | rfl
      · exact ⟨_, Or.inl rfl, by dsimp [binaryTreeEdgeLabel]; rw [childEdgeParam_depth hd u 0]⟩
      · exact ⟨_, Or.inr rfl, by dsimp [binaryTreeEdgeLabel]; rw [childEdgeParam_depth hd u 1]⟩
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact ⟨0, by dsimp [binaryTreeEdgeLabel]; rw [childEdgeParam_depth hd u 0]⟩
      · exact ⟨1, by dsimp [binaryTreeEdgeLabel]; rw [childEdgeParam_depth hd u 1]⟩
  rw [himg, wordIndex_childEdgeParam_pair hd u]
  simp

private lemma isARVertex_binaryTree_interior {r : ℕ} (hr : 2 ≤ r) {d : Fin (r + 1)}
    (hd_pos : 0 < d.val) (hd_lt : d.val ≤ r - 2) (u : Fin d.val → Fin 2) :
    IsARVertex (perfectTree r 2) (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)) ⟨d, u⟩ := by
  have hd_r : d.val < r := by omega
  rw [isARVertex_iff_incidentLabelFinset
    (mkPerfectTreeLabeling_injective.mpr (binaryTreeEdgeLabel_injective r hr)),
    incidentLabelFinset_perfectTree_interior (binaryTreeEdgeLabel r hr) hd_pos hd_r u,
    image_child_binaryTreeEdgeLabel hr hd_r u]
  let z := wordIndex u
  let β := binaryLevelBase r d.val
  let α := binaryTreeEdgeLabel r hr (parentEdgeParam hd_pos u)
  have hα_Icc : binaryLevelBase r (d.val - 1) + 1 ≤ α ∧ α ≤ 2 ^ (r + 1) - 2 ^ d.val := by
    have h0 := levelLabel_mem_Icc hr (by omega : d.val - 1 < r)
      (by rw [show d.val - 1 + 1 = d.val by omega]; exact wordIndex_lt (by omega) u)
    dsimp only [α, binaryTreeEdgeLabel]
    rw [parentEdgeParam_depth hd_pos u, treeEdgeChild_parentEdgeParam hd_pos u]
    dsimp only
    rw [Nat.sub_add_cancel hd_pos] at h0
    exact h0
  have hz : 2 * z + 1 < 2 ^ (d.val + 1) := by
    have hzu : z < 2 ^ d.val := wordIndex_lt (by omega) u
    have : 2 ^ (d.val + 1) = 2 * 2 ^ d.val := by ring
    omega
  have hsw : (adjustedLevelIndex r hr d.val (2 * z) = 2 * z ∧
        adjustedLevelIndex r hr d.val (2 * z + 1) = 2 * z + 1) ∨
      (adjustedLevelIndex r hr d.val (2 * z) = 2 * z + 1 ∧
        adjustedLevelIndex r hr d.val (2 * z + 1) = 2 * z) := by
    dsimp only [adjustedLevelIndex]
    by_cases hcond : 5 ∣ 3 * 2 ^ (r - 1) - 3 ∧ d.val = r - 2
    · obtain ⟨_, _, hge9, _, ⟨m, hm⟩⟩ := supportSwapPivot_spec hr hcond.1
      have hsw_aux : ∀ x₀ : ℕ, 9 ≤ x₀ → x₀ = 2 * m + 1 →
          let sw := fun y ↦ if y = x₀ then x₀ - 1 else if y = x₀ - 1 then x₀ else y
          (sw (2 * z) = 2 * z ∧ sw (2 * z + 1) = 2 * z + 1) ∨
            (sw (2 * z) = 2 * z + 1 ∧ sw (2 * z + 1) = 2 * z) := by
        intro x₀ hx0 hxm sw
        by_cases hzm : 2 * z = x₀ - 1
        · right; dsimp [sw]; split_ifs <;> omega
        · left; dsimp [sw]; split_ifs <;> omega
      simp only [hcond, and_self, ↓reduceIte]
      exact hsw_aux (supportSwapPivot r) hge9 hm
    · simp only [hcond, ↓reduceIte]
      left; simp
  have hadj_diff : levelLabel r hr d.val (2 * z) = levelLabel r hr d.val (2 * z + 1) + 1 ∨
      levelLabel r hr d.val (2 * z + 1) = levelLabel r hr d.val (2 * z) + 1 := by
    dsimp only [levelLabel]
    rcases hsw with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> split_ifs <;>
      first | (left; omega) | (right; omega)
  let k := min (levelLabel r hr d.val (2 * z)) (levelLabel r hr d.val (2 * z + 1))
  have hb0 := levelLabel_mem_Icc hr hd_r (by omega : 2 * z < 2 ^ (d.val + 1))
  have hb1 := levelLabel_mem_Icc hr hd_r hz
  have hk_lo : β + 1 ≤ k := le_min hb0.1 hb1.1
  have hk_hi : k + 1 ≤ 2 ^ (r + 1) - 2 ^ (d.val + 1) := by
    have : k + 1 = max (levelLabel r hr d.val (2 * z)) (levelLabel r hr d.val (2 * z + 1)) := by
      omega
    rw [this]; exact max_le hb0.2 hb1.2
  have hfin : insert α {levelLabel r hr d.val (2 * z), levelLabel r hr d.val (2 * z + 1)} =
      ({k, k + 1, α} : Finset ℕ) := by
    ext x; simp only [mem_insert, mem_singleton, k]; omega
  rw [hfin]
  let A := 2 ^ (r + 1)
  let B := 2 ^ d.val
  have h2d1 : 2 ^ (d.val + 1) = 2 * B := by dsimp [B]; ring
  have h2d2 : 2 ^ (d.val + 2) = 4 * B := by dsimp [B]; ring
  have h2dm : 2 ^ (d.val - 1 + 2) = 2 * B := by
    rw [show d.val - 1 + 2 = d.val + 1 by omega, h2d1]
  have h8B : 8 * B ≤ A := by
    calc 8 * B = 2 ^ (d.val + 3) := by dsimp [B]; ring
      _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  dsimp only [β, binaryLevelBase] at hk_lo hα_Icc
  rw [h2d1] at hk_hi; rw [h2d2] at hk_lo; rw [h2dm] at hα_Icc
  have hB : 1 ≤ B := Nat.one_le_pow d.val 2 (by omega)
  exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)

private lemma isARVertex_binaryTree_support {r : ℕ} (hr : 2 ≤ r) (u : Fin (r - 1) → Fin 2) :
    IsARVertex (perfectTree r 2) (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr))
      ⟨⟨r - 1, by omega⟩, u⟩ := by
  let d : Fin (r + 1) := ⟨r - 1, by omega⟩
  have hd_pos : 0 < d.val := by dsimp [d]; omega
  have hd_lt : d.val < r := by dsimp [d]; omega
  rw [isARVertex_iff_incidentLabelFinset
    (mkPerfectTreeLabeling_injective.mpr (binaryTreeEdgeLabel_injective r hr)),
    incidentLabelFinset_perfectTree_interior (binaryTreeEdgeLabel r hr) hd_pos hd_lt u,
    image_child_binaryTreeEdgeLabel hr hd_lt u]
  let x := wordIndex u
  have hx : x < 2 ^ (r - 1) := wordIndex_lt (by omega) u
  have hchild : ∀ y : ℕ, levelLabel r hr d.val y = y + 1 := fun y ↦ by
    dsimp only [levelLabel, adjustedLevelIndex, binaryLevelBase, d]
    have hne : r - 1 ≠ r - 2 := by omega
    have hsub : 2 ^ (r + 1) - 2 ^ (r - 1 + 2) = 0 := by
      rw [show r - 1 + 2 = r + 1 by omega, Nat.sub_self]
    simp [hne, hsub]
  rw [hchild (2 * x), hchild (2 * x + 1)]
  let α := binaryTreeEdgeLabel r hr (parentEdgeParam hd_pos u)
  have hfin : insert α {2 * x + 1, 2 * x + 1 + 1} = ({2 * x + 1, 2 * x + 2, α} : Finset ℕ) := by
    ext y; simp only [mem_insert, mem_singleton]; tauto
  rw [hfin]
  have hα_val : α = 2 ^ r + (2 ^ (r - 1) - adjustedLevelIndex r hr (r - 2) x) := by
    dsimp only [α, binaryTreeEdgeLabel]
    rw [parentEdgeParam_depth hd_pos u, treeEdgeChild_parentEdgeParam hd_pos u]
    dsimp only [levelLabel, binaryLevelBase, d]
    have hodd : ¬ Even (r - 1 - (r - 2)) := by rw [show r - 1 - (r - 2) = 1 by omega]; decide
    have hbase : 2 ^ (r + 1) - 2 ^ (r - 2 + 2) = 2 ^ r := by
      have hdbl : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      rw [show r - 2 + 2 = r by omega, hdbl, Nat.add_sub_cancel]
    simp only [show r - 1 - 1 = r - 2 by omega, hodd, ↓reduceIte, hbase,
      show r - 2 + 1 = r - 1 by omega]
    dsimp [x]
  have hα_lo : 2 ^ r + 1 ≤ α := by
    have hlt := adjustedLevelIndex_lt hr (by omega : r - 2 < r)
      (by rw [show r - 2 + 1 = r - 1 by omega]; exact hx)
    rw [show r - 2 + 1 = r - 1 by omega] at hlt
    omega
  have h2x2 : 2 * x + 2 ≤ 2 ^ r := by
    have hr1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    omega
  refine (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr ?_
  have h3pow : 2 ^ r + 2 ^ (r - 1) = 3 * 2 ^ (r - 1) := by
    conv_lhs => lhs; rw [show r = (r - 1) + 1 by omega, pow_succ']
    ring
  by_cases hdiv : 5 ∣ 3 * 2 ^ (r - 1) - 3
  · obtain ⟨_, hx0_eq, hx0_ge9, hx0_lt, _⟩ := supportSwapPivot_spec hr hdiv
    let x₀ := supportSwapPivot r
    have hadj : adjustedLevelIndex r hr (r - 2) x =
        if x = x₀ then x₀ - 1 else if x = x₀ - 1 then x₀ else x := by
      simp [adjustedLevelIndex, hdiv, x₀]
    rw [hα_val, hadj]
    split_ifs with h1 h2 <;> [rw [h1]; rw [h2]; skip] <;> omega
  · have hadj : adjustedLevelIndex r hr (r - 2) x = x := by simp [adjustedLevelIndex, hdiv]
    rw [hα_val, hadj]
    intro hcol
    exact hdiv ⟨x, by omega⟩

/-- For `2 ≤ r`, `mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)` is an AR-labeling of
`perfectTree r 2` with bound `2 ^ (r + 1) - 2`. -/
theorem isARLabelingWithBound_binaryTreeEdgeLabel (r : ℕ) (hr : 2 ≤ r) :
    IsARLabelingWithBound (perfectTree r 2)
      (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)) (2 ^ (r + 1) - 2) := by
  rw [isARLabelingWithBound_def, isARLabeling_def, mkPerfectTreeLabeling_injective]
  refine ⟨⟨binaryTreeEdgeLabel_injective r hr, ?_⟩,
    (forall_mkPerfectTreeLabeling_iff (P := fun x ↦ 1 ≤ x ∧ x ≤ 2 ^ (r + 1) - 2)).mpr
      (binaryTreeEdgeLabel_bounds r hr)⟩
  rintro ⟨d, u⟩
  by_cases hd0 : d.val = 0
  · refine isARVertex_of_degree_le_two
      (mkPerfectTreeLabeling_injective.mpr (binaryTreeEdgeLabel_injective r hr)) ?_ ?_
    · exact (forall_mkPerfectTreeLabeling_iff (P := fun x ↦ 0 < x)).mpr
        fun p ↦ (binaryTreeEdgeLabel_bounds r hr p).1
    · rw [degree_perfectTree_root (by omega) hd0 u]
  · by_cases hdr : d.val = r
    · refine isARVertex_of_degree_le_two
        (mkPerfectTreeLabeling_injective.mpr (binaryTreeEdgeLabel_injective r hr)) ?_ ?_
      · exact (forall_mkPerfectTreeLabeling_iff (P := fun x ↦ 0 < x)).mpr
          fun p ↦ (binaryTreeEdgeLabel_bounds r hr p).1
      · rw [degree_perfectTree_leaf (by omega) hdr u]; omega
    · by_cases hsup : d.val = r - 1
      · have hd' : d = ⟨r - 1, Nat.lt_succ_of_le (Nat.sub_le r 1)⟩ := Fin.ext hsup
        subst hd'
        exact isARVertex_binaryTree_support hr u
      · exact isARVertex_binaryTree_interior hr (Nat.pos_of_ne_zero hd0)
          (by have := d.isLt; omega) u

/-- Every perfect binary tree `perfectTree r 2` ($T_{r,2}$) is an AR-graph. -/
theorem isARGraph_perfectTree_two (r : ℕ) : IsARGraph (perfectTree r 2) := by
  rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
  · have hr0' : r = 0 := by omega
    subst hr0'
    exact isARGraph_of_card_edgeFinset_eq_zero _ (by simp)
  · rw [isARGraph_def, card_edgeFinset_perfectTree_two]
    let φ : TreeEdgeParam 1 2 → ℕ := fun p ↦ wordIndex (treeEdgeChild p).2 + 1
    have hφ_inj : Function.Injective φ := fun p₁ p₂ hp ↦ by
      dsimp only [φ] at hp
      exact treeEdgeChild_inj_on_wordIndex (by omega) (by omega)
    have hφ_bnd : ∀ p : TreeEdgeParam 1 2, 1 ≤ φ p ∧ φ p ≤ 2 := fun p ↦ by
      have hlt := wordIndex_treeEdgeChild_lt (by omega : 1 ≤ 2) p
      have hdv : p.1.val = 0 := by omega
      rw [hdv, zero_add, pow_one] at hlt
      dsimp only [φ]; omega
    refine ⟨mkPerfectTreeLabeling φ, ?_⟩
    rw [isARLabelingWithBound_def, isARLabeling_def, mkPerfectTreeLabeling_injective]
    refine ⟨⟨hφ_inj, fun ⟨d, u⟩ ↦ ?_⟩,
      (forall_mkPerfectTreeLabeling_iff (P := fun x ↦ 1 ≤ x ∧ x ≤ 2 ^ (1 + 1) - 2)).mpr
        fun p ↦ by have := hφ_bnd p; omega⟩
    refine isARVertex_of_degree_le_two (mkPerfectTreeLabeling_injective.mpr hφ_inj) ?_ ?_
    · exact (forall_mkPerfectTreeLabeling_iff (P := fun x ↦ 0 < x)).mpr fun p ↦ (hφ_bnd p).1
    · rcases (by omega : d.val = 0 ∨ d.val = 1) with h0 | h1
      · rw [degree_perfectTree_root (by omega) h0 u]
      · rw [degree_perfectTree_leaf (by omega) h1 u]; omega
  · rw [isARGraph_def, card_edgeFinset_perfectTree_two]
    exact ⟨mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr2),
      isARLabelingWithBound_binaryTreeEdgeLabel r hr2⟩

/-- Every inductive perfect binary tree `SimpleGraph.perfectBinaryTree r` is an AR-graph. -/
theorem isARGraph_perfectBinaryTree (r : ℕ) : IsARGraph (SimpleGraph.perfectBinaryTree r) :=
  IsARGraph.of_iso (perfectTreeTwoIso r) (isARGraph_perfectTree_two r)

/-! ### Complete Bipartite Graphs $K_{2,3}$, $K_{2,4}$ and Depth-$1$ Glued Binary Trees -/

private def completeBipartiteGraphSwapIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toFun := Sum.swap
  invFun := Sum.swap
  left_inv := Sum.swap_swap
  right_inv := Sum.swap_swap
  map_rel_iff' {x y} := by rcases x with a | b <;> rcases y with a' | b' <;> simp

private def childBitOne (p : TreeEdgeParam 1 2) : Fin 2 :=
  (treeEdgeChild p).2 ⟨0, by rw [treeEdgeChild_depth]; omega⟩

private lemma childBitOne_leaf (w : Fin 1 → Fin 2) :
    childBitOne (leafEdgeParam (t := 2) (by omega) w) = w 0 := by
  dsimp only [childBitOne]
  exact treeVertex_snd_congr (treeEdgeChild_leafEdgeParam (t := 2) (by omega) w) _ _ rfl

private lemma gluedTree_one_two_label_ok {n : ℕ} (_hn : 1 ≤ n) (wt : Fin n → Fin 2 → ℕ)
    (hwt_inj : Function.Injective (Function.uncurry wt))
    (hwt_bnd : ∀ c : Fin n, ∀ b : Fin 2, 1 ≤ wt c b ∧ wt c b ≤ 2 * n)
    (hleaf : ∀ w : Fin 1 → Fin 2,
      DistinctSubsetSums (univ.image fun c : Fin n ↦ wt c (w 0))) :
    IsARGraph (gluedTree 1 2 n) := by
  let ψ : Fin n → TreeEdgeParam 1 2 → ℕ := fun c p ↦ wt c (childBitOne p)
  have hψ_inj : Function.Injective (Function.uncurry ψ) := by
    rintro ⟨c₁, p₁⟩ ⟨c₂, p₂⟩ hp
    have heq := hwt_inj (a₁ := (c₁, childBitOne p₁)) (a₂ := (c₂, childBitOne p₂)) hp
    obtain ⟨rfl, hb⟩ := Prod.mk.inj heq
    have hp_eq : p₁ = p₂ := by
      apply treeEdgeChild_injective 1 2
      have hcd : (treeEdgeChild p₁).1.val = (treeEdgeChild p₂).1.val := by
        rw [treeEdgeChild_depth, treeEdgeChild_depth]; omega
      refine treeVertex_ext hcd fun i ↦ ?_
      have hi0 : i.val = 0 := by rw [treeEdgeChild_depth] at i; omega
      have hb0 := hb
      dsimp only [childBitOne] at hb0
      exact (treeVertex_snd_congr rfl _ _ hi0).trans
        (hb0.trans (treeVertex_snd_congr rfl _ _ hi0.symm))
    rw [hp_eq]
  have hψ_bnd : ∀ c : Fin n, ∀ p : TreeEdgeParam 1 2, 1 ≤ ψ c p ∧ ψ c p ≤ 2 * n :=
    fun c p ↦ hwt_bnd c (childBitOne p)
  rw [isARGraph_def, card_edgeFinset_gluedTree, card_edgeFinset_perfectTree_two]
  refine ⟨mkGluedTreeLabeling ψ, ?_⟩
  rw [isARLabelingWithBound_def, isARLabeling_def, mkGluedTreeLabeling_injective]
  refine ⟨⟨hψ_inj, fun v ↦ ?_⟩,
    (forall_mkGluedTreeLabeling_iff (P := fun x ↦ 1 ≤ x ∧ x ≤ n * (2 ^ (1 + 1) - 2))).mpr
      fun c p ↦ by have := hψ_bnd c p; omega⟩
  rcases v with ⟨c, ⟨d, u⟩⟩ | w
  · refine isARVertex_of_degree_le_two (mkGluedTreeLabeling_injective.mpr hψ_inj) ?_ ?_
    · exact (forall_mkGluedTreeLabeling_iff (P := fun x ↦ 0 < x)).mpr
        fun c' p' ↦ (hψ_bnd c' p').1
    · have hd0 : d.val = 0 := by omega
      rw [degree_gluedTree_inl, degree_perfectTree_root (r := 1) (t := 2)
        (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) (by omega) hd0 u]
  · rw [isARVertex_iff_incidentLabelFinset (mkGluedTreeLabeling_injective.mpr hψ_inj),
      incidentLabelFinset_gluedTree_inr (by omega) ψ w]
    simpa [ψ, childBitOne_leaf] using hleaf w

private lemma isARGraph_gluedTree_one_two_two : IsARGraph (gluedTree 1 2 2) := by
  let wt : Fin 2 → Fin 2 → ℕ := fun c b ↦ 2 * c.val + b.val + 1
  refine gluedTree_one_two_label_ok (by omega) wt ?_ ?_ fun w ↦ ?_
  · rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ h
    change 2 * c₁.val + b₁.val + 1 = 2 * c₂.val + b₂.val + 1 at h
    have hc₁ := c₁.isLt; have hc₂ := c₂.isLt; have hb₁ := b₁.isLt; have hb₂ := b₂.isLt
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · intro c b; dsimp only [wt]; omega
  · exact distinctSubsetSums_of_card_le_two (fun x hx ↦ by
      obtain ⟨c, _, rfl⟩ := mem_image.mp hx; dsimp [wt]; omega)
      ((card_image_le).trans (by simp))

private def k23Weight (c : Fin 3) (b : Fin 2) : ℕ :=
  match c.val, b.val with
  | 0, 0 => 1 | 0, _ => 2 | 1, 0 => 3 | 1, _ => 5 | _, 0 => 6 | _, _ => 4

private lemma isARGraph_gluedTree_one_two_three : IsARGraph (gluedTree 1 2 3) := by
  refine gluedTree_one_two_label_ok (by omega) k23Weight ?_ ?_ fun w ↦ ?_
  · rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ h
    dsimp only [Function.uncurry] at h
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [k23Weight] at h ⊢
  · intro c b; fin_cases c <;> fin_cases b <;> simp [k23Weight]
  · have himg : (univ.image fun c : Fin 3 ↦ k23Weight c (w 0)) =
        {k23Weight 0 (w 0), k23Weight 1 (w 0), k23Weight 2 (w 0)} := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ by fin_cases c <;> simp_all,
        fun h ↦ by rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩;
          exact ⟨2, rfl⟩]⟩
    rw [himg]
    rcases fin_two_cases (w 0) with hw0 | hw0 <;> rw [hw0]
    · change DistinctSubsetSums ({1, 3, 6} : Finset ℕ)
      exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
    · have hset : ({k23Weight 0 1, k23Weight 1 1, k23Weight 2 1} : Finset ℕ) = {2, 4, 5} := by
        ext x; simp [k23Weight]; tauto
      rw [hset]
      exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)

/-- The complete bipartite graph $K_{3,2}$ (`completeBipartiteGraph (Fin 3) (Fin 2)`) is an
AR-graph. -/
theorem isARGraph_completeBipartiteGraph_three_two :
    IsARGraph (completeBipartiteGraph (Fin 3) (Fin 2)) :=
  IsARGraph.of_iso (gluedTreeDepthOneIso 2 3) isARGraph_gluedTree_one_two_three

/-- The complete bipartite graph $K_{2,3}$ (`completeBipartiteGraph (Fin 2) (Fin 3)`) is an
AR-graph. -/
theorem isARGraph_completeBipartiteGraph_two_three :
    IsARGraph (completeBipartiteGraph (Fin 2) (Fin 3)) :=
  IsARGraph.of_iso (completeBipartiteGraphSwapIso (Fin 3) (Fin 2))
    isARGraph_completeBipartiteGraph_three_two

private def k24Weight (c : Fin 4) (b : Fin 2) : ℕ :=
  match c.val, b.val with
  | 0, 0 => 1 | 0, _ => 3 | 1, 0 => 2 | 1, _ => 5
  | 2, 0 => 4 | 2, _ => 6 | _, 0 => 8 | _, _ => 7

private lemma isARGraph_gluedTree_one_two_four : IsARGraph (gluedTree 1 2 4) := by
  refine gluedTree_one_two_label_ok (by omega) k24Weight ?_ ?_ fun w ↦ ?_
  · rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ h
    dsimp only [Function.uncurry] at h
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [k24Weight] at h ⊢
  · intro c b; fin_cases c <;> fin_cases b <;> simp [k24Weight]
  · have himg : (univ.image fun c : Fin 4 ↦ k24Weight c (w 0)) =
        {k24Weight 0 (w 0), k24Weight 1 (w 0), k24Weight 2 (w 0), k24Weight 3 (w 0)} := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ by fin_cases c <;> simp_all,
        fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;>
          [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]⟩
    rw [himg]
    rcases fin_two_cases (w 0) with hw0 | hw0 <;> rw [hw0]
    · change DistinctSubsetSums ({1, 2, 4, 8} : Finset ℕ)
      have h3 : DistinctSubsetSums ({1, 2, 4} : Finset ℕ) :=
        (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
      rw [distinctSubsetSums_quadruple_iff (by omega) (by omega) h3 (by omega) (by simp),
        mem_forbiddenFourthValues_iff]
      omega
    · have hset : ({k24Weight 0 1, k24Weight 1 1, k24Weight 2 1, k24Weight 3 1} : Finset ℕ) =
          {3, 5, 6, 7} := by
        ext x; simp [k24Weight]
      rw [hset]
      have h3 : DistinctSubsetSums ({3, 5, 6} : Finset ℕ) :=
        (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
      rw [distinctSubsetSums_quadruple_iff (by omega) (by omega) h3 (by omega) (by simp),
        mem_forbiddenFourthValues_iff]
      omega

/-- The complete bipartite graph $K_{4,2}$ (`completeBipartiteGraph (Fin 4) (Fin 2)`) is an
AR-graph. -/
theorem isARGraph_completeBipartiteGraph_four_two :
    IsARGraph (completeBipartiteGraph (Fin 4) (Fin 2)) :=
  IsARGraph.of_iso (gluedTreeDepthOneIso 2 4) isARGraph_gluedTree_one_two_four

/-- The complete bipartite graph $K_{2,4}$ (`completeBipartiteGraph (Fin 2) (Fin 4)`) is an
AR-graph. -/
theorem isARGraph_completeBipartiteGraph_two_four :
    IsARGraph (completeBipartiteGraph (Fin 2) (Fin 4)) :=
  IsARGraph.of_iso (completeBipartiteGraphSwapIso (Fin 4) (Fin 2))
    isARGraph_completeBipartiteGraph_four_two

/-! ### Generalized Glued Binary Trees $GT_{r,2}^{(n)}$ ($n \le 4$) -/

private lemma shift_copy_eq_of_eq {r n : ℕ} (μ : ℕ) {ψ : Fin n → TreeEdgeParam r 2 → ℕ}
    (hψ_loc : ∀ c p, c.val * μ + 1 ≤ ψ c p ∧ ψ c p ≤ c.val * μ + μ)
    {c₁ c₂ : Fin n} {p₁ p₂ : TreeEdgeParam r 2} (hp : ψ c₁ p₁ = ψ c₂ p₂) : c₁ = c₂ := by
  have hb1 := hψ_loc c₁ p₁
  have hb2 := hψ_loc c₂ p₂
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hc_le : (c₁.val + 1) * μ ≤ c₂.val * μ := Nat.mul_le_mul_right μ hlt
    have hmul : (c₁.val + 1) * μ = c₁.val * μ + μ := by ring
    omega
  · have hc_le : (c₂.val + 1) * μ ≤ c₁.val * μ := Nat.mul_le_mul_right μ hgt
    have hmul : (c₂.val + 1) * μ = c₂.val * μ + μ := by ring
    omega

private lemma isARVertex_gluedTree_shift_inl {r n : ℕ} (hr : 2 ≤ r)
    (ψ : Fin n → TreeEdgeParam r 2 → ℕ) (hψ_inj : Function.Injective (Function.uncurry ψ))
    (c : Fin n) (d : Fin r) (u : Fin d.val → Fin 2)
    (hmatch : ∀ p : TreeEdgeParam r 2,
      (p.1.val = d.val ∨ p.1.val = d.val - 1) →
        ψ c p = c.val * (2 ^ (r + 1) - 2) + binaryTreeEdgeLabel r hr p) :
    IsARVertex (gluedTree r 2 n) (mkGluedTreeLabeling ψ) (Sum.inl (c, ⟨d, u⟩)) := by
  let μ := 2 ^ (r + 1) - 2
  let d' : Fin (r + 1) := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩
  have hcopy0 := isARLabelingWithBound_binaryTreeEdgeLabel r hr
  have hinj0 : Function.Injective (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)) :=
    (isARLabeling_def.mp (isARLabelingWithBound_def.mp hcopy0).1).1
  have har0 : IsARVertex (perfectTree r 2)
      (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)) ⟨d', u⟩ :=
    (isARLabeling_def.mp (isARLabelingWithBound_def.mp hcopy0).1).2 ⟨d', u⟩
  have hmatch_set : incidentLabelFinset (gluedTree r 2 n) (mkGluedTreeLabeling ψ)
      (Sum.inl (c, ⟨d, u⟩)) =
      (incidentLabelFinset (perfectTree r 2)
        (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)) ⟨d', u⟩).image (c.val * μ + ·) := by
    rw [incidentLabelFinset_gluedTree_inl ψ c d u]
    change incidentLabelFinset (perfectTree r 2) (mkPerfectTreeLabeling (ψ c)) ⟨d', u⟩ =
      (incidentLabelFinset (perfectTree r 2)
        (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)) ⟨d', u⟩).image (c.val * μ + ·)
    have hdlt : d'.val < r := d.isLt
    by_cases hd0 : d.val = 0
    · have hd0' : d'.val = 0 := hd0
      rw [incidentLabelFinset_perfectTree_root (by omega) (ψ c) hd0' u,
        incidentLabelFinset_perfectTree_root (by omega) (binaryTreeEdgeLabel r hr) hd0' u]
      ext x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨_, ⟨a, rfl⟩, (hmatch _ (Or.inl (childEdgeParam_depth hdlt u a))).symm⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, hmatch _ (Or.inl (childEdgeParam_depth hdlt u a))⟩
    · have hdpos : 0 < d'.val := Nat.pos_of_ne_zero hd0
      rw [incidentLabelFinset_perfectTree_interior (ψ c) hdpos hdlt u,
        incidentLabelFinset_perfectTree_interior (binaryTreeEdgeLabel r hr) hdpos hdlt u,
        image_insert]
      congr 1
      · exact hmatch _ (Or.inr (parentEdgeParam_depth hdpos u))
      · ext x
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨_, ⟨a, rfl⟩, (hmatch _ (Or.inl (childEdgeParam_depth hdlt u a))).symm⟩
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨a, hmatch _ (Or.inl (childEdgeParam_depth hdlt u a))⟩
  by_cases hc0 : c.val = 0
  · rw [isARVertex_iff_incidentLabelFinset (mkGluedTreeLabeling_injective.mpr hψ_inj), hmatch_set,
      hc0, zero_mul]
    simpa using (isARVertex_iff_incidentLabelFinset hinj0).mp har0
  · have hcpos : 0 < c.val := Nat.pos_of_ne_zero hc0
    have hdeg0 : (perfectTree r 2).degree ⟨d', u⟩ ≤ 4 := by
      by_cases hd0 : d.val = 0
      · have hd0' : d'.val = 0 := hd0
        rw [degree_perfectTree_root (by omega) hd0' u]; omega
      · rw [degree_perfectTree_interior (d := d') (Nat.pos_of_ne_zero hd0) d.isLt u]; omega
    have hbnd0 : ∀ x ∈ incidentLabelFinset (perfectTree r 2)
        (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)) ⟨d', u⟩, x ≤ c.val * μ := by
      intro x hx
      rw [mem_incidentLabelFinset_iff] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨p, hp⟩ := treeEdge_surjective r 2 ⟨s(⟨d', u⟩, w), hw⟩
      rw [← hp, mkPerfectTreeLabeling_treeEdge]
      exact (binaryTreeEdgeLabel_bounds r hr p).2.trans (Nat.le_mul_of_pos_left μ hcpos)
    exact isARVertex_of_shift_le_four (mkGluedTreeLabeling_injective.mpr hψ_inj) hinj0
      har0 hdeg0 hbnd0 hmatch_set

private lemma isARGraph_gluedTree_two_le_three {r n : ℕ} (hr : 2 ≤ r) (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    IsARGraph (gluedTree r 2 n) := by
  let μ := 2 ^ (r + 1) - 2
  let ψ : Fin n → TreeEdgeParam r 2 → ℕ := fun c p ↦ c.val * μ + binaryTreeEdgeLabel r hr p
  have hψ_loc : ∀ c : Fin n, ∀ p : TreeEdgeParam r 2,
      c.val * μ + 1 ≤ ψ c p ∧ ψ c p ≤ c.val * μ + μ := fun c p ↦ by
    have hb := binaryTreeEdgeLabel_bounds r hr p
    dsimp only [ψ]; omega
  have hψ_inj : Function.Injective (Function.uncurry ψ) := by
    rintro ⟨c₁, p₁⟩ ⟨c₂, p₂⟩ hp
    dsimp only [Function.uncurry] at hp
    have hc := shift_copy_eq_of_eq μ hψ_loc hp
    subst hc
    have hp' : binaryTreeEdgeLabel r hr p₁ = binaryTreeEdgeLabel r hr p₂ := by
      dsimp only [ψ] at hp; omega
    rw [binaryTreeEdgeLabel_injective r hr hp']
  have hψ_bnd : ∀ c : Fin n, ∀ p : TreeEdgeParam r 2, 1 ≤ ψ c p ∧ ψ c p ≤ n * μ := fun c p ↦ by
    have hloc := hψ_loc c p
    have hmul : (c.val + 1) * μ ≤ n * μ := Nat.mul_le_mul_right μ c.isLt
    have hadd : (c.val + 1) * μ = c.val * μ + μ := by ring
    omega
  rw [isARGraph_def, card_edgeFinset_gluedTree, card_edgeFinset_perfectTree_two]
  refine ⟨mkGluedTreeLabeling ψ, ?_⟩
  rw [isARLabelingWithBound_def, isARLabeling_def, mkGluedTreeLabeling_injective]
  refine ⟨⟨hψ_inj, fun v ↦ ?_⟩,
    (forall_mkGluedTreeLabeling_iff (P := fun x ↦ 1 ≤ x ∧ x ≤ n * (2 ^ (r + 1) - 2))).mpr hψ_bnd⟩
  rcases v with ⟨c, ⟨d, u⟩⟩ | w
  · exact isARVertex_gluedTree_shift_inl hr ψ hψ_inj c d u fun _ _ ↦ rfl
  · rcases eq_or_lt_of_le hn3 with rfl | hn2'
    · rw [isARVertex_iff_incidentLabelFinset (mkGluedTreeLabeling_injective.mpr hψ_inj),
        incidentLabelFinset_gluedTree_inr (by omega) ψ w]
      let k := wordIndex w + 1
      have hleaf := binaryTreeEdgeLabel_leafEdgeParam r hr w
      have himg : (univ.image fun c : Fin 3 ↦ ψ c (leafEdgeParam (by omega) w)) =
          {k, k + μ, k + 2 * μ} := by
        ext x
        simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨c, rfl⟩
          fin_cases c <;> simp [ψ, hleaf, k] <;> omega
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, by simp [ψ, hleaf, k]⟩
          · exact ⟨1, by simp [ψ, hleaf, k]; omega⟩
          · exact ⟨2, by simp [ψ, hleaf, k]; omega⟩
      have h2r : 4 ≤ 2 ^ r := by
        calc 4 = 2 ^ 2 := by ring
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
      have hw := wordIndex_lt (t := 2) (by omega) w
      have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      rw [himg]
      exact (distinctSubsetSums_ap_three (x := k) (d := μ) (by omega) (by omega)).mpr (by omega)
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      refine isARVertex_of_degree_le_two (mkGluedTreeLabeling_injective.mpr hψ_inj) ?_ ?_
      · exact (forall_mkGluedTreeLabeling_iff (P := fun x ↦ 0 < x)).mpr
          fun c p ↦ (hψ_bnd c p).1
      · rw [degree_gluedTree_inr (by omega)]

private def perm4 (k : ℕ) : ℕ :=
  if k = 1 then 4
  else if k = 2 then 1
  else if k = 3 then 2
  else if k = 4 then 3
  else if k % 2 = 1 then k + 1
  else k - 1

private lemma perm4_bounds {r k : ℕ} (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ r) :
    1 ≤ perm4 k ∧ perm4 k ≤ 2 ^ r := by
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have heven : 2 ∣ 2 ^ r := by
    rw [show r = (r - 1) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  rcases heven with ⟨q, hq⟩
  dsimp only [perm4]
  split_ifs <;> omega

private lemma perm4_le_four_iff {k : ℕ} (hk : 1 ≤ k) : perm4 k ≤ 4 ↔ k ≤ 4 := by
  dsimp only [perm4]; split_ifs <;> omega

private lemma perm4_inj {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : perm4 a = perm4 b) : a = b := by
  by_cases ha4 : a ≤ 4
  · have hb4 : b ≤ 4 := (perm4_le_four_iff hb).mp (h ▸ (perm4_le_four_iff ha).mpr ha4)
    rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl <;>
      simp [perm4] at h ⊢
  · have hb4 : ¬ b ≤ 4 := fun hb' ↦
      ha4 ((perm4_le_four_iff ha).mp (h.symm ▸ (perm4_le_four_iff hb).mpr hb'))
    dsimp only [perm4] at h
    split_ifs at h <;> omega

private lemma distinctSubsetSums_ap_three_append_four {r a b : ℕ} (hr : 2 ≤ r)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2 ^ r) (hb1 : 1 ≤ b)
    (h2a : 2 * a ≠ (2 ^ (r + 1) - 2) + b) (hba : b ≠ a) (hb2a : b ≠ 2 * a) (hb3a : b ≠ 3 * a) :
    DistinctSubsetSums ({a, (2 ^ (r + 1) - 2) + a, 2 * (2 ^ (r + 1) - 2) + a,
      3 * (2 ^ (r + 1) - 2) + b} : Finset ℕ) := by
  let μ := 2 ^ (r + 1) - 2
  have h2r : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  have hμ : 2 ^ r + 2 ≤ μ := by dsimp [μ]; omega
  have h3 : DistinctSubsetSums ({a, μ + a, 2 * μ + a} : Finset ℕ) := by
    have hap := (distinctSubsetSums_ap_three (x := a) (d := μ) (by omega) (by omega)).mpr (by omega)
    have hset : ({a, μ + a, 2 * μ + a} : Finset ℕ) = {a, a + μ, a + 2 * μ} := by
      ext x; simp only [mem_insert, mem_singleton]; omega
    rwa [hset]
  have hnot : 3 * μ + b ∉ ({a, μ + a, 2 * μ + a} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]; omega
  rw [distinctSubsetSums_quadruple_iff (by omega) (by omega) h3 (by omega) hnot,
    mem_forbiddenFourthValues_iff]
  omega

private lemma perm4_ne_nonpendant {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : TreeEdgeParam r 2}
    (hp₁ : p₁.1.val = r - 1) (hp₂ : p₂.1.val < r - 1) :
    perm4 (wordIndex (treeEdgeChild p₁).2 + 1) ≠ binaryTreeEdgeLabel r hr p₂ := by
  have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  have hlo : 2 ^ r + 1 ≤ binaryTreeEdgeLabel r hr p₂ := by
    have hIcc := levelLabel_mem_Icc hr p₂.1.isLt (wordIndex_treeEdgeChild_lt (by omega) p₂)
    have hpow : 2 ^ (p₂.1.val + 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [binaryTreeEdgeLabel, binaryLevelBase] at hIcc ⊢
    omega
  have hlt1 : wordIndex (treeEdgeChild p₁).2 < 2 ^ r := by
    have h := wordIndex_treeEdgeChild_lt (by decide : 1 ≤ 2) p₁
    rwa [hp₁, show r - 1 + 1 = r by omega] at h
  have hp4 := perm4_bounds hr (k := wordIndex (treeEdgeChild p₁).2 + 1) (by omega) (by omega)
  omega

private lemma isARVertex_gluedTree_four_copy3_support {r : ℕ} (hr : 2 ≤ r)
    (ψ : Fin 4 → TreeEdgeParam r 2 → ℕ) (hψ_inj : Function.Injective (Function.uncurry ψ))
    (hψ3 : ∀ p, ψ 3 p = if p.1.val = r - 1
      then 3 * (2 ^ (r + 1) - 2) + perm4 (wordIndex (treeEdgeChild p).2 + 1)
      else 3 * (2 ^ (r + 1) - 2) + binaryTreeEdgeLabel r hr p)
    (u : Fin (r - 1) → Fin 2) :
    IsARVertex (gluedTree r 2 4) (mkGluedTreeLabeling ψ)
      (Sum.inl (3, ⟨⟨r - 1, by omega⟩, u⟩)) := by
  let μ := 2 ^ (r + 1) - 2
  let d' : Fin (r + 1) := ⟨r - 1, by omega⟩
  have hd_pos : 0 < d'.val := by dsimp [d']; omega
  have hd_lt : d'.val < r := by dsimp [d']; omega
  let x := wordIndex u
  have hparent : ψ 3 (parentEdgeParam hd_pos u) =
      3 * μ + binaryTreeEdgeLabel r hr (parentEdgeParam hd_pos u) := by
    rw [hψ3, ite_eq_right_iff]
    intro h; rw [parentEdgeParam_depth hd_pos u] at h; dsimp [d'] at h; omega
  have hchild : ∀ a : Fin 2, ψ 3 (childEdgeParam hd_lt u a) =
      3 * μ + perm4 (wordIndex (treeEdgeChild (childEdgeParam hd_lt u a)).2 + 1) := fun a ↦ by
    rw [hψ3, ite_eq_left_iff]; intro h; exact False.elim (h (childEdgeParam_depth hd_lt u a))
  have hchild_set : (univ.image fun a : Fin 2 ↦ ψ 3 (childEdgeParam hd_lt u a)) =
      {3 * μ + perm4 (2 * x + 1), 3 * μ + perm4 (2 * x + 2)} := by
    have h0 : (univ.image fun a : Fin 2 ↦ ψ 3 (childEdgeParam hd_lt u a)) =
        ({wordIndex (treeEdgeChild (childEdgeParam hd_lt u 0)).2,
          wordIndex (treeEdgeChild (childEdgeParam hd_lt u 1)).2} : Finset ℕ).image
            (fun y ↦ 3 * μ + perm4 (y + 1)) := by
      ext z
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        rcases fin_two_cases a with rfl | rfl <;>
          [exact ⟨_, Or.inl rfl, (hchild 0).symm⟩; exact ⟨_, Or.inr rfl, (hchild 1).symm⟩]
      · rintro ⟨y, rfl | rfl, rfl⟩ <;> [exact ⟨0, hchild 0⟩; exact ⟨1, hchild 1⟩]
    rw [h0, wordIndex_childEdgeParam_pair hd_lt u]; simp [x]
  have h2rm : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2rm_ge : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  rcases Nat.lt_trichotomy x 1 with hx0 | hx1 | hx2
  · have hx0' : x = 0 := by omega
    have hp0 := binaryTreeEdgeLabel_parent_zero r hr hx0'
    rw [isARVertex_iff_incidentLabelFinset (mkGluedTreeLabeling_injective.mpr hψ_inj),
      incidentLabelFinset_gluedTree_inl ψ 3 ⟨r - 1, by omega⟩ u,
      incidentLabelFinset_perfectTree_interior (ψ 3) hd_pos hd_lt u,
      hchild_set, hparent, hp0, hx0']
    rw [show perm4 (2 * 0 + 1) = 4 by decide, show perm4 (2 * 0 + 2) = 1 by decide]
    have hset : insert (3 * μ + (2 ^ r + 2 ^ (r - 1))) ({3 * μ + 4, 3 * μ + 1} : Finset ℕ) =
        {3 * μ + 1, 3 * μ + 4, 3 * μ + (2 ^ r + 2 ^ (r - 1))} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    rw [hset]
    exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by dsimp [μ]; omega)).mpr
      (by dsimp [μ]; omega)
  · have hp1 := binaryTreeEdgeLabel_parent_one r hr hx1
    rw [isARVertex_iff_incidentLabelFinset (mkGluedTreeLabeling_injective.mpr hψ_inj),
      incidentLabelFinset_gluedTree_inl ψ 3 ⟨r - 1, by omega⟩ u,
      incidentLabelFinset_perfectTree_interior (ψ 3) hd_pos hd_lt u,
      hchild_set, hparent, hp1, hx1]
    rw [show perm4 (2 * 1 + 1) = 2 by decide, show perm4 (2 * 1 + 2) = 3 by decide]
    have hset : insert (3 * μ + (2 ^ r + 2 ^ (r - 1) - 1)) ({3 * μ + 2, 3 * μ + 3} : Finset ℕ) =
        {3 * μ + 2, 3 * μ + 3, 3 * μ + (2 ^ r + 2 ^ (r - 1) - 1)} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    rw [hset]
    exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by dsimp [μ]; omega)).mpr
      (by dsimp [μ]; omega)
  · have hcopy0 := isARLabelingWithBound_binaryTreeEdgeLabel r hr
    have hinj0 := (isARLabeling_def.mp (isARLabelingWithBound_def.mp hcopy0).1).1
    have har0 := (isARLabeling_def.mp (isARLabelingWithBound_def.mp hcopy0).1).2 ⟨d', u⟩
    have hdeg0 : (perfectTree r 2).degree ⟨d', u⟩ ≤ 4 := by
      rw [degree_perfectTree_interior hd_pos hd_lt u]; omega
    have hbnd0 : ∀ z ∈ incidentLabelFinset (perfectTree r 2)
        (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)) ⟨d', u⟩, z ≤ 3 * μ := by
      intro z hz
      rw [mem_incidentLabelFinset_iff] at hz
      obtain ⟨w', hw', rfl⟩ := hz
      obtain ⟨p, hp⟩ := treeEdge_surjective r 2 ⟨s(⟨d', u⟩, w'), hw'⟩
      rw [← hp, mkPerfectTreeLabeling_treeEdge]
      have hb := (binaryTreeEdgeLabel_bounds r hr p).2
      omega
    have hmatch_set : incidentLabelFinset (gluedTree r 2 4) (mkGluedTreeLabeling ψ)
        (Sum.inl (3, ⟨⟨r - 1, by omega⟩, u⟩)) =
        (incidentLabelFinset (perfectTree r 2)
          (mkPerfectTreeLabeling (binaryTreeEdgeLabel r hr)) ⟨d', u⟩).image (3 * μ + ·) := by
      rw [incidentLabelFinset_gluedTree_inl ψ 3 ⟨r - 1, by omega⟩ u,
        incidentLabelFinset_perfectTree_interior (ψ 3) hd_pos hd_lt u,
        incidentLabelFinset_perfectTree_interior (binaryTreeEdgeLabel r hr) hd_pos hd_lt u,
        hchild_set, image_child_binaryTreeEdgeLabel hr hd_lt u, image_insert]
      have hlvl : ∀ y, levelLabel r hr d'.val y = y + 1 := fun y ↦ by
        dsimp only [levelLabel, adjustedLevelIndex, binaryLevelBase, d']
        have hsub : 2 ^ (r + 1) - 2 ^ (r - 1 + 2) = 0 := by
          rw [show r - 1 + 2 = r + 1 by omega, Nat.sub_self]
        simp [show r - 1 ≠ r - 2 by omega, hsub]
      have hpo : perm4 (2 * x + 1) = 2 * x + 2 := by dsimp only [perm4]; split_ifs <;> omega
      have hpe : perm4 (2 * x + 2) = 2 * x + 1 := by dsimp only [perm4]; split_ifs <;> omega
      rw [hlvl (2 * x), hlvl (2 * x + 1), hpo, hpe, hparent, image_insert, image_singleton]
      ext z; simp only [mem_insert, mem_singleton]; tauto
    exact isARVertex_of_shift_le_four (mkGluedTreeLabeling_injective.mpr hψ_inj) hinj0
      har0 hdeg0 hbnd0 hmatch_set

private lemma isARGraph_gluedTree_two_four_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    IsARGraph (gluedTree r 2 4) := by
  let μ := 2 ^ (r + 1) - 2
  let ψ : Fin 4 → TreeEdgeParam r 2 → ℕ := fun c p ↦
    if c.val = 3 ∧ p.1.val = r - 1 then 3 * μ + perm4 (wordIndex (treeEdgeChild p).2 + 1)
    else c.val * μ + binaryTreeEdgeLabel r hr p
  have h2r : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  have hψ_loc : ∀ c : Fin 4, ∀ p : TreeEdgeParam r 2,
      c.val * μ + 1 ≤ ψ c p ∧ ψ c p ≤ c.val * μ + μ := fun c p ↦ by
    dsimp only [ψ]
    split_ifs with hcond
    · have hlt : wordIndex (treeEdgeChild p).2 < 2 ^ r := by
        have h := wordIndex_treeEdgeChild_lt (by decide : 1 ≤ 2) p
        rwa [hcond.2, show r - 1 + 1 = r by omega] at h
      have hp4 := perm4_bounds hr (k := wordIndex (treeEdgeChild p).2 + 1) (by omega) (by omega)
      rw [hcond.1]; dsimp [μ]; omega
    · have hb := binaryTreeEdgeLabel_bounds r hr p
      omega
  have hψ_inj : Function.Injective (Function.uncurry ψ) := by
    rintro ⟨c₁, p₁⟩ ⟨c₂, p₂⟩ hp
    dsimp only [Function.uncurry] at hp
    have hc := shift_copy_eq_of_eq μ hψ_loc hp
    subst hc
    dsimp only [ψ] at hp
    split_ifs at hp with h1 h2 h2
    · have hperm : perm4 (wordIndex (treeEdgeChild p₁).2 + 1) =
          perm4 (wordIndex (treeEdgeChild p₂).2 + 1) := by omega
      have hwi := perm4_inj (by omega) (by omega) hperm
      rw [treeEdgeChild_inj_on_wordIndex (h1.2.trans h2.2.symm) (by omega)]
    · exfalso
      have hlt : p₂.1.val < r - 1 := by have := p₂.1.isLt; omega
      have hne := perm4_ne_nonpendant hr h1.2 hlt
      rw [h1.1] at hp
      exact hne (by omega)
    · exfalso
      have hlt : p₁.1.val < r - 1 := by have := p₁.1.isLt; omega
      have hne := perm4_ne_nonpendant hr h2.2 hlt
      rw [h2.1] at hp
      exact hne (by omega)
    · have : binaryTreeEdgeLabel r hr p₁ = binaryTreeEdgeLabel r hr p₂ := by omega
      rw [binaryTreeEdgeLabel_injective r hr this]
  rw [isARGraph_def, card_edgeFinset_gluedTree, card_edgeFinset_perfectTree_two]
  refine ⟨mkGluedTreeLabeling ψ, ?_⟩
  rw [isARLabelingWithBound_def, isARLabeling_def, mkGluedTreeLabeling_injective]
  refine ⟨⟨hψ_inj, fun v ↦ ?_⟩,
    (forall_mkGluedTreeLabeling_iff (P := fun x ↦ 1 ≤ x ∧ x ≤ 4 * (2 ^ (r + 1) - 2))).mpr
      fun c p ↦ ?_⟩
  · rcases v with ⟨c, ⟨d, u⟩⟩ | w
    · by_cases hcase : c.val < 3 ∨ d.val < r - 1
      · refine isARVertex_gluedTree_shift_inl hr ψ hψ_inj c d u fun p hp ↦ ?_
        dsimp only [ψ]
        rw [ite_eq_right_iff]
        rintro ⟨hc3, hpr⟩
        rcases hcase with hc_lt | hd_lt
        · omega
        · rcases hp with hpd | hpd <;> omega
      · have hc_eq : c = 3 := Fin.ext (by omega)
        have hdl : d.val < r := d.isLt
        have hdr1 : d.val = r - 1 := by omega
        have hd_eq : d = ⟨r - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hr) (by decide)⟩ :=
          Fin.ext (by simpa using hdr1)
        subst hc_eq; subst hd_eq
        refine isARVertex_gluedTree_four_copy3_support hr ψ hψ_inj (fun p ↦ ?_) u
        dsimp only [ψ, μ]; simp
    · rw [isARVertex_iff_incidentLabelFinset (mkGluedTreeLabeling_injective.mpr hψ_inj),
        incidentLabelFinset_gluedTree_inr (by omega) ψ w]
      let a := wordIndex w + 1
      let b := perm4 a
      have ha1 : 1 ≤ a := by dsimp [a]; omega
      have ha2 : a ≤ 2 ^ r := by
        have := wordIndex_lt (t := 2) (by omega) w
        dsimp [a]; omega
      have hb1 : 1 ≤ b := (perm4_bounds hr ha1 ha2).1
      have hleaf := binaryTreeEdgeLabel_leafEdgeParam r hr w
      have h3 : ψ 3 (leafEdgeParam (by omega) w) = 3 * μ + b := by
        dsimp only [ψ, b, a]
        have hcond : (3 : Fin 4).val = 3 ∧ (leafEdgeParam (t := 2) (by omega) w).1.val = r - 1 :=
          ⟨rfl, leafEdgeParam_depth (by omega) w⟩
        simp only [hcond, and_self, ↓reduceIte, wordIndex_treeEdgeChild_leaf]
      have h012 : ∀ c : Fin 4, c.val < 3 → ψ c (leafEdgeParam (by omega) w) = c.val * μ + a :=
        fun c hc ↦ by
          dsimp only [ψ, a]
          have hnc : ¬ (c.val = 3 ∧ (leafEdgeParam (t := 2) (by omega) w).1.val = r - 1) := by omega
          simp only [hnc, ↓reduceIte, hleaf]
      have himg : (univ.image fun c : Fin 4 ↦ ψ c (leafEdgeParam (by omega) w)) =
          {a, μ + a, 2 * μ + a, 3 * μ + b} := by
        ext z
        simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨c, rfl⟩
          fin_cases c <;> simp [h012, h3]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, by simpa using h012 0 (by omega)⟩
          · exact ⟨1, by simpa using h012 1 (by omega)⟩
          · exact ⟨2, by simpa using h012 2 (by omega)⟩
          · exact ⟨3, h3⟩
      rw [himg]
      have h2a_ne : 2 * a ≠ μ + b := by
        by_cases ha4 : a ≤ 4
        · rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with h | h | h | h <;>
            dsimp [b, perm4] <;> rw [h] <;> dsimp [μ] <;> omega
        · have hb5 : 5 ≤ b := by
            by_contra hlt
            exact ha4 ((perm4_le_four_iff ha1).mp (by omega))
          dsimp [μ]; omega
      have hne_a : b ≠ a ∧ b ≠ 2 * a ∧ b ≠ 3 * a := by
        by_cases ha4 : a ≤ 4
        · rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with h | h | h | h <;>
            simp [b, h, perm4]
        · dsimp [b, perm4]; split_ifs <;> omega
      exact distinctSubsetSums_ap_three_append_four hr ha1 ha2 hb1
        h2a_ne hne_a.1 hne_a.2.1 hne_a.2.2
  · have hloc := hψ_loc c p
    have hc_le : (c.val + 1) * μ ≤ 4 * μ := Nat.mul_le_mul_right μ c.isLt
    have hmul : (c.val + 1) * μ = c.val * μ + μ := by ring
    omega

/-- Every generalized glued binary tree `gluedTree r 2 n` ($GT_{r,2}^{(n)}$) with `n ≤ 4` is an
AR-graph. -/
theorem isARGraph_gluedTree_two {r n : ℕ} (hn : n ≤ 4) : IsARGraph (gluedTree r 2 n) := by
  by_cases hr0 : r = 0
  · subst hr0; exact isARGraph_of_card_edgeFinset_eq_zero _ (by simp)
  · by_cases hn0 : n = 0
    · subst hn0; exact isARGraph_of_card_edgeFinset_eq_zero _ (by simp)
    · by_cases hn1 : n = 1
      · subst hn1; exact IsARGraph.of_iso (gluedTreeOneIso r 2).symm (isARGraph_perfectTree_two r)
      · by_cases hr1 : r = 1
        · subst hr1
          rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
          · exact isARGraph_gluedTree_one_two_two
          · exact isARGraph_gluedTree_one_two_three
          · exact isARGraph_gluedTree_one_two_four
        · have hr2 : 2 ≤ r := by omega
          by_cases hn3 : n ≤ 3
          · exact isARGraph_gluedTree_two_le_three hr2 (by omega) hn3
          · have hn4 : n = 4 := by omega
            subst hn4
            exact isARGraph_gluedTree_two_four_of_two_le hr2

end Papers.arxiv_2502_11760
