module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, Gjergji Zaimi, "Extremal diameters of 3-coloring graphs of trees", arXiv:2512.03789,
   https://arxiv.org/abs/2512.03789. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.Recoloring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for 3-Coloring Graphs and Balanced Labelings

This module sets up the 3-coloring reconfiguration graph $\mathcal{C}_3(G)$ (as the canonical
`SimpleGraph.recoloringGraph G (ZMod 3)`), integer labelings of a simple graph,
$(f, g)$-compatible labelings $D(f, g)$, the $L_1$-norm $\|h\|_1$, and balanced labelings from
`arXiv:2512.03789`, reusing `SimpleGraph.doubleStar` and `SimpleGraph.IsLeaf` from
`PaperLib.Combinatorics.Caterpillar.Basic`.

## Main declarations

- `Papers.arxiv_2512_03789.threeColoringGraph`: transparent abbreviation for the canonical
  recoloring graph `G.recoloringGraph (ZMod 3)`.
- `Papers.arxiv_2512_03789.IsLabeling`: integer vertex labelings $h \colon V \to \mathbb{Z}$
  satisfying $|h(u) - h(v)| \le 1$ on every edge $uv \in E(G)$.
- `Papers.arxiv_2512_03789.IsCompatible`: $(f, g)$-compatible labelings $D(f, g)$.
- `Papers.arxiv_2512_03789.l1Norm`: the $L_1$-norm $\|h\|_1 = \sum_{v \in V} |h(v)|$.
- `Papers.arxiv_2512_03789.IsBalanced`: balanced labelings minimizing $\|h + 3m\|_1$ over
  $m \in \mathbb{Z}$, together with the convexity characterization.

## Source correspondence

- Section 1 (`3-coloring-diameter-v2.tex`, lines 73--157): $\mathcal{C}_3(G)$ and $S(a, b)$
  (`SimpleGraph.doubleStar`).
- Section 2 (`sec:balanced-labelings`, lines 159--215): labelings, $D(f, g)$, balanced labelings,
  and equation `eq:convex-balanced`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_03789

open SimpleGraph Finset

section ColoringGraph

variable {V W : Type*}

/-- The 3-coloring graph $\mathcal{C}_3(G)$ whose vertices are proper
$(\mathbb{Z}/3\mathbb{Z})$-colorings of `G` and whose edges join colorings differing at
exactly one vertex, realized as the canonical `SimpleGraph.recoloringGraph G (ZMod 3)`. -/
abbrev threeColoringGraph (G : SimpleGraph V) : SimpleGraph (G.Coloring (ZMod 3)) :=
  G.recoloringGraph (ZMod 3)

lemma threeColoringGraph_adj {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)} :
    (threeColoringGraph G).Adj f g ↔ ∃ v : V, f v ≠ g v ∧ ∀ w : V, w ≠ v → f w = g w := by
  rw [threeColoringGraph, SimpleGraph.recoloringGraph_adj]
  constructor
  · rintro ⟨hne, v, hrest⟩
    refine ⟨v, fun hfv ↦ hne ?_, hrest⟩
    ext w
    by_cases hw : w = v
    · exact hw ▸ hfv
    · exact hrest w hw
  · rintro ⟨v, hv, hrest⟩
    exact ⟨fun h ↦ hv (congrArg (fun c ↦ c v) h), v, hrest⟩

/-- Two elements of `ZMod 3` are distinct if and only if they differ by `+1` or `-1`. -/
lemma zmod_three_ne_iff_add_or_sub_one (a b : ZMod 3) :
    a ≠ b ↔ b = a + 1 ∨ b = a - 1 := by
  revert a b
  decide

/-- Adjacency in $\mathcal{C}_3(G)$ is equivalent to a single-vertex `(+1)`-toggle or
`(-1)`-toggle. -/
lemma threeColoringGraph_adj_iff_toggle {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)} :
    (threeColoringGraph G).Adj f g ↔
      ∃ v : V, (g v = f v + 1 ∨ g v = f v - 1) ∧ ∀ w : V, w ≠ v → g w = f w := by
  simp only [threeColoringGraph_adj, zmod_three_ne_iff_add_or_sub_one]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ eq_comm

/-- A graph isomorphism $G \simeq_g H$ induces an isomorphism
$\mathcal{C}_3(G) \simeq_g \mathcal{C}_3(H)$. -/
def threeColoringGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    threeColoringGraph G ≃g threeColoringGraph H :=
  SimpleGraph.recoloringGraphIso e (Equiv.refl (ZMod 3))

@[simp]
lemma threeColoringGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.Coloring (ZMod 3)) :
    threeColoringGraphIso e c = SimpleGraph.recoloringGraphIso e (Equiv.refl (ZMod 3)) c :=
  rfl

private lemma ediam_congr_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam := by
  have h1 : G.ediam ≤ H.ediam := ediam_le_of_edist_le fun u v ↦ by
    rw [← e.edist_eq]
    exact edist_le_ediam
  have h2 : H.ediam ≤ G.ediam := ediam_le_of_edist_le fun u v ↦ by
    rw [← e.symm.edist_eq]
    exact edist_le_ediam
  exact le_antisymm h1 h2

private lemma diam_congr_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  rw [diam, diam, ediam_congr_of_iso e]

/-- Isomorphic graphs have equal 3-coloring diameter. -/
lemma diam_threeColoringGraph_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (threeColoringGraph G).diam = (threeColoringGraph H).diam :=
  diam_congr_of_iso (threeColoringGraphIso e)

/-- The 3-coloring diameter with palette `Fin 3` equals the 3-coloring diameter with palette
`ZMod 3`. -/
lemma diam_recoloringGraph_fin_three_eq (G : SimpleGraph V) :
    (G.recoloringGraph (Fin 3)).diam = (threeColoringGraph G).diam :=
  diam_congr_of_iso (SimpleGraph.recoloringGraphIso Iso.refl (Equiv.refl (Fin 3)))

/-- Every tree admits a proper $(\mathbb{Z}/3\mathbb{Z})$-coloring. -/
lemma nonempty_threeColoring_of_isTree {T : SimpleGraph V} (hT : T.IsTree) :
    Nonempty (T.Coloring (ZMod 3)) := by
  refine ⟨⟨fun v ↦ ((hT.coloringTwo v).val : ZMod 3), fun {u v} huv ↦ ?_⟩⟩
  have hne : hT.coloringTwo u ≠ hT.coloringTwo v := hT.coloringTwo.valid huv
  generalize hT.coloringTwo u = a at hne ⊢
  generalize hT.coloringTwo v = b at hne ⊢
  fin_cases a <;> fin_cases b <;> simp_all

end ColoringGraph

section Labelings

variable {V W : Type*}

/-- A labeling of a simple graph `G` is a map $h \colon V \to \mathbb{Z}$ satisfying
$|h(u) - h(v)| \le 1$ for every edge $uv \in E(G)$. -/
def IsLabeling (G : SimpleGraph V) (h : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → |h u - h v| ≤ 1

lemma isLabeling_def {G : SimpleGraph V} {h : V → ℤ} :
    IsLabeling G h ↔ ∀ ⦃u v : V⦄, G.Adj u v → |h u - h v| ≤ 1 :=
  Iff.rfl

/-- Negating a labeling yields a labeling. -/
lemma IsLabeling.neg {G : SimpleGraph V} {h : V → ℤ} (hh : IsLabeling G h) :
    IsLabeling G (-h) := by
  intro u v huv
  have h1 : |-h u - -h v| = |h u - h v| := by
    rw [← abs_neg]
    congr 1
    ring
  simp only [Pi.neg_apply]
  rw [h1]
  exact hh huv

/-- Shifting a labeling by a constant yields a labeling. -/
lemma IsLabeling.add_const {G : SimpleGraph V} {h : V → ℤ} (hh : IsLabeling G h) (c : ℤ) :
    IsLabeling G (fun v ↦ h v + c) := by
  intro u v huv
  simpa using hh huv

/-- Subtracting a constant from a labeling yields a labeling. -/
lemma IsLabeling.sub_const {G : SimpleGraph V} {h : V → ℤ} (hh : IsLabeling G h) (c : ℤ) :
    IsLabeling G (fun v ↦ h v - c) := by
  intro u v huv
  simpa using hh huv

/-- Pulling back a labeling along a graph homomorphism yields a labeling. -/
lemma IsLabeling.comp_hom {G : SimpleGraph V} {G' : SimpleGraph W} {h : W → ℤ}
    (hh : IsLabeling G' h) (φ : G →g G') : IsLabeling G (h ∘ φ) :=
  fun _ _ huv ↦ hh (φ.map_rel huv)

/-- Restricting a labeling to an induced subgraph yields a labeling. -/
lemma IsLabeling.induce {G : SimpleGraph V} {h : V → ℤ} (hh : IsLabeling G h) (s : Set V) :
    IsLabeling (G.induce s) (h ∘ Subtype.val) :=
  fun _ _ huv ↦ hh huv

/-- A labeling $h \colon V \to \mathbb{Z}$ is $(f, g)$-compatible (written $h \in D(f, g)$) if
$h(v) \equiv g(v) - f(v) \pmod{3}$ for every vertex $v \in V$. -/
def IsCompatible {G : SimpleGraph V} (f g : G.Coloring (ZMod 3)) (h : V → ℤ) : Prop :=
  IsLabeling G h ∧ ∀ v : V, (h v : ZMod 3) = g v - f v

@[simp, grind =]
lemma isCompatible_iff {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)} {h : V → ℤ} :
    IsCompatible f g h ↔ IsLabeling G h ∧ ∀ v : V, (h v : ZMod 3) = g v - f v :=
  Iff.rfl

lemma IsCompatible.isLabeling {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)} {h : V → ℤ}
    (hh : IsCompatible f g h) : IsLabeling G h :=
  hh.1

lemma IsCompatible.neg {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)} {h : V → ℤ}
    (hh : IsCompatible f g h) : IsCompatible g f (-h) := by
  refine ⟨hh.1.neg, fun v ↦ ?_⟩
  simp [hh.2 v]

/-- The $L_1$-norm $\|h\|_1 = \sum_{v \in V} |h(v)|$ of an integer vertex labeling. -/
def l1Norm [Fintype V] (h : V → ℤ) : ℕ :=
  ∑ v : V, (h v).natAbs

lemma l1Norm_def [Fintype V] (h : V → ℤ) :
    l1Norm h = ∑ v : V, (h v).natAbs :=
  rfl

lemma natCast_l1Norm [Fintype V] (h : V → ℤ) :
    (l1Norm h : ℤ) = ∑ v : V, |h v| := by
  simp [l1Norm]

@[simp]
lemma l1Norm_neg [Fintype V] (h : V → ℤ) :
    l1Norm (-h) = l1Norm h := by
  simp [l1Norm]

@[simp]
lemma l1Norm_zero [Fintype V] :
    l1Norm (0 : V → ℤ) = 0 := by
  simp [l1Norm]

lemma l1Norm_congr_equiv [Fintype V] [Fintype W] (e : W ≃ V) (h : V → ℤ) :
    l1Norm (h ∘ e) = l1Norm h := by
  simp only [l1Norm, Function.comp_apply]
  exact Equiv.sum_comp e (fun v ↦ (h v).natAbs)

/-- A labeling $h \colon V \to \mathbb{Z}$ is balanced if $\|h\|_1 \le \|h + 3m\|_1$ for every
$m \in \mathbb{Z}$. -/
def IsBalanced [Fintype V] (G : SimpleGraph V) (h : V → ℤ) : Prop :=
  IsLabeling G h ∧ ∀ m : ℤ, l1Norm h ≤ l1Norm (fun v ↦ h v + 3 * m)

lemma isBalanced_iff [Fintype V] {G : SimpleGraph V} {h : V → ℤ} :
    IsBalanced G h ↔ IsLabeling G h ∧ ∀ m : ℤ, l1Norm h ≤ l1Norm (fun v ↦ h v + 3 * m) :=
  Iff.rfl

lemma IsBalanced.isLabeling [Fintype V] {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsBalanced G h) : IsLabeling G h :=
  hh.1

lemma IsBalanced.neg [Fintype V] {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsBalanced G h) : IsBalanced G (-h) := by
  refine ⟨hh.1.neg, fun m ↦ ?_⟩
  have h1 : l1Norm (fun v ↦ (-h) v + 3 * m) = l1Norm (fun v ↦ h v + 3 * (-m)) := by
    simp only [l1Norm, Pi.neg_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have : -h v + 3 * m = -(h v + 3 * (-m)) := by ring
    rw [this, Int.natAbs_neg]
  rw [l1Norm_neg, h1]
  exact hh.2 (-m)

private lemma abs_add_step_mono (c m : ℤ) :
    |c + 3 * (m + 1)| - |c + 3 * m| ≥ |c + 3 * m| - |c + 3 * (m - 1)| := by
  rcases le_total 0 (c + 3 * (m - 1)) with h1 | h1 <;>
    rcases le_total 0 (c + 3 * m) with h2 | h2 <;>
    rcases le_total 0 (c + 3 * (m + 1)) with h3 | h3
  · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]; linarith
  · linarith
  · linarith
  · linarith
  · rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonneg h3]; linarith
  · linarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonneg h3]; linarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos h3]; linarith

private lemma shiftThree_step_mono [Fintype V] (h : V → ℤ) (m : ℤ) :
    (l1Norm (fun v ↦ h v + 3 * m) : ℤ) - (l1Norm (fun v ↦ h v + 3 * (m - 1)) : ℤ) ≤
      (l1Norm (fun v ↦ h v + 3 * (m + 1)) : ℤ) - (l1Norm (fun v ↦ h v + 3 * m) : ℤ) := by
  simp only [natCast_l1Norm, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun v _ ↦ abs_add_step_mono (h v) m

private lemma shiftThree_nonneg_mono [Fintype V] (h : V → ℤ)
    (hadd : l1Norm h ≤ l1Norm (fun v ↦ h v + 3)) (k : ℕ) :
    (l1Norm (fun v ↦ h v + 3 * (k : ℤ)) : ℤ) ≤
      (l1Norm (fun v ↦ h v + 3 * ((k + 1 : ℕ) : ℤ)) : ℤ) := by
  induction k with
  | zero =>
    have h0 : (l1Norm h : ℤ) ≤ (l1Norm (fun v ↦ h v + 3) : ℤ) := Int.ofNat_le.mpr hadd
    simpa using h0
  | succ k ih =>
    have hs := shiftThree_step_mono h ((k + 1 : ℕ) : ℤ)
    have hpred : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    have hsucc : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hpred, hsucc] at hs
    linarith

private lemma shiftThree_nonpos_mono [Fintype V] (h : V → ℤ)
    (hsub : l1Norm h ≤ l1Norm (fun v ↦ h v - 3)) (k : ℕ) :
    (l1Norm (fun v ↦ h v + 3 * -(k : ℤ)) : ℤ) ≤
      (l1Norm (fun v ↦ h v + 3 * -((k + 1 : ℕ) : ℤ)) : ℤ) := by
  induction k with
  | zero =>
    have h0 : (l1Norm h : ℤ) ≤ (l1Norm (fun v ↦ h v - 3) : ℤ) := Int.ofNat_le.mpr hsub
    simpa [sub_eq_add_neg] using h0
  | succ k ih =>
    have hs := shiftThree_step_mono h (-((k + 1 : ℕ) : ℤ))
    have hpred : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
    have hsucc : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
    rw [hpred, hsucc] at hs
    linarith

/-- Convexity characterization of balanced labelings (`eq:convex-balanced`): a labeling `h` is
balanced if and only if $\|h\|_1 \le \min(\|h - 3\|_1, \|h + 3\|_1)$. -/
theorem isBalanced_iff_le_sub_three_and_add_three [Fintype V] {G : SimpleGraph V} {h : V → ℤ} :
    IsBalanced G h ↔
      IsLabeling G h ∧ l1Norm h ≤ l1Norm (fun v ↦ h v - 3) ∧
        l1Norm h ≤ l1Norm (fun v ↦ h v + 3) := by
  refine ⟨fun ⟨hl, hb⟩ ↦ ⟨hl, ?_, ?_⟩, fun ⟨hl, hsub, hadd⟩ ↦ ⟨hl, fun m ↦ ?_⟩⟩
  · simpa [sub_eq_add_neg] using hb (-1)
  · simpa using hb 1
  · obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · induction k with
      | zero => simp
      | succ k ih =>
        have hih : (l1Norm h : ℤ) ≤ (l1Norm (fun v ↦ h v + 3 * (k : ℤ)) : ℤ) :=
          Int.ofNat_le.mpr ih
        exact Int.ofNat_le.mp (hih.trans (shiftThree_nonneg_mono h hadd k))
    · induction k with
      | zero => simp
      | succ k ih =>
        have hih : (l1Norm h : ℤ) ≤ (l1Norm (fun v ↦ h v + 3 * -(k : ℤ)) : ℤ) :=
          Int.ofNat_le.mpr ih
        exact Int.ofNat_le.mp (hih.trans (shiftThree_nonpos_mono h hsub k))

end Labelings

end Papers.arxiv_2512_03789
