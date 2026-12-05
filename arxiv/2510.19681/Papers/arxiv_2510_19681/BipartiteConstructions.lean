module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Extremal Constructions and First Zagreb Index Decompositions

Bipartite extremal graphs $B(r, s, m)$, $B_1(r, s, m, \ell, k)$, and $B_2(r, s, m, \ell, k)$ on
`Fin r ⊕ Fin s`, partwise maximum degrees $\Delta_{G,\mathrm{left}}$ and
$\Delta_{G,\mathrm{right}}$, and exact edge-count and first Zagreb index decomposition formulas,
formalized under standard Lean axioms.

## Main declarations

* **Partwise maximum degrees**: `maxDegreeLeft`, `maxDegreeRight`, `degree_le_maxDegreeLeft`,
  `degree_le_maxDegreeRight`, `exists_mem_degree_eq_maxDegreeLeft`,
  `exists_mem_degree_eq_maxDegreeRight`.
* **Bipartite quasi-star $B(r, s, m)$**: `bipartiteQuasiStar`, `degree_bipartiteQuasiStar_inl`,
  `degree_bipartiteQuasiStar_inr`, `card_edgeFinset_bipartiteQuasiStar`,
  `firstZagrebIndex_bipartiteQuasiStar`.
* **Constrained bipartite extremal graphs $B_1$ and $B_2$**: `bipartiteExtremalB1`,
  `bipartiteExtremalB2`, `card_edgeFinset_bipartiteExtremalB1`,
  `card_edgeFinset_bipartiteExtremalB2`, `firstZagrebIndex_bipartiteExtremalB1`,
  `firstZagrebIndex_bipartiteExtremalB2`, `degree_bipartiteExtremalB1_inl_of_lt`,
  `degree_bipartiteExtremalB1_inl_le`, `degree_bipartiteExtremalB2_inl_of_lt`,
  `degree_bipartiteExtremalB2_inl_le`.

## Source correspondence

Corresponds to Sections 1.2 and 2 (`Star_main_revision.tex`,
lines 273--312, 361--369, and 404--415): `\label{Sec:note-bipartite}` and
`\label{FACT:Z_1(B_1)-and-Z_1(B_2)}` (`arXiv:2510.19681`).

## Formalization Notes

None in the definitions and preliminary identities formalized in this module.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-- Maximum vertex degree $\Delta_{G,\mathrm{left}} = \max\{d_G(v) : v \in U\}$ (`0` on `∅`). -/
def maxDegreeLeft {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U _W : Finset V) : ℕ := U.sup fun v ↦ G.degree v

/-- Maximum vertex degree $\Delta_{G,\mathrm{right}} = \max\{d_G(v) : v \in W\}$ (`0` on `∅`). -/
def maxDegreeRight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_U W : Finset V) : ℕ := W.sup fun v ↦ G.degree v

/-- Definitional unfolding of `maxDegreeLeft`. -/
theorem maxDegreeLeft_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) : maxDegreeLeft G U W = U.sup fun v ↦ G.degree v := by rfl

/-- Definitional unfolding of `maxDegreeRight`. -/
theorem maxDegreeRight_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) : maxDegreeRight G U W = W.sup fun v ↦ G.degree v := by rfl

@[simp, grind =]
theorem maxDegreeLeft_empty {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) : maxDegreeLeft G ∅ W = 0 := by unfold maxDegreeLeft; simp

@[simp, grind =]
theorem maxDegreeRight_empty {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : maxDegreeRight G U ∅ = 0 := by unfold maxDegreeRight; simp

@[simp]
theorem maxDegreeLeft_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {d : ℕ} : maxDegreeLeft G U W ≤ d ↔ ∀ u ∈ U, G.degree u ≤ d :=
  Finset.sup_le_iff

@[simp]
theorem maxDegreeRight_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {d : ℕ} : maxDegreeRight G U W ≤ d ↔ ∀ w ∈ W, G.degree w ≤ d :=
  Finset.sup_le_iff

/-- Every vertex in `U` has degree at most `maxDegreeLeft G U W`. -/
theorem degree_le_maxDegreeLeft {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {u : V} (hu : u ∈ U) : G.degree u ≤ maxDegreeLeft G U W :=
  maxDegreeLeft_le_iff.mp le_rfl u hu

/-- Every vertex in `W` has degree at most `maxDegreeRight G U W`. -/
theorem degree_le_maxDegreeRight {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {w : V} (hw : w ∈ W) : G.degree w ≤ maxDegreeRight G U W :=
  maxDegreeRight_le_iff.mp le_rfl w hw

/-- Attainment of `maxDegreeLeft` on a nonempty left part `U`. -/
theorem exists_mem_degree_eq_maxDegreeLeft {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U W : Finset V} (hU : U.Nonempty) :
    ∃ u ∈ U, G.degree u = maxDegreeLeft G U W := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup U hU fun v ↦ G.degree v
  exact ⟨u, hu, hmax.symm⟩

/-- Attainment of `maxDegreeRight` on a nonempty right part `W`. -/
theorem exists_mem_degree_eq_maxDegreeRight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U W : Finset V} (hW : W.Nonempty) :
    ∃ w ∈ W, G.degree w = maxDegreeRight G U W := by
  obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup W hW fun v ↦ G.degree v
  exact ⟨w, hw, hmax.symm⟩

private lemma card_fin_lt {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ u.1 < a) = a := by
  have heq : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) = Finset.univ.map (Fin.castLEEmb ha) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun h ↦ ⟨⟨u.1, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_fin_Ico {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) = b - a := by
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ u.1 < a)
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) := by
    rw [Finset.disjoint_filter]; intro _ _ _ _; omega
  have hunion : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) ∪
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) =
        (Finset.univ.filter fun u : Fin n ↦ u.1 < b) := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_fin_lt (hab.trans hb), card_fin_lt hb] at hc; omega

private lemma isBipartiteWith_of_no_same_side {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (hl : ∀ a₁ a₂ : α, ¬ G.Adj (.inl a₁) (.inl a₂))
    (hr : ∀ b₁ b₂ : β, ¬ G.Adj (.inr b₁) (.inr b₂)) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
  mem_of_adj u v huv := by
    cases u with
    | inl a => cases v with
      | inl a' => exact absurd huv (hl a a')
      | inr b => exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    | inr b => cases v with
      | inl a => exact Or.inr ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
      | inr b' => exact absurd huv (hr b b')

private lemma degree_sum_inl_of_bipartite {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hl : ∀ a₁ a₂ : α, ¬ G.Adj (.inl a₁) (.inl a₂)) (a : α) :
    G.degree (.inl a) = #(Finset.univ.filter fun b : β ↦ G.Adj (.inl a) (.inr b)) := by
  rw [← G.card_neighborFinset_eq_degree]
  have heq : G.neighborFinset (.inl a) =
      (Finset.univ.filter fun b : β ↦ G.Adj (.inl a) (.inr b)).map Function.Embedding.inr := by
    ext v; cases v <;> simp [hl a _]
  rw [heq, Finset.card_map]

private lemma degree_sum_inr_of_bipartite {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hr : ∀ b₁ b₂ : β, ¬ G.Adj (.inr b₁) (.inr b₂)) (b : β) :
    G.degree (.inr b) = #(Finset.univ.filter fun a : α ↦ G.Adj (.inl a) (.inr b)) := by
  rw [← G.card_neighborFinset_eq_degree]
  have heq : G.neighborFinset (.inr b) =
      (Finset.univ.filter fun a : α ↦ G.Adj (.inl a) (.inr b)).map Function.Embedding.inl := by
    ext v; cases v <;> simp [G.adj_comm, hr b _]
  rw [heq, Finset.card_map]

private lemma sum_left_degrees_eq_card_edgeFinset {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    ∑ a : α, G.degree (.inl a) = #G.edgeFinset := by
  have h := G.isBipartiteWith_sum_degrees_eq_card_edges
    (s := Finset.univ.map Function.Embedding.inl) (t := Finset.univ.map Function.Embedding.inr)
    (by simpa using hbip)
  rwa [Finset.sum_map] at h

private lemma sum_right_degrees_eq_card_edgeFinset {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    ∑ b : β, G.degree (.inr b) = #G.edgeFinset := by
  have h := G.isBipartiteWith_sum_degrees_eq_card_edges'
    (s := Finset.univ.map Function.Embedding.inl) (t := Finset.univ.map Function.Embedding.inr)
    (by simpa using hbip)
  rwa [Finset.sum_map] at h

/-- The bipartite quasi-star $B(r, s, m)$ on `Fin r ⊕ Fin s`: writing `p = m / r` and `q = m % r`,
`inl i` and `inr j` are adjacent iff `j.1 < p ∨ (j.1 = p ∧ i.1 < q)`. -/
def bipartiteQuasiStar (r s m : ℕ) : SimpleGraph (Fin r ⊕ Fin s) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | .inl i, .inr j => j.1 < m / r ∨ (j.1 = m / r ∧ i.1 < m % r)
    | _, _ => False

/-- Definitional unfolding of `bipartiteQuasiStar`. -/
theorem bipartiteQuasiStar_def (r s m : ℕ) :
    bipartiteQuasiStar r s m =
      SimpleGraph.fromRel fun u v ↦
        match u, v with
        | .inl i, .inr j => j.1 < m / r ∨ (j.1 = m / r ∧ i.1 < m % r)
        | _, _ => False := by rfl



@[simp]
theorem bipartiteQuasiStar_zero_left (s m : ℕ) : bipartiteQuasiStar 0 s m = ⊥ := by
  ext u v; cases u with
  | inl i => exact Fin.elim0 i
  | inr _ => cases v with
    | inl i => exact Fin.elim0 i
    | inr _ => unfold bipartiteQuasiStar; simp

@[simp, grind =]
theorem bipartiteQuasiStar_adj_inl_inr {r s m : ℕ} {i : Fin r} {j : Fin s} :
    (bipartiteQuasiStar r s m).Adj (.inl i) (.inr j) ↔
      j.1 < m / r ∨ (j.1 = m / r ∧ i.1 < m % r) := by unfold bipartiteQuasiStar; simp

@[simp, grind =]
theorem bipartiteQuasiStar_adj_inr_inl {r s m : ℕ} {i : Fin r} {j : Fin s} :
    (bipartiteQuasiStar r s m).Adj (.inr j) (.inl i) ↔
      j.1 < m / r ∨ (j.1 = m / r ∧ i.1 < m % r) := by unfold bipartiteQuasiStar; simp

@[simp]
theorem not_bipartiteQuasiStar_adj_inl_inl {r s m : ℕ} {i₁ i₂ : Fin r} :
    ¬ (bipartiteQuasiStar r s m).Adj (.inl i₁) (.inl i₂) := by unfold bipartiteQuasiStar; simp

@[simp]
theorem not_bipartiteQuasiStar_adj_inr_inr {r s m : ℕ} {j₁ j₂ : Fin s} :
    ¬ (bipartiteQuasiStar r s m).Adj (.inr j₁) (.inr j₂) := by unfold bipartiteQuasiStar; simp

instance instDecidableRelBipartiteQuasiStarAdj (r s m : ℕ) :
    DecidableRel (bipartiteQuasiStar r s m).Adj
  | .inl _, .inl _ => isFalse not_bipartiteQuasiStar_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff _ bipartiteQuasiStar_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ bipartiteQuasiStar_adj_inr_inl.symm
  | .inr _, .inr _ => isFalse not_bipartiteQuasiStar_adj_inr_inr

/-- `bipartiteQuasiStar r s m` is bipartite with parts `range Sum.inl` and `range Sum.inr`. -/
theorem isBipartiteWith_bipartiteQuasiStar (r s m : ℕ) :
    (bipartiteQuasiStar r s m).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_no_same_side (fun _ _ ↦ not_bipartiteQuasiStar_adj_inl_inl)
    (fun _ _ ↦ not_bipartiteQuasiStar_adj_inr_inr)

/-- `bipartiteQuasiStar r s m` is bipartite. -/
theorem isBipartite_bipartiteQuasiStar (r s m : ℕ) : (bipartiteQuasiStar r s m).IsBipartite :=
  (isBipartiteWith_bipartiteQuasiStar r s m).isBipartite

/-- Left-part vertex degree in `bipartiteQuasiStar r s m` when `m ≤ r * s`. -/
theorem degree_bipartiteQuasiStar_inl {r s m : ℕ} (hm : m ≤ r * s) (i : Fin r) :
    (bipartiteQuasiStar r s m).degree (.inl i) =
      if i.1 < m % r then m / r + 1 else m / r := by
  have hr : 0 < r := Nat.zero_le _ |>.trans_lt i.isLt
  rw [degree_sum_inl_of_bipartite (fun _ _ ↦ not_bipartiteQuasiStar_adj_inl_inl)]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simp [Nat.mul_div_right s hr, Nat.mul_mod_right r s]
  · have hp : m / r < s := Nat.div_lt_of_lt_mul (by linarith)
    by_cases hi : i.1 < m % r
    · rw [ite_eq_left hi, show (Finset.univ.filter fun j : Fin s ↦
          (bipartiteQuasiStar r s m).Adj (.inl i) (.inr j)) =
            Finset.univ.filter fun j : Fin s ↦ j.1 < m / r + 1 by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            bipartiteQuasiStar_adj_inl_inr, hi, and_true]; omega,
        card_fin_lt hp]
    · rw [ite_eq_right hi, show (Finset.univ.filter fun j : Fin s ↦
          (bipartiteQuasiStar r s m).Adj (.inl i) (.inr j)) =
            Finset.univ.filter fun j : Fin s ↦ j.1 < m / r by ext j; simp [hi],
        card_fin_lt hp.le]

/-- Right-part vertex degree in `bipartiteQuasiStar r s m` when `0 < r`. -/
theorem degree_bipartiteQuasiStar_inr {r s m : ℕ} (hr : 0 < r) (j : Fin s) :
    (bipartiteQuasiStar r s m).degree (.inr j) =
      if j.1 < m / r then r else if j.1 = m / r then m % r else 0 := by
  rw [degree_sum_inr_of_bipartite (fun _ _ ↦ not_bipartiteQuasiStar_adj_inr_inr)]
  by_cases hj : j.1 < m / r
  · rw [ite_eq_left hj, show (Finset.univ.filter fun i : Fin r ↦
        (bipartiteQuasiStar r s m).Adj (.inl i) (.inr j)) = Finset.univ by ext i; simp [hj],
      Finset.card_fin]
  · rw [ite_eq_right hj]
    by_cases hjeq : j.1 = m / r
    · rw [ite_eq_left hjeq, show (Finset.univ.filter fun i : Fin r ↦
          (bipartiteQuasiStar r s m).Adj (.inl i) (.inr j)) =
            Finset.univ.filter fun i : Fin r ↦ i.1 < m % r by ext i; simp [hjeq],
        card_fin_lt (Nat.mod_lt m hr).le]
    · rw [ite_eq_right hjeq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi; simp [hj, hjeq] at hi

/-- For `m ≤ r * s`, `bipartiteQuasiStar r s m` has `m` edges. -/
theorem card_edgeFinset_bipartiteQuasiStar {r s m : ℕ} (hm : m ≤ r * s) :
    #(bipartiteQuasiStar r s m).edgeFinset = m := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : m = 0 := by simpa using hm
    simp
  · rw [← sum_left_degrees_eq_card_edgeFinset (isBipartiteWith_bipartiteQuasiStar r s m)]
    simp_rw [degree_bipartiteQuasiStar_inl hm, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
    have hge : #(Finset.univ.filter fun i : Fin r ↦ ¬ i.1 < m % r) = r - m % r := by
      simpa using card_fin_Ico (Nat.mod_lt m hr).le le_rfl
    rw [card_fin_lt (Nat.mod_lt m hr).le, hge]
    have hdiv : r * (m / r) + m % r = m := Nat.div_add_mod m r
    have hmod : m % r ≤ r := (Nat.mod_lt m hr).le
    zify [hmod] at hdiv ⊢; linarith

/-- Exact first Zagreb index of `bipartiteQuasiStar r s m` for `m ≤ r * s`:
$Z_1(B(r, s, m)) = p r^2 + q^2 + q(p + 1)^2 + (r - q)p^2$. -/
theorem firstZagrebIndex_bipartiteQuasiStar {r s m : ℕ} (hm : m ≤ r * s) :
    (bipartiteQuasiStar r s m).firstZagrebIndex =
      (((m / r) * r ^ 2 + (m % r) ^ 2 + (m % r) * (m / r + 1) ^ 2 +
        (r - m % r) * (m / r) ^ 2 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : m = 0 := by simpa using hm
    simp
  · rw [(bipartiteQuasiStar r s m).firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type]
    have hleft : ∑ i : Fin r, (bipartiteQuasiStar r s m).degree (.inl i) ^ 2 =
        (m % r) * (m / r + 1) ^ 2 + (r - m % r) * (m / r) ^ 2 := by
      simp_rw [degree_bipartiteQuasiStar_inl hm,
        show ∀ i : Fin r, (if i.1 < m % r then m / r + 1 else m / r) ^ 2 =
          if i.1 < m % r then (m / r + 1) ^ 2 else (m / r) ^ 2 from fun _ ↦ by split_ifs <;> rfl,
        Finset.sum_ite, Finset.sum_const, smul_eq_mul]
      have hge : #(Finset.univ.filter fun i : Fin r ↦ ¬ i.1 < m % r) = r - m % r := by
        simpa using card_fin_Ico (Nat.mod_lt m hr).le le_rfl
      rw [card_fin_lt (Nat.mod_lt m hr).le, hge]
    have hright : ∑ j : Fin s, (bipartiteQuasiStar r s m).degree (.inr j) ^ 2 =
        (m / r) * r ^ 2 + (m % r) ^ 2 := by
      simp_rw [degree_bipartiteQuasiStar_inr hr]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [Nat.mul_div_right s hr, Nat.mul_mod_right r s,
          Finset.sum_congr rfl (g := fun _ ↦ r ^ 2) fun j _ ↦ by rw [ite_eq_left j.isLt]]
        simp
      · have hp : m / r < s := Nat.div_lt_of_lt_mul (by linarith)
        let T₁ : Finset (Fin s) := Finset.univ.filter fun j ↦ j.1 < m / r
        let T₂ : Finset (Fin s) := {⟨m / r, hp⟩}
        let T₃ : Finset (Fin s) := Finset.univ.filter fun j ↦ m / r < j.1
        have h12 : Disjoint T₁ T₂ := by
          simp only [T₁, T₂, Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega
        have h123 : Disjoint (T₁ ∪ T₂) T₃ := by
          rw [Finset.disjoint_left]; intro j hj h3
          simp only [T₁, T₂, T₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff] at hj h3; omega
        have huniv : (T₁ ∪ T₂) ∪ T₃ = Finset.univ := by
          ext j; simp only [T₁, T₂, T₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton, Fin.ext_iff, iff_true]; omega
        rw [← huniv, Finset.sum_union h123, Finset.sum_union h12]
        have hT₁ : ∑ j ∈ T₁, (if j.1 < m / r then r else if j.1 = m / r then m % r else 0) ^ 2 =
            (m / r) * r ^ 2 := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ r ^ 2) fun j hj ↦ by
            rw [ite_eq_left (Finset.mem_filter.mp hj).2]]
          simp [T₁, card_fin_lt hp.le]
        have hT₃ : ∑ j ∈ T₃,
            (if j.1 < m / r then r else if j.1 = m / r then m % r else 0) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
        rw [hT₁, show ∑ j ∈ T₂,
            (if j.1 < m / r then r else if j.1 = m / r then m % r else 0) ^ 2 = (m % r) ^ 2 by
          simp [T₂], hT₃, add_zero]
    have hL : ∑ i : Fin r, ((bipartiteQuasiStar r s m).degree (.inl i) : ℝ) ^ 2 =
        ((m % r) * (m / r + 1) ^ 2 + (r - m % r) * (m / r) ^ 2 : ℕ) := mod_cast hleft
    have hR : ∑ j : Fin s, ((bipartiteQuasiStar r s m).degree (.inr j) : ℝ) ^ 2 =
        ((m / r) * r ^ 2 + (m % r) ^ 2 : ℕ) := mod_cast hright
    rw [hL, hR]; push_cast; ring

/-- The bipartite extremal graph $B_1(r, s, m, \ell, k)$ on `Fin r ⊕ Fin s`. -/
def bipartiteExtremalB1 (r s m l k : ℕ) : SimpleGraph (Fin r ⊕ Fin s) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | .inl i, .inr j =>
        j.1 < k ∧ (i.1 < l ∨ j.1 < (m - k * l) / (r - l) ∨
          (j.1 = (m - k * l) / (r - l) ∧ i.1 < l + (m - k * l) % (r - l)))
    | _, _ => False

/-- Definitional unfolding of `bipartiteExtremalB1`. -/
theorem bipartiteExtremalB1_def (r s m l k : ℕ) :
    bipartiteExtremalB1 r s m l k =
      SimpleGraph.fromRel fun u v ↦
        match u, v with
        | .inl i, .inr j =>
            j.1 < k ∧ (i.1 < l ∨ j.1 < (m - k * l) / (r - l) ∨
              (j.1 = (m - k * l) / (r - l) ∧ i.1 < l + (m - k * l) % (r - l)))
        | _, _ => False := by rfl



@[simp, grind =]
theorem bipartiteExtremalB1_adj_inl_inr {r s m l k : ℕ} {i : Fin r} {j : Fin s} :
    (bipartiteExtremalB1 r s m l k).Adj (.inl i) (.inr j) ↔
      j.1 < k ∧ (i.1 < l ∨ j.1 < (m - k * l) / (r - l) ∨
        (j.1 = (m - k * l) / (r - l) ∧ i.1 < l + (m - k * l) % (r - l))) := by
  unfold bipartiteExtremalB1; simp

@[simp, grind =]
theorem bipartiteExtremalB1_adj_inr_inl {r s m l k : ℕ} {i : Fin r} {j : Fin s} :
    (bipartiteExtremalB1 r s m l k).Adj (.inr j) (.inl i) ↔
      j.1 < k ∧ (i.1 < l ∨ j.1 < (m - k * l) / (r - l) ∨
        (j.1 = (m - k * l) / (r - l) ∧ i.1 < l + (m - k * l) % (r - l))) := by
  unfold bipartiteExtremalB1; simp

@[simp]
theorem not_bipartiteExtremalB1_adj_inl_inl {r s m l k : ℕ} {i₁ i₂ : Fin r} :
    ¬ (bipartiteExtremalB1 r s m l k).Adj (.inl i₁) (.inl i₂) := by unfold bipartiteExtremalB1; simp

@[simp]
theorem not_bipartiteExtremalB1_adj_inr_inr {r s m l k : ℕ} {j₁ j₂ : Fin s} :
    ¬ (bipartiteExtremalB1 r s m l k).Adj (.inr j₁) (.inr j₂) := by unfold bipartiteExtremalB1; simp

instance instDecidableRelBipartiteExtremalB1Adj (r s m l k : ℕ) :
    DecidableRel (bipartiteExtremalB1 r s m l k).Adj
  | .inl _, .inl _ => isFalse not_bipartiteExtremalB1_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff _ bipartiteExtremalB1_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ bipartiteExtremalB1_adj_inr_inl.symm
  | .inr _, .inr _ => isFalse not_bipartiteExtremalB1_adj_inr_inr

/-- Three-clause adjacency characterization of `bipartiteExtremalB1` when `l < r` and
`m < r * k`. -/
theorem bipartiteExtremalB1_adj_inl_inr_of_lt {r s m l k : ℕ} (hl : l < r) (hm : m < r * k)
    {i : Fin r} {j : Fin s} :
    (bipartiteExtremalB1 r s m l k).Adj (.inl i) (.inr j) ↔
      j.1 < (m - k * l) / (r - l) ∨
        (j.1 = (m - k * l) / (r - l) ∧ i.1 < l + (m - k * l) % (r - l)) ∨
        ((m - k * l) / (r - l) + 1 ≤ j.1 ∧ j.1 < k ∧ i.1 < l) := by
  have hp_lt_k : (m - k * l) / (r - l) < k := by
    refine Nat.div_lt_of_lt_mul ?_
    rcases le_or_gt (k * l) m with hkl | hkl
    · zify [hl.le, hkl]; nlinarith
    · rw [Nat.sub_eq_zero_of_le hkl.le]
      exact Nat.mul_pos (by omega) (by by_contra hk0; simp [Nat.eq_zero_of_not_pos hk0] at hm)
  rw [bipartiteExtremalB1_adj_inl_inr]; omega

/-- `bipartiteExtremalB1 r s m l k` is bipartite with parts `range Sum.inl` and `range Sum.inr`. -/
theorem isBipartiteWith_bipartiteExtremalB1 (r s m l k : ℕ) :
    (bipartiteExtremalB1 r s m l k).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_no_same_side (fun _ _ ↦ not_bipartiteExtremalB1_adj_inl_inl)
    (fun _ _ ↦ not_bipartiteExtremalB1_adj_inr_inr)

/-- `bipartiteExtremalB1 r s m l k` is bipartite. -/
theorem isBipartite_bipartiteExtremalB1 (r s m l k : ℕ) :
    (bipartiteExtremalB1 r s m l k).IsBipartite :=
  (isBipartiteWith_bipartiteExtremalB1 r s m l k).isBipartite

/-- The bipartite extremal graph $B_2(r, s, m, \ell, k)$ on `Fin r ⊕ Fin s`. -/
def bipartiteExtremalB2 (r s m l k : ℕ) : SimpleGraph (Fin r ⊕ Fin s) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | .inl i, .inr j =>
        k ≠ 0 ∧ ((i.1 < l + (m - k * l) / k ∧ j.1 < k) ∨
          (i.1 = l + (m - k * l) / k ∧ j.1 < (m - k * l) % k))
    | _, _ => False

/-- Definitional unfolding of `bipartiteExtremalB2`. -/
theorem bipartiteExtremalB2_def (r s m l k : ℕ) :
    bipartiteExtremalB2 r s m l k =
      SimpleGraph.fromRel fun u v ↦
        match u, v with
        | .inl i, .inr j =>
            k ≠ 0 ∧ ((i.1 < l + (m - k * l) / k ∧ j.1 < k) ∨
              (i.1 = l + (m - k * l) / k ∧ j.1 < (m - k * l) % k))
        | _, _ => False := by rfl
@[simp]
theorem bipartiteExtremalB2_zero_right (r s m l : ℕ) : bipartiteExtremalB2 r s m l 0 = ⊥ := by
  ext u v; unfold bipartiteExtremalB2; cases u <;> cases v <;> simp

@[simp, grind =]
theorem bipartiteExtremalB2_adj_inl_inr {r s m l k : ℕ} {i : Fin r} {j : Fin s} :
    (bipartiteExtremalB2 r s m l k).Adj (.inl i) (.inr j) ↔
      k ≠ 0 ∧ ((i.1 < l + (m - k * l) / k ∧ j.1 < k) ∨
        (i.1 = l + (m - k * l) / k ∧ j.1 < (m - k * l) % k)) := by unfold bipartiteExtremalB2; simp

@[simp, grind =]
theorem bipartiteExtremalB2_adj_inr_inl {r s m l k : ℕ} {i : Fin r} {j : Fin s} :
    (bipartiteExtremalB2 r s m l k).Adj (.inr j) (.inl i) ↔
      k ≠ 0 ∧ ((i.1 < l + (m - k * l) / k ∧ j.1 < k) ∨
        (i.1 = l + (m - k * l) / k ∧ j.1 < (m - k * l) % k)) := by unfold bipartiteExtremalB2; simp

@[simp]
theorem not_bipartiteExtremalB2_adj_inl_inl {r s m l k : ℕ} {i₁ i₂ : Fin r} :
    ¬ (bipartiteExtremalB2 r s m l k).Adj (.inl i₁) (.inl i₂) := by unfold bipartiteExtremalB2; simp

@[simp]
theorem not_bipartiteExtremalB2_adj_inr_inr {r s m l k : ℕ} {j₁ j₂ : Fin s} :
    ¬ (bipartiteExtremalB2 r s m l k).Adj (.inr j₁) (.inr j₂) := by unfold bipartiteExtremalB2; simp

instance instDecidableRelBipartiteExtremalB2Adj (r s m l k : ℕ) :
    DecidableRel (bipartiteExtremalB2 r s m l k).Adj
  | .inl _, .inl _ => isFalse not_bipartiteExtremalB2_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff _ bipartiteExtremalB2_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ bipartiteExtremalB2_adj_inr_inl.symm
  | .inr _, .inr _ => isFalse not_bipartiteExtremalB2_adj_inr_inr

/-- `bipartiteExtremalB2 r s m l k` is bipartite with parts `range Sum.inl` and `range Sum.inr`. -/
theorem isBipartiteWith_bipartiteExtremalB2 (r s m l k : ℕ) :
    (bipartiteExtremalB2 r s m l k).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_no_same_side (fun _ _ ↦ not_bipartiteExtremalB2_adj_inl_inl)
    (fun _ _ ↦ not_bipartiteExtremalB2_adj_inr_inr)

/-- `bipartiteExtremalB2 r s m l k` is bipartite. -/
theorem isBipartite_bipartiteExtremalB2 (r s m l k : ℕ) :
    (bipartiteExtremalB2 r s m l k).IsBipartite :=
  (isBipartiteWith_bipartiteExtremalB2 r s m l k).isBipartite

section TopLeftBipartiteDecomposition

private abbrev bottomLeftInduced {r s l k : ℕ} (hl : l ≤ r) (hk : k ≤ s)
    (G : SimpleGraph (Fin r ⊕ Fin s)) : SimpleGraph (Fin (r - l) ⊕ Fin k) :=
  G.comap (Sum.map (fun i' : Fin (r - l) ↦ ⟨l + i'.1, by omega⟩) (Fin.castLE hk))

private def finShiftEmb {a n : ℕ} (ha : a ≤ n) : Fin (n - a) ↪ Fin n where
  toFun i := ⟨a + i.1, by omega⟩
  inj' x y h := by have := congrArg Fin.val h; dsimp at this; ext; omega

@[simp]
private lemma val_finShiftEmb {a n : ℕ} (ha : a ≤ n) (i : Fin (n - a)) :
    (finShiftEmb ha i).1 = a + i.1 := by rfl

private lemma fin_sum_split {n a : ℕ} (ha : a ≤ n) {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i : Fin n, f i =
      (∑ i₁ : Fin a, f (Fin.castLEEmb ha i₁)) + ∑ i₂ : Fin (n - a), f (finShiftEmb ha i₂) := by
  have hdisj : Disjoint (Finset.univ.map (Fin.castLEEmb ha))
      (Finset.univ.map (finShiftEmb ha)) := by
    rw [Finset.disjoint_left]; rintro i hi1 hi2
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi1
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hi2
    have := congrArg Fin.val hy
    simp only [val_finShiftEmb, Fin.castLEEmb_apply, Fin.val_castLE] at this; omega
  have huniv : Finset.univ.map (Fin.castLEEmb ha) ∪ Finset.univ.map (finShiftEmb ha) =
      (Finset.univ : Finset (Fin n)) := by
    ext i; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE, val_finShiftEmb]
    by_cases hi : i.1 < a
    exacts [Or.inl ⟨⟨i.1, hi⟩, rfl⟩, Or.inr ⟨⟨i.1 - a, by omega⟩, by dsimp; omega⟩]
  rw [← huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]

private lemma firstZagrebIndex_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.firstZagrebIndex = H.firstZagrebIndex := by
  rw [G.firstZagrebIndex_def, H.firstZagrebIndex_def]
  exact e.edgeDegreeSum_eq _ _

private lemma degree_inl_of_topLeftComplete {r s l k : ℕ} (hl : l ≤ r) (hk : k ≤ s)
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hnl : ∀ i₁ i₂ : Fin r, ¬ G.Adj (.inl i₁) (.inl i₂))
    (htop : ∀ (i : Fin r) (j : Fin s), i.1 < l → (G.Adj (.inl i) (.inr j) ↔ j.1 < k))
    (hiso : ∀ (i : Fin r) (j : Fin s), k ≤ j.1 → ¬ G.Adj (.inl i) (.inr j)) (i : Fin r) :
    G.degree (.inl i) =
      if hi : i.1 < l then k
      else (bottomLeftInduced hl hk G).degree (.inl ⟨i.1 - l, by omega⟩) := by
  rw [degree_sum_inl_of_bipartite hnl]
  by_cases hi : i.1 < l
  · rw [dite_eq_left hi, show (Finset.univ.filter fun j : Fin s ↦ G.Adj (.inl i) (.inr j)) =
        Finset.univ.filter fun j : Fin s ↦ j.1 < k by ext j; simp [htop i j hi], card_fin_lt hk]
  · rw [dite_eq_right hi,
      degree_sum_inl_of_bipartite (G := bottomLeftInduced hl hk G) (fun _ _ ↦ hnl _ _)]
    have hmap : (Finset.univ.filter fun j : Fin s ↦ G.Adj (.inl i) (.inr j)) =
        (Finset.univ.filter fun j' : Fin k ↦
          (bottomLeftInduced hl hk G).Adj (.inl ⟨i.1 - l, by omega⟩) (.inr j')).map
            (Fin.castLEEmb hk) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE, bottomLeftInduced,
        SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr]
      rw [show (⟨l + (i.1 - l), by omega⟩ : Fin r) = i by ext; dsimp; omega]
      exact ⟨fun hadj ↦ ⟨⟨j.1, by by_contra hge; exact hiso i j (by omega) hadj⟩, hadj, rfl⟩,
        fun ⟨j', hadj, hjeq⟩ ↦ by rwa [show Fin.castLE hk j' = j from Fin.ext hjeq] at hadj⟩
    rw [hmap, Finset.card_map]

private lemma degree_inr_of_topLeftComplete {r s l k : ℕ} (hl : l ≤ r) (hk : k ≤ s)
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hnr : ∀ j₁ j₂ : Fin s, ¬ G.Adj (.inr j₁) (.inr j₂))
    (htop : ∀ (i : Fin r) (j : Fin s), i.1 < l → (G.Adj (.inl i) (.inr j) ↔ j.1 < k))
    (hiso : ∀ (i : Fin r) (j : Fin s), k ≤ j.1 → ¬ G.Adj (.inl i) (.inr j)) (j : Fin s) :
    G.degree (.inr j) =
      if hj : j.1 < k then l + (bottomLeftInduced hl hk G).degree (.inr ⟨j.1, hj⟩) else 0 := by
  rw [degree_sum_inr_of_bipartite hnr]
  by_cases hj : j.1 < k
  · rw [dite_eq_left hj,
      degree_sum_inr_of_bipartite (G := bottomLeftInduced hl hk G) (fun _ _ ↦ hnr _ _)]
    let S₁ : Finset (Fin r) := Finset.univ.filter fun i ↦ i.1 < l
    let S₂ : Finset (Fin r) := Finset.univ.filter fun i ↦ l ≤ i.1 ∧ G.Adj (.inl i) (.inr j)
    have hdisj : Disjoint S₁ S₂ := by rw [Finset.disjoint_filter]; intro _ _ _ _; omega
    have hunion : (Finset.univ.filter fun i : Fin r ↦ G.Adj (.inl i) (.inr j)) = S₁ ∪ S₂ := by
      ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hil : i.1 < l
      exacts [by simp [hil, (htop i j hil).mpr hj], by simp [hil, show l ≤ i.1 by omega]]
    have hS₂ : S₂ = (Finset.univ.filter fun i' : Fin (r - l) ↦
        (bottomLeftInduced hl hk G).Adj (.inl i') (.inr ⟨j.1, hj⟩)).map (finShiftEmb hl) := by
      ext i; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.ext_iff, val_finShiftEmb, bottomLeftInduced, SimpleGraph.comap_adj, Sum.map_inl,
        Sum.map_inr]
      rw [show Fin.castLE hk ⟨j.1, hj⟩ = j by ext; rfl]
      refine ⟨fun ⟨hle, hadj⟩ ↦ ⟨⟨i.1 - l, by omega⟩, ?_, by dsimp; omega⟩,
        fun ⟨i', hadj, hieq⟩ ↦ ⟨by omega,
          by rwa [show (⟨l + i'.1, by omega⟩ : Fin r) = i from Fin.ext hieq] at hadj⟩⟩
      rwa [show (⟨l + (i.1 - l), by omega⟩ : Fin r) = i by ext; dsimp; omega]
    rw [hunion, Finset.card_union_of_disjoint hdisj, card_fin_lt hl, hS₂, Finset.card_map]
  · rw [dite_eq_right hj, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; exact hiso i j (by omega) (Finset.mem_filter.mp hi).2

private lemma card_edgeFinset_and_zagreb_of_topLeftComplete {r s l k : ℕ} (hl : l ≤ r)
    (hk : k ≤ s) {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hnl : ∀ i₁ i₂ : Fin r, ¬ G.Adj (.inl i₁) (.inl i₂))
    (hnr : ∀ j₁ j₂ : Fin s, ¬ G.Adj (.inr j₁) (.inr j₂))
    (htop : ∀ (i : Fin r) (j : Fin s), i.1 < l → (G.Adj (.inl i) (.inr j) ↔ j.1 < k))
    (hiso : ∀ (i : Fin r) (j : Fin s), k ≤ j.1 → ¬ G.Adj (.inl i) (.inr j)) :
    #G.edgeFinset = k * l + #(bottomLeftInduced hl hk G).edgeFinset ∧
      G.firstZagrebIndex =
        (l : ℝ) * k ^ 2 + 2 * (#G.edgeFinset : ℝ) * l - k * l ^ 2 +
          (bottomLeftInduced hl hk G).firstZagrebIndex := by
  have hbip := isBipartiteWith_of_no_same_side hnl hnr
  have hbip₂ : (bottomLeftInduced hl hk G).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_no_same_side (fun _ _ ↦ hnl _ _) (fun _ _ ↦ hnr _ _)
  have hdegL1 : ∀ i₁ : Fin l, G.degree (.inl (Fin.castLEEmb hl i₁)) = k := fun i₁ ↦ by
    have hi : (Fin.castLEEmb hl i₁).1 < l := i₁.isLt
    rw [degree_inl_of_topLeftComplete hl hk hnl htop hiso, dite_eq_left hi]
  have hdegL2 : ∀ i₂ : Fin (r - l),
      G.degree (.inl (finShiftEmb hl i₂)) = (bottomLeftInduced hl hk G).degree (.inl i₂) := by
    intro i₂
    have hnot : ¬ (finShiftEmb hl i₂).1 < l := by simp
    rw [degree_inl_of_topLeftComplete hl hk hnl htop hiso, dite_eq_right hnot]
    have hv : (⟨(finShiftEmb hl i₂).1 - l, by omega⟩ : Fin (r - l)) = i₂ := by ext; simp
    rw [hv]
  have hedges : #G.edgeFinset = k * l + #(bottomLeftInduced hl hk G).edgeFinset := by
    rw [← sum_left_degrees_eq_card_edgeFinset hbip, fin_sum_split hl]
    simp_rw [hdegL1, hdegL2, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm l k,
      sum_left_degrees_eq_card_edgeFinset hbip₂]
  refine ⟨hedges, ?_⟩
  rw [G.firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type, fin_sum_split hl, fin_sum_split hk]
  have hsqL1 : ∑ i₁ : Fin l, (G.degree (.inl (Fin.castLEEmb hl i₁)) : ℝ) ^ 2 = (l : ℝ) * k ^ 2 := by
    simp_rw [hdegL1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsqL2 : ∑ i₂ : Fin (r - l), (G.degree (.inl (finShiftEmb hl i₂)) : ℝ) ^ 2 =
      ∑ i₂ : Fin (r - l), ((bottomLeftInduced hl hk G).degree (.inl i₂) : ℝ) ^ 2 := by
    simp_rw [hdegL2]
  have hsqR1 : ∑ j₁ : Fin k, (G.degree (.inr (Fin.castLEEmb hk j₁)) : ℝ) ^ 2 =
      (k : ℝ) * l ^ 2 + 2 * (l : ℝ) * (#(bottomLeftInduced hl hk G).edgeFinset : ℝ) +
        ∑ j₁ : Fin k, ((bottomLeftInduced hl hk G).degree (.inr j₁) : ℝ) ^ 2 := by
    have hterm : ∀ j₁ : Fin k, (G.degree (.inr (Fin.castLEEmb hk j₁)) : ℝ) ^ 2 =
        (l : ℝ) ^ 2 + 2 * (l : ℝ) * ((bottomLeftInduced hl hk G).degree (.inr j₁) : ℝ) +
          ((bottomLeftInduced hl hk G).degree (.inr j₁) : ℝ) ^ 2 := fun j₁ ↦ by
      have hj : (Fin.castLEEmb hk j₁).1 < k := j₁.isLt
      rw [degree_inr_of_topLeftComplete hl hk hnr htop hiso, dite_eq_left hj]
      have heq : (⟨(Fin.castLEEmb hk j₁).1, hj⟩ : Fin k) = j₁ := by ext; rfl
      rw [heq, Nat.cast_add]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hsumR : ∑ j₁ : Fin k, ((bottomLeftInduced hl hk G).degree (.inr j₁) : ℝ) =
        (#(bottomLeftInduced hl hk G).edgeFinset : ℝ) :=
      mod_cast sum_right_degrees_eq_card_edgeFinset hbip₂
    rw [hsumR]
  have hsqR2 : ∑ j₂ : Fin (s - k), (G.degree (.inr (finShiftEmb hk j₂)) : ℝ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j₂ _ ↦ by
      have hnot : ¬ (finShiftEmb hk j₂).1 < k := by simp
      rw [degree_inr_of_topLeftComplete hl hk hnr htop hiso, dite_eq_right hnot]; simp
  rw [hsqL1, hsqL2, hsqR1, hsqR2, add_zero,
    (bottomLeftInduced hl hk G).firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type,
    hedges, Nat.cast_add, Nat.cast_mul]; ring

private lemma bottomLeftInduced_bipartiteExtremalB1 {r s m l k : ℕ} (hl : l ≤ r) (hk : k ≤ s) :
    bottomLeftInduced hl hk (bipartiteExtremalB1 r s m l k) =
      bipartiteQuasiStar (r - l) k (m - k * l) := by
  ext u v; cases u with
  | inl i' => cases v with
    | inl _ => simp [bottomLeftInduced]
    | inr j' =>
      simp only [bottomLeftInduced, SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr,
        bipartiteExtremalB1_adj_inl_inr, Fin.val_castLE, j'.isLt, true_and,
        bipartiteQuasiStar_adj_inl_inr]; omega
  | inr j' => cases v with
    | inl i' =>
      simp only [bottomLeftInduced, SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr,
        bipartiteExtremalB1_adj_inr_inl, Fin.val_castLE, j'.isLt, true_and,
        bipartiteQuasiStar_adj_inr_inl]; omega
    | inr _ => simp [bottomLeftInduced]

private def bottomLeftInducedB2Iso {r s m l k : ℕ} (hl : l ≤ r) (hk : k ≤ s) :
    bottomLeftInduced hl hk (bipartiteExtremalB2 r s m l k) ≃g
      bipartiteQuasiStar k (r - l) (m - k * l) where
  toEquiv := Equiv.sumComm (Fin (r - l)) (Fin k)
  map_rel_iff' := by
    intro u v
    let p := (m - k * l) / k
    let q := (m - k * l) % k
    cases u with
    | inl i' => cases v with
      | inl _ => simp [bottomLeftInduced]
      | inr j' =>
        have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.zero_le _ |>.trans_lt j'.isLt)
        simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
          bipartiteQuasiStar_adj_inr_inl, bottomLeftInduced, SimpleGraph.comap_adj,
          Sum.map_inl, Sum.map_inr, bipartiteExtremalB2_adj_inl_inr, Fin.val_castLE, j'.isLt,
          and_true]
        change (i'.1 < p ∨ i'.1 = p ∧ j'.1 < q) ↔
          k ≠ 0 ∧ (l + i'.1 < l + p ∨ l + i'.1 = l + p ∧ j'.1 < q)
        exact ⟨fun h ↦ ⟨hk0, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩
    | inr j' => cases v with
      | inl i' =>
        have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.zero_le _ |>.trans_lt j'.isLt)
        simp only [Equiv.sumComm_apply, Sum.swap_inr, Sum.swap_inl,
          bipartiteQuasiStar_adj_inl_inr, bottomLeftInduced, SimpleGraph.comap_adj,
          Sum.map_inl, Sum.map_inr, bipartiteExtremalB2_adj_inr_inl, Fin.val_castLE, j'.isLt,
          and_true]
        change (i'.1 < p ∨ i'.1 = p ∧ j'.1 < q) ↔
          k ≠ 0 ∧ (l + i'.1 < l + p ∨ l + i'.1 = l + p ∧ j'.1 < q)
        exact ⟨fun h ↦ ⟨hk0, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩
      | inr _ => simp [bottomLeftInduced]

private lemma topLeft_bipartiteExtremalB2 {r s m l k : ℕ} (hkpos : 0 < k)
    (i : Fin r) (j : Fin s) (hi : i.1 < l) :
    (bipartiteExtremalB2 r s m l k).Adj (.inl i) (.inr j) ↔ j.1 < k := by
  have hip : i.1 < l + (m - k * l) / k := Nat.lt_add_right _ hi
  rw [bipartiteExtremalB2_adj_inl_inr]
  exact ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨_, hj⟩ | ⟨heq, _⟩; exacts [hj, absurd heq hip.ne],
    fun hj ↦ ⟨hkpos.ne', Or.inl ⟨hip, hj⟩⟩⟩

private lemma isoRight_bipartiteExtremalB2 {r s m l k : ℕ} (hkpos : 0 < k)
    (i : Fin r) (j : Fin s) (hj : k ≤ j.1) :
    ¬ (bipartiteExtremalB2 r s m l k).Adj (.inl i) (.inr j) := by
  rw [bipartiteExtremalB2_adj_inl_inr]
  have hmod : (m - k * l) % k < k := Nat.mod_lt _ hkpos
  rintro ⟨_, ⟨_, hlt⟩ | ⟨_, hlt⟩⟩ <;> omega

/-- For `l ≤ r`, `k ≤ s`, and `k * l ≤ m ≤ r * k`, `bipartiteExtremalB1 r s m l k` has `m` edges. -/
theorem card_edgeFinset_bipartiteExtremalB1 {r s m l k : ℕ} (hl : l ≤ r) (hk : k ≤ s)
    (hkl : k * l ≤ m) (hm : m ≤ r * k) :
    #(bipartiteExtremalB1 r s m l k).edgeFinset = m := by
  have hdecomp := card_edgeFinset_and_zagreb_of_topLeftComplete hl hk
    (G := bipartiteExtremalB1 r s m l k)
    (fun _ _ ↦ not_bipartiteExtremalB1_adj_inl_inl)
    (fun _ _ ↦ not_bipartiteExtremalB1_adj_inr_inr)
    (fun _ _ hi ↦ by simp [hi]) (fun _ _ hj ↦ by simp; omega)
  have hcard : #(bottomLeftInduced hl hk (bipartiteExtremalB1 r s m l k)).edgeFinset =
      m - k * l := by
    rw [← SimpleGraph.copyCount_top_fin_two, bottomLeftInduced_bipartiteExtremalB1 hl hk,
      SimpleGraph.copyCount_top_fin_two]
    exact card_edgeFinset_bipartiteQuasiStar (by zify [hl, hkl]; nlinarith)
  rw [hdecomp.1, hcard]; omega

/-- First Zagreb index decomposition of $B_1(r, s, m, \ell, k)$:
$Z_1(B_1(r, s, m, \ell, k)) = \ell k^2 + 2 m \ell - k \ell^2 + Z_1(B(r - \ell, k, m - k\ell))$. -/
theorem firstZagrebIndex_bipartiteExtremalB1 {r s m l k : ℕ} (hl : l ≤ r) (hk : k ≤ s)
    (hkl : k * l ≤ m) (hm : m ≤ r * k) :
    (bipartiteExtremalB1 r s m l k).firstZagrebIndex =
      (l : ℝ) * k ^ 2 + 2 * m * l - k * l ^ 2 +
        (bipartiteQuasiStar (r - l) k (m - k * l)).firstZagrebIndex := by
  have hdecomp := card_edgeFinset_and_zagreb_of_topLeftComplete hl hk
    (G := bipartiteExtremalB1 r s m l k)
    (fun _ _ ↦ not_bipartiteExtremalB1_adj_inl_inl)
    (fun _ _ ↦ not_bipartiteExtremalB1_adj_inr_inr)
    (fun _ _ hi ↦ by simp [hi]) (fun _ _ hj ↦ by simp; omega)
  let iso : bottomLeftInduced hl hk (bipartiteExtremalB1 r s m l k) ≃g
      bipartiteQuasiStar (r - l) k (m - k * l) :=
    ⟨Equiv.refl _, by simp [bottomLeftInduced_bipartiteExtremalB1 hl hk]⟩
  rw [hdecomp.2, card_edgeFinset_bipartiteExtremalB1 hl hk hkl hm, firstZagrebIndex_congr_iso iso]

/-- For `l ≤ r`, `k ≤ s`, and `k * l ≤ m ≤ r * k`, `bipartiteExtremalB2 r s m l k` has `m` edges. -/
theorem card_edgeFinset_bipartiteExtremalB2 {r s m l k : ℕ} (hl : l ≤ r) (hk : k ≤ s)
    (hkl : k * l ≤ m) (hm : m ≤ r * k) :
    #(bipartiteExtremalB2 r s m l k).edgeFinset = m := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · obtain rfl : m = 0 := by simpa using hm
    simp
  · have hdecomp := card_edgeFinset_and_zagreb_of_topLeftComplete hl hk
      (G := bipartiteExtremalB2 r s m l k)
      (fun _ _ ↦ not_bipartiteExtremalB2_adj_inl_inl)
      (fun _ _ ↦ not_bipartiteExtremalB2_adj_inr_inr)
      (topLeft_bipartiteExtremalB2 hkpos) (isoRight_bipartiteExtremalB2 hkpos)
    have hcard_iso : #(bottomLeftInduced hl hk (bipartiteExtremalB2 r s m l k)).edgeFinset =
        #(bipartiteQuasiStar k (r - l) (m - k * l)).edgeFinset := by
      rw [← SimpleGraph.copyCount_top_fin_two, ← SimpleGraph.copyCount_top_fin_two]
      exact SimpleGraph.copyCount_iso_congr (bottomLeftInducedB2Iso (m := m) hl hk) .refl
    rw [hdecomp.1, hcard_iso, card_edgeFinset_bipartiteQuasiStar (by zify [hl, hkl]; nlinarith)]
    omega

/-- First Zagreb index decomposition of $B_2(r, s, m, \ell, k)$:
$Z_1(B_2(r, s, m, \ell, k)) = \ell k^2 + 2 m \ell - k \ell^2 + Z_1(B(k, r - \ell, m - k\ell))$. -/
theorem firstZagrebIndex_bipartiteExtremalB2 {r s m l k : ℕ} (hl : l ≤ r) (hk : k ≤ s)
    (hkl : k * l ≤ m) (hm : m ≤ r * k) :
    (bipartiteExtremalB2 r s m l k).firstZagrebIndex =
      (l : ℝ) * k ^ 2 + 2 * m * l - k * l ^ 2 +
        (bipartiteQuasiStar k (r - l) (m - k * l)).firstZagrebIndex := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · obtain rfl : m = 0 := by simpa using hm
    simp
  · have hdecomp := card_edgeFinset_and_zagreb_of_topLeftComplete hl hk
      (G := bipartiteExtremalB2 r s m l k)
      (fun _ _ ↦ not_bipartiteExtremalB2_adj_inl_inl)
      (fun _ _ ↦ not_bipartiteExtremalB2_adj_inr_inr)
      (topLeft_bipartiteExtremalB2 hkpos) (isoRight_bipartiteExtremalB2 hkpos)
    rw [hdecomp.2, card_edgeFinset_bipartiteExtremalB2 hl hk hkl hm,
      firstZagrebIndex_congr_iso (bottomLeftInducedB2Iso (m := m) hl hk)]

/-- Every vertex among the first `l` left vertices of `bipartiteExtremalB1 r s m l k` (`k ≤ s`)
has degree `k`. -/
theorem degree_bipartiteExtremalB1_inl_of_lt {r s m l k : ℕ} (hl : l ≤ r) (hk : k ≤ s)
    {i : Fin r} (hi : i.1 < l) :
    (bipartiteExtremalB1 r s m l k).degree (.inl i) = k := by
  rw [degree_inl_of_topLeftComplete hl hk (fun _ _ ↦ not_bipartiteExtremalB1_adj_inl_inl)
    (fun _ _ hi' ↦ by simp [hi']) (fun _ _ hj' ↦ by simp; omega), dite_eq_left hi]

/-- Every left vertex of `bipartiteExtremalB1 r s m l k` (`k ≤ s`) has degree at most `k`. -/
theorem degree_bipartiteExtremalB1_inl_le {r s m l k : ℕ} (hk : k ≤ s) (i : Fin r) :
    (bipartiteExtremalB1 r s m l k).degree (.inl i) ≤ k := by
  rw [degree_sum_inl_of_bipartite (fun _ _ ↦ not_bipartiteExtremalB1_adj_inl_inl)]
  exact (Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      bipartiteExtremalB1_adj_inl_inr] at hj ⊢
    exact hj.1).trans_eq (card_fin_lt hk)

/-- Every vertex among the first `l` left vertices of `bipartiteExtremalB2 r s m l k` (`k ≤ s`)
has degree `k`. -/
theorem degree_bipartiteExtremalB2_inl_of_lt {r s m l k : ℕ} (hl : l ≤ r) (hk : k ≤ s)
    {i : Fin r} (hi : i.1 < l) :
    (bipartiteExtremalB2 r s m l k).degree (.inl i) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rw [degree_inl_of_topLeftComplete hl hk (fun _ _ ↦ not_bipartiteExtremalB2_adj_inl_inl)
      (topLeft_bipartiteExtremalB2 hkpos) (isoRight_bipartiteExtremalB2 hkpos), dite_eq_left hi]

/-- Every left vertex of `bipartiteExtremalB2 r s m l k` (`k ≤ s`) has degree at most `k`. -/
theorem degree_bipartiteExtremalB2_inl_le {r s m l k : ℕ} (hk : k ≤ s) (i : Fin r) :
    (bipartiteExtremalB2 r s m l k).degree (.inl i) ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rw [degree_sum_inl_of_bipartite (fun _ _ ↦ not_bipartiteExtremalB2_adj_inl_inl)]
    exact (Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        bipartiteExtremalB2_adj_inl_inr] at hj ⊢
      have := Nat.mod_lt (m - k * l) hkpos; omega).trans_eq (card_fin_lt hk)

end TopLeftBipartiteDecomposition

end Papers.arxiv_2510_19681
