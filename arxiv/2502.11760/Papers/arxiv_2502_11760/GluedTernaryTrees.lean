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

public import Papers.arxiv_2502_11760.PerfectTrees

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_11760.Concluding
import Papers.arxiv_2502_11760.TernaryTrees

/-!
# Generalized Glued Ternary Trees

Formalizes the generalized glued ternary tree AR-graph theorems and the sharp `(r, n) = (1, 1)`
`K_{1,3}` counterexample from Section 6 of Manattu and Lakshmanan S (`arXiv:2502.11760v1`),
proving under standard Lean axioms that:

- at `(r, n) = (1, 1)`, `gluedTree 1 3 1` ($GT_{1,3}^{(1)}$) is isomorphic to the star $K_{1,3}$
  and hence is not an AR-graph;
- `gluedTree r 3 n` ($GT_{r,3}^{(n)}$) for `n ≤ 4` is an AR-graph if and only if
  `¬ (r = 1 ∧ n = 1)`.

## Main declarations

- `Papers.arxiv_2502_11760.not_isARGraph_gluedTree_one_three_one`: $GT_{1,3}^{(1)} \cong K_{1,3}$
  is not an AR-graph.
- `Papers.arxiv_2502_11760.isARGraph_gluedTree_three`: Every $GT_{r,3}^{(n)}$ with `1 ≤ r` and
  `2 ≤ n ≤ 4` is an AR-graph.
- `Papers.arxiv_2502_11760.isARGraph_gluedTree_three_of_ne_one_one`,
  `Papers.arxiv_2502_11760.isARGraph_gluedTree_three_iff`: Sharp characterization for `n ≤ 4`,
  `IsARGraph (gluedTree r 3 n) ↔ ¬ (r = 1 ∧ n = 1)`.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:450-481`: Generalized glued ternary tree theorem for `n ≤ 4` and
  base cases `r = 1, 2, 3` (`isARGraph_gluedTree_three`,
  `not_isARGraph_gluedTree_one_three_one`).

## Formalization Notes

- At `(r, n) = (1, 1)`, single-copy `gluedTree 1 3 1` ($GT_{1,3}^{(1)}$) is isomorphic to
  $T_{1,3} \cong K_{1,3}$, which is not an AR-graph (`not_isARGraph_gluedTree_one_three_one`).
  The sharp repaired characterizations for `n ≤ 4` are `isARGraph_gluedTree_three`
  (`1 ≤ r`, `2 ≤ n ≤ 4`) and `isARGraph_gluedTree_three_iff` (`¬ (r = 1 ∧ n = 1)`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

/-! ### Internal Subset-Sum and Word Helpers -/

private lemma wordIndex_congr {t m₁ m₂ : ℕ} (hm : m₁ = m₂) {w₁ : Fin m₁ → Fin t}
    {w₂ : Fin m₂ → Fin t} (hw : ∀ i : Fin m₁, w₁ i = w₂ ⟨i.val, hm ▸ i.isLt⟩) :
    wordIndex w₁ = wordIndex w₂ := by
  subst hm; congr 1; funext i; exact hw i

private lemma treeVertex_eq_of_heq' {r t : ℕ} {d₁ d₂ : Fin (r + 1)} {w₁ : Fin d₁.val → Fin t}
    {w₂ : Fin d₂.val → Fin t} (hd : d₁.val = d₂.val)
    (hw : ∀ i : Fin d₁.val, w₁ i = w₂ ⟨i.val, hd ▸ i.isLt⟩) :
    (⟨d₁, w₁⟩ : TreeVertex r t) = ⟨d₂, w₂⟩ := by
  have hd' : d₁ = d₂ := Fin.ext hd
  subst hd'; congr 1; funext i; exact hw i

private lemma image_univ_fin3 (f : Fin 3 → ℕ) :
    (univ : Finset (Fin 3)).image f = {f 0, f 1, f 2} := by
  ext z; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  exact ⟨fun ⟨a, h⟩ ↦ by fin_cases a <;> simp [← h],
    fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩

private lemma image_univ_fin4 (f : Fin 4 → ℕ) :
    (univ : Finset (Fin 4)).image f = {f 0, f 1, f 2, f 3} := by
  ext z; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  exact ⟨fun ⟨a, h⟩ ↦ by fin_cases a <;> simp [← h],
    fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩

private lemma dss_tri3 {a b c : ℕ} (h : 0 < a ∧ a < b ∧ b < c ∧ a + b ≠ c) :
    DistinctSubsetSums ({a, b, c} : Finset ℕ) :=
  (distinctSubsetSums_triple_of_lt h.1 h.2.1 h.2.2.1).mpr h.2.2.2

private lemma dss_quad4 {a b c d : ℕ}
    (h : 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ a + b ≠ c ∧ d ∉ forbiddenFourthValues a b c) :
    DistinctSubsetSums ({a, b, c, d} : Finset ℕ) := by
  have hA := (distinctSubsetSums_triple_of_lt h.1 h.2.1 h.2.2.1).mpr h.2.2.2.2.1
  exact (distinctSubsetSums_quadruple_iff h.2.1 h.2.2.1 hA (by omega)
    (by simp; omega)).mpr h.2.2.2.2.2

private lemma dss_ap1_insert {k a : ℕ} (ha_lo : 2 < a) (ha_hi : a < k - 1) :
    DistinctSubsetSums ({k, k + 1, k + 2, a} : Finset ℕ) :=
  distinctSubsetSums_ap_three_insert (d := 1) rfl rfl (by omega) (by omega)
    (by omega) (by simp; omega) (by simp; omega)

/-! ### `Sym2`-Based Edge Labelings on `gluedTree r 3 n` -/

private def gluedPairWeight {r n : ℕ} (ψ : Fin n → ℕ → ℕ → ℕ)
    (x y : GluedTreeVertex r 3 n) : ℕ :=
  match x, y with
  | Sum.inl (c₁, ⟨d₁, u₁⟩), Sum.inl (c₂, ⟨d₂, u₂⟩) =>
    if c₁ = c₂ then
      if d₁.val < d₂.val then ψ c₁ d₁.val (wordIndex u₂)
      else if d₂.val < d₁.val then ψ c₁ d₂.val (wordIndex u₁)
      else 0
    else 0
  | Sum.inl (c, ⟨d, _⟩), Sum.inr w => ψ c d.val (wordIndex w)
  | Sum.inr w, Sum.inl (c, ⟨d, _⟩) => ψ c d.val (wordIndex w)
  | Sum.inr _, Sum.inr _ => 0

private lemma gluedPairWeight_symm {r n : ℕ} (ψ : Fin n → ℕ → ℕ → ℕ)
    (x y : GluedTreeVertex r 3 n) :
    gluedPairWeight ψ x y = gluedPairWeight ψ y x := by
  rcases x with ⟨c₁, ⟨d₁, u₁⟩⟩ | w₁ <;> rcases y with ⟨c₂, ⟨d₂, u₂⟩⟩ | w₂
  · dsimp [gluedPairWeight]
    by_cases hc : c₁ = c₂
    · subst hc; simp only [↓reduceIte]; split_ifs <;> first | rfl | omega
    · simp [hc, Ne.symm hc]
  · rfl
  · rfl
  · rfl

private def mkGluedSym2Labeling {r n : ℕ} (ψ : Fin n → ℕ → ℕ → ℕ) :
    (gluedTree r 3 n).EdgeLabeling ℕ :=
  fun e ↦ Sym2.lift ⟨gluedPairWeight ψ, gluedPairWeight_symm ψ⟩ e.1

private lemma gluedTree_adj_embed {r n : ℕ} (c : Fin n) {u v : TreeVertex r 3}
    (huv : IsTreeChild u v) : (gluedTree r 3 n).Adj (embedCopy c u) (embedCopy c v) :=
  (gluedTree_adj _ _).mpr ⟨c, u, v, (perfectTree_adj u v).mpr (Or.inl huv), rfl, rfl⟩

private lemma mkGluedSym2Labeling_embed {r n : ℕ} (ψ : Fin n → ℕ → ℕ → ℕ) (c : Fin n)
    {u v : TreeVertex r 3} (huv : IsTreeChild u v)
    (he : (gluedTree r 3 n).Adj (embedCopy c u) (embedCopy c v) := gluedTree_adj_embed c huv) :
    mkGluedSym2Labeling ψ ⟨s(embedCopy c u, embedCopy c v), he⟩ = ψ c u.1.val (wordIndex v.2) := by
  obtain ⟨hd, _⟩ := (isTreeChild_def u v).mp huv
  rcases u with ⟨du, wu⟩; rcases v with ⟨dv, wv⟩
  have hdu : du.val < r := by have := dv.isLt; dsimp at hd; omega
  have hu_emb : embedCopy c ⟨du, wu⟩ = Sum.inl (c, ⟨⟨du.val, hdu⟩, wu⟩) :=
    embedCopy_of_lt c hdu wu
  by_cases hdv : dv.val < r
  · have hv_emb : embedCopy c ⟨dv, wv⟩ = Sum.inl (c, ⟨⟨dv.val, hdv⟩, wv⟩) :=
      embedCopy_of_lt c hdv wv
    have h1 : mkGluedSym2Labeling ψ ⟨s(embedCopy c ⟨du, wu⟩, embedCopy c ⟨dv, wv⟩), he⟩ =
        gluedPairWeight ψ (Sum.inl (c, ⟨⟨du.val, hdu⟩, wu⟩))
          (Sum.inl (c, ⟨⟨dv.val, hdv⟩, wv⟩)) := by
      dsimp [mkGluedSym2Labeling]; rw [hu_emb, hv_emb]
    rw [h1]; dsimp [gluedPairWeight]
    split_ifs <;> first | rfl | contradiction | (dsimp at hd; omega)
  · have hdvr : dv.val = r := by have := dv.isLt; omega
    let w' : Fin r → Fin 3 := fun i ↦ wv ⟨i.val, by omega⟩
    have hv_emb : embedCopy c ⟨dv, wv⟩ = Sum.inr w' := by
      have hsub : ⟨dv, wv⟩ = (⟨⟨r, Nat.lt_succ_self r⟩, w'⟩ : TreeVertex r 3) :=
        treeVertex_eq_of_heq' hdvr fun _ ↦ rfl
      rw [hsub, embedCopy_leaf]
    have h1 : mkGluedSym2Labeling ψ ⟨s(embedCopy c ⟨du, wu⟩, embedCopy c ⟨dv, wv⟩), he⟩ =
        gluedPairWeight ψ (Sum.inl (c, ⟨⟨du.val, hdu⟩, wu⟩)) (Sum.inr w') := by
      dsimp [mkGluedSym2Labeling]; rw [hu_emb, hv_emb]
    rw [h1]; dsimp [gluedPairWeight]
    exact congrArg (ψ c du.val) (wordIndex_congr hdvr.symm fun _ ↦ rfl)

private lemma exists_directed_gluedEdge {r n : ℕ} (e : (gluedTree r 3 n).edgeSet) :
    ∃ c : Fin n, ∃ u v : TreeVertex r 3,
      IsTreeChild u v ∧ e.1 = s(embedCopy c u, embedCopy c v) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf x y =>
    obtain ⟨c, u, v, huv, rfl, rfl⟩ := (gluedTree_adj x y).mp he
    rcases (perfectTree_adj u v).mp huv with hc | hc
    · exact ⟨c, u, v, hc, rfl⟩
    · exact ⟨c, v, u, hc, Sym2.eq_swap⟩

private lemma mkGluedSym2Labeling_injective {r n : ℕ} {ψ : Fin n → ℕ → ℕ → ℕ}
    (hψ : ∀ c₁ d₁, d₁ < r → ∀ y₁ < 3 ^ (d₁ + 1), ∀ c₂ d₂, d₂ < r → ∀ y₂ < 3 ^ (d₂ + 1),
      ψ c₁ d₁ y₁ = ψ c₂ d₂ y₂ → c₁ = c₂ ∧ d₁ = d₂ ∧ y₁ = y₂) :
    Function.Injective (@mkGluedSym2Labeling r n ψ) := by
  intro e₁ e₂ h
  obtain ⟨c₁, u₁, v₁, huv₁, he₁⟩ := exists_directed_gluedEdge e₁
  obtain ⟨c₂, u₂, v₂, huv₂, he₂⟩ := exists_directed_gluedEdge e₂
  have hs₁ : e₁ = ⟨s(embedCopy c₁ u₁, embedCopy c₁ v₁), gluedTree_adj_embed c₁ huv₁⟩ :=
    Subtype.ext he₁
  have hs₂ : e₂ = ⟨s(embedCopy c₂ u₂, embedCopy c₂ v₂), gluedTree_adj_embed c₂ huv₂⟩ :=
    Subtype.ext he₂
  rw [hs₁, hs₂, mkGluedSym2Labeling_embed ψ c₁ huv₁,
    mkGluedSym2Labeling_embed ψ c₂ huv₂] at h
  obtain ⟨hd₁, _⟩ := (isTreeChild_def u₁ v₁).mp huv₁
  obtain ⟨hd₂, _⟩ := (isTreeChild_def u₂ v₂).mp huv₂
  have hy₁ : wordIndex v₁.2 < 3 ^ (u₁.1.val + 1) := by
    rw [← hd₁]; exact wordIndex_lt (by decide : 1 ≤ 3) v₁.2
  have hy₂ : wordIndex v₂.2 < 3 ^ (u₂.1.val + 1) := by
    rw [← hd₂]; exact wordIndex_lt (by decide : 1 ≤ 3) v₂.2
  obtain ⟨hc, _, hy⟩ := hψ c₁ u₁.1.val (by have := v₁.1.isLt; omega) (wordIndex v₁.2) hy₁
    c₂ u₂.1.val (by have := v₂.1.isLt; omega) (wordIndex v₂.2) hy₂ h
  subst hc
  have hv : v₁ = v₂ := by
    rcases v₁ with ⟨dv₁, wv₁⟩; rcases v₂ with ⟨dv₂, wv₂⟩
    have hdv : dv₁ = dv₂ := Fin.ext (by dsimp at hd₁ hd₂; omega)
    subst hdv; congr 1; exact wordIndex_injective hy
  subst hv
  have hu : u₁ = u₂ := treeVertex_unique_parent huv₁ huv₂
  subst hu; exact Subtype.ext (he₁.trans he₂.symm)

private lemma mkGluedSym2Labeling_bounds {r n : ℕ} {ψ : Fin n → ℕ → ℕ → ℕ} {B : ℕ}
    (hb : ∀ c d, d < r → ∀ y < 3 ^ (d + 1), 1 ≤ ψ c d y ∧ ψ c d y ≤ B)
    (e : (gluedTree r 3 n).edgeSet) :
    1 ≤ mkGluedSym2Labeling ψ e ∧ mkGluedSym2Labeling ψ e ≤ B := by
  obtain ⟨c, u, v, huv, he⟩ := exists_directed_gluedEdge e
  have hs : e = ⟨s(embedCopy c u, embedCopy c v), gluedTree_adj_embed c huv⟩ := Subtype.ext he
  rw [hs, mkGluedSym2Labeling_embed ψ c huv]
  obtain ⟨hd, _⟩ := (isTreeChild_def u v).mp huv
  have hy : wordIndex v.2 < 3 ^ (u.1.val + 1) := by
    rw [← hd]; exact wordIndex_lt (by decide : 1 ≤ 3) v.2
  exact hb c u.1.val (by have := v.1.isLt; omega) _ hy

private lemma mkGluedSym2_inl_eq {r n : ℕ} (ψ : Fin n → ℕ → ℕ → ℕ) (c : Fin n)
    {d : Fin r} {u : Fin d.val → Fin 3} {v : TreeVertex r 3}
    (huv : (perfectTree r 3).Adj ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩ v)
    (hy : (gluedTree r 3 n).Adj (Sum.inl (c, ⟨d, u⟩)) (embedCopy c v)) :
    mkGluedSym2Labeling ψ ⟨s(Sum.inl (c, ⟨d, u⟩), embedCopy c v), hy⟩ =
      mkTreeSym2Labeling (ψ c) ⟨s(⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩, v), huv⟩ := by
  let u₀ : TreeVertex r 3 := ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩
  have hu₀ : embedCopy c u₀ = Sum.inl (c, ⟨d, u⟩) := by
    simpa [u₀] using embedCopy_of_lt (n := n) c (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩)
      d.isLt u
  rcases (perfectTree_adj u₀ v).mp huv with hc | hp
  · have h1 : (⟨s(Sum.inl (c, ⟨d, u⟩), embedCopy c v), hy⟩ : (gluedTree r 3 n).edgeSet) =
        ⟨s(embedCopy c u₀, embedCopy c v), gluedTree_adj_embed c hc⟩ :=
      Subtype.ext (by dsimp only; rw [hu₀])
    rw [h1, mkGluedSym2Labeling_embed ψ c hc, mkTreeSym2Labeling_of_isTreeChild (ψ c) hc]
  · have h1 : (⟨s(Sum.inl (c, ⟨d, u⟩), embedCopy c v), hy⟩ : (gluedTree r 3 n).edgeSet) =
        ⟨s(embedCopy c v, embedCopy c u₀), gluedTree_adj_embed c hp⟩ :=
      Subtype.ext (by dsimp only; rw [hu₀, Sym2.eq_swap])
    rw [h1, mkGluedSym2Labeling_embed ψ c hp, mkTreeSym2Labeling_of_isTreeParent (ψ c) hp]

private lemma incidentLabelFinset_gluedSym2_inl {r n : ℕ} (ψ : Fin n → ℕ → ℕ → ℕ)
    (c : Fin n) (d : Fin r) (u : Fin d.val → Fin 3) :
    incidentLabelFinset (gluedTree r 3 n) (mkGluedSym2Labeling ψ) (Sum.inl (c, ⟨d, u⟩)) =
      incidentLabelFinset (perfectTree r 3) (mkTreeSym2Labeling (ψ c))
        ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩ := by
  let u₀ : TreeVertex r 3 := ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩
  have hu₀ : embedCopy c u₀ = Sum.inl (c, ⟨d, u⟩) := by
    simpa [u₀] using embedCopy_of_lt (n := n) c (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩)
      d.isLt u
  ext z; simp only [mem_incidentLabelFinset_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c', u', v', huv', hu', rfl⟩ := (gluedTree_adj _ y).mp hy
    have hceq : c' = c := by
      rcases u' with ⟨du', wu'⟩
      by_cases hlt : du'.val < r
      · rw [embedCopy_of_lt c' hlt wu'] at hu'
        injection hu' with hp; exact (Prod.mk.inj hp).1
      · have hdr : du'.val = r := by have := du'.isLt; omega
        have hu'_leaf : embedCopy c' ⟨du', wu'⟩ =
            Sum.inr fun i : Fin r ↦ wu' ⟨i.val, by have := i.isLt; omega⟩ :=
          by rw [show (⟨du', wu'⟩ : TreeVertex r 3) =
            ⟨⟨r, Nat.lt_succ_self r⟩, fun i : Fin r ↦ wu' ⟨i.val, by have := i.isLt; omega⟩⟩ from
            treeVertex_eq_of_heq' hdr fun _ ↦ rfl, embedCopy_leaf]
        rw [hu'_leaf] at hu'; cases hu'
    subst hceq
    have hu_eq : u' = u₀ := embedCopy_injective c' (hu'.trans hu₀.symm)
    subst hu_eq
    exact ⟨v', huv', (mkGluedSym2_inl_eq ψ c' huv' hy).symm⟩
  · rintro ⟨v, huv, rfl⟩
    have hy : (gluedTree r 3 n).Adj (Sum.inl (c, ⟨d, u⟩)) (embedCopy c v) :=
      (gluedTree_adj _ _).mpr ⟨c, u₀, v, huv, hu₀, rfl⟩
    exact ⟨embedCopy c v, hy, mkGluedSym2_inl_eq ψ c huv hy⟩

private lemma incidentLabelFinset_gluedSym2_inr {r n : ℕ} (hr : 1 ≤ r)
    (ψ : Fin n → ℕ → ℕ → ℕ) (w : Fin r → Fin 3) :
    incidentLabelFinset (gluedTree r 3 n) (mkGluedSym2Labeling ψ) (Sum.inr w) =
      univ.image (fun c : Fin n ↦ ψ c (r - 1) (wordIndex w)) := by
  let leafV : TreeVertex r 3 := ⟨⟨r, Nat.lt_succ_self r⟩, w⟩
  let parV : TreeVertex r 3 := ⟨⟨r - 1, by omega⟩, fun i ↦ w ⟨i.val, by omega⟩⟩
  have hpar : IsTreeChild parV leafV := isTreeChild_parent_iff.mpr ⟨hr, rfl⟩
  ext z; simp only [mem_incidentLabelFinset_iff, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, u, v, huv, hu, rfl⟩ := (gluedTree_adj _ y).mp hy
    have hu_eq : u = leafV := embedCopy_injective c (hu.trans (embedCopy_leaf c w).symm)
    subst hu_eq
    rcases (perfectTree_adj leafV v).mp huv with hc | hp
    · obtain ⟨hlt, _⟩ := isTreeChild_child_iff.mp hc; dsimp at hlt; omega
    · obtain ⟨_, rfl⟩ := isTreeChild_parent_iff.mp hp
      have he1 : (⟨s(Sum.inr w, embedCopy c parV), hy⟩ : (gluedTree r 3 n).edgeSet) =
          ⟨s(embedCopy c parV, embedCopy c leafV), gluedTree_adj_embed c hpar⟩ :=
        Subtype.ext (by dsimp only; rw [embedCopy_leaf, Sym2.eq_swap])
      exact ⟨c, by rw [he1, mkGluedSym2Labeling_embed ψ c hpar]⟩
  · rintro ⟨c, rfl⟩
    have hy : (gluedTree r 3 n).Adj (Sum.inr w) (embedCopy c parV) :=
      (gluedTree_adj _ _).mpr ⟨c, leafV, parV, (perfectTree_adj _ _).mpr (Or.inr hpar),
        embedCopy_leaf c w, rfl⟩
    have he1 : (⟨s(Sum.inr w, embedCopy c parV), hy⟩ : (gluedTree r 3 n).edgeSet) =
        ⟨s(embedCopy c parV, embedCopy c leafV), gluedTree_adj_embed c hpar⟩ :=
      Subtype.ext (by dsimp only; rw [embedCopy_leaf, Sym2.eq_swap])
    exact ⟨embedCopy c parV, hy, by rw [he1, mkGluedSym2Labeling_embed ψ c hpar]⟩

/-! ### Sharp `K_{1,3}` Counterexample and Shift Infrastructure -/

/-- The depth-1 generalized glued ternary tree $GT_{1,3}^{(1)}$ is isomorphic to the star
$K_{1,3}$ and is therefore not an AR-graph. -/
theorem not_isARGraph_gluedTree_one_three_one : ¬ IsARGraph (gluedTree 1 3 1) :=
  fun h ↦ not_isARGraph_completeBipartiteGraph_one (by decide : 2 < 3)
    (IsARGraph.of_iso (gluedTreeDepthOneIso 3 1) h)

private lemma perfectTree_degree_le_four {r : ℕ} (hr : 1 ≤ r) (v : TreeVertex r 3) :
    (perfectTree r 3).degree v ≤ 4 := by
  rcases v with ⟨d, u⟩
  by_cases hd0 : d.val = 0
  · exact (degree_perfectTree_root hr hd0 u).le.trans (by decide)
  · by_cases hdr : d.val = r
    · exact (degree_perfectTree_leaf hr hdr u).le.trans (by decide)
    · exact (degree_perfectTree_interior (Nat.pos_of_ne_zero hd0)
        (by have := d.isLt; omega) u).le

private lemma distinctSubsetSums_shift_ternary {r : ℕ} (hr : 2 ≤ r) (c : ℕ)
    (v : TreeVertex r 3) :
    DistinctSubsetSums
      ((incidentLabelFinset (perfectTree r 3)
        (mkTreeSym2Labeling ternaryLabelAt) v).image (c * ternaryEdgeCount r + ·)) := by
  have hinj : Function.Injective (@mkTreeSym2Labeling r ternaryLabelAt) := by
    intro e₁ e₂ h
    obtain ⟨u₁, v₁, huv₁, he₁⟩ := exists_directed_treeEdge e₁
    obtain ⟨u₂, v₂, huv₂, he₂⟩ := exists_directed_treeEdge e₂
    have hs₁ : e₁ = ⟨s(u₁, v₁), (perfectTree_adj u₁ v₁).mpr (Or.inl huv₁)⟩ := Subtype.ext he₁
    have hs₂ : e₂ = ⟨s(u₂, v₂), (perfectTree_adj u₂ v₂).mpr (Or.inl huv₂)⟩ := Subtype.ext he₂
    rw [hs₁, hs₂, mkTreeSym2Labeling_of_isTreeChild ternaryLabelAt huv₁,
      mkTreeSym2Labeling_of_isTreeChild ternaryLabelAt huv₂] at h
    obtain ⟨hd₁, _⟩ := (isTreeChild_def u₁ v₁).mp huv₁
    obtain ⟨hd₂, _⟩ := (isTreeChild_def u₂ v₂).mp huv₂
    have hy₁ : wordIndex v₁.2 < 3 ^ (u₁.1.val + 1) := by
      rw [← hd₁]; exact wordIndex_lt (by decide : 1 ≤ 3) v₁.2
    have hy₂ : wordIndex v₂.2 < 3 ^ (u₂.1.val + 1) := by
      rw [← hd₂]; exact wordIndex_lt (by decide : 1 ≤ 3) v₂.2
    obtain ⟨_, hy⟩ := ternaryLabelAt_inj hy₁ hy₂ h
    have hv : v₁ = v₂ := by
      rcases v₁ with ⟨dv₁, wv₁⟩; rcases v₂ with ⟨dv₂, wv₂⟩
      have hdv : dv₁ = dv₂ := Fin.ext (by dsimp at hd₁ hd₂; omega)
      subst hdv; congr 1; exact wordIndex_injective hy
    subst hv
    have hu : u₁ = u₂ := treeVertex_unique_parent huv₁ huv₂
    subst hu; exact Subtype.ext (he₁.trans he₂.symm)
  have hdss : DistinctSubsetSums
      (incidentLabelFinset (perfectTree r 3) (mkTreeSym2Labeling ternaryLabelAt) v) :=
    (isARVertex_iff_incidentLabelFinset hinj).mp (isARVertex_ternaryLabelAt hr v)
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simpa using hdss
  · refine distinctSubsetSums_shift_of_card_le_four ?_ hdss fun x hx ↦ ?_
    · rw [card_incidentLabelFinset hinj v]; exact perfectTree_degree_le_four (by omega) v
    · obtain ⟨w, hw, rfl⟩ := mem_incidentLabelFinset_iff.mp hx
      obtain ⟨u₀, v₀, huv₀, he₀⟩ := exists_directed_treeEdge ⟨s(v, w), hw⟩
      have hs : (⟨s(v, w), hw⟩ : (perfectTree r 3).edgeSet) =
          ⟨s(u₀, v₀), (perfectTree_adj u₀ v₀).mpr (Or.inl huv₀)⟩ := Subtype.ext he₀
      rw [hs, mkTreeSym2Labeling_of_isTreeChild ternaryLabelAt huv₀]
      obtain ⟨hd₀, _⟩ := (isTreeChild_def u₀ v₀).mp huv₀
      have hy₀ : wordIndex v₀.2 < 3 ^ (u₀.1.val + 1) := by
        rw [← hd₀]; exact wordIndex_lt (by decide : 1 ≤ 3) v₀.2
      exact (ternaryLabelAt_bounds_of_lt hr (by have := v₀.1.isLt; omega) hy₀).2.trans
        (Nat.le_mul_of_pos_left _ hc)

private lemma mkTreeSym2Labeling_shift {r : ℕ} (k : ℕ) (ψ₀ : ℕ → ℕ → ℕ)
    (e : (perfectTree r 3).edgeSet) :
    mkTreeSym2Labeling (fun d y ↦ k + ψ₀ d y) e = k + mkTreeSym2Labeling ψ₀ e := by
  obtain ⟨u₀, v₀, huv₀, he₀⟩ := exists_directed_treeEdge e
  have hs : e = ⟨s(u₀, v₀), (perfectTree_adj u₀ v₀).mpr (Or.inl huv₀)⟩ := Subtype.ext he₀
  rw [hs, mkTreeSym2Labeling_of_isTreeChild _ huv₀, mkTreeSym2Labeling_of_isTreeChild _ huv₀]

private lemma incidentLabelFinset_mkTreeSym2_shift {r : ℕ} (k : ℕ) (ψ₀ : ℕ → ℕ → ℕ)
    (v : TreeVertex r 3) :
    incidentLabelFinset (perfectTree r 3) (mkTreeSym2Labeling fun d y ↦ k + ψ₀ d y) v =
      (incidentLabelFinset (perfectTree r 3) (mkTreeSym2Labeling ψ₀) v).image (k + ·) := by
  ext z; simp only [mem_incidentLabelFinset_iff, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨mkTreeSym2Labeling ψ₀ ⟨s(v, w), hw⟩, ⟨w, hw, rfl⟩,
      (mkTreeSym2Labeling_shift k ψ₀ ⟨s(v, w), hw⟩).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, mkTreeSym2Labeling_shift k ψ₀ ⟨s(v, w), hw⟩⟩

/-! #### Depth `r = 1`, `n ∈ {2, 3, 4}` -/

private def gluedDepthOneVal (c a : ℕ) : ℕ :=
  if c = 0 then (if a = 0 then 1 else if a = 1 then 3 else 6)
  else if c = 1 then (if a = 0 then 2 else if a = 1 then 4 else 5)
  else if c = 2 then (if a = 0 then 7 else if a = 1 then 8 else 9)
  else (if a = 0 then 11 else if a = 1 then 10 else 12)

private lemma gluedDepthOneVal_inj {c₁ a₁ c₂ a₂ : ℕ} (hc₁ : c₁ < 4) (ha₁ : a₁ < 3)
    (hc₂ : c₂ < 4) (ha₂ : a₂ < 3) (h : gluedDepthOneVal c₁ a₁ = gluedDepthOneVal c₂ a₂) :
    c₁ = c₂ ∧ a₁ = a₂ := by
  dsimp [gluedDepthOneVal] at h; split_ifs at h <;> omega

private lemma gluedDepthOneVal_bounds {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) {c a : ℕ}
    (hc : c < n) (ha : a < 3) :
    1 ≤ gluedDepthOneVal c a ∧ gluedDepthOneVal c a ≤ 3 * n := by
  dsimp [gluedDepthOneVal]; split_ifs <;> omega

private lemma gluedDepthOneVal_row_dss {c : ℕ} (hc : c < 4) :
    DistinctSubsetSums
      ({gluedDepthOneVal c 0, gluedDepthOneVal c 1, gluedDepthOneVal c 2} : Finset ℕ) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
  · rw [show ({gluedDepthOneVal 0 0, gluedDepthOneVal 0 1, gluedDepthOneVal 0 2} : Finset ℕ) =
      {1, 3, 6} from by decide]
    exact dss_tri3 (by decide)
  · rw [show ({gluedDepthOneVal 1 0, gluedDepthOneVal 1 1, gluedDepthOneVal 1 2} : Finset ℕ) =
      {2, 4, 5} from by decide]
    exact dss_tri3 (by decide)
  · rw [show ({gluedDepthOneVal 2 0, gluedDepthOneVal 2 1, gluedDepthOneVal 2 2} : Finset ℕ) =
      {7, 8, 9} from by decide]
    exact dss_tri3 (by decide)
  · rw [show ({gluedDepthOneVal 3 0, gluedDepthOneVal 3 1, gluedDepthOneVal 3 2} : Finset ℕ) =
      {10, 11, 12} from by decide]
    exact dss_tri3 (by decide)

private lemma gluedDepthOneVal_col3_dss {a : ℕ} (ha : a < 3) :
    DistinctSubsetSums
      ({gluedDepthOneVal 0 a, gluedDepthOneVal 1 a, gluedDepthOneVal 2 a} : Finset ℕ) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
  · rw [show ({gluedDepthOneVal 0 0, gluedDepthOneVal 1 0, gluedDepthOneVal 2 0} : Finset ℕ) =
      {1, 2, 7} from by decide]
    exact dss_tri3 (by decide)
  · rw [show ({gluedDepthOneVal 0 1, gluedDepthOneVal 1 1, gluedDepthOneVal 2 1} : Finset ℕ) =
      {3, 4, 8} from by decide]
    exact dss_tri3 (by decide)
  · rw [show ({gluedDepthOneVal 0 2, gluedDepthOneVal 1 2, gluedDepthOneVal 2 2} : Finset ℕ) =
      {5, 6, 9} from by decide]
    exact dss_tri3 (by decide)

private lemma gluedDepthOneVal_col4_dss {a : ℕ} (ha : a < 3) :
    DistinctSubsetSums
      ({gluedDepthOneVal 0 a, gluedDepthOneVal 1 a, gluedDepthOneVal 2 a,
        gluedDepthOneVal 3 a} : Finset ℕ) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
  · rw [show ({gluedDepthOneVal 0 0, gluedDepthOneVal 1 0, gluedDepthOneVal 2 0,
        gluedDepthOneVal 3 0} : Finset ℕ) = {1, 2, 7, 11} from by decide]
    exact dss_quad4 (by simp only [mem_forbiddenFourthValues_iff]; decide)
  · rw [show ({gluedDepthOneVal 0 1, gluedDepthOneVal 1 1, gluedDepthOneVal 2 1,
        gluedDepthOneVal 3 1} : Finset ℕ) = {3, 4, 8, 10} from by decide]
    exact dss_quad4 (by simp only [mem_forbiddenFourthValues_iff]; decide)
  · rw [show ({gluedDepthOneVal 0 2, gluedDepthOneVal 1 2, gluedDepthOneVal 2 2,
        gluedDepthOneVal 3 2} : Finset ℕ) = {5, 6, 9, 12} from by decide]
    exact dss_quad4 (by simp only [mem_forbiddenFourthValues_iff]; decide)

private lemma isARGraph_gluedTree_one_three {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    IsARGraph (gluedTree 1 3 n) := by
  let ψ : Fin n → ℕ → ℕ → ℕ := fun c _ y ↦ gluedDepthOneVal c.val y
  have hinj : Function.Injective (@mkGluedSym2Labeling 1 n ψ) := by
    refine mkGluedSym2Labeling_injective fun c₁ d₁ hd₁ y₁ hy₁ c₂ d₂ hd₂ y₂ hy₂ h ↦ ?_
    have hd₁0 : d₁ = 0 := by omega
    have hd₂0 : d₂ = 0 := by omega
    rw [hd₁0] at hy₁ ⊢; rw [hd₂0] at hy₂ ⊢
    simp only [zero_add, pow_one] at hy₁ hy₂
    obtain ⟨hc, hy⟩ := gluedDepthOneVal_inj (by omega) hy₁ (by omega) hy₂ h
    exact ⟨Fin.ext hc, rfl, hy⟩
  rw [isARGraph_def, card_edgeFinset_gluedTree, card_edgeFinset_perfectTree_three]
  rw [show 3 * (3 ^ 1 - 1) / 2 = 3 from by decide, mul_comm]
  refine ⟨mkGluedSym2Labeling ψ,
    isARLabelingWithBound_def.mpr ⟨isARLabeling_def.mpr ⟨hinj, fun v ↦ ?_⟩, ?_⟩⟩
  · rcases v with ⟨c, ⟨d, u⟩⟩ | w
    · have hd0 : (⟨d.val, Nat.lt_succ_of_lt d.isLt⟩ : Fin 2).val = 0 := by
        have := d.isLt; dsimp; omega
      rw [isARVertex_iff_incidentLabelFinset hinj, incidentLabelFinset_gluedSym2_inl,
        incidentLabelFinset_mkTreeSym2Labeling_root (le_refl 1) (ψ c) hd0 u, image_univ_fin3]
      exact gluedDepthOneVal_row_dss (by omega)
    · have hw3 : wordIndex w < 3 := by simpa using wordIndex_lt (by decide : 1 ≤ 3) w
      rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
      · refine isARVertex_of_degree_le_two hinj (fun e ↦ ?_)
          (by rw [degree_gluedTree_inr (le_refl 1) w])
        exact (mkGluedSym2Labeling_bounds (B := 3 * 2) (fun c d hd y hy ↦ by
          have hd0 : d = 0 := by omega
          rw [hd0] at hy
          exact gluedDepthOneVal_bounds hn2 hn4 c.isLt (by simpa using hy)) e).1
      · rw [isARVertex_iff_incidentLabelFinset hinj, incidentLabelFinset_gluedSym2_inr (le_refl 1),
          image_univ_fin3]
        exact gluedDepthOneVal_col3_dss hw3
      · rw [isARVertex_iff_incidentLabelFinset hinj, incidentLabelFinset_gluedSym2_inr (le_refl 1),
          image_univ_fin4]
        exact gluedDepthOneVal_col4_dss hw3
  · exact mkGluedSym2Labeling_bounds fun c d hd y hy ↦ by
      have hd0 : d = 0 := by omega
      rw [hd0] at hy
      exact gluedDepthOneVal_bounds hn2 hn4 c.isLt (by simpa using hy)

/-! #### Depth `r ≥ 2`, `n = 2` -/

private lemma isARGraph_gluedTree_three_two {r : ℕ} (hr : 2 ≤ r) :
    IsARGraph (gluedTree r 3 2) := by
  let α := ternaryEdgeCount r
  let ψ : Fin 2 → ℕ → ℕ → ℕ := fun c d y ↦ c.val * α + ternaryLabelAt d y
  have hinj : Function.Injective (@mkGluedSym2Labeling r 2 ψ) := by
    refine mkGluedSym2Labeling_injective fun c₁ d₁ hd₁ y₁ hy₁ c₂ d₂ hd₂ y₂ hy₂ h ↦ ?_
    have hb₁ := ternaryLabelAt_bounds_of_lt hr hd₁ hy₁
    have hb₂ := ternaryLabelAt_bounds_of_lt hr hd₂ hy₂
    dsimp [ψ] at h
    have hc : c₁ = c₂ := by fin_cases c₁ <;> fin_cases c₂ <;> simp_all <;> omega
    subst hc
    obtain ⟨hd, hy⟩ := ternaryLabelAt_inj hy₁ hy₂ (by omega)
    exact ⟨rfl, hd, hy⟩
  rw [isARGraph_def, card_edgeFinset_gluedTree, card_edgeFinset_perfectTree_three,
    ← ternaryEdgeCount_def r]
  change ∃ f, IsARLabelingWithBound (gluedTree r 3 2) f (2 * α)
  refine ⟨mkGluedSym2Labeling ψ,
    isARLabelingWithBound_def.mpr ⟨isARLabeling_def.mpr ⟨hinj, fun v ↦ ?_⟩, ?_⟩⟩
  · rcases v with ⟨c, ⟨d, u⟩⟩ | w
    · rw [isARVertex_iff_incidentLabelFinset hinj, incidentLabelFinset_gluedSym2_inl,
        incidentLabelFinset_mkTreeSym2_shift (c.val * α)]
      exact distinctSubsetSums_shift_ternary hr c.val ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩
    · refine isARVertex_of_degree_le_two hinj (fun e ↦ ?_)
        (by rw [degree_gluedTree_inr (by omega : 1 ≤ r) w])
      exact (mkGluedSym2Labeling_bounds (B := 2 * α) (fun c d hd y hy ↦ by
        have hb := ternaryLabelAt_bounds_of_lt hr hd hy
        fin_cases c <;> simp [ψ, α] <;> omega) e).1
  · exact mkGluedSym2Labeling_bounds fun c d hd y hy ↦ by
      have hb := ternaryLabelAt_bounds_of_lt hr hd hy
      fin_cases c <;> simp [ψ, α] <;> omega

/-! #### Depth `r ≥ 2`, `n = 3` -/

private def gluedThree3Val (α : ℕ) (c : Fin 3) (d y : ℕ) : ℕ :=
  let k := ternaryLabelAt d y
  if c.val < 2 then c.val * α + k
  else if k = α - 1 then 3 * α
  else if k = α then 3 * α - 1
  else 2 * α + k

private lemma gluedThree3Val_bounds {r : ℕ} (hr : 2 ≤ r) (c : Fin 3) {d y : ℕ}
    (hd : d < r) (hy : y < 3 ^ (d + 1)) :
    1 ≤ gluedThree3Val (ternaryEdgeCount r) c d y ∧
      gluedThree3Val (ternaryEdgeCount r) c d y ≤ 3 * ternaryEdgeCount r := by
  have hb := ternaryLabelAt_bounds_of_lt hr hd hy
  have h12 := ternaryEdgeCount_ge_12 hr
  fin_cases c <;> simp only [gluedThree3Val] <;> split_ifs <;> omega

private lemma gluedThree3Val_inj {r : ℕ} (hr : 2 ≤ r) :
    Function.Injective (@mkGluedSym2Labeling r 3 (gluedThree3Val (ternaryEdgeCount r))) := by
  refine mkGluedSym2Labeling_injective fun c₁ d₁ hd₁ y₁ hy₁ c₂ d₂ hd₂ y₂ hy₂ h ↦ ?_
  have hb₁ := ternaryLabelAt_bounds_of_lt hr hd₁ hy₁
  have hb₂ := ternaryLabelAt_bounds_of_lt hr hd₂ hy₂
  have h12 := ternaryEdgeCount_ge_12 hr
  dsimp [gluedThree3Val] at h
  have hc : c₁ = c₂ := by
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp at h <;> (try split_ifs at h) <;> first | rfl | omega
  subst hc
  have hk : ternaryLabelAt d₁ y₁ = ternaryLabelAt d₂ y₂ := by
    fin_cases c₁ <;> dsimp at h <;> (try split_ifs at h) <;> omega
  obtain ⟨hd, hy⟩ := ternaryLabelAt_inj hy₁ hy₂ hk
  exact ⟨rfl, hd, hy⟩

private lemma ternaryLabelAt_lt_sub_one_of_depth_lt {r d y : ℕ} (hr : 3 ≤ r)
    (hd : d + 1 < r) (hy : y < 3 ^ (d + 1)) :
    ternaryLabelAt d y < ternaryEdgeCount r - 1 := by
  have hb := ternaryLabelAt_bounds hy
  have h39 := ternaryEdgeCount_ge_39 hr
  have hpow : 27 ≤ 3 ^ r :=
    (by decide : 27 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by omega) hr)
  have hsucc := ternaryEdgeCount_succ (r - 1)
  rw [Nat.sub_add_cancel (by omega)] at hsucc
  rcases Nat.lt_or_ge d 2 with hlt2 | hge2
  · have := (hb.2.1 (by omega)).2; omega
  · rcases eq_or_lt_of_le hge2 with rfl | hgt2
    · have := (hb.2.2.1 rfl).2
      have := ternaryEdgeCount_ge_120 (by omega : 4 ≤ r); omega
    · have := (hb.2.2.2 (by omega)).2
      have := ternaryEdgeCount_mono (by omega : d + 1 ≤ r - 1); omega

private lemma ternaryLabelAt_last_val {r x : ℕ} (hr3 : 3 ≤ r) (hx : x < 3 ^ (r - 1))
    (a : Fin 3) :
    (x = 3 ^ (r - 1) - 1 →
      ternaryLabelAt (r - 1) (3 * x + a.val) = ternaryEdgeCount r - 2 + a.val) ∧
    (x ≠ 3 ^ (r - 1) - 1 →
      ternaryLabelAt (r - 1) (3 * x + a.val) < ternaryEdgeCount r - 1) := by
  have hsucc := ternaryEdgeCount_succ (r - 1)
  rw [Nat.sub_add_cancel (by omega)] at hsucc
  have h3pow : 3 ^ r = 3 * 3 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
  have hpow_pos : 1 ≤ 3 ^ (r - 1) := Nat.one_le_pow (r - 1) 3 (by omega)
  have h120 : 3 < ternaryEdgeCount r := by
    have := ternaryEdgeCount_ge_39 hr3; omega
  rcases eq_or_lt_of_le hr3 with rfl | hr4
  · have h39 := ternaryEdgeCount_three
    have : x < 9 := by simpa using hx
    constructor <;> intro hx' <;> rw [ternaryLabelAt_two] <;> split_ifs <;> omega
  · constructor <;> intro hx' <;> rw [ternaryLabelAt_ge_three (by omega)] <;> omega

private lemma dss_gluedThree3_r2_d1 {x : ℕ} (hx : x < 3) :
    DistinctSubsetSums (insert (gluedThree3Val 12 2 0 x)
      (univ.image fun a : Fin 3 ↦ gluedThree3Val 12 2 1 (3 * x + a.val))) := by
  rw [image_univ_fin3]
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · have heq : insert (gluedThree3Val 12 2 0 0) {gluedThree3Val 12 2 1 (3 * 0 + (0 : Fin 3).val),
        gluedThree3Val 12 2 1 (3 * 0 + (1 : Fin 3).val),
        gluedThree3Val 12 2 1 (3 * 0 + (2 : Fin 3).val)} = ({25, 26, 28, 35} : Finset ℕ) := by
      ext z; simp [gluedThree3Val, ternaryLabelAt_zero, ternaryLabelAt_one]
    rw [heq]; exact dss_quad4 (by simp only [mem_forbiddenFourthValues_iff]; decide)
  · have heq : insert (gluedThree3Val 12 2 0 1) {gluedThree3Val 12 2 1 (3 * 1 + (0 : Fin 3).val),
        gluedThree3Val 12 2 1 (3 * 1 + (1 : Fin 3).val),
        gluedThree3Val 12 2 1 (3 * 1 + (2 : Fin 3).val)} =
        ({24 + 6, 24 + 7, 24 + 8, 24 + 3} : Finset ℕ) := by
      ext z; simp [gluedThree3Val, ternaryLabelAt_zero, ternaryLabelAt_one]; omega
    rw [heq]; exact dss_ap1_insert (by omega) (by omega)
  · have heq : insert (gluedThree3Val 12 2 0 2) {gluedThree3Val 12 2 1 (3 * 2 + (0 : Fin 3).val),
        gluedThree3Val 12 2 1 (3 * 2 + (1 : Fin 3).val),
        gluedThree3Val 12 2 1 (3 * 2 + (2 : Fin 3).val)} = ({29, 33, 34, 36} : Finset ℕ) := by
      ext z; simp [gluedThree3Val, ternaryLabelAt_zero, ternaryLabelAt_one]
    rw [heq]; exact dss_quad4 (by simp only [mem_forbiddenFourthValues_iff]; decide)

private lemma isARVertex_gluedTree_three_three_inl {r : ℕ} (hr : 2 ≤ r) (c : Fin 3)
    (d : Fin r) (u : Fin d.val → Fin 3) :
    IsARVertex (gluedTree r 3 3)
      (mkGluedSym2Labeling (gluedThree3Val (ternaryEdgeCount r)))
      (Sum.inl (c, ⟨d, u⟩)) := by
  have hinj := gluedThree3Val_inj hr
  let α := ternaryEdgeCount r
  have hα : 12 ≤ α := ternaryEdgeCount_ge_12 hr
  rw [isARVertex_iff_incidentLabelFinset hinj, incidentLabelFinset_gluedSym2_inl]
  by_cases hc2 : c.val < 2
  · have hfun : gluedThree3Val α c = fun d y ↦ c.val * α + ternaryLabelAt d y := by
      funext d' y'; dsimp [gluedThree3Val]; split_ifs; rfl
    rw [hfun, incidentLabelFinset_mkTreeSym2_shift]
    exact distinctSubsetSums_shift_ternary hr c.val ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩
  · have hc_eq : c = 2 := Fin.ext (by omega)
    subst hc_eq
    have hshift_of_lt : ∀ d' y', ternaryLabelAt d' y' < α - 1 →
        gluedThree3Val α 2 d' y' = 2 * α + ternaryLabelAt d' y' := by
      intro d' y' hlt; dsimp [gluedThree3Val]; split_ifs <;> first | rfl | omega
    rcases eq_or_lt_of_le hr with rfl | hr3
    · have h12 : ternaryEdgeCount 2 = 12 := ternaryEdgeCount_two
      rcases (by omega : d.val = 0 ∨ d.val = 1) with hd0 | hd1
      · rw [incidentLabelFinset_mkTreeSym2Labeling_root (r := 2)
          (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) (by omega) (gluedThree3Val α 2) hd0 u,
          image_univ_fin3]
        have heq : ({gluedThree3Val α 2 0 (0 : Fin 3).val, gluedThree3Val α 2 0 (1 : Fin 3).val,
            gluedThree3Val α 2 0 (2 : Fin 3).val} : Finset ℕ) = {25, 27, 29} := by
          ext z; simp [gluedThree3Val, α, h12, ternaryLabelAt_zero]
        rw [heq]; exact distinctSubsetSums_of_card_le_three_of_odd (by decide) (by decide)
      · have hxu : wordIndex u < 3 := by
          have := wordIndex_lt (by decide : 1 ≤ 3) u
          exact lt_of_lt_of_eq this (by rw [hd1, pow_one])
        rw [incidentLabelFinset_mkTreeSym2Labeling_interior (r := 2)
          (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) (gluedThree3Val α 2)
          (by dsimp; omega) (by dsimp; omega) u]
        dsimp only
        have h1 : gluedThree3Val α 2 (d.val - 1) (wordIndex u) =
            gluedThree3Val 12 2 0 (wordIndex u) := by
          rw [show d.val - 1 = 0 by omega]; simp [α, h12]
        have h2 : gluedThree3Val α 2 d.val = gluedThree3Val 12 2 1 := by
          rw [show α = 12 from h12]; exact congrArg (gluedThree3Val 12 2) hd1
        rw [h1, h2]
        exact dss_gluedThree3_r2_d1 hxu
    · have hshift : incidentLabelFinset (perfectTree r 3)
          (mkTreeSym2Labeling (gluedThree3Val α 2))
          ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩ =
          (incidentLabelFinset (perfectTree r 3) (mkTreeSym2Labeling ternaryLabelAt)
            ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩).image (2 * α + ·) := by
        by_cases hd0 : d.val = 0
        · rw [incidentLabelFinset_mkTreeSym2Labeling_root (r := r)
              (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) (by omega) (gluedThree3Val α 2) hd0 u,
            incidentLabelFinset_mkTreeSym2Labeling_root (r := r)
              (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) (by omega) ternaryLabelAt hd0 u,
            image_image]
          congr 1; funext a
          exact hshift_of_lt 0 a.val
            (ternaryLabelAt_lt_sub_one_of_depth_lt hr3 (by omega) (by simp))
        · have hd_pos : 0 < d.val := Nat.pos_of_ne_zero hd0
          rw [incidentLabelFinset_mkTreeSym2Labeling_interior
              (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) (gluedThree3Val α 2) hd_pos d.isLt u,
            incidentLabelFinset_mkTreeSym2Labeling_interior
              (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) ternaryLabelAt hd_pos d.isLt u,
            image_insert, image_image]
          have hp_lt : ternaryLabelAt (d.val - 1) (wordIndex u) < α - 1 :=
            ternaryLabelAt_lt_sub_one_of_depth_lt hr3 (by omega)
              (by rw [Nat.sub_add_cancel hd_pos]; exact wordIndex_lt (by decide : 1 ≤ 3) u)
          rw [hshift_of_lt _ _ hp_lt]
          by_cases hlast : d.val + 1 < r
          · congr 2; funext a
            exact hshift_of_lt d.val (3 * wordIndex u + a.val)
              (ternaryLabelAt_lt_sub_one_of_depth_lt hr3 hlast (by
                have := wordIndex_lt (by decide : 1 ≤ 3) u; have := a.isLt
                rw [pow_succ']; omega))
          · have hdr1 : d.val = r - 1 := by have := d.isLt; omega
            have hxu : wordIndex u < 3 ^ (r - 1) :=
              lt_of_lt_of_eq (wordIndex_lt (by decide : 1 ≤ 3) u) (congrArg (3 ^ ·) hdr1)
            have hval := fun a ↦ ternaryLabelAt_last_val hr3 hxu a
            by_cases hxlast : wordIndex u = 3 ^ (r - 1) - 1
            · have himg : (univ.image fun a : Fin 3 ↦
                  gluedThree3Val α 2 d.val (3 * wordIndex u + a.val)) =
                  univ.image fun a : Fin 3 ↦
                    2 * α + ternaryLabelAt d.val (3 * wordIndex u + a.val) := by
                rw [congrArg (gluedThree3Val α 2) hdr1, congrArg ternaryLabelAt hdr1,
                  image_univ_fin3, image_univ_fin3]
                simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
                have ha0 : ternaryLabelAt (r - 1) (3 * wordIndex u + 0) = α - 2 := by
                  simpa [α] using (hval 0).1 hxlast
                have ha1 : ternaryLabelAt (r - 1) (3 * wordIndex u + 1) = α - 1 := by
                  have h := (hval 1).1 hxlast
                  simp only [Fin.val_one] at h
                  dsimp [α]; omega
                have ha2 : ternaryLabelAt (r - 1) (3 * wordIndex u + 2) = α := by
                  have h := (hval 2).1 hxlast
                  simp only [Fin.val_two] at h
                  dsimp [α]; omega
                have hg0 : gluedThree3Val α 2 (r - 1) (3 * wordIndex u + 0) =
                    2 * α + (α - 2) := by
                  have ha0' : ternaryLabelAt (r - 1) (3 * wordIndex u) = α - 2 := by simpa using ha0
                  dsimp [gluedThree3Val]; rw [ha0']; split_ifs <;> first | rfl | omega
                have hg1 : gluedThree3Val α 2 (r - 1) (3 * wordIndex u + 1) = 3 * α := by
                  dsimp [gluedThree3Val]; rw [ha1]; split_ifs <;> first | rfl | omega
                have hg2 : gluedThree3Val α 2 (r - 1) (3 * wordIndex u + 2) = 3 * α - 1 := by
                  dsimp [gluedThree3Val]; rw [ha2]; split_ifs <;> first | rfl | omega
                rw [ha0, ha1, ha2, hg0, hg1, hg2]
                ext z; simp only [mem_insert, mem_singleton]; omega
              rw [himg]; rfl
            · congr 2; funext a; apply hshift_of_lt
              rw [congrArg ternaryLabelAt hdr1]; exact (hval a).2 hxlast
      rw [hshift]
      exact distinctSubsetSums_shift_ternary hr 2 ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩

private lemma isARGraph_gluedTree_three_three {r : ℕ} (hr : 2 ≤ r) :
    IsARGraph (gluedTree r 3 3) := by
  have hinj := gluedThree3Val_inj hr
  let α := ternaryEdgeCount r
  have hα : 12 ≤ α := ternaryEdgeCount_ge_12 hr
  rw [isARGraph_def, card_edgeFinset_gluedTree, card_edgeFinset_perfectTree_three,
    ← ternaryEdgeCount_def r]
  refine ⟨mkGluedSym2Labeling (gluedThree3Val α),
    isARLabelingWithBound_def.mpr ⟨isARLabeling_def.mpr ⟨hinj, fun v ↦ ?_⟩, ?_⟩⟩
  · rcases v with ⟨c, ⟨d, u⟩⟩ | w
    · exact isARVertex_gluedTree_three_three_inl hr c d u
    · rw [isARVertex_iff_incidentLabelFinset hinj,
        incidentLabelFinset_gluedSym2_inr (by omega : 1 ≤ r), image_univ_fin3]
      let k := ternaryLabelAt (r - 1) (wordIndex w)
      have hwlt : wordIndex w < 3 ^ ((r - 1) + 1) := by
        rw [Nat.sub_add_cancel (by omega)]; exact wordIndex_lt (by decide : 1 ≤ 3) w
      have hk : 1 ≤ k ∧ k ≤ α := ternaryLabelAt_bounds_of_lt hr (by omega) hwlt
      by_cases hka : k = α
      · have heq : ({gluedThree3Val α 0 (r - 1) (wordIndex w),
            gluedThree3Val α 1 (r - 1) (wordIndex w),
            gluedThree3Val α 2 (r - 1) (wordIndex w)} : Finset ℕ) =
            {α, 2 * α, 3 * α - 1} := by
          dsimp [gluedThree3Val, k] at hka ⊢; rw [hka]; split_ifs <;>
            (ext z; simp; omega)
        rw [heq]; exact dss_tri3 (by omega)
      · by_cases hka1 : k = α - 1
        · have heq : ({gluedThree3Val α 0 (r - 1) (wordIndex w),
              gluedThree3Val α 1 (r - 1) (wordIndex w),
              gluedThree3Val α 2 (r - 1) (wordIndex w)} : Finset ℕ) =
              {α - 1, 2 * α - 1, 3 * α} := by
            dsimp [gluedThree3Val, k] at hka1 ⊢; rw [hka1]; split_ifs <;>
              (ext z; simp; omega)
          rw [heq]; exact dss_tri3 (by omega)
        · have h0 : gluedThree3Val α 0 (r - 1) (wordIndex w) = k := by
            dsimp [gluedThree3Val, k]; simp
          have h1 : gluedThree3Val α 1 (r - 1) (wordIndex w) = α + k := by
            dsimp [gluedThree3Val, k]; simp [one_mul]
          have h2 : gluedThree3Val α 2 (r - 1) (wordIndex w) = 2 * α + k := by
            dsimp [gluedThree3Val, k] at hka hka1 ⊢; split_ifs; rfl
          rw [h0, h1, h2]; exact dss_tri3 (by omega)
  · exact mkGluedSym2Labeling_bounds fun c d hd y hy ↦ gluedThree3Val_bounds hr c hd hy

/-! #### Depth `r ≥ 2`, `n = 4` -/

private lemma dss_consec_triple_four {α β : ℕ} (hα : 12 ≤ α) (hβ_lo : 6 ≤ β)
    (hβ_hi : β ≤ α) (hβ_ne : β ≠ α - 1) :
    DistinctSubsetSums ({β - 2, α + β - 1, 2 * α + β, 3 * α + β - 1} : Finset ℕ) ∧
      DistinctSubsetSums ({β - 1, α + β - 2, 2 * α + β - 2, 3 * α + β - 2} : Finset ℕ) ∧
      DistinctSubsetSums ({β, α + β, 2 * α + β - 1, 3 * α + β} : Finset ℕ) :=
  ⟨dss_quad4 (by rw [mem_forbiddenFourthValues_iff]; omega),
   dss_quad4 (by rw [mem_forbiddenFourthValues_iff]; omega),
   dss_quad4 (by rw [mem_forbiddenFourthValues_iff]; omega)⟩

private def tri3 (x₀ x₁ x₂ : Fin 3) (a : Fin 3) : Fin 3 :=
  if a.val = 0 then x₀ else if a.val = 1 then x₁ else x₂

private def quad4 (f₀ f₁ f₂ f₃ : Fin 3 → Fin 3) (c : Fin 4) : Fin 3 → Fin 3 :=
  if c.val = 0 then f₀ else if c.val = 1 then f₁ else if c.val = 2 then f₂ else f₃

private def consecTriplePerm : Fin 4 → Fin 3 → Fin 3 :=
  quad4 id (tri3 1 0 2) (tri3 2 0 1) (tri3 1 0 2)

private def gluedFourPerm (r x : ℕ) : Fin 4 → Fin 3 → Fin 3 :=
  if r = 2 then
    if x = 0 then quad4 id (tri3 1 2 0) (tri3 2 0 1) (tri3 2 1 0)
    else if x = 1 then consecTriplePerm
    else quad4 id (tri3 1 2 0) (tri3 2 1 0) id
  else if r = 3 then
    if x < 2 then quad4 id id id (tri3 1 2 0)
    else consecTriplePerm
  else consecTriplePerm

private lemma consecTriplePerm_bijective (c : Fin 4) :
    Function.Bijective (consecTriplePerm c) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ h ↦ ?_, rfl⟩
  fin_cases c <;> fin_cases a₁ <;> fin_cases a₂ <;>
    simp_all [consecTriplePerm, quad4, tri3]

private lemma gluedFourPerm_bijective (r x : ℕ) (c : Fin 4) :
    Function.Bijective (gluedFourPerm r x c) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ h ↦ ?_, rfl⟩
  by_cases hr2 : r = 2
  · by_cases hx0 : x = 0
    · fin_cases c <;> fin_cases a₁ <;> fin_cases a₂ <;>
        simp_all [gluedFourPerm, quad4, tri3]
    · by_cases hx1 : x = 1
      · simp only [gluedFourPerm, hr2, ↓reduceIte, hx1] at h
        exact (consecTriplePerm_bijective c).1 h
      · fin_cases c <;> fin_cases a₁ <;> fin_cases a₂ <;>
          simp_all [gluedFourPerm, quad4, tri3]
  · by_cases hr3 : r = 3
    · by_cases hx2 : x < 2
      · fin_cases c <;> fin_cases a₁ <;> fin_cases a₂ <;>
          simp_all [gluedFourPerm, quad4, tri3]
      · simp only [gluedFourPerm, ↓reduceIte, hr3, hx2] at h
        exact (consecTriplePerm_bijective c).1 h
    · simp only [gluedFourPerm, hr2, ↓reduceIte, hr3] at h
      exact (consecTriplePerm_bijective c).1 h

private def gluedFourIdx (r : ℕ) (c : Fin 4) (d y : ℕ) : ℕ :=
  if d + 1 < r then y
  else 3 * (y / 3) + (gluedFourPerm r (y / 3) c ⟨y % 3, Nat.mod_lt y (by omega)⟩).val

private def gluedFourVal (r : ℕ) (c : Fin 4) (d y : ℕ) : ℕ :=
  c.val * ternaryEdgeCount r + ternaryLabelAt d (gluedFourIdx r c d y)

private lemma gluedFourIdx_lt {r : ℕ} (c : Fin 4) {d y : ℕ} (hy : y < 3 ^ (d + 1)) :
    gluedFourIdx r c d y < 3 ^ (d + 1) := by
  dsimp [gluedFourIdx]; split_ifs
  · exact hy
  · have := (gluedFourPerm r (y / 3) c ⟨y % 3, Nat.mod_lt y (by omega)⟩).isLt
    have : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    have : y / 3 < 3 ^ d := Nat.div_lt_of_lt_mul (by omega)
    omega

private lemma gluedFourIdx_inj {r : ℕ} (c : Fin 4) {d y₁ y₂ : ℕ}
    (h : gluedFourIdx r c d y₁ = gluedFourIdx r c d y₂) : y₁ = y₂ := by
  dsimp [gluedFourIdx] at h; split_ifs at h
  · exact h
  · have := (gluedFourPerm r (y₁ / 3) c ⟨y₁ % 3, Nat.mod_lt y₁ (by omega)⟩).isLt
    have := (gluedFourPerm r (y₂ / 3) c ⟨y₂ % 3, Nat.mod_lt y₂ (by omega)⟩).isLt
    have hdiv : y₁ / 3 = y₂ / 3 := by omega
    rw [← hdiv] at h
    have hperm : gluedFourPerm r (y₁ / 3) c ⟨y₁ % 3, Nat.mod_lt y₁ (by omega)⟩ =
        gluedFourPerm r (y₁ / 3) c ⟨y₂ % 3, Nat.mod_lt y₂ (by omega)⟩ :=
      Fin.ext (by omega)
    have hmod : y₁ % 3 = y₂ % 3 :=
      congrArg Fin.val ((gluedFourPerm_bijective r (y₁ / 3) c).1 hperm)
    omega

private lemma gluedFourIdx_snoc {r : ℕ} (c : Fin 4) (d x : ℕ) (hd : ¬ (d + 1 < r)) (a : Fin 3) :
    gluedFourIdx r c d (3 * x + a.val) = 3 * x + (gluedFourPerm r x c a).val := by
  dsimp [gluedFourIdx]; split_ifs
  have ha := a.isLt
  have hdiv : (3 * x + a.val) / 3 = x := by omega
  have hmod : (3 * x + a.val) % 3 = a.val := by omega
  simp only [hdiv, hmod]

private lemma gluedFourVal_bounds {r : ℕ} (hr : 2 ≤ r) (c : Fin 4) {d y : ℕ} (hd : d < r)
    (hy : y < 3 ^ (d + 1)) :
    1 ≤ gluedFourVal r c d y ∧ gluedFourVal r c d y ≤ 4 * ternaryEdgeCount r := by
  have hb := ternaryLabelAt_bounds_of_lt hr hd (gluedFourIdx_lt (r := r) c hy)
  have hmul : (c.val + 1) * ternaryEdgeCount r ≤ 4 * ternaryEdgeCount r :=
    Nat.mul_le_mul_right _ c.isLt
  have hadd : (c.val + 1) * ternaryEdgeCount r =
      c.val * ternaryEdgeCount r + ternaryEdgeCount r := by ring
  dsimp [gluedFourVal]; omega

private lemma gluedFourVal_inj {r : ℕ} (hr : 2 ≤ r) :
    Function.Injective (@mkGluedSym2Labeling r 4 (gluedFourVal r)) := by
  refine mkGluedSym2Labeling_injective fun c₁ d₁ hd₁ y₁ hy₁ c₂ d₂ hd₂ y₂ hy₂ h ↦ ?_
  have hb₁ := ternaryLabelAt_bounds_of_lt hr hd₁ (gluedFourIdx_lt (r := r) c₁ hy₁)
  have hb₂ := ternaryLabelAt_bounds_of_lt hr hd₂ (gluedFourIdx_lt (r := r) c₂ hy₂)
  dsimp [gluedFourVal] at h
  have hc : c₁ = c₂ := by fin_cases c₁ <;> fin_cases c₂ <;> simp_all <;> omega
  subst hc
  obtain ⟨hd, hidx⟩ := ternaryLabelAt_inj (gluedFourIdx_lt (r := r) c₁ hy₁)
    (gluedFourIdx_lt (r := r) c₁ hy₂) (by omega)
  subst hd
  exact ⟨rfl, rfl, gluedFourIdx_inj c₁ hidx⟩

private lemma gluedFour_inl_eq_shift {r : ℕ} (hr : 2 ≤ r) (c : Fin 4) (d : Fin r)
    (u : Fin d.val → Fin 3) :
    incidentLabelFinset (perfectTree r 3) (mkTreeSym2Labeling (gluedFourVal r c))
      ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩ =
      (incidentLabelFinset (perfectTree r 3) (mkTreeSym2Labeling ternaryLabelAt)
        ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩).image (c.val * ternaryEdgeCount r + ·) := by
  by_cases hlast : d.val + 1 < r
  · have hfun : ∀ d' < d.val + 1, ∀ y',
        gluedFourVal r c d' y' = c.val * ternaryEdgeCount r + ternaryLabelAt d' y' := by
      intro d' hd' y'; dsimp [gluedFourVal, gluedFourIdx]; split_ifs <;> first | rfl | omega
    by_cases hd0 : d.val = 0
    · rw [incidentLabelFinset_mkTreeSym2Labeling_root (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩)
          (by omega) (gluedFourVal r c) hd0 u,
        incidentLabelFinset_mkTreeSym2Labeling_root (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩)
          (by omega) ternaryLabelAt hd0 u,
        image_image]
      congr 1; funext a; exact hfun 0 (by omega) a.val
    · have hd_pos : 0 < d.val := Nat.pos_of_ne_zero hd0
      rw [incidentLabelFinset_mkTreeSym2Labeling_interior
          (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) (gluedFourVal r c) hd_pos d.isLt u,
        incidentLabelFinset_mkTreeSym2Labeling_interior
          (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) ternaryLabelAt hd_pos d.isLt u,
        image_insert, image_image, hfun (d.val - 1) (by omega) (wordIndex u)]
      congr 2; funext a; exact hfun d.val (by omega) (3 * wordIndex u + a.val)
  · have himg_eq : (univ.image fun a : Fin 3 ↦
        gluedFourVal r c d.val (3 * wordIndex u + a.val)) =
        (univ.image fun a : Fin 3 ↦
          ternaryLabelAt d.val (3 * wordIndex u + a.val)).image
            (c.val * ternaryEdgeCount r + ·) := by
      rw [image_image]; ext z
      simp only [gluedFourVal, gluedFourIdx_snoc c d.val (wordIndex u) hlast,
        mem_image, mem_univ, true_and]
      exact ⟨fun ⟨a, h⟩ ↦ ⟨gluedFourPerm r (wordIndex u) c a, h⟩, fun ⟨b, h⟩ ↦ by
        obtain ⟨a, ha⟩ := (gluedFourPerm_bijective r (wordIndex u) c).2 b; exact ⟨a, ha ▸ h⟩⟩
    have hd_pos : 0 < d.val := by have := d.isLt; omega
    rw [incidentLabelFinset_mkTreeSym2Labeling_interior
        (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) (gluedFourVal r c) hd_pos d.isLt u,
      incidentLabelFinset_mkTreeSym2Labeling_interior
        (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) ternaryLabelAt hd_pos d.isLt u,
      image_insert]
    have hpar_eq : gluedFourVal r c (d.val - 1) (wordIndex u) =
        c.val * ternaryEdgeCount r + ternaryLabelAt (d.val - 1) (wordIndex u) := by
      dsimp [gluedFourVal, gluedFourIdx]; split_ifs <;> first | rfl | omega
    rw [hpar_eq, himg_eq]

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma isARVertex_gluedTree_three_four_inr {r : ℕ} (hr : 2 ≤ r) (w : Fin r → Fin 3) :
    IsARVertex (gluedTree r 3 4) (mkGluedSym2Labeling (gluedFourVal r)) (Sum.inr w) := by
  have hinj := gluedFourVal_inj hr
  rw [isARVertex_iff_incidentLabelFinset hinj,
    incidentLabelFinset_gluedSym2_inr (by omega : 1 ≤ r), image_univ_fin4]
  let w' : Fin ((r - 1) + 1) → Fin 3 := fun i ↦ w ⟨i.val, by omega⟩
  have hword_w : wordIndex w = 3 * wordIndex (Fin.init w') + (w' (Fin.last (r - 1))).val := by
    have hc := wordIndex_congr (Nat.sub_add_cancel (by omega : 1 ≤ r)).symm (w₁ := w) (w₂ := w')
      fun _ ↦ rfl
    rw [hc, wordIndex_succ w']
  let x := wordIndex (Fin.init w')
  let a := w' (Fin.last (r - 1))
  have hxu : x < 3 ^ (r - 1) := wordIndex_lt (by decide : 1 ≤ 3) (Fin.init w')
  have hval_c : ∀ c : Fin 4, gluedFourVal r c (r - 1) (wordIndex w) =
      c.val * ternaryEdgeCount r +
        ternaryLabelAt (r - 1) (3 * x + (gluedFourPerm r x c a).val) := by
    intro c; dsimp [gluedFourVal]; rw [hword_w, gluedFourIdx_snoc c (r - 1) x (by omega) a]
  have hconsec_dss : ∀ α β : ℕ, 12 ≤ α → 6 ≤ β → β ≤ α → β ≠ α - 1 →
      (∀ c : Fin 4, gluedFourVal r c (r - 1) (wordIndex w) =
        c.val * α + (β - 2 + (consecTriplePerm c a).val)) →
      DistinctSubsetSums
        ({gluedFourVal r 0 (r - 1) (wordIndex w), gluedFourVal r 1 (r - 1) (wordIndex w),
          gluedFourVal r 2 (r - 1) (wordIndex w),
          gluedFourVal r 3 (r - 1) (wordIndex w)} : Finset ℕ) := by
    intro α β hα hβ_lo hβ_hi hβ_ne hcval
    have ⟨hd0, hd1, hd2⟩ := dss_consec_triple_four hα hβ_lo hβ_hi hβ_ne
    rw [hcval 0, hcval 1, hcval 2, hcval 3]
    rcases fin3_cases a with ha | ha | ha <;> rw [ha]
    · rw [show ({(0 : Fin 4).val * α + (β - 2 + (consecTriplePerm 0 0).val),
          (1 : Fin 4).val * α + (β - 2 + (consecTriplePerm 1 0).val),
          (2 : Fin 4).val * α + (β - 2 + (consecTriplePerm 2 0).val),
          (3 : Fin 4).val * α + (β - 2 + (consecTriplePerm 3 0).val)} : Finset ℕ) =
          {β - 2, α + β - 1, 2 * α + β, 3 * α + β - 1} by
        have h0 : (consecTriplePerm 0 0).val = 0 := by decide
        have h1 : (consecTriplePerm 1 0).val = 1 := by decide
        have h2 : (consecTriplePerm 2 0).val = 2 := by decide
        have h3 : (consecTriplePerm 3 0).val = 1 := by decide
        rw [h0, h1, h2, h3]
        ext z; simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, mem_insert,
          mem_singleton]; omega]
      exact hd0
    · rw [show ({(0 : Fin 4).val * α + (β - 2 + (consecTriplePerm 0 1).val),
          (1 : Fin 4).val * α + (β - 2 + (consecTriplePerm 1 1).val),
          (2 : Fin 4).val * α + (β - 2 + (consecTriplePerm 2 1).val),
          (3 : Fin 4).val * α + (β - 2 + (consecTriplePerm 3 1).val)} : Finset ℕ) =
          {β - 1, α + β - 2, 2 * α + β - 2, 3 * α + β - 2} by
        have h0 : (consecTriplePerm 0 1).val = 1 := by decide
        have h1 : (consecTriplePerm 1 1).val = 0 := by decide
        have h2 : (consecTriplePerm 2 1).val = 0 := by decide
        have h3 : (consecTriplePerm 3 1).val = 0 := by decide
        rw [h0, h1, h2, h3]
        ext z; simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, mem_insert,
          mem_singleton]; omega]
      exact hd1
    · rw [show ({(0 : Fin 4).val * α + (β - 2 + (consecTriplePerm 0 2).val),
          (1 : Fin 4).val * α + (β - 2 + (consecTriplePerm 1 2).val),
          (2 : Fin 4).val * α + (β - 2 + (consecTriplePerm 2 2).val),
          (3 : Fin 4).val * α + (β - 2 + (consecTriplePerm 3 2).val)} : Finset ℕ) =
          {β, α + β, 2 * α + β - 1, 3 * α + β} by
        have h0 : (consecTriplePerm 0 2).val = 2 := by decide
        have h1 : (consecTriplePerm 1 2).val = 2 := by decide
        have h2 : (consecTriplePerm 2 2).val = 1 := by decide
        have h3 : (consecTriplePerm 3 2).val = 2 := by decide
        rw [h0, h1, h2, h3]
        ext z; simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, mem_insert,
          mem_singleton]; omega]
      exact hd2
  rcases eq_or_lt_of_le hr with rfl | hr3
  · have hx3 : x < 3 := by simpa using hxu
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with hx0 | hx1 | hx2
    · rw [hval_c 0, hval_c 1, hval_c 2, hval_c 3, hx0, ternaryEdgeCount_two]
      rcases fin3_cases a with ha | ha | ha <;> rw [ha] <;>
        · refine dss_quad4 ?_
          simp only [gluedFourPerm, quad4, tri3, ternaryLabelAt_one, Fin.isValue,
            Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_mul, Nat.add_one_sub_one, mul_zero,
            zero_add, Nat.one_mod, one_mul, Nat.reduceMod, Nat.reduceMul, Nat.mod_succ,
            ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
            mem_forbiddenFourthValues_iff]
          decide
    · refine hconsec_dss 12 8 (le_refl 12) (by omega) (by omega) (by omega) fun c ↦ ?_
      rw [hval_c c, ternaryEdgeCount_two, hx1]
      have hp1 : gluedFourPerm 2 1 c a = consecTriplePerm c a := rfl
      rw [hp1]
      rcases fin3_cases a with ha | ha | ha <;> rw [ha] <;>
        fin_cases c <;> simp [consecTriplePerm, quad4, tri3, ternaryLabelAt_one]
    · rw [hval_c 0, hval_c 1, hval_c 2, hval_c 3, hx2, ternaryEdgeCount_two]
      rcases fin3_cases a with ha | ha | ha <;> rw [ha] <;>
        · refine dss_quad4 ?_
          simp only [gluedFourPerm, quad4, tri3, ternaryLabelAt_one, Fin.isValue,
            Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_mul, Nat.add_one_sub_one, Nat.reduceMul,
            zero_add, Nat.one_mod, one_mul, Nat.reduceMod, Nat.mod_succ,
            ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
            mem_forbiddenFourthValues_iff]
          decide
  · rcases eq_or_lt_of_le (by omega : 3 ≤ r) with rfl | hr4
    · have hx9 : x < 9 := by simpa using hxu
      by_cases hx2 : x < 2
      · rw [hval_c 0, hval_c 1, hval_c 2, hval_c 3, ternaryEdgeCount_three]
        rcases (by omega : x = 0 ∨ x = 1) with hx' | hx' <;> rw [hx'] <;>
          (rcases fin3_cases a with ha | ha | ha <;> rw [ha] <;>
            · refine dss_quad4 ?_
              simp only [gluedFourPerm, quad4, tri3, ternaryLabelAt_two, Fin.isValue,
                Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_mul, Nat.add_one_sub_one, mul_zero,
                mul_one, zero_add, Nat.one_mod, one_mul, Nat.reduceMod, Nat.reduceMul,
                Nat.mod_succ, ↓reduceIte, OfNat.ofNat_ne_zero,
                Nat.reduceEqDiff, Nat.reduceLT, mem_forbiddenFourthValues_iff]
              decide)
      · refine hconsec_dss 39 (15 + 3 * x) (by omega) (by omega) (by omega) (by omega) fun c ↦ ?_
        rw [hval_c c, ternaryEdgeCount_three]
        have hp : gluedFourPerm 3 x c a = consecTriplePerm c a := by
          dsimp [gluedFourPerm]; split_ifs; rfl
        rw [hp]
        have hge6 : 6 ≤ 3 * x + (consecTriplePerm c a).val := by omega
        rw [ternaryLabelAt_two]; split_ifs <;> omega
    · have hα : 120 ≤ ternaryEdgeCount r := ternaryEdgeCount_ge_120 hr4
      have hα_prev : 39 ≤ ternaryEdgeCount (r - 1) := ternaryEdgeCount_ge_39 (by omega)
      have hsucc := ternaryEdgeCount_succ (r - 1)
      rw [Nat.sub_add_cancel (by omega)] at hsucc
      have h3pow : 3 ^ r = 3 * 3 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
      have hdvd_prev := three_dvd_ternaryEdgeCount (r - 1)
      have hdvd_curr := three_dvd_ternaryEdgeCount r
      let β := ternaryEdgeCount (r - 1) + 3 * (x + 1)
      have hβ_ne : β ≠ ternaryEdgeCount r - 1 := by
        rcases hdvd_prev with ⟨q₁, hq₁⟩; rcases hdvd_curr with ⟨q₂, hq₂⟩; dsimp [β]; omega
      refine hconsec_dss (ternaryEdgeCount r) β (by omega) (by omega) (by omega) hβ_ne fun c ↦ ?_
      rw [hval_c c]
      have hp : gluedFourPerm r x c a = consecTriplePerm c a := by
        dsimp [gluedFourPerm]; split_ifs <;> first | rfl | omega
      rw [hp, ternaryLabelAt_ge_three (by omega)]
      dsimp [β]; omega

private lemma isARGraph_gluedTree_three_four {r : ℕ} (hr : 2 ≤ r) :
    IsARGraph (gluedTree r 3 4) := by
  have hinj := gluedFourVal_inj hr
  rw [isARGraph_def, card_edgeFinset_gluedTree, card_edgeFinset_perfectTree_three,
    ← ternaryEdgeCount_def r]
  refine ⟨mkGluedSym2Labeling (gluedFourVal r),
    isARLabelingWithBound_def.mpr ⟨isARLabeling_def.mpr ⟨hinj, fun v ↦ ?_⟩, ?_⟩⟩
  · rcases v with ⟨c, ⟨d, u⟩⟩ | w
    · rw [isARVertex_iff_incidentLabelFinset hinj, incidentLabelFinset_gluedSym2_inl,
        gluedFour_inl_eq_shift hr c d u]
      exact distinctSubsetSums_shift_ternary hr c.val ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩
    · exact isARVertex_gluedTree_three_four_inr hr w
  · exact mkGluedSym2Labeling_bounds fun c d hd y hy ↦ gluedFourVal_bounds hr c hd hy

/-- Every generalized glued ternary tree $GT_{r,3}^{(n)}$ with `1 ≤ r` and `2 ≤ n ≤ 4` is an
AR-graph. -/
theorem isARGraph_gluedTree_three {r n : ℕ} (hr : 1 ≤ r) (hn_low : 2 ≤ n) (hn_high : n ≤ 4) :
    IsARGraph (gluedTree r 3 n) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact isARGraph_gluedTree_one_three hn_low hn_high
  · rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
    · exact isARGraph_gluedTree_three_two hr2
    · exact isARGraph_gluedTree_three_three hr2
    · exact isARGraph_gluedTree_three_four hr2

/-- Every generalized glued ternary tree $GT_{r,3}^{(n)}$ with `n ≤ 4` and `(r, n) ≠ (1, 1)` is
an AR-graph. -/
theorem isARGraph_gluedTree_three_of_ne_one_one {r n : ℕ} (hn : n ≤ 4)
    (hne : ¬ (r = 1 ∧ n = 1)) : IsARGraph (gluedTree r 3 n) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact isARGraph_of_card_edgeFinset_eq_zero (gluedTree 0 3 n) (by simp)
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact isARGraph_of_card_edgeFinset_eq_zero (gluedTree r 3 0) (by simp)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with rfl | hn2
      · exact IsARGraph.of_iso (gluedTreeOneIso r 3).symm (isARGraph_perfectTree_three (by omega))
      · exact isARGraph_gluedTree_three hr hn2 hn

/-- For `n ≤ 4`, the generalized glued ternary tree $GT_{r,3}^{(n)}$ is an AR-graph if and only
if `¬ (r = 1 ∧ n = 1)`. -/
theorem isARGraph_gluedTree_three_iff {r n : ℕ} (hn : n ≤ 4) :
    IsARGraph (gluedTree r 3 n) ↔ ¬ (r = 1 ∧ n = 1) :=
  ⟨fun h ⟨hr1, hn1⟩ ↦ by subst hr1; subst hn1; exact not_isARGraph_gluedTree_one_three_one h,
    isARGraph_gluedTree_three_of_ne_one_one hn⟩

end Papers.arxiv_2502_11760
