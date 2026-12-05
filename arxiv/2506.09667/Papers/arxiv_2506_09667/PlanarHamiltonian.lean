module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Goedgebeur, Jorik Jooken, Michiel
   Provoost, Carol T. Zamfirescu, "On a conjecture of Faudree and Schelp", arXiv:2506.09667,
   https://arxiv.org/abs/2506.09667v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09667.Families
public import Papers.arxiv_2506_09667.PlanarDrawing

import Mathlib.Tactic.FinCases
import Papers.arxiv_2506_09667.PlanarHamiltonianInfra
import Papers.arxiv_2506_09667.PlanarHamiltonianOuter
import Papers.arxiv_2506_09667.PlanarHamiltonianParts
import Papers.arxiv_2506_09667.PlanarLengths

/-!
# Hamiltonian-Connectedness of $H_k$ and Theorem 1 (`arXiv:2506.09667`)

This module formalizes Lemma 2 and Theorem 1 of
Jan Goedgebeur, Jorik Jooken, Michiel Provoost, and Carol T. Zamfirescu,
*On a conjecture of Faudree and Schelp* (`arXiv:2506.09667v1`), proving under standard Lean
axioms that every `HGraph k` is Hamiltonian-connected, cubic, topologically planar, and fails
$\mathfrak{P}_i$ for all even `4 ≤ i ≤ 10 + 4 * k`.

## Main declarations

* `Papers.arxiv_2506_09667.isHamiltonianConnected_hGraph_succ`,
  `Papers.arxiv_2506_09667.isHamiltonianConnected_hGraph`: Lemma 2.
* `Papers.arxiv_2506_09667.not_hasPathOfOrder_even_hGraph`,
  `Papers.arxiv_2506_09667.not_faudreeSchelpConjectureFor_hGraph`,
  `Papers.arxiv_2506_09667.hGraph_theorem1_properties`,
  `Papers.arxiv_2506_09667.theorem1_hFamily`: Theorem 1.

## Source correspondence

* Section 2.1, Lemma 2 (`\label{lem:HamConnH}`, `revision.tex:353-530`):
  `isHamiltonianConnected_hGraph_succ`, `isHamiltonianConnected_hGraph`.
* Section 2.1, Theorem 1 (`\label{thm:HFamily}`, `revision.tex:589-592`):
  `not_hasPathOfOrder_even_hGraph`, `not_faudreeSchelpConjectureFor_hGraph`,
  `hGraph_theorem1_properties`, `theorem1_hFamily`.

## Formalization Notes

* Section 2.1, proof of Lemma 2, Case 2 (`revision.tex:417`, third formula,
  `arXiv:2506.09667v1`): the displayed path `b'c'c''b''a''a'cdP_{fg}aP_{bv}` omits the reversal
  arrow over `P_{fg}`; since `d` is adjacent to `g` (not `f`, `not_hGraph_adj_hD_hF`) and `f`
  is adjacent to `a` (not `g`, `not_hGraph_adj_hG_hA`), the valid Hamiltonian walk traverses
  `\overleftarrow{P_{fg}}` from `g` to `f`, matching the remaining three formulas on
  `revision.tex:418`. See `PlanarHamiltonianParts.lean`.
-/

public section

namespace Papers.arxiv_2506_09667

open Finset Function PlanarHam SimpleGraph

private def part3Table : List (List (Fin 13) × Fin 6 × List (Fin 13)) :=
  [([7, 2, 3], 1, [5, 0, 1, 9, 11, 12, 10, 8]),
   ([7, 0, 5], 0, [3, 2, 11, 12, 8, 10, 9, 1]),
   ([7, 8, 10, 12, 11, 2, 3], 1, [5, 0, 1, 9]),
   ([7, 2, 3], 1, [5, 0, 1, 9, 11, 12, 8, 10]),
   ([7, 8, 10, 12, 11, 9, 1, 0, 5], 0, [3, 2]),
   ([7, 2, 3], 1, [5, 0, 1, 9, 10, 8, 12, 11]),
   ([7, 8, 10, 9, 1, 0, 5], 0, [3, 2, 11, 12]),
   ([8, 7, 0, 5], 0, [3, 2, 11, 12, 10, 9, 1]),
   ([8, 7, 2, 3], 1, [5, 0, 1, 9, 11, 12, 10]),
   ([8, 7, 2, 3], 1, [5, 0, 1, 9, 10, 12, 11]),
   ([1, 0, 5], 0, [3, 2, 7, 8, 10, 12, 11, 9]),
   ([1, 9, 11, 2, 3], 1, [5, 0, 7, 8, 12, 10]),
   ([1, 0, 5], 0, [3, 2, 7, 8, 12, 10, 9, 11]),
   ([1, 9, 11, 2, 3], 1, [5, 0, 7, 8, 10, 12]),
   ([9, 1, 0, 5], 0, [3, 2, 7, 8, 10, 12, 11]),
   ([10, 12, 8, 7, 2, 3], 1, [5, 0, 1, 9, 11]),
   ([10, 8, 7, 2, 3], 1, [5, 0, 1, 9, 11, 12]),
   ([11, 9, 1, 0, 5], 0, [3, 2, 7, 8, 10, 12]),
   ([0, 1], 3, [6, 3, 2, 11, 9, 10, 12, 8, 7]),
   ([0, 7, 2, 3, 6], 2, [1, 9, 11, 12, 10, 8]),
   ([0, 1], 3, [6, 3, 2, 7, 8, 10, 12, 11, 9]),
   ([0, 7, 2, 3, 6], 2, [1, 9, 11, 12, 8, 10]),
   ([0, 7, 2, 3, 6], 2, [1, 9, 10, 8, 12, 11]),
   ([0, 1], 3, [6, 3, 2, 7, 8, 10, 9, 11, 12]),
   ([8, 7, 0, 1], 3, [6, 3, 2, 11, 12, 10, 9]),
   ([8, 7, 0, 1], 3, [6, 3, 2, 11, 9, 10, 12]),
   ([9, 11, 2, 3, 6], 2, [1, 0, 7, 8, 12, 10]),
   ([9, 11, 2, 3, 6], 2, [1, 0, 7, 8, 10, 12]),
   ([8, 10, 12, 11, 9, 1, 4, 3], 4, [0, 7, 2]),
   ([9, 1, 4, 3], 4, [0, 7, 8, 10, 12, 11, 2]),
   ([10, 8, 12, 11, 9, 1, 4, 3], 4, [0, 7, 2]),
   ([2, 7, 0], 5, [3, 4, 1, 9, 10, 8, 12, 11]),
   ([2, 11, 9, 1, 4, 3], 4, [0, 7, 8, 10, 12])]

private def segEnds : Fin 6 → Fin 13 × Fin 13 × List (Fin 7)
  | 0 => (6, 4, [0, 1, 2, 3, 5])
  | 1 => (4, 6, [0, 1, 2, 3, 5])
  | 2 => (5, 4, [0, 1, 2, 3, 6])
  | 3 => (4, 5, [0, 1, 2, 3, 6])
  | 4 => (6, 5, [0, 1, 2, 3, 4])
  | 5 => (5, 6, [0, 1, 2, 3, 4])

private def s9Verts : Fin 9 → Fin 13
  | 0 => 0 | 1 => 7 | 2 => 8
  | 3 => 1 | 4 => 9 | 5 => 10
  | 6 => 2 | 7 => 11 | 8 => 12

private def part3EntryOk (e : List (Fin 13) × Fin 6 × List (Fin 13)) : Bool :=
  let (s0, s1, forb) := segEnds e.2.1
  locChain (e.1 ++ [s0]) && locChain (s1 :: e.2.2) &&
    locNodup (e.1 ++ e.2.2) && allowedInl (e.1 ++ e.2.2) forb &&
    (e.1.length + e.2.2.length == 11)

private def part3PairHit (i j : Fin 9) (e : List (Fin 13) × Fin 6 × List (Fin 13)) : Bool :=
  (e.1.head? == some (s9Verts i)) && (e.2.2.getLast? == some (s9Verts j))

private lemma part3Table_all_ok : part3Table.all part3EntryOk = true := by decide

private lemma part3Table_covers_lt (i j : Fin 9) (hij : i < j)
    (hi_or_j : 7 ≤ (s9Verts i).val ∨ 7 ≤ (s9Verts j).val) :
    ∃ e ∈ part3Table, part3PairHit i j e = true := by
  revert i j hij hi_or_j
  decide

private lemma seg_of_segEnds {k : ℕ} (ih : (HGraph k).IsHamiltonianConnected) (sk : Fin 6) :
    ∃ P : List (HVert k),
      Seg (HGraph (k + 1)) (locMap k (segEnds sk).1) (locMap k (segEnds sk).2.1)
        (P.map Sum.inl) ∧
      P.length + 5 = Fintype.card (HVert k) ∧
      ∀ j ∈ (segEnds sk).2.2, hTupleMap k j ∉ P := by
  fin_cases sk
  · obtain ⟨P, hP, hlen, hforb⟩ := seg_outer_ge ih
    exact ⟨P, hP.inl_of_notMem_hC (hforb 2 (by simp)), hlen, hforb⟩
  · obtain ⟨P, hP, hlen, hforb⟩ := seg_outer_ge ih
    exact ⟨P.reverse, hP.reverse.inl_of_notMem_hC (fun h ↦ hforb 2 (by simp)
      (List.mem_reverse.mp h)), by simpa using hlen, fun j hj h ↦ hforb j hj
      (List.mem_reverse.mp h)⟩
  · obtain ⟨P, hP, hlen, hforb⟩ := seg_outer_fe ih
    exact ⟨P, hP.inl_of_notMem_hC (hforb 2 (by simp)), hlen, hforb⟩
  · obtain ⟨P, hP, hlen, hforb⟩ := seg_outer_fe ih
    exact ⟨P.reverse, hP.reverse.inl_of_notMem_hC (fun h ↦ hforb 2 (by simp)
      (List.mem_reverse.mp h)), by simpa using hlen, fun j hj h ↦ hforb j hj
      (List.mem_reverse.mp h)⟩
  · obtain ⟨P, hP, hlen, hforb⟩ := seg_outer_gf ih
    exact ⟨P, hP.inl_of_notMem_hC (hforb 2 (by simp)), hlen, hforb⟩
  · obtain ⟨P, hP, hlen, hforb⟩ := seg_outer_gf ih
    exact ⟨P.reverse, hP.reverse.inl_of_notMem_hC (fun h ↦ hforb 2 (by simp)
      (List.mem_reverse.mp h)), by simpa using hlen, fun j hj h ↦ hforb j hj
      (List.mem_reverse.mp h)⟩

private lemma hamSeg_part3_ordered {k : ℕ} (ih : (HGraph k).IsHamiltonianConnected)
    (i j : Fin 9) (hij : i < j) (hi_or_j : 7 ≤ (s9Verts i).val ∨ 7 ≤ (s9Verts j).val) :
    ∃ L' : List (HVert (k + 1)),
      Seg (HGraph (k + 1)) (locMap k (s9Verts i)) (locMap k (s9Verts j)) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  obtain ⟨⟨pref, sk, suff⟩, hmem, hhit⟩ := part3Table_covers_lt i j hij hi_or_j
  have hok := List.all_eq_true.mp part3Table_all_ok (pref, sk, suff) hmem
  simp only [part3EntryOk, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨hch_p, hch_s⟩, hnd⟩, hall⟩, hlen11⟩
  simp only [part3PairHit, Bool.and_eq_true, beq_iff_eq] at hhit
  obtain ⟨P, hseg_P, hlen_P, hforb_P⟩ := seg_of_segEnds ih sk
  refine ⟨pref.map (locMap k) ++ P.map Sum.inl ++ suff.map (locMap k),
    assemble_sandwich k hseg_P (fun _ h ↦ h) hforb_P pref suff (s9Verts i) (s9Verts j)
      hhit.1 hhit.2 hch_p hch_s hnd hall, ?_⟩
  rw [card_hVert_succ, ← hlen_P]
  simp only [List.length_append, List.length_map]; omega

private lemma locMap_s9Verts_eq_of_mem_S9 (k : ℕ) {u : HVert (k + 1)}
    (hu : (∃ y : HExtVert, u = .inr y) ∨
      u = .inl (hA k) ∨ u = .inl (hB k) ∨ u = .inl (hC k)) :
    ∃ i : Fin 9, u = locMap k (s9Verts i) := by
  rcases hu with ⟨y, rfl⟩ | rfl | rfl | rfl
  · cases y
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨6, rfl⟩

private lemma locMap_symm_inr (k : ℕ) (y : HExtVert) :
    locMap k (locEquiv.symm (.inr y)) = .inr y := by
  cases y <;> rfl

private lemma hamSeg_part3 {k : ℕ} (ih : (HGraph k).IsHamiltonianConnected)
    {u v : HVert (k + 1)} (huv : u ≠ v)
    (hu : (∃ y : HExtVert, u = .inr y) ∨
      u = .inl (hA k) ∨ u = .inl (hB k) ∨ u = .inl (hC k))
    (hv : (∃ y : HExtVert, v = .inr y) ∨
      v = .inl (hA k) ∨ v = .inl (hB k) ∨ v = .inl (hC k))
    (h_ext : (∃ y : HExtVert, u = .inr y) ∨ (∃ y : HExtVert, v = .inr y)) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) u v L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  obtain ⟨i, rfl⟩ := locMap_s9Verts_eq_of_mem_S9 k hu
  obtain ⟨j, rfl⟩ := locMap_s9Verts_eq_of_mem_S9 k hv
  have hij_ne : i ≠ j := fun h ↦ huv (by rw [h])
  have h7 : 7 ≤ (s9Verts i).val ∨ 7 ≤ (s9Verts j).val := by
    rcases h_ext with ⟨y, hy⟩ | ⟨y, hy⟩
    · left
      have : s9Verts i = locEquiv.symm (.inr y) :=
        locMap_injective k (hy.trans (locMap_symm_inr k y).symm)
      rw [this]; cases y <;> decide
    · right
      have : s9Verts j = locEquiv.symm (.inr y) :=
        locMap_injective k (hy.trans (locMap_symm_inr k y).symm)
      rw [this]; cases y <;> decide
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · exact hamSeg_part3_ordered ih i j hij h7
  · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part3_ordered ih j i hji h7.symm
    exact ⟨L'.reverse, hseg'.reverse, by simpa using hlen'⟩

/-- Every gadget expansion step `HGraph k → HGraph (k + 1)` preserves Hamiltonian-connectedness. -/
theorem isHamiltonianConnected_hGraph_succ (k : ℕ)
    (ih : (HGraph k).IsHamiltonianConnected) : (HGraph (k + 1)).IsHamiltonianConnected := by
  classical
  rw [SimpleGraph.isHamiltonianConnected_iff_walkIsHamiltonian]
  intro u v huv
  rcases u with u₀ | y₀ <;> rcases v with v₀ | z₀
  · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part1 ih (fun h ↦ huv (congrArg Sum.inl h))
    exact hseg'.toWalk hlen'
  · by_cases hA : u₀ = hA k
    · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part3 ih huv (.inr (.inl (congrArg Sum.inl hA)))
        (.inl ⟨z₀, rfl⟩) (.inr ⟨z₀, rfl⟩)
      exact hseg'.toWalk hlen'
    · by_cases hB : u₀ = hB k
      · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part3 ih huv
          (.inr (.inr (.inl (congrArg Sum.inl hB)))) (.inl ⟨z₀, rfl⟩) (.inr ⟨z₀, rfl⟩)
        exact hseg'.toWalk hlen'
      · by_cases hC : u₀ = hC k
        · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part3 ih huv
            (.inr (.inr (.inr (congrArg Sum.inl hC)))) (.inl ⟨z₀, rfl⟩) (.inr ⟨z₀, rfl⟩)
          exact hseg'.toWalk hlen'
        · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part2 ih z₀ hA hB hC
          exact hseg'.reverse.toWalk (by simpa using hlen')
  · by_cases hA : v₀ = hA k
    · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part3 ih huv (.inl ⟨y₀, rfl⟩)
        (.inr (.inl (congrArg Sum.inl hA))) (.inl ⟨y₀, rfl⟩)
      exact hseg'.toWalk hlen'
    · by_cases hB : v₀ = hB k
      · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part3 ih huv (.inl ⟨y₀, rfl⟩)
          (.inr (.inr (.inl (congrArg Sum.inl hB)))) (.inl ⟨y₀, rfl⟩)
        exact hseg'.toWalk hlen'
      · by_cases hC : v₀ = hC k
        · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part3 ih huv (.inl ⟨y₀, rfl⟩)
            (.inr (.inr (.inr (congrArg Sum.inl hC)))) (.inl ⟨y₀, rfl⟩)
          exact hseg'.toWalk hlen'
        · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part2 ih y₀ hA hB hC
          exact hseg'.toWalk hlen'
  · obtain ⟨L', hseg', hlen'⟩ := hamSeg_part3 ih huv (.inl ⟨y₀, rfl⟩) (.inl ⟨z₀, rfl⟩)
      (.inl ⟨y₀, rfl⟩)
    exact hseg'.toWalk hlen'

/-- **Lemma 2**: for every `k : ℕ`, `HGraph k` is
Hamiltonian-connected (`revision.tex:353-356`). -/
theorem isHamiltonianConnected_hGraph : ∀ k : ℕ, (HGraph k).IsHamiltonianConnected
  | 0 => hGraph_zero ▸ isHamiltonianConnected_h0Graph
  | k + 1 => isHamiltonianConnected_hGraph_succ k (isHamiltonianConnected_hGraph k)

/-- For every `k : ℕ` and every even `i` with `4 ≤ i ≤ 10 + 4 * k`, `HGraph k` fails property
$\mathfrak{P}_i$ (`revision.tex:589-592`). -/
theorem not_hasPathOfOrder_even_hGraph (k : ℕ) {i : ℕ} (heven : Even i)
    (h4 : 4 ≤ i) (hle : i ≤ 10 + 4 * k) : ¬ HasPathOfOrder (HGraph k) i := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := ⟨i - 1, by omega⟩
  rw [hasPathOfOrder_succ_iff]
  intro hP
  obtain ⟨r, hr⟩ := heven
  exact not_exists_odd_path_hGraph_hA_hC_of_odd k ⟨r - 1, by omega⟩ (by omega) (by omega)
    (hP (hGraph_adj_hA_hC k).ne)

/-- For every `k : ℕ`, `HGraph k` is a counterexample to `FaudreeSchelpConjectureFor`
(`revision.tex:589-592`). -/
theorem not_faudreeSchelpConjectureFor_hGraph (k : ℕ) :
    ¬ FaudreeSchelpConjectureFor (HGraph k) := by
  intro hFS
  rw [faudreeSchelpConjectureFor_iff_nat] at hFS
  have hP := hFS (isHamiltonianConnected_hGraph k) (9 + 4 * k)
    (by rw [card_hVert]; omega) (by rw [card_hVert]; omega)
  have hP' : HasPathOfOrder (HGraph k) (10 + 4 * k) := by
    rwa [show 9 + 4 * k + 1 = 10 + 4 * k by omega] at hP
  exact not_hasPathOfOrder_even_hGraph k ⟨5 + 2 * k, by omega⟩ (by omega) le_rfl hP'

/-- Combined structural properties of `HGraph k` for **Theorem 1** (`\label{thm:HFamily}`,
`revision.tex:198`, `589-592`): order `16 + 6 * k`, cubic regularity, topological planarity,
Hamiltonian-connectedness, and failure of $\mathfrak{P}_i$ for all even `4 ≤ i ≤ 10 + 4 * k`. -/
theorem hGraph_theorem1_properties (k : ℕ) :
    Fintype.card (HVert k) = 16 + 6 * k ∧
    (HGraph k).IsRegularOfDegree 3 ∧
    (HGraph k).IsTopologicallyPlanar ∧
    (HGraph k).IsHamiltonianConnected ∧
    ∀ i : ℕ, Even i → 4 ≤ i → i ≤ 10 + 4 * k → ¬ HasPathOfOrder (HGraph k) i :=
  ⟨card_hVert k, isRegularOfDegree_hGraph k, isTopologicallyPlanar_hGraph k,
   isHamiltonianConnected_hGraph k, fun _ hev h4 hle ↦
     not_hasPathOfOrder_even_hGraph k hev h4 hle⟩

/-- **Theorem 1 (`\label{thm:HFamily}`, `revision.tex:589-592`)**: for every `k : ℕ`, there exists
a cubic topologically planar Hamiltonian-connected graph on `16 + 6 * k` vertices failing
$\mathfrak{P}_i$ for every even `i ∈ [4, 10 + 4 * k]`, including a linear set `S` of at least
`k / 2 + 1` integers inside the Faudree–Schelp range `[n / 2 + 1, n]`. -/
theorem theorem1_hFamily (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite),
      Fintype.card V = 16 + 6 * k ∧
      G.IsRegularOfDegree 3 ∧
      G.IsTopologicallyPlanar ∧
      G.IsHamiltonianConnected ∧
      (∀ i : ℕ, Even i → 4 ≤ i → i ≤ 10 + 4 * k → ¬ HasPathOfOrder G i) ∧
      ∃ S : Finset ℕ, k / 2 + 1 ≤ S.card ∧
        ∀ i ∈ S, (Fintype.card V : ℝ) / 2 + 1 ≤ (i : ℝ) ∧ i ≤ Fintype.card V ∧
          ¬ HasPathOfOrder G i := by
  refine ⟨HVert k, inferInstance, HGraph k, inferInstance, card_hVert k,
    isRegularOfDegree_hGraph k, isTopologicallyPlanar_hGraph k, isHamiltonianConnected_hGraph k,
    fun _ hev h4 hle ↦ not_hasPathOfOrder_even_hGraph k hev h4 hle,
    (Finset.Icc 0 (k / 2)).image (fun j ↦ 10 + 4 * k - 2 * j), ?_, ?_⟩
  · have hinj : Set.InjOn (fun j ↦ 10 + 4 * k - 2 * j) (Finset.Icc 0 (k / 2) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      dsimp only at hab
      omega
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_Icc] at hj
    have hcard : Fintype.card (HVert k) = 16 + 6 * k := card_hVert k
    refine ⟨?_, by omega, ?_⟩
    · have hreal : ((16 + 6 * k : ℕ) : ℝ) / 2 + 1 ≤ ((10 + 4 * k - 2 * j : ℕ) : ℝ) := by
        rw [div_add_one (by norm_num : (2 : ℝ) ≠ 0), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        norm_cast
        omega
      simpa only [hcard] using hreal
    · exact not_hasPathOfOrder_even_hGraph k ⟨5 + 2 * k - j, by omega⟩ (by omega) (by omega)

end Papers.arxiv_2506_09667
