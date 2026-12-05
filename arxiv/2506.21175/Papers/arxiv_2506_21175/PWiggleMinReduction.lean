module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2506_21175.DecisionProblems
public import Papers.arxiv_2506_21175.Defs
public import Papers.arxiv_2506_21175.MinLinearArrangement
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.1 Reduction Construction and Lemma 4.1 (`MLA` to `p-WiggleMin` / `Weighted-p-WiggleMin`)

Formalization of the graph-to-time-series reduction of Section 4.1 (`main.tex:795-826`) of
Dobler–Nöllenburg (*"On Minimizing Wiggle in Stacked Area Charts"*):

* `mlaToWiggleRows`: converts a graph `G` with `n` distinct vertices and `m` undirected simple
  edges into a balanced family of `n` nonnegative integer time series on `m + 1` time points.
* **Lemma 4.1** (`lemma_linarr_reduction`): exact equality between the `p`-wiggle cost of any
  row permutation `π` and the linear arrangement cost of the corresponding vertex ordering on `G`,
  for every `p ≥ 1`.
* `mlaToWeightedWiggleRows` and `weightedPWiggleCost_mlaToWeightedWiggleRows`: applies Lemma 2.2
  with constant `M = 1` to obtain a weighted instance with entries in `{0, 1, 2}` whose weighted
  `p`-wiggle cost is `4 * mlaCost G pOrd`.

## Main definitions

* `Papers.arxiv_2506_21175.simpleEdgeIndices`, `Papers.arxiv_2506_21175.mlaWiggleEntry`,
  `Papers.arxiv_2506_21175.mlaToWiggleRows`,
  `Papers.arxiv_2506_21175.mlaToWeightedWiggleRows`.

## Main results

* `Papers.arxiv_2506_21175.mlaToWiggleRows_isBalanced`.
* `Papers.arxiv_2506_21175.lemma_linarr_reduction` (Lemma 4.1).
* `Papers.arxiv_2506_21175.weightedPWiggleCost_mlaToWeightedWiggleRows`.
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity

/-! ### Reduction constructions (Section 4.1, `main.tex:795-804, 826`) -/

/-- List of all simple-graph edge index pairs `(a, b)` with `0 ≤ a < b < G.distinctVertices.length`
whose corresponding distinct vertices are adjacent in `G`. -/
@[expose] def simpleEdgeIndices (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  (List.range V.length).flatMap fun a =>
    ((List.range V.length).filter fun b =>
      decide (a < b) && G.adjBool (V.getD a 0) (V.getD b 0)).map fun b => (a, b)

/-- Closed-form entry `f_i(t)` of the Section 4.1 reduction (`main.tex:797-804`): starts at
`f_i(0) = E.length` and adds `+1` for each edge `(a, b)` in `E.take t` with `i = a` and `-1` for
each edge with `i = b`. -/
@[expose] def mlaWiggleEntry (E : List (ℕ × ℕ)) (i t : ℕ) : ℕ :=
  E.length + (E.take t).countP (fun e => i == e.1) - (E.take t).countP (fun e => i == e.2)

/-- Equivalent `List.filter`-length characterization of `mlaWiggleEntry`. -/
theorem mlaWiggleEntry_eq_filter_lengths (E : List (ℕ × ℕ)) (i t : ℕ) :
    mlaWiggleEntry E i t =
      E.length + ((E.take t).filter fun e => i == e.1).length -
        ((E.take t).filter fun e => i == e.2).length := by
  simp only [mlaWiggleEntry, List.countP_eq_length_filter]

/-- Unweighted `p-WiggleMin` time-series matrix constructed from a graph `G` (`main.tex:796-804`):
`n = G.distinctVertices.length` rows, each of length `m + 1` where
`m = (simpleEdgeIndices G).length`. -/
@[expose] def mlaToWiggleRows (G : Graph) : List (List ℕ) :=
  let E := simpleEdgeIndices G
  (List.range G.distinctVertices.length).map fun i =>
    (List.range (E.length + 1)).map fun t => mlaWiggleEntry E i t

/-- Weighted `p-WiggleMin` time-series matrix constructed from `G` by applying Lemma 2.2 with
constant `M = 1` to `mlaToWiggleRows G` (`main.tex:826`): `n` rows of length `4 * (m + 1) + 1`,
with every entry in `{0, 1, 2}`. -/
@[expose] def mlaToWeightedWiggleRows (G : Graph) : List (List ℕ) :=
  let E := simpleEdgeIndices G
  (List.range G.distinctVertices.length).map fun i =>
    (E.flatMap fun e =>
      if i == e.1 then [1, 2, 1, 0]
      else if i == e.2 then [1, 0, 1, 2]
      else [1, 1, 1, 1]) ++ [1, 1, 1, 1, 1]

/-- Number of rows in `mlaToWiggleRows G`. -/
theorem mlaToWiggleRows_length (G : Graph) :
    (mlaToWiggleRows G).length = G.distinctVertices.length := by
  simp [mlaToWiggleRows]

/-- Every row of `mlaToWiggleRows G` has length `(simpleEdgeIndices G).length + 1`. -/
theorem mlaToWiggleRows_row_length (G : Graph) (row : List ℕ) (hrow : row ∈ mlaToWiggleRows G) :
    row.length = (simpleEdgeIndices G).length + 1 := by
  simp only [mlaToWiggleRows, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨_, _, rfl⟩
  simp

/-- Number of rows in `mlaToWeightedWiggleRows G`. -/
theorem mlaToWeightedWiggleRows_length (G : Graph) :
    (mlaToWeightedWiggleRows G).length = G.distinctVertices.length := by
  simp [mlaToWeightedWiggleRows]

private lemma length_flatMap_four {α : Type*} (l : List α) (f : α → List ℕ)
    (hf : ∀ x ∈ l, (f x).length = 4) : (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (List.mem_cons_self ..), ih fun x hx => hf x (List.mem_cons_of_mem _ hx)]
    omega

/-- Every row of `mlaToWeightedWiggleRows G` has length
`4 * ((simpleEdgeIndices G).length + 1) + 1`. -/
theorem mlaToWeightedWiggleRows_row_length (G : Graph) (row : List ℕ)
    (hrow : row ∈ mlaToWeightedWiggleRows G) :
    row.length = 4 * ((simpleEdgeIndices G).length + 1) + 1 := by
  simp only [mlaToWeightedWiggleRows, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨i, _, rfl⟩
  rw [List.length_append, length_flatMap_four _ _ (fun e _ => by split_ifs <;> rfl)]
  simp only [List.length_cons, List.length_nil]
  omega

/-! ### Structural properties of `simpleEdgeIndices` and `mlaToWiggleRows` -/

private lemma mem_simpleEdgeIndices_iff (G : Graph) (p : ℕ × ℕ) :
    p ∈ simpleEdgeIndices G ↔
      p.1 < p.2 ∧ p.2 < G.distinctVertices.length ∧
        G.adjBool (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) = true := by
  simp only [simpleEdgeIndices, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, b, ⟨hb, hab, hadj⟩, hEq⟩
    cases hEq
    exact ⟨hab, hb, hadj⟩
  · rintro ⟨h12, h2, hadj⟩
    exact ⟨p.1, by omega, p.2, ⟨h2, h12, hadj⟩, rfl⟩

private lemma nodup_simpleEdgeIndices (G : Graph) : (simpleEdgeIndices G).Nodup := by
  unfold simpleEdgeIndices
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro a _
    exact ((List.nodup_range.filter _).map fun x y h => congrArg Prod.snd h)
  · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab p hpa hpb => by
      simp only [List.mem_map] at hpa hpb
      rcases hpa with ⟨_, _, rfl⟩
      rcases hpb with ⟨_, _, hEq⟩
      exact hab (congrArg Prod.fst hEq).symm

private lemma mlaToWiggleRows_matrix_apply (G : Graph)
    (i : Fin (mlaToWiggleRows G).length) (t : Fin ((simpleEdgeIndices G).length + 1)) :
    matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1) i t =
      (mlaWiggleEntry (simpleEdgeIndices G) i.val t.val : ℝ) := by
  rw [matrixOfNatRows_apply]
  have hi : i.val < G.distinctVertices.length := by simpa [mlaToWiggleRows_length] using i.isLt
  have hrow : (mlaToWiggleRows G)[i.val] =
      (List.range ((simpleEdgeIndices G).length + 1)).map fun k =>
        mlaWiggleEntry (simpleEdgeIndices G) i.val k := by
    simp only [mlaToWiggleRows, List.getElem_map, List.getElem_range]
  rw [hrow, List.getD_eq_getElem _ _ (by simp [t.isLt])]
  simp

private lemma mlaWiggleEntry_diff (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < e.2)
    (i : ℕ) (t : Fin E.length) :
    (mlaWiggleEntry E i (t.val + 1) : ℝ) - (mlaWiggleEntry E i t.val : ℝ) =
      if i = E[t.val].1 then 1 else if i = E[t.val].2 then -1 else 0 := by
  unfold mlaWiggleEntry
  have hle1 : (E.take (t.val + 1)).countP (fun e => i == e.2) ≤
      E.length + (E.take (t.val + 1)).countP (fun e => i == e.1) := by
    have h1 := List.countP_le_length (p := fun e : ℕ × ℕ => i == e.2) (l := E.take (t.val + 1))
    rw [List.length_take] at h1
    omega
  have hle0 : (E.take t.val).countP (fun e => i == e.2) ≤
      E.length + (E.take t.val).countP (fun e => i == e.1) := by
    have h0 := List.countP_le_length (p := fun e : ℕ × ℕ => i == e.2) (l := E.take t.val)
    rw [List.length_take] at h0
    omega
  rw [Nat.cast_sub hle1, Nat.cast_sub hle0]
  have htake : E.take (t.val + 1) = E.take t.val ++ [E[t.val]] :=
    List.take_succ_eq_append_getElem t.isLt
  rw [htake, List.countP_append, List.countP_append, List.countP_singleton, List.countP_singleton]
  have hne : E[t.val].1 ≠ E[t.val].2 := ne_of_lt (hE _ (List.getElem_mem t.isLt))
  push_cast
  simp only [beq_iff_eq]
  split_ifs <;> first | omega | ring

private lemma mlaToWiggleRows_diff (G : Graph)
    (i : Fin (mlaToWiggleRows G).length) (t : Fin (simpleEdgeIndices G).length) :
    let F := matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)
    F i ⟨t.val + 1, by omega⟩ - F i ⟨t.val, by omega⟩ =
      if i.val = (simpleEdgeIndices G)[t.val].1 then 1
      else if i.val = (simpleEdgeIndices G)[t.val].2 then -1
      else 0 := by
  dsimp only
  rw [mlaToWiggleRows_matrix_apply, mlaToWiggleRows_matrix_apply]
  exact mlaWiggleEntry_diff (simpleEdgeIndices G)
    (fun e he => ((mem_simpleEdgeIndices_iff G e).mp he).1) i.val t

/-- The unweighted time-series family constructed from `G` is balanced (`main.tex:826`). -/
theorem mlaToWiggleRows_isBalanced (G : Graph) :
    IsBalanced (matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)) := by
  rw [isBalanced_iff]
  let F := matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)
  have hstep : ∀ t : Fin (simpleEdgeIndices G).length,
      ∑ i : Fin (mlaToWiggleRows G).length, F i ⟨t.val + 1, by omega⟩ =
        ∑ i : Fin (mlaToWiggleRows G).length, F i ⟨t.val, by omega⟩ := by
    intro t
    have hdiff : ∑ i : Fin (mlaToWiggleRows G).length,
        (F i ⟨t.val + 1, by omega⟩ - F i ⟨t.val, by omega⟩) = 0 := by
      have hmem := (mem_simpleEdgeIndices_iff G (simpleEdgeIndices G)[t.val]).mp
        (List.getElem_mem t.isLt)
      let a := (simpleEdgeIndices G)[t.val].1
      let b := (simpleEdgeIndices G)[t.val].2
      have ha : a < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
      have hb : b < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
      have hab : a ≠ b := ne_of_lt hmem.1
      calc
        ∑ i : Fin (mlaToWiggleRows G).length, (F i ⟨t.val + 1, by omega⟩ - F i ⟨t.val, by omega⟩)
            = ∑ i : Fin (mlaToWiggleRows G).length,
                ((if i.val = a then (1 : ℝ) else 0) + (if i.val = b then (-1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mlaToWiggleRows_diff G i t]
          change (if i.val = a then (1 : ℝ) else if i.val = b then -1 else 0) = _
          split_ifs <;> first | omega | norm_num
        _ = (∑ i : Fin (mlaToWiggleRows G).length, if i = ⟨a, ha⟩ then (1 : ℝ) else 0) +
            (∑ i : Fin (mlaToWiggleRows G).length, if i = ⟨b, hb⟩ then (-1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp [Fin.ext_iff]
        _ = 1 + (-1) := by simp
        _ = 0 := by ring
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hall : ∀ k : ℕ, (hk : k < (simpleEdgeIndices G).length + 1) →
      ∑ i : Fin (mlaToWiggleRows G).length, F i ⟨k, hk⟩ =
        ∑ i : Fin (mlaToWiggleRows G).length, F i ⟨0, Nat.zero_lt_succ _⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [hstep ⟨k, by omega⟩, ih (by omega)]
  intro t₁ t₂
  exact (hall t₁.val t₁.isLt).trans (hall t₂.val t₂.isLt).symm

/-! ### Lemma 4.1: Exact Cost Identity Between `p-WiggleMin` and `MLA` -/

private lemma wiggle_mlaToWiggleRows_eq (G : Graph)
    (π : Equiv.Perm (Fin (mlaToWiggleRows G).length))
    (i : Fin (mlaToWiggleRows G).length) (t : Fin (simpleEdgeIndices G).length) :
    let F := matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)
    let e := (simpleEdgeIndices G)[t.val]
    have hmem := (mem_simpleEdgeIndices_iff G e).mp (List.getElem_mem t.isLt)
    have ha : e.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
    have hb : e.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
    let pa := (π.symm ⟨e.1, ha⟩).val
    let pb := (π.symm ⟨e.2, hb⟩).val
    |wiggle F π (i.val + 1) ⟨t.val, by simp [t.isLt]⟩| =
      if min pa pb ≤ i.val ∧ i.val < max pa pb then 1 else 0 := by
  dsimp only
  let F := matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)
  let e := (simpleEdgeIndices G)[t.val]
  have hmem := (mem_simpleEdgeIndices_iff G e).mp (List.getElem_mem t.isLt)
  have ha : e.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
  have hb : e.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
  let aFin : Fin (mlaToWiggleRows G).length := ⟨e.1, ha⟩
  let bFin : Fin (mlaToWiggleRows G).length := ⟨e.2, hb⟩
  have hab : aFin ≠ bFin := fun h => ne_of_lt hmem.1 (congrArg Fin.val h)
  let paFin : Fin (mlaToWiggleRows G).length := π.symm aFin
  let pbFin : Fin (mlaToWiggleRows G).length := π.symm bFin
  have hw : wiggle F π (i.val + 1) ⟨t.val, by simp [t.isLt]⟩ =
      (if paFin.val ≤ i.val then (1 : ℝ) else 0) +
      (if pbFin.val ≤ i.val then (-1 : ℝ) else 0) := by
    rw [wiggle_eq_sum]
    have hcongr :
        ∑ k : Fin (mlaToWiggleRows G).length with k.val < i.val + 1,
          (F (π k) ⟨t.val + 1, by omega⟩ - F (π k) ⟨t.val, by omega⟩) =
        ∑ k : Fin (mlaToWiggleRows G).length with k.val < i.val + 1,
          ((if k = paFin then (1 : ℝ) else 0) + (if k = pbFin then (-1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mlaToWiggleRows_diff G (π k) t]
      have h1 : (π k).val = e.1 ↔ k = paFin := by
        constructor
        · intro h; exact (π.symm_apply_eq.mpr (Fin.ext h).symm).symm
        · intro h; subst h; simp [paFin, aFin]
      have h2 : (π k).val = e.2 ↔ k = pbFin := by
        constructor
        · intro h; exact (π.symm_apply_eq.mpr (Fin.ext h).symm).symm
        · intro h; subst h; simp [pbFin, bFin]
      change (if (π k).val = e.1 then (1 : ℝ) else if (π k).val = e.2 then -1 else 0) = _
      have hpa_ne_pb : paFin ≠ pbFin := fun hc => hab (π.symm.injective hc)
      simp only [h1, h2]
      split_ifs with ha1 hb1 <;>
        first | exact absurd (ha1.symm.trans hb1) hpa_ne_pb | norm_num
    rw [hcongr, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
  change |wiggle F π (i.val + 1) ⟨t.val, _⟩| =
    if min paFin.val pbFin.val ≤ i.val ∧ i.val < max paFin.val pbFin.val then 1 else 0
  rw [hw]
  by_cases hpa : paFin.val ≤ i.val <;> by_cases hpb : pbFin.val ≤ i.val
  · have hnot : ¬ (min paFin.val pbFin.val ≤ i.val ∧ i.val < max paFin.val pbFin.val) := by omega
    simp only [hpa, hpb, hnot, ↓reduceIte]; norm_num
  · have hok : min paFin.val pbFin.val ≤ i.val ∧ i.val < max paFin.val pbFin.val := by omega
    simp only [hpa, hpb, hok, ↓reduceIte]; norm_num
  · have hok : min paFin.val pbFin.val ≤ i.val ∧ i.val < max paFin.val pbFin.val := by omega
    simp only [hpa, hpb, hok, ↓reduceIte]; norm_num
  · have hnot : ¬ (min paFin.val pbFin.val ≤ i.val ∧ i.val < max paFin.val pbFin.val) := by omega
    simp only [hpa, hpb, hnot, ↓reduceIte]; norm_num

private lemma card_fin_Ico (n lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    (Finset.univ.filter fun i : Fin n => lo ≤ i.val ∧ i.val < hi).card = hi - lo := by
  refine (Finset.card_bij
    (fun (i : Fin n) hi' => (⟨i.val - lo, by
      have := (Finset.mem_filter.mp hi').2; omega⟩ : Fin (hi - lo)))
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb h => by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega))
    (fun k _ => ⟨⟨lo + k.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      by ext; dsimp; omega⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])

private lemma pWiggleCost_mlaToWiggleRows_eq_edge_sum {p : ℕ} (hp : 1 ≤ p) (G : Graph)
    (π : Equiv.Perm (Fin (mlaToWiggleRows G).length)) :
    pWiggleCost p (matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)) π =
      ∑ t : Fin (simpleEdgeIndices G).length,
        let e := (simpleEdgeIndices G)[t.val]
        have hmem := (mem_simpleEdgeIndices_iff G e).mp (List.getElem_mem t.isLt)
        have ha : e.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
        have hb : e.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
        (Nat.dist (π.symm ⟨e.1, ha⟩).val (π.symm ⟨e.2, hb⟩).val : ℝ) := by
  rw [pWiggleCost_eq_sum, Finset.sum_comm]
  have hcast : (simpleEdgeIndices G).length + 1 - 1 = (simpleEdgeIndices G).length :=
    Nat.add_sub_cancel _ 1
  refine Fintype.sum_equiv (finCongr hcast) _ _ fun t => ?_
  dsimp only
  set e := (simpleEdgeIndices G)[t.val]
  have hmem := (mem_simpleEdgeIndices_iff G e).mp (List.getElem_mem t.isLt)
  have ha : e.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
  have hb : e.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
  set pa := (π.symm ⟨e.1, ha⟩).val
  set pb := (π.symm ⟨e.2, hb⟩).val
  have hterm : ∀ i : Fin (mlaToWiggleRows G).length,
      |wiggle (matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)) π
        (i.val + 1) t| ^ p =
        if min pa pb ≤ i.val ∧ i.val < max pa pb then (1 : ℝ) else 0 := by
    intro i
    have hw := wiggle_mlaToWiggleRows_eq G π i ⟨t.val, by omega⟩
    have ht_eq : (⟨t.val, by simp⟩ : Fin ((simpleEdgeIndices G).length + 1 - 1)) = t :=
      Fin.ext rfl
    rw [ht_eq] at hw
    rw [hw]
    split_ifs
    · simp
    · simp [zero_pow (show p ≠ 0 by omega)]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_fin_Ico _ (min pa pb) (max pa pb) (min_le_max)
    (max_le (π.symm ⟨e.1, ha⟩).isLt.le (π.symm ⟨e.2, hb⟩).isLt.le)]
  have hdist : max pa pb - min pa pb = Nat.dist pa pb := by
    rw [Nat.dist_eq_max_sub_min]
  rw [hdist]
  rfl

private lemma mlaCost_ofFn_eq_edge_sum (G : Graph)
    (π : Equiv.Perm (Fin (mlaToWiggleRows G).length)) :
    mlaCost G (List.ofFn fun i : Fin (mlaToWiggleRows G).length =>
      G.distinctVertices.getD (π i).val 0) =
      ∑ t : Fin (simpleEdgeIndices G).length,
        let e := (simpleEdgeIndices G)[t.val]
        have hmem := (mem_simpleEdgeIndices_iff G e).mp (List.getElem_mem t.isLt)
        have ha : e.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
        have hb : e.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
        Nat.dist (π.symm ⟨e.1, ha⟩).val (π.symm ⟨e.2, hb⟩).val := by
  classical
  let pOrd := List.ofFn fun i : Fin (mlaToWiggleRows G).length =>
    G.distinctVertices.getD (π i).val 0
  have hpLen : pOrd.length = (mlaToWiggleRows G).length := List.length_ofFn
  rw [mlaCost_eq_sum_fin]
  let S := Finset.univ.filter fun q :
      Fin (mlaToWiggleRows G).length × Fin (mlaToWiggleRows G).length =>
    q.1.val < q.2.val ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD (π q.1).val 0)
        (G.distinctVertices.getD (π q.2).val 0)
  have hsum_prod :
      (∑ i : Fin pOrd.length, ∑ j : Fin pOrd.length,
        if i.val < j.val ∧ G.toSimpleGraph.Adj pOrd[i.val] pOrd[j.val] then j.val - i.val else 0) =
      ∑ q ∈ S, (q.2.val - q.1.val) := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.prodCongr (finCongr hpLen) (finCongr hpLen)) _ _ fun q => ?_
    have hq1 : pOrd[q.1.val] = G.distinctVertices.getD (π ⟨q.1.val, by omega⟩).val 0 := by
      simp [pOrd]
    have hq2 : pOrd[q.2.val] = G.distinctVertices.getD (π ⟨q.2.val, by omega⟩).val 0 := by
      simp [pOrd]
    simp only [hq1, hq2]
    rfl
  rw [hsum_prod]
  have hbij :
      ∑ t : Fin (simpleEdgeIndices G).length,
        (let e := (simpleEdgeIndices G)[t.val]
         have hmem := (mem_simpleEdgeIndices_iff G e).mp (List.getElem_mem t.isLt)
         have ha : e.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
         have hb : e.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
         Nat.dist (π.symm ⟨e.1, ha⟩).val (π.symm ⟨e.2, hb⟩).val) =
      ∑ q ∈ S, (q.2.val - q.1.val) := by
    refine Finset.sum_bij
      (fun (t : Fin (simpleEdgeIndices G).length) _ =>
        let e := (simpleEdgeIndices G)[t.val]
        have hmem := (mem_simpleEdgeIndices_iff G e).mp (List.getElem_mem t.isLt)
        have ha : e.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
        have hb : e.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
        let pa := π.symm ⟨e.1, ha⟩
        let pb := π.symm ⟨e.2, hb⟩
        if pa.val < pb.val then (pa, pb) else (pb, pa))
      ?_ ?_ ?_ ?_
    · intro t _
      dsimp only
      let e := (simpleEdgeIndices G)[t.val]
      have hmem := (mem_simpleEdgeIndices_iff G e).mp (List.getElem_mem t.isLt)
      have ha : e.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
      have hb : e.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
      have hadj : G.toSimpleGraph.Adj
          (G.distinctVertices.getD e.1 0) (G.distinctVertices.getD e.2 0) := by
        simpa [Graph.adjBool_eq_true_iff] using hmem.2.2
      have hne : (π.symm ⟨e.1, ha⟩).val ≠ (π.symm ⟨e.2, hb⟩).val := fun hc =>
        ne_of_lt hmem.1 (congrArg Fin.val (π.symm.injective (Fin.ext hc)))
      split_ifs with hlt
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact ⟨hlt, hadj⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact ⟨by dsimp only [e] at hne; omega, hadj.symm⟩
    · intro t₁ _ t₂ _ heq
      dsimp only at heq
      let e₁ := (simpleEdgeIndices G)[t₁.val]
      let e₂ := (simpleEdgeIndices G)[t₂.val]
      have hm1 := (mem_simpleEdgeIndices_iff G e₁).mp (List.getElem_mem t₁.isLt)
      have hm2 := (mem_simpleEdgeIndices_iff G e₂).mp (List.getElem_mem t₂.isLt)
      have ha1 : e₁.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
      have hb1 : e₁.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
      have ha2 : e₂.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
      have hb2 : e₂.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
      have he_eq : e₁ = e₂ := by
        split_ifs at heq with h1 h2 h2 <;>
          rcases Prod.mk.inj heq with ⟨hp1, hp2⟩
        · have hA := congrArg Fin.val (π.symm.injective hp1)
          have hB := congrArg Fin.val (π.symm.injective hp2)
          exact Prod.ext hA hB
        · have hA := congrArg Fin.val (π.symm.injective hp1)
          have hB := congrArg Fin.val (π.symm.injective hp2)
          dsimp [e₁, e₂] at hA hB hm1 hm2; omega
        · have hA := congrArg Fin.val (π.symm.injective hp1)
          have hB := congrArg Fin.val (π.symm.injective hp2)
          dsimp [e₁, e₂] at hA hB hm1 hm2; omega
        · have hA := congrArg Fin.val (π.symm.injective hp1)
          have hB := congrArg Fin.val (π.symm.injective hp2)
          exact Prod.ext hB hA
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_simpleEdgeIndices G)).mp he_eq)
    · intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      have hne_π : (π q.1).val ≠ (π q.2).val := fun hc =>
        ne_of_lt hq'.1 (congrArg Fin.val (π.injective (Fin.ext hc)))
      have hlt1 : (π q.1).val < G.distinctVertices.length := by
        simpa [mlaToWiggleRows_length] using (π q.1).isLt
      have hlt2 : (π q.2).val < G.distinctVertices.length := by
        simpa [mlaToWiggleRows_length] using (π q.2).isLt
      by_cases hord : (π q.1).val < (π q.2).val
      · have hmem_e : ((π q.1).val, (π q.2).val) ∈ simpleEdgeIndices G :=
          (mem_simpleEdgeIndices_iff G _).mpr
            ⟨hord, hlt2, by simpa [Graph.adjBool_eq_true_iff] using hq'.2⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_e
        refine ⟨⟨idx, hidx⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        have h1 : (simpleEdgeIndices G)[idx].1 = (π q.1).val := congrArg Prod.fst hget
        have h2 : (simpleEdgeIndices G)[idx].2 = (π q.2).val := congrArg Prod.snd hget
        have hs1 : π.symm ⟨(simpleEdgeIndices G)[idx].1, by rw [mlaToWiggleRows_length]; omega⟩ =
            q.1 := π.symm_apply_eq.mpr (Fin.ext h1)
        have hs2 : π.symm ⟨(simpleEdgeIndices G)[idx].2, by rw [mlaToWiggleRows_length]; omega⟩ =
            q.2 := π.symm_apply_eq.mpr (Fin.ext h2)
        simp only [hs1, hs2, hq'.1, ↓reduceIte]
      · have hord' : (π q.2).val < (π q.1).val := by omega
        have hmem_e : ((π q.2).val, (π q.1).val) ∈ simpleEdgeIndices G :=
          (mem_simpleEdgeIndices_iff G _).mpr
            ⟨hord', hlt1, by simpa [Graph.adjBool_eq_true_iff] using hq'.2.symm⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_e
        refine ⟨⟨idx, hidx⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        have h1 : (simpleEdgeIndices G)[idx].1 = (π q.2).val := congrArg Prod.fst hget
        have h2 : (simpleEdgeIndices G)[idx].2 = (π q.1).val := congrArg Prod.snd hget
        have hs1 : π.symm ⟨(simpleEdgeIndices G)[idx].1, by rw [mlaToWiggleRows_length]; omega⟩ =
            q.2 := π.symm_apply_eq.mpr (Fin.ext h1)
        have hs2 : π.symm ⟨(simpleEdgeIndices G)[idx].2, by rw [mlaToWiggleRows_length]; omega⟩ =
            q.1 := π.symm_apply_eq.mpr (Fin.ext h2)
        have hnot : ¬ q.2.val < q.1.val := by omega
        simp only [hs1, hs2, hnot, ↓reduceIte]
    · intro t _
      dsimp only
      split_ifs with hlt
      · dsimp only; rw [Nat.dist_eq_max_sub_min]; omega
      · dsimp only; rw [Nat.dist_eq_max_sub_min]; omega
  exact hbij.symm

/-- **Lemma 4.1 (`main.tex:807-812`)**: For every `p ≥ 1`, every graph `G`, and every permutation
`π` of the constructed time-series rows, the `p`-wiggle cost of `mlaToWiggleRows G` under `π`
equals the linear arrangement cost of the corresponding vertex ordering on `G`. -/
theorem lemma_linarr_reduction {p : ℕ} (hp : 1 ≤ p) (G : Graph)
    (π : Equiv.Perm (Fin (mlaToWiggleRows G).length)) :
    pWiggleCost p (matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)) π =
      (mlaCost G (List.ofFn fun i : Fin (mlaToWiggleRows G).length =>
        G.distinctVertices.getD (π i).val 0) : ℝ) := by
  rw [pWiggleCost_mlaToWiggleRows_eq_edge_sum hp G π, mlaCost_ofFn_eq_edge_sum G π]
  push_cast
  rfl

/-- Bijection between duplicate-free vertex orderings of `G.vertices` and permutations of `Fin k`
whenever `k = G.distinctVertices.length`. -/
theorem ordering_equiv_perm (G : Graph) {k : ℕ} (hk : k = G.distinctVertices.length)
    {P : List ℕ → Prop} :
    (∃ pOrd : List ℕ, pOrd.Nodup ∧ (∀ v, v ∈ pOrd ↔ v ∈ G.vertices) ∧ P pOrd) ↔
    ∃ π : Equiv.Perm (Fin k),
      P (List.ofFn fun i : Fin k => G.distinctVertices.getD (π i).val 0) := by
  constructor
  · rintro ⟨pOrd, hnd, hmem, hP⟩
    have hlen : pOrd.length = G.distinctVertices.length := by
      have h1 : pOrd.toFinset = G.distinctVertices.toFinset := by
        ext v; simp [hmem, G.mem_distinctVertices]
      have h2 := congrArg Finset.card h1
      rw [List.toFinset_card_of_nodup hnd,
        List.toFinset_card_of_nodup G.nodup_distinctVertices] at h2
      exact h2
    have hfind : ∀ i : Fin k, ∃ j : Fin k,
        G.distinctVertices.getD j.val 0 = pOrd[i.val]'(by omega) := by
      intro i
      have hv : pOrd[i.val]'(by omega) ∈ G.distinctVertices :=
        G.mem_distinctVertices.mpr ((hmem _).mp (List.getElem_mem _))
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hv
      refine ⟨⟨j, by omega⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hj]; exact hget
    choose f hf using hfind
    have hfinj : Function.Injective f := fun i₁ i₂ h => by
      have h1 : pOrd[i₁.val]'(by omega) = pOrd[i₂.val]'(by omega) := by
        rw [← hf i₁, ← hf i₂, h]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
    let π : Equiv.Perm (Fin k) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
    refine ⟨π, ?_⟩
    have hpOrd_eq : pOrd = List.ofFn fun i : Fin k => G.distinctVertices.getD (π i).val 0 := by
      apply List.ext_getElem (by simp [hlen, hk])
      intro i hi _
      simp only [List.getElem_ofFn]
      exact (hf ⟨i, by omega⟩).symm
    rwa [← hpOrd_eq]
  · rintro ⟨π, hP⟩
    refine ⟨List.ofFn fun i : Fin k => G.distinctVertices.getD (π i).val 0, ?_, ?_, hP⟩
    · rw [List.nodup_ofFn]
      intro i j hij
      dsimp only at hij
      have hi : (π i).val < G.distinctVertices.length := by omega
      have hj : (π j).val < G.distinctVertices.length := by omega
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
      exact π.injective (Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hij))
    · intro v
      rw [List.mem_ofFn, ← G.mem_distinctVertices]
      constructor
      · rintro ⟨i, rfl⟩
        have hi : (π i).val < G.distinctVertices.length := by omega
        rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      · intro hv
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        refine ⟨π.symm ⟨j, by omega⟩, ?_⟩
        simp only [Equiv.apply_symm_apply]
        exact List.getD_eq_getElem _ _ hj

/-- Every valid linear arrangement of `G` has cost at most `n * m`. -/
theorem mlaCost_le_mul_edges (G : Graph) {pOrd : List ℕ}
    (hnd : pOrd.Nodup) (hmem : ∀ v, v ∈ pOrd ↔ v ∈ G.vertices) :
    mlaCost G pOrd ≤ G.distinctVertices.length * (simpleEdgeIndices G).length := by
  have hok := (ordering_equiv_perm G (mlaToWiggleRows_length G) (P := fun l => l = pOrd)).mp
    ⟨pOrd, hnd, hmem, rfl⟩
  obtain ⟨π, hpOrd_eq⟩ := hok
  rw [← hpOrd_eq, mlaCost_ofFn_eq_edge_sum G π]
  have hlen_w : (mlaToWiggleRows G).length = G.distinctVertices.length := mlaToWiggleRows_length G
  calc
    ∑ t : Fin (simpleEdgeIndices G).length,
        (let e := (simpleEdgeIndices G)[t.val]
         have hmem := (mem_simpleEdgeIndices_iff G e).mp (List.getElem_mem t.isLt)
         have ha : e.1 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
         have hb : e.2 < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; omega
         Nat.dist (π.symm ⟨e.1, ha⟩).val (π.symm ⟨e.2, hb⟩).val)
        ≤ ∑ _t : Fin (simpleEdgeIndices G).length, G.distinctVertices.length := by
      refine Finset.sum_le_sum fun t _ => ?_
      dsimp only
      have hmem_e := (mem_simpleEdgeIndices_iff G (simpleEdgeIndices G)[t.val]).mp
        (List.getElem_mem t.isLt)
      have ha : (simpleEdgeIndices G)[t.val].1 < (mlaToWiggleRows G).length := by omega
      have hb : (simpleEdgeIndices G)[t.val].2 < (mlaToWiggleRows G).length := by omega
      have h1 := (π.symm ⟨(simpleEdgeIndices G)[t.val].1, ha⟩).isLt
      have h2 := (π.symm ⟨(simpleEdgeIndices G)[t.val].2, hb⟩).isLt
      rw [Nat.dist_eq_max_sub_min]
      omega
    _ = (simpleEdgeIndices G).length * G.distinctVertices.length := by simp
    _ = G.distinctVertices.length * (simpleEdgeIndices G).length := Nat.mul_comm ..

/-! ### Weighted Reduction via Lemma 2.2 (`M = 1`) -/

private lemma flatMap_four_getElem {α : Type*} (l : List α) (f : α → List ℕ)
    (hf : ∀ x ∈ l, (f x).length = 4) (k : ℕ) (hk : k < 4 * l.length) :
    (l.flatMap f)[k]'(by rw [length_flatMap_four l f hf]; exact hk) =
      (f (l[k / 4]'(by omega)))[k % 4]'(by
        rw [hf _ (List.getElem_mem (by omega))]; omega) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    simp only [List.flatMap_cons]
    have hfa : (f a).length = 4 := hf a (List.mem_cons_self ..)
    by_cases hk4 : k < 4
    · rw [List.getElem_append_left (by omega)]
      have hdiv : k / 4 = 0 := Nat.div_eq_of_lt hk4
      have hmod : k % 4 = k := Nat.mod_eq_of_lt hk4
      simp only [hdiv, List.getElem_cons_zero, hmod]
    · rw [List.getElem_append_right (by omega)]
      have hk' : k - 4 < 4 * t.length := by simp only [List.length_cons] at hk; omega
      have hsub := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (k - 4) hk'
      simp only [hfa]
      rw [hsub]
      have hdiv : k / 4 = (k - 4) / 4 + 1 := by omega
      have hmod : (k - 4) % 4 = k % 4 := by omega
      simp only [hdiv, List.getElem_cons_succ, hmod]

/-- Pointwise agreement between `mlaToWeightedWiggleRows G` and `unweightedToWeighted` applied to
`mlaToWiggleRows G` with `M = 1` (`main.tex:826`). -/
theorem matrixOfNatRows_mlaToWeightedWiggleRows_apply (G : Graph)
    (i : Fin (mlaToWeightedWiggleRows G).length)
    (t : Fin (4 * ((simpleEdgeIndices G).length + 1) + 1)) :
    matrixOfNatRows (mlaToWeightedWiggleRows G)
        (4 * ((simpleEdgeIndices G).length + 1) + 1) i t =
      unweightedToWeighted
        (matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)) 1
        ⟨i.val, by
          have h1 := i.isLt
          have h2 := mlaToWeightedWiggleRows_length G
          have h3 := mlaToWiggleRows_length G
          omega⟩ t := by
  have hi : i.val < G.distinctVertices.length := by
    have h1 := i.isLt; have h2 := mlaToWeightedWiggleRows_length G; omega
  have hi' : i.val < (mlaToWiggleRows G).length := by rw [mlaToWiggleRows_length]; exact hi
  let row := ((simpleEdgeIndices G).flatMap fun e =>
    if i.val == e.1 then [1, 2, 1, 0]
    else if i.val == e.2 then [1, 0, 1, 2]
    else [1, 1, 1, 1]) ++ [1, 1, 1, 1, 1]
  have hrow_len : row.length = 4 * ((simpleEdgeIndices G).length + 1) + 1 := by
    dsimp only [row]
    rw [List.length_append, length_flatMap_four _ _ (fun e _ => by split_ifs <;> rfl)]
    simp only [List.length_cons, List.length_nil]; omega
  have ht_lt : t.val < row.length := by have := t.isLt; omega
  have hlhs : matrixOfNatRows (mlaToWeightedWiggleRows G)
      (4 * ((simpleEdgeIndices G).length + 1) + 1) i t = (row[t.val]'ht_lt : ℝ) := by
    rw [matrixOfNatRows_apply]
    have hrow_eq : (mlaToWeightedWiggleRows G)[i.val] = row := by
      simp only [mlaToWeightedWiggleRows, List.getElem_map, List.getElem_range, row]
    rw [hrow_eq, List.getD_eq_getElem _ _ ht_lt]
  rw [hlhs, unweightedToWeighted_apply]
  by_cases ht : t.val < 4 * (simpleEdgeIndices G).length
  · have hq : t.val / 4 + 1 < (simpleEdgeIndices G).length + 1 := by omega
    simp only [hq, ↓reduceDIte]
    have hget : row[t.val]'ht_lt =
        ((if i.val == (simpleEdgeIndices G)[t.val / 4].1 then [1, 2, 1, 0]
          else if i.val == (simpleEdgeIndices G)[t.val / 4].2 then [1, 0, 1, 2]
          else [1, 1, 1, 1])[t.val % 4]'(by split_ifs <;> simp; all_goals omega)) := by
      dsimp only [row]
      rw [List.getElem_append_left (by
        rw [length_flatMap_four _ _ (fun e _ => by split_ifs <;> rfl)]; exact ht)]
      exact flatMap_four_getElem (simpleEdgeIndices G) _ (fun e _ => by split_ifs <;> rfl) t.val ht
    rw [hget]
    have hdiff := mlaToWiggleRows_diff G ⟨i.val, hi'⟩ ⟨t.val / 4, by omega⟩
    dsimp only at hdiff
    have hne12 : (simpleEdgeIndices G)[t.val / 4].2 ≠ (simpleEdgeIndices G)[t.val / 4].1 :=
      ne_of_gt ((mem_simpleEdgeIndices_iff G _).mp (List.getElem_mem (by omega))).1
    have hmod : t.val % 4 = 0 ∨ t.val % 4 = 1 ∨ t.val % 4 = 2 ∨ t.val % 4 = 3 := by omega
    rcases hmod with hr | hr | hr | hr
    · simp only [hr, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 3 by decide, ↓reduceIte]
      split_ifs <;> simp
    · simp only [hr, ↓reduceIte]
      rw [hdiff]
      by_cases h1 : i.val = (simpleEdgeIndices G)[t.val / 4].1
      · simp [h1]; norm_num
      · by_cases h2 : i.val = (simpleEdgeIndices G)[t.val / 4].2
        · simp [h2, hne12]
        · simp [h1, h2]
    · simp only [hr, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
      split_ifs <;> simp
    · simp only [hr, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [hdiff]
      by_cases h1 : i.val = (simpleEdgeIndices G)[t.val / 4].1
      · simp [h1]
      · by_cases h2 : i.val = (simpleEdgeIndices G)[t.val / 4].2
        · simp [h2, hne12]; norm_num
        · simp [h1, h2]
  · have hq : ¬ t.val / 4 + 1 < (simpleEdgeIndices G).length + 1 := by omega
    simp only [hq, ↓reduceDIte]
    have hget : row[t.val]'ht_lt = 1 := by
      dsimp only [row]
      rw [List.getElem_append_right (by
        rw [length_flatMap_four _ _ (fun e _ => by split_ifs <;> rfl)]; omega)]
      have hmem1 := List.getElem_mem (l := ([1, 1, 1, 1, 1] : List ℕ))
        (n := t.val - ((simpleEdgeIndices G).flatMap fun e =>
          if i.val == e.1 then [1, 2, 1, 0]
          else if i.val == e.2 then [1, 0, 1, 2]
          else [1, 1, 1, 1]).length)
        (by
          rw [length_flatMap_four _ _ (fun e _ => by split_ifs <;> rfl)]
          have := t.isLt; simp; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hmem1
      exact hmem1
    rw [hget]
    norm_num

/-- Exact weighted-cost scaling identity for `mlaToWeightedWiggleRows G` (`main.tex:826`): for
every `p ≥ 1`, graph `G`, and row permutation `π`, the weighted `p`-wiggle cost equals
`4 * mlaCost G pOrd`. -/
theorem weightedPWiggleCost_mlaToWeightedWiggleRows {p : ℕ} (hp : 1 ≤ p) (G : Graph)
    (π : Equiv.Perm (Fin (mlaToWeightedWiggleRows G).length)) :
    weightedPWiggleCost p
        (matrixOfNatRows (mlaToWeightedWiggleRows G)
          (4 * ((simpleEdgeIndices G).length + 1) + 1)) π =
      4 * (mlaCost G (List.ofFn fun i : Fin (mlaToWeightedWiggleRows G).length =>
        G.distinctVertices.getD (π i).val 0) : ℝ) := by
  have hlen : (mlaToWeightedWiggleRows G).length = (mlaToWiggleRows G).length := by
    rw [mlaToWeightedWiggleRows_length, mlaToWiggleRows_length]
  let eFin : Fin (mlaToWeightedWiggleRows G).length ≃ Fin (mlaToWiggleRows G).length :=
    finCongr hlen
  let π' : Equiv.Perm (Fin (mlaToWiggleRows G).length) := eFin.symm.trans (π.trans eFin)
  have hmat_eq : ∀ (i : Fin (mlaToWeightedWiggleRows G).length)
      (t : Fin (4 * ((simpleEdgeIndices G).length + 1) + 1)),
      matrixOfNatRows (mlaToWeightedWiggleRows G)
          (4 * ((simpleEdgeIndices G).length + 1) + 1) i t =
        unweightedToWeighted
          (matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)) 1
          (eFin i) t :=
    fun i t => matrixOfNatRows_mlaToWeightedWiggleRows_apply G i t
  have hcost_eq :
      weightedPWiggleCost p
          (matrixOfNatRows (mlaToWeightedWiggleRows G)
            (4 * ((simpleEdgeIndices G).length + 1) + 1)) π =
        weightedPWiggleCost p
          (unweightedToWeighted
            (matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)) 1) π' := by
    rw [weightedPWiggleCost_eq_sum, weightedPWiggleCost_eq_sum]
    refine Fintype.sum_equiv eFin _ _ fun i => Finset.sum_congr rfl fun t _ => ?_
    have hbw :
        borderWeight (matrixOfNatRows (mlaToWeightedWiggleRows G)
            (4 * ((simpleEdgeIndices G).length + 1) + 1)) π i t =
          borderWeight (unweightedToWeighted
            (matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)) 1)
            π' (eFin i) t := by
      rw [borderWeight_eq, borderWeight_eq]
      have hπi : eFin (π i) = π' (eFin i) := by simp [π']
      by_cases hi : i.val + 1 < (mlaToWeightedWiggleRows G).length
      · have hi' : (eFin i).val + 1 < (mlaToWiggleRows G).length := by
          change i.val + 1 < (mlaToWiggleRows G).length; omega
        have hπi1 : eFin (π ⟨i.val + 1, hi⟩) = π' ⟨(eFin i).val + 1, hi'⟩ := by
          have : eFin ⟨i.val + 1, hi⟩ = ⟨(eFin i).val + 1, hi'⟩ := Fin.ext rfl
          rw [← this]; simp [π']
        simp only [hi, hi', ↓reduceDIte, hmat_eq, hπi, hπi1]
      · have hi' : ¬ (eFin i).val + 1 < (mlaToWiggleRows G).length := by
          change ¬ i.val + 1 < (mlaToWiggleRows G).length; omega
        simp only [hi, hi', ↓reduceDIte, hmat_eq, hπi]
    have hw :
        wiggle (matrixOfNatRows (mlaToWeightedWiggleRows G)
            (4 * ((simpleEdgeIndices G).length + 1) + 1)) π (i.val + 1) t =
          wiggle (unweightedToWeighted
            (matrixOfNatRows (mlaToWiggleRows G) ((simpleEdgeIndices G).length + 1)) 1)
            π' ((eFin i).val + 1) t := by
      rw [wiggle_eq_sum, wiggle_eq_sum]
      refine Finset.sum_bij (fun (k : Fin (mlaToWeightedWiggleRows G).length) _ => eFin k)
        (fun k hk => by
          have := (Finset.mem_filter.mp hk).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eFin] using this⟩)
        (fun _ _ _ _ h => eFin.injective h)
        (fun k hk => ⟨eFin.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hk).2; simpa [eFin] using this⟩, eFin.apply_symm_apply k⟩)
        (fun k _ => by
          have hπk : eFin (π k) = π' (eFin k) := by simp [π']
          simp only [hmat_eq, hπk])
    rw [hbw, hw]
  rw [hcost_eq, weightedPWiggleCost_unweightedToWeighted hp (mlaToWiggleRows_isBalanced G) 1 π',
    mul_one, lemma_linarr_reduction hp G π']
  have hlist :
      (List.ofFn fun i : Fin (mlaToWiggleRows G).length =>
          G.distinctVertices.getD (π' i).val 0) =
        List.ofFn fun i : Fin (mlaToWeightedWiggleRows G).length =>
          G.distinctVertices.getD (π i).val 0 := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    simp only [List.getElem_ofFn, π', eFin]
    rfl
  rw [hlist]

end Papers.arxiv_2506_21175
