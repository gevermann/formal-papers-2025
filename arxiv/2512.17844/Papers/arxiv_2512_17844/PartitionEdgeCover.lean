module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17844.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Partition Edge Cover to Weighted Budgeted Matching (`lem:PEC-WBM`)

This module formalizes the first stage of Section 4 of Dabas–Khuller–Rivkin (`arXiv:2512.17844`,
`main.tex:598-614`), reducing Weighted Partition Edge Cover (`W-PEC`) on `(n, m)` to Weighted
Budgeted Matching (`WBM`) on `(2n, ≤ m + n)`.

## Main definitions

- `wpecToWBMGraph`, `wpecToWBMWeight`, `wpecToWBM`: auxiliary graph `G'` on `V ⊕ V` and `WBM`
  instance with `ω + 1` groups (`lem:PEC-WBM`, `main.tex:608-611`).
- `wpecRecover`: recovery of a Partition Edge Cover of `I` from a matching of `wpecToWBM I`.

## Main results

- `exists_isMaxWeightMatching`, `BMatchingInstance.exists_isOptimal`: existence of optimal
  matchings and `b`-matchings on finite graphs.
- `wpecToWBM_card_vertices`, `wpecToWBM_card_edges_le`: size bounds `2n` and `≤ m + n`.
- `exists_wbmMatching_of_wpecCover`, `wpecRecover_feasible_and_weight_le`, `lem_PEC_WBM`:
  exact feasibility equivalence and optimality-preserving solution recovery for **Lemma
  `lem:PEC-WBM`** (`main.tex:608-610`).
-/

public section

namespace Papers.arxiv_2512_17844

open Finset

/-! ### Helper Lemmas on Edge Finsets, Degrees, and Matchings -/

section Helpers

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem edgeWeight_le_of_subset {p : Sym2 V → ℝ} {F₁ F₂ : Finset (Sym2 V)}
    (hsub : F₁ ⊆ F₂) (hnn : ∀ e ∈ F₂, 0 ≤ p e) :
    edgeWeight p F₁ ≤ edgeWeight p F₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hnn e he

/-- A finite simple graph always has a maximum-weight matching (since the set of matchings is a
nonempty finite subset of `G.edgeFinset.powerset`). -/
theorem exists_isMaxWeightMatching [Finite V] (G : SimpleGraph V) (p : Sym2 V → ℝ) :
    ∃ M : Finset (Sym2 V), IsMaxWeightMatching G p M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let allM : Finset (Finset (Sym2 V)) :=
    G.edgeFinset.powerset.filter fun M ↦ IsEdgeMatching G M
  have hne : allM.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun v ↦ by simp⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image allM (edgeWeight p) hne
  refine ⟨M, (Finset.mem_filter.1 hM_mem).2, fun M' hM' ↦ hM_max M' ?_⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun e he ↦ ?_, hM'⟩
  exact SimpleGraph.mem_edgeFinset.2 (hM'.1 e he)

/-- A finite `b`-matching instance always has a maximum-weight `b`-matching. -/
theorem BMatchingInstance.exists_isOptimal [Finite V] (B : BMatchingInstance V) :
    ∃ F : Finset (Sym2 V), B.IsOptimal F := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let allF : Finset (Finset (Sym2 V)) :=
    B.G.edgeFinset.powerset.filter fun F ↦ B.IsFeasible F
  have hne : allF.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun v ↦ by simp⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image allF (edgeWeight B.weight) hne
  refine ⟨F, (Finset.mem_filter.1 hF_mem).2, fun F' hF' ↦ hF_max F' ?_⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun e he ↦ ?_, hF'⟩
  exact SimpleGraph.mem_edgeFinset.2 (hF'.1 e he)

end Helpers

/-! ### Part 1: Reduction from Weighted Partition-EC to WBM (`lem:PEC-WBM`) -/

section PECToWBM

variable {V : Type*} [Fintype V] {ω : ℕ}

/-- Whether vertex `v` is non-isolated in `G` (has at least one incident edge). -/
def HasIncidentEdge (G : SimpleGraph V) (v : V) : Prop :=
  ∃ w : V, G.Adj v w

/-- A minimum-weight neighbor of `v` in `I.G` (when `v` is non-isolated), or `none` if `v` is
isolated. -/
noncomputable def minIncidentNeighbor (I : WPECInstance V ω) (v : V) : Option V := by
  classical
  exact if h : (Finset.univ.filter fun w ↦ I.G.Adj v w).Nonempty then
    some (Finset.exists_min_image _ (fun w ↦ I.weight s(v, w)) h).choose
  else
    none

/-- Minimum weight of an edge incident to `v` in `I.G` (`0` if `v` is isolated). -/
noncomputable def minIncidentWeight (I : WPECInstance V ω) (v : V) : ℝ :=
  match minIncidentNeighbor I v with
  | some w => I.weight s(v, w)
  | none => 0

theorem minIncidentNeighbor_spec (I : WPECInstance V ω) {v : V} (hv : HasIncidentEdge I.G v) :
    ∃ w : V, minIncidentNeighbor I v = some w ∧ I.G.Adj v w ∧
      minIncidentWeight I v = I.weight s(v, w) ∧
      ∀ u : V, I.G.Adj v u → minIncidentWeight I v ≤ I.weight s(v, u) := by
  classical
  have hne : (Finset.univ.filter fun w ↦ I.G.Adj v w).Nonempty := by
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩
  have hspec := (Finset.exists_min_image _ (fun w ↦ I.weight s(v, w)) hne).choose_spec
  set w := (Finset.exists_min_image _ (fun w ↦ I.weight s(v, w)) hne).choose
  have hsome : minIncidentNeighbor I v = some w := by
    simp [minIncidentNeighbor, hne, w]
  refine ⟨w, hsome, (Finset.mem_filter.1 hspec.1).2, by simp [minIncidentWeight, hsome], ?_⟩
  intro u hu
  rw [minIncidentWeight, hsome]
  exact hspec.2 u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)

theorem minIncidentWeight_nonneg (I : WPECInstance V ω) (v : V) : 0 ≤ minIncidentWeight I v := by
  by_cases hv : HasIncidentEdge I.G v
  · obtain ⟨w, _, hadj, hwt, _⟩ := minIncidentNeighbor_spec I hv
    rw [hwt]
    exact I.weight_nonneg s(v, w) (by simpa [SimpleGraph.mem_edgeSet] using hadj)
  · classical
    have hnot : ¬ (Finset.univ.filter fun w ↦ I.G.Adj v w).Nonempty := by
      rintro ⟨w, hw⟩
      exact hv ⟨w, (Finset.mem_filter.1 hw).2⟩
    simp [minIncidentWeight, minIncidentNeighbor, hnot]

/-- The auxiliary graph `G'` on `V ⊕ V` of Lemma `lem:PEC-WBM` (`main.tex:608-611`): keeps all
original edges of `G` on the left copy `Sum.inl V` and connects each non-isolated vertex
`Sum.inl v` to its own auxiliary partner `Sum.inr v`. -/
def wpecToWBMGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl v, Sum.inr w => v = w ∧ HasIncidentEdge G v
    | Sum.inr w, Sum.inl v => v = w ∧ HasIncidentEdge G v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl v => exact G.loopless.irrefl v h
    | inr v => exact h⟩

/-- Edge weights on `G'`: original edge weight `p(e)` on `G`, and `minIncidentWeight I v` on each
auxiliary edge `(Sum.inl v, Sum.inr v)`. -/
noncomputable def wpecToWBMWeight (I : WPECInstance V ω) : Sym2 (V ⊕ V) → ℝ :=
  Sym2.lift ⟨fun x y ↦
    match x, y with
    | Sum.inl u, Sum.inl v => I.weight s(u, v)
    | Sum.inl v, Sum.inr _ => minIncidentWeight I v
    | Sum.inr _, Sum.inl v => minIncidentWeight I v
    | Sum.inr _, Sum.inr _ => 0,
    fun x y ↦ by
      cases x <;> cases y <;> simp [Sym2.eq_swap]⟩

/-- The Weighted Budgeted Matching instance on `V ⊕ V` with `ω + 1` groups constructed from a
Weighted Partition Edge Cover instance `I` (`lem:PEC-WBM`, `main.tex:608-611`). The extra group
`Fin.last ω` contains all auxiliary vertices `Sum.inr v` with requirement `0`. -/
noncomputable def wpecToWBM (I : WPECInstance V ω) : WBMInstance (V ⊕ V) (ω + 1) where
  G := wpecToWBMGraph I.G
  weight := wpecToWBMWeight I
  weight_nonneg e he := by
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          exact I.weight_nonneg s(u, v)
            (by simpa [wpecToWBMGraph, SimpleGraph.mem_edgeSet] using he)
        | inr w =>
          simpa [wpecToWBMWeight] using minIncidentWeight_nonneg I u
      | inr w =>
        cases y with
        | inl v =>
          simpa [wpecToWBMWeight] using minIncidentWeight_nonneg I v
        | inr z =>
          simp [wpecToWBMGraph, SimpleGraph.mem_edgeSet] at he
  group x :=
    match x with
    | Sum.inl v => (I.group v).castSucc
    | Sum.inr _ => Fin.last ω
  req := Fin.snoc I.req 0

/-- Vertex count of `wpecToWBM I` is `2n` (`lem:PEC-WBM`). -/
theorem wpecToWBM_card_vertices :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V := by
  rw [Fintype.card_sum, two_mul]

/-- Edge count of `wpecToWBM I` is at most `m + n` (`lem:PEC-WBM`). -/
theorem wpecToWBM_card_edges_le (I : WPECInstance V ω) :
    (edgeFinsetOf (wpecToWBM I).G).card ≤ (edgeFinsetOf I.G).card + Fintype.card V := by
  classical
  rw [edgeFinsetOf_eq_edgeFinset, edgeFinsetOf_eq_edgeFinset]
  let orig : Finset (Sym2 (V ⊕ V)) := I.G.edgeFinset.image (Sym2.map Sum.inl)
  let aux : Finset (Sym2 (V ⊕ V)) := Finset.univ.image fun v : V ↦ s(Sum.inl v, Sum.inr v)
  have hsub : (wpecToWBM I).G.edgeFinset ⊆ orig ∪ aux := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨s(u, v), ?_, by simp⟩)
          exact SimpleGraph.mem_edgeFinset.2 (by simpa [wpecToWBM, wpecToWBMGraph] using he)
        | inr w =>
          have hvw : u = w := (by simpa [wpecToWBM, wpecToWBMGraph] using he : u = w ∧ _).1
          subst hvw
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩)
      | inr w =>
        cases y with
        | inl v =>
          have hvw : v = w := (by simpa [wpecToWBM, wpecToWBMGraph] using he : v = w ∧ _).1
          subst hvw
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, Finset.mem_univ _, ?_⟩)
          exact Sym2.eq_swap
        | inr z =>
          simp [wpecToWBM, wpecToWBMGraph, SimpleGraph.mem_edgeSet] at he
  calc (wpecToWBM I).G.edgeFinset.card
      ≤ (orig ∪ aux).card := Finset.card_le_card hsub
    _ ≤ orig.card + aux.card := Finset.card_union_le _ _
    _ ≤ I.G.edgeFinset.card + Fintype.card V :=
        Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans_eq Finset.card_univ)

section DecidableCover

variable [DecidableEq V]

omit [Fintype V] in
/-- Star-forest pruning: every edge cover `F ⊆ E(G)` contains a subcover `F' ⊆ F` covering the
exact same vertices, of no greater weight, in which no edge joins two vertices of degree `≥ 2`. -/
private theorem exists_starForest_subcover (I : WPECInstance V ω) {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, e ∈ I.G.edgeSet) :
    ∃ F' ⊆ F,
      coveredVertices F' = coveredVertices F ∧
      edgeWeight I.weight F' ≤ edgeWeight I.weight F ∧
      ∀ u v : V, s(u, v) ∈ F' → edgeDeg F' u ≤ 1 ∨ edgeDeg F' v ≤ 1 := by
  classical
  suffices h : ∀ (k : ℕ) (F : Finset (Sym2 V)), F.card ≤ k → (∀ e ∈ F, e ∈ I.G.edgeSet) →
      ∃ F' ⊆ F,
        coveredVertices F' = coveredVertices F ∧
        edgeWeight I.weight F' ≤ edgeWeight I.weight F ∧
        ∀ u v : V, s(u, v) ∈ F' → edgeDeg F' u ≤ 1 ∨ edgeDeg F' v ≤ 1 from
    h F.card F le_rfl hF
  intro k
  induction k with
  | zero =>
    intro F hcard _
    have hF0 : F = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    subst hF0
    exact ⟨∅, Subset.rfl, rfl, le_rfl, fun _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
    intro F hcard hF
    by_cases hred : ∃ u v : V, s(u, v) ∈ F ∧ 2 ≤ edgeDeg F u ∧ 2 ≤ edgeDeg F v
    · obtain ⟨u, v, huv, hdu, hdv⟩ := hred
      let F1 := F.erase s(u, v)
      have hF1_sub : F1 ⊆ F := Finset.erase_subset _ _
      have hF1_card : F1.card ≤ k := by
        rw [Finset.card_erase_of_mem huv]
        omega
      have hcov_eq : coveredVertices F1 = coveredVertices F := by
        ext x
        rw [← edgeDeg_pos_iff, ← edgeDeg_pos_iff, edgeDeg_erase_of_mem huv]
        by_cases hx : x ∈ s(u, v)
        · rw [ite_eq_left hx]
          rcases Sym2.mem_iff.1 hx with rfl | rfl <;> omega
        · rw [ite_eq_right hx]
      have hwt_le : edgeWeight I.weight F1 ≤ edgeWeight I.weight F :=
        edgeWeight_le_of_subset hF1_sub fun e he ↦ I.weight_nonneg e (hF e he)
      obtain ⟨F', hF'sub, hF'cov, hF'wt, hF'star⟩ :=
        ih F1 hF1_card (fun e he ↦ hF e (hF1_sub he))
      exact ⟨F', hF'sub.trans hF1_sub, hF'cov.trans hcov_eq, hF'wt.trans hwt_le, hF'star⟩
    · push Not at hred
      refine ⟨F, Subset.rfl, rfl, le_rfl, fun u v huv ↦ ?_⟩
      by_cases hdu : edgeDeg F u ≤ 1
      · exact Or.inl hdu
      · exact Or.inr (Nat.lt_succ_iff.1 (hred u v huv (by omega)))

/-- Forward direction of Lemma `lem:PEC-WBM`: every feasible Partition Edge Cover `F` of `I`
yields a feasible Weighted Budgeted Matching `M` of `wpecToWBM I` of weight at most `p(F)`. -/
theorem exists_wbmMatching_of_wpecCover (I : WPECInstance V ω) {F : Finset (Sym2 V)}
    (hF : I.IsFeasibleCover F) :
    ∃ M : Finset (Sym2 (V ⊕ V)),
      (wpecToWBM I).IsFeasibleMatching M ∧
      edgeWeight (wpecToWBM I).weight M ≤ edgeWeight I.weight F := by
  classical
  obtain ⟨F', hF'sub, hF'cov, hF'wt, hF'star⟩ := exists_starForest_subcover I hF.1
  have hF'_edges : ∀ e ∈ F', e ∈ I.G.edgeSet := fun e he ↦ hF.1 e (hF'sub he)
  let centers : Finset V := (coveredVertices F').filter fun c ↦ 2 ≤ edgeDeg F' c
  have hrep_ex (c : V) (hc : c ∈ centers) : ∃ e ∈ F', c ∈ e :=
    mem_coveredVertices.1 (Finset.mem_filter.1 hc).1
  let repEdge (c : V) : Option (Sym2 V) :=
    if hc : c ∈ centers then some (hrep_ex c hc).choose else none
  let edgeToMatch (e : Sym2 V) : Sym2 (V ⊕ V) :=
    if h : ∃ c ∈ centers, c ∈ e then
      let c := h.choose
      if repEdge c = some e then
        e.map Sum.inl
      else
        if hu : ∃ u : V, e = s(c, u) then
          s(Sum.inl hu.choose, Sum.inr hu.choose)
        else
          e.map Sum.inl
    else
      e.map Sum.inl
  have hcenter_unique {e : Sym2 V} (he : e ∈ F') {c₁ c₂ : V}
      (hc₁ : c₁ ∈ centers) (h1 : c₁ ∈ e) (hc₂ : c₂ ∈ centers) (h2 : c₂ ∈ e) : c₁ = c₂ := by
    by_contra hne
    have heq : e = s(c₁, c₂) := (Sym2.mem_and_mem_iff hne).1 ⟨h1, h2⟩
    rw [heq] at he
    have hst := hF'star c₁ c₂ he
    have hd1 : 2 ≤ edgeDeg F' c₁ := (Finset.mem_filter.1 hc₁).2
    have hd2 : 2 ≤ edgeDeg F' c₂ := (Finset.mem_filter.1 hc₂).2
    omega
  have hleaf_of_center {e : Sym2 V} (he : e ∈ F') {c u : V} (hc : c ∈ centers)
      (heq : e = s(c, u)) : u ≠ c ∧ edgeDeg F' u = 1 ∧ u ∉ centers := by
    have hadj : I.G.Adj c u := by
      have := hF'_edges e he
      rw [heq, SimpleGraph.mem_edgeSet] at this
      exact this
    have hne : u ≠ c := (I.G.ne_of_adj hadj).symm
    have hdc : 2 ≤ edgeDeg F' c := (Finset.mem_filter.1 hc).2
    have hdu_le : edgeDeg F' u ≤ 1 := by
      rcases hF'star c u (heq ▸ he) with h1 | h2
      · omega
      · exact h2
    have hdu_pos : 0 < edgeDeg F' u :=
      edgeDeg_pos_iff.2 (mem_coveredVertices.2 ⟨e, he, by simp [heq]⟩)
    refine ⟨hne, by omega, fun hu ↦ ?_⟩
    have := (Finset.mem_filter.1 hu).2
    omega
  have hedgeToMatch_case {e : Sym2 V} (he : e ∈ F') :
      ((∀ c ∈ centers, c ∉ e) ∧ edgeToMatch e = e.map Sum.inl) ∨
      (∃ c ∈ centers, c ∈ e ∧ repEdge c = some e ∧ edgeToMatch e = e.map Sum.inl) ∨
      (∃ c ∈ centers, ∃ u : V, e = s(c, u) ∧ repEdge c ≠ some e ∧
        u ≠ c ∧ edgeDeg F' u = 1 ∧ u ∉ centers ∧
        edgeToMatch e = s(Sum.inl u, Sum.inr u)) := by
    by_cases hc : ∃ c ∈ centers, c ∈ e
    · set c := hc.choose
      have hc_mem : c ∈ centers := hc.choose_spec.1
      have hc_in : c ∈ e := hc.choose_spec.2
      by_cases hrep : repEdge c = some e
      · refine Or.inr (Or.inl ⟨c, hc_mem, hc_in, hrep, ?_⟩)
        simp [edgeToMatch, hc, hrep, c]
      · have hu_ex : ∃ u : V, e = s(c, u) := Sym2.mem_iff_exists.1 hc_in
        set u := hu_ex.choose
        have heq : e = s(c, u) := hu_ex.choose_spec
        obtain ⟨hne, hdu, huc⟩ := hleaf_of_center he hc_mem heq
        refine Or.inr (Or.inr ⟨c, hc_mem, u, heq, hrep, hne, hdu, huc, ?_⟩)
        simp [edgeToMatch, hc, hrep, hu_ex, c, u]
    · push Not at hc
      refine Or.inl ⟨hc, ?_⟩
      simp only [edgeToMatch]
      have hnot : ¬ ∃ c ∈ centers, c ∈ e := by push Not; exact hc
      rw [dite_eq_right hnot]
  let M : Finset (Sym2 (V ⊕ V)) := F'.image edgeToMatch
  have hwt_each (e : Sym2 V) (he : e ∈ F') :
      (wpecToWBM I).weight (edgeToMatch e) ≤ I.weight e := by
    rcases hedgeToMatch_case he with ⟨_, hmap⟩ | ⟨_, _, _, _, hmap⟩ |
        ⟨c, _, u, heq, _, _, _, _, hmap⟩
    · rw [hmap]
      induction e using Sym2.ind with
      | _ a b => simp [wpecToWBM, wpecToWBMWeight]
    · rw [hmap]
      induction e using Sym2.ind with
      | _ a b => simp [wpecToWBM, wpecToWBMWeight]
    · rw [hmap]
      have hadj : I.G.Adj u c := by
        have := hF'_edges e he
        rw [heq, SimpleGraph.mem_edgeSet] at this
        exact this.symm
      obtain ⟨_, _, _, _, hmin⟩ := minIncidentNeighbor_spec I ⟨c, hadj⟩
      calc (wpecToWBM I).weight s(Sum.inl u, Sum.inr u)
          = minIncidentWeight I u := by simp [wpecToWBM, wpecToWBMWeight]
        _ ≤ I.weight s(u, c) := hmin c hadj
        _ = I.weight e := by rw [heq, Sym2.eq_swap]
  have hM_edges : ∀ e' ∈ M, e' ∈ (wpecToWBM I).G.edgeSet := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
    rcases hedgeToMatch_case he with ⟨_, hmap⟩ | ⟨_, _, _, _, hmap⟩ |
        ⟨c, _, u, heq, _, _, _, _, hmap⟩
    · rw [hmap]
      have hedge := hF'_edges e he
      induction e using Sym2.ind with
      | _ a b => simpa [wpecToWBM, wpecToWBMGraph] using hedge
    · rw [hmap]
      have hedge := hF'_edges e he
      induction e using Sym2.ind with
      | _ a b => simpa [wpecToWBM, wpecToWBMGraph] using hedge
    · rw [hmap]
      have hadj : I.G.Adj u c := by
        have := hF'_edges e he
        rw [heq, SimpleGraph.mem_edgeSet] at this
        exact this.symm
      exact ⟨rfl, c, hadj⟩
  have hM_deg : ∀ x : V ⊕ V, edgeDeg M x ≤ 1 := by
    intro x
    rw [edgeDeg_eq_card_filter, Finset.card_le_one]
    intro e₁' he₁' e₂' he₂'
    rw [Finset.mem_filter] at he₁' he₂'
    obtain ⟨e₁, he₁F, rfl⟩ := Finset.mem_image.1 he₁'.1
    obtain ⟨e₂, he₂F, rfl⟩ := Finset.mem_image.1 he₂'.1
    have hx₁ : x ∈ edgeToMatch e₁ := he₁'.2
    have hx₂ : x ∈ edgeToMatch e₂ := he₂'.2
    suffices e₁ = e₂ by rw [this]
    cases x with
    | inr v =>
      have getLeaf (e : Sym2 V) (he : e ∈ F') (hv : Sum.inr v ∈ edgeToMatch e) :
          v ∈ e ∧ edgeDeg F' v = 1 := by
        rcases hedgeToMatch_case he with ⟨_, hmap⟩ | ⟨_, _, _, _, hmap⟩ |
            ⟨c, _, u, heq, _, _, hdu, _, hmap⟩
        · rw [hmap, Sym2.mem_map] at hv
          obtain ⟨a, _, ha⟩ := hv; cases ha
        · rw [hmap, Sym2.mem_map] at hv
          obtain ⟨a, _, ha⟩ := hv; cases ha
        · rw [hmap, Sym2.mem_iff] at hv
          rcases hv with h | h
          · cases h
          · injection h with hvu; subst hvu
            exact ⟨by simp [heq], hdu⟩
      obtain ⟨hv1, hdeg1⟩ := getLeaf e₁ he₁F hx₁
      obtain ⟨hv2, _⟩ := getLeaf e₂ he₂F hx₂
      have hcard1 : (F'.filter fun e ↦ v ∈ e).card ≤ 1 := by
        simpa [edgeDeg_eq_card_filter] using hdeg1.le
      exact Finset.card_le_one.1 hcard1 e₁ (Finset.mem_filter.2 ⟨he₁F, hv1⟩)
        e₂ (Finset.mem_filter.2 ⟨he₂F, hv2⟩)
    | inl v =>
      have getInl (e : Sym2 V) (he : e ∈ F') (hv : Sum.inl v ∈ edgeToMatch e) :
          v ∈ e ∧ (v ∈ centers → repEdge v = some e) := by
        rcases hedgeToMatch_case he with ⟨hno, hmap⟩ | ⟨c, hc, hce, hrep, hmap⟩ |
            ⟨c, hc, u, heq, _, _, _, huc, hmap⟩
        · rw [hmap, Sym2.mem_map] at hv
          obtain ⟨a, hae, hav⟩ := hv
          injection hav with hav
          exact ⟨hav ▸ hae, fun hvc ↦ absurd (hav ▸ hae) (hno v hvc)⟩
        · rw [hmap, Sym2.mem_map] at hv
          obtain ⟨a, hae, hav⟩ := hv
          injection hav with hav
          exact ⟨hav ▸ hae, fun hvc ↦ by
            rw [hcenter_unique he hvc (hav ▸ hae) hc hce]
            exact hrep⟩
        · rw [hmap, Sym2.mem_iff] at hv
          rcases hv with h | h
          · injection h with hvu; subst hvu
            exact ⟨by simp [heq], fun hvc ↦ absurd hvc huc⟩
          · cases h
      obtain ⟨hv1, hrep1⟩ := getInl e₁ he₁F hx₁
      obtain ⟨hv2, hrep2⟩ := getInl e₂ he₂F hx₂
      by_cases hvc : v ∈ centers
      · have h1 := hrep1 hvc
        have h2 := hrep2 hvc
        rw [h1] at h2
        exact Option.some.inj h2
      · have hdeg_le : edgeDeg F' v ≤ 1 := by
          have hv_cov : v ∈ coveredVertices F' := mem_coveredVertices.2 ⟨e₁, he₁F, hv1⟩
          by_contra hgt
          exact hvc (Finset.mem_filter.2 ⟨hv_cov, by omega⟩)
        exact Finset.card_le_one.1 hdeg_le e₁ (Finset.mem_filter.2 ⟨he₁F, hv1⟩)
          e₂ (Finset.mem_filter.2 ⟨he₂F, hv2⟩)
  have hcov_sub : ∀ v ∈ coveredVertices F', Sum.inl v ∈ coveredVertices M := by
    intro v hv
    by_cases hvc : v ∈ centers
    · set e := (hrep_ex v hvc).choose
      have heF : e ∈ F' := (hrep_ex v hvc).choose_spec.1
      have hve : v ∈ e := (hrep_ex v hvc).choose_spec.2
      have hrep : repEdge v = some e := by simp [repEdge, hvc, e]
      have hmap : edgeToMatch e = e.map Sum.inl := by
        rcases hedgeToMatch_case heF with ⟨_, hm⟩ | ⟨_, _, _, _, hm⟩ |
            ⟨c, hc, u, heq, hne, _, _, _, _⟩
        · exact hm
        · exact hm
        · have hcv : c = v := hcenter_unique heF hc (by simp [heq]) hvc hve
          exact absurd (hcv ▸ hrep) hne
      refine mem_coveredVertices.2 ⟨edgeToMatch e, Finset.mem_image_of_mem _ heF, ?_⟩
      rw [hmap, Sym2.mem_map]
      exact ⟨v, hve, rfl⟩
    · obtain ⟨e, heF, hve⟩ := mem_coveredVertices.1 hv
      refine mem_coveredVertices.2 ⟨edgeToMatch e, Finset.mem_image_of_mem _ heF, ?_⟩
      rcases hedgeToMatch_case heF with ⟨_, hm⟩ | ⟨_, _, _, _, hm⟩ |
          ⟨c, hc, u, heq, _, _, _, _, hm⟩
      · rw [hm, Sym2.mem_map]; exact ⟨v, hve, rfl⟩
      · rw [hm, Sym2.mem_map]; exact ⟨v, hve, rfl⟩
      · rw [hm, Sym2.mem_iff]
        rw [heq, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact absurd hc hvc
        · exact Or.inl rfl
  refine ⟨M, ⟨⟨hM_edges, hM_deg⟩, fun g ↦ ?_⟩, ?_⟩
  · refine Fin.lastCases ?_ (fun g0 ↦ ?_) g
    · simp [wpecToWBM]
    · simp only [wpecToWBM, Fin.snoc_castSucc]
      have hsub_g : ((coveredVertices F).filter fun v ↦ I.group v = g0).image Sum.inl ⊆
          (coveredVertices M).filter fun x ↦
            (match x with | Sum.inl v => (I.group v).castSucc | Sum.inr _ => Fin.last ω) =
              g0.castSucc := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hcov_sub v (hF'cov.symm ▸ hv.1), congrArg Fin.castSucc hv.2⟩
      calc I.req g0 ≤ ((coveredVertices F).filter fun v ↦ I.group v = g0).card := hF.2 g0
        _ = (((coveredVertices F).filter fun v ↦ I.group v = g0).image Sum.inl).card :=
            (Finset.card_image_of_injective _ Sum.inl_injective).symm
        _ ≤ _ := Finset.card_le_card hsub_g
  · calc edgeWeight (wpecToWBM I).weight M
        ≤ ∑ e ∈ F', (wpecToWBM I).weight (edgeToMatch e) :=
          Finset.sum_image_le_of_nonneg fun e he ↦ (wpecToWBM I).weight_nonneg e (hM_edges e he)
      _ ≤ ∑ e ∈ F', I.weight e := Finset.sum_le_sum hwt_each
      _ ≤ edgeWeight I.weight F := hF'wt

/-- Recover a Partition Edge Cover of `I` from a matching `M` in `wpecToWBM I` (`lem:PEC-WBM`):
keeps every original edge of `G` and replaces each auxiliary edge `(Sum.inl v, Sum.inr v)` by
a minimum-weight edge incident to `v` in `G`. -/
noncomputable def wpecRecover (I : WPECInstance V ω) (M : Finset (Sym2 (V ⊕ V))) :
    Finset (Sym2 V) := by
  classical
  let mapEdge : Sym2 (V ⊕ V) → Option (Sym2 V) :=
    Sym2.lift ⟨fun x y ↦
      match x, y with
      | Sum.inl u, Sum.inl v => some s(u, v)
      | Sum.inl v, Sum.inr _ => (minIncidentNeighbor I v).map fun w ↦ s(v, w)
      | Sum.inr _, Sum.inl v => (minIncidentNeighbor I v).map fun w ↦ s(v, w)
      | Sum.inr _, Sum.inr _ => none,
      fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
  exact M.biUnion fun e ↦ (mapEdge e).toFinset

/-- Backward direction of Lemma `lem:PEC-WBM`: `wpecRecover I M` is a feasible Partition Edge
Cover of `I` whose weight is at most the weight of `M` in `wpecToWBM I`. -/
theorem wpecRecover_feasible_and_weight_le (I : WPECInstance V ω) {M : Finset (Sym2 (V ⊕ V))}
    (hM : (wpecToWBM I).IsFeasibleMatching M) :
    I.IsFeasibleCover (wpecRecover I M) ∧
      edgeWeight I.weight (wpecRecover I M) ≤ edgeWeight (wpecToWBM I).weight M := by
  classical
  let mapEdge : Sym2 (V ⊕ V) → Option (Sym2 V) :=
    Sym2.lift ⟨fun x y ↦
      match x, y with
      | Sum.inl u, Sum.inl v => some s(u, v)
      | Sum.inl v, Sum.inr _ => (minIncidentNeighbor I v).map fun w ↦ s(v, w)
      | Sum.inr _, Sum.inl v => (minIncidentNeighbor I v).map fun w ↦ s(v, w)
      | Sum.inr _, Sum.inr _ => none,
      fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
  have hmap_spec (e : Sym2 (V ⊕ V)) (he : e ∈ M) :
      ∃ e' : Sym2 V, mapEdge e = some e' ∧ e' ∈ I.G.edgeSet ∧
        I.weight e' = (wpecToWBM I).weight e ∧
        ∀ v : V, Sum.inl v ∈ e → v ∈ e' := by
    have hedge := hM.1.1 e he
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          refine ⟨s(u, v), by simp [mapEdge], by simpa [wpecToWBM, wpecToWBMGraph] using hedge,
            by simp [wpecToWBM, wpecToWBMWeight], fun z hz ↦ ?_⟩
          rcases Sym2.mem_iff.1 hz with h | h <;> injection h with h <;> subst h <;> simp
        | inr w =>
          have hv : HasIncidentEdge I.G u :=
            (by simpa [wpecToWBM, wpecToWBMGraph] using hedge : u = w ∧ _).2
          obtain ⟨z, hsome, hadj, hwt, _⟩ := minIncidentNeighbor_spec I hv
          refine ⟨s(u, z), by simp [mapEdge, hsome], by simpa [SimpleGraph.mem_edgeSet] using hadj,
            by simp [wpecToWBM, wpecToWBMWeight, hwt], fun q hq ↦ ?_⟩
          rcases Sym2.mem_iff.1 hq with h | h
          · injection h with h; subst h; simp
          · cases h
      | inr w =>
        cases y with
        | inl v =>
          have hv : HasIncidentEdge I.G v :=
            (by simpa [wpecToWBM, wpecToWBMGraph] using hedge : v = w ∧ _).2
          obtain ⟨z, hsome, hadj, hwt, _⟩ := minIncidentNeighbor_spec I hv
          refine ⟨s(v, z), by simp [mapEdge, hsome], by simpa [SimpleGraph.mem_edgeSet] using hadj,
            by simp [wpecToWBM, wpecToWBMWeight, hwt], fun q hq ↦ ?_⟩
          rcases Sym2.mem_iff.1 hq with h | h
          · cases h
          · injection h with h; subst h; simp
        | inr z =>
          simp [wpecToWBM, wpecToWBMGraph, SimpleGraph.mem_edgeSet] at hedge
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e' he'
    simp only [wpecRecover, Finset.mem_biUnion, Option.mem_toFinset] at he'
    obtain ⟨e, heM, he_eq⟩ := he'
    obtain ⟨e'', hm, hedge, _, _⟩ := hmap_spec e heM
    change mapEdge e = some e' at he_eq
    rw [hm] at he_eq
    injection he_eq with heq
    exact heq ▸ hedge
  · intro g
    have hsub : ((coveredVertices M).filter fun x ↦ (wpecToWBM I).group x = g.castSucc) ⊆
        ((coveredVertices (wpecRecover I M)).filter fun v ↦ I.group v = g).image Sum.inl := by
      intro x hx
      rw [Finset.mem_filter] at hx
      cases x with
      | inr w =>
        have hne : Fin.last ω ≠ g.castSucc := (Fin.castSucc_lt_last g).ne'
        exact absurd hx.2 hne
      | inl v =>
        refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
        · obtain ⟨e, heM, hve⟩ := mem_coveredVertices.1 hx.1
          obtain ⟨e', hm, _, _, hcov⟩ := hmap_spec e heM
          refine mem_coveredVertices.2 ⟨e', ?_, hcov v hve⟩
          simp only [wpecRecover, Finset.mem_biUnion, Option.mem_toFinset]
          exact ⟨e, heM, hm⟩
        · exact Fin.castSucc_injective ω hx.2
    have hreq := hM.2 g.castSucc
    simp only [wpecToWBM, Fin.snoc_castSucc] at hreq
    calc I.req g
        ≤ ((coveredVertices M).filter fun x ↦ (wpecToWBM I).group x = g.castSucc).card := hreq
      _ ≤ (((coveredVertices (wpecRecover I M)).filter
            fun v ↦ I.group v = g).image Sum.inl).card :=
          Finset.card_le_card hsub
      _ = ((coveredVertices (wpecRecover I M)).filter fun v ↦ I.group v = g).card :=
          Finset.card_image_of_injective _ Sum.inl_injective
  · have hrec_eq : wpecRecover I M = M.attach.image fun e ↦ (hmap_spec e.1 e.2).choose := by
      ext e'
      simp only [wpecRecover, Finset.mem_biUnion, Option.mem_toFinset, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨e, he, hm⟩
        refine ⟨e, he, ?_⟩
        have h1 := (hmap_spec e he).choose_spec.1
        change mapEdge e = some e' at hm
        rw [h1] at hm
        exact Option.some.inj hm
      · rintro ⟨e, he, rfl⟩
        exact ⟨e, he, (hmap_spec e he).choose_spec.1⟩
    rw [hrec_eq]
    calc edgeWeight I.weight (M.attach.image fun e ↦ (hmap_spec e.1 e.2).choose)
        ≤ ∑ e ∈ M.attach, I.weight (hmap_spec e.1 e.2).choose :=
          Finset.sum_image_le_of_nonneg fun e' he' ↦ by
            obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 he'
            exact I.weight_nonneg _ (hmap_spec e.1 e.2).choose_spec.2.1
      _ = ∑ e ∈ M.attach, (wpecToWBM I).weight e.1 :=
          Finset.sum_congr rfl fun e _ ↦ (hmap_spec e.1 e.2).choose_spec.2.2.1
      _ = edgeWeight (wpecToWBM I).weight M := Finset.sum_attach M _

/-- **Lemma `lem:PEC-WBM` (`main.tex:608-610`)**: exact reduction from Weighted Partition Edge
Cover on `(n, m)` to Weighted Budgeted Matching on `(2n, ≤ m + n)` with exact feasibility
equivalence and optimality-preserving solution recovery. -/
theorem lem_PEC_WBM (I : WPECInstance V ω) :
    (Fintype.card (V ⊕ V) = 2 * Fintype.card V) ∧
    ((edgeFinsetOf (wpecToWBM I).G).card ≤ (edgeFinsetOf I.G).card + Fintype.card V) ∧
    (I.IsFeasible ↔ (wpecToWBM I).IsFeasible) ∧
    (∀ M, (wpecToWBM I).IsOptimal M → I.IsOptimal (wpecRecover I M)) := by
  classical
  refine ⟨wpecToWBM_card_vertices, wpecToWBM_card_edges_le I, ?_, ?_⟩
  · constructor
    · rintro ⟨F, hF⟩
      obtain ⟨M, hM, _⟩ := exists_wbmMatching_of_wpecCover I hF
      exact ⟨M, hM⟩
    · rintro ⟨M, hM⟩
      exact ⟨wpecRecover I M, (wpecRecover_feasible_and_weight_le I hM).1⟩
  · intro M ⟨hMfeas, hMopt⟩
    obtain ⟨hFfeas, hFwt⟩ := wpecRecover_feasible_and_weight_le I hMfeas
    refine ⟨hFfeas, fun F' hF' ↦ ?_⟩
    obtain ⟨M', hM'feas, hM'wt⟩ := exists_wbmMatching_of_wpecCover I hF'
    exact hFwt.trans ((hMopt M' hM'feas).trans hM'wt)

end DecidableCover

end PECToWBM

end Papers.arxiv_2512_17844
