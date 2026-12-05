module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenchong Chen, Mingyuan Rong, Zixiang Xu,
   "Optimal stability results on color-biased Hamilton cycles", arXiv:2507.17739 (v2),
   https://arxiv.org/abs/2507.17739. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17739.Defs

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Constructions and Additive Error-Term Optimality

This module formalizes on `SimpleGraph (Fin n)` in Lean with standard axioms the three explicit
edge-colored graph constructions introduced in Section 1 of the paper:

1. **General `r`-color extremal construction (`r ≥ 2`, `2r ∣ n`)**: `extremalGeneralGraph` and
   `extremalGeneralColoring` with `r - 1` independent parts of size `n / (2r)` and one dominant
   clique part of size `(r + 1)n / (2r)`, achieving `minDegree = (r + 1)n / (2r)`, Hamiltonicity,
   zero cycle color-bias, and `HasDominantColorStability` for every `s ≥ 1`.
2. **Symmetric `3`-color extremal construction (`3 ∣ n`)**: balanced complete tripartite graph
   `extremalThreeGraph` and edge coloring `extremalThreeColoring`, achieving `minDegree = 2n / 3`,
   Hamiltonicity, zero cycle color-bias, and `HasSymmetricTripartiteStability` for every `s ≥ 1`.
3. **Additive error-term optimality construction (`r = 2`)**: `errorOptimalityGraph` and
   `errorOptimalityColoring` with bridging clique `V₀` of size `t`, achieving
   `minDegree = (n + t) / 2 - 1`, Hamiltonicity (`2 ≤ t`), `colorBias ≤ t / 2`, and failure of
   `HasDominantColorStability` once `16 * s + 4 * t ≤ n`.

## Main declarations

- `Papers.arxiv_2507_17739.colorEdgeCount_eq_two_mul_of_indep`,
  `Papers.arxiv_2507_17739.ncard_le_colorEdgeCount_of_closed_color`,
  `Papers.arxiv_2507_17739.colorBias_eq_zero_of_forall_colorEdgeCount`,
  `Papers.arxiv_2507_17739.colorBias_eq_zero_of_tripartite`,
  `Papers.arxiv_2507_17739.not_isNearlyEmpty_of_bipartite`.
- `Papers.arxiv_2507_17739.extremalGeneralPart`,
  `Papers.arxiv_2507_17739.extremalGeneralGraph`,
  `Papers.arxiv_2507_17739.extremalGeneralColoring`,
  `Papers.arxiv_2507_17739.minDegree_extremalGeneralGraph`,
  `Papers.arxiv_2507_17739.isHamiltonian_extremalGeneralGraph`,
  `Papers.arxiv_2507_17739.colorBias_extremalGeneralColoring`,
  `Papers.arxiv_2507_17739.hasDominantColorStability_extremalGeneral`.
- `Papers.arxiv_2507_17739.extremalThreePart`, `Papers.arxiv_2507_17739.extremalThreeGraph`,
  `Papers.arxiv_2507_17739.extremalThreeColoring`,
  `Papers.arxiv_2507_17739.minDegree_extremalThreeGraph`,
  `Papers.arxiv_2507_17739.isHamiltonian_extremalThreeGraph`,
  `Papers.arxiv_2507_17739.colorBias_extremalThreeColoring`,
  `Papers.arxiv_2507_17739.hasSymmetricTripartiteStability_extremalThree`.
- `Papers.arxiv_2507_17739.errorOptimalityGraph`,
  `Papers.arxiv_2507_17739.errorOptimalityColoring`,
  `Papers.arxiv_2507_17739.minDegree_errorOptimalityGraph`,
  `Papers.arxiv_2507_17739.isHamiltonian_errorOptimalityGraph`,
  `Papers.arxiv_2507_17739.colorBias_errorOptimalityColoring_le`,
  `Papers.arxiv_2507_17739.not_hasDominantColorStability_errorOptimality`.

## Source correspondence

Corresponds to `arxiv_V2.tex`, Section 1 (Extremal construction
for general `r ≥ 2`, lines 187–192; Extremal construction for `r = 3`, lines 212–228; and the
`r = 2` error-term optimality construction, lines 268–276) and Section 3 (lines 708–709).

## Formalization Notes

See `README.md#formalization-notes` for the exact `-1` clique-degree adjustment on the `r = 2`
error-term optimality construction (`minDegree_errorOptimalityGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2507_17739

open Finset Function

/-! ### 0. Shared Finite-Graph Counting and Matching Helpers -/

private def finIco (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b

private lemma mem_finIco {n a b : ℕ} {x : Fin n} :
    x ∈ finIco n a b ↔ a ≤ x.val ∧ x.val < b := by simp [finIco]

private lemma card_finIco {n a b : ℕ} (hb : b ≤ n) : #(finIco n a b) = b - a := by
  rw [← Finset.card_range (b - a)]; symm
  refine Finset.card_bij (fun (k : ℕ) (hk : k ∈ Finset.range (b - a)) ↦
      (⟨a + k, by rw [Finset.mem_range] at hk; omega⟩ : Fin n))
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk; exact mem_finIco.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
    (fun k₁ _ k₂ _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega) (fun x hx ↦ ?_)
  rw [mem_finIco] at hx
  exact ⟨x.val - a, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩

private lemma ncard_set_Ico_fin {n a b : ℕ} (hb : b ≤ n) :
    {x : Fin n | a ≤ x.val ∧ x.val < b}.ncard = b - a := by
  rw [show {x : Fin n | a ≤ x.val ∧ x.val < b} = (finIco n a b : Set (Fin n)) by
      ext x; simp [finIco], Set.ncard_coe_finset, card_finIco hb]

private lemma disjoint_finIco {n a₁ b₁ a₂ b₂ : ℕ} (h : b₁ ≤ a₂) :
    Disjoint (finIco n a₁ b₁) (finIco n a₂ b₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by rw [mem_finIco] at hx₁ hx₂; omega

private lemma minDegree_eq_of_forall_le_of_exists_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hle : ∀ v : V, d ≤ G.degree v) (hex : ∃ v₀ : V, G.degree v₀ = d) : G.minDegree = d := by
  rcases hex with ⟨v₀, hv₀⟩; have : Nonempty V := ⟨v₀⟩
  exact le_antisymm ((G.minDegree_le_degree v₀).trans_eq hv₀)
    (G.le_minDegree_of_forall_le_degree d hle)

private lemma isHamiltonian_of_minDegree_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn : 3 ≤ n) (hdirac : n ≤ 2 * G.minDegree) : G.IsHamiltonian := by
  refine G.isHamiltonian_of_dirac (by simpa using hn) fun v ↦ ?_
  have := G.minDegree_le_degree v; rw [Fintype.card_fin]; omega

/-- In any Hamilton cycle `H`, the edges meeting an independent set `S` number `2 * S.ncard`. -/
theorem ncard_edgeSet_incident_eq_two_mul {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : G.Subgraph} (hH : IsHamiltonCycle G H)
    {S : Set V} (hS : G.IsIndepSet S) :
    (H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ S, v ∈ e}).ncard = 2 * S.ncard := by
  obtain ⟨v₀, p₀, hp₀, hHp₀⟩ := hH; have : Fintype V := hp₀.isHamiltonian_tail.fintype
  have hH' : IsHamiltonCycle G H := ⟨v₀, p₀, hp₀, hHp₀⟩
  have hle := hH'.ncard_edgeSet_incident_le S
  have hge := hH'.two_mul_ncard_le_cross_edges_add hS ∅
  rw [Set.ncard_empty, mul_zero, add_zero, Set.union_empty] at hge
  have hsub : H.edgeSet ∩ (bipartiteSubgraph G S Sᶜ).edgeSet ⊆
      H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ S, v ∈ e} := fun e ⟨heH, heB⟩ ↦ ⟨heH, by
    induction e using Sym2.ind with | _ a b =>
    rcases (bipartiteSubgraph_adj.mp heB).2 with ⟨ha, -⟩ | ⟨-, hb⟩
    · exact ⟨a, ha, Sym2.mem_mk_left _ _⟩
    · exact ⟨b, hb, Sym2.mem_mk_right _ _⟩⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _); omega

/-- If color `k` consists exactly of edges meeting an independent set `S`, then
`colorEdgeCount χ H k = 2 * S.ncard` on every Hamilton cycle `H`. -/
theorem colorEdgeCount_eq_two_mul_of_indep {V K : Type*} [DecidableEq V]
    {G : SimpleGraph V} {χ : G.EdgeLabeling K} {H : G.Subgraph} (hH : IsHamiltonCycle G H)
    {S : Set V} (hS : G.IsIndepSet S) {k : K}
    (hiff : ∀ ⦃u w : V⦄ (h : G.Adj u w), χ.get u w h = k ↔ u ∈ S ∨ w ∈ S) :
    colorEdgeCount χ H k = 2 * S.ncard := by
  rw [colorEdgeCount_def, ← ncard_edgeSet_incident_eq_two_mul hH hS]; congr 1; ext e
  induction e using Sym2.ind with | _ u w =>
  rw [mem_edgeSet_inter_labelGraph_iff]
  simp only [Set.mem_inter_iff, SimpleGraph.Subgraph.mem_edgeSet, Set.mem_ofPred_eq, Sym2.mem_iff]
  exact ⟨fun ⟨hHuw, hcol⟩ ↦ (hiff hHuw.adj_sub).mp hcol |>.elim
      (fun hu ↦ ⟨hHuw, u, hu, Or.inl rfl⟩) (fun hw ↦ ⟨hHuw, w, hw, Or.inr rfl⟩),
    fun ⟨hHuw, v, hvS, hve⟩ ↦ ⟨hHuw, (hiff hHuw.adj_sub).mpr
      (hve.elim (fun h ↦ Or.inl (h ▸ hvS)) (fun h ↦ Or.inr (h ▸ hvS)))⟩⟩

/-- If every edge incident to `S` has color `c`, then every Hamilton cycle has at least `S.ncard`
edges of color `c`. -/
theorem ncard_le_colorEdgeCount_of_closed_color {V K : Type*} [DecidableEq V]
    {G : SimpleGraph V} {χ : G.EdgeLabeling K} {H : G.Subgraph} (hH : IsHamiltonCycle G H)
    {S : Set V} {c : K} (hcol : ∀ ⦃u w : V⦄ (h : G.Adj u w), u ∈ S → χ.get u w h = c) :
    S.ncard ≤ colorEdgeCount χ H c := by
  classical
  obtain ⟨v₀, p₀, hp₀, hHp₀⟩ := hH; have : Fintype V := hp₀.isHamiltonian_tail.fintype
  have hH' : IsHamiltonCycle G H := ⟨v₀, p₀, hp₀, hHp₀⟩
  let Ec := (H.edgeSet ∩ (χ.labelGraph c).edgeSet).toFinset
  let Sf := S.toFinset
  have hsum_v : ∑ v ∈ Sf, #(Ec.filter fun e ↦ v ∈ e) = 2 * S.ncard := by
    refine (Finset.sum_congr rfl fun v hv ↦ ?_).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card' S])
    have hvS : v ∈ S := Set.mem_toFinset.mp hv
    have heq : Ec.filter (fun e ↦ v ∈ e) = ({e ∈ H.edgeSet | v ∈ e}).toFinset := by
      ext e; simp only [Ec, Finset.mem_filter, Set.mem_toFinset, Set.mem_sep_iff]
      refine ⟨fun ⟨⟨heH, _⟩, hve⟩ ↦ ⟨heH, hve⟩, fun ⟨heH, hve⟩ ↦ ⟨?_, hve⟩⟩
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet_inter_labelGraph_iff]; have hadj : H.Adj a b := heH
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨hadj, hcol hadj.adj_sub hvS⟩
      · exact ⟨hadj, (χ.get_comm v a hadj.adj_sub).trans (hcol hadj.adj_sub.symm hvS)⟩
    rw [heq, ← Set.ncard_eq_toFinset_card' _]; exact hH'.ncard_incidenceSet_eq_two v
  have hsum_swap : ∑ v ∈ Sf, #(Ec.filter fun e ↦ v ∈ e) =
      ∑ e ∈ Ec, #(Sf.filter fun v ↦ v ∈ e) := by simp only [Finset.card_filter]; exact sum_comm
  have hsum_le : ∑ e ∈ Ec, #(Sf.filter fun v ↦ v ∈ e) ≤ 2 * Ec.card := by
    refine (Finset.sum_le_sum fun e _ ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    induction e using Sym2.ind with | _ a b =>
    exact (Finset.card_le_card fun v hv ↦ by simpa using (Finset.mem_filter.mp hv).2).trans
      Finset.card_le_two
  have hEc : Ec.card = colorEdgeCount χ H c := by
    rw [colorEdgeCount_def, Set.ncard_eq_toFinset_card']
  omega

/-- If every color class in `H` has size `|V| / r`, then `colorBias χ H = 0`. -/
theorem colorBias_eq_zero_of_forall_colorEdgeCount {V : Type*} [Fintype V]
    {r : ℕ} [NeZero r] {G : SimpleGraph V} {χ : G.EdgeLabeling (Fin r)} {H : G.Subgraph}
    (hr_dvd : r ∣ Fintype.card V)
    (hcnt : ∀ i : Fin r, colorEdgeCount χ H i = Fintype.card V / r) : colorBias χ H = 0 := by
  refine le_antisymm (colorBias_le_iff.mpr fun i ↦ ?_) (colorBias_nonneg χ H)
  have : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rcases hr_dvd with ⟨q, hq⟩
  rw [hcnt i, hq, Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero (NeZero.ne r))]
  push_cast; field_simp; simp

/-- Balanced tripartite color-balance criterion: if `P : Fin 3 → Set V` consists of three
independent parts of size `|V| / 3` and `χ e = i` iff `e` avoids `P i`, then `colorBias χ H = 0`
on every Hamilton cycle `H`. -/
theorem colorBias_eq_zero_of_tripartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {χ : G.EdgeLabeling (Fin 3)} {P : Fin 3 → Set V}
    (hdvd : 3 ∣ Fintype.card V) (hcard : ∀ i : Fin 3, (P i).ncard = Fintype.card V / 3)
    (hind : ∀ i : Fin 3, G.IsIndepSet (P i))
    (hcol_iff : ∀ (i : Fin 3) ⦃u w : V⦄ (h : G.Adj u w), χ.get u w h = i ↔ u ∉ P i ∧ w ∉ P i)
    {H : G.Subgraph} (hH : IsHamiltonCycle G H) : colorBias χ H = 0 := by
  refine colorBias_eq_zero_of_forall_colorEdgeCount hdvd fun i ↦ ?_
  let Ei := H.edgeSet ∩ (χ.labelGraph i).edgeSet
  let Ri := H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ P i, v ∈ e}
  have hunion : Ei ∪ Ri = H.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u w =>
    rw [Set.mem_union, mem_edgeSet_inter_labelGraph_iff]
    simp only [Ri, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_edgeSet, Set.mem_ofPred_eq,
      Sym2.mem_iff]
    refine ⟨fun h ↦ by rcases h with ⟨hHuw, -⟩ | ⟨hHuw, -⟩ <;> exact hHuw, fun hHuw ↦ ?_⟩
    by_cases hci : χ.get u w hHuw.adj_sub = i; · exact Or.inl ⟨hHuw, hci⟩
    have hnot : ¬ (u ∉ P i ∧ w ∉ P i) := fun h ↦ hci ((hcol_iff i hHuw.adj_sub).mpr h)
    rw [not_and_or, not_not, not_not] at hnot
    exact hnot.elim (fun hu ↦ Or.inr ⟨hHuw, u, hu, Or.inl rfl⟩)
      (fun hw ↦ Or.inr ⟨hHuw, w, hw, Or.inr rfl⟩)
  have hdisj : Disjoint Ei Ri := Set.disjoint_left.mpr fun e heEi heRi ↦ by
    induction e using Sym2.ind with | _ u w =>
    rcases mem_edgeSet_inter_labelGraph_iff.mp heEi with ⟨hHuw, hci⟩
    obtain ⟨hu_not, hw_not⟩ := (hcol_iff i hHuw.adj_sub).mp hci
    rcases heRi.2 with ⟨v, hvP, hve⟩
    exact (Sym2.mem_iff.mp hve).elim (fun h ↦ hu_not (h ▸ hvP)) (fun h ↦ hw_not (h ▸ hvP))
  have hadd := Set.ncard_union_eq hdisj (Set.toFinite Ei) (Set.toFinite Ri)
  rw [hunion, hH.ncard_edgeSet, ncard_edgeSet_incident_eq_two_mul hH (hind i), hcard i,
    ← colorEdgeCount_def] at hadd
  rcases hdvd with ⟨q, hq⟩; rw [hq] at hadd ⊢; omega

/-- A subgraph containing a complete bipartite subgraph between disjoint `s`-element vertex sets
`X` and `Y` is not `s`-nearly empty. -/
theorem not_isNearlyEmpty_of_bipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : G.Subgraph} {X Y : Set V} {s : ℕ}
    (hdisj : Disjoint X Y) (hX : s ≤ X.ncard) (hY : s ≤ Y.ncard)
    (hadj : ∀ x ∈ X, ∀ y ∈ Y, F.Adj x y) : ¬ IsNearlyEmpty F s := by
  classical
  have := Fintype.ofFinite V
  rw [isNearlyEmpty_iff]; push Not
  obtain ⟨A, hAX, hAcard⟩ := Finset.exists_subset_card_eq
    (s := X.toFinset) (n := s) (by rw [← Set.ncard_eq_toFinset_card']; exact hX)
  obtain ⟨B, hBY, hBcard⟩ := Finset.exists_subset_card_eq
    (s := Y.toFinset) (n := s) (by rw [← Set.ncard_eq_toFinset_card']; exact hY)
  let eA : Fin s ≃ A := (Finset.equivFinOfCardEq hAcard).symm
  let eB : Fin s ≃ B := (Finset.equivFinOfCardEq hBcard).symm
  have memX : ∀ i : Fin s, (eA i).1 ∈ X := fun i ↦ Set.mem_toFinset.mp (hAX (eA i).2)
  have memY : ∀ i : Fin s, (eB i).1 ∈ Y := fun i ↦ Set.mem_toFinset.mp (hBY (eB i).2)
  let g : Fin s → Sym2 F.verts := fun i ↦
    s(⟨(eA i).1, F.edge_vert (hadj _ (memX i) _ (memY i))⟩,
      ⟨(eB i).1, F.edge_vert (hadj _ (memX i) _ (memY i)).symm⟩)
  have hinj : Function.Injective g := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp hij with ⟨ha, _⟩ | ⟨hab, _⟩
    · exact eA.injective (Subtype.ext (Subtype.mk.inj ha))
    · exact (Set.disjoint_left.mp hdisj (memX i) (Subtype.mk.inj hab ▸ memY j)).elim
  refine ⟨Finset.univ.image g, ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩,
    by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨i, -, rfl⟩
    exact hadj _ (memX i) _ (memY i)
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨j, -, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h
    · exact hij (eA.injective (Subtype.ext (Subtype.mk.inj h)))
    · exact Set.disjoint_left.mp hdisj (memX i) (Subtype.mk.inj h ▸ memY j)
    · exact Set.disjoint_left.mp hdisj (memX j) (Subtype.mk.inj h.symm ▸ memY i)
    · exact hij (eB.injective (Subtype.ext (Subtype.mk.inj h)))

/-! ### 1. Extremal Construction for General `r ≥ 2` -/

/-- The `r`-part vertex partition of `Fin n` for the general `r`-color extremal construction. -/
def extremalGeneralPart (r n : ℕ) (i : Fin r) : Set (Fin n) :=
  if i.val + 1 < r then
    {x : Fin n | i.val * (n / (2 * r)) ≤ x.val ∧ x.val < (i.val + 1) * (n / (2 * r))}
  else {x : Fin n | (r - 1) * (n / (2 * r)) ≤ x.val}

/-- Unfolding characterization of `extremalGeneralPart`. -/
theorem extremalGeneralPart_def (r n : ℕ) (i : Fin r) :
    extremalGeneralPart r n i = if i.val + 1 < r then
      {x : Fin n | i.val * (n / (2 * r)) ≤ x.val ∧ x.val < (i.val + 1) * (n / (2 * r))}
    else {x : Fin n | (r - 1) * (n / (2 * r)) ≤ x.val} := rfl

/-- The general `r`-color extremal graph on `Fin n`, in which two distinct vertices are adjacent
iff at least one belongs to the dominant part `V_{r - 1}`. -/
def extremalGeneralGraph (r n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((r - 1) * (n / (2 * r)) ≤ x.val ∨ (r - 1) * (n / (2 * r)) ≤ y.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `extremalGeneralGraph`. -/
theorem extremalGeneralGraph_def (r n : ℕ) (x y : Fin n) :
    (extremalGeneralGraph r n).Adj x y ↔
      x ≠ y ∧ ((r - 1) * (n / (2 * r)) ≤ x.val ∨ (r - 1) * (n / (2 * r)) ≤ y.val) := Iff.rfl

@[simp, grind =]
theorem extremalGeneralGraph_adj {r n : ℕ} {x y : Fin n} :
    (extremalGeneralGraph r n).Adj x y ↔
      x ≠ y ∧ ((r - 1) * (n / (2 * r)) ≤ x.val ∨ (r - 1) * (n / (2 * r)) ≤ y.val) := Iff.rfl

/-- Decidable adjacency instance for `extremalGeneralGraph`. -/
instance instDecidableRelExtremalGeneralGraph (r n : ℕ) :
    DecidableRel (extremalGeneralGraph r n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Edge `r`-coloring of `extremalGeneralGraph r n` (`2 ≤ r`): edges meeting `V_i` (`i < r - 1`)
receive color `i`, and edges inside `V_{r - 1}` receive color `r - 1`. -/
def extremalGeneralColoring (r n : ℕ) (hr : 2 ≤ r) :
    (extremalGeneralGraph r n).EdgeLabeling (Fin r) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ if h : min x.val y.val < (r - 1) * (n / (2 * r)) then
        ⟨min x.val y.val / (n / (2 * r)), by
          have hk : 0 < n / (2 * r) := by
            rcases Nat.eq_zero_or_pos (n / (2 * r)) with h0 | hp
            · rw [h0, mul_zero] at h; omega
            · exact hp
          have := (Nat.div_lt_iff_lt_mul hk).mpr h; omega⟩
      else ⟨r - 1, by omega⟩)
    (fun x y _ ↦ by simp only [Nat.min_comm x.val y.val])

/-- Unfolding characterization of `extremalGeneralColoring`. -/
theorem extremalGeneralColoring_get {r n : ℕ} (hr : 2 ≤ r) {x y : Fin n}
    (h : (extremalGeneralGraph r n).Adj x y) :
    ((extremalGeneralColoring r n hr).get x y h).val =
      if min x.val y.val < (r - 1) * (n / (2 * r)) then min x.val y.val / (n / (2 * r))
      else r - 1 := by
  change (if _ : min x.val y.val < (r - 1) * (n / (2 * r)) then
      (⟨min x.val y.val / (n / (2 * r)), _⟩ : Fin r) else ⟨r - 1, _⟩).val = _
  split_ifs <;> rfl

private lemma pred_add_succ_mul (r k : ℕ) (hr : 1 ≤ r) :
    (r - 1) * k + (r + 1) * k = 2 * r * k := by
  rw [← add_mul, show r - 1 + (r + 1) = 2 * r by omega]

private lemma degree_extremalGeneralGraph_lt {r n : ℕ} (hr : 2 ≤ r) (hdvd : 2 * r ∣ n)
    {x : Fin n} (hx : x.val < (r - 1) * (n / (2 * r))) :
    (extremalGeneralGraph r n).degree x = (r + 1) * n / (2 * r) := by
  set k := n / (2 * r) with ← hk_def
  have hn_eq : n = 2 * r * k := (Nat.mul_div_cancel' hdvd).symm
  have hset : (extremalGeneralGraph r n).neighborFinset x = finIco n ((r - 1) * k) n := by
    ext y; rw [SimpleGraph.mem_neighborFinset, extremalGeneralGraph_adj, hk_def, mem_finIco]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨h.resolve_left (by omega), y.isLt⟩,
      fun ⟨hy, _⟩ ↦ ⟨fun heq ↦ by subst heq; omega, Or.inr hy⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, card_finIco le_rfl,
    show (r + 1) * n = 2 * r * ((r + 1) * k) by rw [hn_eq]; ring,
    Nat.mul_div_right _ (by omega : 0 < 2 * r)]
  have := pred_add_succ_mul r k (by omega); omega

private lemma degree_extremalGeneralGraph_ge {r n : ℕ} {x : Fin n}
    (hx : (r - 1) * (n / (2 * r)) ≤ x.val) :
    (extremalGeneralGraph r n).degree x = n - 1 := by
  have hset : (extremalGeneralGraph r n).neighborFinset x = Finset.univ.erase x := by
    ext y; rw [SimpleGraph.mem_neighborFinset, extremalGeneralGraph_adj, Finset.mem_erase]
    exact ⟨fun ⟨hne, _⟩ ↦ ⟨hne.symm, Finset.mem_univ y⟩, fun ⟨hne, _⟩ ↦ ⟨hne.symm, Or.inl hx⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ r`, `2 * r ∣ n`, and `0 < n`, `extremalGeneralGraph r n` has minimum degree
`(r + 1) * n / (2 * r)`. -/
theorem minDegree_extremalGeneralGraph {r n : ℕ} (hr : 2 ≤ r) (hdvd : 2 * r ∣ n) (hn : 0 < n) :
    (extremalGeneralGraph r n).minDegree = (r + 1) * n / (2 * r) := by
  set k := n / (2 * r); have hn_eq : n = 2 * r * k := (Nat.mul_div_cancel' hdvd).symm
  have hk_pos : 1 ≤ k := by nlinarith
  refine minDegree_eq_of_forall_le_of_exists_eq (fun x ↦ ?_)
    ⟨⟨0, hn⟩, degree_extremalGeneralGraph_lt hr hdvd (Nat.mul_pos (by omega) hk_pos)⟩
  by_cases hx : x.val < (r - 1) * k; · exact (degree_extremalGeneralGraph_lt hr hdvd hx).ge
  rw [degree_extremalGeneralGraph_ge (Nat.le_of_not_lt hx),
    show (r + 1) * n = 2 * r * ((r + 1) * k) by rw [hn_eq]; ring,
    Nat.mul_div_right _ (by omega : 0 < 2 * r)]
  have := pred_add_succ_mul r k (by omega); have : 1 ≤ (r - 1) * k := by nlinarith
  omega

/-- For `2 ≤ r`, `2 * r ∣ n`, and `0 < n`, `extremalGeneralGraph r n` is Hamiltonian. -/
theorem isHamiltonian_extremalGeneralGraph {r n : ℕ} (hr : 2 ≤ r) (hdvd : 2 * r ∣ n)
    (hn : 0 < n) : (extremalGeneralGraph r n).IsHamiltonian := by
  set k := n / (2 * r); have hn_eq : n = 2 * r * k := (Nat.mul_div_cancel' hdvd).symm
  have : 1 ≤ k := by nlinarith
  refine isHamiltonian_of_minDegree_fin (by nlinarith) ?_
  rw [minDegree_extremalGeneralGraph hr hdvd hn,
    show (r + 1) * n = 2 * r * ((r + 1) * k) by rw [hn_eq]; ring,
    Nat.mul_div_right _ (by omega : 0 < 2 * r)]; nlinarith

/-- For `2 ≤ r`, `2 * r ∣ n`, and `0 < n`, `extremalGeneralPart r n` is an indexed partition of
`Fin n`. -/
theorem isIndexedPartition_extremalGeneralPart {r n : ℕ} (hr : 2 ≤ r) (hdvd : 2 * r ∣ n)
    (hn : 0 < n) : IsIndexedPartition (extremalGeneralPart r n) := by
  set k := n / (2 * r) with ← hk_def
  have hn_eq : n = 2 * r * k := (Nat.mul_div_cancel' hdvd).symm
  have hk_pos : 0 < k := by nlinarith
  rw [isIndexedPartition_iff]
  refine ⟨fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_, ?_⟩
  · rw [extremalGeneralPart_def, hk_def] at hxi hxj
    split_ifs at hxi with hi <;> split_ifs at hxj with hj <;>
      simp only [Set.mem_ofPred_eq] at hxi hxj
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · linarith [Nat.mul_le_mul_right k hlt, hxi.2, hxj.1]
      · linarith [Nat.mul_le_mul_right k hgt, hxj.2, hxi.1]
    · linarith [Nat.mul_le_mul_right k (show i.val + 1 ≤ r - 1 by omega), hxi.2, hxj]
    · linarith [Nat.mul_le_mul_right k (show j.val + 1 ≤ r - 1 by omega), hxj.2, hxi]
    · exact hij (Fin.ext (by omega))
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x.val < (r - 1) * k
    · have hq : x.val / k < r - 1 := (Nat.div_lt_iff_lt_mul hk_pos).mpr hx
      refine ⟨⟨x.val / k, by omega⟩, ?_⟩; rw [extremalGeneralPart_def, hk_def]
      simp only [show (x.val / k) + 1 < r by omega, ↓reduceIte, Set.mem_ofPred_eq]
      have hmod := Nat.div_add_mod x.val k; rw [mul_comm] at hmod
      have := Nat.mod_lt x.val hk_pos; exact ⟨by omega, by nlinarith⟩
    · refine ⟨⟨r - 1, by omega⟩, ?_⟩; rw [extremalGeneralPart_def, hk_def]
      simp [show ¬ (r - 1 + 1 < r) by omega, Nat.le_of_not_lt hx]

/-- Cardinality of each non-dominant part `extremalGeneralPart r n i` (`i + 1 < r`). -/
theorem ncard_extremalGeneralPart_lt {r n : ℕ} (hdvd : 2 * r ∣ n) {i : Fin r}
    (hi : i.val + 1 < r) : (extremalGeneralPart r n i).ncard = n / (2 * r) := by
  set k := n / (2 * r) with ← hk_def
  have hn_eq : n = 2 * r * k := (Nat.mul_div_cancel' hdvd).symm
  rw [show extremalGeneralPart r n i = {x : Fin n | i.val * k ≤ x.val ∧ x.val < (i.val + 1) * k} by
      rw [extremalGeneralPart_def, hk_def]; simp [hi],
    ncard_set_Ico_fin (hn_eq ▸ Nat.mul_le_mul_right k (by omega)), add_one_mul,
    Nat.add_sub_cancel_left]

/-- Cardinality of the dominant part `extremalGeneralPart r n ⟨r - 1, _⟩`. -/
theorem ncard_extremalGeneralPart_dom {r n : ℕ} (hr : 2 ≤ r) (hdvd : 2 * r ∣ n) :
    (extremalGeneralPart r n ⟨r - 1, by omega⟩).ncard = (r + 1) * n / (2 * r) := by
  set k := n / (2 * r) with ← hk_def
  have hn_eq : n = 2 * r * k := (Nat.mul_div_cancel' hdvd).symm
  rw [show extremalGeneralPart r n ⟨r - 1, by omega⟩ =
        {x : Fin n | (r - 1) * k ≤ x.val ∧ x.val < n} by
      ext x; rw [extremalGeneralPart_def, hk_def]; simp [show ¬ (r - 1 + 1 < r) by omega],
    ncard_set_Ico_fin le_rfl, show (r + 1) * n = 2 * r * ((r + 1) * k) by rw [hn_eq]; ring,
    Nat.mul_div_right _ (by omega : 0 < 2 * r)]
  have := pred_add_succ_mul r k (by omega); omega

private lemma isIndepSet_iUnion_extremalGeneralPart {r n : ℕ} (hr : 2 ≤ r) :
    (extremalGeneralGraph r n).IsIndepSet
      (⋃ (i : Fin r) (_ : i ≠ ⟨r - 1, by omega⟩), extremalGeneralPart r n i) := by
  set k := n / (2 * r) with ← hk_def; intro x hx y hy _ hadj
  rcases Set.mem_iUnion₂.mp hx with ⟨i, hik, hxi⟩
  rcases Set.mem_iUnion₂.mp hy with ⟨j, hjk, hyj⟩
  have hi_lt : i.val + 1 < r := by have h := Fin.val_ne_of_ne hik; dsimp at h; omega
  have hj_lt : j.val + 1 < r := by have h := Fin.val_ne_of_ne hjk; dsimp at h; omega
  rw [extremalGeneralPart_def, hk_def] at hxi hyj
  simp only [hi_lt, hj_lt, ↓reduceIte, Set.mem_ofPred_eq] at hxi hyj
  have := lt_of_lt_of_le hxi.2 (Nat.mul_le_mul_right k (by omega : i.val + 1 ≤ r - 1))
  have := lt_of_lt_of_le hyj.2 (Nat.mul_le_mul_right k (by omega : j.val + 1 ≤ r - 1))
  have hadj' := hadj.2; rw [hk_def] at hadj'; omega

private lemma extremalGeneralColoring_eq_iff_lt {r n : ℕ} (hr : 2 ≤ r) {i : Fin r}
    (hi : i.val + 1 < r) {x y : Fin n} (h : (extremalGeneralGraph r n).Adj x y) :
    (extremalGeneralColoring r n hr).get x y h = i ↔
      x ∈ extremalGeneralPart r n i ∨ y ∈ extremalGeneralPart r n i := by
  set k := n / (2 * r) with ← hk_def; have hadj := h.2; rw [hk_def] at hadj
  rw [Fin.ext_iff, extremalGeneralColoring_get, extremalGeneralPart_def, hk_def]
  simp only [hi, ↓reduceIte, Set.mem_ofPred_eq]; constructor
  · intro hcol; split_ifs at hcol with hmin; swap; · omega
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | hp; · rw [h0, mul_zero] at hmin; omega
      exact hp
    have hmod := Nat.div_add_mod (min x.val y.val) k; rw [hcol, mul_comm] at hmod
    have := Nat.mod_lt (min x.val y.val) hk_pos
    have h1 : i.val * k ≤ min x.val y.val ∧ min x.val y.val < (i.val + 1) * k :=
      ⟨by omega, by nlinarith⟩
    rcases min_choice x.val y.val with hmx | hmy <;>
      [(rw [hmx] at h1; exact Or.inl h1); (rw [hmy] at h1; exact Or.inr h1)]
  · intro hor
    have hi_le : (i.val + 1) * k ≤ (r - 1) * k := Nat.mul_le_mul_right k (by omega)
    have hxy_min : i.val * k ≤ min x.val y.val ∧ min x.val y.val < (i.val + 1) * k := by
      rcases hor with hx | hy
      · have := hadj.resolve_left (by linarith [hx.2]); rwa [min_eq_left (by linarith [hx.2])]
      · have := hadj.resolve_right (by linarith [hy.2]); rwa [min_eq_right (by linarith [hy.2])]
    have hmin_lt : min x.val y.val < (r - 1) * k := lt_of_lt_of_le hxy_min.2 hi_le
    simp only [hmin_lt, ↓reduceIte]
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | hp; · rw [h0, mul_zero] at hmin_lt; omega
      exact hp
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk_pos).mpr hxy_min.2))
      ((Nat.le_div_iff_mul_le hk_pos).mpr hxy_min.1)

/-- Every Hamilton cycle in `(extremalGeneralGraph r n, extremalGeneralColoring r n hr)` has
perfectly balanced color counts (`colorBias = 0`). -/
theorem colorBias_extremalGeneralColoring {r n : ℕ} [NeZero r] (hr : 2 ≤ r)
    (hdvd : 2 * r ∣ n) (H : (extremalGeneralGraph r n).Subgraph)
    (hH : IsHamiltonCycle (extremalGeneralGraph r n) H) :
    colorBias (extremalGeneralColoring r n hr) H = 0 := by
  set k := n / (2 * r); have hn_eq : n = 2 * r * k := (Nat.mul_div_cancel' hdvd).symm
  have hnr : Fintype.card (Fin n) / r = 2 * k := by
    rw [Fintype.card_fin, hn_eq, show 2 * r * k = r * (2 * k) by ring,
      Nat.mul_div_right _ (by omega : 0 < r)]
  have hcnt_lt : ∀ i : Fin r, i.val + 1 < r →
      colorEdgeCount (extremalGeneralColoring r n hr) H i = 2 * k := fun i hi ↦ by
    have hik : i ≠ ⟨r - 1, by omega⟩ := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp at this; omega
    rw [colorEdgeCount_eq_two_mul_of_indep hH ((isIndepSet_iUnion_extremalGeneralPart hr).mono
        fun x hx ↦ Set.mem_iUnion₂.mpr ⟨i, hik, hx⟩)
      (fun _ _ hadj ↦ extremalGeneralColoring_eq_iff_lt hr hi hadj),
      ncard_extremalGeneralPart_lt hdvd hi]
  refine colorBias_eq_zero_of_forall_colorEdgeCount
    (by rw [Fintype.card_fin, hn_eq]; exact ⟨2 * k, by ring⟩) fun i ↦ ?_
  rw [hnr]
  by_cases hi : i.val + 1 < r; · exact hcnt_lt i hi
  let i_dom : Fin r := ⟨r - 1, by omega⟩
  rw [show i = i_dom from Fin.ext (by dsimp [i_dom]; omega)]
  have hsum := sum_colorEdgeCount_eq_ncard_edgeSet (extremalGeneralColoring r n hr) H
  rw [hH.ncard_edgeSet, Fintype.card_fin] at hsum
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin r ↦ colorEdgeCount (extremalGeneralColoring r n hr) H j) (Finset.mem_univ i_dom)
  have herase : ∑ j ∈ Finset.univ.erase i_dom,
      colorEdgeCount (extremalGeneralColoring r n hr) H j = (r - 1) * (2 * k) := by
    rw [Finset.sum_congr rfl fun j hj ↦ hcnt_lt j (by
      have h := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1; dsimp [i_dom] at h; omega)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i_dom)]
  have htot : (r - 1) * (2 * k) + 2 * k = n := by
    rw [hn_eq, show (r - 1) * (2 * k) + 2 * k = (r - 1 + 1) * (2 * k) by ring,
      show r - 1 + 1 = r by omega]; ring
  omega

/-- The general `r`-color extremal construction satisfies `HasDominantColorStability` at every
matching threshold `s ≥ 1`. -/
theorem hasDominantColorStability_extremalGeneral {r n s : ℕ} (hr : 2 ≤ r)
    (hdvd : 2 * r ∣ n) (hn : 0 < n) (hs : 1 ≤ s) :
    HasDominantColorStability (extremalGeneralGraph r n) (extremalGeneralColoring r n hr) s := by
  set k := n / (2 * r) with ← hk_def
  have hn_eq : n = 2 * r * k := (Nat.mul_div_cancel' hdvd).symm
  let dom : Fin r := ⟨r - 1, by omega⟩
  have : (2 * (r : ℝ)) ≠ 0 := by positivity
  rw [hasDominantColorStability_iff]
  refine ⟨dom, extremalGeneralPart r n, isIndexedPartition_extremalGeneralPart hr hdvd hn,
    ?_, ?_, ?_, ?_, isNearlyEmpty_of_isIndepSet (isIndepSet_iUnion_extremalGeneralPart hr) hs⟩
  · rw [ncard_extremalGeneralPart_dom hr hdvd, Fintype.card_fin,
      show (r + 1) * n = 2 * r * ((r + 1) * k) by rw [hn_eq]; ring,
      Nat.mul_div_right _ (by omega : 0 < 2 * r), hn_eq]
    have hcast : (((r + 1) * k : ℕ) : ℝ) -
        ((r : ℝ) + 1) * ((2 * r * k : ℕ) : ℝ) / (2 * (r : ℝ)) = 0 := by
      push_cast; field_simp; ring
    rw [hcast, abs_zero]; exact zero_lt_one
  · intro i hik
    have hi_lt : i.val + 1 < r := by have := Fin.val_ne_of_ne hik; dsimp [dom] at this; omega
    rw [ncard_extremalGeneralPart_lt hdvd hi_lt, Fintype.card_fin]
    have hcast : (k : ℝ) - (n : ℝ) / (2 * (r : ℝ)) = 0 := by rw [hn_eq]; push_cast; field_simp; ring
    rw [hcast, abs_zero]; exact zero_lt_one
  · refine isNearlyMonochromatic_of_monochromatic hs fun u v hF ↦ ?_
    rcases inducedSubgraph_adj.mp hF with ⟨hu, hv, _⟩
    rw [extremalGeneralPart_def, hk_def] at hu hv
    simp only [show ¬ (dom.val + 1 < r) by dsimp [dom]; omega, ↓reduceIte,
      Set.mem_ofPred_eq] at hu hv
    apply Fin.ext; rw [extremalGeneralColoring_get, hk_def]
    simp only [Nat.not_lt.mpr (le_min hu hv), ↓reduceIte, dom]
  · intro i hik
    have hi_lt : i.val + 1 < r := by have := Fin.val_ne_of_ne hik; dsimp [dom] at this; omega
    refine isNearlyMonochromatic_of_monochromatic hs fun u v hF ↦ ?_
    rcases bipartiteSubgraph_adj.mp hF with ⟨hadj, ⟨hu, _⟩ | ⟨_, hv⟩⟩
    · exact (extremalGeneralColoring_eq_iff_lt hr hi_lt hadj).mpr (Or.inl hu)
    · exact (extremalGeneralColoring_eq_iff_lt hr hi_lt hadj).mpr (Or.inr hv)

/-! ### 2. Symmetric Tripartite Extremal Construction for `r = 3` -/

/-- Residue-class vertex partition `V_i = {x : Fin n | x.val % 3 = i.val}` (`i : Fin 3`). -/
def extremalThreePart (n : ℕ) (i : Fin 3) : Set (Fin n) := {x : Fin n | x.val % 3 = i.val}

/-- Unfolding characterization of `extremalThreePart`. -/
theorem extremalThreePart_def (n : ℕ) (i : Fin 3) :
    extremalThreePart n i = {x : Fin n | x.val % 3 = i.val} := rfl

/-- Complete `3`-partite graph on `Fin n` in which `x` and `y` are adjacent iff `x % 3 ≠ y % 3`. -/
def extremalThreeGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x.val % 3 ≠ y.val % 3
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Unfolding characterization of adjacency in `extremalThreeGraph`. -/
theorem extremalThreeGraph_def (n : ℕ) (x y : Fin n) :
    (extremalThreeGraph n).Adj x y ↔ x.val % 3 ≠ y.val % 3 := Iff.rfl

@[simp, grind =]
theorem extremalThreeGraph_adj {n : ℕ} {x y : Fin n} :
    (extremalThreeGraph n).Adj x y ↔ x.val % 3 ≠ y.val % 3 := Iff.rfl

/-- Decidable adjacency instance for `extremalThreeGraph`. -/
instance instDecidableRelExtremalThreeGraph (n : ℕ) :
    DecidableRel (extremalThreeGraph n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.val % 3 ≠ y.val % 3))

/-- Symmetric `3`-coloring of `extremalThreeGraph n` assigning the missing residue in `Fin 3`. -/
def extremalThreeColoring (n : ℕ) : (extremalThreeGraph n).EdgeLabeling (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ ⟨(6 - x.val % 3 - y.val % 3) % 3, Nat.mod_lt _ (by omega)⟩)
    (fun x y _ ↦ by
      ext; dsimp only
      have := Nat.mod_lt x.val (by omega : 0 < 3); have := Nat.mod_lt y.val (by omega : 0 < 3)
      omega)

/-- Unfolding characterization of `extremalThreeColoring`. -/
theorem extremalThreeColoring_get {n : ℕ} {x y : Fin n} (h : (extremalThreeGraph n).Adj x y) :
    (extremalThreeColoring n).get x y h =
      ⟨(6 - x.val % 3 - y.val % 3) % 3, Nat.mod_lt _ (by omega)⟩ := rfl

private lemma card_filter_mod_three {n : ℕ} (hdvd : 3 ∣ n) (r : Fin 3) :
    #(Finset.univ.filter fun x : Fin n ↦ x.val % 3 = r.val) = n / 3 := by
  rcases hdvd with ⟨q, rfl⟩; rw [Nat.mul_div_cancel_left q (by omega : 0 < 3)]
  conv_rhs => rw [← Finset.card_range q]
  symm; refine Finset.card_bij (fun (k : ℕ) (hk : k ∈ Finset.range q) ↦
      (⟨3 * k + r.val, by rw [Finset.mem_range] at hk; have := r.isLt; omega⟩ : Fin (3 * q)))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change (3 * k + r.val) % 3 = r.val; have := r.isLt; omega⟩)
    (fun k₁ _ k₂ _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega) (fun x hx ↦ ?_)
  have := (Finset.mem_filter.mp hx).2; have := Nat.div_add_mod x.val 3
  exact ⟨x.val / 3, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr
    (by simpa [mul_comm] using x.isLt)), Fin.ext (by dsimp; omega)⟩

/-- Cardinality of each residue-class part `extremalThreePart n i` when `3 ∣ n`. -/
theorem ncard_extremalThreePart {n : ℕ} (hdvd : 3 ∣ n) (i : Fin 3) :
    (extremalThreePart n i).ncard = n / 3 := by
  rw [show extremalThreePart n i = ((Finset.univ.filter
      fun x : Fin n ↦ x.val % 3 = i.val : Finset (Fin n)) : Set (Fin n)) by
      ext x; simp [extremalThreePart], Set.ncard_coe_finset, card_filter_mod_three hdvd i]

/-- Every vertex in `extremalThreeGraph n` (`3 ∣ n`) has degree `2 * n / 3`. -/
theorem degree_extremalThreeGraph {n : ℕ} (hdvd : 3 ∣ n) (x : Fin n) :
    (extremalThreeGraph n).degree x = 2 * n / 3 := by
  let rx : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by omega)⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show (extremalThreeGraph n).neighborFinset x =
      Finset.univ \ (Finset.univ.filter fun y : Fin n ↦ y.val % 3 = rx.val) by
      ext y; simp [extremalThreeGraph_adj, rx, ne_comm],
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_filter_mod_three hdvd rx]
  rcases hdvd with ⟨q, rfl⟩; omega

/-- For `3 ∣ n` and `0 < n`, `extremalThreeGraph n` has minimum degree `2 * n / 3`. -/
theorem minDegree_extremalThreeGraph {n : ℕ} (hdvd : 3 ∣ n) (hn : 0 < n) :
    (extremalThreeGraph n).minDegree = 2 * n / 3 :=
  minDegree_eq_of_forall_le_of_exists_eq (fun x ↦ (degree_extremalThreeGraph hdvd x).ge)
    ⟨⟨0, hn⟩, degree_extremalThreeGraph hdvd ⟨0, hn⟩⟩

/-- For `3 ∣ n` and `0 < n`, `extremalThreeGraph n` is Hamiltonian. -/
theorem isHamiltonian_extremalThreeGraph {n : ℕ} (hdvd : 3 ∣ n) (hn : 0 < n) :
    (extremalThreeGraph n).IsHamiltonian := by
  rcases hdvd with ⟨q, hq⟩; refine isHamiltonian_of_minDegree_fin (by omega) ?_
  rw [minDegree_extremalThreeGraph ⟨q, hq⟩ hn]; omega

/-- `extremalThreePart n` is an indexed partition of `Fin n`. -/
theorem isIndexedPartition_extremalThreePart (n : ℕ) :
    IsIndexedPartition (extremalThreePart n) := by
  rw [isIndexedPartition_iff]
  refine ⟨fun i j hij ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (Fin.ext (hxi.symm.trans hxj)),
    by ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, extremalThreePart,
       Set.mem_ofPred_eq]; exact ⟨⟨x.val % 3, Nat.mod_lt _ (by omega)⟩, rfl⟩⟩

private lemma isIndepSet_extremalThreePart (n : ℕ) (i : Fin 3) :
    (extremalThreeGraph n).IsIndepSet (extremalThreePart n i) :=
  fun _ hx _ hy _ hadj ↦ hadj (hx.trans hy.symm)

/-- An edge in `extremalThreeGraph n` has color `i` iff neither endpoint lies in
`extremalThreePart n i`. -/
theorem extremalThreeColoring_eq_iff {n : ℕ} (i : Fin 3) {x y : Fin n}
    (h : (extremalThreeGraph n).Adj x y) :
    (extremalThreeColoring n).get x y h = i ↔
      x ∉ extremalThreePart n i ∧ y ∉ extremalThreePart n i := by
  rw [extremalThreeColoring_get, extremalThreePart_def, Fin.ext_iff]; simp only [Set.mem_ofPred_eq]
  have := Nat.mod_lt x.val (by omega : 0 < 3); have := Nat.mod_lt y.val (by omega : 0 < 3)
  have := i.isLt; have hne : x.val % 3 ≠ y.val % 3 := h; omega

/-- Every Hamilton cycle in `(extremalThreeGraph n, extremalThreeColoring n)` (`3 ∣ n`) has
perfectly balanced color counts (`colorBias = 0`). -/
theorem colorBias_extremalThreeColoring {n : ℕ} (hdvd : 3 ∣ n)
    (H : (extremalThreeGraph n).Subgraph) (hH : IsHamiltonCycle (extremalThreeGraph n) H) :
    colorBias (extremalThreeColoring n) H = 0 :=
  colorBias_eq_zero_of_tripartite (by simpa using hdvd)
    (fun i ↦ by rw [Fintype.card_fin]; exact ncard_extremalThreePart hdvd i)
    (isIndepSet_extremalThreePart n) extremalThreeColoring_eq_iff hH

/-- The symmetric `3`-color extremal construction satisfies `HasSymmetricTripartiteStability` at
every matching threshold `s ≥ 1`. -/
theorem hasSymmetricTripartiteStability_extremalThree {n s : ℕ} (hdvd : 3 ∣ n) (hs : 1 ≤ s) :
    HasSymmetricTripartiteStability (extremalThreeGraph n) (extremalThreeColoring n) s := by
  rw [hasSymmetricTripartiteStability_iff]
  refine ⟨extremalThreePart n, isIndexedPartition_extremalThreePart n, fun i ↦ ?_,
    fun i ↦ isNearlyEmpty_of_isIndepSet (isIndepSet_extremalThreePart n i) hs,
    fun _ _ k _ hik hjk ↦ isNearlyMonochromatic_of_monochromatic hs fun u v hF ↦ ?_⟩
  · rw [ncard_extremalThreePart hdvd i, Fintype.card_fin]; rcases hdvd with ⟨q, rfl⟩
    have hcast : (((3 * q) / 3 : ℕ) : ℝ) - ((3 * q : ℕ) : ℝ) / 3 = 0 := by
      rw [Nat.mul_div_cancel_left q (by omega : 0 < 3)]; push_cast; ring
    rw [hcast, abs_zero]; exact zero_lt_one
  · rcases bipartiteSubgraph_adj.mp hF with ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact (extremalThreeColoring_eq_iff k hadj).mpr
        ⟨fun h ↦ hik (Fin.ext (hu.symm.trans h)), fun h ↦ hjk (Fin.ext (hv.symm.trans h))⟩
    · exact (extremalThreeColoring_eq_iff k hadj).mpr
        ⟨fun h ↦ hjk (Fin.ext (hu.symm.trans h)), fun h ↦ hik (Fin.ext (hv.symm.trans h))⟩

/-! ### 3. Additive Error-Term Optimality Construction for `r = 2` -/

/-- Graph on `Fin n` witnessing optimality of the additive `Θ(m)` error term for `r = 2`. -/
def errorOptimalityGraph (n t : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ¬ ((t ≤ x.val ∧ x.val < t + (n - t) / 2 ∧ t + (n - t) / 2 ≤ y.val) ∨
      (t ≤ y.val ∧ y.val < t + (n - t) / 2 ∧ t + (n - t) / 2 ≤ x.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hor ↦ h.2 hor.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `errorOptimalityGraph`. -/
theorem errorOptimalityGraph_def (n t : ℕ) (x y : Fin n) :
    (errorOptimalityGraph n t).Adj x y ↔
      x ≠ y ∧ ¬ ((t ≤ x.val ∧ x.val < t + (n - t) / 2 ∧ t + (n - t) / 2 ≤ y.val) ∨
        (t ≤ y.val ∧ y.val < t + (n - t) / 2 ∧ t + (n - t) / 2 ≤ x.val)) := Iff.rfl

@[simp, grind =]
theorem errorOptimalityGraph_adj {n t : ℕ} {x y : Fin n} :
    (errorOptimalityGraph n t).Adj x y ↔
      x ≠ y ∧ ¬ ((t ≤ x.val ∧ x.val < t + (n - t) / 2 ∧ t + (n - t) / 2 ≤ y.val) ∨
        (t ≤ y.val ∧ y.val < t + (n - t) / 2 ∧ t + (n - t) / 2 ≤ x.val)) := Iff.rfl

/-- Decidable adjacency instance for `errorOptimalityGraph`. -/
instance instDecidableRelErrorOptimalityGraph (n t : ℕ) :
    DecidableRel (errorOptimalityGraph n t).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `2`-coloring of `errorOptimalityGraph n t`: edges meeting `V₁` get `1`, others get `0`. -/
def errorOptimalityColoring (n t : ℕ) : (errorOptimalityGraph n t).EdgeLabeling (Fin 2) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ if (t ≤ x.val ∧ x.val < t + (n - t) / 2) ∨
        (t ≤ y.val ∧ y.val < t + (n - t) / 2) then 1 else 0)
    (fun _ _ _ ↦ by simp only [or_comm])

/-- Unfolding characterization of `errorOptimalityColoring`. -/
theorem errorOptimalityColoring_get {n t : ℕ} {x y : Fin n}
    (h : (errorOptimalityGraph n t).Adj x y) :
    (errorOptimalityColoring n t).get x y h =
      if (t ≤ x.val ∧ x.val < t + (n - t) / 2) ∨
          (t ≤ y.val ∧ y.val < t + (n - t) / 2) then 1 else 0 := rfl

/-- For `4 ≤ n - t` and `2 ∣ (n - t)`, `errorOptimalityGraph n t` has minimum degree
`(n + t) / 2 - 1`. -/
theorem minDegree_errorOptimalityGraph {n t : ℕ} (hnt : 4 ≤ n - t) (hdvd : 2 ∣ (n - t)) :
    (errorOptimalityGraph n t).minDegree = (n + t) / 2 - 1 := by
  set k := (n - t) / 2 with ← hk_def
  have hnt_eq : n - t = 2 * k := (Nat.mul_div_cancel' hdvd).symm
  have hn_eq : n = t + 2 * k := by omega
  rw [show (n + t) / 2 - 1 = t + k - 1 by omega]
  have hdeg_v1 : ∀ x : Fin n, t ≤ x.val ∧ x.val < t + k →
      (errorOptimalityGraph n t).degree x = t + k - 1 := fun x hx ↦ by
    have hset : (errorOptimalityGraph n t).neighborFinset x = (finIco n 0 (t + k)).erase x := by
      ext y; rw [SimpleGraph.mem_neighborFinset, errorOptimalityGraph_adj, hk_def, Finset.mem_erase,
        mem_finIco]
      exact ⟨fun ⟨hne, _⟩ ↦ ⟨hne.symm, Nat.zero_le _, by omega⟩,
        fun ⟨hne, _, _⟩ ↦ ⟨hne.symm, by omega⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
      Finset.card_erase_of_mem (mem_finIco.mpr ⟨Nat.zero_le _, hx.2⟩),
      card_finIco (by omega), Nat.sub_zero]
  refine minDegree_eq_of_forall_le_of_exists_eq (fun x ↦ ?_) ⟨⟨t, by omega⟩,
    hdeg_v1 ⟨t, by omega⟩ ⟨le_rfl, by change t < t + k; omega⟩⟩
  by_cases hx1 : t ≤ x.val ∧ x.val < t + k; · exact (hdeg_v1 x hx1).ge
  have hsub : (finIco n 0 t ∪ finIco n (t + k) n).erase x ⊆
      (errorOptimalityGraph n t).neighborFinset x := fun y hy ↦ by
    rw [Finset.mem_erase, Finset.mem_union, mem_finIco, mem_finIco] at hy
    rw [SimpleGraph.mem_neighborFinset, errorOptimalityGraph_adj, hk_def]
    exact ⟨hy.1.symm, by omega⟩
  have hle := Finset.card_le_card hsub
  have hmem : x ∈ finIco n 0 t ∪ finIco n (t + k) n := by
    rw [Finset.mem_union, mem_finIco, mem_finIco]; have := x.isLt; omega
  rw [Finset.card_erase_of_mem hmem, Finset.card_union_of_disjoint (disjoint_finIco (by omega)),
    card_finIco (by omega), card_finIco le_rfl, SimpleGraph.card_neighborFinset_eq_degree] at hle
  omega

/-- For `2 ≤ t`, `4 ≤ n - t`, and `2 ∣ (n - t)`, `errorOptimalityGraph n t` is Hamiltonian. -/
theorem isHamiltonian_errorOptimalityGraph {n t : ℕ} (ht : 2 ≤ t) (hnt : 4 ≤ n - t)
    (hdvd : 2 ∣ (n - t)) : (errorOptimalityGraph n t).IsHamiltonian := by
  refine isHamiltonian_of_minDegree_fin (by omega) ?_
  rw [minDegree_errorOptimalityGraph hnt hdvd]; rcases hdvd with ⟨k, hnt_eq⟩; omega

/-- Every Hamilton cycle in `(errorOptimalityGraph n t, errorOptimalityColoring n t)` has
`colorBias ≤ t / 2`. -/
theorem colorBias_errorOptimalityColoring_le {n t : ℕ} (hnt : 4 ≤ n - t)
    (hdvd : 2 ∣ (n - t)) (H : (errorOptimalityGraph n t).Subgraph)
    (hH : IsHamiltonCycle (errorOptimalityGraph n t) H) :
    colorBias (errorOptimalityColoring n t) H ≤ (t : ℝ) / 2 := by
  set k := (n - t) / 2 with ← hk_def
  have hnt_eq : n - t = 2 * k := (Nat.mul_div_cancel' hdvd).symm
  have hn_eq : n = t + 2 * k := by omega
  have hc0 : k ≤ colorEdgeCount (errorOptimalityColoring n t) H 0 := by
    rw [show k = {x : Fin n | t + k ≤ x.val ∧ x.val < n}.ncard by
      rw [ncard_set_Ico_fin le_rfl]; omega]
    refine ncard_le_colorEdgeCount_of_closed_color hH fun u w hadj hu ↦ ?_
    rw [errorOptimalityColoring_get, hk_def]
    have hadj' := hadj.2; rw [hk_def] at hadj'; have : t + k ≤ u.val ∧ u.val < n := hu
    simp [show ¬ ((t ≤ u.val ∧ u.val < t + k) ∨ (t ≤ w.val ∧ w.val < t + k)) by omega]
  have hc1 : k ≤ colorEdgeCount (errorOptimalityColoring n t) H 1 := by
    rw [show k = {x : Fin n | t ≤ x.val ∧ x.val < t + k}.ncard by
      rw [ncard_set_Ico_fin (by omega)]; omega]
    refine ncard_le_colorEdgeCount_of_closed_color hH fun u w _ hu ↦ ?_
    rw [errorOptimalityColoring_get, hk_def]
    simp [show (t ≤ u.val ∧ u.val < t + k) ∨ (t ≤ w.val ∧ w.val < t + k) from Or.inl hu]
  have hsum := sum_colorEdgeCount_eq_ncard_edgeSet (errorOptimalityColoring n t) H
  rw [Fin.sum_univ_two, hH.ncard_edgeSet, Fintype.card_fin] at hsum
  rw [colorBias_le_iff, Fintype.card_fin]; intro i
  have hbounds : k ≤ colorEdgeCount (errorOptimalityColoring n t) H i ∧
      colorEdgeCount (errorOptimalityColoring n t) H i ≤ t + k := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> exact ⟨by assumption, by omega⟩
  have : (k : ℝ) ≤ (colorEdgeCount (errorOptimalityColoring n t) H i : ℝ) :=
    by exact_mod_cast hbounds.1
  have : (colorEdgeCount (errorOptimalityColoring n t) H i : ℝ) ≤ (t : ℝ) + (k : ℝ) :=
    by exact_mod_cast hbounds.2
  have : (n : ℝ) = (t : ℝ) + 2 * (k : ℝ) := by exact_mod_cast hn_eq
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- For `1 ≤ s`, `4 ≤ n - t`, `2 ∣ (n - t)`, and `16 * s + 4 * t ≤ n`,
`(errorOptimalityGraph n t, errorOptimalityColoring n t)` does not satisfy
`HasDominantColorStability` at threshold `s`, showing the `o(m)` construction genuinely diverges
from the extremal structure. -/
theorem not_hasDominantColorStability_errorOptimality {n t s : ℕ} (hs : 1 ≤ s)
    (hnt : 4 ≤ n - t) (hdvd : 2 ∣ (n - t)) (hn : 16 * s + 4 * t ≤ n) :
    ¬ HasDominantColorStability (errorOptimalityGraph n t) (errorOptimalityColoring n t) s := by
  classical
  set k := (n - t) / 2 with ← hk_def
  have hnt_eq : n - t = 2 * k := (Nat.mul_div_cancel' hdvd).symm
  have hn_eq : n = t + 2 * k := by omega
  rw [hasDominantColorStability_iff]
  rintro ⟨d, P, _, _, hPi_size, _, _, hne_empty⟩
  let i : Fin 2 := if d = 0 then 1 else 0
  have hid : i ≠ d := by rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;> decide
  have hPi_empty : IsNearlyEmpty (inducedSubgraph (errorOptimalityGraph n t) (P i)) s :=
    IsNearlyEmpty.anti_subgraph
      (inducedSubgraph_mono fun x hx ↦ Set.mem_iUnion₂.mpr ⟨i, hid, hx⟩) hne_empty
  have hclique_lt : ∀ C : Set (Fin n),
      (∀ ⦃x y : Fin n⦄, x ∈ C → y ∈ C → x ≠ y → (errorOptimalityGraph n t).Adj x y) →
      (P i ∩ C).ncard < 2 * s := fun C hC ↦ by
    by_contra! hge
    obtain ⟨AB, hAB_sub, hAB_card⟩ := Finset.exists_subset_card_eq
      (s := (P i ∩ C).toFinset) (n := 2 * s) (by rw [← Set.ncard_eq_toFinset_card']; exact hge)
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (s := AB) (n := s) (by omega)
    refine not_isNearlyEmpty_of_bipartite (X := (A : Set _))
      (Y := ((AB \ A : Finset _) : Set _)) (s := s)
      (Finset.disjoint_coe.mpr disjoint_sdiff_self_right)
      (by rw [Set.ncard_coe_finset, hA_card])
      (by rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset hA_sub, hAB_card, hA_card]; omega)
      (fun x hxA y hyB ↦ ?_) hPi_empty
    have hxPC : x ∈ P i ∩ C := Set.mem_toFinset.mp (hAB_sub (hA_sub hxA))
    have hyPC : y ∈ P i ∩ C := Set.mem_toFinset.mp (hAB_sub (Finset.sdiff_subset hyB))
    exact inducedSubgraph_adj.mpr ⟨hxPC.1, hyPC.1,
      hC hxPC.2 hyPC.2 fun heq ↦ (Finset.mem_sdiff.mp hyB).2 (heq ▸ hxA)⟩
  let V₀ : Set (Fin n) := {x : Fin n | x.val < t}
  let V₁ : Set (Fin n) := {x : Fin n | t ≤ x.val ∧ x.val < t + k}
  let V₂ : Set (Fin n) := {x : Fin n | t + k ≤ x.val}
  have hV₁_lt : (P i ∩ V₁).ncard < 2 * s := hclique_lt V₁ fun {x y} hx hy hne ↦ by
    rw [errorOptimalityGraph_adj, hk_def]
    have : t ≤ x.val ∧ x.val < t + k := hx
    have : t ≤ y.val ∧ y.val < t + k := hy
    exact ⟨hne, by omega⟩
  have hV₂_lt : (P i ∩ V₂).ncard < 2 * s := hclique_lt V₂ fun {x y} hx hy hne ↦ by
    rw [errorOptimalityGraph_adj, hk_def]
    have : t + k ≤ x.val := hx
    have : t + k ≤ y.val := hy
    exact ⟨hne, by omega⟩
  have hV₀_le : (P i ∩ V₀).ncard ≤ t :=
    (Set.ncard_le_ncard Set.inter_subset_right).trans <| by
      rw [show V₀ = {x : Fin n | 0 ≤ x.val ∧ x.val < t} by ext x; simp [V₀],
        ncard_set_Ico_fin (by omega), Nat.sub_zero]
  have hcov : P i ⊆ (P i ∩ V₀) ∪ (P i ∩ V₁) ∪ (P i ∩ V₂) := fun x hx ↦ by
    by_cases h0 : x.val < t
    · exact Or.inl (Or.inl ⟨hx, h0⟩)
    · by_cases h1 : x.val < t + k
      · exact Or.inl (Or.inr ⟨hx, Nat.le_of_not_lt h0, h1⟩)
      · exact Or.inr ⟨hx, Nat.le_of_not_lt h1⟩
  have hPi_le : (P i).ncard ≤ (P i ∩ V₀).ncard + (P i ∩ V₁).ncard + (P i ∩ V₂).ncard :=
    (Set.ncard_le_ncard hcov (Set.toFinite _)).trans <|
      (Set.ncard_union_le _ _).trans <| Nat.add_le_add_right (Set.ncard_union_le _ _) _
  have hPi_bound : (P i).ncard + 2 ≤ t + 4 * s := by omega
  have hPi_gt : (Fintype.card (Fin n) : ℝ) / 4 - 1 < ((P i).ncard : ℝ) := by
    have h := (abs_lt.mp (hPi_size i hid)).1
    rw [Fintype.card_fin] at h ⊢; push_cast at h ⊢; linarith
  have hle_R : ((P i).ncard : ℝ) + 2 ≤ (t : ℝ) + 4 * (s : ℝ) := by exact_mod_cast hPi_bound
  have hn_R : 16 * (s : ℝ) + 4 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Fintype.card_fin] at hPi_gt; linarith

end Papers.arxiv_2507_17739
