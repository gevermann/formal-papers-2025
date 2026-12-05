module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Maezawa, Akira Saito, "Preorder
   induced by rainbow forbidden subgraphs", arXiv:2502.00667, https://arxiv.org/abs/2502.00667,
   DOI: https://doi.org/10.1016/j.disc.2025.114817. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_00667/README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import PaperLib.Combinatorics.SimpleGraph.RainbowForbidden
public import Papers.arxiv_2502_00667.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Domain of Study, Quotient Poset, and Rainbow `P_4` Recoloring

Formalizes Section 2 ("Domain and Target of Study") of `arXiv:2502.00667`:
- `IsInFamilyH`: the domain $\mathcal{H} = \mathcal{H}_1 \setminus \{P_1, P_2, P_3, P_4\}$ of
  finite connected simple graphs not isomorphic to $P_1, P_2, P_3, P_4$, together with its
  equivalence to connectedness plus `¬ (H ⊑ pathGraph 4)` and basic structural consequences
  (`two_le_maxDegree_of_isInFamilyH`, membership of `pathGraph k`, `cycleGraph k`, `starGraph`,
  `subdividedStar`, `starPlusEdge`, `Z1Graph`, `barbellGraph`, `spiderGraph`);
- Thomason–Wagner consequence on $\mathcal{H}$ (`rainbowPreorder_pathGraph_four`)
  and `exists_isRainbowFree_of_isInFamilyH` (showing that for every $H \in \mathcal{H}$ and
  every $t > 0$ there exists a rainbow $H$-free edge-colored finite complete graph realizing at
  least $t$ colors);
- `HGraph` and the quotient poset `HClass` ($\mathcal{H}/\!\equiv$) with `PartialOrder HClass`,
  representing finite graphs in $\mathcal{H}$ with vertex set in $\mathbb{N}$ modulo mutual
  `RainbowPreorder`;
- `exists_rainbow_path4_at_most_one_bad_color` and `exists_rainbow_path4_outside_of_colorCount`,
  the recoloring-and-Thomason–Wagner lemmas used across Section 4 to extract a rainbow $P_4$
  with at most one edge from a specified color set.

## Main declarations

- `Papers.arxiv_2502_00667.IsInFamilyH`,
  `Papers.arxiv_2502_00667.isInFamilyH_iff_connected_and_not_isContained_pathGraph_four`
- `Papers.arxiv_2502_00667.exists_isRainbowFree_of_isInFamilyH`
- `Papers.arxiv_2502_00667.HGraph`, `Papers.arxiv_2502_00667.HClass`,
  `Papers.arxiv_2502_00667.instPartialOrderHClass`
- `Papers.arxiv_2502_00667.exists_rainbow_path4_at_most_one_bad_color`,
  `Papers.arxiv_2502_00667.exists_rainbow_path4_outside_of_colorCount`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Section 2
(lines 388–498): Theorem `\label{tw}` (L417–421), definition of $\mathcal{H}$ (L435–436),
Lemma `\label{domain}` (L439–461), and $(\mathcal{H}/\!\equiv, \le)$ (L477–493).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

/-! ### 1. The Domain $\mathcal{H}$ and Characterization via `pathGraph 4` -/

/-- A simple graph `H` belongs to the domain $\mathcal{H} = \mathcal{H}_1 \setminus
\{P_1, P_2, P_3, P_4\}$ if it is connected (hence nonempty) and not isomorphic to `pathGraph n`
for any $1 \le n \le 4$. -/
def IsInFamilyH {W : Type*} (H : SimpleGraph W) : Prop :=
  H.Connected ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 4 → IsEmpty (H ≃g pathGraph n)

/-- Definitional expansion of `IsInFamilyH`. -/
lemma isInFamilyH_def {W : Type*} (H : SimpleGraph W) :
    IsInFamilyH H = (H.Connected ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 4 → IsEmpty (H ≃g pathGraph n)) := by rfl

/-- Characterization of `IsInFamilyH`. -/
@[simp, grind =]
lemma isInFamilyH_iff {W : Type*} {H : SimpleGraph W} :
    IsInFamilyH H ↔ H.Connected ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 4 → IsEmpty (H ≃g pathGraph n) := by rfl

/-- `IsInFamilyH` is invariant under graph isomorphism. -/
theorem isInFamilyH_congr {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    IsInFamilyH H₁ ↔ IsInFamilyH H₂ := by
  refine ⟨fun ⟨hc, hnp⟩ ↦ ⟨e.connected_iff.mp hc, fun n hn1 hn4 ↦ ⟨fun f ↦
      (hnp n hn1 hn4).false (e.trans f)⟩⟩,
    fun ⟨hc, hnp⟩ ↦ ⟨e.connected_iff.mpr hc, fun n hn1 hn4 ↦ ⟨fun f ↦
      (hnp n hn1 hn4).false (e.symm.trans f)⟩⟩⟩

private lemma pathGraph_degree_le_two (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  have hsub : (pathGraph n).neighborFinset v ⊆
      (if h1 : v.val + 1 < n then {⟨v.val + 1, h1⟩} else ∅) ∪
      (if 1 ≤ v.val then {⟨v.val - 1, by omega⟩} else ∅) := by
    intro w hw
    rw [mem_neighborFinset, pathGraph_adj] at hw
    rw [Finset.mem_union]
    rcases hw with hw | hw
    · left
      have h1 : v.val + 1 < n := by omega
      simp only [h1, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by change w.val = v.val + 1; omega)
    · right
      have h1 : 1 ≤ v.val := by omega
      simp only [h1, ↓reduceIte, Finset.mem_singleton]
      exact Fin.ext (by change w.val = v.val - 1; omega)
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have hc1 : (if h1 : v.val + 1 < n then ({⟨v.val + 1, h1⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  have hc2 : (if 1 ≤ v.val then ({⟨v.val - 1, by omega⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  omega

private lemma isAcyclic_pathGraph_four : (pathGraph 4).IsAcyclic := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hedges : (pathGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_singleton]
    fin_cases u <;> fin_cases v <;> decide
  have htree : (pathGraph 4).IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      card_edgeSet, hedges]
    exact ⟨hconn, by decide⟩
  exact htree.isAcyclic

/-- `pathGraph m` embeds in `pathGraph n` whenever $m \le n$. -/
theorem pathGraph_isContained_of_le {m n : ℕ} (hmn : m ≤ n) : pathGraph m ⊑ pathGraph n := by
  refine ⟨⟨⟨Fin.castLE hmn, fun {u v} huv ↦ ?_⟩, Fin.castLE_injective hmn⟩⟩
  simpa [pathGraph_adj] using huv

/-- A connected finite graph embeds into `pathGraph 4` iff it is isomorphic to `pathGraph n` for
some $1 \le n \le 4$. -/
theorem isContained_pathGraph_four_iff_exists_iso {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) :
    (H ⊑ pathGraph 4) ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4 ∧ Nonempty (H ≃g pathGraph n) := by
  classical
  have := Fintype.ofFinite W
  constructor
  · rintro ⟨f⟩
    have hcard_pos : 1 ≤ Fintype.card W := by
      have := hconn.nonempty
      exact Fintype.card_pos
    have hcard_le : Fintype.card W ≤ 4 := by
      simpa using Fintype.card_le_of_injective f f.injective
    have hdeg : ∀ w : W, H.degree w ≤ 2 := fun w ↦ by
      have h1 : H.degree w ≤ (pathGraph 4).degree (f w) := by
        have hsub : (H.neighborFinset w).image f ⊆ (pathGraph 4).neighborFinset (f w) := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          rw [mem_neighborFinset] at hz ⊢
          exact f.toHom.map_adj hz
        rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ f.injective]
        exact Finset.card_le_card hsub
      exact h1.trans (pathGraph_degree_le_two 4 (f w))
    rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
      hpath | ⟨h3, ⟨ecyc⟩⟩
    · exact ⟨Fintype.card W, hcard_pos, hcard_le, hpath⟩
    · exfalso
      have hacyc : H.IsAcyclic := fun _ c hc ↦
        isAcyclic_pathGraph_four (c.map f.toHom) (hc.map f.injective)
      have hacyc_cyc : (cycleGraph (Fintype.card W)).IsAcyclic := fun _ c hc ↦
        hacyc (c.map ecyc.symm.toHom) (hc.map ecyc.symm.injective)
      exact not_isAcyclic_cycleGraph h3 hacyc_cyc
  · rintro ⟨n, _, hn4, ⟨e⟩⟩
    exact IsContained.trans ⟨e.toCopy⟩ (pathGraph_isContained_of_le hn4)

/-- A finite simple graph `H` belongs to $\mathcal{H}$ if and only if `H` is connected and
`¬ (H ⊑ pathGraph 4)`. -/
theorem isInFamilyH_iff_connected_and_not_isContained_pathGraph_four
    {W : Type*} [Finite W] {H : SimpleGraph W} :
    IsInFamilyH H ↔ H.Connected ∧ ¬ (H ⊑ pathGraph 4) := by
  rw [isInFamilyH_iff]
  constructor
  · rintro ⟨hconn, hnp⟩
    refine ⟨hconn, fun hsub ↦ ?_⟩
    obtain ⟨n, hn1, hn4, ⟨e⟩⟩ := (isContained_pathGraph_four_iff_exists_iso hconn).mp hsub
    exact (hnp n hn1 hn4).false e
  · rintro ⟨hconn, hnsub⟩
    refine ⟨hconn, fun n hn1 hn4 ↦ ⟨fun e ↦ hnsub ?_⟩⟩
    exact (isContained_pathGraph_four_iff_exists_iso hconn).mpr ⟨n, hn1, hn4, ⟨e⟩⟩

/-- Every $H \in \mathcal{H}$ satisfies `¬ (H ⊑ pathGraph 4)`. -/
theorem not_isContained_pathGraph_four_of_isInFamilyH {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) : ¬ (H ⊑ pathGraph 4) :=
  (isInFamilyH_iff_connected_and_not_isContained_pathGraph_four.mp hH).2

/-- Every $H \in \mathcal{H}$ has at least `3` vertices. -/
theorem three_le_card_of_isInFamilyH {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) : 3 ≤ Fintype.card W := by
  classical
  by_contra hlt
  have h1 : 1 ≤ Fintype.card W := by
    have := hH.1.nonempty
    exact Fintype.card_pos
  have hdeg : ∀ w : W, H.degree w ≤ 2 := fun w ↦ by
    have := H.degree_lt_card_verts w
    omega
  rcases hH.1.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with hpath | ⟨h3, _⟩
  · obtain ⟨e⟩ := hpath
    exact (hH.2 (Fintype.card W) h1 (by omega)).false e
  · omega

private lemma cycleGraph_adj_zero_one {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [cycleGraph_adj']
  right
  have hsub : (⟨1, by omega⟩ : Fin n) - ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.sub_def]
    change (n - 0 + 1) % n = 1
    have h1 : n - 0 + 1 = n + 1 := by omega
    rw [h1, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]

private lemma cycleGraph_adj_pred_zero {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  rw [cycleGraph_adj']
  right
  have hsub : (⟨0, by omega⟩ : Fin n) - ⟨n - 1, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.sub_def]
    change (n - (n - 1) + 0) % n = 1
    have h1 : n - (n - 1) + 0 = 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]

/-- Every $H \in \mathcal{H}$ has maximum degree at least `2`. -/
theorem two_le_maxDegree_of_isInFamilyH {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH : IsInFamilyH H) : 2 ≤ H.maxDegree := by
  classical
  by_contra hlt
  have hdeg1 : ∀ w : W, H.degree w ≤ 1 := fun w ↦
    (H.degree_le_maxDegree w).trans (by omega)
  have hdeg2 : ∀ w : W, H.degree w ≤ 2 := fun w ↦ (hdeg1 w).trans (by omega)
  have hcard3 := three_le_card_of_isInFamilyH hH
  rcases hH.1.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg2 with hpath | ⟨h3, ⟨e⟩⟩
  · obtain ⟨e⟩ := hpath
    let w₁ : W := e.symm ⟨1, by omega⟩
    have h01 : H.Adj (e.symm ⟨0, by omega⟩) w₁ :=
      e.symm.map_adj_iff.mpr (by simp [pathGraph_adj])
    have h21 : H.Adj (e.symm ⟨2, by omega⟩) w₁ :=
      e.symm.map_adj_iff.mpr (by simp [pathGraph_adj])
    have hne : e.symm ⟨0, by omega⟩ ≠ e.symm ⟨2, by omega⟩ :=
      e.symm.injective.ne (by intro h; have hv := congrArg Fin.val h; change 0 = 2 at hv; omega)
    have h2le : 2 ≤ H.degree w₁ := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({e.symm ⟨0, by omega⟩, e.symm ⟨2, by omega⟩} : Finset W) ⊆
          H.neighborFinset w₁ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rw [mem_neighborFinset]
        · exact h01.symm
        · exact h21.symm
      simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    have := hdeg1 w₁
    omega
  · let w₀ : W := e.symm ⟨0, by omega⟩
    have h10 : H.Adj (e.symm ⟨1, by omega⟩) w₀ :=
      e.symm.map_adj_iff.mpr (cycleGraph_adj_zero_one h3).symm
    have hn0 : H.Adj (e.symm ⟨Fintype.card W - 1, by omega⟩) w₀ :=
      e.symm.map_adj_iff.mpr (cycleGraph_adj_pred_zero h3)
    have hne : e.symm ⟨1, by omega⟩ ≠ e.symm ⟨Fintype.card W - 1, by omega⟩ :=
      e.symm.injective.ne (by
        intro h; have hv := congrArg Fin.val h; change 1 = Fintype.card W - 1 at hv; omega)
    have h2le : 2 ≤ H.degree w₀ := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({e.symm ⟨1, by omega⟩, e.symm ⟨Fintype.card W - 1, by omega⟩} : Finset W) ⊆
          H.neighborFinset w₀ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rw [mem_neighborFinset]
        · exact h10.symm
        · exact hn0.symm
      simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    have := hdeg1 w₀
    omega

/-- Every $H \in \mathcal{H}$ has at least `3` edges. -/
theorem three_le_card_edgeFinset_of_isInFamilyH {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH : IsInFamilyH H) : 3 ≤ H.edgeFinset.card := by
  have hcard := three_le_card_of_isInFamilyH hH
  by_cases h4 : 4 ≤ Fintype.card W
  · have hconn_bound := hH.1.cyclomaticNumber_add_card_verts
    omega
  · have hc3 : Fintype.card W = 3 := by omega
    have hdeg2 : ∀ w : W, H.degree w ≤ 2 := fun w ↦ by
      have := H.degree_lt_card_verts w
      omega
    rcases hH.1.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg2 with hpath | ⟨h3, ⟨e⟩⟩
    · obtain ⟨e⟩ := hpath
      exact ((hH.2 (Fintype.card W) (by omega) (by omega)).false e).elim
    · have hed : H.edgeFinset.card = (cycleGraph (Fintype.card W)).edgeFinset.card := by
        rw [← H.card_edgeSet, ← (cycleGraph (Fintype.card W)).card_edgeSet]
        exact Fintype.card_congr e.mapEdgeSet
      rw [hed, card_edgeFinset_cycleGraph h3]
      omega

/-- If $H$ is connected and embeds a graph $H' \in \mathcal{H}$, then $H \in \mathcal{H}$. -/
theorem isInFamilyH_of_connected_of_isContained {W W' : Type*} [Finite W] [Finite W']
    {H : SimpleGraph W} {H' : SimpleGraph W'} (hconn : H.Connected)
    (hH' : IsInFamilyH H') (hsub : H' ⊑ H) : IsInFamilyH H := by
  rw [isInFamilyH_iff_connected_and_not_isContained_pathGraph_four]
  refine ⟨hconn, fun h4 ↦ ?_⟩
  exact not_isContained_pathGraph_four_of_isInFamilyH hH' (hsub.trans h4)

/-- `pathGraph k` belongs to $\mathcal{H}$ for every $k \ge 5$. -/
theorem isInFamilyH_pathGraph {k : ℕ} (hk : 5 ≤ k) : IsInFamilyH (pathGraph k) := by
  rw [isInFamilyH_iff_connected_and_not_isContained_pathGraph_four]
  refine ⟨connected_pathGraph.mpr (by omega), fun ⟨f⟩ ↦ ?_⟩
  have hle : k ≤ 4 := by simpa using Fintype.card_le_of_injective f f.injective
  omega

/-- `cycleGraph k` belongs to $\mathcal{H}$ for every $k \ge 3$. -/
theorem isInFamilyH_cycleGraph {k : ℕ} (hk : 3 ≤ k) : IsInFamilyH (cycleGraph k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rw [isInFamilyH_iff_connected_and_not_isContained_pathGraph_four]
  refine ⟨connected_cycleGraph_add_one (n := m + 2), fun ⟨f⟩ ↦ ?_⟩
  have hacyc : (cycleGraph (m + 3)).IsAcyclic := fun _ c hc ↦
    isAcyclic_pathGraph_four (c.map f.toHom) (hc.map f.injective)
  exact not_isAcyclic_cycleGraph (by omega) hacyc

/-- `starGraph (0 : Fin (k + 1))` ($K_{1,k}$) belongs to $\mathcal{H}$ for every $k \ge 3$. -/
theorem isInFamilyH_starGraph {k : ℕ} (hk : 3 ≤ k) :
    IsInFamilyH (starGraph (0 : Fin (k + 1))) := by
  rw [isInFamilyH_iff_connected_and_not_isContained_pathGraph_four]
  refine ⟨connected_starGraph _, fun ⟨f⟩ ↦ ?_⟩
  have hdeg0 : (starGraph (0 : Fin (k + 1))).degree 0 = k := by
    rw [degree_starGraph_center, Fintype.card_fin]
    omega
  have hsub : ((starGraph (0 : Fin (k + 1))).neighborFinset 0).image f ⊆
      (pathGraph 4).neighborFinset (f 0) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [mem_neighborFinset] at hz ⊢
    exact f.toHom.map_adj hz
  have hle : k ≤ 2 := by
    calc k = ((starGraph (0 : Fin (k + 1))).neighborFinset 0).card := by
            rw [card_neighborFinset_eq_degree, hdeg0]
      _ = (((starGraph (0 : Fin (k + 1))).neighborFinset 0).image f).card :=
            (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ ((pathGraph 4).neighborFinset (f 0)).card := Finset.card_le_card hsub
      _ = (pathGraph 4).degree (f 0) := card_neighborFinset_eq_degree _ _
      _ ≤ 2 := pathGraph_degree_le_two 4 (f 0)
  omega

/-- `subdividedStar k` ($K_{1,k}^+$) belongs to $\mathcal{H}$ for every $k \ge 3$. -/
theorem isInFamilyH_subdividedStar {k : ℕ} (hk : 3 ≤ k) :
    IsInFamilyH (subdividedStar k) :=
  isInFamilyH_of_connected_of_isContained (connected_subdividedStar k)
    (isInFamilyH_starGraph hk) (starGraph_isContained_subdividedStar (by omega))

/-- `starPlusEdge k` ($K_{1,k} + e$) belongs to $\mathcal{H}$ for every $k \ge 2$. -/
theorem isInFamilyH_starPlusEdge {k : ℕ} (hk : 2 ≤ k) :
    IsInFamilyH (starPlusEdge k) := by
  rw [isInFamilyH_iff_connected_and_not_isContained_pathGraph_four]
  refine ⟨connected_starPlusEdgeGraph (by omega), fun ⟨f⟩ ↦ ?_⟩
  have hacyc : (starPlusEdge k).IsAcyclic := fun _ c hc ↦
    isAcyclic_pathGraph_four (c.map f.toHom) (hc.map f.injective)
  exact not_isAcyclic_starPlusEdgeGraph (by omega) hacyc

/-- `Z1Graph` ($Z_1 = K_{1,3} + e$) belongs to $\mathcal{H}$. -/
theorem isInFamilyH_Z1Graph : IsInFamilyH Z1Graph :=
  isInFamilyH_starPlusEdge (k := 3) (by omega)

/-- `barbellGraph` ($B$) belongs to $\mathcal{H}$. -/
theorem isInFamilyH_barbellGraph : IsInFamilyH barbellGraph := by
  rw [isInFamilyH_iff_connected_and_not_isContained_pathGraph_four]
  refine ⟨isTree_barbellGraph.connected, fun ⟨f⟩ ↦ ?_⟩
  have hle : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) ≤ 4 := by
    simpa using Fintype.card_le_of_injective f f.injective
  have hc : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) = 6 := by decide
  omega

/-- `spiderGraph 2 2 1` ($S_{2,2,1}$) belongs to $\mathcal{H}$. -/
theorem isInFamilyH_spider221 : IsInFamilyH (spiderGraph 2 2 1) :=
  isInFamilyH_of_connected_of_isContained (isTree_spiderGraph _).connected
    (isInFamilyH_pathGraph (by omega)) pathGraph_five_isContained_spider221

/-- `spiderGraph 3 1 1` ($S_{3,1,1}$) belongs to $\mathcal{H}$. -/
theorem isInFamilyH_spider311 : IsInFamilyH (spiderGraph 3 1 1) :=
  isInFamilyH_of_connected_of_isContained (isTree_spiderGraph _).connected
    (isInFamilyH_pathGraph (by omega)) pathGraph_five_isContained_spider311

/-! ### 2. Thomason–Wagner Consequence and Domain Non-Triviality (`Lemma \ref{domain}`) -/

/-- The $4$-vertex path `pathGraph 4` precedes every graph $H$ in the rainbow-forbidden
preorder. -/
theorem rainbowPreorder_pathGraph_four {W : Type*} (H : SimpleGraph W) :
    RainbowPreorder (pathGraph 4) H :=
  RainbowPreorder.of_isContained_pathGraph_four H IsContained.rfl

/-- Edge-color function on `Fin m × Bool` assigning `i + 1` to matching edges `(i, false)-(i, true)`
and `m + 1` to all non-matching edges. -/
def matchingColorPair (m : ℕ) : Sym2 (Fin m × Bool) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    if u.1 = v.1 ∧ u.2 ≠ v.2 then u.1.val + 1 else m + 1, by
    intro u v
    by_cases h1 : u.1 = v.1
    · dsimp
      rw [h1]
      by_cases h2 : u.2 = v.2 <;> simp [h2, eq_comm]
    · have h1' : v.1 ≠ u.1 := Ne.symm h1
      simp [h1, h1']⟩

/-- In a complete graph on `(Fin m × Bool)` colored with `1..m` on the `m` matching edges
`(i, false)-(i, true)` and `m + 1` on all other edges, every connected rainbow subgraph embeds
into `pathGraph 4`. -/
theorem isContained_pathGraph_four_of_isRainbowCopy_matchingLabeling {W : Type*} [Finite W]
    {H : SimpleGraph W} (hconn : H.Connected) (m : ℕ)
    (f : Copy H (⊤ : SimpleGraph (Fin m × Bool)))
    (hf : (EdgeLabeling.ofSym2 ⊤ (matchingColorPair m)).IsRainbowGraphCopy f) :
    H ⊑ pathGraph 4 := by
  classical
  have := Fintype.ofFinite W
  let C : TopEdgeLabeling (Fin m × Bool) ℕ := EdgeLabeling.ofSym2 ⊤ (matchingColorPair m)
  have hnonmatch_unique : ∀ {u₁ v₁ u₂ v₂ : W} (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      (f u₁).1 ≠ (f v₁).1 → (f u₂).1 ≠ (f v₂).1 → s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hn₁ hn₂
    apply (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) h₁ h₂
    have hc₁ : C.get (f u₁) (f v₁) (f.toHom.map_adj h₁) = m + 1 := by
      simp [C, EdgeLabeling.ofSym2_get, matchingColorPair, hn₁]
    have hc₂ : C.get (f u₂) (f v₂) (f.toHom.map_adj h₂) = m + 1 := by
      simp [C, EdgeLabeling.ofSym2_get, matchingColorPair, hn₂]
    exact hc₁.trans hc₂.symm
  have hsameside_unique : ∀ {u₁ v₁ u₂ v₂ : W} (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      ¬ ((f u₁).1 = (f v₁).1 ∧ (f u₁).2 ≠ (f v₁).2) →
      ¬ ((f u₂).1 = (f v₂).1 ∧ (f u₂).2 ≠ (f v₂).2) →
      s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hn₁ hn₂
    apply (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) h₁ h₂
    have hc₁ : C.get (f u₁) (f v₁) (f.toHom.map_adj h₁) = m + 1 := by
      rw [EdgeLabeling.ofSym2_get]
      change (if (f u₁).1 = (f v₁).1 ∧ (f u₁).2 ≠ (f v₁).2 then (f u₁).1.val + 1 else m + 1) =
        m + 1
      exact ite_eq_right_iff.mpr fun h ↦ (hn₁ h).elim
    have hc₂ : C.get (f u₂) (f v₂) (f.toHom.map_adj h₂) = m + 1 := by
      rw [EdgeLabeling.ofSym2_get]
      change (if (f u₂).1 = (f v₂).1 ∧ (f u₂).2 ≠ (f v₂).2 then (f u₂).1.val + 1 else m + 1) =
        m + 1
      exact ite_eq_right_iff.mpr fun h ↦ (hn₂ h).elim
    exact hc₁.trans hc₂.symm
  let isMatch : W → W → Prop := fun u v ↦ (f u).1 = (f v).1 ∧ (f u).2 ≠ (f v).2
  have bool_eq_of_ne_left : ∀ {x y z : Bool}, x ≠ y → x ≠ z → y = z := by
    intro x y z hxy hxz
    cases x <;> cases y <;> cases z
    · exact (hxy rfl).elim
    · exact (hxy rfl).elim
    · exact (hxz rfl).elim
    · rfl
    · rfl
    · exact (hxz rfl).elim
    · exact (hxy rfl).elim
    · exact (hxy rfl).elim
  have hmatch_unique_nbr : ∀ {u v₁ v₂ : W}, isMatch u v₁ → isMatch u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ ⟨h1, hb1⟩ ⟨h2, hb2⟩
    exact f.injective (Prod.ext (h1.symm.trans h2) (bool_eq_of_ne_left hb1 hb2))
  have hdeg : ∀ u : W, H.degree u ≤ 2 := fun u ↦ by
    by_contra hgt
    have h3 : 2 < (H.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
    rw [mem_neighborFinset] at hv₁ hv₂ hv₃
    by_cases hm1 : isMatch u v₁ <;> by_cases hm2 : isMatch u v₂ <;> by_cases hm3 : isMatch u v₃
    · exact h12 (hmatch_unique_nbr hm1 hm2)
    · exact h12 (hmatch_unique_nbr hm1 hm2)
    · exact h13 (hmatch_unique_nbr hm1 hm3)
    · have hs := hsameside_unique hv₂ hv₃ hm2 hm3
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, rfl⟩ | ⟨huv, _⟩
      · exact h23 rfl
      · exact hv₃.ne huv
    · exact h23 (hmatch_unique_nbr hm2 hm3)
    · have hs := hsameside_unique hv₁ hv₃ hm1 hm3
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, rfl⟩ | ⟨huv, _⟩
      · exact h13 rfl
      · exact hv₃.ne huv
    · have hs := hsameside_unique hv₁ hv₂ hm1 hm2
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, rfl⟩ | ⟨huv, _⟩
      · exact h12 rfl
      · exact hv₂.ne huv
    · have hs := hsameside_unique hv₁ hv₂ hm1 hm2
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, rfl⟩ | ⟨huv, _⟩
      · exact h12 rfl
      · exact hv₂.ne huv
  have hfibers : (Finset.univ.image (fun w : W ↦ (f w).1)).card ≤ 2 := by
    by_contra hgt
    have h2 : 2 < (Finset.univ.image (fun w : W ↦ (f w).1)).card := by omega
    obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, hij12, hij13, hij23⟩ := Finset.two_lt_card.mp h2
    rw [Finset.mem_image] at hi₁ hi₂ hi₃
    obtain ⟨w₁, _, hw₁⟩ := hi₁
    obtain ⟨w₂, _, hw₂⟩ := hi₂
    obtain ⟨w₃, _, hw₃⟩ := hi₃
    have step_leave : ∀ {x y : W} (p : H.Walk x y), (f x).1 ≠ (f y).1 →
        ∃ u v : W, H.Adj u v ∧ (f u).1 = (f x).1 ∧ (f v).1 ≠ (f x).1 := by
      intro x y p
      induction p with
      | nil => intro h; exact (h rfl).elim
      | @cons a b c hab rest ih =>
        intro hac
        by_cases habf : (f b).1 = (f a).1
        · obtain ⟨u, v, huv, hu, hv⟩ := ih (by rw [habf]; exact hac)
          exact ⟨u, v, huv, hu.trans habf, by rwa [habf] at hv⟩
        · exact ⟨a, b, hab, rfl, habf⟩
    obtain ⟨p₂⟩ := hconn.preconnected w₂ w₁
    obtain ⟨u₂, v₂, hadj₂, hu₂, hv₂⟩ := step_leave p₂ (by rw [hw₂, hw₁]; exact hij12.symm)
    obtain ⟨p₃⟩ := hconn.preconnected w₃ w₁
    obtain ⟨u₃, v₃, hadj₃, hu₃, hv₃⟩ := step_leave p₃ (by rw [hw₃, hw₁]; exact hij13.symm)
    have hne_s : s(u₂, v₂) ≠ s(u₃, v₃) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hij23 (by rw [← hw₂, ← hu₂, hu₃, hw₃])
      · obtain ⟨p₁⟩ := hconn.preconnected w₁ w₂
        obtain ⟨u₁, v₁, hadj₁, hu₁, hv₁⟩ := step_leave p₁ (by rw [hw₁, hw₂]; exact hij12)
        have hs12 := hnonmatch_unique hadj₁ hadj₂ (fun h ↦ hv₁ (h.symm.trans hu₁))
          (fun h ↦ hv₂ (h.symm.trans hu₂))
        rw [Sym2.eq_iff] at hs12
        rcases hs12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij12 (by rw [← hw₁, ← hu₁, hu₂, hw₂])
        · exact hij13 (by rw [← hw₁, ← hu₁, hu₃, hw₃])
    exact hne_s (hnonmatch_unique hadj₂ hadj₃ (fun h ↦ hv₂ (h.symm.trans hu₂))
      (fun h ↦ hv₃ (h.symm.trans hu₃)))
  have hcard_le4 : Fintype.card W ≤ 4 := by
    have hinj : Function.Injective f := f.injective
    have hsub : Finset.univ.image f ⊆
        (Finset.univ.image (fun w : W ↦ (f w).1)) ×ˢ (Finset.univ : Finset Bool) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨w, _, rfl⟩ := hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ w),
        Finset.mem_univ _⟩
    calc Fintype.card W = (Finset.univ.image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.univ.image (fun w : W ↦ (f w).1)) ×ˢ (Finset.univ : Finset Bool)).card :=
          Finset.card_le_card hsub
      _ = (Finset.univ.image (fun w : W ↦ (f w).1)).card * 2 := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      _ ≤ 4 := by omega
  rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with hpath | ⟨h3, ⟨e⟩⟩
  · have hpos : 1 ≤ Fintype.card W := by
      have := hconn.nonempty
      exact Fintype.card_pos
    exact (isContained_pathGraph_four_iff_exists_iso hconn).mpr
      ⟨Fintype.card W, hpos, hcard_le4, hpath⟩
  · exfalso
    have no_rainbow_cycle : ∀ {n : ℕ} (g : Copy (cycleGraph n) (⊤ : SimpleGraph (Fin m × Bool))),
        (n = 3 ∨ n = 4) → ¬ C.IsRainbowGraphCopy g := by
      intro n g hn hg
      let isMn : Fin n → Fin n → Prop := fun i j ↦ (g i).1 = (g j).1 ∧ (g i).2 ≠ (g j).2
      have hnonMn : ∀ {a b c d : Fin n} (h₁ : (cycleGraph n).Adj a b)
          (h₂ : (cycleGraph n).Adj c d), ¬ isMn a b → ¬ isMn c d → s(a, b) = s(c, d) := by
        intro a b c d h₁ h₂ hn₁ hn₂
        apply (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hg) h₁ h₂
        have hc₁ : C.get (g a) (g b) (g.toHom.map_adj h₁) = m + 1 := by
          rw [EdgeLabeling.ofSym2_get]
          change (if isMn a b then (g a).1.val + 1 else m + 1) = m + 1
          exact ite_eq_right_iff.mpr fun h ↦ (hn₁ h).elim
        have hc₂ : C.get (g c) (g d) (g.toHom.map_adj h₂) = m + 1 := by
          rw [EdgeLabeling.ofSym2_get]
          change (if isMn c d then (g c).1.val + 1 else m + 1) = m + 1
          exact ite_eq_right_iff.mpr fun h ↦ (hn₂ h).elim
        exact hc₁.trans hc₂.symm
      have bool_eq_of_ne_ne : ∀ {x y z : Bool}, x ≠ y → y ≠ z → x = z := by
        intro x y z hxy hyz
        cases x <;> cases y <;> cases z
        · exact (hxy rfl).elim
        · exact (hxy rfl).elim
        · rfl
        · exact (hyz rfl).elim
        · exact (hyz rfl).elim
        · rfl
        · exact (hxy rfl).elim
        · exact (hxy rfl).elim
      have adj_not_both : ∀ (a b c : Fin n), a ≠ c → ¬ (isMn a b ∧ isMn b c) := by
        rintro a b c hac ⟨⟨h1, hb1⟩, ⟨h2, hb2⟩⟩
        exact hac (g.injective (Prod.ext (h1.trans h2) (bool_eq_of_ne_ne hb1 hb2)))
      rcases hn with rfl | rfl
      · have hadj01 : (cycleGraph 3).Adj 0 1 := by decide
        have hadj12 : (cycleGraph 3).Adj 1 2 := by decide
        have hadj20 : (cycleGraph 3).Adj 2 0 := by decide
        by_cases hm01 : isMn 0 1
        · have hnm12 : ¬ isMn 1 2 := fun h ↦ adj_not_both 0 1 2 (by decide) ⟨hm01, h⟩
          have hnm20 : ¬ isMn 2 0 := fun h ↦ adj_not_both 2 0 1 (by decide) ⟨h, hm01⟩
          exact absurd (hnonMn hadj12 hadj20 hnm12 hnm20) (by decide)
        · by_cases hm12 : isMn 1 2
          · have hnm20 : ¬ isMn 2 0 := fun h ↦ adj_not_both 1 2 0 (by decide) ⟨hm12, h⟩
            exact absurd (hnonMn hadj01 hadj20 hm01 hnm20) (by decide)
          · exact absurd (hnonMn hadj01 hadj12 hm01 hm12) (by decide)
      · have hadj01' : (cycleGraph 4).Adj 0 1 := by decide
        have hadj12' : (cycleGraph 4).Adj 1 2 := by decide
        have hadj23' : (cycleGraph 4).Adj 2 3 := by decide
        have hadj30' : (cycleGraph 4).Adj 3 0 := by decide
        have h012 : ¬ isMn 0 1 ∨ ¬ isMn 1 2 := by
          by_cases h01 : isMn 0 1
          · exact Or.inr fun h12 ↦ adj_not_both 0 1 2 (by decide) ⟨h01, h12⟩
          · exact Or.inl h01
        have h230 : ¬ isMn 2 3 ∨ ¬ isMn 3 0 := by
          by_cases h23 : isMn 2 3
          · exact Or.inr fun h30 ↦ adj_not_both 2 3 0 (by decide) ⟨h23, h30⟩
          · exact Or.inl h23
        rcases h012 with h1 | h1 <;> rcases h230 with h2 | h2
        · exact absurd (hnonMn hadj01' hadj23' h1 h2) (by decide)
        · exact absurd (hnonMn hadj01' hadj30' h1 h2) (by decide)
        · exact absurd (hnonMn hadj12' hadj23' h1 h2) (by decide)
        · exact absurd (hnonMn hadj12' hadj30' h1 h2) (by decide)
    exact no_rainbow_cycle (f.comp e.symm.toCopy) (by omega) (hf.comp_left e.symm.toCopy)

/-- For every $H \in \mathcal{H}$ and every natural number $t$, there exists a finite complete
graph edge-colored in at least $t$ colors that is rainbow $H$-free. -/
theorem exists_isRainbowFree_of_isInFamilyH {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) {t : ℕ} :
    ∃ (n : ℕ) (C : TopEdgeLabeling (Fin n) ℕ),
      t ≤ C.colorCount ∧ C.IsRainbowFree H := by
  classical
  let C₀ : TopEdgeLabeling (Fin t × Bool) ℕ := EdgeLabeling.ofSym2 ⊤ (matchingColorPair t)
  have hfree₀ : C₀.IsRainbowFree H := by
    intro f hf
    exact not_isContained_pathGraph_four_of_isInFamilyH hH
      (isContained_pathGraph_four_of_isRainbowCopy_matchingLabeling hH.1 t f hf)
  have hcnt₀ : t ≤ C₀.colorCount := by
    refine C₀.le_colorCount_of_injective_fin C₀.finite_usedColors
      (fun i : Fin t ↦ i.val + 1)
      (fun i j hij ↦ by dsimp at hij; exact Fin.ext (by omega))
      (fun i ↦ ?_)
    have hne : ((i, false) : Fin t × Bool) ≠ (i, true) := by simp
    refine ⟨⟨s((i, false), (i, true)), hne⟩, ?_⟩
    simp [C₀, EdgeLabeling.ofSym2_apply, matchingColorPair]
  let e := Fintype.equivFin (Fin t × Bool)
  let eTop : (⊤ : SimpleGraph (Fin (Fintype.card (Fin t × Bool)))) ≃g
      (⊤ : SimpleGraph (Fin t × Bool)) := Iso.completeGraph e.symm
  let C : TopEdgeLabeling (Fin (Fintype.card (Fin t × Bool))) ℕ :=
    EdgeLabeling.pullback C₀ eTop.toHom
  have hcnt : C.colorCount = C₀.colorCount := by
    refine congrArg Set.ncard ?_
    ext c
    refine ⟨fun ⟨e₀, he₀⟩ ↦ ⟨eTop.toHom.mapEdgeSet e₀, he₀⟩, fun ⟨e₀, he₀⟩ ↦ ?_⟩
    refine ⟨eTop.symm.toHom.mapEdgeSet e₀, ?_⟩
    have hcancel : eTop.toHom.mapEdgeSet (eTop.symm.toHom.mapEdgeSet e₀) = e₀ := by
      apply Subtype.ext
      change Sym2.map e.symm (Sym2.map e e₀.1) = e₀.1
      rw [Sym2.map_map]; simp
    change C₀ (eTop.toHom.mapEdgeSet (eTop.symm.toHom.mapEdgeSet e₀)) = c
    rwa [hcancel]
  exact ⟨Fintype.card (Fin t × Bool), C, hcnt ▸ hcnt₀,
    EdgeLabeling.IsRainbowFree.pullback hfree₀ eTop.toCopy⟩

/-! ### 3. Concrete Carrier $\mathcal{H}$ (`HGraph`) and Quotient Poset (`HClass`) -/

/-- Concrete type representing $\mathcal{H} \subset \mathcal{H}_0$: finite connected simple graphs
whose vertex set is a finite subset `V : Finset ℕ` of $\mathbb{N}$, excluding $P_1..P_4$. -/
structure HGraph where
  /-- The finite vertex set $V(H) \subset \mathbb{N}$. -/
  verts : Finset ℕ
  /-- The simple graph structure on `verts`. -/
  graph : SimpleGraph verts
  /-- Membership of `graph` in $\mathcal{H}$. -/
  mem_H : IsInFamilyH graph

private noncomputable def equivFinsetRange (W : Type*) [Finite W] :
    W ≃ (Finset.range (Nat.card W) : Set ℕ) :=
  (Finite.equivFin W).trans
    { toFun := fun i ↦ ⟨i.val, Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt)⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_range.mp (Finset.mem_coe.mp x.2)⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Embed any finite graph `H : SimpleGraph W` with `IsInFamilyH H` into `HGraph` via an
equivalence `W ≃ Fin (Nat.card W)` onto `Finset.range (Nat.card W) ⊂ ℕ`. -/
noncomputable def HGraph.ofFinite {W : Type*} [Finite W] (H : SimpleGraph W)
    (hH : IsInFamilyH H) : HGraph where
  verts := Finset.range (Nat.card W)
  graph := H.map (equivFinsetRange W)
  mem_H := (isInFamilyH_congr (Iso.map (equivFinsetRange W) H)).mp hH

/-- `HGraph.ofFinite H hH` has underlying graph isomorphic to `H`. -/
theorem HGraph.iso_ofFinite {W : Type*} [Finite W] (H : SimpleGraph W) (hH : IsInFamilyH H) :
    Nonempty ((HGraph.ofFinite H hH).graph ≃g H) :=
  ⟨(Iso.map (equivFinsetRange W) H).symm⟩

/-- Preorder instance on `HGraph` induced by `SimpleGraph.RainbowPreorder`. -/
instance instPreorderHGraph : Preorder HGraph where
  le A B := RainbowPreorder A.graph B.graph
  le_refl A := RainbowPreorder.refl A.graph
  le_trans _ _ _ := RainbowPreorder.trans

@[simp]
lemma HGraph.le_iff {A B : HGraph} : (A ≤ B) ↔ RainbowPreorder A.graph B.graph := by rfl

/-- Setoid on `HGraph` given by mutual `RainbowPreorder` (`SimpleGraph.RainbowEquiv`). -/
def HGraph.setoid : Setoid HGraph where
  r A B := RainbowEquiv A.graph B.graph
  iseqv :=
    { refl := fun A ↦ RainbowEquiv.refl A.graph
      symm := RainbowEquiv.symm
      trans := RainbowEquiv.trans }

/-- The quotient set $\mathcal{H}/\!\equiv$ of equivalence classes of graphs in $\mathcal{H}$
under mutual rainbow-forbidden implication. -/
abbrev HClass : Type :=
  Antisymmetrization HGraph (· ≤ ·)

/-- Partial order on $\mathcal{H}/\!\equiv$ (`HClass`), inherited canonically via
`Antisymmetrization`. -/
instance instPartialOrderHClass : PartialOrder HClass :=
  instPartialOrderAntisymmetrization

/-- Map any finite graph `H` with `IsInFamilyH H` to its equivalence class `[H] ∈ HClass`. -/
noncomputable def toHClass {W : Type*} [Finite W] (H : SimpleGraph W) (hH : IsInFamilyH H) :
    HClass :=
  toAntisymmetrization (· ≤ ·) (HGraph.ofFinite H hH)

/-- Order comparison in `HClass` agrees with `RainbowPreorder` on the underlying graphs. -/
@[simp]
theorem toHClass_le_toHClass_iff {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) :
    toHClass H₁ h₁ ≤ toHClass H₂ h₂ ↔ RainbowPreorder H₁ H₂ := by
  obtain ⟨e₁⟩ := HGraph.iso_ofFinite H₁ h₁
  obtain ⟨e₂⟩ := HGraph.iso_ofFinite H₂ h₂
  change RainbowPreorder (HGraph.ofFinite H₁ h₁).graph (HGraph.ofFinite H₂ h₂).graph ↔
    RainbowPreorder H₁ H₂
  exact rainbowPreorder_congr e₁ e₂

/-- Equality in `HClass` agrees with `RainbowEquiv` ($H_1 \equiv H_2$) on the underlying graphs. -/
@[simp]
theorem toHClass_eq_toHClass_iff {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) :
    toHClass H₁ h₁ = toHClass H₂ h₂ ↔ RainbowEquiv H₁ H₂ := by
  rw [le_antisymm_iff, toHClass_le_toHClass_iff, toHClass_le_toHClass_iff,
    SimpleGraph.rainbowEquiv_iff]

/-- Definitional equation for `toHClass`. -/
theorem toHClass_eq_toAntisymmetrization {W : Type*} [Finite W] (H : SimpleGraph W)
    (hH : IsInFamilyH H) :
    toHClass H hH = toAntisymmetrization (· ≤ ·) (HGraph.ofFinite H hH) := by
  rfl

/-- Every element of `HClass` is represented by `toHClass A.graph A.mem_H` for some `A : HGraph`. -/
theorem HClass.exists_rep (x : HClass) : ∃ A : HGraph, x = toHClass A.graph A.mem_H := by
  induction x using Quotient.ind with | _ A =>
  refine ⟨A, Quotient.sound ?_⟩
  obtain ⟨e⟩ := HGraph.iso_ofFinite A.graph A.mem_H
  exact ⟨RainbowPreorder.of_isContained ⟨e.symm.toCopy⟩,
    RainbowPreorder.of_isContained ⟨e.toCopy⟩⟩

/-- Induction principle for `HClass` in terms of `toHClass`. -/
theorem HClass.ind {motive : HClass → Prop}
    (h : ∀ A : HGraph, motive (toHClass A.graph A.mem_H)) (x : HClass) : motive x := by
  obtain ⟨A, rfl⟩ := HClass.exists_rep x
  exact h A

/-! ### 4. Recoloring and Thomason–Wagner Outside a Forbidden Vertex Set -/

/-- **Recoloring + Thomason–Wagner Lemma**: Let `C : TopEdgeLabeling V K` be an edge coloring of a
complete graph, `U : Set V` a subset of vertices, and `bad : Set K` a set of "low/used" colors.
Suppose `C` realizes `4` pairwise distinct colors outside `bad` on edges with both endpoints
outside `U`. Then `V \ U` contains `4` pairwise distinct vertices `z₀, z₁, z₂, z₃` forming a
rainbow path `z₀ - z₁ - z₂ - z₃` under `C` in which **at most one** of the three edges belongs to
`bad`, and the first edge `z₀ - z₁` has color **outside `bad`**. -/
theorem exists_rainbow_path4_at_most_one_bad_color {V K : Type*}
    (C : TopEdgeLabeling V K) (U : Set V) (bad : Set K)
    (hgood : ∃ c : Fin 4 → K, Function.Injective c ∧
      ∀ i : Fin 4, c i ∉ bad ∧
        ∃ u v : V, u ∉ U ∧ v ∉ U ∧ ∃ huv : u ≠ v, C.get u v huv = c i) :
    ∃ (z₀ z₁ z₂ z₃ : V)
      (h01 : z₀ ≠ z₁) (_h02 : z₀ ≠ z₂) (_h03 : z₀ ≠ z₃)
      (h12 : z₁ ≠ z₂) (_h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃),
      z₀ ∉ U ∧ z₁ ∉ U ∧ z₂ ∉ U ∧ z₃ ∉ U ∧
      C.get z₀ z₁ h01 ≠ C.get z₁ z₂ h12 ∧
      C.get z₀ z₁ h01 ≠ C.get z₂ z₃ h23 ∧
      C.get z₁ z₂ h12 ≠ C.get z₂ z₃ h23 ∧
      C.get z₀ z₁ h01 ∉ bad ∧
      ¬ (C.get z₁ z₂ h12 ∈ bad ∧ C.get z₂ z₃ h23 ∈ bad) := by
  classical
  obtain ⟨c, hc_inj, hc_mem⟩ := hgood
  let emb : (Uᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let φ : K → Option K := fun k ↦ if k ∈ bad then none else some k
  let C' : TopEdgeLabeling (Uᶜ : Set V) (Option K) := (C.pullback emb).compRight φ
  have he_ex : ∀ i : Fin 4, ∃ e : (⊤ : SimpleGraph (Uᶜ : Set V)).edgeSet,
      C' e = some (c i) := fun i ↦ by
    obtain ⟨hnbad, u, v, hu, hv, huv, hget⟩ := hc_mem i
    have hsub_ne : (⟨u, hu⟩ : (Uᶜ : Set V)) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
    refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), hsub_ne⟩, ?_⟩
    change φ (C.get u v huv) = some (c i)
    rw [hget]
    simp [φ, hnbad]
  choose e he using he_ex
  have hinj' : Function.Injective (C' ∘ e) := fun i j hij ↦ by
    change C' (e i) = C' (e j) at hij
    rw [he i, he j] at hij
    exact hc_inj (Option.some.inj hij)
  have hnotfree := TopEdgeLabeling.not_isRainbowFree_pathGraph_four_of_exists_four_colors C' e hinj'
  rw [EdgeLabeling.not_isRainbowFree_iff] at hnotfree
  obtain ⟨f, hf⟩ := hnotfree
  let y₀ := (f 0).1
  let y₁ := (f 1).1
  let y₂ := (f 2).1
  let y₃ := (f 3).1
  have hy_inj : Function.Injective (fun i : Fin 4 ↦ (f i).1) :=
    Subtype.val_injective.comp f.injective
  have hy01 : y₀ ≠ y₁ := hy_inj.ne (by decide)
  have hy02 : y₀ ≠ y₂ := hy_inj.ne (by decide)
  have hy03 : y₀ ≠ y₃ := hy_inj.ne (by decide)
  have hy12 : y₁ ≠ y₂ := hy_inj.ne (by decide)
  have hy13 : y₁ ≠ y₃ := hy_inj.ne (by decide)
  have hy23 : y₂ ≠ y₃ := hy_inj.ne (by decide)
  have hadj01 : (pathGraph 4).Adj 0 1 := by decide
  have hadj12 : (pathGraph 4).Adj 1 2 := by decide
  have hadj23 : (pathGraph 4).Adj 2 3 := by decide
  have hget_eq : ∀ (i j : Fin 4) (hij : (pathGraph 4).Adj i j) (hne : (f i).1 ≠ (f j).1),
      C'.get (f i) (f j) (f.toHom.map_adj hij) = φ (C.get (f i).1 (f j).1 hne) := by
    intro i j hij hne
    rfl
  have hc'01_12 : φ (C.get y₀ y₁ hy01) ≠ φ (C.get y₁ y₂ hy12) := by
    rw [← hget_eq 0 1 hadj01 hy01, ← hget_eq 1 2 hadj12 hy12]
    exact hf.ne_of_adj hadj01 hadj12 (by decide)
  have hc'01_23 : φ (C.get y₀ y₁ hy01) ≠ φ (C.get y₂ y₃ hy23) := by
    rw [← hget_eq 0 1 hadj01 hy01, ← hget_eq 2 3 hadj23 hy23]
    exact hf.ne_of_adj hadj01 hadj23 (by decide)
  have hc'12_23 : φ (C.get y₁ y₂ hy12) ≠ φ (C.get y₂ y₃ hy23) := by
    rw [← hget_eq 1 2 hadj12 hy12, ← hget_eq 2 3 hadj23 hy23]
    exact hf.ne_of_adj hadj12 hadj23 (by decide)
  have hne01_12 : C.get y₀ y₁ hy01 ≠ C.get y₁ y₂ hy12 := fun h ↦ hc'01_12 (congrArg φ h)
  have hne01_23 : C.get y₀ y₁ hy01 ≠ C.get y₂ y₃ hy23 := fun h ↦ hc'01_23 (congrArg φ h)
  have hne12_23 : C.get y₁ y₂ hy12 ≠ C.get y₂ y₃ hy23 := fun h ↦ hc'12_23 (congrArg φ h)
  have not_two_bad : ∀ {a b : K}, φ a ≠ φ b → ¬ (a ∈ bad ∧ b ∈ bad) := by
    rintro a b hne ⟨ha, hb⟩
    exact hne (by simp [φ, ha, hb])
  have hnb01_12 := not_two_bad hc'01_12
  have hnb01_23 := not_two_bad hc'01_23
  have hnb12_23 := not_two_bad hc'12_23
  by_cases hb01 : C.get y₀ y₁ hy01 ∉ bad
  · exact ⟨y₀, y₁, y₂, y₃, hy01, hy02, hy03, hy12, hy13, hy23,
      (f 0).2, (f 1).2, (f 2).2, (f 3).2,
      hne01_12, hne01_23, hne12_23, hb01, hnb12_23⟩
  · push Not at hb01
    have hb23 : C.get y₂ y₃ hy23 ∉ bad := fun h ↦ hnb01_23 ⟨hb01, h⟩
    have hb12 : C.get y₁ y₂ hy12 ∉ bad := fun h ↦ hnb01_12 ⟨hb01, h⟩
    have hswap : ∀ {a b : V} (h1 : a ≠ b) (h2 : b ≠ a), C.get a b h1 = C.get b a h2 :=
      fun h1 h2 ↦ congrArg C (Subtype.ext Sym2.eq_swap)
    refine ⟨y₃, y₂, y₁, y₀, hy23.symm, hy13.symm, hy03.symm, hy12.symm, hy02.symm, hy01.symm,
      (f 3).2, (f 2).2, (f 1).2, (f 0).2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hswap hy23.symm hy23, hswap hy12.symm hy12]; exact hne12_23.symm
    · rw [hswap hy23.symm hy23, hswap hy01.symm hy01]; exact hne01_23.symm
    · rw [hswap hy12.symm hy12, hswap hy01.symm hy01]; exact hne01_12.symm
    · rw [hswap hy23.symm hy23]; exact hb23
    · rw [hswap hy12.symm hy12]; exact fun ⟨h, _⟩ ↦ hb12 h

/-- Convenient `colorCount` wrapper for `exists_rainbow_path4_at_most_one_bad_color`: if `V` is
finite, `bad.ncard + 4 ≤ C.colorCount`, `bad` is finite, and every edge touching `U` has color in
`bad`, then there exists a rainbow `4`-path outside `U` whose first edge is outside `bad` and at
most one of whose edges lies in `bad`. -/
theorem exists_rainbow_path4_outside_of_colorCount {V K : Type*} [Finite V]
    (C : TopEdgeLabeling V K) (U : Set V) (bad : Set K) (hbad_fin : bad.Finite)
    (hcnt : bad.ncard + 4 ≤ C.colorCount)
    (hU : ∀ {u v : V} (huv : u ≠ v), (u ∈ U ∨ v ∈ U) → C.get u v huv ∈ bad) :
    ∃ (z₀ z₁ z₂ z₃ : V)
      (h01 : z₀ ≠ z₁) (_h02 : z₀ ≠ z₂) (_h03 : z₀ ≠ z₃)
      (h12 : z₁ ≠ z₂) (_h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃),
      z₀ ∉ U ∧ z₁ ∉ U ∧ z₂ ∉ U ∧ z₃ ∉ U ∧
      C.get z₀ z₁ h01 ≠ C.get z₁ z₂ h12 ∧
      C.get z₀ z₁ h01 ≠ C.get z₂ z₃ h23 ∧
      C.get z₁ z₂ h12 ≠ C.get z₂ z₃ h23 ∧
      C.get z₀ z₁ h01 ∉ bad ∧
      ¬ (C.get z₁ z₂ h12 ∈ bad ∧ C.get z₂ z₃ h23 ∈ bad) := by
  classical
  have := Fintype.ofFinite V
  have hused_fin : C.usedColors.Finite := C.finite_usedColors
  have hdiff_fin : (C.usedColors \ bad).Finite := hused_fin.sdiff
  have hcard_diff : 4 ≤ (C.usedColors \ bad).ncard := by
    have hunion : C.usedColors ⊆ (C.usedColors \ bad) ∪ bad := fun x hx ↦ by
      by_cases h : x ∈ bad
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have hle1 := Set.ncard_le_ncard hunion (hdiff_fin.union hbad_fin)
    have hle2 := Set.ncard_union_le (C.usedColors \ bad) bad
    rw [← EdgeLabeling.colorCount_def] at hle1
    omega
  have hcard_finset : Fintype.card hdiff_fin.toFinset = (C.usedColors \ bad).ncard := by
    rw [Fintype.card_coe, Set.ncard_eq_toFinset_card _ hdiff_fin]
  let eqv := (Fintype.equivFinOfCardEq hcard_finset).symm
  let c : Fin 4 → K := fun i ↦ (eqv ⟨i.val, lt_of_lt_of_le i.isLt hcard_diff⟩).1
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    have hsub : eqv ⟨i.val, lt_of_lt_of_le i.isLt hcard_diff⟩ =
        eqv ⟨j.val, lt_of_lt_of_le j.isLt hcard_diff⟩ := Subtype.ext hij
    have hv := congrArg Fin.val (eqv.injective hsub)
    change i.val = j.val at hv
    exact Fin.ext hv
  refine exists_rainbow_path4_at_most_one_bad_color C U bad ⟨c, hc_inj, fun i ↦ ?_⟩
  have hmem : c i ∈ C.usedColors \ bad :=
    hdiff_fin.mem_toFinset.mp (eqv ⟨i.val, lt_of_lt_of_le i.isLt hcard_diff⟩).2
  refine ⟨hmem.2, ?_⟩
  obtain ⟨⟨s, hs⟩, hce⟩ := hmem.1
  induction s using Sym2.ind with | _ u v =>
  have hu : u ∉ U := fun huU ↦ hmem.2 (hce ▸ hU hs (Or.inl huU))
  have hv : v ∉ U := fun hvU ↦ hmem.2 (hce ▸ hU hs (Or.inr hvU))
  exact ⟨u, v, hu, hv, hs, hce⟩

end Papers.arxiv_2502_00667
