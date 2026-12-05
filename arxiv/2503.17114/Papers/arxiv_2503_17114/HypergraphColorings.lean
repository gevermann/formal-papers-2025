module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Hypergraph Coloring Obstructions and Counterexamples

This module establishes all combinatorial non-`Maj`-colorability lemmas and exact counterexamples
from the paper:

* `strictMajorityOn_three_forcing` (`Claim \ref{clm-color}`): color forcing along `3`-uniform
  hyperedges under `Maj`-colorings.
* `wicket_not_maj_colorable` (`Lemma \ref{lem-wicket}`): wickets admit non-`Maj`-colorings.
* `cage_not_maj_colorable` (`Lemma \ref{lem:alternative1-kcage}`): `k`-cages (`k ≥ 2`) admit
  non-`Maj`-colorings.
* `weakFano_not_maj_colorable` (`Lemma \ref{lem:alternative2-weakfanoplane}`): weak Fano planes
  admit non-`Maj`-colorings.
* `oddButterfly_not_maj_colorable` (`Lemma \ref{lem:alternative3-butterfly}`): `(k, ℓ)`-odd
  butterflies admit non-`Maj`-colorings.
* `oddKite_not_maj_colorable` (`Lemma \ref{lem:alternative4-odd-kite}`): `(k, ℓ)`-odd kites admit
  non-`Maj`-colorings (with the corrected chord-edge parity).
* `grid_not_maj_colorable` (`Lemma \ref{lem-grid-comb}`): `k × k` grids (`k ≥ 2`) admit
  non-`Maj`-colorings.
* `chiCycle_not_maj_colorable` (`Lemma \ref{lem:chi-cycle-not-maj-colorable}`): simple `χ`-cycles
  admit non-`Maj`-colorings.
* `disproof_cor_loose_chi_cycle_not_maj_colorable`: public disproof of
  `Corollary \ref{cor:loose-chi-cycle-not-maj-colorable}` via an explicit connected linear
  `3`-uniform `14`-vertex `8`-edge hypergraph containing a loose `χ`-cycle whose every edge
  coloring is a `Maj`-coloring.
* `appendixNineFive_all_maj_colorable` (`Appendix \ref{appsec:95-graphs}`): every edge coloring
  of the `(9, 5)` appendix hypergraph is a `Maj`-coloring.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Majority Counting and Forcing Helpers -/

/-- If `strictMajorityOn e π = true`, strictly more than `#e / 2` elements of `e` satisfy `π`. -/
theorem card_filter_true_of_strictMajorityOn_true {V : Type*} (e : Finset V) (π : V → Bool)
    (h : BitString.strictMajorityOn e π = true) :
    e.card / 2 + 1 ≤ (e.filter fun v => π v = true).card := by
  simp only [BitString.strictMajorityOn, decide_eq_true_eq] at h
  omega

/-- If `strictMajorityOn e π = false`, at least `(#e + 1) / 2` elements of `e` satisfy
`π v = false`. -/
theorem card_filter_false_of_strictMajorityOn_false {V : Type*} (e : Finset V) (π : V → Bool)
    (h : BitString.strictMajorityOn e π = false) :
    (e.card + 1) / 2 ≤ (e.filter fun v => π v = false).card := by
  simp only [BitString.strictMajorityOn, decide_eq_false_iff_not, not_lt] at h
  have hsplit := Finset.card_filter_add_card_filter_not (s := e) (p := fun v => π v = true)
  have heq : (e.filter fun v => ¬π v = true) = e.filter fun v => π v = false := by
    ext v; simp [Bool.not_eq_true]
  rw [heq] at hsplit
  omega

/-- **Claim 2 (`clm-color`)**: On a `3`-element hyperedge `e`, if vertex `u ∈ e` has color `c`
and `strictMajorityOn e π = !c`, then every other vertex `v ∈ e` (`v ≠ u`) must have color
`!c`. -/
theorem strictMajorityOn_three_forcing {V : Type*} {e : Finset V} (he : e.card = 3)
    {π : V → Bool} {u v : V} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) {c : Bool}
    (hπu : π u = c) (hmaj : BitString.strictMajorityOn e π = !c) :
    π v = !c := by
  classical
  by_contra hne
  have hπv : π v = c := by cases hc : c <;> cases h : π v <;> simp_all
  have hpair : ({u, v} : Finset V) ⊆ e.filter (fun w => π w = c) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
  have h2 : 2 ≤ (e.filter fun w => π w = c).card := by
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
      _ ≤ (e.filter fun w => π w = c).card := Finset.card_le_card hpair
  cases c
  · have ht := card_filter_true_of_strictMajorityOn_true e π (by simpa using hmaj)
    have hsplit := Finset.card_filter_add_card_filter_not (s := e) (p := fun w => π w = true)
    have heq : (e.filter fun w => ¬π w = true) = e.filter fun w => π w = false := by
      ext w; simp [Bool.not_eq_true]
    rw [heq] at hsplit
    omega
  · have hf := card_filter_false_of_strictMajorityOn_false e π (by simpa using hmaj)
    have hsplit := Finset.card_filter_add_card_filter_not (s := e) (p := fun w => π w = true)
    have heq : (e.filter fun w => ¬π w = true) = e.filter fun w => π w = false := by
      ext w; simp [Bool.not_eq_true]
    rw [heq] at hsplit
    omega

/-- If two distinct vertices of a `3`-element edge `e` share color `c`, then
`strictMajorityOn e π = c`. -/
theorem strictMajorityOn_three_of_pair {V : Type*} {e : Finset V} (he : e.card = 3)
    {π : V → Bool} {u v : V} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) {c : Bool}
    (hπu : π u = c) (hπv : π v = c) :
    BitString.strictMajorityOn e π = c := by
  by_contra hne
  have hflip : BitString.strictMajorityOn e π = !c := by
    cases hc : c <;> cases h : BitString.strictMajorityOn e π <;> simp_all
  have := strictMajorityOn_three_forcing he hu hv huv hπu hflip
  cases c <;> simp_all

/-! ### 2. Wicket (`Lemma \ref{lem-wicket}`) -/

/-- The canonical non-`Maj`-coloring of `wicketHypergraph`: `false` (Red) on the `3` row edges
and `true` (Blue) on the `2` column edges. -/
def wicketColoring (e : Finset (Fin 3 × Fin 3)) : Bool :=
  decide (e = colEdge 3 0 ∨ e = colEdge 3 1)

theorem wicketColoring_rowEdge (a : Fin 3) : wicketColoring (rowEdge 3 a) = false := by
  simp only [wicketColoring, decide_eq_false_iff_not, not_or]
  exact ⟨rowEdge_ne_colEdge_of_two_le (by decide) a 0,
    rowEdge_ne_colEdge_of_two_le (by decide) a 1⟩

theorem wicketColoring_colEdge_zero : wicketColoring (colEdge 3 0) = true := by
  simp [wicketColoring]

theorem wicketColoring_colEdge_one : wicketColoring (colEdge 3 1) = true := by
  simp [wicketColoring]

/-- **Lemma (`lem-wicket`)**: `wicketColoring` is not a `Maj`-coloring of `wicketHypergraph`. -/
theorem wicket_not_maj_colorable : ¬ IsMajColoring wicketHypergraph wicketColoring := by
  rintro ⟨π, hπ⟩
  let U : Finset (Fin 3 × Fin 3) := colEdge 3 0 ∪ colEdge 3 1
  have hdisj : Disjoint (colEdge 3 0) (colEdge 3 1) :=
    disjoint_colEdge (by decide : (0 : Fin 3) ≠ 1)
  have hUcard : U.card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj, card_colEdge, card_colEdge]
  -- Each of the 2 columns has at least 2 true vertices, so U has ≥ 4 true vertices.
  have hcol0 : 2 ≤ ((colEdge 3 0).filter fun v => π v = true).card := by
    have h := hπ (colEdge 3 0) ((mem_edges_wicketHypergraph_iff _).mpr (Or.inr (Or.inl rfl)))
    have := card_filter_true_of_strictMajorityOn_true (colEdge 3 0) π
      (by simpa [wicketColoring] using h)
    rw [card_colEdge] at this
    omega
  have hcol1 : 2 ≤ ((colEdge 3 1).filter fun v => π v = true).card := by
    have h := hπ (colEdge 3 1) ((mem_edges_wicketHypergraph_iff _).mpr (Or.inr (Or.inr rfl)))
    have := card_filter_true_of_strictMajorityOn_true (colEdge 3 1) π
      (by simpa [wicketColoring] using h)
    rw [card_colEdge] at this
    omega
  have htrueU : 4 ≤ (U.filter fun v => π v = true).card := by
    have hfilt : U.filter (fun v => π v = true) =
        (colEdge 3 0).filter (fun v => π v = true) ∪
          (colEdge 3 1).filter (fun v => π v = true) :=
      Finset.filter_union _ _ _
    rw [hfilt, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    omega
  -- Each of the 3 rows has ≥ 2 false vertices, so at least 1 lies in cols {0, 1}.
  have hrow_false : ∀ i : Fin 3, 1 ≤ ((rowEdge 3 i ∩ U).filter fun v => π v = false).card := by
    intro i
    have h := hπ (rowEdge 3 i) ((mem_edges_wicketHypergraph_iff _).mpr (Or.inl ⟨i, rfl⟩))
    have hval : wicketColoring (rowEdge 3 i) = false := by
      simp only [wicketColoring, decide_eq_false_iff_not, not_or]
      exact ⟨rowEdge_ne_colEdge_of_two_le (by omega) i 0,
        rowEdge_ne_colEdge_of_two_le (by omega) i 1⟩
    rw [hval] at h
    have hf := card_filter_false_of_strictMajorityOn_false (rowEdge 3 i) π h
    rw [card_rowEdge] at hf
    have hsub : (rowEdge 3 i).filter (fun v => π v = false) ⊆
        insert (i, 2) ((rowEdge 3 i ∩ U).filter fun v => π v = false) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvr, hvπ⟩
      rcases v with ⟨a, b⟩
      have ha : a = i := mem_rowEdge_iff.mp hvr
      subst ha
      fin_cases b
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hvr, Finset.mem_union_left _ (mem_colEdge_iff.mpr rfl)⟩, hvπ⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hvr, Finset.mem_union_right _ (mem_colEdge_iff.mpr rfl)⟩, hvπ⟩)
      · exact Finset.mem_insert_self _ _
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  have hfalseU : 3 ≤ (U.filter fun v => π v = false).card := by
    have hsub : (Finset.univ : Finset (Fin 3)).biUnion
        (fun i => (rowEdge 3 i ∩ U).filter fun v => π v = false) ⊆
        U.filter (fun v => π v = false) := by
      intro v hv
      obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hv
      rcases Finset.mem_filter.mp hvi with ⟨hvru, hvπ⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hvru).2, hvπ⟩
    have hpw : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        (fun i => (rowEdge 3 i ∩ U).filter fun v => π v = false) := by
      intro i _ j _ hij
      exact ((disjoint_rowEdge hij).mono Finset.inter_subset_left Finset.inter_subset_left).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc 3 = ∑ _i : Fin 3, 1 := by decide
      _ ≤ ∑ i : Fin 3, ((rowEdge 3 i ∩ U).filter fun v => π v = false).card :=
          Finset.sum_le_sum fun i _ => hrow_false i
      _ = ((Finset.univ : Finset (Fin 3)).biUnion
            (fun i => (rowEdge 3 i ∩ U).filter fun v => π v = false)).card :=
          (Finset.card_biUnion hpw).symm
      _ ≤ (U.filter fun v => π v = false).card := Finset.card_le_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (p := fun v => π v = true)
  have heq : (U.filter fun v => ¬π v = true) = U.filter fun v => π v = false := by
    ext v; simp [Bool.not_eq_true]
  rw [heq, hUcard] at hsplit
  omega

/-- Existence formulation of `Lemma \ref{lem-wicket}`. -/
theorem exists_not_isMajColoring_wicket :
    ∃ Γ : Finset (Fin 3 × Fin 3) → Bool, ¬ IsMajColoring wicketHypergraph Γ :=
  ⟨wicketColoring, wicket_not_maj_colorable⟩

/-! ### 3. `k`-Cage (`Lemma \ref{lem:alternative1-kcage}`) -/

/-- The canonical non-`Maj`-coloring of a `k`-cage: `true` (Blue) on radial edges (those
containing the apex `none`) and `false` (Red) on horizontal edges. -/
def cageColoring (k : ℕ) (e : Finset (CageVertex k)) : Bool :=
  decide ((none : CageVertex k) ∈ e)

/-- **Lemma (`lem:alternative1-kcage`)**: For every `k ≥ 2`, `cageColoring k` is not a
`Maj`-coloring of `cageHypergraph k`. -/
theorem cage_not_maj_colorable {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsMajColoring (cageHypergraph k (by omega)) (cageColoring k) := by
  rintro ⟨π, hπ⟩
  let U : Finset (CageVertex k) := Finset.univ.erase none
  have hUcard : U.card = k * (k - 1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_option,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    omega
  -- Radial edges minus apex are pairwise disjoint in U, each contributing ≥ k / 2 true vertices.
  have hrad_sub : (Finset.univ : Finset (Fin k)).biUnion
      (fun c => ((cageRadialEdge k c).erase none).filter fun v => π v = true) ⊆
      U.filter (fun v => π v = true) := by
    intro v hv
    obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_filter.mp hvc with ⟨hve, hvπ⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hve).1, Finset.mem_univ _⟩, hvπ⟩
  have hrad_disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun c => ((cageRadialEdge k c).erase none).filter fun v => π v = true) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    have h1 := (Finset.mem_filter.mp hv₁).1
    have h2 := (Finset.mem_filter.mp hv₂).1
    rcases Finset.mem_erase.mp h1 with ⟨hvne, h1'⟩
    rcases Finset.mem_erase.mp h2 with ⟨-, h2'⟩
    rw [mem_cageRadialEdge_iff] at h1' h2'
    rcases h1' with rfl | ⟨r₁, rfl⟩
    · exact hvne rfl
    · rcases h2' with h | ⟨r₂, h⟩
      · cases h
      · cases h; exact hne rfl
  have hrad_each : ∀ c : Fin k,
      k / 2 ≤ (((cageRadialEdge k c).erase none).filter fun v => π v = true).card := by
    intro c
    have hmem : cageRadialEdge k c ∈ (cageHypergraph k (by omega)).edges :=
      (mem_edges_cageHypergraph_iff _ _).mpr (Or.inl ⟨c, rfl⟩)
    have h := hπ _ hmem
    have hcol : cageColoring k (cageRadialEdge k c) = true := by
      simp [cageColoring, mem_cageRadialEdge_iff]
    rw [hcol] at h
    have ht := card_filter_true_of_strictMajorityOn_true _ π h
    rw [card_cageRadialEdge (by omega)] at ht
    have hsub : (cageRadialEdge k c).filter (fun v => π v = true) ⊆
        insert none (((cageRadialEdge k c).erase none).filter fun v => π v = true) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvc, hvπ⟩
      by_cases hvn : v = none
      · subst hvn; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvn, hvc⟩, hvπ⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  have htrueU : k * (k / 2) ≤ (U.filter fun v => π v = true).card := by
    calc k * (k / 2) = ∑ _c : Fin k, (k / 2) := by simp
      _ ≤ ∑ c : Fin k, (((cageRadialEdge k c).erase none).filter fun v => π v = true).card :=
          Finset.sum_le_sum fun c _ => hrad_each c
      _ = ((Finset.univ : Finset (Fin k)).biUnion
            (fun c => ((cageRadialEdge k c).erase none).filter fun v => π v = true)).card :=
          (Finset.card_biUnion hrad_disj).symm
      _ ≤ (U.filter fun v => π v = true).card := Finset.card_le_card hrad_sub
  -- Horizontal edges are pairwise disjoint in U, each contributing ≥ (k + 1) / 2 false vertices.
  have hrow_sub : (Finset.univ : Finset (Fin (k - 1))).biUnion
      (fun r => (cageRowEdge k r).filter fun v => π v = false) ⊆
      U.filter (fun v => π v = false) := by
    intro v hv
    obtain ⟨r, -, hvr⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_filter.mp hvr with ⟨hve, hvπ⟩
    obtain ⟨c, rfl⟩ := mem_cageRowEdge_iff.mp hve
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨Option.some_ne_none _, Finset.mem_univ _⟩, hvπ⟩
  have hrow_disj : ((Finset.univ : Finset (Fin (k - 1))) : Set (Fin (k - 1))).PairwiseDisjoint
      (fun r => (cageRowEdge k r).filter fun v => π v = false) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    obtain ⟨c₁, rfl⟩ := mem_cageRowEdge_iff.mp (Finset.mem_filter.mp hv₁).1
    obtain ⟨c₂, h⟩ := mem_cageRowEdge_iff.mp (Finset.mem_filter.mp hv₂).1
    cases h
    exact hne rfl
  have hrow_each : ∀ r : Fin (k - 1),
      (k + 1) / 2 ≤ ((cageRowEdge k r).filter fun v => π v = false).card := by
    intro r
    have hmem : cageRowEdge k r ∈ (cageHypergraph k (by omega)).edges :=
      (mem_edges_cageHypergraph_iff _ _).mpr (Or.inr ⟨r, rfl⟩)
    have h := hπ _ hmem
    have hcol : cageColoring k (cageRowEdge k r) = false := by
      simp [cageColoring, mem_cageRowEdge_iff]
    rw [hcol] at h
    have hf := card_filter_false_of_strictMajorityOn_false _ π h
    rwa [card_cageRowEdge] at hf
  have hfalseU : (k - 1) * ((k + 1) / 2) ≤ (U.filter fun v => π v = false).card := by
    calc (k - 1) * ((k + 1) / 2) = ∑ _r : Fin (k - 1), ((k + 1) / 2) := by simp
      _ ≤ ∑ r : Fin (k - 1), ((cageRowEdge k r).filter fun v => π v = false).card :=
          Finset.sum_le_sum fun r _ => hrow_each r
      _ = ((Finset.univ : Finset (Fin (k - 1))).biUnion
            (fun r => (cageRowEdge k r).filter fun v => π v = false)).card :=
          (Finset.card_biUnion hrow_disj).symm
      _ ≤ (U.filter fun v => π v = false).card := Finset.card_le_card hrow_sub
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (p := fun v => π v = true)
  have heq : (U.filter fun v => ¬π v = true) = U.filter fun v => π v = false := by
    ext v; simp [Bool.not_eq_true]
  rw [heq, hUcard] at hsplit
  have hbound : k * (k / 2) + (k - 1) * ((k + 1) / 2) ≤ k * (k - 1) := by omega
  -- Split on parity of k: k = 2 * (m + 1) or k = 2 * m + 1.
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : (m' + 1 + (m' + 1)) / 2 = m' + 1 := by omega
    have h2 : (m' + 1 + (m' + 1) + 1) / 2 = m' + 1 := by omega
    have h3 : m' + 1 + (m' + 1) - 1 = 2 * m' + 1 := by omega
    rw [h1, h2, h3] at hbound
    nlinarith
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h3 : 2 * m + 1 - 1 = 2 * m := by omega
    rw [h1, h2, h3] at hbound
    have hm : 1 ≤ m := by omega
    nlinarith

/-! ### 4. Weak Fano Plane (`Lemma \ref{lem:alternative2-weakfanoplane}`) -/

/-- The canonical non-`Maj`-coloring of `weakFanoHypergraph`: `false` (Red) on edges containing
vertex `0` and `true` (Blue) on all other edges. -/
def weakFanoColoring (e : Finset (Fin 7)) : Bool :=
  decide ((0 : Fin 7) ∉ e)

/-- **Lemma (`lem:alternative2-weakfanoplane`)**: `weakFanoColoring` is not a `Maj`-coloring of
`weakFanoHypergraph`. -/
theorem weakFano_not_maj_colorable :
    ¬ IsMajColoring weakFanoHypergraph weakFanoColoring := by
  rintro ⟨π, hπ⟩
  have h012 : BitString.strictMajorityOn ({0, 1, 2} : Finset (Fin 7)) π = false :=
    hπ {0, 1, 2} (by rw [edges_weakFanoHypergraph]; decide)
  have h234 : BitString.strictMajorityOn ({2, 3, 4} : Finset (Fin 7)) π = true :=
    hπ {2, 3, 4} (by rw [edges_weakFanoHypergraph]; decide)
  have h045 : BitString.strictMajorityOn ({0, 4, 5} : Finset (Fin 7)) π = false :=
    hπ {0, 4, 5} (by rw [edges_weakFanoHypergraph]; decide)
  have h256 : BitString.strictMajorityOn ({2, 5, 6} : Finset (Fin 7)) π = true :=
    hπ {2, 5, 6} (by rw [edges_weakFanoHypergraph]; decide)
  have h146 : BitString.strictMajorityOn ({1, 4, 6} : Finset (Fin 7)) π = true :=
    hπ {1, 4, 6} (by rw [edges_weakFanoHypergraph]; decide)
  have h135 : BitString.strictMajorityOn ({1, 3, 5} : Finset (Fin 7)) π = true :=
    hπ {1, 3, 5} (by rw [edges_weakFanoHypergraph]; decide)
  cases h0 : π 0
  · -- Case `π 0 = false`: `{0,1,2}` has `π 1 = false ∨ π 2 = false`, and `{0,4,5}` has
    -- `π 4 = false ∨ π 5 = false`. Every combination contradicts one of the 4 Blue lines.
    have h12 : π 1 = false ∨ π 2 = false := by
      by_contra h
      push Not at h
      have h1 : π 1 = true := Bool.eq_true_of_not_eq_false h.1
      have h2 : π 2 = true := Bool.eq_true_of_not_eq_false h.2
      have := strictMajorityOn_three_of_pair (e := ({0, 1, 2} : Finset (Fin 7))) (by decide)
        (by decide : (1 : Fin 7) ∈ _) (by decide : (2 : Fin 7) ∈ _) (by decide) h1 h2
      simp [h012] at this
    have h45 : π 4 = false ∨ π 5 = false := by
      by_contra h
      push Not at h
      have h4 : π 4 = true := Bool.eq_true_of_not_eq_false h.1
      have h5 : π 5 = true := Bool.eq_true_of_not_eq_false h.2
      have := strictMajorityOn_three_of_pair (e := ({0, 4, 5} : Finset (Fin 7))) (by decide)
        (by decide : (4 : Fin 7) ∈ _) (by decide : (5 : Fin 7) ∈ _) (by decide) h4 h5
      simp [h045] at this
    rcases h12 with h1 | h2 <;> rcases h45 with h4 | h5
    · have := strictMajorityOn_three_of_pair (e := ({1, 4, 6} : Finset (Fin 7))) (by decide)
        (by decide : (1 : Fin 7) ∈ _) (by decide : (4 : Fin 7) ∈ _) (by decide) h1 h4
      simp [h146] at this
    · have := strictMajorityOn_three_of_pair (e := ({1, 3, 5} : Finset (Fin 7))) (by decide)
        (by decide : (1 : Fin 7) ∈ _) (by decide : (5 : Fin 7) ∈ _) (by decide) h1 h5
      simp [h135] at this
    · have := strictMajorityOn_three_of_pair (e := ({2, 3, 4} : Finset (Fin 7))) (by decide)
        (by decide : (2 : Fin 7) ∈ _) (by decide : (4 : Fin 7) ∈ _) (by decide) h2 h4
      simp [h234] at this
    · have := strictMajorityOn_three_of_pair (e := ({2, 5, 6} : Finset (Fin 7))) (by decide)
        (by decide : (2 : Fin 7) ∈ _) (by decide : (5 : Fin 7) ∈ _) (by decide) h2 h5
      simp [h256] at this
  · -- Case `π 0 = true`: both `{0,1,2}` and `{0,4,5}` force `π 2 = false` and `π 4 = false`,
    -- contradicting `{2,3,4}` being Blue.
    have h2 : π 2 = false := strictMajorityOn_three_forcing (e := ({0, 1, 2} : Finset (Fin 7)))
      (by decide) (by decide : (0 : Fin 7) ∈ _) (by decide : (2 : Fin 7) ∈ _) (by decide) h0 h012
    have h4 : π 4 = false := strictMajorityOn_three_forcing (e := ({0, 4, 5} : Finset (Fin 7)))
      (by decide) (by decide : (0 : Fin 7) ∈ _) (by decide : (4 : Fin 7) ∈ _) (by decide) h0 h045
    have := strictMajorityOn_three_of_pair (e := ({2, 3, 4} : Finset (Fin 7))) (by decide)
      (by decide : (2 : Fin 7) ∈ _) (by decide : (4 : Fin 7) ∈ _) (by decide) h2 h4
    simp [h234] at this

/-! ### 5. `(k, ℓ)`-Odd Butterfly (`Lemma \ref{lem:alternative3-butterfly}`) -/

/-- Auxiliary alternating propagation along a chain of `3`-uniform hyperedges: if `π (w 0) = b` and
each edge `r < t` containing `{w r, w (r + 1)}` is colored `if r % 2 = 0 then !b else b`, then
`π (w r) = if r % 2 = 0 then b else !b` for all `r ≤ t`. -/
private theorem chain_alternating_forcing {V : Type*} {H : UniformHypergraph 3 V}
    {Γ : Finset V → Bool} {π : V → Bool}
    (hπ : ∀ e ∈ H.edges, BitString.strictMajorityOn e π = Γ e)
    {t : ℕ} (w : Fin (t + 1) → V) (edges : Fin t → Finset V) (b : Bool)
    (hmem : ∀ r : Fin t, edges r ∈ H.edges)
    (hinc : ∀ r : Fin t, w ⟨r.val, by omega⟩ ∈ edges r ∧ w ⟨r.val + 1, by omega⟩ ∈ edges r ∧
      w ⟨r.val, by omega⟩ ≠ w ⟨r.val + 1, by omega⟩)
    (hcol : ∀ r : Fin t, Γ (edges r) = if r.val % 2 = 0 then !b else b)
    (h0 : π (w ⟨0, by omega⟩) = b) :
    ∀ r : Fin (t + 1), π (w r) = if r.val % 2 = 0 then b else !b := by
  intro ⟨r, hr⟩
  induction r with
  | zero => simpa using h0
  | succ r ih =>
    have hprev := ih (by omega)
    let r' : Fin t := ⟨r, by omega⟩
    obtain ⟨h1, h2, hne⟩ := hinc r'
    have hcard : (edges r').card = 3 := H.edge_card _ (hmem r')
    have hmaj : BitString.strictMajorityOn (edges r') π = Γ (edges r') := hπ _ (hmem r')
    rw [hcol r'] at hmaj
    dsimp only [r'] at hmaj
    by_cases hp : r % 2 = 0
    · have hp1 : (r + 1) % 2 ≠ 0 := by omega
      simp only [hp, ↓reduceIte] at hprev hmaj
      simp only [hp1, ↓reduceIte]
      exact strictMajorityOn_three_forcing hcard h1 h2 hne hprev hmaj
    · have hp1 : (r + 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte] at hprev hmaj
      simp only [hp1, ↓reduceIte]
      have hmaj' : BitString.strictMajorityOn (edges r') π = !(!b) := by simpa using hmaj
      simpa using strictMajorityOn_three_forcing hcard h1 h2 hne hprev hmaj'

/-- **Lemma (`lem:alternative3-butterfly`)**: Every `(k, ℓ)`-odd butterfly in a `3`-uniform
hypergraph admits an edge coloring that is not a `Maj`-coloring. -/
theorem oddButterfly_not_maj_colorable {V : Type*} {H : UniformHypergraph 3 V}
    {k ℓ : ℕ} (B : OddButterfly H k ℓ) :
    ∃ Γ : Finset V → Bool, ¬ IsMajColoring H Γ := by
  classical
  let Γ : Finset V → Bool := fun s =>
    if h : ∃ i : Fin k, B.e i = s then decide (h.choose.val % 2 = 0)
    else if h' : ∃ j : Fin ℓ, B.f j = s then decide (h'.choose.val % 2 = 1)
    else false
  have hΓe : ∀ i : Fin k, Γ (B.e i) = decide (i.val % 2 = 0) := by
    intro i
    have hex : ∃ i' : Fin k, B.e i' = B.e i := ⟨i, rfl⟩
    have hch : hex.choose = i := B.he_inj hex.choose_spec
    simp only [Γ, dite_eq_left hex, hch]
  have hΓf : ∀ j : Fin ℓ, Γ (B.f j) = decide (j.val % 2 = 1) := by
    intro j
    have hnot : ¬ ∃ i : Fin k, B.e i = B.f j := fun ⟨i, hi⟩ => B.hef_disj i j hi
    have hex : ∃ j' : Fin ℓ, B.f j' = B.f j := ⟨j, rfl⟩
    have hch : hex.choose = j := B.hf_inj hex.choose_spec
    simp only [Γ, dite_eq_right hnot, dite_eq_left hex, hch]
  refine ⟨Γ, fun ⟨π, hπ⟩ => ?_⟩
  cases hu0 : π (B.u ⟨0, B.hk_pos⟩)
  · -- `π (u 0) = false`: propagate around first odd cycle `C₁`.
    let w : Fin (k + 1) → V := fun r =>
      if h : r.val < k then B.u ⟨r.val, h⟩ else B.u ⟨0, B.hk_pos⟩
    have hprop := chain_alternating_forcing hπ w B.e false B.he_mem
      (fun r => by
        obtain ⟨h1, h2, hne⟩ := B.he_inc r
        have hwr : w ⟨r.val, by omega⟩ = B.u r := by simp [w, r.isLt]
        have hwr1 : w ⟨r.val + 1, by omega⟩ = B.u ⟨(r.val + 1) % k, Nat.mod_lt _ B.hk_pos⟩ := by
          by_cases hlt : r.val + 1 < k
          · simp [w, hlt, Nat.mod_eq_of_lt hlt]
          · have heq : r.val + 1 = k := by omega
            simp [w, heq]
        rw [hwr, hwr1]
        exact ⟨h1, h2, hne⟩)
      (fun r => by
        rw [hΓe r]
        by_cases hp : r.val % 2 = 0 <;> simp [hp])
      (by simp [w, B.hk_pos, hu0])
    have hlast := hprop ⟨k, Nat.lt_succ_self k⟩
    have hwk : w ⟨k, Nat.lt_succ_self k⟩ = B.u ⟨0, B.hk_pos⟩ := by simp [w]
    have hmod : k % 2 ≠ 0 := by rcases B.hk_odd with ⟨m, rfl⟩; omega
    simp only [hwk, hu0, hmod, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at hlast
  · -- `π (u 0) = true`: propagate around second odd cycle `C₂`.
    let w : Fin (ℓ + 1) → V := fun r =>
      if h : r.val < ℓ then B.v ⟨r.val, h⟩ else B.v ⟨0, B.hℓ_pos⟩
    have hv0 : π (B.v ⟨0, B.hℓ_pos⟩) = true := by rw [B.hshared, hu0]
    have hprop := chain_alternating_forcing hπ w B.f true B.hf_mem
      (fun r => by
        obtain ⟨h1, h2, hne⟩ := B.hf_inc r
        have hwr : w ⟨r.val, by omega⟩ = B.v r := by simp [w, r.isLt]
        have hwr1 : w ⟨r.val + 1, by omega⟩ = B.v ⟨(r.val + 1) % ℓ, Nat.mod_lt _ B.hℓ_pos⟩ := by
          by_cases hlt : r.val + 1 < ℓ
          · simp [w, hlt, Nat.mod_eq_of_lt hlt]
          · have heq : r.val + 1 = ℓ := by omega
            simp [w, heq]
        rw [hwr, hwr1]
        exact ⟨h1, h2, hne⟩)
      (fun r => by
        rw [hΓf r]
        by_cases hp : r.val % 2 = 0
        · simp [hp]
        · have hp1 : r.val % 2 = 1 := by omega
          simp [hp1])
      (by simp [w, B.hℓ_pos, hv0])
    have hlast := hprop ⟨ℓ, Nat.lt_succ_self ℓ⟩
    have hwℓ : w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = B.v ⟨0, B.hℓ_pos⟩ := by simp [w]
    have hmod : ℓ % 2 ≠ 0 := by rcases B.hℓ_odd with ⟨m, rfl⟩; omega
    simp only [hwℓ, hv0, hmod, ↓reduceIte, Bool.not_true, Bool.true_eq_false] at hlast

/-! ### 6. `(k, ℓ)`-Odd Kite (`Lemma \ref{lem:alternative4-odd-kite}`) -/

/-- **Lemma (`lem:alternative4-odd-kite`)**: Every `(k, ℓ)`-odd kite in a `3`-uniform hypergraph
admits an edge coloring that is not a `Maj`-coloring (with the corrected chord-edge parity
`Γ(eChord) = decide (iChord % 2 = 1)`). -/
theorem oddKite_not_maj_colorable {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {k ℓ : ℕ} (K : OddKite H k ℓ) :
    ∃ Γ : Finset V → Bool, ¬ IsMajColoring H Γ := by
  classical
  let Γ : Finset V → Bool := fun s =>
    if s = K.eShared then true
    else if s = K.eChord then decide (K.iChord.val % 2 = 1)
    else if h : ∃ r : Fin (k - 1), K.e r = s then decide (h.choose.val % 2 = 0)
    else if h' : ∃ s' : Fin (ℓ - 1), K.f s' = s then decide (h'.choose.val % 2 = 1)
    else false
  have hΓshared : Γ K.eShared = true := by simp [Γ]
  have hΓchord : Γ K.eChord = decide (K.iChord.val % 2 = 1) := by
    simp [Γ, K.hshared_ne_chord.symm]
  have hΓe : ∀ r : Fin (k - 1), Γ (K.e r) = decide (r.val % 2 = 0) := by
    intro r
    have h1 : K.e r ≠ K.eShared := K.he_ne_shared r
    have h2 : K.e r ≠ K.eChord := K.he_ne_chord r
    have hex : ∃ r' : Fin (k - 1), K.e r' = K.e r := ⟨r, rfl⟩
    have hch : hex.choose = r := K.he_inj hex.choose_spec
    simp only [Γ, ite_eq_right h1, ite_eq_right h2, dite_eq_left hex, hch]
  have hΓf : ∀ s : Fin (ℓ - 1), Γ (K.f s) = decide (s.val % 2 = 1) := by
    intro s
    have h1 : K.f s ≠ K.eShared := K.hf_ne_shared s
    have h2 : K.f s ≠ K.eChord := K.hf_ne_chord s
    have h3 : ¬ ∃ r : Fin (k - 1), K.e r = K.f s := fun ⟨r, hr⟩ => K.hef_disj r s hr
    have hex : ∃ s' : Fin (ℓ - 1), K.f s' = K.f s := ⟨s, rfl⟩
    have hch : hex.choose = s := K.hf_inj hex.choose_spec
    simp only [Γ, ite_eq_right h1, ite_eq_right h2, dite_eq_right h3, dite_eq_left hex, hch]
  have hk_ge := K.hk_ge
  have hℓ_ge := K.hℓ_ge
  have hk_even : (k - 1) % 2 = 0 := by rcases K.hk_odd with ⟨m, rfl⟩; omega
  have hℓ_even : (ℓ - 1) % 2 = 0 := by rcases K.hℓ_odd with ⟨m, rfl⟩; omega
  refine ⟨Γ, fun ⟨π, hπ⟩ => ?_⟩
  cases hu0 : π (K.u ⟨0, by omega⟩) <;> cases huk : π (K.u ⟨k - 1, by omega⟩)
  · -- Case 1: `π (u 0) = false` and `π (u (k-1)) = false` contradicts `Γ eShared = true`.
    have hmaj := hπ K.eShared K.heShared_mem
    rw [hΓshared] at hmaj
    have hcard : K.eShared.card = 3 := H.edge_card _ K.heShared_mem
    have hmem0 : K.u ⟨0, by omega⟩ ∈ K.eShared := by rw [K.heShared_eq]; simp
    have hmemk : K.u ⟨k - 1, by omega⟩ ∈ K.eShared := by rw [K.heShared_eq]; simp
    have := strictMajorityOn_three_of_pair hcard hmem0 hmemk K.hu_ends_ne hu0 huk
    simp [hmaj] at this
  · -- Case 2a: `π (u 0) = false`, `π (u (k-1)) = true`: propagate forwards along `K.e`.
    have hprop := chain_alternating_forcing hπ
      (fun r : Fin ((k - 1) + 1) => K.u ⟨r.val, by omega⟩) K.e false K.he_mem
      (fun r => K.he_inc r)
      (fun r => by rw [hΓe r]; by_cases hp : r.val % 2 = 0 <;> simp [hp])
      hu0
    have hlast := hprop ⟨k - 1, by omega⟩
    simp only [hk_even, ↓reduceIte, huk, Bool.true_eq_false] at hlast
  · -- Case 2b: `π (u 0) = true`, `π (u (k-1)) = false`: propagate forwards along `K.f`.
    have hv0 : π (K.v ⟨0, by omega⟩) = true := by rw [K.hv0, hu0]
    have hprop := chain_alternating_forcing hπ
      (fun s : Fin ((ℓ - 1) + 1) => K.v ⟨s.val, by omega⟩) K.f true K.hf_mem
      (fun s => K.hf_inc s)
      (fun s => by
        rw [hΓf s]
        by_cases hp : s.val % 2 = 0
        · simp [hp]
        · have hp1 : s.val % 2 = 1 := by omega
          simp [hp1])
      hv0
    have hlast := hprop ⟨ℓ - 1, by omega⟩
    simp only [hℓ_even, ↓reduceIte, K.hvlast, huk, Bool.false_eq_true] at hlast
  · -- Case 3: `π (u 0) = true`, `π (u (k-1)) = true`.
    -- Forward along `K.f`: `π (v s) = decide (s % 2 = 0)`.
    have hv0 : π (K.v ⟨0, by omega⟩) = true := by rw [K.hv0, hu0]
    have hpropF := chain_alternating_forcing hπ
      (fun s : Fin ((ℓ - 1) + 1) => K.v ⟨s.val, by omega⟩) K.f true K.hf_mem
      (fun s => K.hf_inc s)
      (fun s => by
        rw [hΓf s]
        by_cases hp : s.val % 2 = 0
        · simp [hp]
        · have hp1 : s.val % 2 = 1 := by omega
          simp [hp1])
      hv0
    -- Backward along `K.e` from `u (k - 1) = true`: `π (u (k - 1 - r)) = decide (r % 2 = 0)`.
    have hpropE := chain_alternating_forcing hπ
      (fun r : Fin ((k - 1) + 1) => K.u ⟨k - 1 - r.val, by omega⟩)
      (fun r : Fin (k - 1) => K.e ⟨k - 2 - r.val, by omega⟩)
      true
      (fun r => K.he_mem ⟨k - 2 - r.val, by omega⟩)
      (fun r => by
        obtain ⟨h1, h2, hne⟩ := K.he_inc ⟨k - 2 - r.val, by omega⟩
        have hidx1 : k - 2 - r.val + 1 = k - 1 - r.val := by omega
        have hidx2 : k - 2 - r.val = k - 1 - (r.val + 1) := by omega
        refine ⟨?_, ?_, ?_⟩
        · convert h2 using 2; exact Fin.ext hidx1.symm
        · convert h1 using 2; exact Fin.ext hidx2.symm
        · intro heq
          apply hne
          convert heq.symm using 1
          · exact congrArg K.u (Fin.ext hidx2)
          · exact congrArg K.u (Fin.ext hidx1))
      (fun r => by
        rw [hΓe ⟨k - 2 - r.val, by omega⟩]
        by_cases hp : r.val % 2 = 0
        · have hp1 : (k - 2 - r.val) % 2 ≠ 0 := by omega
          simp [hp, hp1]
        · have hp1 : (k - 2 - r.val) % 2 = 0 := by omega
          simp [hp, hp1])
      (by simpa using huk)
    have hvi : π (K.v K.jChord) = if K.jChord.val % 2 = 0 then true else false := by
      simpa using hpropF ⟨K.jChord.val, by omega⟩
    have hui : π (K.u K.iChord) = if K.iChord.val % 2 = 0 then true else false := by
      have h := hpropE ⟨k - 1 - K.iChord.val, by omega⟩
      have hsub : k - 1 - (k - 1 - K.iChord.val) = K.iChord.val := by omega
      have hmod : (k - 1 - K.iChord.val) % 2 = 0 ↔ K.iChord.val % 2 = 0 := by omega
      simpa [hsub, hmod] using h
    rw [← K.hparity] at hvi
    have hcard : K.eChord.card = 3 := H.edge_card _ K.heChord_mem
    have hmemU : K.u K.iChord ∈ K.eChord := by rw [K.heChord_eq]; simp
    have hmemV : K.v K.jChord ∈ K.eChord := by rw [K.heChord_eq]; simp
    have hmaj := hπ K.eChord K.heChord_mem
    rw [hΓchord] at hmaj
    have hpair := strictMajorityOn_three_of_pair hcard hmemU hmemV K.hchord_uv_ne hui hvi
    rw [hpair] at hmaj
    by_cases hp : K.iChord.val % 2 = 0
    · simp [hp] at hmaj
    · have hp1 : K.iChord.val % 2 = 1 := by omega
      simp [hp1] at hmaj

/-! ### 7. `k × k` Grid (`Lemma \ref{lem-grid-comb}`) -/

/-- The canonical non-`Maj`-coloring of `gridHypergraph k`: `false` (Red) on row edges and `true`
(Blue) on column edges. -/
def gridColoring (k : ℕ) (e : Finset (Fin k × Fin k)) : Bool :=
  decide (∃ j : Fin k, e = colEdge k j)

theorem gridColoring_rowEdge {k : ℕ} (hk : 2 ≤ k) (a : Fin k) :
    gridColoring k (rowEdge k a) = false := by
  simp only [gridColoring, decide_eq_false_iff_not, not_exists]
  exact fun b => rowEdge_ne_colEdge_of_two_le hk a b

theorem gridColoring_colEdge {k : ℕ} (b : Fin k) :
    gridColoring k (colEdge k b) = true := by
  simp only [gridColoring, decide_eq_true_eq]
  exact ⟨b, rfl⟩

/-- **Lemma (`lem-grid-comb`)**: For every `k ≥ 2`, `gridColoring k` is not a `Maj`-coloring of
`gridHypergraph k`. -/
theorem grid_not_maj_colorable {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsMajColoring (gridHypergraph k) (gridColoring k) := by
  rintro ⟨π, hπ⟩
  let V : Finset (Fin k × Fin k) := Finset.univ
  -- Rows are pairwise disjoint, each with ≥ (k + 1) / 2 false vertices.
  have hfalse : k * ((k + 1) / 2) ≤ (V.filter fun v => π v = false).card := by
    have hsub : (Finset.univ : Finset (Fin k)).biUnion
        (fun i => (rowEdge k i).filter fun v => π v = false) ⊆
        V.filter (fun v => π v = false) := by
      intro v hv
      obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvi).2⟩
    have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun i => (rowEdge k i).filter fun v => π v = false) := by
      intro i _ j _ hij
      exact (disjoint_rowEdge hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have heach : ∀ i : Fin k,
        (k + 1) / 2 ≤ ((rowEdge k i).filter fun v => π v = false).card := by
      intro i
      have h := hπ (rowEdge k i) ((mem_edges_gridHypergraph_iff).mpr (Or.inl ⟨i, rfl⟩))
      have hcol : gridColoring k (rowEdge k i) = false := by
        simp only [gridColoring, decide_eq_false_iff_not, not_exists]
        exact fun j => rowEdge_ne_colEdge_of_two_le hk i j
      rw [hcol] at h
      have hf := card_filter_false_of_strictMajorityOn_false _ π h
      rwa [card_rowEdge] at hf
    calc k * ((k + 1) / 2) = ∑ _i : Fin k, ((k + 1) / 2) := by simp
      _ ≤ ∑ i : Fin k, ((rowEdge k i).filter fun v => π v = false).card :=
          Finset.sum_le_sum fun i _ => heach i
      _ = ((Finset.univ : Finset (Fin k)).biUnion
            (fun i => (rowEdge k i).filter fun v => π v = false)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (V.filter fun v => π v = false).card := Finset.card_le_card hsub
  -- Columns are pairwise disjoint, each with ≥ k / 2 + 1 true vertices.
  have htrue : k * (k / 2 + 1) ≤ (V.filter fun v => π v = true).card := by
    have hsub : (Finset.univ : Finset (Fin k)).biUnion
        (fun j => (colEdge k j).filter fun v => π v = true) ⊆
        V.filter (fun v => π v = true) := by
      intro v hv
      obtain ⟨j, -, hvj⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvj).2⟩
    have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun j => (colEdge k j).filter fun v => π v = true) := by
      intro i _ j _ hij
      exact (disjoint_colEdge hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have heach : ∀ j : Fin k,
        k / 2 + 1 ≤ ((colEdge k j).filter fun v => π v = true).card := by
      intro j
      have h := hπ (colEdge k j) ((mem_edges_gridHypergraph_iff).mpr (Or.inr ⟨j, rfl⟩))
      have hcol : gridColoring k (colEdge k j) = true := by
        simp only [gridColoring, decide_eq_true_eq]
        exact ⟨j, rfl⟩
      rw [hcol] at h
      have ht := card_filter_true_of_strictMajorityOn_true _ π h
      rwa [card_colEdge] at ht
    calc k * (k / 2 + 1) = ∑ _j : Fin k, (k / 2 + 1) := by simp
      _ ≤ ∑ j : Fin k, ((colEdge k j).filter fun v => π v = true).card :=
          Finset.sum_le_sum fun j _ => heach j
      _ = ((Finset.univ : Finset (Fin k)).biUnion
            (fun j => (colEdge k j).filter fun v => π v = true)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (V.filter fun v => π v = true).card := Finset.card_le_card hsub
  have hVcard : V.card = k * k := by
    simp [V, Fintype.card_prod, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not (s := V) (p := fun v => π v = true)
  have heq : (V.filter fun v => ¬π v = true) = V.filter fun v => π v = false := by
    ext v; simp [Bool.not_eq_true]
  rw [heq, hVcard] at hsplit
  have hhalf : (k + 1) / 2 + (k / 2 + 1) = k + 1 := by omega
  have hsum : k * (k + 1) ≤ k * k := by
    calc k * (k + 1) = k * ((k + 1) / 2) + k * (k / 2 + 1) := by rw [← mul_add, hhalf]
      _ ≤ k * k := by omega
  nlinarith

/-! ### 8. `χ`-Cycle (`Lemma \ref{lem:chi-cycle-not-maj-colorable}`) -/

/-- **Lemma (`lem:chi-cycle-not-maj-colorable`)**: Every simple `χ`-cycle in a `3`-uniform
hypergraph admits an edge coloring that is not a `Maj`-coloring. -/
theorem chiCycle_not_maj_colorable {V : Type*} {H : UniformHypergraph 3 V}
    {ℓ : ℕ} (C : ChiCycle H ℓ) :
    ∃ Γ : Finset V → Bool, ¬ IsMajColoring H Γ := by
  classical
  let m := 2 * ℓ
  have hm : 0 < m := by have := C.hℓ; omega
  let Γ : Finset V → Bool := fun s =>
    if h : ∃ r : Fin m, C.e r = s then decide (h.choose.val % 2 = 1) else false
  have hΓ : ∀ r : Fin m, Γ (C.e r) = decide (r.val % 2 = 1) := by
    intro r
    have hex : ∃ r' : Fin m, C.e r' = C.e r := ⟨r, rfl⟩
    have hch : hex.choose = r := C.he_inj hex.choose_spec
    simp only [Γ, dite_eq_left hex, hch]
  have hv_step_ne : ∀ r : Fin m,
      C.v r ≠ C.v ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩ := by
    intro r h
    have h1 := congrArg Fin.val (C.hv_inj h)
    dsimp only at h1
    have := C.hℓ
    by_cases hlt : r.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have : r.val + 1 = m := by omega
      rw [this, Nat.mod_self] at h1; omega
  refine ⟨Γ, fun ⟨π, hπ⟩ => ?_⟩
  -- Forward propagation along the even cycle starting from index `a` with color `b`:
  -- if `Γ (C.e ((a + t) % m))` alternates starting with `!b`, then `π (C.v ((a + t) % m))`
  -- alternates starting with `b`.
  have hfwd : ∀ (a : ℕ) (b : Bool),
      (∀ t : ℕ, Γ (C.e ⟨(a + t) % m, Nat.mod_lt _ hm⟩) = if t % 2 = 0 then !b else b) →
      π (C.v ⟨a % m, Nat.mod_lt _ hm⟩) = b →
      ∀ t : ℕ, π (C.v ⟨(a + t) % m, Nat.mod_lt _ hm⟩) = if t % 2 = 0 then b else !b := by
    intro a b hcol h0 t
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      let idx : Fin m := ⟨(a + t) % m, Nat.mod_lt _ hm⟩
      obtain ⟨h1, h2⟩ := C.he_inc idx
      have hidx_next : ((idx.val + 1) % m) = (a + (t + 1)) % m := by
        simp only [idx, ← Nat.add_assoc]
        exact Nat.mod_add_mod (a + t) m 1
      have h2' : C.v ⟨(a + (t + 1)) % m, Nat.mod_lt _ hm⟩ ∈ C.e idx := by
        convert h2 using 2; exact Fin.ext hidx_next.symm
      have hne : C.v idx ≠ C.v ⟨(a + (t + 1)) % m, Nat.mod_lt _ hm⟩ := by
        convert hv_step_ne idx using 2; exact Fin.ext hidx_next.symm
      have hcard : (C.e idx).card = 3 := H.edge_card _ (C.he_mem idx)
      have hmaj : BitString.strictMajorityOn (C.e idx) π = Γ (C.e idx) := hπ _ (C.he_mem idx)
      rw [hcol t] at hmaj
      by_cases hp : t % 2 = 0
      · have hp1 : (t + 1) % 2 ≠ 0 := by omega
        simp only [hp, ↓reduceIte] at ih hmaj
        simp only [hp1, ↓reduceIte]
        exact strictMajorityOn_three_forcing hcard h1 h2' hne ih hmaj
      · have hp1 : (t + 1) % 2 = 0 := by omega
        simp only [hp, ↓reduceIte] at ih hmaj
        simp only [hp1, ↓reduceIte]
        have hmaj' : BitString.strictMajorityOn (C.e idx) π = !(!b) := by simpa using hmaj
        simpa using strictMajorityOn_three_forcing hcard h1 h2' hne ih hmaj'
  -- Backward propagation along the even cycle starting from index `a` with color `b`.
  have hbwd : ∀ (a : ℕ) (b : Bool),
      (∀ t : ℕ, Γ (C.e ⟨(a + m - 1 - t % m) % m, Nat.mod_lt _ hm⟩) =
        if t % 2 = 0 then !b else b) →
      π (C.v ⟨a % m, Nat.mod_lt _ hm⟩) = b →
      ∀ t : ℕ, t ≤ m →
        π (C.v ⟨(a + m - t) % m, Nat.mod_lt _ hm⟩) = if t % 2 = 0 then b else !b := by
    intro a b hcol h0 t ht
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      have iht := ih (by omega)
      have htm : t % m = t := Nat.mod_eq_of_lt (by omega)
      let idx : Fin m := ⟨(a + m - (t + 1)) % m, Nat.mod_lt _ hm⟩
      obtain ⟨h1, h2⟩ := C.he_inc idx
      have hidx_next : (idx.val + 1) % m = (a + m - t) % m := by
        dsimp only [idx]
        rw [Nat.mod_add_mod]
        congr 1
        omega
      have h2' : C.v ⟨(a + m - t) % m, Nat.mod_lt _ hm⟩ ∈ C.e idx := by
        convert h2 using 2; exact Fin.ext hidx_next.symm
      have hne : C.v ⟨(a + m - t) % m, Nat.mod_lt _ hm⟩ ≠ C.v idx := by
        intro heq
        apply hv_step_ne idx
        convert heq.symm using 2; exact Fin.ext hidx_next
      have hcard : (C.e idx).card = 3 := H.edge_card _ (C.he_mem idx)
      have hmaj : BitString.strictMajorityOn (C.e idx) π = Γ (C.e idx) := hπ _ (C.he_mem idx)
      have hcolt := hcol t
      rw [htm, show a + m - 1 - t = a + m - (t + 1) by omega] at hcolt
      rw [hcolt] at hmaj
      by_cases hp : t % 2 = 0
      · have hp1 : (t + 1) % 2 ≠ 0 := by omega
        simp only [hp, ↓reduceIte] at iht hmaj
        simp only [hp1, ↓reduceIte]
        exact strictMajorityOn_three_forcing hcard h2' h1 hne iht hmaj
      · have hp1 : (t + 1) % 2 = 0 := by omega
        simp only [hp, ↓reduceIte] at iht hmaj
        simp only [hp1, ↓reduceIte]
        have hmaj' : BitString.strictMajorityOn (C.e idx) π = !(!b) := by simpa using hmaj
        simpa using strictMajorityOn_three_forcing hcard h2' h1 hne iht hmaj'
  -- Helper: `(x % m) % 2 = x % 2` since `m = 2 * ℓ` is even.
  have hmod2 : ∀ x : ℕ, (x % m) % 2 = x % 2 := by
    intro x
    have h2 : 2 ∣ m := ⟨ℓ, rfl⟩
    exact Nat.mod_mod_of_dvd x h2
  cases hw : π C.w
  · -- Case `π w = false`: `e jOdd` is Blue, forcing both `v jOdd` and `v (jOdd + 1)` to be Blue.
    have hcardJ : (C.e C.jOdd).card = 3 := H.edge_card _ (C.he_mem C.jOdd)
    have hmajJ : BitString.strictMajorityOn (C.e C.jOdd) π = true := by
      rw [hπ _ (C.he_mem C.jOdd), hΓ C.jOdd, C.hj_odd]; rfl
    obtain ⟨hj1, hj2⟩ := C.he_inc C.jOdd
    have hvj : π (C.v C.jOdd) = true :=
      strictMajorityOn_three_forcing hcardJ C.hw_mem_odd hj1 C.hw_ne_odd_left hw hmajJ
    have hvj1 : π (C.v ⟨(C.jOdd.val + 1) % m, Nat.mod_lt _ hm⟩) = true :=
      strictMajorityOn_three_forcing hcardJ C.hw_mem_odd hj2 C.hw_ne_odd_right hw hmajJ
    -- Forward from `a = jOdd + 1` (even) reaches `iEven` (even) with `π (v iEven) = true`.
    have hfwd_res := hfwd (C.jOdd.val + 1) true
      (fun t => by
        rw [hΓ, hmod2]
        have := C.hj_odd
        by_cases hp : t % 2 = 0 <;> simp [hp] <;> omega)
      hvj1 ((C.iEven.val + m - (C.jOdd.val + 1)) % m)
    have hidxF : ((C.jOdd.val + 1) + (C.iEven.val + m - (C.jOdd.val + 1)) % m) % m =
        C.iEven.val := by
      rw [Nat.add_mod_mod]
      have hlt : C.iEven.val < m := C.iEven.isLt
      have hltj : C.jOdd.val + 1 ≤ m := C.jOdd.isLt
      rw [show C.jOdd.val + 1 + (C.iEven.val + m - (C.jOdd.val + 1)) = C.iEven.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have htF_even : ((C.iEven.val + m - (C.jOdd.val + 1)) % m) % 2 = 0 := by
      rw [hmod2]; have := C.hi_even; have := C.hj_odd; have := C.jOdd.isLt; omega
    have hvi : π (C.v C.iEven) = true := by
      simp only [htF_even, ↓reduceIte] at hfwd_res
      rw [show (⟨((C.jOdd.val + 1) + (C.iEven.val + m - (C.jOdd.val + 1)) % m) % m,
          Nat.mod_lt _ hm⟩ : Fin m) = C.iEven from Fin.ext hidxF] at hfwd_res
      exact hfwd_res
    -- Backward from `a = jOdd` (odd) reaches `iEven + 1` (odd) with `π (v (iEven + 1)) = true`.
    let tB := (C.jOdd.val + m - (C.iEven.val + 1)) % m
    have hvj_mod : π (C.v ⟨C.jOdd.val % m, Nat.mod_lt _ hm⟩) = true := by
      rw [show (⟨C.jOdd.val % m, Nat.mod_lt _ hm⟩ : Fin m) = C.jOdd from
        Fin.ext (Nat.mod_eq_of_lt C.jOdd.isLt)]
      exact hvj
    have hbwd_res := hbwd C.jOdd.val true
      (fun t => by
        rw [hΓ, hmod2]
        have := C.hj_odd
        have htm : t % m < m := Nat.mod_lt _ hm
        have ht2 : (t % m) % 2 = t % 2 := hmod2 t
        by_cases hp : t % 2 = 0 <;> simp [hp] <;> omega)
      hvj_mod tB (Nat.mod_lt _ hm).le
    have hidxB : (C.jOdd.val + m - tB) % m = (C.iEven.val + 1) % m := by
      have h2 : C.iEven.val + 1 ≤ m := C.iEven.isLt
      by_cases hle : C.iEven.val + 1 ≤ C.jOdd.val
      · have : tB = C.jOdd.val - (C.iEven.val + 1) := by
          dsimp only [tB]
          rw [show C.jOdd.val + m - (C.iEven.val + 1) =
              (C.jOdd.val - (C.iEven.val + 1)) + m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by have := C.jOdd.isLt; omega)
        rw [this, show C.jOdd.val + m - (C.jOdd.val - (C.iEven.val + 1)) =
            (C.iEven.val + 1) + m by omega, Nat.add_mod_right]
      · have : tB = C.jOdd.val + m - (C.iEven.val + 1) := by
          dsimp only [tB]; exact Nat.mod_eq_of_lt (by omega)
        rw [this, show C.jOdd.val + m - (C.jOdd.val + m - (C.iEven.val + 1)) =
            C.iEven.val + 1 by omega]
    have htB_even : tB % 2 = 0 := by
      dsimp only [tB]; rw [hmod2]; have := C.hi_even; have := C.hj_odd; have := C.iEven.isLt; omega
    have hvi1 : π (C.v ⟨(C.iEven.val + 1) % m, Nat.mod_lt _ hm⟩) = true := by
      simp only [htB_even, ↓reduceIte] at hbwd_res
      rw [show (⟨(C.jOdd.val + m - tB) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨(C.iEven.val + 1) % m, Nat.mod_lt _ hm⟩ from Fin.ext hidxB] at hbwd_res
      exact hbwd_res
    -- Both `v iEven` and `v (iEven + 1)` are Blue in `e iEven`, contradicting `Γ (e iEven)`.
    have hcardI : (C.e C.iEven).card = 3 := H.edge_card _ (C.he_mem C.iEven)
    obtain ⟨hi1, hi2⟩ := C.he_inc C.iEven
    have hne1 : C.iEven.val % 2 ≠ 1 := by have := C.hi_even; omega
    have hmajI : BitString.strictMajorityOn (C.e C.iEven) π = false := by
      rw [hπ _ (C.he_mem C.iEven), hΓ C.iEven, decide_eq_false hne1]
    have := strictMajorityOn_three_of_pair hcardI hi1 hi2 (hv_step_ne C.iEven) hvi hvi1
    simp [hmajI] at this
  · -- Case `π w = true`: symmetric argument from `e iEven` (Red) to `e jOdd` (Blue).
    have hcardI : (C.e C.iEven).card = 3 := H.edge_card _ (C.he_mem C.iEven)
    have hne1 : C.iEven.val % 2 ≠ 1 := by have := C.hi_even; omega
    have hmajI : BitString.strictMajorityOn (C.e C.iEven) π = false := by
      rw [hπ _ (C.he_mem C.iEven), hΓ C.iEven, decide_eq_false hne1]
    obtain ⟨hi1, hi2⟩ := C.he_inc C.iEven
    have hvi : π (C.v C.iEven) = false :=
      strictMajorityOn_three_forcing hcardI C.hw_mem_even hi1 C.hw_ne_even_left hw hmajI
    have hvi1 : π (C.v ⟨(C.iEven.val + 1) % m, Nat.mod_lt _ hm⟩) = false :=
      strictMajorityOn_three_forcing hcardI C.hw_mem_even hi2 C.hw_ne_even_right hw hmajI
    -- Forward from `a = iEven + 1` (odd) reaches `jOdd` (odd) with `π (v jOdd) = false`.
    have hfwd_res := hfwd (C.iEven.val + 1) false
      (fun t => by
        rw [hΓ, hmod2]
        have := C.hi_even
        by_cases hp : t % 2 = 0 <;> simp [hp] <;> omega)
      hvi1 ((C.jOdd.val + m - (C.iEven.val + 1)) % m)
    have hidxF : ((C.iEven.val + 1) + (C.jOdd.val + m - (C.iEven.val + 1)) % m) % m =
        C.jOdd.val := by
      rw [Nat.add_mod_mod]
      have hlt : C.jOdd.val < m := C.jOdd.isLt
      have hlti : C.iEven.val + 1 ≤ m := C.iEven.isLt
      rw [show C.iEven.val + 1 + (C.jOdd.val + m - (C.iEven.val + 1)) = C.jOdd.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have htF_even : ((C.jOdd.val + m - (C.iEven.val + 1)) % m) % 2 = 0 := by
      rw [hmod2]; have := C.hi_even; have := C.hj_odd; have := C.iEven.isLt; omega
    have hvj : π (C.v C.jOdd) = false := by
      simp only [htF_even, ↓reduceIte] at hfwd_res
      rw [show (⟨((C.iEven.val + 1) + (C.jOdd.val + m - (C.iEven.val + 1)) % m) % m,
          Nat.mod_lt _ hm⟩ : Fin m) = C.jOdd from Fin.ext hidxF] at hfwd_res
      exact hfwd_res
    -- Backward from `a = iEven` (even) reaches `jOdd + 1` (even) with `π (v (jOdd + 1)) = false`.
    let tB := (C.iEven.val + m - (C.jOdd.val + 1)) % m
    have hvi_mod : π (C.v ⟨C.iEven.val % m, Nat.mod_lt _ hm⟩) = false := by
      rw [show (⟨C.iEven.val % m, Nat.mod_lt _ hm⟩ : Fin m) = C.iEven from
        Fin.ext (Nat.mod_eq_of_lt C.iEven.isLt)]
      exact hvi
    have hbwd_res := hbwd C.iEven.val false
      (fun t => by
        rw [hΓ, hmod2]
        have := C.hi_even
        have htm : t % m < m := Nat.mod_lt _ hm
        have ht2 : (t % m) % 2 = t % 2 := hmod2 t
        by_cases hp : t % 2 = 0 <;> simp [hp] <;> omega)
      hvi_mod tB (Nat.mod_lt _ hm).le
    have hidxB : (C.iEven.val + m - tB) % m = (C.jOdd.val + 1) % m := by
      have h2 : C.jOdd.val + 1 ≤ m := C.jOdd.isLt
      by_cases hle : C.jOdd.val + 1 ≤ C.iEven.val
      · have : tB = C.iEven.val - (C.jOdd.val + 1) := by
          dsimp only [tB]
          rw [show C.iEven.val + m - (C.jOdd.val + 1) =
              (C.iEven.val - (C.jOdd.val + 1)) + m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by have := C.iEven.isLt; omega)
        rw [this, show C.iEven.val + m - (C.iEven.val - (C.jOdd.val + 1)) =
            (C.jOdd.val + 1) + m by omega, Nat.add_mod_right]
      · have : tB = C.iEven.val + m - (C.jOdd.val + 1) := by
          dsimp only [tB]; exact Nat.mod_eq_of_lt (by omega)
        rw [this, show C.iEven.val + m - (C.iEven.val + m - (C.jOdd.val + 1)) =
            C.jOdd.val + 1 by omega]
    have htB_even : tB % 2 = 0 := by
      dsimp only [tB]; rw [hmod2]; have := C.hi_even; have := C.hj_odd; have := C.jOdd.isLt; omega
    have hvj1 : π (C.v ⟨(C.jOdd.val + 1) % m, Nat.mod_lt _ hm⟩) = false := by
      simp only [htB_even, ↓reduceIte] at hbwd_res
      rw [show (⟨(C.iEven.val + m - tB) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨(C.jOdd.val + 1) % m, Nat.mod_lt _ hm⟩ from Fin.ext hidxB] at hbwd_res
      exact hbwd_res
    -- Both `v jOdd` and `v (jOdd + 1)` are Red in `e jOdd`, contradicting `Γ (e jOdd) = true`.
    have hcardJ : (C.e C.jOdd).card = 3 := H.edge_card _ (C.he_mem C.jOdd)
    obtain ⟨hj1, hj2⟩ := C.he_inc C.jOdd
    have hmajJ : BitString.strictMajorityOn (C.e C.jOdd) π = true := by
      rw [hπ _ (C.he_mem C.jOdd), hΓ C.jOdd, C.hj_odd]; rfl
    have := strictMajorityOn_three_of_pair hcardJ hj1 hj2 (hv_step_ne C.jOdd) hvj hvj1
    simp [hmajJ] at this

/-! ### 9. Public Disproof of `Corollary \ref{cor:loose-chi-cycle-not-maj-colorable}` -/

/-- Explicit `14`-vertex `8`-edge connected linear `3`-uniform hypergraph containing a loose
`χ`-cycle (where the left even Berge walk repeats edges around a triangle) for which **every**
edge coloring is a valid `Maj`-coloring. -/
def looseChiCounterexample : UniformHypergraph 3 (Fin 14) where
  edges :=
    { ({0, 1, 2} : Finset (Fin 14)), {0, 3, 4}, {1, 3, 5}, {5, 6, 7},
      {6, 8, 9}, {7, 8, 10}, {2, 11, 12}, {4, 11, 13} }
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `looseChiCounterexample` is linear. -/
theorem isLinear_looseChiCounterexample : looseChiCounterexample.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  simp only [looseChiCounterexample, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- `looseChiCounterexample` has `8` edges. -/
theorem card_edges_looseChiCounterexample : #looseChiCounterexample.edges = 8 := by
  decide

/-- `looseChiCounterexample` contains a `LooseChiCycle` (formed by `f = {0,1,2}`, `f' = {0,3,4}`,
left even Berge walk `1 - {1,3,5} - 5 - {5,6,7} - 6 - {6,8,9} - 8 - {7,8,10} - 7 - {5,6,7} - 5 -
{1,3,5} - 3` of length `6`, and disjoint right simple even Berge path `2 - {2,11,12} - 11 -
{4,11,13} - 4` of length `2`). -/
theorem looseChiCounterexample_has_looseChiCycle :
    Nonempty (LooseChiCycle looseChiCounterexample) := by
  refine ⟨{
    f := {0, 1, 2}
    f' := {0, 3, 4}
    hf_mem := by decide
    hf'_mem := by decide
    hf_ne := by decide
    w := 0
    a₁ := 1
    a₂ := 2
    b₁ := 3
    b₂ := 4
    hf_eq := rfl
    hf'_eq := rfl
    ha_ne := by decide
    hb_ne := by decide
    hwa₁ := by decide
    hwa₂ := by decide
    hwb₁ := by decide
    hwb₂ := by decide
    ℓ₁ := 3
    hℓ₁ := by omega
    u := ![1, 5, 6, 8, 7, 5, 3]
    p := ![{1, 3, 5}, {5, 6, 7}, {6, 8, 9}, {7, 8, 10}, {5, 6, 7}, {1, 3, 5}]
    hu_start := rfl
    hu_end := rfl
    hp_mem := fun r => by fin_cases r <;> decide
    hp_ne_f := fun r => by fin_cases r <;> decide
    hp_ne_f' := fun r => by fin_cases r <;> decide
    hp_inc := fun r => by fin_cases r <;> decide
    ℓ₂ := 1
    hℓ₂ := by omega
    v := ![2, 11, 4]
    q := ![{2, 11, 12}, {4, 11, 13}]
    hv_start := rfl
    hv_end := rfl
    hq_mem := fun s => by fin_cases s <;> decide
    hq_ne_f := fun s => by fin_cases s <;> decide
    hq_ne_f' := fun s => by fin_cases s <;> decide
    hq_inc := fun s => by fin_cases s <;> decide
  }⟩

/-- Explicit vertex coloring witnessing that every `8`-bit edge-coloring of
`looseChiCounterexample` is a `Maj`-coloring. -/
private def looseChiVertexWitness (g0 g1 g2 g3 g4 g5 g6 g7 : Bool) : Fin 14 → Bool :=
  -- Assign vertices `0, 1, 2, 3, 4, 11, 12, 13` to realize `g0, g1, g6, g7`,
  -- and vertices `5, 6, 7, 8, 9, 10` to realize `g2, g3, g4, g5`.
  -- Notice: if `g0 = g1`, we can set `v0 = g0, v1 = g2, v3 = g2, v5 = g2, v2 = g0, v4 = g0`
  -- Wait: use a direct exact realization of `(g0, g1, g2, g6, g7)` on `{0,1,2,3,4,5,11,12,13}`
  -- and `(g3, g4, g5)` on `{5,6,7,8,9,10}`!
  -- Crucial observation: `{5,6,7}, {6,8,9}, {7,8,10}` can achieve ANY `(g3, g4, g5)` regardless of
  -- `v5`! Indeed, set `v6 = g3, v7 = g3` (forces `{5,6,7} = g3` for ANY `v5`!), `v9 = g4`,
  -- `v10 = g5`, and set `v8 = if g3 == g4 then g5 else g4`:
  -- * if `g3 = g4`: `{6,8,9}` already has `v6 = v9 = g4`, and `{7,8,10}` has `v8 = v10 = g5`!
  -- * if `g3 ≠ g4`: `{6,8,9}` has `v8 = v9 = g4`, and if `g4 = g5` then `{7,8,10}` has
  --   `v8 = v10 = g5`, while if `g4 ≠ g5` then `g3 = g5` so `{7,8,10}` has `v7 = v10 = g5`!
  -- And similarly `{0,1,2}, {0,3,4}, {1,3,5}, {2,11,12}, {4,11,13}` realize ANY `(g0,g1,g2,g6,g7)`
  -- by choosing `v5 = g2`, `v12 = g6`, `v13 = g7`, and:
  -- * `v1 = g0, v3 = g1`: if `g0 = g1 = !g2`, flip `v1 = g2` and fix `{0,1,2}` via `v0 = v2 = g0`!
  let v6 := g3
  let v7 := g3
  let v9 := g4
  let v10 := g5
  let v8 := if g3 == g4 then g5 else g4
  let v12 := g6
  let v13 := g7
  -- Now realize `{0,1,2}=g0, {0,3,4}=g1, {1,3,5}=g2, {2,11,12}=g6, {4,11,13}=g7`:
  -- Set `v0 = g0, v1 = g2, v3 = g2, v5 = g2` -> `{1,3,5}=g2` always!
  -- If `g0 = g2`: `{0,1,2}=g0` always (so `v2` is free: set `v2 = g6`, `v11 = g7`, `v4 = g1`!).
  --   Wait: if `g0 = g2`, does `{0,3,4}` get `g1`? `v0 = g0`, `v3 = g2 = g0`, so if `g0 ≠ g1` we
  --   need `v0 = g1` or `v3 = g1`!
  -- Simpler: check `(g0 == g1)`!
  -- Case A (`g0 = g1`): set `v0 = g0, v2 = g0, v4 = g0, v11 = g6`... wait if `g6 ≠ g7`, set
  --   `v1 = g0, v3 = g1` when `g0 = g2` (so `{1,3,5}=g2` since `v1=v3=v5=g2`, `{0,1,2}=g0` via
  --   `v0=v1`, `{0,3,4}=g1` via `v0=v3`, `v2=g6, v4=g7`!).
  --   When `g0 = g1 ≠ g2`: set `v0 = g0, v1 = g2, v3 = g2, v5 = g2` (`{1,3,5}=g2`),
  --   `v2 = g0` (`{0,1,2}=g0`), `v4 = g0` (`{0,3,4}=g0`), wait then `{2,11,12}` needs `v11 = g6`
  --   and `{4,11,13}` needs `v11 = g7` -> only fails if `g6 ≠ g7`!
  --   When `g0 = g1 ≠ g2` AND `g6 ≠ g7`: ONE of `g6, g7` equals `g0`!
  --     If `g6 = g0`: `v2 = g0 = g6` so `{2,11,12}` ALREADY has `v2 = v12 = g6`, set `v11 = g7`!
  --     If `g7 = g0`: `v4 = g0 = g7` so `{4,11,13}` ALREADY has `v4 = v13 = g7`, set `v11 = g6`!
  -- Case B (`g0 ≠ g1`): set `v1 = g0, v3 = g1, v5 = g2` (since `v1 ≠ v3`, `{1,3,5} = v5 = g2`!!).
  --   Now `{0,1,2}` needs `v0=g0 ∨ v2=g0`, `{0,3,4}` needs `v0=g1 ∨ v4=g1`, `{2,11,12}` needs
  --   `v2=g6 ∨ v11=g6`, `{4,11,13}` needs `v4=g7 ∨ v11=g7`!
  --   Set `v0 = g0` (satisfies `{0,1,2}`!), `v4 = g1` (satisfies `{0,3,4}`!), `v2 = g6`
  --   (satisfies `{2,11,12}`!), `v11 = g7` (satisfies `{4,11,13}`!)!!
  let v0 : Bool := g0
  let v1 : Bool := if g0 == g1 then g2 else g0
  let v3 : Bool := if g0 == g1 then g2 else g1
  let v5 : Bool := g2
  let v2 : Bool := if g0 == g1 then g0 else g6
  let v4 : Bool := if g0 == g1 then g0 else g1
  let v11 : Bool :=
    if g0 == g1 then
      if g6 == g0 then g7 else g6
    else g7
  ![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]

private theorem looseChiVertexWitness_correct (g0 g1 g2 g3 g4 g5 g6 g7 : Bool) :
    BitString.strictMajorityOn ({0, 1, 2} : Finset (Fin 14))
        (looseChiVertexWitness g0 g1 g2 g3 g4 g5 g6 g7) = g0 ∧
    BitString.strictMajorityOn ({0, 3, 4} : Finset (Fin 14))
        (looseChiVertexWitness g0 g1 g2 g3 g4 g5 g6 g7) = g1 ∧
    BitString.strictMajorityOn ({1, 3, 5} : Finset (Fin 14))
        (looseChiVertexWitness g0 g1 g2 g3 g4 g5 g6 g7) = g2 ∧
    BitString.strictMajorityOn ({5, 6, 7} : Finset (Fin 14))
        (looseChiVertexWitness g0 g1 g2 g3 g4 g5 g6 g7) = g3 ∧
    BitString.strictMajorityOn ({6, 8, 9} : Finset (Fin 14))
        (looseChiVertexWitness g0 g1 g2 g3 g4 g5 g6 g7) = g4 ∧
    BitString.strictMajorityOn ({7, 8, 10} : Finset (Fin 14))
        (looseChiVertexWitness g0 g1 g2 g3 g4 g5 g6 g7) = g5 ∧
    BitString.strictMajorityOn ({2, 11, 12} : Finset (Fin 14))
        (looseChiVertexWitness g0 g1 g2 g3 g4 g5 g6 g7) = g6 ∧
    BitString.strictMajorityOn ({4, 11, 13} : Finset (Fin 14))
        (looseChiVertexWitness g0 g1 g2 g3 g4 g5 g6 g7) = g7 := by
  cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;>
    cases g4 <;> cases g5 <;> cases g6 <;> cases g7 <;> decide

/-- Every edge `2`-coloring of `looseChiCounterexample` is a valid `Maj`-coloring. -/
theorem looseChiCounterexample_all_maj_colorable :
    ∀ Γ : Finset (Fin 14) → Bool, IsMajColoring looseChiCounterexample Γ := by
  intro Γ
  let g0 := Γ {0, 1, 2}
  let g1 := Γ {0, 3, 4}
  let g2 := Γ {1, 3, 5}
  let g3 := Γ {5, 6, 7}
  let g4 := Γ {6, 8, 9}
  let g5 := Γ {7, 8, 10}
  let g6 := Γ {2, 11, 12}
  let g7 := Γ {4, 11, 13}
  have h := looseChiVertexWitness_correct g0 g1 g2 g3 g4 g5 g6 g7
  refine ⟨looseChiVertexWitness g0 g1 g2 g3 g4 g5 g6 g7, fun e he => ?_⟩
  simp only [looseChiCounterexample, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

/-- **Public Disproof of `Corollary \ref{cor:loose-chi-cycle-not-maj-colorable}`**:
The literal claim of Corollary 5.2 (that every connected linear `3`-uniform hypergraph containing
a loose `χ`-cycle admits a non-`Maj`-coloring) is false, witnessed by `looseChiCounterexample` on
`Fin 14` (`8` edges, all `2^8` edge colorings are valid `Maj`-colorings). -/
theorem disproof_cor_loose_chi_cycle_not_maj_colorable :
    ¬ ∀ (H : UniformHypergraph 3 (Fin 14)),
        H.IsLinear → Nonempty (LooseChiCycle H) →
        ∃ Γ : Finset (Fin 14) → Bool, ¬ IsMajColoring H Γ := by
  intro hall
  obtain ⟨Γ, hΓ⟩ := hall looseChiCounterexample isLinear_looseChiCounterexample
    looseChiCounterexample_has_looseChiCycle
  exact hΓ (looseChiCounterexample_all_maj_colorable Γ)

/-! ### 10. Appendix `(9, 5)` Counterexample Hypergraph (`Appendix \ref{appsec:95-graphs}`) -/

private def appendixNineFiveWitness (g0 g1 g2 g3 g4 : Bool) : Fin 9 → Bool :=
  -- Edges: e0 = {1, 7, 2}, e1 = {1, 5, 3}, e2 = {4, 6, 3}, e3 = {2, 8, 4}, e4 = {4, 0, 1}.
  -- Private leaves: 7 in e0, 5 in e1, 6 in e2, 8 in e3, 0 in e4!
  -- Set v7 = g0, v5 = g1, v6 = g2, v8 = g3, v0 = g4,
  -- and choose v1, v2, v3, v4 so each edge has at least one of its non-leaf vertices matching g_i:
  -- e4 = {4, 0, 1}: needs v1=g4 ∨ v4=g4.
  -- e0 = {1, 7, 2}: needs v1=g0 ∨ v2=g0.
  -- e1 = {1, 5, 3}: needs v1=g1 ∨ v3=g1.
  -- e2 = {4, 6, 3}: needs v4=g2 ∨ v3=g2.
  -- e3 = {2, 8, 4}: needs v2=g3 ∨ v4=g3.
  -- Set v1 = g4 (satisfies e4!), v2 = if g0 == g4 then g3 else g0 (satisfies e0!),
  -- v3 = if g1 == g4 then g2 else g1 (satisfies e1!),
  -- v4 = if v2 == g3 then g2 else g3 (wait: if v2 ≠ g3 and v3 ≠ g2, need v4=g3 and v4=g2,
  -- so if g2 ≠ g3 we just pick v4 = g4 instead and let v1 handle e0/e1!).
  let v1 := if (g0 != g4) && (g1 != g4) && (g0 != g3) && (g1 != g2) && (g2 != g3) then g0 else g4
  let v4 := if (g0 != g4) && (g1 != g4) && (g0 != g3) && (g1 != g2) && (g2 != g3) then g4 else
    if (g0 == g4 || g0 == g3) then g2 else g3
  let v2 := if v1 == g0 then g3 else g0
  let v3 := if v1 == g1 then g2 else g1
  ![g4, v1, v2, v3, v4, g1, g2, g0, g3]

private theorem appendixNineFiveWitness_correct (g0 g1 g2 g3 g4 : Bool) :
    BitString.strictMajorityOn ({1, 7, 2} : Finset (Fin 9))
        (appendixNineFiveWitness g0 g1 g2 g3 g4) = g0 ∧
    BitString.strictMajorityOn ({1, 5, 3} : Finset (Fin 9))
        (appendixNineFiveWitness g0 g1 g2 g3 g4) = g1 ∧
    BitString.strictMajorityOn ({4, 6, 3} : Finset (Fin 9))
        (appendixNineFiveWitness g0 g1 g2 g3 g4) = g2 ∧
    BitString.strictMajorityOn ({2, 8, 4} : Finset (Fin 9))
        (appendixNineFiveWitness g0 g1 g2 g3 g4) = g3 ∧
    BitString.strictMajorityOn ({4, 0, 1} : Finset (Fin 9))
        (appendixNineFiveWitness g0 g1 g2 g3 g4) = g4 := by
  cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> cases g4 <;> decide

/-- **Appendix `appsec:95-graphs`**: Every edge `2`-coloring of the `(9, 5)` linear `3`-uniform
hypergraph `appendixNineFiveHypergraph` is a valid `Maj`-coloring. -/
theorem appendixNineFive_all_maj_colorable :
    ∀ Γ : Finset (Fin 9) → Bool, IsMajColoring appendixNineFiveHypergraph Γ := by
  intro Γ
  let g0 := Γ {1, 7, 2}
  let g1 := Γ {1, 5, 3}
  let g2 := Γ {4, 6, 3}
  let g3 := Γ {2, 8, 4}
  let g4 := Γ {4, 0, 1}
  have h := appendixNineFiveWitness_correct g0 g1 g2 g3 g4
  refine ⟨appendixNineFiveWitness g0 g1 g2 g3 g4, fun e he => ?_⟩
  rw [edges_appendixNineFiveHypergraph] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

end Papers.arxiv_2503_17114
