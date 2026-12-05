module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Dobrynin, Aleksey N. Glebov, and
   H. Golmohammadi, "On restrained coalitions in graphs: bounds and exact values",
   arXiv:2512.11440 (v1), https://arxiv.org/abs/2512.11440v1. Original paper copyright (c) 2025
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_11440/README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Upper Bounds on the Restrained Coalition Number (`arXiv:2512.11440v1`, Section 2)

Lean 4 formalization of the first part of Section 2 of Andrey A. Dobrynin, Aleksey N. Glebov, and
H. Golmohammadi, *On restrained coalitions in graphs: bounds and exact values*
(`arXiv:2512.11440v1`), establishing $RC(G) \le C(G)$ for finite graphs of order $n \ge 2$ and the
structural characterization of restrained coalition graphs of RD-partitions containing dominating
non-RD parts. (The unbounded gap $C(G) - RC(G) = k$ and the restrained domination bound
$RC(G) \le n - \gamma_r(G) + 2$ are formalized in `Papers.arxiv_2512_11440.DominationBounds`.)

## Main declarations

- **Dominating non-RD parts and RD-coalition graphs**:
  `Papers.arxiv_2512_11440.card_dominating_not_isRD_le_two`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_top_fin_two_of_card_eq_two`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_card_eq_one`,
  `Papers.arxiv_2512_11440.exists_isRDPartition_card_dominating_not_isRD_eq_two`.
- **Upper bound by the coalition number**:
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_le_coalitionNumber`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_le_coalitionNumber_of_connected`.

## Source correspondence

Corresponds to Section 2 (`\label{T1}` and Remark; `\label{PropCRC}` and `\label{gamma}` are
formalized in `Papers.arxiv_2512_11440.DominationBounds`) of
`Restrained_coalition.tex`:
- `\label{T1}` (lines 122–203):
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_le_coalitionNumber`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_le_coalitionNumber_of_connected`.
- Remark (lines 205–218):
  `Papers.arxiv_2512_11440.card_dominating_not_isRD_le_two`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_top_fin_two_of_card_eq_two`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_card_eq_one`,
  `Papers.arxiv_2512_11440.exists_isRDPartition_card_dominating_not_isRD_eq_two`.
  (The witness `exists_isRDPartition_card_dominating_not_isRD_eq_one` using `figThreeGraph 2` is in
  `Papers.arxiv_2512_11440.DominationBounds`.)
- `\label{PropCRC}` (lines 262–297) and `\label{gamma}` (lines 309–328): formalized in
  `Papers.arxiv_2512_11440.DominationBounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_11440

open SimpleGraph

/-! ### 1. Dominating Non-RD Parts and the General Upper Bound $RC(G) \le C(G)$ -/

section TheoremOne

variable {V : Type*}

private lemma isDom_not_isRD_iff (G : SimpleGraph V) (S : Set V) :
    (G.IsDominatingSet S ∧ ¬ G.IsRestrainedDominatingSet S) ↔
      G.IsDominatingSet S ∧ ∃ v : V, v ∉ S ∧ G.neighborSet v ⊆ S := by
  rw [isRestrainedDominatingSet_iff, not_and]
  refine and_congr_right fun hdom ↦ ?_
  have h1 : ¬ (∀ v, v ∉ S → ∃ u, u ∉ S ∧ G.Adj v u) ↔
      ∃ v, v ∉ S ∧ G.neighborSet v ⊆ S := by
    push Not
    exact exists_congr fun v ↦ and_congr_right fun _ ↦
      ⟨fun hu u hadj ↦ by_contra fun huS ↦ hu u huS hadj, fun hs u huS hadj ↦ huS (hs hadj)⟩
  exact ⟨fun h ↦ h1.mp (h hdom), fun h _ ↦ h1.mpr h⟩

private lemma not_isRD_union_of_nb_sub {G : SimpleGraph V} {v : V} {A B : Set V}
    (hvA : v ∉ A) (hvB : v ∉ B) (hvsub : G.neighborSet v ⊆ A) :
    ¬ G.IsRestrainedDominatingSet (A ∪ B) := fun hrd ↦
  let ⟨_, hw, hadj⟩ := hrd.2 v fun h ↦ h.elim hvA hvB
  hw (Set.mem_union_left _ (hvsub hadj))

private lemma not_isDom_union_of_disj_nb_sub {G : SimpleGraph V} {v : V} {V₁ A B : Set V}
    (hvA : v ∉ A) (hvB : v ∉ B) (hA : Disjoint V₁ A) (hB : Disjoint V₁ B)
    (hvsub : G.neighborSet v ⊆ V₁) : ¬ G.IsDominatingSet (A ∪ B) := fun hdom ↦ by
  obtain ⟨_, hw, hadj⟩ := hdom v fun h ↦ h.elim hvA hvB
  exact hw.elim (Set.disjoint_left.mp hA (hvsub hadj)) (Set.disjoint_left.mp hB (hvsub hadj))

private lemma parts_eq_pair_of_two_dom_not_isRD [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsRDPartition π)
    {V₁ V₂ : Finset V} (hV₁ : V₁ ∈ π.parts) (hV₂ : V₂ ∈ π.parts) (hne : V₁ ≠ V₂)
    (hd₁ : G.IsDominatingSet (V₁ : Set V)) (hnr₁ : ¬ G.IsRestrainedDominatingSet (V₁ : Set V))
    (hd₂ : G.IsDominatingSet (V₂ : Set V)) (hnr₂ : ¬ G.IsRestrainedDominatingSet (V₂ : Set V)) :
    π.parts = {V₁, V₂} ∧ G.IsRDCoalition (V₁ : Set V) (V₂ : Set V) := by
  obtain ⟨_, v, hv₁, hvsub⟩ := (isDom_not_isRD_iff G (V₁ : Set V)).mp ⟨hd₁, hnr₁⟩
  obtain ⟨_, u, hu₂, husub⟩ := (isDom_not_isRD_iff G (V₂ : Set V)).mp ⟨hd₂, hnr₂⟩
  have hu₁ : u ∈ (V₁ : Set V) := by_contra fun hu ↦
    let ⟨_, hw₁, hadj⟩ := hd₁ u hu
    Finset.disjoint_left.mp (π.disjoint hV₁ hV₂ hne) hw₁ (husub hadj)
  have hv₂ : v ∈ (V₂ : Set V) := by_contra fun hv ↦
    let ⟨_, hw₂, hadj⟩ := hd₂ v hv
    Finset.disjoint_left.mp (π.disjoint hV₁ hV₂ hne) (hvsub hadj) hw₂
  have hparts : π.parts = {V₁, V₂} := by
    refine Finset.Subset.antisymm (fun X hX ↦ by_contra fun hnot ↦ ?_) (fun X hX ↦ ?_)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hnX : ¬ G.IsDominatingSet (X : Set V) := fun hdomX ↦ by
        obtain ⟨_, hwX, hadj⟩ :=
          hdomX u (Finset.disjoint_left.mp (π.disjoint hV₁ hX (Ne.symm hnot.1)) hu₁)
        exact Finset.disjoint_left.mp (π.disjoint hV₂ hX (Ne.symm hnot.2)) (husub hadj) hwX
      obtain ⟨Y, hY, hcoal⟩ := (isRDPartition_iff G π).mp hπ |>.1 X hX fun h ↦ hnX h.isDominatingSet
      have hXY := hcoal.isRestrainedDominatingSet_union
      by_cases hY1 : Y = V₁
      · rw [hY1, Set.union_comm] at hXY
        exact not_isRD_union_of_nb_sub hv₁
          (Finset.disjoint_left.mp (π.disjoint hV₂ hX (Ne.symm hnot.2)) hv₂) hvsub hXY
      · by_cases hY2 : Y = V₂
        · rw [hY2, Set.union_comm] at hXY
          exact not_isRD_union_of_nb_sub hu₂
            (Finset.disjoint_left.mp (π.disjoint hV₁ hX (Ne.symm hnot.1)) hu₁) husub hXY
        · exact not_isDom_union_of_disj_nb_sub
            (Finset.disjoint_left.mp (π.disjoint hV₁ hX (Ne.symm hnot.1)) hu₁)
            (Finset.disjoint_left.mp (π.disjoint hV₁ hY (Ne.symm hY1)) hu₁)
            (Finset.disjoint_coe.mpr (π.disjoint hV₂ hX (Ne.symm hnot.2)))
            (Finset.disjoint_coe.mpr (π.disjoint hV₂ hY (Ne.symm hY2))) husub hXY.isDominatingSet
    · rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hV₁
      · rw [Finset.mem_singleton.mp hX']; exact hV₂
  refine ⟨hparts, ?_⟩
  obtain ⟨B, hB, hcoal⟩ := (isRDPartition_iff G π).mp hπ |>.1 V₁ hV₁ hnr₁
  rw [hparts, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl
  · exact absurd rfl hcoal.ne
  · exact hcoal

private lemma unique_dom_not_isRD_structure [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsRDPartition π)
    {V₁ : Finset V} (hV₁ : V₁ ∈ π.parts)
    (hd₁ : G.IsDominatingSet (V₁ : Set V)) (hnr₁ : ¬ G.IsRestrainedDominatingSet (V₁ : Set V))
    (huniq : ∀ A ∈ π.parts,
      G.IsDominatingSet (A : Set V) → ¬ G.IsRestrainedDominatingSet (A : Set V) → A = V₁) :
    ∃ V₂ ∈ π.parts, V₂ ≠ V₁ ∧
      (∀ A ∈ π.parts, A ≠ V₁ → ¬ G.IsDominatingSet (A : Set V)) ∧
      (∀ A ∈ π.parts, ∀ B ∈ π.parts,
        G.IsRDCoalition (A : Set V) (B : Set V) ↔ A ≠ B ∧ (A = V₂ ∨ B = V₂)) := by
  obtain ⟨_, v, hv₁, hvsub⟩ := (isDom_not_isRD_iff G (V₁ : Set V)).mp ⟨hd₁, hnr₁⟩
  let V₂ : Finset V := π.part v
  have hV₂ : V₂ ∈ π.parts := π.part_mem.mpr (Finset.mem_univ v)
  have hv₂ : v ∈ V₂ := π.mem_part (Finset.mem_univ v)
  have hne : V₂ ≠ V₁ := fun heq ↦ hv₁ (by simpa [heq] using hv₂)
  have hno_other : ∀ C D : Finset V, C ∈ π.parts → D ∈ π.parts → C ≠ V₂ → D ≠ V₂ →
      ¬ G.IsRDCoalition (C : Set V) (D : Set V) := fun C D hC hD hCV₂ hDV₂ hcoal ↦ by
    have hCD := hcoal.isRestrainedDominatingSet_union
    have hvC := Finset.disjoint_left.mp (π.disjoint hV₂ hC hCV₂.symm) hv₂
    have hvD := Finset.disjoint_left.mp (π.disjoint hV₂ hD hDV₂.symm) hv₂
    by_cases hCV₁ : C = V₁
    · rw [hCV₁] at hCD; exact not_isRD_union_of_nb_sub hv₁ hvD hvsub hCD
    · by_cases hDV₁ : D = V₁
      · rw [hDV₁, Set.union_comm] at hCD; exact not_isRD_union_of_nb_sub hv₁ hvC hvsub hCD
      · exact not_isDom_union_of_disj_nb_sub hvC hvD
          (Finset.disjoint_coe.mpr (π.disjoint hV₁ hC (Ne.symm hCV₁)))
          (Finset.disjoint_coe.mpr (π.disjoint hV₁ hD (Ne.symm hDV₁))) hvsub hCD.isDominatingSet
  have hV₁V₂_coal : G.IsRDCoalition (V₁ : Set V) (V₂ : Set V) := by
    obtain ⟨B, hB, hcoal⟩ := (isRDPartition_iff G π).mp hπ |>.1 V₁ hV₁ hnr₁
    by_cases hBV₂ : B = V₂
    · exact hBV₂ ▸ hcoal
    · exact absurd hcoal (hno_other V₁ B hV₁ hB hne.symm hBV₂)
  have hn_rd₂ := hV₁V₂_coal.not_isRestrainedDominatingSet_right
  have hn_dom : ∀ A ∈ π.parts, A ≠ V₁ → ¬ G.IsDominatingSet (A : Set V) := fun A hA hAV₁ hdom ↦ by
    by_cases hAV₂ : A = V₂
    · exact hn_rd₂ (by_contra fun hnr ↦ hne (hAV₂ ▸ huniq A hA hdom (hAV₂ ▸ hnr)))
    · obtain ⟨_, hwA, hadj⟩ :=
        hdom v (Finset.disjoint_left.mp (π.disjoint hV₂ hA (Ne.symm hAV₂)) hv₂)
      exact Finset.disjoint_left.mp (π.disjoint hV₁ hA hAV₁.symm) (hvsub hadj) hwA
  refine ⟨V₂, hV₂, hne, hn_dom, fun A hA B hB ↦ ⟨fun hcoal ↦ ?_, fun ⟨hAB, hAorB⟩ ↦ ?_⟩⟩
  · refine ⟨fun h ↦ hcoal.ne (by simp [h]), by_contra fun hnone ↦ ?_⟩
    push Not at hnone; exact hno_other A B hA hB hnone.1 hnone.2 hcoal
  · suffices ∀ C ∈ π.parts, C ≠ V₂ → G.IsRDCoalition (V₂ : Set V) (C : Set V) by
      rcases hAorB with rfl | rfl
      · exact this B hB hAB.symm
      · exact (this A hA hAB).symm
    intro C hC hCV₂
    by_cases hCV₁ : C = V₁
    · exact hCV₁ ▸ hV₁V₂_coal.symm
    · obtain ⟨D, hD, hcoalCD⟩ :=
        (isRDPartition_iff G π).mp hπ |>.1 C hC fun hrd ↦ hn_dom C hC hCV₁ hrd.isDominatingSet
      by_cases hDV₂ : D = V₂
      · exact hDV₂ ▸ hcoalCD.symm
      · exact absurd hcoalCD (hno_other C D hC hD hCV₂ hDV₂)

/-- Any RD-partition of a finite graph contains at most two dominating sets that are not
restrained dominating sets. -/
theorem card_dominating_not_isRD_le_two [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsRDPartition π) :
    (π.parts.filter fun A : Finset V ↦
      G.IsDominatingSet (A : Set V) ∧ ¬ G.IsRestrainedDominatingSet (A : Set V)).card ≤ 2 := by
  let 𝒟 := π.parts.filter fun A : Finset V ↦
    G.IsDominatingSet (A : Set V) ∧ ¬ G.IsRestrainedDominatingSet (A : Set V)
  change 𝒟.card ≤ 2; by_contra hlt
  obtain ⟨V₁, hV₁𝒟, V₂, hV₂𝒟, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < 𝒟.card)
  obtain ⟨hV₁, hd₁, hnr₁⟩ := Finset.mem_filter.mp hV₁𝒟
  obtain ⟨hV₂, hd₂, hnr₂⟩ := Finset.mem_filter.mp hV₂𝒟
  obtain ⟨hparts, _⟩ := parts_eq_pair_of_two_dom_not_isRD hπ hV₁ hV₂ hne hd₁ hnr₁ hd₂ hnr₂
  have hsub : 𝒟 ⊆ ({V₁, V₂} : Finset (Finset V)) := by rw [← hparts]; exact Finset.filter_subset _ _
  have hle := (Finset.card_le_card hsub).trans (Finset.card_pair hne).le; omega

/-- If an RD-partition contains two dominating sets that are not restrained dominating sets, then
its restrained coalition graph is isomorphic to `K_2`. -/
theorem restrainedCoalitionGraph_iso_top_fin_two_of_card_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsRDPartition π)
    (hcard : (π.parts.filter fun A : Finset V ↦
      G.IsDominatingSet (A : Set V) ∧ ¬ G.IsRestrainedDominatingSet (A : Set V)).card = 2) :
    Nonempty (G.restrainedCoalitionGraph π ≃g (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨V₁, V₂, hne, h𝒟⟩ := Finset.card_eq_two.mp hcard
  have hV₁𝒟 : V₁ ∈ π.parts.filter (fun A : Finset V ↦
      G.IsDominatingSet (A : Set V) ∧ ¬ G.IsRestrainedDominatingSet (A : Set V)) := by
    rw [h𝒟]; simp
  have hV₂𝒟 : V₂ ∈ π.parts.filter (fun A : Finset V ↦
      G.IsDominatingSet (A : Set V) ∧ ¬ G.IsRestrainedDominatingSet (A : Set V)) := by
    rw [h𝒟]; simp
  obtain ⟨hV₁, hd₁, hnr₁⟩ := Finset.mem_filter.mp hV₁𝒟
  obtain ⟨hV₂, hd₂, hnr₂⟩ := Finset.mem_filter.mp hV₂𝒟
  obtain ⟨hparts, hcoal⟩ := parts_eq_pair_of_two_dom_not_isRD hπ hV₁ hV₂ hne hd₁ hnr₁ hd₂ hnr₂
  refine ⟨{
    toFun := fun A ↦ if A.1 = V₁ then 0 else 1
    invFun := fun i ↦ if i = 0 then ⟨V₁, hV₁⟩ else ⟨V₂, hV₂⟩
    left_inv := fun A ↦ Subtype.ext <| by
      have hA : A.1 ∈ ({V₁, V₂} : Finset (Finset V)) := hparts ▸ A.2
      rcases Finset.mem_insert.mp hA with h | h
      · simp [h]
      · simp [Finset.mem_singleton.mp h, hne.symm]
    right_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
    map_rel_iff' := by
      intro A B
      have hA : A.1 ∈ ({V₁, V₂} : Finset (Finset V)) := hparts ▸ A.2
      have hB : B.1 ∈ ({V₁, V₂} : Finset (Finset V)) := hparts ▸ B.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      simp only [Equiv.coe_fn_mk, top_adj, ne_eq, restrainedCoalitionGraph_adj_iff]
      rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
      · simp [hA1, hB1]
      · simp only [hA1, ↓reduceIte, hB2, hne.symm, zero_ne_one, not_false_eq_true, true_iff]
        exact hcoal
      · simp only [hA2, hne.symm, ↓reduceIte, hB1, one_ne_zero, not_false_eq_true, true_iff]
        exact hcoal.symm
      · simp [hA2, hB2, hne.symm] }⟩

/-- If an RD-partition contains a unique dominating set that is not a restrained dominating set,
then its restrained coalition graph is isomorphic to a star graph. -/
theorem restrainedCoalitionGraph_iso_starGraph_of_card_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsRDPartition π)
    (hcard : (π.parts.filter fun A : Finset V ↦
      G.IsDominatingSet (A : Set V) ∧ ¬ G.IsRestrainedDominatingSet (A : Set V)).card = 1) :
    ∃ hpos : 0 < π.parts.card,
      Nonempty (G.restrainedCoalitionGraph π ≃g starGraph (⟨0, hpos⟩ : Fin π.parts.card)) := by
  obtain ⟨V₁, h𝒟⟩ := Finset.card_eq_one.mp hcard
  have hV₁𝒟 : V₁ ∈ π.parts.filter (fun A : Finset V ↦
      G.IsDominatingSet (A : Set V) ∧ ¬ G.IsRestrainedDominatingSet (A : Set V)) := by
    rw [h𝒟]; simp
  obtain ⟨hV₁, hd₁, hnr₁⟩ := Finset.mem_filter.mp hV₁𝒟
  have hpos : 0 < π.parts.card := Finset.card_pos.mpr ⟨V₁, hV₁⟩
  have huniq : ∀ A ∈ π.parts,
      G.IsDominatingSet (A : Set V) → ¬ G.IsRestrainedDominatingSet (A : Set V) → A = V₁ :=
    fun A hA hdA hnrA ↦ Finset.mem_singleton.mp (h𝒟 ▸ Finset.mem_filter.mpr ⟨hA, hdA, hnrA⟩)
  obtain ⟨V₂, hV₂, _, _, hcoal_iff⟩ := unique_dom_not_isRD_structure hπ hV₁ hd₁ hnr₁ huniq
  let e₀ := (Fintype.equivFin π.parts).trans (finCongr (Fintype.card_coe π.parts))
  let e := e₀.trans (Equiv.swap (⟨0, hpos⟩ : Fin π.parts.card) (e₀ ⟨V₂, hV₂⟩))
  refine ⟨hpos, ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro A B
      rw [starGraph_adj, restrainedCoalitionGraph_adj_iff, hcoal_iff A.1 A.2 B.1 B.2]
      have hV₂eq : ∀ X : π.parts, e X = ⟨0, hpos⟩ ↔ X.1 = V₂ := fun X ↦ by
        simp only [e, Equiv.trans_apply]
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, e₀.apply_eq_iff_eq, Subtype.ext_iff]
      simp only [ne_eq, hV₂eq, Equiv.apply_eq_iff_eq]
      exact and_congr_left' (not_congr Subtype.ext_iff) }⟩⟩

/-- Non-vacuity witness for `Papers.arxiv_2512_11440.card_dominating_not_isRD_le_two` and
`Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_top_fin_two_of_card_eq_two`: on `P_3`,
the RD-partition `{{1}, {0, 2}}` has two dominating non-RD parts. -/
theorem exists_isRDPartition_card_dominating_not_isRD_eq_two :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 3)),
      (pathGraph 3).IsRDPartition π ∧
      (π.parts.filter fun A : Finset (Fin 3) ↦
        (pathGraph 3).IsDominatingSet (A : Set (Fin 3)) ∧
        ¬ (pathGraph 3).IsRestrainedDominatingSet (A : Set (Fin 3))).card = 2 := by
  let V₁ : Finset (Fin 3) := {1}
  let V₂ : Finset (Fin 3) := {0, 2}
  let π : Finpartition (Finset.univ : Finset (Fin 3)) :=
    (Finpartition.indiscrete (by decide : V₁ ≠ ∅)).extend
      (by decide : V₂ ≠ ∅) (by decide : Disjoint V₁ V₂) (by decide : V₁ ⊔ V₂ = Finset.univ)
  have hparts : π.parts = {V₂, V₁} := by
    rw [Finpartition.extend_parts, Finpartition.indiscrete_parts]
  refine ⟨π, ?_, ?_⟩
  · rw [isRDPartition_iff, hparts]
    decide
  · rw [hparts]
    decide

private lemma exists_max_nondom_subset [DecidableEq V] (G : SimpleGraph V) [Nonempty V]
    {A : Finset V} (hAdom : G.IsDominatingSet (A : Set V))
    (hAno : ∀ w ∈ A, ¬ G.IsDominatingSet ({w} : Set V)) :
    ∃ M : Finset V, M ⊆ A ∧ M.Nonempty ∧ (A \ M).Nonempty ∧
      ¬ G.IsDominatingSet (M : Set V) ∧
      ∀ w ∈ A \ M, G.IsCoalition ({w} : Set V) (M : Set V) := by
  classical
  let ℱ : Finset (Finset V) := A.powerset.filter fun S : Finset V ↦ ¬ G.IsDominatingSet (S : Set V)
  have hbotℱ : (∅ : Finset V) ∈ ℱ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), by simp [not_isEmpty_of_nonempty]⟩
  obtain ⟨M, hMℱ, hMmax⟩ := ℱ.exists_max_image Finset.card ⟨∅, hbotℱ⟩
  obtain ⟨hMA_pow, hMndom⟩ := Finset.mem_filter.mp hMℱ
  have hMA : M ⊆ A := Finset.mem_powerset.mp hMA_pow
  have hdiff_ne : (A \ M).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
    hMndom ((Finset.Subset.antisymm hMA hsub).symm ▸ hAdom)
  have hMne : M.Nonempty := by
    by_contra hMe; rw [Finset.not_nonempty_iff_eq_empty] at hMe
    obtain ⟨w, hw⟩ := hdiff_ne; have hwA := (Finset.mem_sdiff.mp hw).1
    have hlt := hMmax {w} (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hwA), by simpa using hAno w hwA⟩)
    rw [hMe, Finset.card_empty, Finset.card_singleton] at hlt; omega
  refine ⟨M, hMA, hMne, hdiff_ne, hMndom, fun w hw ↦ ?_⟩
  obtain ⟨hwA, hwM⟩ := Finset.mem_sdiff.mp hw
  have hins_dom : G.IsDominatingSet ((insert w M : Finset V) : Set V) := by
    by_contra hndom
    have hle := hMmax (insert w M) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hwA, hMA⟩), hndom⟩)
    rw [Finset.card_insert_of_notMem hwM] at hle; omega
  exact ⟨Set.disjoint_singleton_left.mpr hwM, by simpa using hAno w hwA, hMndom,
    by simpa [Finset.coe_insert, Set.singleton_union] using hins_dom⟩

private noncomputable def replacePartFinpartition [DecidableEq V] {s : Finset V}
    (π : Finpartition s) (V₁ : Finset V) (P₁ : Finpartition V₁) : Finpartition s := by
  classical
  exact π.bind fun A hA ↦ if h : A = V₁ then h ▸ P₁ else Finpartition.indiscrete (π.ne_empty hA)

private lemma mem_replacePartFinpartition_iff [DecidableEq V] {s : Finset V}
    (π : Finpartition s) {V₁ : Finset V} (hV₁ : V₁ ∈ π.parts) (P₁ : Finpartition V₁)
    (B : Finset V) :
    B ∈ (replacePartFinpartition π V₁ P₁).parts ↔ B ∈ P₁.parts ∨ (B ∈ π.parts ∧ B ≠ V₁) := by
  classical
  rw [replacePartFinpartition, Finpartition.mem_bind]
  refine ⟨fun ⟨A, hA, hB⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases h : A = V₁
    · subst h; simp only [dite_true] at hB; exact Or.inl hB
    · simp only [h, dite_false, Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
      subst hB; exact Or.inr ⟨hA, h⟩
  · rcases h with hB | ⟨hB, hne⟩
    · exact ⟨V₁, hV₁, by simpa using hB⟩
    · exact ⟨B, hB, by simp [hne]⟩

private lemma card_replacePartFinpartition_add_one [DecidableEq V] {s : Finset V}
    (π : Finpartition s) {V₁ : Finset V} (hV₁ : V₁ ∈ π.parts) (P₁ : Finpartition V₁) :
    (replacePartFinpartition π V₁ P₁).parts.card + 1 = π.parts.card + P₁.parts.card := by
  classical
  rw [replacePartFinpartition, Finpartition.card_bind]
  have hmem : (⟨V₁, hV₁⟩ : π.parts) ∈ π.parts.attach := Finset.mem_attach _ _
  rw [← Finset.add_sum_erase _ _ hmem]
  have hfirst : (if h : (⟨V₁, hV₁⟩ : π.parts).1 = V₁ then h ▸ P₁
      else Finpartition.indiscrete (π.ne_empty hV₁)).parts.card = P₁.parts.card := by
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hrest : ∑ x ∈ π.parts.attach.erase ⟨V₁, hV₁⟩,
      (if h : x.1 = V₁ then h ▸ P₁ else Finpartition.indiscrete (π.ne_empty x.2)).parts.card =
      π.parts.card - 1 := by
    have hconst : ∀ x ∈ π.parts.attach.erase ⟨V₁, hV₁⟩,
        (if h : x.1 = V₁ then h ▸ P₁
          else Finpartition.indiscrete (π.ne_empty x.2)).parts.card = 1 := fun x hx ↦ by
      have hxne : x.1 ≠ V₁ := fun heq ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
      simp [hxne]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hmem, Finset.card_attach]
  have hpos : 1 ≤ π.parts.card := Finset.card_pos.mpr ⟨V₁, hV₁⟩
  omega

private lemma merge_finpartition_exists [DecidableEq V] {s : Finset V} (σ : Finpartition s)
    {A B : Finset V} (hA : A ∈ σ.parts) (hB : B ∈ σ.parts) (hAB : A ≠ B) :
    ∃ σ' : Finpartition s,
      σ'.parts = insert (A ∪ B) ((σ.parts.erase A).erase B) ∧
        σ'.parts.card + 1 = σ.parts.card := by
  have hdisjAB := σ.disjoint hA hB hAB
  have hneA := σ.nonempty_of_mem_parts hA
  have hnot : A ∪ B ∉ (σ.parts.erase A).erase B := fun hmem ↦ by
    have hmem' := Finset.erase_subset _ _ (Finset.erase_subset _ _ hmem)
    have hne : A ∪ B ≠ A := fun heq ↦ σ.ne_empty hB <| by
      simpa [Finset.inter_eq_right.mpr (heq ▸ Finset.subset_union_right)] using
        Finset.disjoint_iff_inter_eq_empty.mp hdisjAB
    exact hneA.ne_empty (Finset.eq_empty_of_forall_notMem fun x hx ↦
      (Finset.disjoint_left.mp (σ.disjoint hmem' hA hne)) (Finset.mem_union_left B hx) hx)
  refine ⟨{
    parts := insert (A ∪ B) ((σ.parts.erase A).erase B)
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]; intro X hX Y hY hXY
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase,
        ne_eq] at hX hY
      rcases hX with rfl | ⟨hXB, hXA, hXσ⟩ <;> rcases hY with rfl | ⟨hYB, hYA, hYσ⟩
      · exact absurd rfl hXY
      · exact Finset.disjoint_union_left.mpr
          ⟨σ.disjoint hA hYσ (Ne.symm hYA), σ.disjoint hB hYσ (Ne.symm hYB)⟩
      · exact Finset.disjoint_union_right.mpr ⟨σ.disjoint hXσ hA hXA, σ.disjoint hXσ hB hXB⟩
      · exact σ.disjoint hXσ hYσ hXY
    sup_parts := by
      rw [Finset.sup_insert, id_eq]
      have hB' : B ∈ σ.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
      have hsupB : B ∪ ((σ.parts.erase A).erase B).sup id = (σ.parts.erase A).sup id := by
        simpa [id_eq] using (Finset.sup_insert (s := (σ.parts.erase A).erase B) (b := B)
          (f := id)).symm.trans (by rw [Finset.insert_erase hB'])
      have hsupA : A ∪ (σ.parts.erase A).sup id = s := by
        simpa [id_eq] using (Finset.sup_insert (s := σ.parts.erase A) (b := A)
          (f := id)).symm.trans (by rw [Finset.insert_erase hA, σ.sup_parts])
      change (A ∪ B) ∪ ((σ.parts.erase A).erase B).sup id = s; rw [Finset.union_assoc, hsupB, hsupA]
    bot_notMem := by
      simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, ne_eq, not_or, not_and]
      exact ⟨fun heq ↦ hneA.ne_empty (Finset.subset_empty.mp (heq ▸ Finset.subset_union_left)),
        fun _ _ h ↦ σ.bot_notMem h⟩ }, rfl, ?_⟩
  rw [Finset.card_insert_of_notMem hnot]
  have hc1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩)
  have hc2 := Finset.card_erase_add_one hA; omega

private lemma le_coalitionNumber_of_unique_dom_not_isRD_merge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    {V₁ V₂ V₃ U W : Finset V} (hV₁ : V₁ ∈ π.parts) (hV₂ : V₂ ∈ π.parts) (hV₃ : V₃ ∈ π.parts)
    (hV₂neV₁ : V₂ ≠ V₁) (hV₃neV₁ : V₃ ≠ V₁) (hV₃neV₂ : V₃ ≠ V₂)
    (hUW_disj : Disjoint U W) (hUW_union : U ⊔ W = V₁)
    (hW_sub : W ⊆ V₁) (hU_sub : U ⊆ V₁) (hUne : U.Nonempty)
    (hUdom : ∀ u ∈ U, G.IsDominatingSet ({u} : Set V))
    (hn_dom : ∀ A ∈ π.parts, A ≠ V₁ → ¬ G.IsDominatingSet (A : Set V))
    (hWV₂dom : ¬ G.IsDominatingSet ((W ∪ V₂ : Finset V) : Set V))
    (hV₂V_coal : ∀ A ∈ π.parts, A ≠ V₁ → A ≠ V₂ → G.IsCoalition (V₂ : Set V) (A : Set V)) :
    π.parts.card ≤ G.coalitionNumber := by
  classical
  obtain ⟨π₁, hπ₁_parts, hπ₁_card⟩ := merge_finpartition_exists π hV₁ hV₂ hV₂neV₁.symm
  have hV₁₂_mem : V₁ ∪ V₂ ∈ π₁.parts := by simp [hπ₁_parts]
  have hUWV₂_disj : Disjoint U (W ∪ V₂) := Finset.disjoint_union_right.mpr
    ⟨hUW_disj, (π.disjoint hV₁ hV₂ hV₂neV₁.symm).mono_left hU_sub⟩
  have hUWV₂_union : U ⊔ (W ∪ V₂) = V₁ ∪ V₂ := by
    rw [← Finset.union_assoc]; exact congrArg (· ∪ V₂) hUW_union
  let P₁ : Finpartition (V₁ ∪ V₂) := (⊥ : Finpartition U).extend
    ((π.nonempty_of_mem_parts hV₂).mono Finset.subset_union_right).ne_empty
    hUWV₂_disj hUWV₂_union
  let π' := replacePartFinpartition π₁ (V₁ ∪ V₂) P₁
  have hπ'_mem : ∀ B : Finset V, B ∈ π'.parts ↔
      B = W ∪ V₂ ∨ (∃ u ∈ U, {u} = B) ∨ (B ∈ π₁.parts ∧ B ≠ V₁ ∪ V₂) := fun B ↦ by
    simp only [π', mem_replacePartFinpartition_iff _ hV₁₂_mem, P₁, Finpartition.extend_parts,
      Finset.mem_insert, Finpartition.mem_bot_iff, or_assoc]
  have h_rest_mem : ∀ B : Finset V, B ∈ π₁.parts ∧ B ≠ V₁ ∪ V₂ ↔
      B ∈ π.parts ∧ B ≠ V₁ ∧ B ≠ V₂ := fun B ↦ by
    rw [hπ₁_parts, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | ⟨h1, h2, h3⟩, hne⟩
      · exact absurd rfl hne
      · exact ⟨h3, h2, h1⟩
    · exact fun ⟨hBπ, hBV₁, hBV₂⟩ ↦ ⟨Or.inr ⟨hBV₂, hBV₁, hBπ⟩, fun heq ↦
        (π.nonempty_of_mem_parts hV₂).ne_empty
          ((Finset.inter_eq_right.mpr (heq ▸ Finset.subset_union_right)).symm.trans
            (Finset.disjoint_iff_inter_eq_empty.mp (π.disjoint hBπ hV₂ hBV₂)))⟩
  have hWV₂_coal : ∀ A ∈ π.parts, A ≠ V₁ → A ≠ V₂ →
      G.IsCoalition ((W ∪ V₂ : Finset V) : Set V) (A : Set V) := fun A hA hAV₁ hAV₂ ↦ by
    have hc := hV₂V_coal A hA hAV₁ hAV₂
    have hdisj : Disjoint ((W ∪ V₂ : Finset V) : Set V) (A : Set V) :=
      Finset.disjoint_coe.mpr (Finset.disjoint_union_left.mpr
        ⟨(π.disjoint hV₁ hA hAV₁.symm).mono_left hW_sub, π.disjoint hV₂ hA hAV₂.symm⟩)
    exact ⟨hdisj, hWV₂dom, hc.not_isDominatingSet_right, hc.isDominatingSet_union.mono
      (Set.union_subset_union_left _ (by simp [Finset.coe_union]))⟩
  have hπ'_part : G.IsCoalitionPartition π' := by
    rw [isCoalitionPartition_iff]; refine ⟨fun A hA hnA ↦ ?_, fun A hA hdomA ↦ ?_⟩
    · rcases (hπ'_mem A).mp hA with rfl | ⟨u, hu, rfl⟩ | hArest
      · exact ⟨V₃, (hπ'_mem _).mpr (Or.inr (Or.inr ((h_rest_mem V₃).mpr
          ⟨hV₃, hV₃neV₁, hV₃neV₂⟩))), hWV₂_coal V₃ hV₃ hV₃neV₁ hV₃neV₂⟩
      · exact absurd (by simpa using hUdom u hu) hnA
      · obtain ⟨hAπ, hAV₁, hAV₂⟩ := (h_rest_mem A).mp hArest
        exact ⟨W ∪ V₂, (hπ'_mem _).mpr (Or.inl rfl), (hWV₂_coal A hAπ hAV₁ hAV₂).symm⟩
    · rcases (hπ'_mem A).mp hA with rfl | ⟨_, _, rfl⟩ | hArest
      · exact absurd hdomA hWV₂dom
      · simp
      · obtain ⟨hAπ, hAV₁, _⟩ := (h_rest_mem A).mp hArest
        exact absurd hdomA (hn_dom A hAπ hAV₁)
  have hP₁_card : P₁.parts.card = U.card + 1 := by
    rw [Finpartition.card_extend, Finpartition.card_bot]
  have hcard_eq := card_replacePartFinpartition_add_one π₁ hV₁₂_mem P₁
  have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
  exact (by dsimp [π']; omega : π.parts.card ≤ π'.parts.card).trans
    (card_le_coalitionNumber_of_isCoalitionPartition hπ'_part)

private lemma le_coalitionNumber_of_unique_dom_not_isRD [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Nonempty V] (hV : 2 ≤ Fintype.card V)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsRDPartition π)
    {V₁ : Finset V} (hV₁ : V₁ ∈ π.parts)
    (hd₁ : G.IsDominatingSet (V₁ : Set V)) (hnr₁ : ¬ G.IsRestrainedDominatingSet (V₁ : Set V))
    (huniq : ∀ A ∈ π.parts,
      G.IsDominatingSet (A : Set V) → ¬ G.IsRestrainedDominatingSet (A : Set V) → A = V₁) :
    π.parts.card ≤ G.coalitionNumber := by
  classical
  obtain ⟨V₂, hV₂, hV₂neV₁, hn_dom, hcoal_iff⟩ :=
    unique_dom_not_isRD_structure hπ hV₁ hd₁ hnr₁ huniq
  by_cases hcard2 : π.parts.card ≤ 2
  · exact hcard2.trans (two_le_coalitionNumber_of_two_le_card G hV)
  · have hrest_ne : ((π.parts.erase V₁).erase V₂).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_erase_add_one hV₁
      have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hV₂neV₁, hV₂⟩); omega
    obtain ⟨V₃, hV₃_rest⟩ := hrest_ne
    have hV₃neV₂ := (Finset.mem_erase.mp hV₃_rest).1
    have hV₃neV₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hV₃_rest).2).1
    have hV₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hV₃_rest).2).2
    have hV₂V_coal : ∀ A ∈ π.parts, A ≠ V₁ → A ≠ V₂ →
        G.IsCoalition (V₂ : Set V) (A : Set V) := fun A hA hAV₁ hAV₂ ↦
      ⟨Finset.disjoint_coe.mpr (π.disjoint hV₂ hA hAV₂.symm),
        hn_dom V₂ hV₂ hV₂neV₁, hn_dom A hA hAV₁, by
          simpa [Finset.coe_union] using
            ((hcoal_iff V₂ hV₂ A hA).mpr
              ⟨hAV₂.symm, Or.inl rfl⟩).isRestrainedDominatingSet_union.isDominatingSet⟩
    let U := V₁.filter fun u ↦ G.IsDominatingSet ({u} : Set V)
    let W := V₁ \ U
    have hUW_disj : Disjoint U W := disjoint_sdiff_self_right
    have hUW_union : U ⊔ W = V₁ := sup_sdiff_cancel_right (Finset.filter_subset _ _)
    by_cases hWdom : G.IsDominatingSet (W : Set V)
    · have hWno : ∀ w ∈ W, ¬ G.IsDominatingSet ({w} : Set V) := fun w hw hdom ↦
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hw).1, by simpa using hdom⟩)
      obtain ⟨M, hMW, hMne, hWMne, hMndom, hMcoal⟩ := exists_max_nondom_subset G hWdom hWno
      let P₁ : Finpartition V₁ := (⊥ : Finpartition (V₁ \ M)).extend hMne.ne_empty
        disjoint_sdiff_self_left (sdiff_sup_cancel (hMW.trans Finset.sdiff_subset))
      let π' := replacePartFinpartition π V₁ P₁
      have hπ'_mem : ∀ B : Finset V, B ∈ π'.parts ↔
          B = M ∨ (∃ x ∈ V₁ \ M, {x} = B) ∨ (B ∈ π.parts ∧ B ≠ V₁) := fun B ↦ by
        simp only [π', mem_replacePartFinpartition_iff _ hV₁, P₁, Finpartition.extend_parts,
          Finset.mem_insert, Finpartition.mem_bot_iff, or_assoc]
      have hπ'_part : G.IsCoalitionPartition π' := by
        rw [isCoalitionPartition_iff]; refine ⟨fun A hA hnA ↦ ?_, fun A hA hdomA ↦ ?_⟩
        · rcases (hπ'_mem A).mp hA with rfl | ⟨x, hx, rfl⟩ | ⟨hAπ, hAne⟩
          · obtain ⟨w₀, hw₀⟩ := hWMne
            refine ⟨{w₀}, (hπ'_mem _).mpr (Or.inr (Or.inl ⟨w₀, Finset.mem_sdiff.mpr
              ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp hw₀).1,
                (Finset.mem_sdiff.mp hw₀).2⟩, rfl⟩)), ?_⟩
            simpa [Finset.coe_singleton] using (hMcoal w₀ hw₀).symm
          · have hxU : x ∉ U := fun h ↦ hnA (by simpa using (Finset.mem_filter.mp h).2)
            refine ⟨M, (hπ'_mem _).mpr (Or.inl rfl), ?_⟩
            simpa [Finset.coe_singleton] using hMcoal x (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hxU⟩,
                (Finset.mem_sdiff.mp hx).2⟩)
          · by_cases hAV₂ : A = V₂
            · subst hAV₂
              exact ⟨V₃, (hπ'_mem _).mpr (Or.inr (Or.inr ⟨hV₃, hV₃neV₁⟩)),
                hV₂V_coal V₃ hV₃ hV₃neV₁ hV₃neV₂⟩
            · exact ⟨V₂, (hπ'_mem _).mpr (Or.inr (Or.inr ⟨hV₂, hV₂neV₁⟩)),
                (hV₂V_coal A hAπ hAne hAV₂).symm⟩
        · rcases (hπ'_mem A).mp hA with rfl | ⟨_, _, rfl⟩ | ⟨hAπ, hAne⟩
          · exact absurd hdomA hMndom
          · simp
          · exact absurd hdomA (hn_dom A hAπ hAne)
      have hP₁_card : 2 ≤ P₁.parts.card := by
        rw [Finpartition.card_extend, Finpartition.card_bot]
        obtain ⟨w₀, hw₀⟩ := hWMne
        have hpos : 0 < (V₁ \ M).card := Finset.card_pos.mpr ⟨w₀, Finset.mem_sdiff.mpr
          ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp hw₀).1, (Finset.mem_sdiff.mp hw₀).2⟩⟩
        omega
      have hcard_eq := card_replacePartFinpartition_add_one π hV₁ P₁
      exact (by dsimp [π']; omega : π.parts.card ≤ π'.parts.card).trans
        (card_le_coalitionNumber_of_isCoalitionPartition hπ'_part)
    · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hUe ↦
        hWdom (by simpa [W, hUe] using hd₁)
      by_cases hWV₂dom : G.IsDominatingSet ((W ∪ V₂ : Finset V) : Set V)
      · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hWe ↦
          hn_dom V₂ hV₂ hV₂neV₁ (by simpa [hWe] using hWV₂dom)
        let P₁ : Finpartition V₁ := (⊥ : Finpartition U).extend hWne.ne_empty hUW_disj hUW_union
        let π' := replacePartFinpartition π V₁ P₁
        have hπ'_mem : ∀ B : Finset V, B ∈ π'.parts ↔
            B = W ∪ ∅ ∨ (∃ u ∈ U, {u} = B) ∨ (B ∈ π.parts ∧ B ≠ V₁) := fun B ↦ by
          simp only [π', mem_replacePartFinpartition_iff _ hV₁, P₁, Finpartition.extend_parts,
            Finset.mem_insert, Finpartition.mem_bot_iff, Finset.union_empty, or_assoc]
        have hWV₂_coal : G.IsCoalition (W : Set V) (V₂ : Set V) :=
          ⟨Finset.disjoint_coe.mpr
              ((π.disjoint hV₁ hV₂ hV₂neV₁.symm).mono_left Finset.sdiff_subset),
            hWdom, hn_dom V₂ hV₂ hV₂neV₁, by simpa [Finset.coe_union] using hWV₂dom⟩
        have hπ'_part : G.IsCoalitionPartition π' := by
          rw [isCoalitionPartition_iff]; refine ⟨fun A hA hnA ↦ ?_, fun A hA hdomA ↦ ?_⟩
          · rcases (hπ'_mem A).mp hA with rfl | ⟨u, hu, rfl⟩ | ⟨hAπ, hAne⟩
            · exact ⟨V₂, (hπ'_mem _).mpr (Or.inr (Or.inr ⟨hV₂, hV₂neV₁⟩)),
                by simpa using hWV₂_coal⟩
            · exact absurd (by simpa using (Finset.mem_filter.mp hu).2) hnA
            · by_cases hAV₂ : A = V₂
              · subst hAV₂
                exact ⟨V₃, (hπ'_mem _).mpr (Or.inr (Or.inr ⟨hV₃, hV₃neV₁⟩)),
                  hV₂V_coal V₃ hV₃ hV₃neV₁ hV₃neV₂⟩
              · exact ⟨V₂, (hπ'_mem _).mpr (Or.inr (Or.inr ⟨hV₂, hV₂neV₁⟩)),
                  (hV₂V_coal A hAπ hAne hAV₂).symm⟩
          · rcases (hπ'_mem A).mp hA with rfl | ⟨_, _, rfl⟩ | ⟨hAπ, hAne⟩
            · exact absurd (by simpa using hdomA) hWdom
            · simp
            · exact absurd hdomA (hn_dom A hAπ hAne)
        have hP₁_card : 2 ≤ P₁.parts.card := by
          rw [Finpartition.card_extend, Finpartition.card_bot]
          have hpos : 0 < U.card := Finset.card_pos.mpr hUne; omega
        have hcard_eq := card_replacePartFinpartition_add_one π hV₁ P₁
        exact (by dsimp [π']; omega : π.parts.card ≤ π'.parts.card).trans
          (card_le_coalitionNumber_of_isCoalitionPartition hπ'_part)
      · exact le_coalitionNumber_of_unique_dom_not_isRD_merge hV₁ hV₂ hV₃ hV₂neV₁ hV₃neV₁ hV₃neV₂
          hUW_disj hUW_union Finset.sdiff_subset (Finset.filter_subset _ _) hUne
          (fun u hu ↦ (Finset.mem_filter.mp hu).2) hn_dom hWV₂dom hV₂V_coal

private lemma restrainedCoalitionNumber_le_coalitionNumber_of_nonempty [Fintype V]
    (G : SimpleGraph V) (hne : Nonempty V) (hV : 2 ≤ Fintype.card V) :
    G.restrainedCoalitionNumber ≤ G.coalitionNumber := by
  classical
  obtain ⟨π, hπ, hcard⟩ := G.exists_isRDPartition_card_eq_restrainedCoalitionNumber
  rw [← hcard]
  let 𝒟 := π.parts.filter fun A : Finset V ↦
    G.IsDominatingSet (A : Set V) ∧ ¬ G.IsRestrainedDominatingSet (A : Set V)
  have h𝒟le : 𝒟.card ≤ 2 := card_dominating_not_isRD_le_two hπ
  rcases Nat.lt_trichotomy 𝒟.card 1 with h0 | h1 | h2
  · have h𝒟empty : 𝒟 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hπ_coal : G.IsCoalitionPartition π := by
      rw [isCoalitionPartition_iff]; refine ⟨fun A hA hnA ↦ ?_, fun A hA hdomA ↦ ?_⟩
      · obtain ⟨B, hB, hcoal⟩ :=
          (isRDPartition_iff G π).mp hπ |>.1 A hA (fun h ↦ hnA h.isDominatingSet)
        have hnB : ¬ G.IsDominatingSet (B : Set V) := fun hdomB ↦ by
          have hmem : B ∈ 𝒟 := Finset.mem_filter.mpr
            ⟨hB, hdomB, hcoal.not_isRestrainedDominatingSet_right⟩
          rw [h𝒟empty] at hmem; exact Finset.notMem_empty B hmem
        exact ⟨B, hB, ⟨hcoal.disjoint_sets, hnA, hnB,
          hcoal.isRestrainedDominatingSet_union.isDominatingSet⟩⟩
      · have hrdA : G.IsRestrainedDominatingSet (A : Set V) := by
          by_contra hnrA
          have hmem : A ∈ 𝒟 := Finset.mem_filter.mpr ⟨hA, hdomA, hnrA⟩
          rw [h𝒟empty] at hmem; exact Finset.notMem_empty A hmem
        exact (isRDPartition_iff G π).mp hπ |>.2 A hA hrdA
    exact card_le_coalitionNumber_of_isCoalitionPartition hπ_coal
  · obtain ⟨V₁, h𝒟⟩ := Finset.card_eq_one.mp h1
    have hV₁𝒟 : V₁ ∈ 𝒟 := h𝒟 ▸ Finset.mem_singleton_self V₁
    obtain ⟨hV₁, hd₁, hnr₁⟩ := Finset.mem_filter.mp hV₁𝒟
    have huniq : ∀ A ∈ π.parts,
        G.IsDominatingSet (A : Set V) → ¬ G.IsRestrainedDominatingSet (A : Set V) → A = V₁ :=
      fun A hA hdA hnrA ↦ Finset.mem_singleton.mp (h𝒟 ▸ Finset.mem_filter.mpr ⟨hA, hdA, hnrA⟩)
    exact le_coalitionNumber_of_unique_dom_not_isRD hV hπ hV₁ hd₁ hnr₁ huniq
  · obtain ⟨V₁, V₂, hneV, h𝒟⟩ := Finset.card_eq_two.mp (by omega : 𝒟.card = 2)
    have hV₁𝒟 : V₁ ∈ 𝒟 := h𝒟 ▸ Finset.mem_insert_self V₁ {V₂}
    have hV₂𝒟 : V₂ ∈ 𝒟 := h𝒟 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self V₂)
    obtain ⟨hV₁, hd₁, hnr₁⟩ := Finset.mem_filter.mp hV₁𝒟
    obtain ⟨hV₂, hd₂, hnr₂⟩ := Finset.mem_filter.mp hV₂𝒟
    obtain ⟨hparts, _⟩ := parts_eq_pair_of_two_dom_not_isRD hπ hV₁ hV₂ hneV hd₁ hnr₁ hd₂ hnr₂
    rw [hparts, Finset.card_pair hneV]
    exact two_le_coalitionNumber_of_two_le_card G hV

/-- For every finite simple graph `G` on at least `2` vertices, the restrained coalition number
never exceeds the coalition number: $RC(G) \le C(G)$. -/
theorem restrainedCoalitionNumber_le_coalitionNumber [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) : G.restrainedCoalitionNumber ≤ G.coalitionNumber :=
  restrainedCoalitionNumber_le_coalitionNumber_of_nonempty G (Fintype.card_pos_iff.mp (by omega)) hV

/-- Connected specialization: for every finite connected graph `G` on at least `2` vertices,
$RC(G) \le C(G)$. -/
theorem restrainedCoalitionNumber_le_coalitionNumber_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) :
    G.restrainedCoalitionNumber ≤ G.coalitionNumber :=
  restrainedCoalitionNumber_le_coalitionNumber_of_nonempty G hconn.nonempty hV

end TheoremOne

end Papers.arxiv_2512_11440
