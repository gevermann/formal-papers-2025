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
public import Papers.arxiv_2512_11440.UpperBounds

/-!
# Domination Bounds and Coalition Gaps (`arXiv:2512.11440v1`, Section 2)

Lean 4 formalization of the second part of Section 2 of Andrey A. Dobrynin, Aleksey N. Glebov, and
H. Golmohammadi, *On restrained coalitions in graphs: bounds and exact values*
(`arXiv:2512.11440v1`), establishing the unbounded gap $C(G) - RC(G) = k$ for every $k \ge 0$
and the sharp bound $RC(G) \le n - \gamma_r(G) + 2$ attained by complete bipartite graphs
$K_{r,s}$ ($r, s \ge 2$). (The general upper bound $RC(G) \le C(G)$ and the structural
characterization of restrained coalition graphs of RD-partitions with dominating non-RD parts are
formalized in `Papers.arxiv_2512_11440.UpperBounds`.)

## Main declarations

- **Arbitrary gap $C(G) - RC(G) = k$**: `Papers.arxiv_2512_11440.figThreeGraph`,
  `Papers.arxiv_2512_11440.figThreeGraph_adj`,
  `Papers.arxiv_2512_11440.instDecidableRelFigThreeGraphAdj`,
  `Papers.arxiv_2512_11440.connected_figThreeGraph`,
  `Papers.arxiv_2512_11440.coalitionNumber_figThreeGraph`,
  `Papers.arxiv_2512_11440.exists_isRDPartition_figThreeGraph`,
  `Papers.arxiv_2512_11440.exists_isRDPartition_card_dominating_not_isRD_eq_one`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_figThreeGraph`,
  `Papers.arxiv_2512_11440.coalitionNumber_pathGraph_three`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_three`,
  `Papers.arxiv_2512_11440.exists_connected_coalitionNumber_sub_restrainedCoalitionNumber_eq`.
- **Upper bound via restrained domination number and sharpness on $K_{r,s}$**:
  `restrainedCoalitionNumber_le_card_sub_restrainedDominationNumber_add_two` and
  `restrainedCoalitionNumber_le_card_sub_restrainedDominationNumber_add_two_of_connected`
  (both in `Papers.arxiv_2512_11440`),
  `Papers.arxiv_2512_11440.connected_completeBipartiteGraph`,
  `Papers.arxiv_2512_11440.restrainedDominationNumber_completeBipartiteGraph`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_completeBipartiteGraph`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_completeBipartiteGraph_eq_bound`.

## Source correspondence

Corresponds to Section 2 (`\label{PropCRC}` and `\label{gamma}`; `\label{T1}` and Remark
are formalized in `Papers.arxiv_2512_11440.UpperBounds`) of
`Restrained_coalition.tex`:
- Remark (lines 205–218, non-vacuity witness for unique dominating non-RD part using
  `figThreeGraph 2`):
  `Papers.arxiv_2512_11440.exists_isRDPartition_card_dominating_not_isRD_eq_one`.
- `\label{PropCRC}` (lines 262–297): `Papers.arxiv_2512_11440.figThreeGraph`,
  `Papers.arxiv_2512_11440.coalitionNumber_figThreeGraph`,
  `Papers.arxiv_2512_11440.exists_isRDPartition_figThreeGraph`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_figThreeGraph`,
  `Papers.arxiv_2512_11440.coalitionNumber_pathGraph_three`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_three`,
  `Papers.arxiv_2512_11440.exists_connected_coalitionNumber_sub_restrainedCoalitionNumber_eq`.
- `\label{gamma}` (lines 309–328):
  `restrainedCoalitionNumber_le_card_sub_restrainedDominationNumber_add_two` and
  `restrainedCoalitionNumber_le_card_sub_restrainedDominationNumber_add_two_of_connected`
  (both in `Papers.arxiv_2512_11440`),
  `Papers.arxiv_2512_11440.connected_completeBipartiteGraph`,
  `Papers.arxiv_2512_11440.restrainedDominationNumber_completeBipartiteGraph`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_completeBipartiteGraph`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_completeBipartiteGraph_eq_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_11440

open SimpleGraph

/-! ### 1. Unbounded Difference $C(G) - RC(G) = k$ -/

section ArbitraryDifference

/-- Graph $G$ of order $m + 3$ consisting of vertices `u = 0`, `v = 1`, pendant vertex `w = 2`
adjacent to `u`, and `m` degree-`2` vertices `3, …, m + 2` each adjacent to both `u` and `v`. -/
@[expose]
def figThreeGraph (m : ℕ) : SimpleGraph (Fin (m + 3)) where
  Adj a b :=
    (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨
    ((a.val = 0 ∨ a.val = 1) ∧ 3 ≤ b.val) ∨
    ((b.val = 0 ∨ b.val = 1) ∧ 3 ≤ a.val)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization for `figThreeGraph m`. -/
@[simp, grind =]
lemma figThreeGraph_adj (m : ℕ) (a b : Fin (m + 3)) :
    (figThreeGraph m).Adj a b ↔
      (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨
      ((a.val = 0 ∨ a.val = 1) ∧ 3 ≤ b.val) ∨
      ((b.val = 0 ∨ b.val = 1) ∧ 3 ≤ a.val) := Iff.rfl

/-- Decidability of adjacency in `figThreeGraph m`. -/
instance instDecidableRelFigThreeGraphAdj (m : ℕ) : DecidableRel (figThreeGraph m).Adj :=
  fun a b ↦ decidable_of_iff' _ (figThreeGraph_adj m a b)

/-- For `1 ≤ m`, `figThreeGraph m` is connected. -/
theorem connected_figThreeGraph {m : ℕ} (hm : 1 ≤ m) : (figThreeGraph m).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let u : Fin (m + 3) := ⟨0, by omega⟩; let x₀ : Fin (m + 3) := ⟨3, by omega⟩
  have hu : u.val = 0 := rfl; have hx₀ : x₀.val = 3 := rfl
  refine ⟨u, fun a ↦ ?_⟩
  rcases eq_or_ne a.val 0 with h0 | h0
  · rw [Fin.ext (h0.trans hu.symm)]
  · rcases eq_or_ne a.val 1 with h1 | h1
    · have h03 : (figThreeGraph m).Adj u x₀ := by
        rw [figThreeGraph_adj]; right; right; left; exact ⟨Or.inl hu, by rw [hx₀]⟩
      have h31 : (figThreeGraph m).Adj x₀ a := by
        rw [figThreeGraph_adj]; right; right; right; exact ⟨Or.inr h1, by rw [hx₀]⟩
      exact h03.reachable.trans h31.reachable
    · refine Adj.reachable ?_; rw [figThreeGraph_adj]
      rcases eq_or_ne a.val 2 with h2 | h2
      · exact Or.inl ⟨hu, h2⟩
      · right; right; left; exact ⟨Or.inl hu, by omega⟩

/-- For `2 ≤ m`, the coalition number of `figThreeGraph m` equals its order `m + 3`. -/
theorem coalitionNumber_figThreeGraph {m : ℕ} (hm : 2 ≤ m) :
    (figThreeGraph m).coalitionNumber = m + 3 := by
  refine le_antisymm ((figThreeGraph m).coalitionNumber_le_card.trans_eq (by simp)) ?_
  let u : Fin (m + 3) := ⟨0, by omega⟩; let v : Fin (m + 3) := ⟨1, by omega⟩
  let w : Fin (m + 3) := ⟨2, by omega⟩
  have hu : u.val = 0 := rfl; have hv : v.val = 1 := rfl; have hw : w.val = 2 := rfl
  have hn_dom : ∀ a : Fin (m + 3),
      ¬ (figThreeGraph m).IsDominatingSet ({a} : Set (Fin (m + 3))) := fun a hdom ↦ by
    by_cases ha0 : a.val = 0
    · obtain ⟨z, hz, hadj⟩ := hdom v (fun h ↦ by
        have := congrArg Fin.val (Set.mem_singleton_iff.mp h); omega)
      have := congrArg Fin.val (Set.mem_singleton_iff.mp hz)
      rw [figThreeGraph_adj] at hadj; omega
    · by_cases ha1 : a.val = 1
      · obtain ⟨z, hz, hadj⟩ := hdom w (fun h ↦ by
          have := congrArg Fin.val (Set.mem_singleton_iff.mp h); omega)
        have := congrArg Fin.val (Set.mem_singleton_iff.mp hz)
        rw [figThreeGraph_adj] at hadj; omega
      · obtain ⟨z, hz, hadj⟩ := hdom v (fun h ↦ by
          have := congrArg Fin.val (Set.mem_singleton_iff.mp h); omega)
        rcases eq_or_ne a.val 2 with ha2 | ha2
        · have := congrArg Fin.val (Set.mem_singleton_iff.mp hz)
          rw [figThreeGraph_adj] at hadj; omega
        · obtain ⟨z', hz', hadj'⟩ := hdom w (fun h ↦ by
            have := congrArg Fin.val (Set.mem_singleton_iff.mp h); omega)
          have := congrArg Fin.val (Set.mem_singleton_iff.mp hz')
          rw [figThreeGraph_adj] at hadj'; omega
  have hpart : (figThreeGraph m).IsCoalitionPartition
      (⊥ : Finpartition (Finset.univ : Finset (Fin (m + 3)))) := by
    rw [isCoalitionPartition_iff]; refine ⟨fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have hex : ∃ b : Fin (m + 3),
          (figThreeGraph m).IsCoalition (({a} : Finset _) : Set _) (({b} : Finset _) : Set _) := by
        by_cases ha0 : a.val = 0
        · refine ⟨v, Finset.disjoint_coe.mpr (Finset.disjoint_singleton.mpr fun h ↦ by
            have := congrArg Fin.val h; omega),
            by simpa using hn_dom a, by simpa using hn_dom v, fun x hx ↦ ?_⟩
          simp only [Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff, not_or] at hx
          have hx0 : x.val ≠ 0 := fun h ↦ hx.1 (Fin.ext (h.trans ha0.symm))
          have hx1 : x.val ≠ 1 := fun h ↦ hx.2 (Fin.ext (h.trans hv.symm))
          refine ⟨a, Set.mem_union_left _ (by simp), ?_⟩; rw [figThreeGraph_adj]
          rcases eq_or_ne x.val 2 with hx2 | hx2
          · exact Or.inr (Or.inl ⟨hx2, ha0⟩)
          · right; right; right; exact ⟨Or.inl ha0, by omega⟩
        · by_cases ha2 : a.val = 2
          · refine ⟨v, Finset.disjoint_coe.mpr (Finset.disjoint_singleton.mpr fun h ↦ by
              have := congrArg Fin.val h; omega),
              by simpa using hn_dom a, by simpa using hn_dom v, fun x hx ↦ ?_⟩
            simp only [Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff, not_or] at hx
            have hx2 : x.val ≠ 2 := fun h ↦ hx.1 (Fin.ext (h.trans ha2.symm))
            have hx1 : x.val ≠ 1 := fun h ↦ hx.2 (Fin.ext (h.trans hv.symm))
            rcases eq_or_ne x.val 0 with hx0 | hx0
            · refine ⟨a, Set.mem_union_left _ (by simp), ?_⟩
              rw [figThreeGraph_adj]; exact Or.inl ⟨hx0, ha2⟩
            · exact ⟨v, Set.mem_union_right _ (by simp), by
                rw [figThreeGraph_adj]; right; right; right; exact ⟨Or.inr hv, by omega⟩⟩
          · refine ⟨u, Finset.disjoint_coe.mpr (Finset.disjoint_singleton.mpr fun h ↦ ha0
              (by have := congrArg Fin.val h; omega)),
              by simpa using hn_dom a, by simpa using hn_dom u, fun x hx ↦ ?_⟩
            simp only [Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff, not_or] at hx
            have hx0 : x.val ≠ 0 := fun h ↦ hx.2 (Fin.ext (h.trans hu.symm))
            rcases eq_or_ne x.val 1 with hx1 | hx1
            · by_cases ha1 : a.val = 1
              · exact absurd (Fin.ext (hx1.trans ha1.symm)) hx.1
              · exact ⟨a, Set.mem_union_left _ (by simp), by
                  rw [figThreeGraph_adj]; right; right; left; exact ⟨Or.inr hx1, by omega⟩⟩
            · refine ⟨u, Set.mem_union_right _ (by simp), ?_⟩; rw [figThreeGraph_adj]
              rcases eq_or_ne x.val 2 with hx2 | hx2
              · exact Or.inr (Or.inl ⟨hx2, hu⟩)
              · right; right; right; exact ⟨Or.inl hu, by omega⟩
      obtain ⟨b, hb⟩ := hex
      exact ⟨{b}, Finpartition.mem_bot_iff.mpr ⟨b, Finset.mem_univ b, rfl⟩, hb⟩
    · obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  simpa [Finpartition.card_bot] using card_le_coalitionNumber_of_isCoalitionPartition hpart

private lemma mem_two_of_isRD_figThreeGraph {m : ℕ} {D : Set (Fin (m + 3))}
    (hD : (figThreeGraph m).IsRestrainedDominatingSet D) : ⟨2, by omega⟩ ∈ D := by
  let w : Fin (m + 3) := ⟨2, by omega⟩; have hw : w.val = 2 := rfl; change w ∈ D
  by_contra h2
  obtain ⟨u, hu, hadj⟩ := hD.1 w h2; obtain ⟨v, hv, hadj'⟩ := hD.2 w h2
  rw [figThreeGraph_adj] at hadj hadj'
  have hu0 : u.val = 0 := by omega
  have hv0 : v.val = 0 := by omega
  exact hv ((Fin.ext (hv0.trans hu0.symm)) ▸ hu)

private lemma figThreeGraph_rdPartition_card_le_three {m : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (m + 3)))}
    (hπ : (figThreeGraph m).IsRDPartition π) : π.parts.card ≤ 3 := by
  by_contra hlt
  let u : Fin (m + 3) := ⟨0, by omega⟩; let v : Fin (m + 3) := ⟨1, by omega⟩
  let w : Fin (m + 3) := ⟨2, by omega⟩
  have hu : u.val = 0 := rfl; have hv : v.val = 1 := rfl; have hw : w.val = 2 := rfl
  let W := π.part w; let U := π.part u; let Vp := π.part v
  have hW := π.part_mem.mpr (Finset.mem_univ w); have hU := π.part_mem.mpr (Finset.mem_univ u)
  have hVp := π.part_mem.mpr (Finset.mem_univ v)
  have hwW := π.mem_part (Finset.mem_univ w); have huU := π.mem_part (Finset.mem_univ u)
  have hvVp := π.mem_part (Finset.mem_univ v)
  have hno_sing_rd : ∀ A ∈ π.parts,
      ¬ (figThreeGraph m).IsRestrainedDominatingSet (A : Set _) := fun A hA hrd ↦ by
    have hwA : w ∈ A := mem_two_of_isRD_figThreeGraph hrd
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ((isRDPartition_iff _ π).mp hπ |>.2 A hA hrd)
    have hAeq : A = {w} := (Finset.mem_singleton.mp (hx ▸ hwA)) ▸ hx
    obtain ⟨z, hz, hadj⟩ := hrd.1 v (fun hmem ↦ by
      rw [Finset.mem_coe, hAeq, Finset.mem_singleton] at hmem
      have := congrArg Fin.val hmem; omega)
    rw [Finset.mem_coe, hAeq, Finset.mem_singleton] at hz
    subst hz; rw [figThreeGraph_adj] at hadj; omega
  have hW_coal : ∀ X ∈ π.parts, X ≠ W →
      (figThreeGraph m).IsRDCoalition (W : Set _) (X : Set _) := fun X hX hXW ↦ by
    obtain ⟨Y, hY, hcoal⟩ := (isRDPartition_iff _ π).mp hπ |>.1 X hX (hno_sing_rd X hX)
    rcases mem_two_of_isRD_figThreeGraph hcoal.isRestrainedDominatingSet_union with h2X | h2Y
    · exact absurd (π.eq_of_mem_parts hX hW h2X hwW) hXW
    · have hYW : Y = W := π.eq_of_mem_parts hY hW h2Y hwW
      rw [hYW] at hcoal; exact hcoal.symm
  have hno_three : ∀ X ∈ π.parts, X ≠ W → u ∈ W ∪ X → v ∈ W ∪ X →
      ∀ Y ∈ π.parts, Y ≠ W → Y ≠ X → False := fun X hX hXW h0 h1 Y hY hYW hYX ↦ by
    obtain ⟨y, hy⟩ := π.nonempty_of_mem_parts hY
    have hyW := Finset.disjoint_left.mp (π.disjoint hY hW hYW) hy
    have hy_not : y ∉ (W : Set _) ∪ (X : Set _) := fun h ↦
      h.elim hyW (Finset.disjoint_left.mp (π.disjoint hY hX hYX) hy)
    have hy_ge3 : 3 ≤ y.val := by
      have hy0 : y.val ≠ 0 := fun heq ↦ hy_not (by simpa [Fin.ext (heq.trans hu.symm)] using h0)
      have hy1 : y.val ≠ 1 := fun heq ↦ hy_not (by simpa [Fin.ext (heq.trans hv.symm)] using h1)
      have hy2 : y.val ≠ 2 := fun heq ↦ hyW (Fin.ext (heq.trans hw.symm) ▸ hwW)
      omega
    obtain ⟨z, hz, hadj⟩ := (hW_coal X hX hXW).isRestrainedDominatingSet_union.2 y hy_not
    rw [figThreeGraph_adj] at hadj
    rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hz01, _⟩
    · omega
    · omega
    · omega
    · rcases hz01 with hz0 | hz1
      · exact hz (by simpa [Fin.ext (hz0.trans hu.symm)] using h0)
      · exact hz (by simpa [Fin.ext (hz1.trans hv.symm)] using h1)
  have hW_erase : (π.parts.erase W).card + 1 = π.parts.card := Finset.card_erase_add_one hW
  by_cases huW : u ∈ W
  · by_cases hvW : v ∈ W
    · obtain ⟨X, hXe, Y, hYe, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < (π.parts.erase W).card)
      exact hno_three X (Finset.mem_erase.mp hXe).2 (Finset.mem_erase.mp hXe).1
        (Finset.mem_union_left _ huW) (Finset.mem_union_left _ hvW)
        Y (Finset.mem_erase.mp hYe).2 (Finset.mem_erase.mp hYe).1 hXY.symm
    · have hVpW : Vp ≠ W := fun heq ↦ hvW (heq ▸ hvVp)
      have hVp_erase := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hVpW, hVp⟩)
      obtain ⟨Y, hYe⟩ := Finset.card_pos.mp (by omega : 0 < ((π.parts.erase W).erase Vp).card)
      exact hno_three Vp hVp hVpW (Finset.mem_union_left _ huW) (Finset.mem_union_right _ hvVp)
        Y (Finset.mem_erase.mp (Finset.mem_erase.mp hYe).2).2
          (Finset.mem_erase.mp (Finset.mem_erase.mp hYe).2).1 (Finset.mem_erase.mp hYe).1
  · by_cases hvW : v ∈ W
    · have hUW : U ≠ W := fun heq ↦ huW (heq ▸ huU)
      have hU_erase := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hUW, hU⟩)
      obtain ⟨Y, hYe⟩ := Finset.card_pos.mp (by omega : 0 < ((π.parts.erase W).erase U).card)
      exact hno_three U hU hUW (Finset.mem_union_right _ huU) (Finset.mem_union_left _ hvW)
        Y (Finset.mem_erase.mp (Finset.mem_erase.mp hYe).2).2
          (Finset.mem_erase.mp (Finset.mem_erase.mp hYe).2).1 (Finset.mem_erase.mp hYe).1
    · have hUW : U ≠ W := fun heq ↦ huW (heq ▸ huU)
      have hVpW : Vp ≠ W := fun heq ↦ hvW (heq ▸ hvVp)
      have hU_erase := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hUW, hU⟩)
      have hVp_erase := Finset.pred_card_le_card_erase (s := (π.parts.erase W).erase U) (a := Vp)
      obtain ⟨X, hXe⟩ := Finset.card_pos.mp
        (by omega : 0 < (((π.parts.erase W).erase U).erase Vp).card)
      have hXVp := (Finset.mem_erase.mp hXe).1
      have hXU := (Finset.mem_erase.mp (Finset.mem_erase.mp hXe).2).1
      have hXW := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hXe).2).2).1
      have hX := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hXe).2).2).2
      have huX : u ∉ X := fun hmem ↦ Finset.disjoint_left.mp (π.disjoint hX hU hXU) hmem huU
      have hvX : v ∉ X := fun hmem ↦ Finset.disjoint_left.mp (π.disjoint hX hVp hXVp) hmem hvVp
      have hu_not : u ∉ (W : Set _) ∪ (X : Set _) := fun h ↦ h.elim huW huX
      have hv_not : v ∉ (W : Set _) ∪ (X : Set _) := fun h ↦ h.elim hvW hvX
      have hrd := (hW_coal X hX hXW).isRestrainedDominatingSet_union
      obtain ⟨z, hz, hadj⟩ := hrd.2 u hu_not; rw [figThreeGraph_adj] at hadj
      rcases hadj with ⟨_, hz2⟩ | ⟨_, _⟩ | ⟨_, hz3⟩ | ⟨_, hz3⟩
      · exact hz (Set.mem_union_left _ (Fin.ext (hz2.trans hw.symm) ▸ hwW))
      · omega
      · obtain ⟨y, hy, hadj_zy⟩ := hrd.1 z hz; rw [figThreeGraph_adj] at hadj_zy
        rcases hadj_zy with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hy01, _⟩
        · omega
        · omega
        · omega
        · rcases hy01 with hy0 | hy1
          · exact hu_not (Fin.ext (hy0.trans hu.symm) ▸ hy)
          · exact hv_not (Fin.ext (hy1.trans hv.symm) ▸ hy)
      · omega

private lemma exists_isRDPartition_figThreeGraph_aux {m : ℕ} (hm : 2 ≤ m) :
    ∃ π : Finpartition (Finset.univ : Finset (Fin (m + 3))),
      (figThreeGraph m).IsRDPartition π ∧ π.parts.card = 3 ∧
      (π.parts.filter fun A : Finset (Fin (m + 3)) ↦
        (figThreeGraph m).IsDominatingSet (A : Set (Fin (m + 3))) ∧
        ¬ (figThreeGraph m).IsRestrainedDominatingSet (A : Set (Fin (m + 3)))).card = 1 ∧
      Nonempty ((figThreeGraph m).restrainedCoalitionGraph π ≃g starGraph (0 : Fin 3)) := by
  let u : Fin (m + 3) := ⟨0, by omega⟩; let v : Fin (m + 3) := ⟨1, by omega⟩
  let w : Fin (m + 3) := ⟨2, by omega⟩; let x₀ : Fin (m + 3) := ⟨3, by omega⟩
  let x₁ : Fin (m + 3) := ⟨4, by omega⟩
  have hu : u.val = 0 := rfl; have hv : v.val = 1 := rfl; have hw : w.val = 2 := rfl
  have hx₀ : x₀.val = 3 := rfl; have hx₁ : x₁.val = 4 := rfl
  let V₁ : Finset (Fin (m + 3)) := {u, x₀}
  let V₂ : Finset (Fin (m + 3)) := {w}
  let V₃ : Finset (Fin (m + 3)) := Finset.univ \ (V₁ ∪ V₂)
  have h12disj : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    simp only [V₁, V₂, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    have := congrArg Fin.val hz2; rcases hz1 with h | h <;> have := congrArg Fin.val h <;> omega
  have hx₁V₃ : x₁ ∈ V₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
    simp only [V₁, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (h | h) | h <;> have := congrArg Fin.val h <;> omega⟩
  have hV₃ne : V₃ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨x₁, hx₁V₃⟩
  let π₁₂ : Finpartition (V₁ ∪ V₂) := (Finpartition.indiscrete (Finset.insert_ne_empty _ _)).extend
    (Finset.singleton_ne_empty _) h12disj rfl
  let π : Finpartition (Finset.univ : Finset (Fin (m + 3))) :=
    π₁₂.extend hV₃ne disjoint_sdiff_self_right (sup_sdiff_cancel_right (Finset.subset_univ _))
  have hparts : π.parts = {V₃, V₂, V₁} := by
    rw [Finpartition.extend_parts, Finpartition.extend_parts, Finpartition.indiscrete_parts]
  have hwV₂ : w ∈ V₂ := Finset.mem_singleton_self _
  have huV₁ : u ∈ V₁ := Finset.mem_insert_self _ _
  have hx₀V₁ : x₀ ∈ V₁ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h13 : V₃ ≠ V₂ := fun h ↦ (Finset.mem_sdiff.mp (h ▸ hwV₂)).2 (Finset.mem_union_right _ hwV₂)
  have h23 : V₂ ≠ V₁ := fun h ↦ Finset.disjoint_left.mp h12disj (h ▸ hwV₂) hwV₂
  have h12 : V₃ ≠ V₁ := fun h ↦ (Finset.mem_sdiff.mp (h ▸ huV₁)).2 (Finset.mem_union_left _ huV₁)
  have hcard3 : π.parts.card = 3 := by
    rw [hparts, Finset.card_insert_of_notMem (by simp [h13, h12]), Finset.card_pair h23]
  have hdomV₁ : (figThreeGraph m).IsDominatingSet (V₁ : Set (Fin (m + 3))) := fun a ha ↦ by
    simp only [V₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at ha
    have ha0 : a.val ≠ 0 := fun h ↦ ha.1 (Fin.ext (h.trans hu.symm))
    have ha3 : a.val ≠ 3 := fun h ↦ ha.2 (Fin.ext (h.trans hx₀.symm))
    rcases eq_or_ne a.val 1 with ha1 | ha1
    · exact ⟨x₀, by simp [V₁], by
        rw [figThreeGraph_adj]; right; right; left; exact ⟨Or.inr ha1, by rw [hx₀]⟩⟩
    · refine ⟨u, by simp [V₁], ?_⟩; rw [figThreeGraph_adj]
      rcases eq_or_ne a.val 2 with ha2 | ha2
      · right; left; exact ⟨ha2, hu⟩
      · right; right; right; exact ⟨Or.inl hu, by omega⟩
  have hnrV₁ : ¬ (figThreeGraph m).IsRestrainedDominatingSet (V₁ : Set (Fin (m + 3))) := by
    intro hrd
    obtain ⟨z, hz, hadj⟩ := hrd.2 w (fun h ↦ by
      simp only [V₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h
      rcases h with h | h <;> have := congrArg Fin.val h <;> omega)
    rw [figThreeGraph_adj] at hadj; have hz0 : z.val = 0 := by omega
    exact hz (Fin.ext (hz0.trans hu.symm) ▸ Finset.mem_coe.mpr huV₁)
  have hndomV₂ : ¬ (figThreeGraph m).IsDominatingSet (V₂ : Set (Fin (m + 3))) := fun hdom ↦ by
    obtain ⟨z, hz, hadj⟩ := hdom v (fun h ↦ by
      simp only [V₂, Finset.coe_singleton, Set.mem_singleton_iff] at h
      have := congrArg Fin.val h; omega)
    simp only [V₂, Finset.coe_singleton, Set.mem_singleton_iff] at hz
    subst hz; rw [figThreeGraph_adj] at hadj; omega
  have hndomV₃ : ¬ (figThreeGraph m).IsDominatingSet (V₃ : Set (Fin (m + 3))) := fun hdom ↦ by
    obtain ⟨z, hz, hadj⟩ := hdom w fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hwV₂)
    rw [figThreeGraph_adj] at hadj; have hz0 : z.val = 0 := by omega
    exact (Finset.mem_sdiff.mp hz).2
      (Finset.mem_union_left _ (Fin.ext (hz0.trans hu.symm) ▸ huV₁))
  have hnotV₁₂ : ∀ z : Fin (m + 3), z ∉ (V₁ : Set _) ∪ (V₂ : Set _) ↔ z ∈ V₃ := fun z ↦
    ⟨fun h ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using h⟩,
      fun h hmem ↦ (Finset.mem_sdiff.mp h).2 (by simpa using hmem)⟩
  have hvV₃ : v ∈ V₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
    simp only [V₁, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (h | h) | h <;> have := congrArg Fin.val h <;> omega⟩
  have hcoal12 : (figThreeGraph m).IsRDCoalition (V₁ : Set _) (V₂ : Set _) := by
    refine ⟨Finset.disjoint_coe.mpr h12disj, hnrV₁, fun h ↦ hndomV₂ h.isDominatingSet,
      hdomV₁.mono Set.subset_union_left, fun y hy ↦ ?_⟩
    have hy_not := (Finset.mem_sdiff.mp ((hnotV₁₂ y).mp hy)).2
    have hy0 : y.val ≠ 0 :=
      fun h ↦ hy_not (Finset.mem_union_left _ (Fin.ext (h.trans hu.symm) ▸ huV₁))
    have hy3 : y.val ≠ 3 :=
      fun h ↦ hy_not (Finset.mem_union_left _ (Fin.ext (h.trans hx₀.symm) ▸ hx₀V₁))
    have hy2 : y.val ≠ 2 :=
      fun h ↦ hy_not (Finset.mem_union_right _ (Fin.ext (h.trans hw.symm) ▸ hwV₂))
    rcases eq_or_ne y.val 1 with hy1 | hy1
    · exact ⟨x₁, (hnotV₁₂ x₁).mpr hx₁V₃, by
        rw [figThreeGraph_adj]; right; right; left; exact ⟨Or.inr hy1, by omega⟩⟩
    · exact ⟨v, (hnotV₁₂ v).mpr hvV₃, by
        rw [figThreeGraph_adj]; right; right; right; exact ⟨Or.inr hv, by omega⟩⟩
  have hcoal23 : (figThreeGraph m).IsRDCoalition (V₂ : Set _) (V₃ : Set _) := by
    have hV₁_of : ∀ y, y ∉ (V₂ : Set _) ∪ (V₃ : Set _) → y ∈ V₁ := fun y hy ↦ by_contra fun hy1 ↦
      hy (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
        (Finset.mem_union.mp h).elim hy1 (fun h2 ↦ hy (Or.inl h2))⟩))
    refine ⟨Finset.disjoint_coe.mpr (disjoint_sdiff_self_right.mono_left Finset.subset_union_right),
      fun h ↦ hndomV₂ h.isDominatingSet, fun h ↦ hndomV₃ h.isDominatingSet, fun y hy ↦ ?_,
      fun y hy ↦ ?_⟩
    · rcases Finset.mem_insert.mp (hV₁_of y hy) with rfl | hmem
      · exact ⟨w, Or.inl (by simp [V₂]), by rw [figThreeGraph_adj]; exact Or.inl ⟨hu, hw⟩⟩
      · rw [Finset.mem_singleton.mp hmem]
        exact ⟨v, Or.inr hvV₃, by
          rw [figThreeGraph_adj]; right; right; right; exact ⟨Or.inr hv, by omega⟩⟩
    · rcases Finset.mem_insert.mp (hV₁_of y hy) with rfl | hmem
      · refine ⟨x₀, fun h ↦ h.elim (fun h2 ↦ by
          rw [Finset.mem_coe, Finset.mem_singleton] at h2; have := congrArg Fin.val h2; omega)
          (fun h3 ↦ (Finset.mem_sdiff.mp h3).2 (Finset.mem_union_left _ hx₀V₁)), ?_⟩
        rw [figThreeGraph_adj]; right; right; left; exact ⟨Or.inl hu, by rw [hx₀]⟩
      · rw [Finset.mem_singleton.mp hmem]
        refine ⟨u, fun h ↦ h.elim (fun h2 ↦ by
          rw [Finset.mem_coe, Finset.mem_singleton] at h2; have := congrArg Fin.val h2; omega)
          (fun h3 ↦ (Finset.mem_sdiff.mp h3).2 (Finset.mem_union_left _ huV₁)), ?_⟩
        rw [figThreeGraph_adj]; right; right; right; exact ⟨Or.inl hu, by rw [hx₀]⟩
  have hπ : (figThreeGraph m).IsRDPartition π := by
    rw [isRDPartition_iff]; refine ⟨fun A hA _ ↦ ?_, fun A hA hrdA ↦ ?_⟩
    · rw [hparts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact ⟨V₂, by simp [hparts], hcoal23.symm⟩
      · exact ⟨V₁, by simp [hparts], hcoal12.symm⟩
      · exact ⟨V₂, by simp [hparts], hcoal12⟩
    · rw [hparts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact absurd hrdA.isDominatingSet hndomV₃
      · exact absurd hrdA.isDominatingSet hndomV₂
      · exact absurd hrdA hnrV₁
  have hfilt : (π.parts.filter fun A : Finset (Fin (m + 3)) ↦
      (figThreeGraph m).IsDominatingSet (A : Set _) ∧
      ¬ (figThreeGraph m).IsRestrainedDominatingSet (A : Set _)) = {V₁} := by
    ext A; simp only [Finset.mem_filter, hparts, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hA, hdA, _⟩ ↦ ?_, fun hA ↦ ?_⟩
    · rcases hA with rfl | rfl | rfl
      · exact absurd hdA hndomV₃
      · exact absurd hdA hndomV₂
      · rfl
    · subst hA; exact ⟨Or.inr (Or.inr rfl), hdomV₁, hnrV₁⟩
  have hfilt_card : (π.parts.filter fun A : Finset (Fin (m + 3)) ↦
      (figThreeGraph m).IsDominatingSet (A : Set _) ∧
      ¬ (figThreeGraph m).IsRestrainedDominatingSet (A : Set _)).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  obtain ⟨hpos, ⟨e⟩⟩ := restrainedCoalitionGraph_iso_starGraph_of_card_eq_one hπ hfilt_card
  let e_fin : starGraph (⟨0, hpos⟩ : Fin π.parts.card) ≃g starGraph (0 : Fin 3) :=
    { toEquiv := finCongr hcard3
      map_rel_iff' := by
        intro a b
        have hz : ∀ z : Fin π.parts.card,
            finCongr hcard3 z = 0 ↔ z = ⟨0, hpos⟩ := fun z ↦ by
          rw [Fin.ext_iff, Fin.ext_iff]; simp
        simp only [starGraph_adj, ne_eq, (finCongr hcard3).injective.ne_iff, hz] }
  exact ⟨π, hπ, hcard3, hfilt_card, ⟨e.trans e_fin⟩⟩

/-- For `2 ≤ m`, `figThreeGraph m` admits a `3`-part RD-partition whose restrained coalition graph
is isomorphic to the `3`-vertex star graph `starGraph 0`. -/
theorem exists_isRDPartition_figThreeGraph {m : ℕ} (hm : 2 ≤ m) :
    ∃ π : Finpartition (Finset.univ : Finset (Fin (m + 3))),
      (figThreeGraph m).IsRDPartition π ∧ π.parts.card = 3 ∧
      Nonempty ((figThreeGraph m).restrainedCoalitionGraph π ≃g starGraph (0 : Fin 3)) :=
  let ⟨π, hπ, hcard3, _, he⟩ := exists_isRDPartition_figThreeGraph_aux hm
  ⟨π, hπ, hcard3, he⟩

/-- Non-vacuity witness for
`Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_card_eq_one`: on
`Papers.arxiv_2512_11440.figThreeGraph 2`, there exists an RD-partition with a unique dominating
non-RD part. -/
theorem exists_isRDPartition_card_dominating_not_isRD_eq_one :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 5)),
      (figThreeGraph 2).IsRDPartition π ∧
      (π.parts.filter fun A : Finset (Fin 5) ↦
        (figThreeGraph 2).IsDominatingSet (A : Set (Fin 5)) ∧
        ¬ (figThreeGraph 2).IsRestrainedDominatingSet (A : Set (Fin 5))).card = 1 :=
  let ⟨π, hπ, _, hfilt, _⟩ := exists_isRDPartition_figThreeGraph_aux (m := 2) le_rfl
  ⟨π, hπ, hfilt⟩

/-- For `2 ≤ m`, the restrained coalition number of `figThreeGraph m` equals `3`. -/
theorem restrainedCoalitionNumber_figThreeGraph {m : ℕ} (hm : 2 ≤ m) :
    (figThreeGraph m).restrainedCoalitionNumber = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π, hπ, hcard⟩ :=
      (figThreeGraph m).exists_isRDPartition_card_eq_restrainedCoalitionNumber
    exact hcard ▸ figThreeGraph_rdPartition_card_le_three hπ
  · obtain ⟨π, hπ, hcard3, _⟩ := exists_isRDPartition_figThreeGraph hm
    calc 3 = π.parts.card := hcard3.symm
      _ ≤ (figThreeGraph m).restrainedCoalitionNumber :=
          card_le_restrainedCoalitionNumber_of_isRDPartition hπ

/-- The coalition number of the `3`-vertex path graph `P_3` equals `3`. -/
theorem coalitionNumber_pathGraph_three : (pathGraph 3).coalitionNumber = 3 := by
  refine le_antisymm ((pathGraph 3).coalitionNumber_le_card.trans_eq (by simp)) ?_
  have hpart :
      (pathGraph 3).IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) := by
    rw [isCoalitionPartition_iff]; refine ⟨fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have hex : ∀ x : Fin 3, ¬ (pathGraph 3).IsDominatingSet (({x} : Finset _) : Set _) →
          ∃ y : Fin 3, (pathGraph 3).IsCoalition (({x} : Finset _) : Set _)
            (({y} : Finset _) : Set _) := by decide
      obtain ⟨v, hv⟩ := hex u hnA
      exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, hv⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  simpa [Finpartition.card_bot] using card_le_coalitionNumber_of_isCoalitionPartition hpart

/-- The restrained coalition number of the `3`-vertex path graph `P_3` equals `2`. -/
theorem restrainedCoalitionNumber_pathGraph_three :
    (pathGraph 3).restrainedCoalitionNumber = 2 := by
  refine le_antisymm ?_ ((pathGraph 3).two_le_restrainedCoalitionNumber_of_two_le_card (by simp))
  obtain ⟨π, hπ, hcard⟩ := (pathGraph 3).exists_isRDPartition_card_eq_restrainedCoalitionNumber
  rw [← hcard]; by_contra hlt
  have h3 : π.parts.card = 3 := by
    have := π.card_parts_le_card.trans_eq (by simp : (Finset.univ : Finset (Fin 3)).card = 3)
    omega
  have hall1 : ∀ A ∈ π.parts, A.card = 1 := by
    by_contra hnot; push Not at hnot; obtain ⟨A, hA, hAne1⟩ := hnot
    have hAge2 : 2 ≤ A.card := by have := (π.nonempty_of_mem_parts hA).card_pos; omega
    have hsum := π.sum_card_parts
    rw [Finset.card_univ, Fintype.card_fin, ← Finset.add_sum_erase _ _ hA] at hsum
    have hpos : π.parts.card - 1 ≤ ∑ B ∈ π.parts.erase A, B.card := by
      calc π.parts.card - 1 = (π.parts.erase A).card := (Finset.card_erase_of_mem hA).symm
        _ = ∑ _ ∈ π.parts.erase A, 1 := by simp
        _ ≤ ∑ B ∈ π.parts.erase A, B.card := Finset.sum_le_sum fun B hB ↦
              (π.nonempty_of_mem_parts (Finset.mem_erase.mp hB).2).card_pos
    omega
  have hbot : π = ⊥ := by
    ext A; refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hall1 A hA)
      exact Finpartition.mem_bot_iff.mpr ⟨x, Finset.mem_univ x, hx.symm⟩
    · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have hx : {x} ⊆ π.part x := Finset.singleton_subset_iff.mpr (π.mem_part (Finset.mem_univ x))
      have hcard_eq : ({x} : Finset (Fin 3)).card = (π.part x).card := by
        rw [Finset.card_singleton, hall1 _ (π.part_mem.mpr (Finset.mem_univ x))]
      rw [Finset.eq_of_subset_of_card_le hx hcard_eq.ge]
      exact π.part_mem.mpr (Finset.mem_univ x)
  rw [hbot] at hπ
  have hnrd : ¬ (pathGraph 3).IsRestrainedDominatingSet (({0} : Finset (Fin 3)) : Set _) := by
    decide
  obtain ⟨B, hB, hcoal⟩ := (isRDPartition_iff _ _).mp hπ |>.1 {0}
    (Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩) hnrd
  obtain ⟨y, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
  have hno : ∀ a b : Fin 3, ¬ (pathGraph 3).IsRDCoalition
      (({a} : Finset _) : Set _) (({b} : Finset _) : Set _) := by decide
  exact hno 0 y hcoal

/-- For every `k : ℕ`, there exists a finite connected graph of order at least `2` with
$RC(G) \le C(G)$ and $C(G) - RC(G) = k$. -/
theorem exists_connected_coalitionNumber_sub_restrainedCoalitionNumber_eq (k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n ∧ G.Connected ∧
      G.restrainedCoalitionNumber ≤ G.coalitionNumber ∧
      G.coalitionNumber - G.restrainedCoalitionNumber = k := by
  rcases k with _ | _ | k'
  · refine ⟨2, ⊤, le_rfl, connected_top, ?_, ?_⟩
    · rw [restrainedCoalitionNumber_top_fin_two, coalitionNumber_top_fin_two]
    · rw [coalitionNumber_top_fin_two, restrainedCoalitionNumber_top_fin_two]
  · refine ⟨3, pathGraph 3, by omega, connected_pathGraph.mpr (by omega), ?_, ?_⟩
    · rw [restrainedCoalitionNumber_pathGraph_three, coalitionNumber_pathGraph_three]; omega
    · rw [coalitionNumber_pathGraph_three, restrainedCoalitionNumber_pathGraph_three]
  · refine ⟨k' + 2 + 3, figThreeGraph (k' + 2), by omega,
      connected_figThreeGraph (by omega), ?_, ?_⟩
    · rw [restrainedCoalitionNumber_figThreeGraph (by omega),
        coalitionNumber_figThreeGraph (by omega)]; omega
    · rw [coalitionNumber_figThreeGraph (by omega),
        restrainedCoalitionNumber_figThreeGraph (by omega)]; omega

end ArbitraryDifference

/-! ### 2. Upper Bound via Restrained Domination Number and Sharpness on $K_{r,s}$ -/

section RestrainedDominationBound

variable {V : Type*}

private lemma rc_le_card_sub_gamma_r_add_two_of_nonempty [Fintype V] (G : SimpleGraph V)
    (hne : Nonempty V) (hV : 2 ≤ Fintype.card V) (hγ : 2 ≤ G.restrainedDominationNumber) :
    G.restrainedCoalitionNumber ≤ Fintype.card V - G.restrainedDominationNumber + 2 := by
  classical
  have h2 : 2 ≤ G.restrainedCoalitionNumber := G.two_le_restrainedCoalitionNumber_of_two_le_card hV
  obtain ⟨π, hπ, hcard⟩ := G.exists_isRDPartition_card_eq_restrainedCoalitionNumber
  by_cases hlt : π.parts.card < 2
  · exact absurd (hcard ▸ h2) (by omega)
  · obtain ⟨v⟩ := hne
    let V₁ : Finset V := π.part v
    have hV₁ : V₁ ∈ π.parts := π.part_mem.mpr (Finset.mem_univ v)
    have hnr₁ : ¬ G.IsRestrainedDominatingSet (V₁ : Set V) := fun hrd ↦ by
      have hc1 : V₁.card = 1 := (isRDPartition_iff G π).mp hπ |>.2 V₁ hV₁ hrd
      have hle := (G.restrainedDominationNumber_le_of_isRestrainedDominatingSet hrd).trans_eq hc1
      omega
    obtain ⟨V₂, hV₂, hcoal⟩ := (isRDPartition_iff G π).mp hπ |>.1 V₁ hV₁ hnr₁
    have hneV : V₁ ≠ V₂ := fun heq ↦ hcoal.ne (by simp [heq])
    have hdisj : Disjoint V₁ V₂ := π.disjoint hV₁ hV₂ hneV
    have hrd₁₂ : G.IsRestrainedDominatingSet ((V₁ ∪ V₂ : Finset V) : Set V) := by
      simpa [Finset.coe_union] using hcoal.isRestrainedDominatingSet_union
    have hγ_le : G.restrainedDominationNumber ≤ V₁.card + V₂.card :=
      (G.restrainedDominationNumber_le_of_isRestrainedDominatingSet hrd₁₂).trans_eq
        (Finset.card_union_of_disjoint hdisj)
    have hV₂' : V₂ ∈ π.parts.erase V₁ := Finset.mem_erase.mpr ⟨hneV.symm, hV₂⟩
    let R := (π.parts.erase V₁).erase V₂
    have hsum : Fintype.card V = V₁.card + V₂.card + ∑ A ∈ R, A.card := by
      have hs := π.sum_card_parts; rw [Finset.card_univ] at hs
      rw [← hs, ← Finset.add_sum_erase _ _ hV₁, ← Finset.add_sum_erase _ _ hV₂']; abel
    have hR_le : R.card ≤ ∑ A ∈ R, A.card := by
      calc R.card = ∑ _ ∈ R, 1 := by simp
        _ ≤ ∑ A ∈ R, A.card := Finset.sum_le_sum fun A hA ↦
              (π.nonempty_of_mem_parts
                (Finset.erase_subset _ _ (Finset.erase_subset _ _ hA))).card_pos
    have hR_card : R.card + 2 = π.parts.card := by
      have hc1 := Finset.card_erase_add_one hV₁
      have hc2 := Finset.card_erase_add_one hV₂'
      dsimp only [R]; omega
    have hγ_le_card := G.restrainedDominationNumber_le_card
    omega

/-- For every finite graph `G` of order `n ≥ 2` with `γ_r(G) ≥ 2`, the restrained coalition number
satisfies $RC(G) \le n - \gamma_r(G) + 2$. -/
theorem restrainedCoalitionNumber_le_card_sub_restrainedDominationNumber_add_two [Fintype V]
    (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) (hγ : 2 ≤ G.restrainedDominationNumber) :
    G.restrainedCoalitionNumber ≤ Fintype.card V - G.restrainedDominationNumber + 2 :=
  rc_le_card_sub_gamma_r_add_two_of_nonempty G (Fintype.card_pos_iff.mp (by omega)) hV hγ

/-- Connected specialization: for every finite connected graph `G` of order `n ≥ 2` with
`γ_r(G) ≥ 2`, $RC(G) \le n - \gamma_r(G) + 2$. -/
theorem restrainedCoalitionNumber_le_card_sub_restrainedDominationNumber_add_two_of_connected
    [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) (hγ : 2 ≤ G.restrainedDominationNumber) :
    G.restrainedCoalitionNumber ≤ Fintype.card V - G.restrainedDominationNumber + 2 :=
  rc_le_card_sub_gamma_r_add_two_of_nonempty G hconn.nonempty hV hγ

private lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  let a₀ : Fin n := ⟨0, by omega⟩; let a₁ : Fin n := ⟨1, by omega⟩
  have ha₀ : a₀.val = 0 := rfl; have ha₁ : a₁.val = 1 := rfl
  by_cases hi : i.val = 0
  · exact ⟨a₁, fun h ↦ by have := congrArg Fin.val h; omega⟩
  · exact ⟨a₀, fun h ↦ by have := congrArg Fin.val h; omega⟩

/-- For `1 ≤ r` and `1 ≤ s`, the complete bipartite graph $K_{r,s}$ is connected. -/
theorem connected_completeBipartiteGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (completeBipartiteGraph (Fin r) (Fin s)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl ⟨0, by omega⟩, fun x ↦ ?_⟩
  rcases x with i | j
  · exact (show (completeBipartiteGraph (Fin r) (Fin s)).Adj
        (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) by simp).reachable.trans
      (show (completeBipartiteGraph (Fin r) (Fin s)).Adj
        (Sum.inr ⟨0, by omega⟩) (Sum.inl i) by simp).reachable
  · exact (show (completeBipartiteGraph (Fin r) (Fin s)).Adj
      (Sum.inl ⟨0, by omega⟩) (Sum.inr j) by simp).reachable

/-- For `2 ≤ r` and `2 ≤ s`, the restrained domination number of $K_{r,s}$ equals `2`. -/
theorem restrainedDominationNumber_completeBipartiteGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (completeBipartiteGraph (Fin r) (Fin s)).restrainedDominationNumber = 2 := by
  let K := completeBipartiteGraph (Fin r) (Fin s)
  have : Nonempty (Fin r ⊕ Fin s) := ⟨Sum.inl ⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · let a₀ : Fin r := ⟨0, by omega⟩; let b₀ : Fin s := ⟨0, by omega⟩
    let a₁ : Fin r := ⟨1, by omega⟩; let b₁ : Fin s := ⟨1, by omega⟩
    have ha₀ : a₀.val = 0 := rfl; have hb₀ : b₀.val = 0 := rfl
    have ha₁ : a₁.val = 1 := rfl; have hb₁ : b₁.val = 1 := rfl
    let D : Finset (Fin r ⊕ Fin s) := {Sum.inl a₀, Sum.inr b₀}
    have hDrd : K.IsRestrainedDominatingSet (D : Set (Fin r ⊕ Fin s)) := by
      refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
      · rcases x with _ | _
        · exact ⟨Sum.inr b₀, by simp [D], by simp [K]⟩
        · exact ⟨Sum.inl a₀, by simp [D], by simp [K]⟩
      · rcases x with _ | _
        · refine ⟨Sum.inr b₁, fun hmem ↦ ?_, by simp [K]⟩
          simp only [D, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact Sum.inr_ne_inl h
          · have := congrArg Fin.val (Sum.inr.inj h); omega
        · refine ⟨Sum.inl a₁, fun hmem ↦ ?_, by simp [K]⟩
          simp only [D, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · have := congrArg Fin.val (Sum.inl.inj h); omega
          · exact Sum.inl_ne_inr h
    exact (K.restrainedDominationNumber_le_of_isRestrainedDominatingSet hDrd).trans_eq
      (Finset.card_pair (by simp))
  · obtain ⟨D, hD, hcard⟩ := K.exists_isRestrainedDominatingSet_card_eq_restrainedDominationNumber
    rw [← hcard]; by_contra hlt
    have hpos : 0 < D.card := hcard ▸ K.one_le_restrainedDominationNumber_of_nonempty
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
    rcases x with i | j
    · obtain ⟨i', hi'⟩ := exists_ne_fin hr i
      obtain ⟨w, hw, hadj⟩ := hD.isDominatingSet (Sum.inl i') (by simpa [hx] using hi')
      rw [Finset.mem_coe, hx, Finset.mem_singleton] at hw; subst hw; simp [K] at hadj
    · obtain ⟨j', hj'⟩ := exists_ne_fin hs j
      obtain ⟨w, hw, hadj⟩ := hD.isDominatingSet (Sum.inr j') (by simpa [hx] using hj')
      rw [Finset.mem_coe, hx, Finset.mem_singleton] at hw; subst hw; simp [K] at hadj

private lemma not_isRD_singleton_completeBipartiteGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (x : Fin r ⊕ Fin s) :
    ¬ (completeBipartiteGraph (Fin r) (Fin s)).IsRestrainedDominatingSet ({x} : Set _) := by
  intro hrd
  let K := completeBipartiteGraph (Fin r) (Fin s)
  have hle : 2 ≤ ({x} : Finset (Fin r ⊕ Fin s)).card := by
    calc 2 = K.restrainedDominationNumber :=
            (restrainedDominationNumber_completeBipartiteGraph hr hs).symm
      _ ≤ ({x} : Finset (Fin r ⊕ Fin s)).card :=
            K.restrainedDominationNumber_le_of_isRestrainedDominatingSet (by simpa [K] using hrd)
  simp at hle

private lemma isRD_pair_inl_inr_completeBipartiteGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (i : Fin r) (j : Fin s) :
    (completeBipartiteGraph (Fin r) (Fin s)).IsRestrainedDominatingSet
      (({Sum.inl i, Sum.inr j} : Finset (Fin r ⊕ Fin s)) : Set _) := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rcases x with _ | _
    · exact ⟨Sum.inr j, by simp, by simp⟩
    · exact ⟨Sum.inl i, by simp, by simp⟩
  · rcases x with _ | _
    · obtain ⟨j', hj'⟩ := exists_ne_fin hs j; exact ⟨Sum.inr j', by simp [hj'], by simp⟩
    · obtain ⟨i', hi'⟩ := exists_ne_fin hr i; exact ⟨Sum.inl i', by simp [hi'], by simp⟩

/-- For `2 ≤ r` and `2 ≤ s`, the restrained coalition number of $K_{r,s}$ equals `r + s`. -/
theorem restrainedCoalitionNumber_completeBipartiteGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (completeBipartiteGraph (Fin r) (Fin s)).restrainedCoalitionNumber = r + s := by
  refine le_antisymm
    ((completeBipartiteGraph (Fin r) (Fin s)).restrainedCoalitionNumber_le_card.trans_eq (by simp))
    ?_
  have hpart : (completeBipartiteGraph (Fin r) (Fin s)).IsRDPartition
      (⊥ : Finpartition (Finset.univ : Finset (Fin r ⊕ Fin s))) := by
    rw [isRDPartition_iff]
    refine ⟨fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      rcases x with i | j
      · let y : Fin r ⊕ Fin s := Sum.inr ⟨0, by omega⟩
        refine ⟨{y}, Finpartition.mem_bot_iff.mpr ⟨y, Finset.mem_univ y, rfl⟩,
          by simp [y],
          by simpa using not_isRD_singleton_completeBipartiteGraph hr hs (Sum.inl i),
          by simpa using not_isRD_singleton_completeBipartiteGraph hr hs y, ?_⟩
        have hrd := isRD_pair_inl_inr_completeBipartiteGraph hr hs i ⟨0, by omega⟩
        rw [Finset.coe_insert, Finset.coe_singleton, ← Set.singleton_union] at hrd
        simpa [y] using hrd
      · let y : Fin r ⊕ Fin s := Sum.inl ⟨0, by omega⟩
        refine ⟨{y}, Finpartition.mem_bot_iff.mpr ⟨y, Finset.mem_univ y, rfl⟩,
          by simp [y],
          by simpa using not_isRD_singleton_completeBipartiteGraph hr hs (Sum.inr j),
          by simpa using not_isRD_singleton_completeBipartiteGraph hr hs y, ?_⟩
        have hrd := isRD_pair_inl_inr_completeBipartiteGraph hr hs ⟨0, by omega⟩ j
        rw [Finset.coe_insert, Finset.coe_singleton, ← Set.singleton_union, Set.union_comm] at hrd
        simpa [y] using hrd
    · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  simpa [Finpartition.card_bot] using
    card_le_restrainedCoalitionNumber_of_isRDPartition hpart

/-- Sharpness on $K_{r,s}$ ($r, s \ge 2$): $RC(K_{r,s}) = |V(K_{r,s})| - \gamma_r(K_{r,s}) + 2$. -/
theorem restrainedCoalitionNumber_completeBipartiteGraph_eq_bound {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (completeBipartiteGraph (Fin r) (Fin s)).restrainedCoalitionNumber =
      Fintype.card (Fin r ⊕ Fin s) -
        (completeBipartiteGraph (Fin r) (Fin s)).restrainedDominationNumber + 2 := by
  rw [restrainedCoalitionNumber_completeBipartiteGraph hr hs,
    restrainedDominationNumber_completeBipartiteGraph hr hs,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

end RestrainedDominationBound

end Papers.arxiv_2512_11440
