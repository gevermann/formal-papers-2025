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

public import Papers.arxiv_2502_00667.MinimumElements

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
import Mathlib.Tactic.FinCases
import Papers.arxiv_2502_00667.SpidersAndCycles

/-!
# Classification of Immediate Successors Above $\{K_{1,3}, K_{1,3}^+\}$: Parts (1), (3), and (4)

Formalizes the structural helpers and parts (1), (3), and (4) of Theorem `\ref{next_minimum}`
(`arXiv:2502.00667`, Section 5, lines 2168–2255 and 2325–2414):
- **Theorem `\ref{next_minimum}` (1)**: every $H \in \mathcal{H} \setminus \{K_{1,3}, K_{1,3}^+\}$
  satisfies $K_{1,4} \le H$, $P_5 \le H$, or $C_3 \le H$
  (`rainbowPreorder_starFour_or_pathFive_or_cycleThree`);
- **Theorem `\ref{next_minimum}` (3)**: if $H \in \mathcal{H} \setminus \{K_{1,3}, K_{1,3}^+\}$
  satisfies $H \le C_3$, then $H \simeq C_3$
  (`iso_cycleGraph_three_of_rainbowPreorder_cycleGraph_three`);
- **Theorem `\ref{next_minimum}` (4)**: if $H \in \mathcal{H} \setminus \{K_{1,3}, K_{1,3}^+\}$
  satisfies $H \le K_{1,4}$, then $H \simeq K_{1,4}$ or $H \simeq K_{1,4}^+$
  (`iso_starGraph_four_or_subdividedStar_four_of_rainbowPreorder`).

Part (2) (`iso_pathGraph_five_of_rainbowPreorder_pathGraph_five`) lives in
`Papers.arxiv_2502_00667.NextMinimumPathFive`, and the full covering characterization of
$\{K_{1,3}, K_{1,3}^+\}$ in `HClass` lives in `Papers.arxiv_2502_00667.StarsAndCovers`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00667.rainbowPreorder_starFour_or_pathFive_or_cycleThree`
- `Papers.arxiv_2502_00667.iso_cycleGraph_three_of_rainbowPreorder_cycleGraph_three`
- `Papers.arxiv_2502_00667.iso_starGraph_four_or_subdividedStar_four_of_rainbowPreorder`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Section 5
(Theorem `\label{next_minimum}` parts (1), (3), and (4) at L2168–2255 and L2325–2414).

## Formalization Notes

1. At L2330 in the proof of Theorem `\ref{next_minimum}` (3), the paper invokes
   Theorem `\ref{clms}` with $H_2 = C_3$ ($|V(C_3)| = 3 < 4$, outside the $|V(H_2)| \ge 4$
   hypothesis); `iso_cycleGraph_three_of_rainbowPreorder_cycleGraph_three` instead uses the directly
   proved `not_rainbowPreorder_of_isStrictSubgraph_cycleGraph_three`.
2. Minor non-false typographical slips in the source prose: L2368 cites Theorem `\ref{invariants}`
   (4) instead of (3) for $\Delta(H) \le 3$, and L2376 writes $K_{3,1}^+$ for $K_{1,3}^+$.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

/-! ### 1. Structural and Coloring Helpers -/

private lemma topGet_comm {V K : Type*} (C : TopEdgeLabeling V K) {u v : V}
    (huv : u ≠ v) (hvu : v ≠ u) : C.get u v huv = C.get v u hvu :=
  congrArg C (Subtype.ext Sym2.eq_swap)

/-- A 3-edge embedding into a complete edge-labeled graph with pairwise distinct edge colors is
rainbow. -/
lemma isRainbowCopy_of_three_edges {W V K : Type*} {H : SimpleGraph W}
    (C : TopEdgeLabeling V K) (g : Copy H (⊤ : SimpleGraph V))
    {s₁ s₂ s₃ : Sym2 W} {c₁ c₂ c₃ : K}
    (hval : ∀ e : H.edgeSet, (e.1 = s₁ ∧ EdgeLabeling.pullback C g.toHom e = c₁) ∨
      (e.1 = s₂ ∧ EdgeLabeling.pullback C g.toHom e = c₂) ∨
      (e.1 = s₃ ∧ EdgeLabeling.pullback C g.toHom e = c₃))
    (hne12 : c₁ ≠ c₂) (hne13 : c₁ ≠ c₃) (hne23 : c₂ ≠ c₃) : C.IsRainbowGraphCopy g := by
  intro e₁ e₂ heq
  rcases hval e₁ with ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ <;>
    rcases hval e₂ with ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ <;>
    rw [hd₁, hd₂] at heq
  all_goals first
    | exact Subtype.ext (hs₁.trans hs₂.symm)
    | exact absurd heq hne12 | exact absurd heq hne12.symm
    | exact absurd heq hne13 | exact absurd heq hne13.symm
    | exact absurd heq hne23 | exact absurd heq hne23.symm

/-- A 4-edge embedding into a complete edge-labeled graph with pairwise distinct edge colors is
rainbow. -/
lemma isRainbowCopy_of_four_edges {W V K : Type*} {H : SimpleGraph W}
    (C : TopEdgeLabeling V K) (g : Copy H (⊤ : SimpleGraph V))
    {s₁ s₂ s₃ s₄ : Sym2 W} {c₁ c₂ c₃ c₄ : K}
    (hval : ∀ e : H.edgeSet, (e.1 = s₁ ∧ EdgeLabeling.pullback C g.toHom e = c₁) ∨
      (e.1 = s₂ ∧ EdgeLabeling.pullback C g.toHom e = c₂) ∨
      (e.1 = s₃ ∧ EdgeLabeling.pullback C g.toHom e = c₃) ∨
      (e.1 = s₄ ∧ EdgeLabeling.pullback C g.toHom e = c₄))
    (hne12 : c₁ ≠ c₂) (hne13 : c₁ ≠ c₃) (hne14 : c₁ ≠ c₄)
    (hne23 : c₂ ≠ c₃) (hne24 : c₂ ≠ c₄) (hne34 : c₃ ≠ c₄) : C.IsRainbowGraphCopy g := by
  intro e₁ e₂ heq
  rcases hval e₁ with ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ <;>
    rcases hval e₂ with ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ <;>
    rw [hd₁, hd₂] at heq
  all_goals first
    | exact Subtype.ext (hs₁.trans hs₂.symm)
    | exact absurd heq hne12 | exact absurd heq hne12.symm
    | exact absurd heq hne13 | exact absurd heq hne13.symm
    | exact absurd heq hne14 | exact absurd heq hne14.symm
    | exact absurd heq hne23 | exact absurd heq hne23.symm
    | exact absurd heq hne24 | exact absurd heq hne24.symm
    | exact absurd heq hne34 | exact absurd heq hne34.symm

private lemma exists_adj_outside_finset {W : Type*} {H : SimpleGraph W} (hconn : H.Connected)
    (S : Finset W) {u₀ w₀ : W} (hu : u₀ ∈ S) (hw : w₀ ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
  obtain ⟨p⟩ := hconn.preconnected u₀ w₀
  have aux : ∀ {a b : W} (q : H.Walk a b), a ∈ S → b ∉ S →
      ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a x _ hax _ ih =>
      intro ha hb
      by_cases hx : x ∈ S
      · exact ih hx hb
      · exact ⟨a, ha, x, hx, hax⟩
  exact aux p hu hw

private lemma maxDegree_subdividedStar {k : ℕ} (hk : 2 ≤ k) :
    (subdividedStar k).maxDegree = k := by
  refine le_antisymm ?_ ?_
  · refine (subdividedStar k).maxDegree_le_of_forall_degree_le k fun v ↦ ?_
    rcases v with _ | ⟨i, j⟩
    · rw [SimpleGraph.degree_spiderGraph_none (fun i ↦ by split_ifs <;> omega), Fintype.card_fin]
    · rw [SimpleGraph.degree_spiderGraph_some]
      by_cases h : j.val + 1 = (if i.val = 0 then 2 else 1) <;> simp [h] <;> omega
  · have hdeg : (subdividedStar k).degree none = k := by
      rw [SimpleGraph.degree_spiderGraph_none (fun i ↦ by split_ifs <;> omega), Fintype.card_fin]
    exact hdeg.ge.trans ((subdividedStar k).degree_le_maxDegree none)

/-- Maximum degree of the star $K_{1,k}$ for $k \ge 1$. -/
lemma maxDegree_starGraph_center_zero {k : ℕ} (hk : 1 ≤ k) :
    (starGraph (0 : Fin (k + 1))).maxDegree = k := by
  refine le_antisymm ?_ ?_
  · refine (starGraph (0 : Fin (k + 1))).maxDegree_le_of_forall_degree_le k fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv; rw [degree_starGraph_center, Fintype.card_fin]; omega
    · rw [degree_starGraph_of_ne_center hv]; exact hk
  · have h0 : (starGraph (0 : Fin (k + 1))).degree 0 = k := by
      rw [degree_starGraph_center, Fintype.card_fin]; omega
    exact h0.ge.trans ((starGraph (0 : Fin (k + 1))).degree_le_maxDegree 0)

private lemma iso_starGraph_three_of_subset {W : Type*} [Finite W] {H : SimpleGraph W}
    {v₁ v₂ v₃ v₄ : W}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (ha12 : H.Adj v₁ v₂) (ha13 : H.Adj v₁ v₃) (ha14 : H.Adj v₁ v₄)
    (hni23 : ¬ H.Adj v₂ v₃) (hni24 : ¬ H.Adj v₂ v₄) (hni34 : ¬ H.Adj v₃ v₄)
    (hsub : ∀ w : W, w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄) :
    Nonempty (H ≃g starGraph (0 : Fin 4)) := by
  classical
  have := Fintype.ofFinite W
  let f : Fin 4 → W := ![v₁, v₂, v₃, v₄]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  have hf_surj : Function.Surjective f := fun w ↦ by
    rcases hsub w with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  let g : Copy (starGraph (0 : Fin 4)) H :=
    ⟨⟨f, fun {i j} hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | exact ha12 | exact ha12.symm |
          exact ha13 | exact ha13.symm | exact ha14 | exact ha14.symm⟩, hf_inj⟩
  have hV : Fintype.card (Fin 4) = Fintype.card W :=
    Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
  have hE_sub : H.edgeFinset ⊆ {s(v₁, v₂), s(v₁, v₃), s(v₁, v₄)} := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset] at he
    have ha := hsub a; have hb := hsub b
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb] at he ⊢
    all_goals first
      | exact absurd he (H.loopless.irrefl _)
      | exact absurd he hni23 | exact absurd he.symm hni23
      | exact absurd he hni24 | exact absurd he.symm hni24
      | exact absurd he hni34 | exact absurd he.symm hni34
      | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
      | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
      | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
  have hE_le : H.edgeFinset.card ≤ 3 :=
    (Finset.card_le_card hE_sub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_le_two 1))
  have hstar_E : (starGraph (0 : Fin 4)).edgeFinset.card = 3 := by decide
  have hle_inj : 3 ≤ H.edgeFinset.card := by
    rw [← hstar_E, ← (starGraph (0 : Fin 4)).card_edgeSet, ← H.card_edgeSet]
    exact Fintype.card_le_of_injective g.mapEdgeSet g.mapEdgeSet.injective
  exact ⟨(isoOfCopyEdgeFinsetCardEq g hV (by omega)).symm⟩

private lemma iso_subdividedStar_three_of_subset {W : Type*} [Finite W] {H : SimpleGraph W}
    {v₁ v₂ v₃ v₄ v₅ : W}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (ha12 : H.Adj v₁ v₂) (ha13 : H.Adj v₁ v₃) (ha14 : H.Adj v₁ v₄) (ha25 : H.Adj v₂ v₅)
    (hni15 : ¬ H.Adj v₁ v₅) (hni23 : ¬ H.Adj v₂ v₃) (hni24 : ¬ H.Adj v₂ v₄)
    (hni34 : ¬ H.Adj v₃ v₄) (hni35 : ¬ H.Adj v₃ v₅) (hni45 : ¬ H.Adj v₄ v₅)
    (hsub : ∀ w : W, w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄ ∨ w = v₅) :
    Nonempty (H ≃g subdividedStar 3) := by
  classical
  have := Fintype.ofFinite W
  let f : Fin 5 → W := ![v₁, v₂, v₃, v₄, v₅]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  have hf_surj : Function.Surjective f := fun w ↦ by
    rcases hsub w with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  let u : Fin 3 → W := ![v₂, v₃, v₄]
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [u, Ne.symm]
  have hur : ∀ i : Fin 3, u i ≠ v₁ := fun i ↦ by
    fin_cases i <;> simp [u, h12.symm, h13.symm, h14.symm]
  have hwu : ∀ i : Fin 3, v₅ ≠ u i := fun i ↦ by
    fin_cases i <;> simp [u, h25.symm, h35.symm, h45.symm]
  have her : ∀ i : Fin 3, H.Adj v₁ (u i) := fun i ↦ by
    fin_cases i <;> simp [u, ha12, ha13, ha14]
  let g : Copy (subdividedStar 3) H :=
    copySubdividedStar (k := 3) (by omega) hu_inj hur h15.symm hwu her (by simpa [u] using ha25)
  have hW5 : Fintype.card (Fin 5) = Fintype.card W := Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
  have hV : Fintype.card (Option (Σ i : Fin 3, Fin (if i.val = 0 then 2 else 1))) =
      Fintype.card W := by
    rw [card_verts_subdividedStar (by omega), ← hW5, Fintype.card_fin]
  have hE_sub : H.edgeFinset ⊆ {s(v₁, v₂), s(v₁, v₃), s(v₁, v₄), s(v₂, v₅)} := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset] at he
    have ha := hsub a; have hb := hsub b
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ha with ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb <;>
      rw [ha, hb] at he ⊢
    all_goals first
      | exact absurd he (H.loopless.irrefl _)
      | exact absurd he hni15 | exact absurd he.symm hni15
      | exact absurd he hni23 | exact absurd he.symm hni23
      | exact absurd he hni24 | exact absurd he.symm hni24
      | exact absurd he hni34 | exact absurd he.symm hni34
      | exact absurd he hni35 | exact absurd he.symm hni35
      | exact absurd he hni45 | exact absurd he.symm hni45
      | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
      | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
      | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      | exact Or.inr (Or.inr (Or.inr rfl)) | exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
  have hE_le : H.edgeFinset.card ≤ 4 :=
    (Finset.card_le_card hE_sub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right Finset.card_le_two 1)) 1))
  have hsub_E : (subdividedStar 3).edgeFinset.card = 4 := card_edgeFinset_subdividedStar (by omega)
  have hle_inj : 4 ≤ H.edgeFinset.card := by
    rw [← hsub_E, ← (subdividedStar 3).card_edgeSet, ← H.card_edgeSet]
    exact Fintype.card_le_of_injective g.mapEdgeSet g.mapEdgeSet.injective
  exact ⟨(isoOfCopyEdgeFinsetCardEq g hV (by omega)).symm⟩

/-- Every tree in $\mathcal{H}$ not isomorphic to $K_{1,3}$ has at least $5$ vertices. -/
lemma five_le_card_of_isInFamilyH_of_isTree_of_not_starThree {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : IsInFamilyH H) (hT : H.IsTree)
    (hne1 : IsEmpty (H ≃g starGraph (0 : Fin 4))) : 5 ≤ Fintype.card W := by
  classical
  by_contra hlt
  have h4 := four_le_card_of_isInFamilyH_of_isTree hH hT
  have hc4 : Fintype.card W = 4 := by omega
  by_cases h3 : 3 ≤ H.maxDegree
  · obtain ⟨g⟩ := starGraph_isContained_of_le_maxDegree hT.connected.nonempty h3
    have hE_H : H.edgeFinset.card = 3 := by have h := hT.card_edgeFinset; omega
    have hE_S : (starGraph (0 : Fin 4)).edgeFinset.card = 3 := by decide
    exact hne1.false (isoOfCopyEdgeFinsetCardEq g (by rw [Fintype.card_fin, hc4])
      (hE_S.trans hE_H.symm)).symm
  · have hdeg2 : ∀ w : W, H.degree w ≤ 2 := fun w ↦ (H.degree_le_maxDegree w).trans (by omega)
    rcases hT.connected.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg2 with
      hpath | ⟨h3', ⟨e⟩⟩
    · obtain ⟨e⟩ := hpath
      exact ((isInFamilyH_iff.mp hH).2 4 (by omega) (by omega)).false (hc4 ▸ e)
    · exact not_isAcyclic_cycleGraph h3' fun _ c hc ↦ hT.isAcyclic (c.map e.symm.toHom)
        (hc.map e.symm.injective)

/-! ### 2. `Theorem \ref{next_minimum}` Part (1) -/

private lemma next_minimum_part1_branch {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected)
    (hne2 : IsEmpty (H ≃g subdividedStar 3))
    (hnP5 : ¬ RainbowPreorder (pathGraph 5) H)
    {v₁ v₂ v₃ v₄ v₅ : W}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (hadj1 : ∀ w : W, H.Adj v₁ w ↔ w = v₂ ∨ w = v₃ ∨ w = v₄)
    (ha12 : H.Adj v₁ v₂) (ha13 : H.Adj v₁ v₃) (ha14 : H.Adj v₁ v₄) (ha25 : H.Adj v₂ v₅)
    (hni23 : ¬ H.Adj v₂ v₃) (hni24 : ¬ H.Adj v₂ v₄) (hni34 : ¬ H.Adj v₃ v₄) : False := by
  classical
  have := Fintype.ofFinite W
  have hni15 : ¬ H.Adj v₁ v₅ := fun ha ↦ by
    rcases (hadj1 v₅).mp ha with rfl | rfl | rfl
    · exact h25 rfl
    · exact h35 rfl
    · exact h45 rfl
  have not_c4 : ¬ (cycleGraph 4 ⊑ H) := fun hsub ↦
    hnP5 (rainbowPreorder_pathGraph_five_cycleGraph_four.trans
      (RainbowPreorder.of_isContained hsub))
  have hni35 : ¬ H.Adj v₃ v₅ := fun ha ↦ not_c4 ⟨{
    toHom := {
      toFun := ![v₁, v₂, v₅, v₃]
      map_rel' := by
        intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | exact ha12 | exact ha12.symm |
            exact ha25 | exact ha25.symm | exact ha.symm | exact ha |
            exact ha13.symm | exact ha13 }
    injective' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm] }⟩
  have hni45 : ¬ H.Adj v₄ v₅ := fun ha ↦ not_c4 ⟨{
    toHom := {
      toFun := ![v₁, v₂, v₅, v₄]
      map_rel' := by
        intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | exact ha12 | exact ha12.symm |
            exact ha25 | exact ha25.symm | exact ha.symm | exact ha |
            exact ha14.symm | exact ha14 }
    injective' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm] }⟩
  let S' : Finset W := {v₁, v₂, v₃, v₄, v₅}
  have hex6 : ∃ w : W, w ∉ S' := by
    by_contra hall; push Not at hall
    have hall' : ∀ w : W, w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄ ∨ w = v₅ :=
      fun w ↦ by simpa [S'] using hall w
    exact hne2.false (iso_subdividedStar_three_of_subset h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      ha12 ha13 ha14 ha25 hni15 hni23 hni24 hni34 hni35 hni45 hall').some
  obtain ⟨w₀, hw₀⟩ := hex6
  obtain ⟨u, huS, v₆, hv₆, hauv⟩ :=
    exists_adj_outside_finset hconn S' (u₀ := v₁) (by simp [S']) hw₀
  have h16 : v₁ ≠ v₆ := fun h ↦ hv₆ (h ▸ by simp [S'])
  have h26 : v₂ ≠ v₆ := fun h ↦ hv₆ (h ▸ by simp [S'])
  have h36 : v₃ ≠ v₆ := fun h ↦ hv₆ (h ▸ by simp [S'])
  have h46 : v₄ ≠ v₆ := fun h ↦ hv₆ (h ▸ by simp [S'])
  have h56 : v₅ ≠ v₆ := fun h ↦ hv₆ (h ▸ by simp [S'])
  simp only [S', Finset.mem_insert, Finset.mem_singleton] at huS
  have mkP5 : ∀ {a b c d e : W}, a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
      c ≠ d → c ≠ e → d ≠ e → H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d e → False :=
    fun {a b c d e} hab hac had hae hbc hbd hbe hcd hce hde eab ebc ecd ede ↦
      hnP5 (RainbowPreorder.of_isContained ⟨{
        toHom := {
          toFun := ![a, b, c, d, e]
          map_rel' := by
            intro i j hij; fin_cases i <;> fin_cases j <;>
              first | exact absurd hij (by decide) | exact eab | exact eab.symm |
                exact ebc | exact ebc.symm | exact ecd | exact ecd.symm |
                exact ede | exact ede.symm }
        injective' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm] }⟩)
  rcases huS with hu1 | hu2 | hu3 | hu4 | hu5
  · rw [hu1] at hauv
    rcases (hadj1 v₆).mp hauv with rfl | rfl | rfl <;> contradiction
  · rw [hu2] at hauv
    exact hnP5 (rainbowPreorder_pathGraph_five_barbellGraph.trans (RainbowPreorder.of_isContained
      ⟨copyBarbellGraph h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
        ha12 ha13 ha14 ha25 hauv⟩))
  · rw [hu3] at hauv
    exact mkP5 h25.symm h15.symm h35.symm h56 h12.symm h23 h26 h13 h16 h36
      ha25.symm ha12.symm ha13 hauv
  · rw [hu4] at hauv
    exact mkP5 h25.symm h15.symm h45.symm h56 h12.symm h24 h26 h14 h16 h46
      ha25.symm ha12.symm ha14 hauv
  · rw [hu5] at hauv
    exact mkP5 h13.symm h23.symm h35 h36 h12 h15 h16 h25 h26 h56
      ha13.symm ha12 ha25 hauv

/-- Every graph $H \in \mathcal{H} \setminus \{K_{1,3}, K_{1,3}^+\}$ satisfies
$K_{1,4} \le H$, $P_5 \le H$, or $C_3 \le H$ in the rainbow-forbidden preorder. -/
theorem rainbowPreorder_starFour_or_pathFive_or_cycleThree {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : IsInFamilyH H)
    (hne1 : IsEmpty (H ≃g starGraph (0 : Fin 4)))
    (hne2 : IsEmpty (H ≃g subdividedStar 3)) :
    RainbowPreorder (starGraph (0 : Fin 5)) H ∨
    RainbowPreorder (pathGraph 5) H ∨
    RainbowPreorder (cycleGraph 3) H := by
  classical
  have := Fintype.ofFinite W
  by_contra hnone; push Not at hnone
  obtain ⟨hnStar, hnP5, hnC3⟩ := hnone
  have hH_conn := (isInFamilyH_iff.mp hH).1
  have hH_np := (isInFamilyH_iff.mp hH).2
  have hmax3 : H.maxDegree ≤ 3 := by
    by_contra h4
    exact hnStar (RainbowPreorder.of_isContained
      (starGraph_isContained_of_le_maxDegree hH_conn.nonempty (by omega)))
  have hmax_eq3 : H.maxDegree = 3 := by
    by_contra hne3
    have hdeg2 : ∀ w : W, H.degree w ≤ 2 := fun w ↦ (H.degree_le_maxDegree w).trans (by omega)
    rcases hH_conn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg2 with
      hpath | ⟨hcard3, hcyc⟩
    · obtain ⟨e⟩ := hpath
      have h5 : 5 ≤ Fintype.card W := by
        by_contra hlt
        have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hH_conn.nonempty
        exact (hH_np (Fintype.card W) hpos (by omega)).false e
      exact hnP5 (RainbowPreorder.of_isContained
        ((pathGraph_isContained_of_le h5).trans ⟨e.symm.toCopy⟩))
    · obtain ⟨e⟩ := hcyc
      rcases eq_or_lt_of_le hcard3 with h3 | h4
      · exact hnC3 (RainbowPreorder.of_isContained ⟨(h3 ▸ e.symm).toCopy⟩)
      · rcases eq_or_lt_of_le (by omega : 4 ≤ Fintype.card W) with h4eq | h5
        · exact hnP5 (rainbowPreorder_pathGraph_five_cycleGraph_four.trans
            (RainbowPreorder.of_isContained ⟨(h4eq.symm ▸ e.symm).toCopy⟩))
        · exact hnP5 (RainbowPreorder.of_isContained
            (((pathGraph_isContained_cycleGraph h5 hcard3).trans ⟨e.symm.toCopy⟩)))
  have : Nonempty W := hH_conn.nonempty
  obtain ⟨v₁, hv₁_max⟩ := H.exists_maximal_degree_vertex
  have hcard_nbr : (H.neighborFinset v₁).card = 3 := by
    rw [card_neighborFinset_eq_degree, ← hv₁_max, hmax_eq3]
  obtain ⟨v₂, v₃, v₄, h23, h24, h34, hnbr1⟩ := Finset.card_eq_three.mp hcard_nbr
  have ha12 : H.Adj v₁ v₂ := (mem_neighborFinset H v₁ v₂).mp (by simp [hnbr1])
  have ha13 : H.Adj v₁ v₃ := (mem_neighborFinset H v₁ v₃).mp (by simp [hnbr1])
  have ha14 : H.Adj v₁ v₄ := (mem_neighborFinset H v₁ v₄).mp (by simp [hnbr1])
  have h12 := ha12.ne; have h13 := ha13.ne; have h14 := ha14.ne
  have no_tri : ∀ {a b : W}, a ≠ b → H.Adj v₁ a → H.Adj v₁ b → ¬ H.Adj a b :=
    fun {a b} hab ha1a ha1b haab ↦ hnC3 (RainbowPreorder.of_isContained ⟨{
      toHom := {
        toFun := ![v₁, a, b]
        map_rel' := by
          intro i j hij; fin_cases i <;> fin_cases j <;>
            first | exact absurd hij (by decide) | exact ha1a | exact ha1a.symm |
              exact ha1b | exact ha1b.symm | exact haab | exact haab.symm }
      injective' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp_all [ha1a.ne, ha1a.ne.symm, ha1b.ne, ha1b.ne.symm, hab.symm] }⟩)
  have hni23 := no_tri h23 ha12 ha13
  have hni24 := no_tri h24 ha12 ha14
  have hni34 := no_tri h34 ha13 ha14
  let S : Finset W := {v₁, v₂, v₃, v₄}
  have hex5 : ∃ w : W, w ∉ S := by
    by_contra hall; push Not at hall
    have hall' : ∀ w : W, w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄ := fun w ↦ by simpa [S] using hall w
    exact hne1.false (iso_starGraph_three_of_subset h12 h13 h14 h23 h24 h34
      ha12 ha13 ha14 hni23 hni24 hni34 hall').some
  obtain ⟨w₀, hw₀⟩ := hex5
  obtain ⟨u, huS, v₅, hv₅, hauv⟩ :=
    exists_adj_outside_finset hH_conn S (u₀ := v₁) (by simp [S]) hw₀
  have h15 : v₁ ≠ v₅ := fun h ↦ hv₅ (h ▸ by simp [S])
  have h25 : v₂ ≠ v₅ := fun h ↦ hv₅ (h ▸ by simp [S])
  have h35 : v₃ ≠ v₅ := fun h ↦ hv₅ (h ▸ by simp [S])
  have h45 : v₄ ≠ v₅ := fun h ↦ hv₅ (h ▸ by simp [S])
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
  rcases huS with hu1 | hu2 | hu3 | hu4
  · rw [hu1] at hauv
    have hm : v₅ ∈ H.neighborFinset v₁ := (mem_neighborFinset H v₁ v₅).mpr hauv
    rw [hnbr1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> contradiction
  · rw [hu2] at hauv
    exact next_minimum_part1_branch hH_conn hne2 hnP5
      h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      (fun w ↦ by rw [← mem_neighborFinset, hnbr1]; simp)
      ha12 ha13 ha14 hauv hni23 hni24 hni34
  · rw [hu3] at hauv
    exact next_minimum_part1_branch hH_conn hne2 hnP5
      h13 h12 h14 h15 h23.symm h34 h35 h24 h25 h45
      (fun w ↦ by rw [← mem_neighborFinset, hnbr1]; simp [or_left_comm])
      ha13 ha12 ha14 hauv (fun h ↦ hni23 h.symm) hni34 hni24
  · rw [hu4] at hauv
    exact next_minimum_part1_branch hH_conn hne2 hnP5
      h14 h12 h13 h15 h24.symm h34.symm h45 h23 h25 h35
      (fun w ↦ by
        rw [← mem_neighborFinset, hnbr1]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto)
      ha14 ha12 ha13 hauv (fun h ↦ hni24 h.symm) (fun h ↦ hni34 h.symm) hni23

/-! ### 3. `Theorem \ref{next_minimum}` Part (3) and Part (4) -/

/-- If $H \in \mathcal{H} \setminus \{K_{1,3}, K_{1,3}^+\}$ satisfies $H \le C_3$, then
$H \simeq C_3$. -/
theorem iso_cycleGraph_three_of_rainbowPreorder_cycleGraph_three {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : IsInFamilyH H)
    (hne1 : IsEmpty (H ≃g starGraph (0 : Fin 4)))
    (hne2 : IsEmpty (H ≃g subdividedStar 3))
    (hle : RainbowPreorder H (cycleGraph 3)) : Nonempty (H ≃g cycleGraph 3) := by
  classical
  have := Fintype.ofFinite W
  by_contra hnC3
  have hneC3 : IsEmpty (H ≃g cycleGraph 3) := ⟨fun e ↦ hnC3 ⟨e⟩⟩
  have hno_C3 : ¬ (cycleGraph 3 ⊑ H) := fun hsub ↦
    not_rainbowPreorder_of_isStrictSubgraph_cycleGraph_three (isInFamilyH_iff.mp hH).1
      (isStrictSubgraph_iff.mpr ⟨hsub, hneC3⟩) hle
  obtain ⟨t₀, _, hforall⟩ := hle.exists_threshold_forall_finite
  let t := max t₀ 3
  have ht3 : 3 ≤ t := le_max_right _ _
  have ht0 : t₀ ≤ t := le_max_left _ _
  let C : TopEdgeLabeling (Fin t) ℕ := EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 t t)
  have hnotC3 : ¬ C.IsRainbowFree (cycleGraph 3) := fun hfree ↦ by
    let gFun : Fin 3 → Fin t := Fin.castLE ht3
    let g : Copy (cycleGraph 3) (⊤ : SimpleGraph (Fin t)) :=
      ⟨⟨gFun, fun h ↦ (Fin.castLE_injective ht3).ne ((cycleGraph 3).ne_of_adj h)⟩,
        Fin.castLE_injective ht3⟩
    have hg_adj : ∀ {a b : Fin 3}, a ≠ b → g a ≠ g b := fun h ↦ (Fin.castLE_injective ht3).ne h
    have h01 : C.get (g 0) (g 1) (hg_adj (by decide)) = 1 :=
      starDefaultSym2_get_zero rfl (by change 0 < 1; omega) _
    have h02 : C.get (g 0) (g 2) (hg_adj (by decide)) = 2 :=
      starDefaultSym2_get_zero rfl (by change 0 < 2; omega) _
    have h12 : C.get (g 1) (g 2) (hg_adj (by decide)) = t :=
      starDefaultSym2_get_pos (by change 0 < 1; omega) (by change 0 < 2; omega) _
    have h10 : C.get (g 1) (g 0) (hg_adj (by decide)) = 1 := (topGet_comm C _ _).trans h01
    have h20 : C.get (g 2) (g 0) (hg_adj (by decide)) = 2 := (topGet_comm C _ _).trans h02
    have h21 : C.get (g 2) (g 1) (hg_adj (by decide)) = t := (topGet_comm C _ _).trans h12
    refine hfree g (isRainbowCopy_of_three_edges C g (s₁ := s(0, 1)) (s₂ := s(1, 2))
      (s₃ := s(0, 2)) (c₁ := 1) (c₂ := t) (c₃ := 2) ?_ (by omega) (by omega) (by omega))
    rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ a b =>
    change (cycleGraph 3).Adj a b at hs
    change _ ∧ C.get (g a) (g b) (g.toHom.map_adj hs) = _ ∨ _
    fin_cases a <;> fin_cases b <;> dsimp only at hs ⊢ <;>
      first
      | exact absurd hs (by decide)
      | exact Or.inl ⟨rfl, h01⟩ | exact Or.inl ⟨Sym2.eq_swap, h10⟩
      | exact Or.inr (Or.inl ⟨rfl, h12⟩) | exact Or.inr (Or.inl ⟨Sym2.eq_swap, h21⟩)
      | exact Or.inr (Or.inr ⟨rfl, h02⟩) | exact Or.inr (Or.inr ⟨Sym2.eq_swap, h20⟩)
  have hnotH : ¬ C.IsRainbowFree H := fun hfreeH ↦
    hnotC3 (hforall C (ht0.trans (starDefaultColoring_colorCount ht3)) hfreeH)
  obtain ⟨f, hf⟩ := EdgeLabeling.not_isRainbowFree_iff.mp hnotH
  have hAcyc : H.IsAcyclic := by
    intro u c hc
    let γ : SimpleCycle H := SimpleCycle.ofWalk c hc
    have hcard_pos : (γ.edges.filter fun e ↦ ∃ w ∈ e, (f w).val = 0).card ≤ 2 := by
      by_cases hex : ∃ w₀ : W, (f w₀).val = 0 ∧ ∃ e ∈ γ.edges, w₀ ∈ e
      · obtain ⟨w₀, hw₀, hw_ex⟩ := hex
        have hsub : (γ.edges.filter fun e ↦ ∃ w ∈ e, (f w).val = 0) ⊆
            (γ.edges.filter fun e ↦ w₀ ∈ e) := by
          intro e he
          rw [Finset.mem_filter] at he ⊢
          obtain ⟨he_mem, w, hw_in, hw_z⟩ := he
          refine ⟨he_mem, ?_⟩
          have hw_eq : w = w₀ := f.injective (Fin.ext (hw_z.trans hw₀.symm))
          exact hw_eq ▸ hw_in
        exact (Finset.card_le_card hsub).trans (γ.card_edges_incident_of_mem hw_ex).le
      · push Not at hex
        have hempty : (γ.edges.filter fun e ↦ ∃ w ∈ e, (f w).val = 0) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro he ⟨w, hwe, hw0⟩
          exact hex w hw0 e he hwe
        rw [hempty]; exact Nat.zero_le 2
    have hcard_avoid : (γ.edges.filter fun e ↦ ∀ w ∈ e, (f w).val ≠ 0).card ≤ 1 := by
      rw [Finset.card_le_one]; intro e₁ he₁ e₂ he₂
      rw [Finset.mem_filter] at he₁ he₂
      have hcol : ∀ {e : Sym2 W} (he_mem : e ∈ γ.edges), (∀ w ∈ e, (f w).val ≠ 0) →
          EdgeLabeling.pullback C f.toHom ⟨e, γ.edges_subset_edgeSet he_mem⟩ = t := by
        intro e he_mem hnz
        induction e using Sym2.ind with | _ a b =>
        change C.get (f a) (f b) (f.toHom.map_adj (γ.edges_subset_edgeSet he_mem)) = t
        exact starDefaultSym2_get_pos
          (Nat.pos_of_ne_zero (hnz a (Sym2.mem_mk_left a b)))
          (Nat.pos_of_ne_zero (hnz b (Sym2.mem_mk_right a b))) _
      exact congrArg Subtype.val
        (hf ((hcol he₁.1 he₁.2).trans (hcol he₂.1 he₂.2).symm))
    have hsub_tot : γ.edges ⊆ (γ.edges.filter fun e ↦ ∃ w ∈ e, (f w).val = 0) ∪
        (γ.edges.filter fun e ↦ ∀ w ∈ e, (f w).val ≠ 0) := by
      intro e he; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : ∃ w ∈ e, (f w).val = 0
      · exact Or.inl ⟨he, h⟩
      · push Not at h; exact Or.inr ⟨he, h⟩
    have hlen_le3 : γ.length ≤ 3 := by
      rw [SimpleCycle.length_def]
      exact ((Finset.card_le_card hsub_tot).trans (Finset.card_union_le _ _)).trans (by omega)
    have hlen3 : c.length = 3 := by
      have := γ.three_le_length
      have hlen_c : γ.length = c.length := SimpleCycle.length_ofWalk c hc
      omega
    cases hc_val : c with
    | nil => simp [hc_val] at hlen3
    | @cons _ x _ hux c₁ =>
      cases c₁ with
      | nil => simp [hc_val] at hlen3
      | @cons _ y _ hxy c₂ =>
        cases c₂ with
        | nil => simp [hc_val] at hlen3
        | @cons _ z _ hyz c₃ =>
          cases c₃ with
          | nil =>
            have hnodup := hc.support_nodup
            rw [hc_val] at hnodup
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.mem_nil_iff, or_false, not_or] at hnodup
            have hux_ne : u ≠ x := hux.ne
            have hxy_ne : x ≠ y := hxy.ne
            have huy_ne : u ≠ y := hyz.ne'
            exact hno_C3 ⟨{
              toHom := {
                toFun := ![u, x, y]
                map_rel' := by
                  intro i j hij; fin_cases i <;> fin_cases j <;>
                    first | exact absurd hij (by decide) | exact hux | exact hux.symm |
                      exact hxy | exact hxy.symm | exact hyz.symm | exact hyz }
              injective' := fun i j hij ↦ by
                fin_cases i <;> fin_cases j <;> simp_all [Ne.symm] }⟩
          | @cons _ _ _ _ _ => simp [hc_val] at hlen3
  have hT : H.IsTree := ⟨(isInFamilyH_iff.mp hH).1, hAcyc⟩
  obtain ⟨k, hk3, hiso⟩ := exists_iso_starGraph_or_subdividedStar_of_starDefault hH hT f hf
  have hmax3 : H.maxDegree ≤ 3 := by
    have h := maxDegree_le_add_one_of_rainbowPreorder hH (isInFamilyH_cycleGraph (by omega)) hle
    have hC3 : (cycleGraph 3).maxDegree = 2 := by decide
    omega
  have hk_le3 : k ≤ 3 := by
    rcases hiso with h | h
    · obtain ⟨e⟩ := h
      have := e.maxDegree_eq; rw [maxDegree_starGraph_center_zero (by omega)] at this; omega
    · obtain ⟨e⟩ := h
      have := e.maxDegree_eq; rw [maxDegree_subdividedStar (by omega)] at this; omega
  have hk_eq3 : k = 3 := by omega
  subst hk_eq3
  rcases hiso with h | h
  · obtain ⟨e⟩ := h; exact hne1.false e
  · obtain ⟨e⟩ := h; exact hne2.false e

/-- If $H \in \mathcal{H} \setminus \{K_{1,3}, K_{1,3}^+\}$ satisfies $H \le K_{1,4}$, then
$H \simeq K_{1,4}$ or $H \simeq K_{1,4}^+$. -/
theorem iso_starGraph_four_or_subdividedStar_four_of_rainbowPreorder
    {W : Type*} [Finite W] {H : SimpleGraph W} (hH : IsInFamilyH H)
    (hne1 : IsEmpty (H ≃g starGraph (0 : Fin 4)))
    (hne2 : IsEmpty (H ≃g subdividedStar 3))
    (hle : RainbowPreorder H (starGraph (0 : Fin 5))) :
    Nonempty (H ≃g starGraph (0 : Fin 5)) ∨ Nonempty (H ≃g subdividedStar 4) := by
  classical
  have := Fintype.ofFinite W
  have hH_conn := (isInFamilyH_iff.mp hH).1
  have hT : H.IsTree := isTree_of_rainbowPreorder_isTree hH (isInFamilyH_starGraph (by omega))
    (isTree_starGraph 0) hle
  by_cases h4 : 4 ≤ H.maxDegree
  · by_cases hiso : Nonempty (H ≃g starGraph (0 : Fin 5))
    · exact Or.inl hiso
    · have hsub : starGraph (0 : Fin 5) ⊑ H :=
        starGraph_isContained_of_le_maxDegree hH_conn.nonempty h4
      have hstrict : IsStrictSubgraph (starGraph (0 : Fin 5)) H :=
        isStrictSubgraph_iff.mpr ⟨hsub, ⟨fun e ↦ hiso ⟨e⟩⟩⟩
      obtain ⟨k, _, ⟨e₁⟩, ⟨e₂⟩⟩ :=
        (clms_connected_iff hH_conn (connected_starGraph 0) (by decide)).mp ⟨hstrict, hle⟩
      have hk4 : k = 4 := by
        have h := Fintype.card_congr e₂.toEquiv; simp only [Fintype.card_fin] at h; omega
      exact Or.inr ⟨hk4 ▸ e₁⟩
  · exfalso
    obtain ⟨t₀, _, hforall⟩ := hle.exists_threshold_forall_finite
    let t := max t₀ 4
    have ht4 : 4 ≤ t := le_max_right _ _
    have ht0 : t₀ ≤ t := le_max_left _ _
    let C : TopEdgeLabeling (Fin (t + 1)) ℕ := EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 (t + 1) 1)
    have hcnt : t ≤ C.colorCount := by
      refine C.le_colorCount_of_injective_fin C.finite_usedColors
        (fun i : Fin t ↦ i.val + 1) (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) fun i ↦ ?_
      have hne : (⟨0, by omega⟩ : Fin (t + 1)) ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; change 0 = i.val + 1 at hv; omega
      refine ⟨⟨s(⟨0, by omega⟩, ⟨i.val + 1, by omega⟩), hne⟩, ?_⟩
      exact starDefaultSym2_get_zero rfl (by change 0 < i.val + 1; omega) hne
    have hnot_star4 : ¬ C.IsRainbowFree (starGraph (0 : Fin 5)) := fun hfree ↦ by
      let gFun : Fin 5 → Fin (t + 1) := Fin.castLE (by omega)
      let g : Copy (starGraph (0 : Fin 5)) (⊤ : SimpleGraph (Fin (t + 1))) :=
        ⟨⟨gFun, fun h ↦
          (Fin.castLE_injective (by omega)).ne ((starGraph (0 : Fin 5)).ne_of_adj h)⟩,
          Fin.castLE_injective (by omega)⟩
      have hg_adj : ∀ {a b : Fin 5}, a ≠ b → g a ≠ g b := fun h ↦
        (Fin.castLE_injective (by omega)).ne h
      have h01 : C.get (g 0) (g 1) (hg_adj (by decide)) = 1 :=
        starDefaultSym2_get_zero rfl (by change 0 < 1; omega) _
      have h02 : C.get (g 0) (g 2) (hg_adj (by decide)) = 2 :=
        starDefaultSym2_get_zero rfl (by change 0 < 2; omega) _
      have h03 : C.get (g 0) (g 3) (hg_adj (by decide)) = 3 :=
        starDefaultSym2_get_zero rfl (by change 0 < 3; omega) _
      have h04 : C.get (g 0) (g 4) (hg_adj (by decide)) = 4 :=
        starDefaultSym2_get_zero rfl (by change 0 < 4; omega) _
      have h10 : C.get (g 1) (g 0) (hg_adj (by decide)) = 1 := (topGet_comm C _ _).trans h01
      have h20 : C.get (g 2) (g 0) (hg_adj (by decide)) = 2 := (topGet_comm C _ _).trans h02
      have h30 : C.get (g 3) (g 0) (hg_adj (by decide)) = 3 := (topGet_comm C _ _).trans h03
      have h40 : C.get (g 4) (g 0) (hg_adj (by decide)) = 4 := (topGet_comm C _ _).trans h04
      refine hfree g (isRainbowCopy_of_four_edges C g (s₁ := s(0, 1)) (s₂ := s(0, 2))
        (s₃ := s(0, 3)) (s₄ := s(0, 4)) (c₁ := 1) (c₂ := 2) (c₃ := 3) (c₄ := 4) ?_
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ a b =>
      change (starGraph (0 : Fin 5)).Adj a b at hs
      change _ ∧ C.get (g a) (g b) (g.toHom.map_adj hs) = _ ∨ _
      fin_cases a <;> fin_cases b <;> dsimp only at hs ⊢ <;>
        first
        | exact absurd hs (by decide)
        | exact Or.inl ⟨rfl, h01⟩ | exact Or.inl ⟨Sym2.eq_swap, h10⟩
        | exact Or.inr (Or.inl ⟨rfl, h02⟩) | exact Or.inr (Or.inl ⟨Sym2.eq_swap, h20⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, h03⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, h30⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨rfl, h04⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, h40⟩))
    have hnotH : ¬ C.IsRainbowFree H := fun hfreeH ↦ hnot_star4 (hforall C (ht0.trans hcnt) hfreeH)
    obtain ⟨f, hf⟩ := EdgeLabeling.not_isRainbowFree_iff.mp hnotH
    obtain ⟨k, hk3, hiso⟩ := exists_iso_starGraph_or_subdividedStar_of_starDefault hH hT f hf
    have hk_le3 : k ≤ 3 := by
      rcases hiso with h | h
      · obtain ⟨e⟩ := h
        have := e.maxDegree_eq; rw [maxDegree_starGraph_center_zero (by omega)] at this; omega
      · obtain ⟨e⟩ := h
        have := e.maxDegree_eq; rw [maxDegree_subdividedStar (by omega)] at this; omega
    have hk_eq3 : k = 3 := by omega
    subst hk_eq3
    rcases hiso with h | h
    · obtain ⟨e⟩ := h; exact hne1.false e
    · obtain ⟨e⟩ := h; exact hne2.false e

end Papers.arxiv_2502_00667
