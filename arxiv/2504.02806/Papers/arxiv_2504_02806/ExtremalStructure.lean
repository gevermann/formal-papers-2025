module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Turán's Theorem", arXiv:2504.02806,
   https://arxiv.org/abs/2504.02806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02806.LocalizedInequality

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Preprocessing Claims and Turán-Extension Gluing for Extremal Graphs

This module formalizes the preprocessing remarks and claims in Section 2.2.3 of
*Vertex-Based Localization of Turán's Theorem* (`arXiv:2504.02806`), together with the
Turán-extension gluing lemmas used across Case 1.2, proved under standard Lean axioms.

## Main declarations

- `remark_notclique`, `nonempty_compl_of_ne_top`: every complete finite graph is extremal and
  belongs to `IsFloorTuranGraph`; conversely, if `G ≠ ⊤` and `C` is a maximum clique, then
  `((C : Set V)ᶜ)` is nonempty.
- `claim_turan_extremal_isFloorTuranGraph`: any extremal Turán graph belongs
  to `IsFloorTuranGraph`.
- `claim_connected_of_extremal`: any extremal graph that is neither edgeless
  nor isomorphic to `Y = \overline{P_3}` is connected.
- `claim_extremal_weights`: in any extremal graph `G` with maximum clique `C`
  and `u ∈ C`, either every vertex has weight `c(u)` or there is a unique `v₀ ∉ C` with weight
  `c(u) - 1` and all other vertices have weight `c(u)`.
- `isFloorTuranGraph_of_induce_top_cross`, `isFloorTuranGraph_of_induce_turanGraph_cross`:
  gluing lemmas showing `G ∈ IsFloorTuranGraph` when `G \ V(C)` is complete or a Turán graph
  with `|N_v| = |C| - 1` (`r = c(u)` or `G' = K_r`).

## Source correspondence

- `\label{notclique}`: `remark_notclique`, `nonempty_compl_of_ne_top`.
- `\label{G in S}`: `claim_turan_extremal_isFloorTuranGraph`.
- `\label{conn}`: `claim_connected_of_extremal`.
- `\label{light}`: `claim_extremal_weights`.
- Case 1.2 gluing (`\label{1.2.1}`, Subcase 1.2.2):
  `isFloorTuranGraph_of_induce_top_cross`, `isFloorTuranGraph_of_induce_turanGraph_cross`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_02806

open Finset Fintype SimpleGraph

/-! ### 1. Complete Graphs and Nonempty Complement -/

/-- **Remark `\label{notclique}`**: every complete finite graph `⊤` is vertex-localized extremal
and belongs to `IsFloorTuranGraph`. -/
theorem remark_notclique {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G = ⊤) :
    IsVertexLocalizedExtremal G ∧ IsFloorTuranGraph G := by
  subst hG
  have hFTG : IsFloorTuranGraph (⊤ : SimpleGraph V) := isFloorTuranGraph_top
  exact ⟨isVertexLocalizedExtremal_of_isFloorTuranGraph hFTG, hFTG⟩

/-- If `G ≠ ⊤` and `C` is a maximum clique of `G`, then `(C : Set V)ᶜ` is nonempty
(`n - c(u) > 0`). -/
theorem nonempty_compl_of_ne_top {V : Type*} {G : SimpleGraph V}
    (hne : G ≠ ⊤) {C : Finset V} (hC : G.IsNClique G.cliqueNum C) :
    Nonempty ↥((C : Set V)ᶜ) := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  have hC_univ : (C : Set V) = Set.univ := by
    ext x
    simp only [Finset.mem_coe, Set.mem_univ, iff_true]
    by_contra hx
    exact hEmpty.false ⟨x, hx⟩
  have hG_top : G = ⊤ := by
    ext x y
    simp only [top_adj]
    constructor
    · exact fun hadj ↦ G.ne_of_adj hadj
    · intro hxy
      have hx : x ∈ (C : Set V) := hC_univ.symm ▸ Set.mem_univ x
      have hy : y ∈ (C : Set V) := hC_univ.symm ▸ Set.mem_univ y
      exact hC.isClique hx hy hxy
  exact hne hG_top

/-! ### 2. Extremal Turán Graphs Lie in `𝒮` -/

/-- **Claim `\label{G in S}`**: if `G` is vertex-localized extremal and isomorphic to a Turán
graph `turanGraph n r` (`r > 0`), then `G` belongs to `IsFloorTuranGraph`. -/
theorem claim_turan_extremal_isFloorTuranGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G)
    {r : ℕ} (hr : 0 < r) (hiso : Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    IsFloorTuranGraph G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hbot : G = ⊥ := by
      ext x
      exact isEmptyElim x
    exact hbot ▸ isFloorTuranGraph_bot
  · by_cases hrn : r ≤ Fintype.card V
    · rcases hiso with ⟨e⟩
      have hVLB : vertexLocalizedBound G =
          ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by
        rw [vertexLocalizedBound_congr e.symm, vertexLocalizedBound_turanGraph hr hrn]
      have hedge : (#G.edgeFinset : ℤ) = (turanNumber (Fintype.card V) r : ℤ) := by
        have hnat : #G.edgeFinset = turanNumber (Fintype.card V) r := by
          simpa [turanNumber] using e.card_edgeFinset_eq
        exact_mod_cast hnat
      have hfl : (turanNumber (Fintype.card V) r : ℤ) =
          Int.floor (((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ))) := by
        rw [← hedge, ← hVLB]
        exact (isVertexLocalizedExtremal_iff G).mp hExt
      rw [turanNumber_eq_intFloor_iff hr] at hfl
      exact ⟨r, hr, ⟨e⟩, hfl⟩
    · have hle : Fintype.card V ≤ r := Nat.le_of_not_ge hrn
      rcases hiso with ⟨e⟩
      have htop : turanGraph (Fintype.card V) r = ⊤ := turanGraph_eq_top.mpr (Or.inr hle)
      have hG_top : G = ⊤ := by
        ext x y
        rw [← e.map_rel_iff, top_adj]
        have h_top_adj : (turanGraph (Fintype.card V) r).Adj (e x) (e y) ↔ e x ≠ e y := by
          have htop' := (congrFun₂ (congrArg SimpleGraph.Adj htop) (e x) (e y)).to_iff
          rwa [top_adj] at htop'
        rw [h_top_adj]
        exact e.injective.ne_iff
      exact hG_top ▸ isFloorTuranGraph_top

/-! ### 3. Connectivity of Non-Edgeless Extremal Graphs -/

private lemma not_exists_two_nontrivial_components_of_extremal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G)
    {x₁ y₁ x₂ y₂ : V} (h₁ : G.Adj x₁ y₁) (h₂ : G.Adj x₂ y₂)
    (hdiff : G.connectedComponentMk x₁ ≠ G.connectedComponentMk x₂) : False := by
  classical
  have hne : x₁ ≠ x₂ := fun heq ↦ hdiff (congrArg G.connectedComponentMk heq)
  have hnot_adj : ¬ G.Adj x₁ x₂ := fun hadj ↦
    hdiff (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ G.Adj a b ∨ (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁)
      symm := ⟨fun a b hab ↦ by
        rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hab.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun a ha ↦ by
        rcases ha with ha | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact G.loopless.irrefl a ha
        · exact hne h
        · exact hne h.symm⟩ }
  have hle : G ≤ G' := fun a b hab ↦ Or.inl hab
  have hedge_lt : #G.edgeFinset < #G'.edgeFinset := by
    refine Finset.card_lt_card ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
    · rw [mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b => exact hle he
    · have hmem : s(x₁, x₂) ∈ G'.edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hmemG := hsub hmem
      rw [mem_edgeFinset, mem_edgeSet] at hmemG
      exact hnot_adj hmemG
  have hwt : ∀ v : V, vertexCliqueWeight G' v = vertexCliqueWeight G v := by
    intro v
    refine le_antisymm ?_ (vertexCliqueWeight_mono hle v)
    obtain ⟨S, hvS, hS⟩ := exists_isNClique_vertexCliqueWeight G' v
    by_cases hboth : x₁ ∈ S ∧ x₂ ∈ S
    · have hsub_pair : S ⊆ {x₁, x₂} := by
        intro z hzS
        by_contra hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hadj1 : G'.Adj z x₁ := hS.isClique hzS hboth.1 hz.1
        have hadj2 : G'.Adj z x₂ := hS.isClique hzS hboth.2 hz.2
        have hG1 : G.Adj z x₁ := by
          rcases hadj1 with h | ⟨rfl, -⟩ | ⟨h, -⟩
          · exact h
          · exact False.elim (hz.1 rfl)
          · exact False.elim (hz.2 h)
        have hG2 : G.Adj z x₂ := by
          rcases hadj2 with h | ⟨h, -⟩ | ⟨rfl, -⟩
          · exact h
          · exact False.elim (hz.1 h)
          · exact False.elim (hz.2 rfl)
        exact hdiff ((SimpleGraph.ConnectedComponent.eq.mpr hG1.reachable).symm.trans
          (SimpleGraph.ConnectedComponent.eq.mpr hG2.reachable))
      have hcard2 : #S ≤ 2 := (Finset.card_le_card hsub_pair).trans (Finset.card_le_two)
      have hv_pair : v ∈ ({x₁, x₂} : Finset V) := hsub_pair hvS
      have hv_ge2 : 2 ≤ vertexCliqueWeight G v := by
        rw [two_le_vertexCliqueWeight_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_pair
        rcases hv_pair with rfl | rfl
        · exact ⟨y₁, h₁⟩
        · exact ⟨y₂, h₂⟩
      rw [← hS.card_eq]
      exact hcard2.trans hv_ge2
    · have hclG : G.IsClique (S : Set V) := by
        intro a ha b hb hab
        have hadj' : G'.Adj a b := hS.isClique ha hb hab
        rcases hadj' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact False.elim (hboth ⟨ha, hb⟩)
        · exact False.elim (hboth ⟨hb, ha⟩)
      rw [← hS.card_eq]
      exact card_le_vertexCliqueWeight_of_isClique hvS hclG
  have hbound : vertexLocalizedBound G' = vertexLocalizedBound G := by
    simp only [vertexLocalizedBound_def, hwt]
  have hle_G' : (#G'.edgeFinset : ℤ) ≤ Int.floor (vertexLocalizedBound G') :=
    vertex_localized_turan_le G'
  rw [hbound, ← (isVertexLocalizedExtremal_iff G).mp hExt] at hle_G'
  omega

private lemma reachable_has_adj_of_ne {V : Type*} {G : SimpleGraph V}
    {a v : V} (hreach : G.Reachable a v) (hne : v ≠ a) : ∃ w : V, G.Adj v w := by
  obtain ⟨p⟩ := hreach.symm
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma two_edges_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 2) {s : Finset V} (hs : G.IsClique (s : Set V)) : #s ≤ 2 := by
  classical
  by_contra hlt
  have h3 : 3 ≤ #s := by omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
  have ht_cl : G.IsClique (t : Set V) := hs.subset ht_sub
  have hmap_sub : (⊤ : SimpleGraph t).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ ⊆ G.edgeFinset := by
    intro e he
    simp only [Finset.mem_map, mem_edgeFinset] at he ⊢
    rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he'
      simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, mem_edgeSet]
      exact ht_cl x.2 y.2 (Subtype.coe_ne_coe.mpr he')
  have h3_le : 3 ≤ #G.edgeFinset := by
    calc
      3 = (#t).choose 2 := by
        rw [ht_card]
        decide
      _ = #(⊤ : SimpleGraph t).edgeFinset := by
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
      _ = #((⊤ : SimpleGraph t).edgeFinset.map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) :=
        (Finset.card_map _).symm
      _ ≤ #G.edgeFinset := Finset.card_le_card hmap_sub
  omega

/-- **Claim `\label{conn}`**: if `G` is vertex-localized extremal and is neither edgeless (`⊥`) nor
isomorphic to `Y = \overline{P_3}`, then `G` is connected. -/
theorem claim_connected_of_extremal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) (hne : G ≠ ⊥) (hnY : ¬ IsPathThreeComplGraph G) :
    G.Connected := by
  classical
  have hex : ∃ a b : V, G.Adj a b := by
    by_contra hno
    push Not at hno
    exact hne (by ext a b; simp [hno a b])
  obtain ⟨a₀, b₀, hab₀⟩ := hex
  have _ : Nonempty V := ⟨a₀⟩
  by_contra hnot_conn
  have hnot_pre : ¬ G.Preconnected := fun hpre ↦ hnot_conn ⟨hpre⟩
  let c₀ : G.ConnectedComponent := G.connectedComponentMk a₀
  have hcomp_adj : ∀ {x y : V}, G.Adj x y → G.connectedComponentMk x = c₀ := by
    intro x y hxy
    by_contra hdiff
    exact not_exists_two_nontrivial_components_of_extremal hExt hxy hab₀ hdiff
  let H : Finset V := Finset.univ.filter fun v ↦ G.connectedComponentMk v = c₀
  have ha₀H : a₀ ∈ H := by simp [H, c₀]
  have hb₀H : b₀ ∈ H := by
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hab₀.reachable).symm
  have hisol : ∀ {x : V}, x ∉ H → ∀ y : V, ¬ G.Adj x y := by
    intro x hx y hadj
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcomp_adj hadj⟩)
  have hwt_one : ∀ {x : V}, x ∉ H → vertexCliqueWeight G x = 1 :=
    fun {x} hx ↦ (vertexCliqueWeight_eq_one_iff G x).mpr (hisol hx)
  have hex_out : ∃ x₀ : V, x₀ ∉ H := by
    by_contra hall
    push Not at hall
    apply hnot_pre
    intro x y
    have hx : G.connectedComponentMk x = c₀ := (Finset.mem_filter.mp (hall x)).2
    have hy : G.connectedComponentMk y = c₀ := (Finset.mem_filter.mp (hall y)).2
    exact SimpleGraph.ConnectedComponent.eq.mp (hx.trans hy.symm)
  obtain ⟨x₀, hx₀⟩ := hex_out
  let S : Set V := ({x₀} : Set V)ᶜ
  let G' : SimpleGraph S := G.induce S
  have hwt_ind : ∀ v : S, vertexCliqueWeight G' v = vertexCliqueWeight G v.1 := by
    intro v
    refine le_antisymm (vertexCliqueWeight_induce_le G S v) ?_
    obtain ⟨C, hvC, hC⟩ := exists_isNClique_vertexCliqueWeight G v.1
    have hx₀_notC : x₀ ∉ C := by
      intro hx₀C
      have hne_vx : v.1 ≠ x₀ := show v.1 ≠ x₀ from v.2
      exact hisol hx₀ v.1 (hC.isClique hx₀C hvC hne_vx.symm)
    let C' : Finset S := C.subtype (fun x ↦ x ∈ S)
    have hmem_C' : v ∈ C' := Finset.mem_subtype.mpr hvC
    have hcl_C' : G'.IsClique (C' : Set S) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
      exact hC.isClique ha hb (Subtype.coe_ne_coe.mpr hab)
    have hcard_C' : #C' = #C := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem]
      intro x hx
      exact fun heq ↦ hx₀_notC (heq ▸ hx)
    rw [← hC.card_eq, ← hcard_C']
    exact card_le_vertexCliqueWeight_of_isClique hmem_C' hcl_C'
  have hedge_ind : #G'.edgeFinset = #G.edgeFinset := by
    refine Finset.card_bij (fun (e : Sym2 S) _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, mem_edgeSet]
        rw [mem_edgeSet] at he
        exact he
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at he
        have ha : a ∈ S := fun ha_eq ↦ hisol hx₀ b (ha_eq ▸ he)
        have hb : b ∈ S := fun hb_eq ↦ hisol hx₀ a (hb_eq ▸ he.symm)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
        rw [mem_edgeFinset, mem_edgeSet]
        exact he
  let sumW : ℝ := ∑ v ∈ H, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  have hsum_V :
      (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) = sumW := by
    have hsub : H ⊆ Finset.univ := Finset.subset_univ H
    rw [← Finset.sum_sdiff hsub]
    have hzero :
        (∑ v ∈ Finset.univ \ H,
          ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_not : v ∉ H := (Finset.mem_sdiff.mp hv).2
      simp [hwt_one hv_not]
    rw [hzero, zero_add]
  have hsum_S :
      (∑ v : S, ((vertexCliqueWeight G' v : ℝ) - 1) / (vertexCliqueWeight G' v : ℝ)) = sumW := by
    have h1 :
        (∑ v : S, ((vertexCliqueWeight G' v : ℝ) - 1) / (vertexCliqueWeight G' v : ℝ)) =
          ∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
      refine Finset.sum_congr rfl fun v _ ↦ by rw [hwt_ind v]
    have h2 :
        (∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) =
          ∑ v ∈ Finset.univ.erase x₀,
            ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ) := by
      refine Finset.sum_bij (fun (v : S) _ ↦ v.1) ?_ ?_ ?_ ?_
      · intro v _
        have hv_ne : v.1 ≠ x₀ := show v.1 ≠ x₀ from v.2
        exact Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ _⟩
      · intro v₁ _ v₂ _ h
        exact Subtype.ext h
      · intro x hx
        rw [Finset.mem_erase] at hx
        exact ⟨⟨x, hx.1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    have hsubH : H ⊆ Finset.univ.erase x₀ := fun v hv ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hx₀ (heq ▸ hv), Finset.mem_univ _⟩
    have hzero' :
        (∑ v ∈ (Finset.univ.erase x₀) \ H,
          ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_not : v ∉ H := (Finset.mem_sdiff.mp hv).2
      simp [hwt_one hv_not]
    rw [h1, h2, ← Finset.sum_sdiff hsubH, hzero', zero_add]
  have hcard_S : (Fintype.card S : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hfin_eq : Fintype.card S = Fintype.card V - 1 := by
      change Fintype.card {x // x ≠ x₀} = Fintype.card V - 1
      rw [Fintype.card_subtype_compl (fun x ↦ x = x₀), Fintype.card_subtype_eq]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    rw [hfin_eq, Nat.cast_sub hpos, Nat.cast_one]
  have hVLB_G : vertexLocalizedBound G = (Fintype.card V : ℝ) / 2 * sumW := by
    rw [vertexLocalizedBound_def, hsum_V]
  have hVLB_G' : vertexLocalizedBound G' = ((Fintype.card V : ℝ) - 1) / 2 * sumW := by
    rw [vertexLocalizedBound_def, hcard_S, hsum_S]
  have hfl_G' : (#G.edgeFinset : ℤ) ≤ Int.floor (((Fintype.card V : ℝ) - 1) / 2 * sumW) := by
    rw [← hedge_ind, ← hVLB_G']
    exact vertex_localized_turan_le G'
  have hsumW_nonneg : 0 ≤ sumW := by
    refine Finset.sum_nonneg (N := ℝ) fun v _ ↦ ?_
    exact sub_one_div_nonneg (one_le_vertexCliqueWeight G v)
  have hfl_mono :
      Int.floor (((Fintype.card V : ℝ) - 1) / 2 * sumW) ≤
        Int.floor ((Fintype.card V : ℝ) / 2 * sumW) := by
    refine Int.floor_mono ?_
    nlinarith
  have hfl_eq :
      Int.floor (((Fintype.card V : ℝ) - 1) / 2 * sumW) =
        Int.floor ((Fintype.card V : ℝ) / 2 * sumW) := by
    have hExt' := (isVertexLocalizedExtremal_iff G).mp hExt
    rw [hVLB_G] at hExt'
    omega
  have hsumW_lt_two : sumW < 2 := by
    have hdiff := Int.lt_floor_add_one ((Fintype.card V : ℝ) / 2 * sumW)
    have hle := Int.floor_le (((Fintype.card V : ℝ) - 1) / 2 * sumW)
    rw [hfl_eq] at hle
    linarith
  have hH_ge2 : ∀ v ∈ H, 2 ≤ vertexCliqueWeight G v := by
    intro v hv
    rw [two_le_vertexCliqueWeight_iff]
    by_cases hva : v = a₀
    · exact ⟨b₀, hva ▸ hab₀⟩
    · have hreach : G.Reachable a₀ v :=
        SimpleGraph.ConnectedComponent.eq.mp (Finset.mem_filter.mp hv).2.symm
      exact reachable_has_adj_of_ne hreach hva
  have hH_card_lt4 : #H < 4 := by
    have hlow : (#H : ℝ) * (1 / 2 : ℝ) ≤ sumW := by
      have hterm : ∀ v ∈ H, (1 / 2 : ℝ) ≤
          ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ) := by
        intro v hv
        have h12 : (1 / 2 : ℝ) = ((2 : ℕ) - 1 : ℝ) / (2 : ℕ) := by norm_num
        rw [h12]
        exact sub_one_div_mono (by decide : 1 ≤ 2) (hH_ge2 v hv)
      calc
        (#H : ℝ) * (1 / 2 : ℝ) = ∑ _v ∈ H, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ sumW := Finset.sum_le_sum hterm
    have hreal_lt : (#H : ℝ) < 4 := by linarith
    exact_mod_cast hreal_lt
  have hH_card_ge2 : 2 ≤ #H := by
    have hpair : ({a₀, b₀} : Finset V) ⊆ H := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha₀H
      · exact hb₀H
    calc
      2 = #({a₀, b₀} : Finset V) := (Finset.card_pair hab₀.ne).symm
      _ ≤ #H := Finset.card_le_card hpair
  have hk_pos : 1 ≤ Fintype.card V - #H := by
    have hsub : H ⊂ Finset.univ := ⟨Finset.subset_univ H, fun hsub ↦ hsub (Finset.mem_univ x₀) |>
      fun hx ↦ hx₀ hx⟩
    have hlt := Finset.card_lt_card hsub
    rw [Finset.card_univ] at hlt
    omega
  have hH_cases : #H = 2 ∨ #H = 3 := by omega
  rcases hH_cases with hH2 | hH3
  · obtain ⟨a, b, hab_ne, hHab⟩ := Finset.card_eq_two.mp hH2
    have hadj_ab : G.Adj a b := by
      have ha₀ : a₀ ∈ ({a, b} : Finset V) := hHab ▸ ha₀H
      have hb₀ : b₀ ∈ ({a, b} : Finset V) := hHab ▸ hb₀H
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₀ hb₀
      rcases ha₀ with rfl | rfl <;> rcases hb₀ with rfl | rfl
      · exact False.elim (hab₀.ne rfl)
      · exact hab₀
      · exact hab₀.symm
      · exact False.elim (hab₀.ne rfl)
    have hedge_sub : G.edgeFinset = {s(a, b)} := by
      ext e
      simp only [mem_edgeFinset, Finset.mem_singleton]
      constructor
      · intro he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet] at he
          have hxH : x ∈ ({a, b} : Finset V) :=
            hHab ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcomp_adj he⟩
          have hyH : y ∈ ({a, b} : Finset V) :=
            hHab ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcomp_adj he.symm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxH hyH
          rcases hxH with rfl | rfl <;> rcases hyH with rfl | rfl
          · exact False.elim (he.ne rfl)
          · rfl
          · exact Sym2.eq_swap
          · exact False.elim (he.ne rfl)
      · rintro rfl
        rw [mem_edgeSet]
        exact hadj_ab
    have hedge_card1 : #G.edgeFinset = 1 := by rw [hedge_sub, Finset.card_singleton]
    have hwt_H_le2 : ∀ v ∈ H, vertexCliqueWeight G v ≤ 2 := by
      intro v hv
      obtain ⟨C, -, hC⟩ := exists_isNClique_vertexCliqueWeight G v
      have hC_sub : C ⊆ H := by
        intro w hw
        by_contra hw_not
        have hC_ge2 : 2 ≤ #C := hC.card_eq.symm ▸ hH_ge2 v hv
        obtain ⟨z, hzC, hzw⟩ := Finset.exists_mem_ne hC_ge2 w
        exact hisol hw_not z (hC.isClique hw hzC hzw.symm)
      calc
        vertexCliqueWeight G v = #C := hC.card_eq.symm
        _ ≤ #H := Finset.card_le_card hC_sub
        _ = 2 := hH2
    have hwt_a : vertexCliqueWeight G a = 2 :=
      le_antisymm (hwt_H_le2 a (hHab ▸ Finset.mem_insert_self a {b}))
        (hH_ge2 a (hHab ▸ Finset.mem_insert_self a {b}))
    have hwt_b : vertexCliqueWeight G b = 2 :=
      le_antisymm (hwt_H_le2 b (hHab ▸ by simp)) (hH_ge2 b (hHab ▸ by simp))
    have hsumW_eq1 : sumW = 1 := by
      dsimp only [sumW]
      rw [hHab, Finset.sum_pair hab_ne, hwt_a, hwt_b]
      norm_num
    have hk_lt2 : Fintype.card V - #H < 2 := by
      have hExt' := (isVertexLocalizedExtremal_iff G).mp hExt
      rw [hVLB_G, hsumW_eq1, hedge_card1] at hExt'
      have hfl_lt := Int.lt_floor_add_one ((Fintype.card V : ℝ) / 2 * 1)
      rw [← hExt'] at hfl_lt
      have hcard_lt4 : (Fintype.card V : ℝ) < 4 := by linarith
      have hcard_nat : Fintype.card V < 4 := by exact_mod_cast hcard_lt4
      omega
    have hk_eq1 : Fintype.card V - #H = 1 := by omega
    have hcard_V3 : Fintype.card V = 3 := by omega
    have hx₀_a : x₀ ≠ a := fun h ↦ hx₀ (hHab ▸ h ▸ Finset.mem_insert_self a {b})
    have hx₀_b : x₀ ≠ b := fun h ↦ hx₀ (hHab ▸ h ▸ by simp)
    let f : Fin 3 → V := fun i ↦ if i = 0 then a else if i = 1 then x₀ else b
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp only [f, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] at hij ⊢
      · exact False.elim (hx₀_a hij.symm)
      · exact False.elim (hab_ne hij)
      · exact False.elim (hx₀_a hij)
      · exact False.elim (hx₀_b hij)
      · exact False.elim (hab_ne hij.symm)
      · exact False.elim (hx₀_b hij.symm)
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard_V3]⟩
    let isoY : pathThreeComplGraph ≃g G :=
      ⟨Equiv.ofBijective f hf_bij, by
        intro i j
        have hmem_iff : ∀ u v : V, G.Adj u v ↔ s(u, v) = s(a, b) := by
          intro u v
          rw [← mem_edgeSet, ← mem_edgeFinset, hedge_sub, Finset.mem_singleton]
        fin_cases i <;> fin_cases j <;>
          simp only [Equiv.ofBijective_apply, f, ↓reduceIte, Fin.isValue, Fin.zero_eta,
            Fin.mk_one, Fin.reduceEq, hmem_iff, Sym2.eq_iff, pathThreeComplGraph_adj,
            pathGraph_adj]
        · simp [hab_ne]
        · simp [hx₀_a, hx₀_b]
        · simp
        · simp [hx₀_a, hx₀_b]
        · simp [hx₀_a]
        · simp [hx₀_a, hx₀_b]
        · simp
        · simp [hx₀_a, hx₀_b]
        · simp [hab_ne.symm]⟩
    exact hnY ⟨isoY.symm⟩
  · obtain ⟨a, b, d, hab, had, hbd, hHabd⟩ := Finset.card_eq_three.mp hH3
    have hE_sub : G.edgeFinset ⊆ {s(a, b), s(a, d), s(b, d)} := by
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        have hxH : x ∈ ({a, b, d} : Finset V) :=
          hHabd ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcomp_adj he⟩
        have hyH : y ∈ ({a, b, d} : Finset V) :=
          hHabd ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcomp_adj he.symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxH hyH ⊢
        rcases hxH with rfl | rfl | rfl <;> rcases hyH with rfl | rfl | rfl
        · exact False.elim (he.ne rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl Sym2.eq_swap
        · exact False.elim (he.ne rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact False.elim (he.ne rfl)
    have hE_le3 : #G.edgeFinset ≤ 3 :=
      (Finset.card_le_card hE_sub).trans Finset.card_le_three
    have hE_ge2 : 2 ≤ #G.edgeFinset := by
      by_contra hE_lt2
      have hE_le1 : #G.edgeFinset ≤ 1 := by omega
      have ha_adj : ∃ w, G.Adj a w :=
        two_le_vertexCliqueWeight_iff G a |>.mp (hH_ge2 a (hHabd ▸ Finset.mem_insert_self a _))
      have hb_adj : ∃ w, G.Adj b w :=
        two_le_vertexCliqueWeight_iff G b |>.mp (hH_ge2 b (hHabd ▸ by simp))
      have hd_adj : ∃ w, G.Adj d w :=
        two_le_vertexCliqueWeight_iff G d |>.mp (hH_ge2 d (hHabd ▸ by simp))
      have hE_ne0 : G.edgeFinset.Nonempty := ⟨s(a₀, b₀), mem_edgeFinset.mpr hab₀⟩
      have hE_eq1 : #G.edgeFinset = 1 := by
        have hpos := Finset.card_pos.mpr hE_ne0
        omega
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hE_eq1
      induction e using Sym2.ind with
      | _ p q =>
        have honly : ∀ u v : V, G.Adj u v → s(u, v) = s(p, q) := by
          intro u v huv
          have hmem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
          rw [he, Finset.mem_singleton] at hmem
          exact hmem
        obtain ⟨wa, hwa⟩ := ha_adj
        obtain ⟨wb, hwb⟩ := hb_adj
        obtain ⟨wd, hwd⟩ := hd_adj
        have ha_pq : a = p ∨ a = q := by
          have hm : a ∈ s(p, q) := honly a wa hwa ▸ Sym2.mem_mk_left a wa
          simpa [Sym2.mem_iff] using hm
        have hb_pq : b = p ∨ b = q := by
          have hm : b ∈ s(p, q) := honly b wb hwb ▸ Sym2.mem_mk_left b wb
          simpa [Sym2.mem_iff] using hm
        have hd_pq : d = p ∨ d = q := by
          have hm : d ∈ s(p, q) := honly d wd hwd ▸ Sym2.mem_mk_left d wd
          simpa [Sym2.mem_iff] using hm
        rcases ha_pq with rfl | rfl <;> rcases hb_pq with hb' | hb' <;>
          rcases hd_pq with hd' | hd'
        all_goals
          first
          | exact hab hb'.symm
          | exact had hd'.symm
          | exact hbd (hb'.trans hd'.symm)
    have hE_cases : #G.edgeFinset = 2 ∨ #G.edgeFinset = 3 := by omega
    rcases hE_cases with hE2 | hE3
    · have hwt_le2 : ∀ v ∈ H, vertexCliqueWeight G v ≤ 2 := by
        intro v _
        obtain ⟨C, -, hC⟩ := exists_isNClique_vertexCliqueWeight G v
        rw [← hC.card_eq]
        exact two_edges_cliqueFree_three hE2 hC.isClique
      have hwt_eq2 : ∀ v ∈ H, vertexCliqueWeight G v = 2 :=
        fun v hv ↦ le_antisymm (hwt_le2 v hv) (hH_ge2 v hv)
      have hsumW_32 : sumW = 3 / 2 := by
        dsimp only [sumW]
        rw [Finset.sum_congr rfl fun v hv ↦ by rw [hwt_eq2 v hv], Finset.sum_const, nsmul_eq_mul,
          hH3]
        norm_num
      have hExt' := (isVertexLocalizedExtremal_iff G).mp hExt
      rw [hVLB_G, hsumW_32, hE2] at hExt'
      have hfl_lt := Int.lt_floor_add_one ((Fintype.card V : ℝ) / 2 * (3 / 2))
      rw [← hExt'] at hfl_lt
      have hcard_lt4 : (Fintype.card V : ℝ) < 4 := by linarith
      have hcard_nat : Fintype.card V < 4 := by exact_mod_cast hcard_lt4
      omega
    · have hpair_card : #{s(a, b), s(a, d), s(b, d)} = 3 := by
        have h1 : s(a, b) ∉ ({s(a, d), s(b, d)} : Finset (Sym2 V)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]
          refine ⟨⟨fun h ↦ hbd h.2, fun h ↦ had h.1⟩, ⟨fun h ↦ hab h.1, fun h ↦ had h.1⟩⟩
        have h2 : s(a, d) ∉ ({s(b, d)} : Finset (Sym2 V)) := by
          simp only [Finset.mem_singleton, Sym2.eq_iff, not_or]
          exact ⟨fun h ↦ hab h.1, fun h ↦ had h.1⟩
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_singleton]
      have hE_eq : G.edgeFinset = {s(a, b), s(a, d), s(b, d)} :=
        Finset.eq_of_subset_of_card_le hE_sub (by omega)
      have hab_e : G.Adj a b := by rw [← mem_edgeSet, ← mem_edgeFinset, hE_eq]; simp
      have had_e : G.Adj a d := by rw [← mem_edgeSet, ← mem_edgeFinset, hE_eq]; simp
      have hbd_e : G.Adj b d := by rw [← mem_edgeSet, ← mem_edgeFinset, hE_eq]; simp
      have hcl_H : G.IsNClique 3 H := by
        refine ⟨?_, hH3⟩
        intro x hx y hy hxy
        rw [Finset.mem_coe, hHabd] at hx hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact False.elim (hxy rfl)
        · exact hab_e
        · exact had_e
        · exact hab_e.symm
        · exact False.elim (hxy rfl)
        · exact hbd_e
        · exact had_e.symm
        · exact hbd_e.symm
        · exact False.elim (hxy rfl)
      have hwt_le3 : ∀ v ∈ H, vertexCliqueWeight G v ≤ 3 := by
        intro v hv
        obtain ⟨C, -, hC⟩ := exists_isNClique_vertexCliqueWeight G v
        have hC_sub : C ⊆ H := by
          intro w hw
          by_contra hw_not
          have hC_ge2 : 2 ≤ #C := hC.card_eq.symm ▸ hH_ge2 v hv
          obtain ⟨z, hzC, hzw⟩ := Finset.exists_mem_ne hC_ge2 w
          exact hisol hw_not z (hC.isClique hw hzC hzw.symm)
        calc
          vertexCliqueWeight G v = #C := hC.card_eq.symm
          _ ≤ #H := Finset.card_le_card hC_sub
          _ = 3 := hH3
      have hwt_eq3 : ∀ v ∈ H, vertexCliqueWeight G v = 3 :=
        fun v hv ↦ le_antisymm (hwt_le3 v hv) (le_vertexCliqueWeight_of_isNClique hv hcl_H)
      have hsumW_eq2 : sumW = 2 := by
        dsimp only [sumW]
        rw [Finset.sum_congr rfl fun v hv ↦ by rw [hwt_eq3 v hv], Finset.sum_const, nsmul_eq_mul,
          hH3]
        norm_num
      linarith

/-! ### 4. Vertex Weight Dichotomy in Extremal Graphs -/

/-- **Claim `\label{light}`**: if `G` is vertex-localized extremal and `C` is a maximum clique
containing `u`, then either every vertex of `G` has weight `c(u)`, or there exists a vertex
`v₀ ∉ C` with `c(v₀) = c(u) - 1` and `c(v) = c(u)` for all `v ≠ v₀`. -/
theorem claim_extremal_weights {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (∀ v : V, vertexCliqueWeight G v = vertexCliqueWeight G u) ∨
      (∃ v₀ : V, v₀ ∉ C ∧
        vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1 ∧
        ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) := by
  classical
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  by_cases hbot : G = ⊥
  · left
    intro v
    subst hbot
    simp
  by_cases hY : IsPathThreeComplGraph G
  · rcases hY with ⟨e⟩
    have hV3 : Fintype.card V = 3 := by simpa using e.card_eq
    have hcn2 : G.cliqueNum = 2 := by
      have hle : G.cliqueNum ≤ pathThreeComplGraph.cliqueNum := by
        obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
        let s' := s.map e.toEquiv.toEmbedding
        have hcl : pathThreeComplGraph.IsClique (s' : Set (Fin 3)) := by
          intro x hx y hy hxy
          simp only [s', Finset.coe_map, Set.mem_image, Finset.mem_coe,
            Function.Embedding.coeFn_mk] at hx hy
          rcases hx with ⟨a, ha, rfl⟩
          rcases hy with ⟨b, hb, rfl⟩
          exact e.map_rel_iff.mpr (hs.isClique ha hb fun h ↦ hxy (congrArg e h))
        simpa [s', hs.card_eq] using hcl.card_le_cliqueNum
      have hge : pathThreeComplGraph.cliqueNum ≤ G.cliqueNum := by
        obtain ⟨s, hs⟩ := pathThreeComplGraph.exists_isNClique_cliqueNum
        let s' := s.map e.symm.toEquiv.toEmbedding
        have hcl : G.IsClique (s' : Set V) := by
          intro x hx y hy hxy
          simp only [s', Finset.coe_map, Set.mem_image, Finset.mem_coe,
            Function.Embedding.coeFn_mk] at hx hy
          rcases hx with ⟨a, ha, rfl⟩
          rcases hy with ⟨b, hb, rfl⟩
          exact e.symm.map_rel_iff.mpr (hs.isClique ha hb fun h ↦ hxy (congrArg e.symm h))
        simpa [s', hs.card_eq] using hcl.card_le_cliqueNum
      rw [le_antisymm hle hge, pathThreeComplGraph_cliqueNum]
    have hcu2 : vertexCliqueWeight G u = 2 := hcu.trans hcn2
    right
    let v₀ : V := e.symm 1
    have hv₀_wt : vertexCliqueWeight G v₀ = 1 := by
      rw [← vertexCliqueWeight_congr e v₀]
      simp [v₀, vertexCliqueWeight_pathThreeComplGraph_one]
    have hv₀_notC : v₀ ∉ C := by
      intro hv₀C
      have h12 := (vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hv₀C).trans hcn2
      omega
    refine ⟨v₀, hv₀_notC, by rw [hv₀_wt, hcu2], fun v hv_ne ↦ ?_⟩
    have hv1 : e v ≠ 1 := fun heq ↦ hv_ne (e.injective (by simpa [v₀] using heq))
    rw [← vertexCliqueWeight_congr e v, hcu2]
    generalize hy : e v = y at hv1 ⊢
    fin_cases y
    · exact vertexCliqueWeight_pathThreeComplGraph_zero
    · exact False.elim (hv1 rfl)
    · exact vertexCliqueWeight_pathThreeComplGraph_two
  · have hconn : G.Connected := claim_connected_of_extremal hExt hbot hY
    have hcard_ge2 : 2 ≤ Fintype.card V := by
      by_contra hlt2
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      apply hbot
      ext x y
      simp only [bot_adj, iff_false]
      exact fun hadj ↦ G.ne_of_adj hadj (Subsingleton.elim x y)
    have hwt_ge2 : ∀ v : V, 2 ≤ vertexCliqueWeight G v := by
      intro v
      rw [two_le_vertexCliqueWeight_iff]
      have hne_v : ∃ w : V, w ≠ v := by
        by_contra hall
        push Not at hall
        have hsub : Subsingleton V := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
        have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      obtain ⟨w, hw⟩ := hne_v
      exact reachable_has_adj_of_ne (hconn.preconnected w v) hw.symm
    let S := (C : Set V)ᶜ
    let L : Finset S := Finset.univ.filter fun v ↦ vertexCliqueWeight G v.1 ≠ vertexCliqueWeight G u
    by_cases hL : L = ∅
    · left
      intro v
      by_cases hv : v ∈ C
      · exact (vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hv).trans hcu.symm
      · have hvL : (⟨v, hv⟩ : S) ∉ L := by rw [hL]; exact Finset.notMem_empty _
        simpa [L] using hvL
    · right
      have hL_ne : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr hL
      have hdiff_lt := extremal_weight_sum_diff_lt_one hExt hC hu
      have hrewrite :
          ((vertexCliqueWeight G u : ℝ) *
              ∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) -
            (∑ v : S, (vertexCliqueWeight G v.1 : ℝ) *
              (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ))) =
          ∑ v ∈ L, ((vertexCliqueWeight G u : ℝ) - (vertexCliqueWeight G v.1 : ℝ)) *
            (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hsplit := Finset.sum_sdiff (Finset.subset_univ L) (f := fun v : S ↦
          (vertexCliqueWeight G u : ℝ) *
            (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) -
          (vertexCliqueWeight G v.1 : ℝ) *
            (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)))
        have hzero : (∑ v ∈ Finset.univ \ L,
            ((vertexCliqueWeight G u : ℝ) *
              (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) -
            (vertexCliqueWeight G v.1 : ℝ) *
              (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)))) = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          have hv_eq : vertexCliqueWeight G v.1 = vertexCliqueWeight G u := by
            simpa [L] using (Finset.mem_sdiff.mp hv).2
          rw [hv_eq, sub_self]
        rw [← hsplit, hzero, zero_add]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hrewrite] at hdiff_lt
      have hterm_ge : ∀ v ∈ L,
          (1 / 2 : ℝ) ≤ ((vertexCliqueWeight G u : ℝ) - (vertexCliqueWeight G v.1 : ℝ)) *
            (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) := by
        intro v hv
        have hv_ne : vertexCliqueWeight G v.1 ≠ vertexCliqueWeight G u :=
          (Finset.mem_filter.mp hv).2
        have hv_le : vertexCliqueWeight G v.1 ≤ vertexCliqueWeight G u := by
          rw [hcu]
          exact vertexCliqueWeight_le_cliqueNum G v.1
        have hcu_sub_ge1 :
            (1 : ℝ) ≤ (vertexCliqueWeight G u : ℝ) - (vertexCliqueWeight G v.1 : ℝ) := by
          have : 1 ≤ vertexCliqueWeight G u - vertexCliqueWeight G v.1 := by omega
          have hreal :
              (1 : ℝ) ≤ ((vertexCliqueWeight G u - vertexCliqueWeight G v.1 : ℕ) : ℝ) := by
            exact_mod_cast this
          rw [Nat.cast_sub hv_le] at hreal
          exact hreal
        have hfrac_ge : (1 / 2 : ℝ) ≤
            ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
          have h12 : (1 / 2 : ℝ) = ((2 : ℕ) - 1 : ℝ) / (2 : ℕ) := by norm_num
          rw [h12]
          exact sub_one_div_mono (by decide : 1 ≤ 2) (hwt_ge2 v.1)
        calc
          (1 / 2 : ℝ) = 1 * (1 / 2 : ℝ) := by ring
          _ ≤ ((vertexCliqueWeight G u : ℝ) - (vertexCliqueWeight G v.1 : ℝ)) *
                (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) :=
            mul_le_mul hcu_sub_ge1 hfrac_ge (by positivity) (by positivity)
      have hL_card_lt2 : #L < 2 := by
        have hlow : (#L : ℝ) * (1 / 2 : ℝ) < 1 := by
          calc
            (#L : ℝ) * (1 / 2 : ℝ) = ∑ _v ∈ L, (1 / 2 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ v ∈ L, ((vertexCliqueWeight G u : ℝ) - (vertexCliqueWeight G v.1 : ℝ)) *
                  (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) :=
              Finset.sum_le_sum hterm_ge
            _ < 1 := hdiff_lt
        have hreal : (#L : ℝ) < 2 := by linarith
        exact_mod_cast hreal
      have hL_card1 : #L = 1 := by
        have hpos := Finset.card_pos.mpr hL_ne
        omega
      obtain ⟨v₀, hv₀L⟩ := Finset.card_eq_one.mp hL_card1
      rw [hv₀L, Finset.sum_singleton] at hdiff_lt
      have hv₀_mem : v₀ ∈ L := by rw [hv₀L]; exact Finset.mem_singleton_self v₀
      have hv₀_ne : vertexCliqueWeight G v₀.1 ≠ vertexCliqueWeight G u :=
        (Finset.mem_filter.mp hv₀_mem).2
      have hv₀_le : vertexCliqueWeight G v₀.1 ≤ vertexCliqueWeight G u := by
        rw [hcu]
        exact vertexCliqueWeight_le_cliqueNum G v₀.1
      have hfrac_ge : (1 / 2 : ℝ) ≤
          ((vertexCliqueWeight G v₀.1 : ℝ) - 1) / (vertexCliqueWeight G v₀.1 : ℝ) := by
        have h12 : (1 / 2 : ℝ) = ((2 : ℕ) - 1 : ℝ) / (2 : ℕ) := by norm_num
        rw [h12]
        exact sub_one_div_mono (by decide : 1 ≤ 2) (hwt_ge2 v₀.1)
      have hdiff_sub_nonneg :
          0 ≤ (vertexCliqueWeight G u : ℝ) - (vertexCliqueWeight G v₀.1 : ℝ) := by
        have : (vertexCliqueWeight G v₀.1 : ℝ) ≤ (vertexCliqueWeight G u : ℝ) := by
          exact_mod_cast hv₀_le
        linarith
      have hhalf_lt1 :
          ((vertexCliqueWeight G u : ℝ) - (vertexCliqueWeight G v₀.1 : ℝ)) * (1 / 2 : ℝ) < 1 :=
        lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hfrac_ge hdiff_sub_nonneg) hdiff_lt
      have hsub_lt2 : vertexCliqueWeight G u - vertexCliqueWeight G v₀.1 < 2 := by
        have hreal : ((vertexCliqueWeight G u - vertexCliqueWeight G v₀.1 : ℕ) : ℝ) < 2 := by
          rw [Nat.cast_sub hv₀_le]
          linarith
        exact_mod_cast hreal
      refine ⟨v₀.1, v₀.2, by omega, fun v hv_ne ↦ ?_⟩
      by_cases hvC : v ∈ C
      · exact (vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hvC).trans hcu.symm
      · have hv_not_L : (⟨v, hvC⟩ : S) ∉ L := by
          rw [hv₀L, Finset.mem_singleton]
          exact fun h ↦ hv_ne (congrArg Subtype.val h)
        simpa [L] using hv_not_L

/-! ### 5. Turán-Extension Gluing Lemmas (Case 1.2) -/

private lemma exists_unique_nonneighbor_in_clique {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (v : ↥((C : Set V)ᶜ))
    (hdeg : #(C.filter (G.Adj v.1)) = #C - 1) (hC_pos : 0 < #C) :
    ∃! u : C, ¬ G.Adj v.1 u.1 := by
  classical
  let Nc := C.filter (fun u ↦ ¬ G.Adj v.1 u)
  have hpart := Finset.card_filter_add_card_filter_not (s := C) (p := fun u ↦ G.Adj v.1 u)
  have hNc_card : #Nc = 1 := by
    change #(C.filter (G.Adj v.1)) + #Nc = #C at hpart
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hNc_card
  have hu_mem : u ∈ Nc := by rw [hu]; exact Finset.mem_singleton_self u
  rw [Finset.mem_filter] at hu_mem
  refine ⟨⟨u, hu_mem.1⟩, hu_mem.2, fun w hw ↦ Subtype.ext ?_⟩
  have hw_mem : w.1 ∈ Nc := Finset.mem_filter.mpr ⟨w.2, hw⟩
  rw [hu, Finset.mem_singleton] at hw_mem
  exact hw_mem

private lemma nonneighbor_ne_of_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsNClique G.cliqueNum C)
    {v₁ v₂ : ↥((C : Set V)ᶜ)} (hadj : G.Adj v₁.1 v₂.1)
    {u₁ u₂ : C} (hnon1 : ∀ u ∈ C, u ≠ u₁.1 → G.Adj v₁.1 u)
    (hnon2 : ∀ u ∈ C, u ≠ u₂.1 → G.Adj v₂.1 u) :
    u₁ ≠ u₂ := by
  classical
  intro heq
  subst heq
  let K : Finset V := insert v₁.1 (insert v₂.1 (C.erase u₁.1))
  have hv₁_not : v₁.1 ∉ insert v₂.1 (C.erase u₁.1) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨hadj.ne, fun ⟨_, h⟩ ↦ v₁.2 h⟩
  have hv₂_not : v₂.1 ∉ C.erase u₁.1 := fun h ↦ v₂.2 (Finset.mem_erase.mp h).2
  have hK_card : #K = #C + 1 := by
    rw [Finset.card_insert_of_notMem hv₁_not, Finset.card_insert_of_notMem hv₂_not,
      Finset.card_erase_of_mem u₁.2]
    have hpos : 0 < #C := Finset.card_pos.mpr ⟨u₁.1, u₁.2⟩
    omega
  have hK_cl : G.IsClique (K : Set V) := by
    intro a ha b hb hab
    simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at ha hb
    rcases ha with rfl | rfl | ⟨ha_ne, haC⟩ <;> rcases hb with rfl | rfl | ⟨hb_ne, hbC⟩
    · exact False.elim (hab rfl)
    · exact hadj
    · exact hnon1 b hbC hb_ne
    · exact hadj.symm
    · exact False.elim (hab rfl)
    · exact hnon2 b hbC hb_ne
    · exact (hnon1 a haC ha_ne).symm
    · exact (hnon2 a haC ha_ne).symm
    · exact hC.isClique haC hbC hab
  have hle : #K ≤ G.cliqueNum := hK_cl.card_le_cliqueNum
  rw [hK_card, hC.card_eq] at hle
  omega

/-- **Turán-gluing lemma for `G' ≃g K_r` (Subcases 1.2.1 & 1.2.2)**: if `C` is a maximum clique of
`G`, the induced subgraph `G' = G.induce ((C : Set V)ᶜ)` is complete (`G' = ⊤`), and every `v ∉ C`
has `#(C.filter (G.Adj v)) = #C - 1`, then `G ≃g turanGraph (Fintype.card V) G.cliqueNum`
(and if `G` is extremal then `IsFloorTuranGraph G`). -/
theorem isFloorTuranGraph_of_induce_top_cross {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V}
    (hC : G.IsNClique G.cliqueNum C) (hC_pos : 0 < #C)
    (hG'_top : G.induce ((C : Set V)ᶜ) = ⊤)
    (hcross : ∀ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) = #C - 1) :
    IsFloorTuranGraph G := by
  classical
  let S := (C : Set V)ᶜ
  have huniq : ∀ v : S, ∃! u : C, ¬ G.Adj v.1 u.1 := fun v ↦
    exists_unique_nonneighbor_in_clique v (hcross v) hC_pos
  choose φ hφ_non hφ_uniq using huniq
  have hnon_all : ∀ (v : S) (w : V), w ∈ C → w ≠ (φ v).1 → G.Adj v.1 w := by
    intro v w hw hne
    by_contra hnot
    exact hne (congrArg Subtype.val (hφ_uniq v ⟨w, hw⟩ hnot))
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ heq
    by_contra hne
    have hadj : G.Adj v₁.1 v₂.1 := by
      change (G.induce S).Adj v₁ v₂
      rw [hG'_top, top_adj]
      exact hne
    exact absurd heq (nonneighbor_ne_of_adj hC hadj
      (fun w hw hwn ↦ hnon_all v₁ w hw hwn) (fun w hw hwn ↦ hnon_all v₂ w hw hwn))
  let P : C → Finset V := fun u ↦
    if h : ∃ v : S, φ v = u then {u.1, (h.choose).1} else {u.1}
  have hP_mem_S : ∀ (u : C) (v : S), v.1 ∈ P u ↔ φ v = u := by
    intro u v
    dsimp only [P]
    split_ifs with hex
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hvu | hvu)
        · exact False.elim (v.2 (hvu ▸ u.2))
        · rw [Subtype.ext hvu]
          exact hex.choose_spec
      · intro hφ
        right
        exact congrArg Subtype.val (hφ_inj (hφ.trans hex.choose_spec.symm))
    · simp only [Finset.mem_singleton]
      constructor
      · intro hvu
        exact False.elim (v.2 (hvu ▸ u.2))
      · intro hφ
        exact False.elim (hex ⟨v, hφ⟩)
  have hP_mem_C : ∀ (u₁ u₂ : C), u₁.1 ∈ P u₂ ↔ u₁ = u₂ := by
    intro u₁ u₂
    dsimp only [P]
    split_ifs with hex
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact Subtype.ext h
        · exact False.elim ((hex.choose).2 (h ▸ u₁.2))
      · intro h
        left
        exact congrArg Subtype.val h
    · simp only [Finset.mem_singleton, Subtype.ext_iff]
  have hP_disj : Pairwise fun u₁ u₂ ↦ Disjoint (P u₁) (P u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    by_cases hxC : x ∈ C
    · have h1 := (hP_mem_C ⟨x, hxC⟩ u₁).mp hx₁
      have h2 := (hP_mem_C ⟨x, hxC⟩ u₂).mp hx₂
      exact hne (h1.symm.trans h2)
    · have h1 := (hP_mem_S u₁ ⟨x, hxC⟩).mp hx₁
      have h2 := (hP_mem_S u₂ ⟨x, hxC⟩).mp hx₂
      exact hne (h1.symm.trans h2)
  have hP_univ : Finset.univ.biUnion P = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hxC : x ∈ C
    · exact ⟨⟨x, hxC⟩, (hP_mem_C ⟨x, hxC⟩ ⟨x, hxC⟩).mpr rfl⟩
    · exact ⟨φ ⟨x, hxC⟩, (hP_mem_S _ ⟨x, hxC⟩).mpr rfl⟩
  have hP_hne : ∀ u : C, (P u).Nonempty := fun u ↦ ⟨u.1, (hP_mem_C u u).mpr rfl⟩
  have hP_equit : ∀ u₁ u₂ : C, #(P u₁) ≤ #(P u₂) + 1 := by
    intro u₁ u₂
    have h1 : #(P u₁) ≤ 2 := by
      dsimp only [P]
      split_ifs
      · exact Finset.card_le_two
      · simp
    have h2 : 1 ≤ #(P u₂) := Finset.card_pos.mpr (hP_hne u₂)
    omega
  have hP_adj : ∀ u₁ u₂ : C, ∀ x ∈ P u₁, ∀ y ∈ P u₂, G.Adj x y ↔ u₁ ≠ u₂ := by
    intro u₁ u₂ x hx y hy
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · have hu₁ := (hP_mem_C ⟨x, hxC⟩ u₁).mp hx
      have hu₂ := (hP_mem_C ⟨y, hyC⟩ u₂).mp hy
      rw [← hu₁, ← hu₂]
      constructor
      · intro hadj heq
        have hxy : x = y := congrArg Subtype.val heq
        exact G.loopless.irrefl x (hxy ▸ hadj)
      · intro hne
        exact hC.isClique hxC hyC (fun hxy ↦ hne (Subtype.ext hxy))
    · have hu₁ := (hP_mem_C ⟨x, hxC⟩ u₁).mp hx
      have hv₂ := (hP_mem_S u₂ ⟨y, hyC⟩).mp hy
      rw [← hu₁, ← hv₂, adj_comm]
      constructor
      · intro hadj heq
        have hx_eq : x = (φ ⟨y, hyC⟩).1 := congrArg Subtype.val heq
        rw [hx_eq] at hadj
        exact hφ_non ⟨y, hyC⟩ hadj
      · intro hne
        exact hnon_all ⟨y, hyC⟩ x hxC (fun h ↦ hne (Subtype.ext h))
    · have hv₁ := (hP_mem_S u₁ ⟨x, hxC⟩).mp hx
      have hu₂ := (hP_mem_C ⟨y, hyC⟩ u₂).mp hy
      rw [← hv₁, ← hu₂]
      constructor
      · intro hadj heq
        have hy_eq : y = (φ ⟨x, hxC⟩).1 := (congrArg Subtype.val heq).symm
        rw [hy_eq] at hadj
        exact hφ_non ⟨x, hxC⟩ hadj
      · intro hne
        exact hnon_all ⟨x, hxC⟩ y hyC (fun h ↦ hne (Subtype.ext h.symm))
    · have hv₁ := (hP_mem_S u₁ ⟨x, hxC⟩).mp hx
      have hv₂ := (hP_mem_S u₂ ⟨y, hyC⟩).mp hy
      have hG'_adj : (G.induce S).Adj ⟨x, hxC⟩ ⟨y, hyC⟩ ↔ (⟨x, hxC⟩ : S) ≠ ⟨y, hyC⟩ := by
        rw [hG'_top, top_adj]
      constructor
      · intro hadj heq
        have hxy_eq : (⟨x, hxC⟩ : S) = ⟨y, hyC⟩ :=
          hφ_inj (hv₁.trans (heq ▸ hv₂.symm))
        have hadj' : (G.induce S).Adj ⟨x, hxC⟩ ⟨y, hyC⟩ := hadj
        rw [hxy_eq] at hadj'
        exact (G.induce S).loopless.irrefl _ hadj'
      · intro hne
        have hne_S : (⟨x, hxC⟩ : S) ≠ ⟨y, hyC⟩ := fun heq ↦ hne (hv₁.symm.trans (heq ▸ hv₂))
        exact hG'_adj.mpr hne_S
  obtain ⟨e⟩ := nonempty_iso_turanGraph_of_parts P hP_disj hP_univ hP_hne hP_equit hP_adj
  have hcard_C : Fintype.card C = G.cliqueNum := by rw [Fintype.card_coe, hC.card_eq]
  rw [hcard_C] at e
  have hcn_pos : 0 < G.cliqueNum := by rw [← hC.card_eq]; exact hC_pos
  exact claim_turan_extremal_isFloorTuranGraph hExt hcn_pos ⟨e⟩

/-- **Turán-gluing lemma for `c(v) = c_{G'}(v) = r` (Subcase 1.2.3)**: if `C` is a maximum clique
of order `r`, `G' = G.induce ((C : Set V)ᶜ)` is isomorphic to `turanGraph (card S) r` with
`1 ≤ r ≤ card S`, and every `v ∉ C` has `#(C.filter (G.Adj v)) = r - 1`, then
`G ≃g turanGraph (Fintype.card V) r` (and if `G` is extremal then `IsFloorTuranGraph G`). -/
theorem isFloorTuranGraph_of_induce_turanGraph_cross {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {r : ℕ}
    (hr : 1 ≤ r) (hrS : r ≤ Fintype.card ↥((C : Set V)ᶜ))
    (hC : G.IsNClique G.cliqueNum C) (hcn_r : G.cliqueNum = r)
    (hiso : Nonempty (G.induce ((C : Set V)ᶜ) ≃g turanGraph (Fintype.card ↥((C : Set V)ᶜ)) r))
    (hcross : ∀ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) = r - 1) :
    IsFloorTuranGraph G := by
  let S := (C : Set V)ᶜ
  have hC_r : #C = r := hC.card_eq.trans hcn_r
  have hC_pos : 0 < #C := hC_r.symm ▸ hr
  have huniq : ∀ v : S, ∃! u : C, ¬ G.Adj v.1 u.1 := fun v ↦
    exists_unique_nonneighbor_in_clique v (hC_r.symm ▸ hcross v) hC_pos
  choose φ hφ_non hφ_uniq using huniq
  have hnon_all : ∀ (v : S) (w : V), w ∈ C → w ≠ (φ v).1 → G.Adj v.1 w := by
    intro v w hw hne
    by_contra hnot
    exact hne (congrArg Subtype.val (hφ_uniq v ⟨w, hw⟩ hnot))
  have hφ_ne_of_adj : ∀ {v₁ v₂ : S}, G.Adj v₁.1 v₂.1 → φ v₁ ≠ φ v₂ := by
    intro v₁ v₂ hadj
    exact nonneighbor_ne_of_adj hC hadj
      (fun w hw hwn ↦ hnon_all v₁ w hw hwn) (fun w hw hwn ↦ hnon_all v₂ w hw hwn)
  rcases hiso with ⟨e⟩
  let col : S → Fin r := fun v ↦ ⟨(e v).1 % r, Nat.mod_lt _ hr⟩
  have hadj_col : ∀ v₁ v₂ : S, G.Adj v₁.1 v₂.1 ↔ col v₁ ≠ col v₂ := by
    intro v₁ v₂
    change (G.induce S).Adj v₁ v₂ ↔ col v₁ ≠ col v₂
    rw [← e.map_rel_iff, turanGraph_adj]
    simp only [col, ne_eq, Fin.mk.injEq]
  let rep : Fin r → S := fun j ↦ e.symm ⟨j.1, lt_of_lt_of_le j.2 hrS⟩
  have hcol_rep : ∀ j : Fin r, col (rep j) = j := by
    intro j
    apply Fin.ext
    simp only [col, rep, e.apply_symm_apply]
    exact Nat.mod_eq_of_lt j.2
  have hrep_adj : ∀ {i j : Fin r}, i ≠ j → G.Adj (rep i).1 (rep j).1 := by
    intro i j hij
    rw [hadj_col, hcol_rep, hcol_rep]
    exact hij
  let ψ : Fin r → C := fun j ↦ φ (rep j)
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    by_contra hne
    exact absurd hij (hφ_ne_of_adj (hrep_adj hne))
  have hcard_FinC : Fintype.card (Fin r) = Fintype.card C := by
    rw [Fintype.card_fin, Fintype.card_coe, hC_r]
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_FinC⟩
  have hφ_eq_ψ : ∀ v : S, φ v = ψ (col v) := by
    intro v
    obtain ⟨j, hj⟩ := hψ_bij.surjective (φ v)
    have h_col_eq : col v = j := by
      by_contra hne
      have hadj : G.Adj v.1 (rep j).1 := (hadj_col v (rep j)).mpr (by rw [hcol_rep]; exact hne)
      exact hφ_ne_of_adj hadj hj.symm
    rw [h_col_eq, hj]
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let P : Fin r → Finset V := fun j ↦
    insert (ψ j).1 ((Finset.univ.filter fun v : S ↦ col v = j).map emb)
  have hP_mem_C : ∀ (j : Fin r) (u : C), u.1 ∈ P j ↔ ψ j = u := by
    intro j u
    simp only [P, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro (h | ⟨v, -, hv⟩)
      · exact Subtype.ext h.symm
      · exact False.elim (v.2 (hv ▸ u.2))
    · intro h
      left
      exact congrArg Subtype.val h.symm
  have hP_mem_S : ∀ (j : Fin r) (v : S), v.1 ∈ P j ↔ col v = j := by
    intro j v
    simp only [P, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro (h | ⟨w, hw, hwe⟩)
      · exact False.elim (v.2 (h ▸ (ψ j).2))
      · exact (Subtype.ext hwe) ▸ hw
    · intro hcol
      right
      exact ⟨v, hcol, rfl⟩
  have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    by_cases hxC : x ∈ C
    · have hi := (hP_mem_C i ⟨x, hxC⟩).mp hxi
      have hj := (hP_mem_C j ⟨x, hxC⟩).mp hxj
      exact hij (hψ_inj (hi.trans hj.symm))
    · have hi := (hP_mem_S i ⟨x, hxC⟩).mp hxi
      have hj := (hP_mem_S j ⟨x, hxC⟩).mp hxj
      exact hij (hi.symm.trans hj)
  have hP_univ : Finset.univ.biUnion P = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hxC : x ∈ C
    · obtain ⟨j, hj⟩ := hψ_bij.surjective ⟨x, hxC⟩
      exact ⟨j, (hP_mem_C j ⟨x, hxC⟩).mpr hj⟩
    · exact ⟨col ⟨x, hxC⟩, (hP_mem_S _ ⟨x, hxC⟩).mpr rfl⟩
  have hP_hne : ∀ j : Fin r, (P j).Nonempty := fun j ↦ ⟨(ψ j).1, (hP_mem_C j (ψ j)).mpr rfl⟩
  have hfiber_card : ∀ j : Fin r,
      #(Finset.univ.filter fun v : S ↦ col v = j) =
        #(Finset.univ.filter fun x : Fin (Fintype.card S) ↦ x.1 % r = j.1) := by
    intro j
    refine Finset.card_nbij (fun v ↦ e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, col, Fin.ext_iff]
        at hv ⊢
      exact hv
    · intro v₁ _ v₂ _ h
      exact e.injective h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, col, Fin.ext_iff,
        e.apply_symm_apply]
      exact hx
  have hmod_equit : ∀ i j : Fin r,
      #(Finset.univ.filter fun x : Fin (Fintype.card S) ↦ x.1 % r = i.1) ≤
        #(Finset.univ.filter fun x : Fin (Fintype.card S) ↦ x.1 % r = j.1) + 1 := by
    intro i j
    have hcard_lt : ∀ k : Fin r,
        Fintype.card S / r ≤ #(Finset.univ.filter fun x : Fin (Fintype.card S) ↦ x.1 % r = k.1) ∧
          #(Finset.univ.filter fun x : Fin (Fintype.card S) ↦ x.1 % r = k.1) ≤
            Fintype.card S / r + 1 := by
      intro k
      let f_lo : Fin (Fintype.card S / r) →
          Finset.univ.filter (fun x : Fin (Fintype.card S) ↦ x.1 % r = k.1) := fun q ↦
        ⟨⟨r * q.1 + k.1, by
          have hq : q.1 + 1 ≤ Fintype.card S / r := q.2
          have hmul : r * (q.1 + 1) ≤ r * (Fintype.card S / r) := Nat.mul_le_mul_left r hq
          have hdiv := Nat.mul_div_le (Fintype.card S) r
          have hk : k.1 < r := k.2
          nlinarith⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]⟩
      have hlo_inj : Function.Injective f_lo := by
        intro q₁ q₂ hq
        have hval := congrArg (fun x ↦ x.1.1) hq
        dsimp only [f_lo] at hval
        apply Fin.ext
        have : r * q₁.1 = r * q₂.1 := by omega
        exact Nat.eq_of_mul_eq_mul_left hr this
      have hlo_card : Fintype.card S / r ≤
          #(Finset.univ.filter fun x : Fin (Fintype.card S) ↦ x.1 % r = k.1) := by
        rw [← Fintype.card_fin (Fintype.card S / r), ← Fintype.card_coe]
        exact Fintype.card_le_of_injective f_lo hlo_inj
      let f_hi : Finset.univ.filter (fun x : Fin (Fintype.card S) ↦ x.1 % r = k.1) →
          Fin (Fintype.card S / r + 1) := fun x ↦
        ⟨x.1.1 / r, by
          have hxlt : x.1.1 < Fintype.card S := x.1.2
          have hle : x.1.1 / r ≤ Fintype.card S / r := Nat.div_le_div_right hxlt.le
          omega⟩
      have hhi_inj : Function.Injective f_hi := by
        intro x₁ x₂ hx
        have hq := congrArg Fin.val hx
        dsimp only [f_hi] at hq
        have hm₁ : x₁.1.1 % r = k.1 := (Finset.mem_filter.mp x₁.2).2
        have hm₂ : x₂.1.1 % r = k.1 := (Finset.mem_filter.mp x₂.2).2
        apply Subtype.ext
        apply Fin.ext
        calc
          x₁.1.1 = r * (x₁.1.1 / r) + x₁.1.1 % r := (Nat.div_add_mod _ _).symm
          _ = r * (x₂.1.1 / r) + x₂.1.1 % r := by rw [hq, hm₁, hm₂]
          _ = x₂.1.1 := Nat.div_add_mod _ _
      have hhi_card :
          #(Finset.univ.filter fun x : Fin (Fintype.card S) ↦ x.1 % r = k.1) ≤
            Fintype.card S / r + 1 := by
        rw [← Fintype.card_coe, ← Fintype.card_fin (Fintype.card S / r + 1)]
        exact Fintype.card_le_of_injective f_hi hhi_inj
      exact ⟨hlo_card, hhi_card⟩
    have hi := (hcard_lt i).2
    have hj := (hcard_lt j).1
    omega
  have hP_card : ∀ j : Fin r,
      #(P j) = #(Finset.univ.filter fun x : Fin (Fintype.card S) ↦ x.1 % r = j.1) + 1 := by
    intro j
    have hψ_not : (ψ j).1 ∉ (Finset.univ.filter fun v : S ↦ col v = j).map emb := by
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk, not_exists, not_and]
      intro v _ hv
      exact v.2 (hv ▸ (ψ j).2)
    rw [Finset.card_insert_of_notMem hψ_not, Finset.card_map, hfiber_card j]
  have hP_equit : ∀ i j : Fin r, #(P i) ≤ #(P j) + 1 := by
    intro i j
    rw [hP_card i, hP_card j]
    have hm := hmod_equit i j
    omega
  have hP_adj : ∀ i j : Fin r, ∀ x ∈ P i, ∀ y ∈ P j, G.Adj x y ↔ i ≠ j := by
    intro i j x hx y hy
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · have hi := (hP_mem_C i ⟨x, hxC⟩).mp hx
      have hj := (hP_mem_C j ⟨y, hyC⟩).mp hy
      have hxy_iff : x = y ↔ i = j := by
        constructor
        · intro hxy
          exact hψ_inj (hi.trans ((Subtype.ext hxy).trans hj.symm))
        · rintro rfl
          exact congrArg Subtype.val (hi.symm.trans hj)
      constructor
      · intro hadj heq
        exact G.loopless.irrefl x (hxy_iff.mpr heq ▸ hadj)
      · intro hne
        exact hC.isClique hxC hyC (mt hxy_iff.mp hne)
    · have hi := (hP_mem_C i ⟨x, hxC⟩).mp hx
      have hj := (hP_mem_S j ⟨y, hyC⟩).mp hy
      rw [adj_comm]
      have hφ_y : φ ⟨y, hyC⟩ = ψ j := by rw [hφ_eq_ψ, hj]
      constructor
      · intro hadj heq
        subst heq
        have hx_eq : x = (φ ⟨y, hyC⟩).1 := congrArg Subtype.val (hi.symm.trans hφ_y.symm)
        rw [hx_eq] at hadj
        exact hφ_non ⟨y, hyC⟩ hadj
      · intro hne
        refine hnon_all ⟨y, hyC⟩ x hxC fun hx_eq ↦ hne ?_
        have h_eq : ψ i = ψ j := hi.trans ((Subtype.ext hx_eq).trans hφ_y)
        exact hψ_inj h_eq
    · have hi := (hP_mem_S i ⟨x, hxC⟩).mp hx
      have hj := (hP_mem_C j ⟨y, hyC⟩).mp hy
      have hφ_x : φ ⟨x, hxC⟩ = ψ i := by rw [hφ_eq_ψ, hi]
      constructor
      · intro hadj heq
        subst heq
        have hy_eq : y = (φ ⟨x, hxC⟩).1 := congrArg Subtype.val (hj.symm.trans hφ_x.symm)
        rw [hy_eq] at hadj
        exact hφ_non ⟨x, hxC⟩ hadj
      · intro hne
        refine hnon_all ⟨x, hxC⟩ y hyC fun hy_eq ↦ hne ?_
        have h_eq : ψ i = ψ j := hφ_x.symm.trans ((Subtype.ext hy_eq).symm.trans hj.symm)
        exact hψ_inj h_eq
    · have hi := (hP_mem_S i ⟨x, hxC⟩).mp hx
      have hj := (hP_mem_S j ⟨y, hyC⟩).mp hy
      have hG'_adj := hadj_col ⟨x, hxC⟩ ⟨y, hyC⟩
      rw [hi, hj] at hG'_adj
      exact hG'_adj
  obtain ⟨eG⟩ := nonempty_iso_turanGraph_of_parts P hP_disj hP_univ hP_hne hP_equit hP_adj
  rw [Fintype.card_fin] at eG
  exact claim_turan_extremal_isFloorTuranGraph hExt hr ⟨eG⟩

end Papers.arxiv_2504_02806
