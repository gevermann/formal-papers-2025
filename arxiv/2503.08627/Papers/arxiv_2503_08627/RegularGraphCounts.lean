module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.FamilyBridge
import Mathlib.Tactic.FinCases

/-!
# Regular-Graph and Switching-Graph Counts up to Order 8

This module computes the exact numbers of labeled `d`-regular graphs on `n` vertices and the exact
sizes of the switching-graph sets `switchingGraphs (qGM k)` and `switchingGraphs (qWQH k)` for
`k ∈ {2, 3, 4}` (orders `4, 6, 8`), under standard Lean axioms only:

1. `card_regular_two_four`: `|{Γ on Fin 4 : 2-regular}| = 3`.
2. `card_regular_two_five`: `|{Γ on Fin 5 : 2-regular}| = 12`.
3. `card_regular_two_six`: `|{Γ on Fin 6 : 2-regular}| = 70`.
4. `card_regular_two_eight`: `|{Γ on Fin 8 : 2-regular}| = 3507`.
5. `card_regular_three_eight`: `|{Γ on Fin 8 : 3-regular}| = 19355`.
6. Exact switching-graph cardinalities `8`, `172`, and `45936` for `qGM k` and `qWQH k`
   (`k = 2, 3, 4`).

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`),
Section 4.2 (`sec:consequences`, Table `tab:appliedformula` and counts of `GM_{2k}`- and
`WQH_{2k}`-switching graphs for `k = 2, 3, 4`).

## Formalization notes

None in the counts formalized here.
-/

public section

namespace Papers.arxiv_2503_08627

/-! ### 1. General Neighborhood Reduction and Degree Helpers -/

private def splitZero {n : ℕ} (S : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ S) :
    Option ({x : Fin (n + 1) // x ∈ S} ⊕ {x : Fin (n + 1) // x ≠ 0 ∧ x ∉ S}) ≃
      Fin (n + 1) where
  toFun
    | none => 0
    | some (Sum.inl x) => x.1
    | some (Sum.inr x) => x.1
  invFun x :=
    if hx0 : x = 0 then none
    else if hxS : x ∈ S then some (Sum.inl ⟨x, hxS⟩)
    else some (Sum.inr ⟨x, hx0, hxS⟩)
  left_inv x := by
    rcases x with _ | ⟨⟨x, hx⟩ | ⟨x, hx0, hxS⟩⟩
    · simp
    · have hne : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      simp [hne, hx]
    · simp [hx0, hxS]
  right_inv x := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hxS : x ∈ S <;> simp [hx0, hxS]

private lemma card_sub_mem {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1))) (hcard : S₁.card = S₂.card) :
    Fintype.card {x : Fin (n + 1) // x ∈ S₁} = Fintype.card {x : Fin (n + 1) // x ∈ S₂} := by
  simpa [Fintype.card_coe] using hcard

private lemma card_sub_compl {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1)))
    (h0₁ : (0 : Fin (n + 1)) ∉ S₁) (h0₂ : (0 : Fin (n + 1)) ∉ S₂)
    (hcard : S₁.card = S₂.card) :
    Fintype.card {x : Fin (n + 1) // x ≠ 0 ∧ x ∉ S₁} =
      Fintype.card {x : Fin (n + 1) // x ≠ 0 ∧ x ∉ S₂} := by
  have h1 := Fintype.card_congr (splitZero S₁ h0₁)
  have h2 := Fintype.card_congr (splitZero S₂ h0₂)
  simp only [Fintype.card_option, Fintype.card_sum] at h1 h2
  have hc1 := card_sub_mem S₁ S₂ hcard
  omega

private noncomputable def permOfSubset {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1)))
    (h0₁ : (0 : Fin (n + 1)) ∉ S₁) (h0₂ : (0 : Fin (n + 1)) ∉ S₂)
    (hcard : S₁.card = S₂.card) : Equiv.Perm (Fin (n + 1)) :=
  (splitZero S₁ h0₁).symm.trans
    ((Equiv.optionCongr (Equiv.sumCongr
      (Fintype.equivOfCardEq (card_sub_mem S₁ S₂ hcard))
      (Fintype.equivOfCardEq (card_sub_compl S₁ S₂ h0₁ h0₂ hcard)))).trans
      (splitZero S₂ h0₂))

private lemma permOfSubset_zero {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1)))
    (h0₁ : (0 : Fin (n + 1)) ∉ S₁) (h0₂ : (0 : Fin (n + 1)) ∉ S₂)
    (hcard : S₁.card = S₂.card) :
    permOfSubset S₁ S₂ h0₁ h0₂ hcard 0 = 0 := by
  simp [permOfSubset, splitZero]

private lemma permOfSubset_mem_iff {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1)))
    (h0₁ : (0 : Fin (n + 1)) ∉ S₁) (h0₂ : (0 : Fin (n + 1)) ∉ S₂)
    (hcard : S₁.card = S₂.card) (x : Fin (n + 1)) :
    permOfSubset S₁ S₂ h0₁ h0₂ hcard x ∈ S₂ ↔ x ∈ S₁ := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [permOfSubset_zero]
    exact ⟨fun h ↦ False.elim (h0₂ h), fun h ↦ False.elim (h0₁ h)⟩
  · by_cases hxS : x ∈ S₁
    · have hsp : (splitZero S₁ h0₁).symm x = some (Sum.inl ⟨x, hxS⟩) :=
        (splitZero S₁ h0₁).symm_apply_eq.mpr rfl
      dsimp [permOfSubset]
      rw [hsp]
      exact iff_of_true (Fintype.equivOfCardEq (card_sub_mem S₁ S₂ hcard) ⟨x, hxS⟩).2 hxS
    · have hsp : (splitZero S₁ h0₁).symm x = some (Sum.inr ⟨x, hx0, hxS⟩) :=
        (splitZero S₁ h0₁).symm_apply_eq.mpr rfl
      dsimp [permOfSubset]
      rw [hsp]
      have hnot : (Fintype.equivOfCardEq
          (card_sub_compl S₁ S₂ h0₁ h0₂ hcard) ⟨x, hx0, hxS⟩).1 ∉ S₂ :=
        (Fintype.equivOfCardEq (card_sub_compl S₁ S₂ h0₁ h0₂ hcard) ⟨x, hx0, hxS⟩).2.2
      exact ⟨fun h ↦ False.elim (hnot h), fun h ↦ False.elim (hxS h)⟩

private lemma isRegularOfDegree_comap_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (G : SimpleGraph β) (d : ℕ)
    [DecidableRel G.Adj] [DecidableRel (G.comap e.toEmbedding).Adj] :
    (G.comap e.toEmbedding).IsRegularOfDegree d ↔ G.IsRegularOfDegree d := by
  let iso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · have heq := iso.degree_eq (e.symm y)
    have hid : iso (e.symm y) = y := e.apply_symm_apply y
    rw [hid] at heq
    exact heq.trans (h.degree_eq (e.symm y))
  · exact (iso.degree_eq x).symm.trans (h.degree_eq (e x))

private lemma isRegularGraph_comap_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (Γ : SimpleGraph (Fin n)) :
    IsRegularGraph d (Γ.comap π.toEmbedding) ↔ IsRegularGraph d Γ := by
  classical
  rw [isRegularGraph_iff, isRegularGraph_iff]
  exact isRegularOfDegree_comap_iff π Γ d

private lemma card_regular_eq_choose_mul {n d : ℕ} (S₀ : Finset (Fin (n + 1)))
    (hS₀ : S₀ ∈ (Finset.univ.erase (0 : Fin (n + 1))).powersetCard d) :
    Nat.card {Γ : SimpleGraph (Fin (n + 1)) // IsRegularGraph d Γ} =
      n.choose d *
        Nat.card {Γ : SimpleGraph (Fin (n + 1)) //
          IsRegularGraph d Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ S₀} := by
  classical
  let T := (Finset.univ.erase (0 : Fin (n + 1))).powersetCard d
  have hS₀_props : (0 : Fin (n + 1)) ∉ S₀ ∧ S₀.card = d := by
    rcases Finset.mem_powersetCard.mp hS₀ with ⟨hsub, hcard⟩
    exact ⟨fun h0 ↦ (Finset.mem_erase.mp (hsub h0)).1 rfl, hcard⟩
  have hT_props : ∀ S : T, (0 : Fin (n + 1)) ∉ S.1 ∧ S.1.card = d := fun ⟨S, hS⟩ ↦ by
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    exact ⟨fun h0 ↦ (Finset.mem_erase.mp (hsub h0)).1 rfl, hcard⟩
  let eSigma : {Γ : SimpleGraph (Fin (n + 1)) // IsRegularGraph d Γ} ≃
      Σ S : T, {Γ : SimpleGraph (Fin (n + 1)) //
        IsRegularGraph d Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ S.1} :=
    { toFun := fun ⟨Γ, hΓ⟩ ↦
        have hmem : Γ.neighborFinset 0 ∈ T := by
          refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset] at hx
            exact Finset.mem_erase.mpr ⟨(Γ.ne_of_adj hx).symm, Finset.mem_univ _⟩
          · rw [SimpleGraph.card_neighborFinset_eq_degree, (isRegularGraph_iff.mp hΓ).degree_eq 0]
        ⟨⟨Γ.neighborFinset 0, hmem⟩, ⟨Γ, hΓ, fun x ↦ (Γ.mem_neighborFinset 0 x).symm⟩⟩
      invFun := fun ⟨_, ⟨Γ, hΓ, _⟩⟩ ↦ ⟨Γ, hΓ⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨S, hS⟩, ⟨Γ, hΓ, hAdj⟩⟩ ↦ by
        have hSeq : Γ.neighborFinset 0 = S := by
          ext x; rw [SimpleGraph.mem_neighborFinset]; exact hAdj x
        refine Sigma.ext (Subtype.ext hSeq) ?_
        dsimp only
        exact Subtype.heq_iff_coe_eq (fun G ↦ by simp [hSeq]) |>.mpr rfl }
  have hfiber : ∀ S : T,
      Nat.card {Γ : SimpleGraph (Fin (n + 1)) // IsRegularGraph d Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ S.1} =
        Nat.card {Γ : SimpleGraph (Fin (n + 1)) //
          IsRegularGraph d Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ S₀} := fun S ↦ by
    let π := permOfSubset S₀ S.1 hS₀_props.1 (hT_props S).1
      (hS₀_props.2.trans (hT_props S).2.symm)
    refine Nat.card_congr
      { toFun := fun ⟨Γ, hΓ, hAdj⟩ ↦
          ⟨Γ.comap π.toEmbedding, (isRegularGraph_comap_iff π d Γ).mpr hΓ, fun x ↦ by
            change Γ.Adj (π 0) (π x) ↔ x ∈ S₀
            rw [permOfSubset_zero, hAdj, permOfSubset_mem_iff]⟩
        invFun := fun ⟨Γ, hΓ, hAdj⟩ ↦
          ⟨Γ.comap π.symm.toEmbedding, (isRegularGraph_comap_iff π.symm d Γ).mpr hΓ, fun x ↦ by
            change Γ.Adj (π.symm 0) (π.symm x) ↔ x ∈ S.1
            have h0 : π.symm 0 = 0 := π.symm_apply_eq.mpr (permOfSubset_zero _ _ _ _ _).symm
            rw [h0, hAdj, ← permOfSubset_mem_iff S₀ S.1 hS₀_props.1 (hT_props S).1
              (hS₀_props.2.trans (hT_props S).2.symm), π.apply_symm_apply]⟩
        left_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (by ext u v; simp)
        right_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (by ext u v; simp) }
  have hcardT : Fintype.card T = n.choose d := by
    rw [Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp
  rw [Nat.card_congr eSigma, Nat.card_sigma]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardT]

private lemma not_adj_of_subset_neighborFinset {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {u v : V} {S : Finset V}
    (hsub : S ⊆ Γ.neighborFinset u) (hcard : S.card = Γ.degree u) (hv : v ∉ S) :
    ¬ Γ.Adj u v := by
  classical
  have heq : S = Γ.neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hcard])
  intro hadj
  exact hv (heq ▸ (Γ.mem_neighborFinset u v).mpr hadj)

private lemma adj_of_neighborFinset_subset {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {u v : V} {S : Finset V}
    (hsub : Γ.neighborFinset u ⊆ S) (hcard : S.card = Γ.degree u) (hv : v ∈ S) :
    Γ.Adj u v := by
  classical
  have heq : Γ.neighborFinset u = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hcard])
  exact (Γ.mem_neighborFinset u v).mp (heq ▸ hv)

private lemma exists_adj_notMem_of_card_lt {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (u : V) (S : Finset V)
    (hlt : S.card < Γ.degree u) : ∃ v : V, Γ.Adj u v ∧ v ∉ S := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hlt
  obtain ⟨v, hvN, hvS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨v, (Γ.mem_neighborFinset u v).mp hvN, hvS⟩

private lemma degree_le_of_neighborFinset_subset {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {u : V} {S : Finset V}
    (hsub : Γ.neighborFinset u ⊆ S) : Γ.degree u ≤ S.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card hsub

private lemma adj_iff_of_deg_one {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] {u w : V} (hdeg : Γ.degree u = 1) (huw : Γ.Adj u w) (x : V) :
    Γ.Adj u x ↔ x = w := by
  refine ⟨fun hux ↦ ?_, fun h ↦ h ▸ huw⟩
  by_contra hne
  exact not_adj_of_subset_neighborFinset (S := {w})
    (Finset.singleton_subset_iff.mpr ((Γ.mem_neighborFinset u w).mpr huw))
    (by rw [Finset.card_singleton, hdeg]) (Finset.mem_singleton.not.mpr hne) hux

private lemma adj_iff_of_deg_two {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] {u w₁ w₂ : V} (hdeg : Γ.degree u = 2) (hne : w₁ ≠ w₂)
    (huw₁ : Γ.Adj u w₁) (huw₂ : Γ.Adj u w₂) (x : V) :
    Γ.Adj u x ↔ x = w₁ ∨ x = w₂ := by
  classical
  refine ⟨fun hux ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ huw₁) (fun h2 ↦ h2 ▸ huw₂)⟩
  by_contra hnot
  simp only [not_or] at hnot
  have hsub : ({w₁, w₂} : Finset V) ⊆ Γ.neighborFinset u := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (Γ.mem_neighborFinset u _).mpr huw₁
    · rw [Finset.mem_singleton.mp hz']
      exact (Γ.mem_neighborFinset u _).mpr huw₂
  exact not_adj_of_subset_neighborFinset hsub (by rw [Finset.card_pair hne, hdeg])
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;>
      tauto) hux

private lemma degree_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    G.degree u = ∑ x : Fin n, if G.Adj u x then 1 else 0 := by
  rw [SimpleGraph.degree, show G.neighborFinset u = Finset.univ.filter (G.Adj u) by
    ext w; simp [SimpleGraph.mem_neighborFinset], Finset.card_filter]

/-! ### 2. Order-4 and Order-5 Regular Counts -/

/-- Exact number of `2`-regular simple graphs on `Fin 4` is `3`. -/
theorem card_regular_two_four :
    Nat.card {Γ : SimpleGraph (Fin 4) // IsRegularGraph 2 Γ} = 3 := by
  have h := (card_regular_compl_symm 4 1 (by omega)).trans (card_regular_one_even 2)
  simpa [Finset.prod_range_succ] using h

private abbrev mk5Cycle (b : Bool) : SimpleGraph (Fin 5) :=
  graphOfEdges (if b then [(0, 1), (0, 2), (1, 4), (2, 3), (3, 4)]
    else [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)])

private lemma mk5Cycle_props (b : Bool) :
    IsRegularGraph 2 (mk5Cycle b) ∧
      ∀ x, (mk5Cycle b).Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 5)) := by
  cases b
  · refine ⟨isRegularGraph_iff.mpr fun v ↦ ?_, fun x ↦ ?_⟩
    · rw [degree_eq_sum, Fin.sum_univ_five]
      fin_cases v <;>
        · simp only [mk5Cycle, Bool.false_eq_true, ↓reduceIte, graphOfEdges_adj]
          decide
    · simp only [mk5Cycle, Bool.false_eq_true, ↓reduceIte]; revert x; decide
  · refine ⟨isRegularGraph_iff.mpr fun v ↦ ?_, fun x ↦ ?_⟩
    · rw [degree_eq_sum, Fin.sum_univ_five]
      fin_cases v <;>
        · simp only [mk5Cycle, ↓reduceIte, graphOfEdges_adj]
          decide
    · simp only [mk5Cycle, ↓reduceIte]; revert x; decide

/-- Exact number of `2`-regular simple graphs on `Fin 5` is `12`. -/
theorem card_regular_two_five :
    Nat.card {Γ : SimpleGraph (Fin 5) // IsRegularGraph 2 Γ} = 12 := by
  have hS₀ : ({1, 2} : Finset (Fin 5)) ∈ (Finset.univ.erase (0 : Fin 5)).powersetCard 2 := by
    decide
  rw [card_regular_eq_choose_mul ({1, 2} : Finset (Fin 5)) hS₀]
  let he : {Γ : SimpleGraph (Fin 5) //
      IsRegularGraph 2 Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 5))} ≃ Bool :=
    { toFun := fun ⟨Γ, _⟩ ↦ @decide (Γ.Adj 1 4) (Classical.propDecidable _)
      invFun := fun b ↦ ⟨mk5Cycle b, (mk5Cycle_props b).1, (mk5Cycle_props b).2⟩
      left_inv := fun ⟨Γ, hΓ, h0⟩ ↦ Subtype.ext <| by
        classical
        have hreg := isRegularGraph_iff.mp hΓ
        have h01 : Γ.Adj 0 1 := (h0 1).mpr (by decide)
        have h02 : Γ.Adj 0 2 := (h0 2).mpr (by decide)
        have hn03 : ¬ Γ.Adj 0 3 := fun h ↦ by
          have := (h0 3).mp h; simp at this
        have hn04 : ¬ Γ.Adj 0 4 := fun h ↦ by
          have := (h0 4).mp h; simp at this
        have hn12 : ¬ Γ.Adj 1 2 := fun h12 ↦ by
          have hn13 : ¬ Γ.Adj 1 3 := by
            rw [adj_iff_of_deg_two (hreg.degree_eq 1) (by decide) h01.symm h12]
            decide
          have hn23 : ¬ Γ.Adj 2 3 := by
            rw [adj_iff_of_deg_two (hreg.degree_eq 2) (by decide) h02.symm h12.symm]
            decide
          have hsub3 : Γ.neighborFinset 3 ⊆ {4} := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            fin_cases x
            · exact absurd hx.symm hn03
            · exact absurd hx.symm hn13
            · exact absurd hx.symm hn23
            · exact absurd hx (Γ.loopless.irrefl 3)
            · simp
          have hle := degree_le_of_neighborFinset_subset hsub3
          rw [hreg.degree_eq 3] at hle; simp at hle
        have h13_14 : Γ.Adj 1 3 ↔ ¬ Γ.Adj 1 4 := by
          constructor
          · intro h13
            rw [adj_iff_of_deg_two (hreg.degree_eq 1) (by decide) h01.symm h13]
            decide
          · intro hn14
            have hsub1 : Γ.neighborFinset 1 ⊆ {0, 3} := by
              intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
              fin_cases x
              · simp
              · exact absurd hx (Γ.loopless.irrefl 1)
              · exact absurd hx hn12
              · simp
              · exact absurd hx hn14
            exact adj_of_neighborFinset_subset hsub1 (by simp [hreg.degree_eq 1])
              (v := (3 : Fin 5)) (by decide)
        have h34 : Γ.Adj 3 4 := by
          by_contra hn34
          have hsub3 : Γ.neighborFinset 3 ⊆ {1, 2} := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            fin_cases x
            · exact absurd hx.symm hn03
            · simp
            · simp
            · exact absurd hx (Γ.loopless.irrefl 3)
            · exact absurd hx hn34
          have h13 := (adj_of_neighborFinset_subset hsub3 (by simp [hreg.degree_eq 3])
            (v := (1 : Fin 5)) (by decide)).symm
          have hn14 := h13_14.mp h13
          have hsub4 : Γ.neighborFinset 4 ⊆ {2} := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            fin_cases x
            · exact absurd hx.symm hn04
            · exact absurd hx.symm hn14
            · simp
            · exact absurd hx.symm hn34
            · exact absurd hx (Γ.loopless.irrefl 4)
          have hle := degree_le_of_neighborFinset_subset hsub4
          rw [hreg.degree_eq 4] at hle; simp at hle
        have h23_13 : Γ.Adj 2 3 ↔ ¬ Γ.Adj 1 3 := by
          constructor
          · intro h23 h13
            have hne := (adj_iff_of_deg_two (hreg.degree_eq 3) (by decide) h23.symm h34 1).mp
              h13.symm
            simp at hne
          · intro hn13
            have hsub3 : Γ.neighborFinset 3 ⊆ {2, 4} := by
              intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
              fin_cases x
              · exact absurd hx.symm hn03
              · exact absurd hx.symm hn13
              · simp
              · exact absurd hx (Γ.loopless.irrefl 3)
              · simp
            exact (adj_of_neighborFinset_subset hsub3 (by simp [hreg.degree_eq 3])
              (v := (2 : Fin 5)) (by decide)).symm
        have h24_14 : Γ.Adj 2 4 ↔ ¬ Γ.Adj 1 4 := by
          constructor
          · intro h24 h14
            have hne := (adj_iff_of_deg_two (hreg.degree_eq 4) (by decide) h24.symm h34.symm 1).mp
              h14.symm
            simp at hne
          · intro hn14
            have hsub4 : Γ.neighborFinset 4 ⊆ {2, 3} := by
              intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
              fin_cases x
              · exact absurd hx.symm hn04
              · exact absurd hx.symm hn14
              · simp
              · simp
              · exact absurd hx (Γ.loopless.irrefl 4)
            exact (adj_of_neighborFinset_subset hsub4 (by simp [hreg.degree_eq 4])
              (v := (2 : Fin 5)) (by decide)).symm
        have h10 := h01.symm; have h20 := h02.symm
        have hn30 : ¬ Γ.Adj 3 0 := fun h ↦ hn03 h.symm
        have hn40 : ¬ Γ.Adj 4 0 := fun h ↦ hn04 h.symm
        have hn21 : ¬ Γ.Adj 2 1 := fun h ↦ hn12 h.symm
        have h43 := h34.symm
        ext u v
        dsimp only
        by_cases h14 : Γ.Adj 1 4
        · have hb : @decide (Γ.Adj 1 4) (Classical.propDecidable _) = true := decide_eq_true h14
          rw [hb]
          have hn13 : ¬ Γ.Adj 1 3 := fun h ↦ h13_14.mp h h14
          have h23 : Γ.Adj 2 3 := h23_13.mpr hn13
          have hn24 : ¬ Γ.Adj 2 4 := fun h ↦ h24_14.mp h h14
          have h41 := h14.symm; have hn31 : ¬ Γ.Adj 3 1 := fun h ↦ hn13 h.symm
          have h32 := h23.symm; have hn42 : ¬ Γ.Adj 4 2 := fun h ↦ hn24 h.symm
          fin_cases u <;> fin_cases v <;>
            simp [mk5Cycle, graphOfEdges_adj, h01, h02, hn03, hn04, h10, hn12, hn13, h14,
              h20, hn21, h23, hn24, hn30, hn31, h32, h34, hn40, h41, hn42, h43]
        · have hb : @decide (Γ.Adj 1 4) (Classical.propDecidable _) = false :=
            decide_eq_false h14
          rw [hb]
          have h13 : Γ.Adj 1 3 := h13_14.mpr h14
          have hn23 : ¬ Γ.Adj 2 3 := fun h ↦ h23_13.mp h h13
          have h24 : Γ.Adj 2 4 := h24_14.mpr h14
          have hn41 : ¬ Γ.Adj 4 1 := fun h ↦ h14 h.symm
          have h31 := h13.symm; have hn32 : ¬ Γ.Adj 3 2 := fun h ↦ hn23 h.symm
          have h42 := h24.symm
          fin_cases u <;> fin_cases v <;>
            simp [mk5Cycle, graphOfEdges_adj, h01, h02, hn03, hn04, h10, hn12, h13, h14,
              h20, hn21, hn23, h24, hn30, h31, hn32, h34, hn40, hn41, h42, h43]
      right_inv := fun b ↦ by
        dsimp only
        cases b
        · exact @decide_eq_false _ (Classical.propDecidable _)
            (by simp [mk5Cycle, graphOfEdges_adj])
        · exact @decide_eq_true _ (Classical.propDecidable _)
            (by simp [mk5Cycle, graphOfEdges_adj]) }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_bool]
  decide

/-! ### 3. Degree-Sequence `(1, 1, 2, 2, 2)` and Order-6 / Order-8 `2`-Regular Counts -/

private def IsDeg11222 (x y : Fin 5) (Γ : SimpleGraph (Fin 5)) : Prop :=
  ∀ [DecidableRel Γ.Adj],
    Γ.degree x = 1 ∧ Γ.degree y = 1 ∧ ∀ z : Fin 5, z ≠ x → z ≠ y → Γ.degree z = 2

private lemma isDeg11222_iff {x y : Fin 5} {Γ : SimpleGraph (Fin 5)} [d : DecidableRel Γ.Adj] :
    IsDeg11222 x y Γ ↔
      Γ.degree x = 1 ∧ Γ.degree y = 1 ∧ ∀ z : Fin 5, z ≠ x → z ≠ y → Γ.degree z = 2 := by
  refine ⟨fun h ↦ h, fun h inst ↦ ?_⟩
  cases Subsingleton.elim inst d
  exact h

private lemma isDeg11222_comap_iff (π : Equiv.Perm (Fin 5)) (x y : Fin 5)
    (Γ : SimpleGraph (Fin 5)) :
    IsDeg11222 (π.symm x) (π.symm y) (Γ.comap π.toEmbedding) ↔ IsDeg11222 x y Γ := by
  classical
  rw [isDeg11222_iff, isDeg11222_iff]
  let iso : Γ.comap π.toEmbedding ≃g Γ := { toEquiv := π, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hdeg : ∀ u : Fin 5, (Γ.comap π.toEmbedding).degree u = Γ.degree (π u) := fun u ↦
    (iso.degree_eq u).symm
  refine ⟨fun ⟨hx, hy, hz⟩ ↦ ⟨?_, ?_, fun z hzx hzy ↦ ?_⟩,
      fun ⟨hx, hy, hz⟩ ↦ ⟨?_, ?_, fun z hzx hzy ↦ ?_⟩⟩
  · rw [hdeg, π.apply_symm_apply] at hx; exact hx
  · rw [hdeg, π.apply_symm_apply] at hy; exact hy
  · have hz' := hz (π.symm z) (fun h ↦ hzx (by simpa using congrArg π h))
      (fun h ↦ hzy (by simpa using congrArg π h))
    rw [hdeg, π.apply_symm_apply] at hz'; exact hz'
  · rw [hdeg, π.apply_symm_apply]; exact hx
  · rw [hdeg, π.apply_symm_apply]; exact hy
  · rw [hdeg]
    exact hz (π z) (fun h ↦ hzx (π.eq_symm_apply.mpr h))
      (fun h ↦ hzy (π.eq_symm_apply.mpr h))

private lemma card_isDeg11222_eq (x y : Fin 5) (hxy : x ≠ y) :
    Nat.card {Γ : SimpleGraph (Fin 5) // IsDeg11222 x y Γ} =
      Nat.card {Γ : SimpleGraph (Fin 5) // IsDeg11222 0 1 Γ} := by
  let π : Equiv.Perm (Fin 5) := Equiv.swap 0 x * Equiv.swap 1 (Equiv.swap 0 x y)
  have hne0 : Equiv.swap (0 : Fin 5) x y ≠ 0 := fun h ↦ by
    have heq := congrArg (Equiv.swap (0 : Fin 5) x) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at heq
    exact hxy heq.symm
  have hπ0 : π 0 = x := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm, Equiv.swap_apply_left]
  have hπ1 : π 1 = y := by
    simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  have h0 : π.symm x = 0 := π.symm_apply_eq.mpr hπ0.symm
  have h1 : π.symm y = 1 := π.symm_apply_eq.mpr hπ1.symm
  have hiff : ∀ Γ : SimpleGraph (Fin 5),
      IsDeg11222 x y Γ ↔ IsDeg11222 0 1 (Γ.comap π.toEmbedding) := fun Γ ↦ by
    have h := (isDeg11222_comap_iff π x y Γ).symm
    rwa [h0, h1] at h
  have hiff' : ∀ Γ : SimpleGraph (Fin 5),
      IsDeg11222 0 1 Γ ↔ IsDeg11222 x y (Γ.comap π.symm.toEmbedding) := fun Γ ↦ by
    have h := (isDeg11222_comap_iff π.symm 0 1 Γ).symm
    simpa [hπ0, hπ1] using h
  exact Nat.card_congr
    { toFun := fun ⟨Γ, hΓ⟩ ↦ ⟨Γ.comap π.toEmbedding, (hiff Γ).mp hΓ⟩
      invFun := fun ⟨Γ, hΓ⟩ ↦ ⟨Γ.comap π.symm.toEmbedding, (hiff' Γ).mp hΓ⟩
      left_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (by ext u v; simp)
      right_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (by ext u v; simp) }

private def mk11222Edges : Option (Fin 3 × Fin 3) → List (Fin 5 × Fin 5)
  | none => [(0, 1), (2, 3), (2, 4), (3, 4)]
  | some (a, b) =>
      let c : ℕ := (3 - a.1 - b.1) % 3
      let a' : Fin 5 := ⟨a.1 + 2, by omega⟩
      let b' : Fin 5 := ⟨b.1 + 2, by omega⟩
      let c' : Fin 5 := ⟨c + 2, by omega⟩
      [(0, a'), (1, b'), (c', a'), (c', b')]

private abbrev mk11222Raw (o : Option (Fin 3 × Fin 3)) : SimpleGraph (Fin 5) :=
  graphOfEdges (mk11222Edges o)

private lemma mk11222Raw_none_isDeg : IsDeg11222 0 1 (mk11222Raw none) := by
  rw [isDeg11222_iff]
  refine ⟨?_, ?_, fun z hz0 hz1 ↦ ?_⟩
  · rw [degree_eq_sum, Fin.sum_univ_five]
    simp only [mk11222Raw, mk11222Edges, graphOfEdges_adj]; decide
  · rw [degree_eq_sum, Fin.sum_univ_five]
    simp only [mk11222Raw, mk11222Edges, graphOfEdges_adj]; decide
  · fin_cases z
    · exact absurd rfl hz0
    · exact absurd rfl hz1
    all_goals
      rw [degree_eq_sum, Fin.sum_univ_five]
      simp only [mk11222Raw, mk11222Edges, graphOfEdges_adj]; decide

private lemma mk11222Raw_some_isDeg (a b : Fin 3) (hab : a ≠ b) :
    IsDeg11222 0 1 (mk11222Raw (some (a, b))) := by
  rw [isDeg11222_iff]
  refine ⟨?_, ?_, fun z hz0 hz1 ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab |
        (rw [degree_eq_sum, Fin.sum_univ_five];
          simp only [mk11222Raw, mk11222Edges, graphOfEdges_adj]; decide)
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab |
        (rw [degree_eq_sum, Fin.sum_univ_five];
          simp only [mk11222Raw, mk11222Edges, graphOfEdges_adj]; decide)
  · fin_cases a <;> fin_cases b
    all_goals
      first
      | exact absurd rfl hab
      | (fin_cases z <;>
          first
          | exact absurd rfl hz0
          | exact absurd rfl hz1
          | (rw [degree_eq_sum, Fin.sum_univ_five];
              simp only [mk11222Raw, mk11222Edges, graphOfEdges_adj]; decide))

private lemma mk11222Raw_isDeg11222 (o : Option {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) :
    IsDeg11222 0 1 (mk11222Raw (o.map Subtype.val)) := by
  rcases o with _ | ⟨⟨a, b⟩, hab⟩
  · rw [Option.map_none]; exact mk11222Raw_none_isDeg
  · rw [Option.map_some]; exact mk11222Raw_some_isDeg a b hab

private lemma mk11222Raw_some_adjs (a b : Fin 3) (hab : a ≠ b) :
    let c : ℕ := (3 - a.1 - b.1) % 3
    let a' : Fin 5 := ⟨a.1 + 2, by omega⟩
    let b' : Fin 5 := ⟨b.1 + 2, by omega⟩
    let c' : Fin 5 := ⟨c + 2, by omega⟩
    let M := mk11222Raw (some (a, b))
    (∀ x : Fin 5, M.Adj 0 x ↔ x = a') ∧
    (∀ x : Fin 5, M.Adj 1 x ↔ x = b') ∧
    (∀ x : Fin 5, M.Adj a' x ↔ x = 0 ∨ x = c') ∧
    (∀ x : Fin 5, M.Adj b' x ↔ x = 1 ∨ x = c') ∧
    (∀ x : Fin 5, M.Adj c' x ↔ x = a' ∨ x = b') := by
  fin_cases a <;> fin_cases b
  all_goals
    first
    | exact absurd rfl hab
    | (dsimp only [mk11222Raw, mk11222Edges]; decide)

private lemma fin3_others (a : Fin 3) :
    let c : Fin 3 := ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
    let d : Fin 3 := ⟨(a.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩
    c ≠ a ∧ d ≠ a ∧ c ≠ d ∧ ∀ x : Fin 3, x = a ∨ x = c ∨ x = d := by
  fin_cases a <;> decide

private lemma fin3_third (a b : Fin 3) (hab : a ≠ b) :
    let c : Fin 3 := ⟨(3 - a.1 - b.1) % 3, Nat.mod_lt _ (by omega)⟩
    c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma exists_adj_add2 {Γ : SimpleGraph (Fin 5)} [DecidableRel Γ.Adj]
    {u : Fin 5} (hu : u = 0 ∨ u = 1) (hdeg : Γ.degree u = 1) (hn01 : ¬ Γ.Adj 0 1) :
    ∃ a : Fin 3, Γ.Adj u ⟨a.1 + 2, by omega⟩ := by
  obtain ⟨x, hxu, _⟩ := exists_adj_notMem_of_card_lt Γ u (∅ : Finset (Fin 5)) (by simp [hdeg])
  fin_cases x
  · rcases hu with rfl | rfl
    · exact absurd hxu (Γ.loopless.irrefl 0)
    · exact absurd hxu.symm hn01
  · rcases hu with rfl | rfl
    · exact absurd hxu hn01
    · exact absurd hxu (Γ.loopless.irrefl 1)
  · exact ⟨0, hxu⟩
  · exact ⟨1, hxu⟩
  · exact ⟨2, hxu⟩

private lemma deg11222_eq_none {Γ : SimpleGraph (Fin 5)}
    (hΓ : IsDeg11222 0 1 Γ) (h01 : Γ.Adj 0 1) : Γ = mk11222Raw none := by
  classical
  have hreg := isDeg11222_iff.mp hΓ
  have h0x := adj_iff_of_deg_one hreg.1 h01
  have h1x := adj_iff_of_deg_one hreg.2.1 h01.symm
  have h23 : Γ.Adj 2 3 := by
    have hsub : Γ.neighborFinset 2 ⊆ {3, 4} := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      fin_cases x
      · exact absurd hx.symm (by simp [h0x])
      · exact absurd hx.symm (by simp [h1x])
      · exact absurd hx (Γ.loopless.irrefl 2)
      · simp
      · simp
    exact adj_of_neighborFinset_subset hsub (by simp [hreg.2.2 2 (by decide) (by decide)])
      (v := (3 : Fin 5)) (by decide)
  have h24 : Γ.Adj 2 4 := by
    have hsub : Γ.neighborFinset 2 ⊆ {3, 4} := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      fin_cases x
      · exact absurd hx.symm (by simp [h0x])
      · exact absurd hx.symm (by simp [h1x])
      · exact absurd hx (Γ.loopless.irrefl 2)
      · simp
      · simp
    exact adj_of_neighborFinset_subset hsub (by simp [hreg.2.2 2 (by decide) (by decide)])
      (v := (4 : Fin 5)) (by decide)
  have h34 : Γ.Adj 3 4 := by
    have hsub : Γ.neighborFinset 3 ⊆ {2, 4} := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      fin_cases x
      · exact absurd hx.symm (by simp [h0x])
      · exact absurd hx.symm (by simp [h1x])
      · simp
      · exact absurd hx (Γ.loopless.irrefl 3)
      · simp
    exact adj_of_neighborFinset_subset hsub (by simp [hreg.2.2 3 (by decide) (by decide)])
      (v := (4 : Fin 5)) (by decide)
  have h0ne : ∀ x : Fin 5, x ≠ 1 → ¬ Γ.Adj 0 x := fun x hx h ↦ hx ((h0x x).mp h)
  have h1ne : ∀ x : Fin 5, x ≠ 0 → ¬ Γ.Adj 1 x := fun x hx h ↦ hx ((h1x x).mp h)
  have hn20 : ¬ Γ.Adj 2 0 := fun h ↦ h0ne 2 (by decide) h.symm
  have hn30 : ¬ Γ.Adj 3 0 := fun h ↦ h0ne 3 (by decide) h.symm
  have hn40 : ¬ Γ.Adj 4 0 := fun h ↦ h0ne 4 (by decide) h.symm
  have hn21 : ¬ Γ.Adj 2 1 := fun h ↦ h1ne 2 (by decide) h.symm
  have hn31 : ¬ Γ.Adj 3 1 := fun h ↦ h1ne 3 (by decide) h.symm
  have hn41 : ¬ Γ.Adj 4 1 := fun h ↦ h1ne 4 (by decide) h.symm
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [mk11222Raw, mk11222Edges, graphOfEdges_adj, h01, h01.symm, h23, h23.symm, h24,
      h24.symm, h34, h34.symm, h0ne 2 (by decide), h0ne 3 (by decide), h0ne 4 (by decide),
      h1ne 2 (by decide), h1ne 3 (by decide), h1ne 4 (by decide),
      hn20, hn30, hn40, hn21, hn31, hn41]

private lemma deg11222_ne_and_eq_some {Γ : SimpleGraph (Fin 5)}
    (hΓ : IsDeg11222 0 1 Γ) (_hn01 : ¬ Γ.Adj 0 1) {a b : Fin 3}
    (ha : Γ.Adj 0 ⟨a.1 + 2, by omega⟩) (hb : Γ.Adj 1 ⟨b.1 + 2, by omega⟩) :
    a ≠ b ∧ Γ = mk11222Raw (some (a, b)) := by
  classical
  have hreg := isDeg11222_iff.mp hΓ
  have h0x := adj_iff_of_deg_one hreg.1 ha
  have h1x := adj_iff_of_deg_one hreg.2.1 hb
  have hab : a ≠ b := by
    intro heq
    subst heq
    let a' : Fin 5 := ⟨a.1 + 2, by omega⟩
    let c : Fin 3 := ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
    let d : Fin 3 := ⟨(a.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩
    let c' : Fin 5 := ⟨c.1 + 2, by omega⟩
    let d' : Fin 5 := ⟨d.1 + 2, by omega⟩
    have hoth := fin3_others a
    have hca : c' ≠ a' := fun h ↦ hoth.1 (Fin.ext (by
      have := congrArg Fin.val h; dsimp [c', a'] at this; omega))
    have ha'x := adj_iff_of_deg_two (hreg.2.2 a' (by simp [a']) (by simp [a'])) (by decide)
      ha.symm hb.symm
    have hsubc : Γ.neighborFinset c' ⊆ {d'} := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      have hx0 : x ≠ 0 := fun h ↦ hca (by simpa [a', c'] using (h0x c').mp (h ▸ hx.symm))
      have hx1 : x ≠ 1 := fun h ↦ hca (by simpa [a', c'] using (h1x c').mp (h ▸ hx.symm))
      have hxa : x ≠ a' := fun h ↦ by
        rcases (ha'x c').mp (h ▸ hx.symm) with h0' | h0' <;> simp [c'] at h0'
      have hxc : x ≠ c' := (Γ.ne_of_adj hx).symm
      have hx3 : x.1 = 0 ∨ x.1 = 1 ∨ 2 ≤ x.1 := by omega
      rcases hx3 with h0' | h1' | hx2
      · exact absurd (Fin.ext h0') hx0
      · exact absurd (Fin.ext h1') hx1
      · rcases hoth.2.2.2 ⟨x.1 - 2, by omega⟩ with h | h | h
        · exact absurd (Fin.ext (by have hv := congrArg Fin.val h; dsimp [a'] at hv ⊢; omega)) hxa
        · exact absurd (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [c', c] at hv ⊢; omega)) hxc
        · rw [Finset.mem_singleton]
          exact Fin.ext (by have hv := congrArg Fin.val h; dsimp [d', d] at hv ⊢; omega)
    have hle := degree_le_of_neighborFinset_subset hsubc
    rw [hreg.2.2 c' (by simp [c']) (by simp [c'])] at hle
    simp at hle
  refine ⟨hab, ?_⟩
  let c : Fin 3 := ⟨(3 - a.1 - b.1) % 3, Nat.mod_lt _ (by omega)⟩
  let a' : Fin 5 := ⟨a.1 + 2, by omega⟩
  let b' : Fin 5 := ⟨b.1 + 2, by omega⟩
  let c' : Fin 5 := ⟨c.1 + 2, by omega⟩
  have h3 := fin3_third a b hab
  have hca : c' ≠ a' := fun h ↦ h3.1 (Fin.ext (by
    have := congrArg Fin.val h; dsimp [c', a'] at this; omega))
  have hcb : c' ≠ b' := fun h ↦ h3.2.1 (Fin.ext (by
    have := congrArg Fin.val h; dsimp [c', b'] at this; omega))
  have hab' : a' ≠ b' := fun h ↦ hab (Fin.ext (by
    have := congrArg Fin.val h; dsimp [a', b'] at this; omega))
  have hsubc : Γ.neighborFinset c' ⊆ {a', b'} := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
    have hx0 : x ≠ 0 := fun h ↦ hca (by simpa [a', c'] using (h0x c').mp (h ▸ hx.symm))
    have hx1 : x ≠ 1 := fun h ↦ hcb (by simpa [b', c'] using (h1x c').mp (h ▸ hx.symm))
    have hxc : x ≠ c' := (Γ.ne_of_adj hx).symm
    rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ 2 ≤ x.1) with h0' | h1' | hx2
    · exact absurd (Fin.ext h0') hx0
    · exact absurd (Fin.ext h1') hx1
    · rcases h3.2.2 ⟨x.1 - 2, by omega⟩ with h | h | h
      · rw [Finset.mem_insert]
        exact Or.inl (Fin.ext (by have hv := congrArg Fin.val h; dsimp [a'] at hv ⊢; omega))
      · rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Fin.ext (by have hv := congrArg Fin.val h; dsimp [b'] at hv ⊢; omega))
      · exact absurd (Fin.ext (by have hv := congrArg Fin.val h; dsimp [c'] at hv ⊢; omega)) hxc
  have hcardc : ({a', b'} : Finset (Fin 5)).card = Γ.degree c' := by
    rw [Finset.card_pair hab', hreg.2.2 c' (by simp [c']) (by simp [c'])]
  have hc'a : Γ.Adj c' a' := adj_of_neighborFinset_subset hsubc hcardc (by simp)
  have hc'b : Γ.Adj c' b' := adj_of_neighborFinset_subset hsubc hcardc (by simp)
  have hc'x := adj_iff_of_deg_two (hreg.2.2 c' (by simp [c']) (by simp [c'])) hab' hc'a hc'b
  have ha'x := adj_iff_of_deg_two (hreg.2.2 a' (by simp [a']) (by simp [a']))
    (by simp [c']) ha.symm hc'a.symm
  have hb'x := adj_iff_of_deg_two (hreg.2.2 b' (by simp [b']) (by simp [b']))
    (by simp [c']) hb.symm hc'b.symm
  have hM := mk11222Raw_some_adjs a b hab
  ext u v
  rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ 2 ≤ u.1) with hu0 | hu1 | hu2
  · have hu : u = 0 := Fin.ext hu0; subst hu; rw [h0x, hM.1]
  · have hu : u = 1 := Fin.ext hu1; subst hu; rw [h1x, hM.2.1]
  · rcases h3.2.2 ⟨u.1 - 2, by omega⟩ with h | h | h
    · have hu : u = a' := Fin.ext (by have hv := congrArg Fin.val h; dsimp [a'] at hv ⊢; omega)
      subst hu; rw [ha'x, hM.2.2.1]
    · have hu : u = b' := Fin.ext (by have hv := congrArg Fin.val h; dsimp [b'] at hv ⊢; omega)
      subst hu; rw [hb'x, hM.2.2.2.1]
    · have hu : u = c' := Fin.ext (by have hv := congrArg Fin.val h; dsimp [c'] at hv ⊢; omega)
      subst hu; rw [hc'x, hM.2.2.2.2]

private noncomputable def deg11222Partner (Γ : SimpleGraph (Fin 5)) (hΓ : IsDeg11222 0 1 Γ)
    (hn01 : ¬ Γ.Adj 0 1) (u : Fin 5) (hu : u = 0 ∨ u = 1) :
    {a : Fin 3 // Γ.Adj u ⟨a.1 + 2, by omega⟩} :=
  have := Classical.decRel Γ.Adj
  have hreg := isDeg11222_iff.mp hΓ
  have hex := exists_adj_add2 hu (hu.elim (fun h0 ↦ h0 ▸ hreg.1) (fun h1 ↦ h1 ▸ hreg.2.1)) hn01
  ⟨hex.choose, hex.choose_spec⟩

private noncomputable def deg11222ToOpt
    (x : {Γ : SimpleGraph (Fin 5) // IsDeg11222 0 1 Γ}) :
    Option {p : Fin 3 × Fin 3 // p.1 ≠ p.2} :=
  let Γ := x.1
  have := Classical.decRel Γ.Adj
  if h01 : Γ.Adj 0 1 then none
  else
    let p0 := deg11222Partner Γ x.2 h01 0 (Or.inl rfl)
    let p1 := deg11222Partner Γ x.2 h01 1 (Or.inr rfl)
    some ⟨(p0.1, p1.1), (deg11222_ne_and_eq_some x.2 h01 p0.2 p1.2).1⟩

private lemma card_isDeg11222_zero_one :
    Nat.card {Γ : SimpleGraph (Fin 5) // IsDeg11222 0 1 Γ} = 7 := by
  let P := Option {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
  have hP_card : Fintype.card P = 7 := by decide
  let he : {Γ : SimpleGraph (Fin 5) // IsDeg11222 0 1 Γ} ≃ P :=
    { toFun := deg11222ToOpt
      invFun := fun o ↦ ⟨mk11222Raw (o.map Subtype.val), mk11222Raw_isDeg11222 o⟩
      left_inv := fun ⟨Γ, hΓ⟩ ↦ Subtype.ext <| by
        classical
        dsimp only [deg11222ToOpt]
        by_cases h01 : Γ.Adj 0 1
        · simp only [h01, ↓reduceDIte]
          exact (deg11222_eq_none hΓ h01).symm
        · simp only [h01, ↓reduceDIte]
          let p0 := deg11222Partner Γ hΓ h01 0 (Or.inl rfl)
          let p1 := deg11222Partner Γ hΓ h01 1 (Or.inr rfl)
          exact (deg11222_ne_and_eq_some hΓ h01 p0.2 p1.2).2.symm
      right_inv := fun o ↦ by
        rcases o with _ | ⟨⟨a, b⟩, hab⟩
        · have h01 : (mk11222Raw none).Adj 0 1 := by
            dsimp only [mk11222Raw, mk11222Edges]; decide
          simp only [deg11222ToOpt, Option.map_none, h01, ↓reduceDIte]
        · have hn01 : ¬ (mk11222Raw (some (a, b))).Adj 0 1 := by
            fin_cases a <;> fin_cases b
            all_goals
              first
              | exact absurd rfl hab
              | (dsimp only [mk11222Raw, mk11222Edges]; decide)
          simp only [deg11222ToOpt, Option.map_some, hn01, ↓reduceDIte]
          congr 1
          apply Subtype.ext
          let p0 := deg11222Partner (mk11222Raw (some (a, b)))
            (mk11222Raw_some_isDeg a b hab) hn01 0 (Or.inl rfl)
          let p1 := deg11222Partner (mk11222Raw (some (a, b)))
            (mk11222Raw_some_isDeg a b hab) hn01 1 (Or.inr rfl)
          have hM := mk11222Raw_some_adjs a b hab
          have ha : p0.1 = a := Fin.ext (by
            have hv := congrArg Fin.val ((hM.1 _).mp p0.2); dsimp at hv; omega)
          have hb : p1.1 = b := Fin.ext (by
            have hv := congrArg Fin.val ((hM.2.1 _).mp p1.2); dsimp at hv; omega)
          exact Prod.ext ha hb }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, hP_card]

private def lift5to6 (Γ' : SimpleGraph (Fin 5)) : SimpleGraph (Fin 6) where
  Adj u v :=
    if u = 0 then v = 1 ∨ v = 2
    else if v = 0 then u = 1 ∨ u = 2
    else Γ'.Adj ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩
  symm := ⟨fun u v h ↦ by
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp only [hu, hv, ↓reduceIte] at h ⊢
    · exact absurd h (by decide)
    · exact h
    · exact h
    · exact Γ'.adj_symm h⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu : u = 0 <;> simp [hu] at h⟩

private lemma degree_fin6_split (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (i : Fin 5) :
    G.degree (Fin.succEmb 5 i) =
      (if G.Adj 0 (Fin.succEmb 5 i) then 1 else 0) +
        ∑ j : Fin 5, if G.Adj (Fin.succEmb 5 i) (Fin.succEmb 5 j) then 1 else 0 := by
  rw [degree_eq_sum G, Fin.sum_univ_succ]
  have hc : G.Adj i.succ 0 ↔ G.Adj 0 i.succ := G.adj_comm _ _
  simp only [Fin.succEmb, Function.Embedding.coeFn_mk, hc]
  rfl

/-- Exact number of `2`-regular simple graphs on `Fin 6` is `70`. -/
theorem card_regular_two_six :
    Nat.card {Γ : SimpleGraph (Fin 6) // IsRegularGraph 2 Γ} = 70 := by
  classical
  have hS₀ : ({1, 2} : Finset (Fin 6)) ∈ (Finset.univ.erase (0 : Fin 6)).powersetCard 2 := by
    decide
  rw [card_regular_eq_choose_mul ({1, 2} : Finset (Fin 6)) hS₀]
  let he : {Γ : SimpleGraph (Fin 6) //
      IsRegularGraph 2 Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 6))} ≃
      {Γ' : SimpleGraph (Fin 5) // IsDeg11222 0 1 Γ'} :=
    { toFun := fun ⟨Γ, hΓ, h0⟩ ↦
        ⟨Γ.comap (Fin.succEmb 5), isDeg11222_iff.mpr <| by
          have hreg := isRegularGraph_iff.mp hΓ
          have hdeg : ∀ i : Fin 5,
              (∑ j : Fin 5, if Γ.Adj (Fin.succEmb 5 i) (Fin.succEmb 5 j) then 1 else 0) +
                (if i = 0 ∨ i = 1 then 1 else 0) = 2 := fun i ↦ by
            have hs := degree_fin6_split Γ i
            rw [hreg.degree_eq] at hs
            have hadj : Γ.Adj 0 (Fin.succEmb 5 i) ↔ i = 0 ∨ i = 1 := by
              rw [h0]
              simp only [Fin.succEmb, Function.Embedding.coeFn_mk, Finset.mem_insert,
                Finset.mem_singleton, Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_one,
                Fin.val_two]
              omega
            simp only [hadj] at hs; omega
          refine ⟨?_, ?_, fun z hz0 hz1 ↦ ?_⟩
          · rw [degree_eq_sum]; simp only [SimpleGraph.comap_adj]
            have h := hdeg 0; simp only [true_or, ↓reduceIte] at h; omega
          · rw [degree_eq_sum]; simp only [SimpleGraph.comap_adj]
            have h := hdeg 1; simp only [or_true, ↓reduceIte] at h; omega
          · rw [degree_eq_sum]; simp only [SimpleGraph.comap_adj]
            have h := hdeg z; simp only [hz0, hz1, or_self, ↓reduceIte] at h; omega⟩
      invFun := fun ⟨Γ', hΓ'⟩ ↦
        ⟨lift5to6 Γ', isRegularGraph_iff.mpr <| fun u ↦ by
          have hreg' := isDeg11222_iff.mp hΓ'
          rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩
          · rw [degree_eq_sum, Fin.sum_univ_succ]
            have h00 : ¬ (lift5to6 Γ').Adj 0 0 := (lift5to6 Γ').loopless.irrefl 0
            have h0j : ∀ j : Fin 5, (lift5to6 Γ').Adj 0 j.succ ↔ j = 0 ∨ j = 1 := fun j ↦ by
              simp only [lift5to6, ↓reduceIte, Fin.ext_iff, Fin.val_succ, Fin.val_zero,
                Fin.val_one, Fin.val_two]
              omega
            simp only [h00, ↓reduceIte, zero_add, h0j]
            decide
          · change (lift5to6 Γ').degree (Fin.succEmb 5 i) = 2
            rw [degree_fin6_split]
            have hcom : ∀ a b : Fin 5,
                (lift5to6 Γ').Adj (Fin.succEmb 5 a) (Fin.succEmb 5 b) ↔ Γ'.Adj a b :=
              fun a b ↦ by simp [lift5to6, Fin.succEmb, Fin.succ_ne_zero]
            have hadj : (lift5to6 Γ').Adj 0 (Fin.succEmb 5 i) ↔ i = 0 ∨ i = 1 := by
              simp only [lift5to6, ↓reduceIte, Fin.succEmb, Function.Embedding.coeFn_mk,
                Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two]
              omega
            have hsum : (∑ j : Fin 5,
                if (lift5to6 Γ').Adj (Fin.succEmb 5 i) (Fin.succEmb 5 j) then 1 else 0) =
                Γ'.degree i := by
              rw [degree_eq_sum]; simp only [hcom]
            rw [hsum, hadj]
            by_cases hi0 : i = 0
            · subst hi0; simp [hreg'.1]
            · by_cases hi1 : i = 1
              · subst hi1; simp [hreg'.2.1]
              · simp [hi0, hi1, hreg'.2.2 i hi0 hi1],
        fun x ↦ by
          simp only [lift5to6, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]⟩
      left_inv := fun ⟨Γ, _, h0⟩ ↦ Subtype.ext <| by
        ext u v
        rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩
        · simp [lift5to6]
        · simp [lift5to6, h0 j.succ]
        · rw [Γ.adj_comm]; simp [lift5to6, h0 i.succ]
        · simp [lift5to6, Fin.succ_ne_zero]; rfl
      right_inv := fun ⟨Γ', _⟩ ↦ Subtype.ext <| by
        ext i j; simp [lift5to6, Fin.succ_ne_zero] }
  rw [Nat.card_congr he, card_isDeg11222_zero_one]
  decide

private def add3Emb5 : Fin 5 ↪ Fin 8 where
  toFun i := ⟨i.1 + 3, by omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private lemma add3Emb5_apply (i : Fin 5) : (add3Emb5 i : Fin 8) = ⟨i.1 + 3, by omega⟩ := rfl

private lemma degree_fin8_split (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (u : Fin 8) :
    G.degree u =
      (if G.Adj u 0 then 1 else 0) + (if G.Adj u 1 then 1 else 0) +
        (if G.Adj u 2 then 1 else 0) +
        ∑ j : Fin 5, if G.Adj u (add3Emb5 j) then 1 else 0 := by
  rw [degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : Fin.succ (0 : Fin 7) = 1 := rfl
  have h2 : (Fin.succ (0 : Fin 6)).succ = 2 := rfl
  have h3 : ∀ j : Fin 5, j.succ.succ.succ = add3Emb5 j := fun j ↦
    Fin.ext (by simp [add3Emb5_apply])
  simp only [h1, h2, h3, Nat.add_assoc]

private def mk8From5 (e12 : Bool) (adj1 adj2 : Fin 5 → Bool) (Γ' : SimpleGraph (Fin 5)) :
    SimpleGraph (Fin 8) where
  Adj u v :=
    if hu : u.1 < 3 then
      if hv : v.1 < 3 then
        (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ u.1 = 2)) ∨
          (e12 = true ∧ ((u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1)))
      else
        (u.1 = 1 ∧ adj1 ⟨v.1 - 3, by omega⟩ = true) ∨
          (u.1 = 2 ∧ adj2 ⟨v.1 - 3, by omega⟩ = true)
    else if hv : v.1 < 3 then
      (v.1 = 1 ∧ adj1 ⟨u.1 - 3, by omega⟩ = true) ∨
        (v.1 = 2 ∧ adj2 ⟨u.1 - 3, by omega⟩ = true)
    else Γ'.Adj ⟨u.1 - 3, by omega⟩ ⟨v.1 - 3, by omega⟩
  symm := ⟨fun u v h ↦ by
    by_cases hu : u.1 < 3 <;> by_cases hv : v.1 < 3 <;> simp only [hu, hv, ↓reduceDIte] at h ⊢
    · tauto
    · exact h
    · exact h
    · exact Γ'.adj_symm h⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu : u.1 < 3 <;> simp only [hu, ↓reduceDIte] at h
    · omega
    · exact Γ'.loopless.irrefl _ h⟩

private lemma mk8From5_adj_zero (e12 : Bool) (adj1 adj2 : Fin 5 → Bool)
    (Γ' : SimpleGraph (Fin 5)) (x : Fin 8) :
    (mk8From5 e12 adj1 adj2 Γ').Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 8)) := by
  fin_cases x <;> simp [mk8From5]

private lemma mk8From5_adj_one_two (e12 : Bool) (adj1 adj2 : Fin 5 → Bool)
    (Γ' : SimpleGraph (Fin 5)) :
    (mk8From5 e12 adj1 adj2 Γ').Adj 1 2 ↔ e12 = true := by
  simp [mk8From5]

private lemma mk8From5_adj_one_add3 (e12 : Bool) (adj1 adj2 : Fin 5 → Bool)
    (Γ' : SimpleGraph (Fin 5)) (i : Fin 5) :
    (mk8From5 e12 adj1 adj2 Γ').Adj 1 (add3Emb5 i) ↔ adj1 i = true := by
  simp [mk8From5, add3Emb5_apply]

private lemma mk8From5_adj_two_add3 (e12 : Bool) (adj1 adj2 : Fin 5 → Bool)
    (Γ' : SimpleGraph (Fin 5)) (i : Fin 5) :
    (mk8From5 e12 adj1 adj2 Γ').Adj 2 (add3Emb5 i) ↔ adj2 i = true := by
  simp [mk8From5, add3Emb5_apply]

private lemma mk8From5_adj_add3 (e12 : Bool) (adj1 adj2 : Fin 5 → Bool)
    (Γ' : SimpleGraph (Fin 5)) (i j : Fin 5) :
    (mk8From5 e12 adj1 adj2 Γ').Adj (add3Emb5 i) (add3Emb5 j) ↔ Γ'.Adj i j := by
  simp [mk8From5, add3Emb5_apply]

private lemma eq_mk8From5 {Γ : SimpleGraph (Fin 8)} {e12 : Bool} {adj1 adj2 : Fin 5 → Bool}
    {Γ' : SimpleGraph (Fin 5)}
    (h0 : ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 8)))
    (he12 : Γ.Adj 1 2 ↔ e12 = true)
    (h1 : ∀ i : Fin 5, Γ.Adj 1 (add3Emb5 i) ↔ adj1 i = true)
    (h2 : ∀ i : Fin 5, Γ.Adj 2 (add3Emb5 i) ↔ adj2 i = true)
    (h3 : ∀ i j : Fin 5, Γ.Adj (add3Emb5 i) (add3Emb5 j) ↔ Γ'.Adj i j) :
    Γ = mk8From5 e12 adj1 adj2 Γ' := by
  let M := mk8From5 e12 adj1 adj2 Γ'
  have hM0 := mk8From5_adj_zero e12 adj1 adj2 Γ'
  have hMe12 := mk8From5_adj_one_two e12 adj1 adj2 Γ'
  have hM1 := mk8From5_adj_one_add3 e12 adj1 adj2 Γ'
  have hM2 := mk8From5_adj_two_add3 e12 adj1 adj2 Γ'
  have hM3 := mk8From5_adj_add3 e12 adj1 adj2 Γ'
  have row0 : ∀ v : Fin 8, Γ.Adj 0 v ↔ M.Adj 0 v := fun v ↦ (h0 v).trans (hM0 v).symm
  have row1 : ∀ v : Fin 8, Γ.Adj 1 v ↔ M.Adj 1 v := fun v ↦ by
    rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ 3 ≤ v.1) with hv | hv | hv | hv
    · have : v = 0 := Fin.ext hv; subst this; rw [Γ.adj_comm, M.adj_comm]; exact row0 1
    · have : v = 1 := Fin.ext hv; subst this
      exact iff_of_false (Γ.loopless.irrefl 1) (M.loopless.irrefl 1)
    · have : v = 2 := Fin.ext hv; subst this; exact he12.trans hMe12.symm
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 5, add3Emb5 j = v :=
        ⟨⟨v.1 - 3, by omega⟩, Fin.ext (by simp [add3Emb5_apply]; omega)⟩
      exact (h1 j).trans (hM1 j).symm
  have row2 : ∀ v : Fin 8, Γ.Adj 2 v ↔ M.Adj 2 v := fun v ↦ by
    rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ 3 ≤ v.1) with hv | hv | hv | hv
    · have : v = 0 := Fin.ext hv; subst this; rw [Γ.adj_comm, M.adj_comm]; exact row0 2
    · have : v = 1 := Fin.ext hv; subst this; rw [Γ.adj_comm, M.adj_comm]; exact row1 2
    · have : v = 2 := Fin.ext hv; subst this
      exact iff_of_false (Γ.loopless.irrefl 2) (M.loopless.irrefl 2)
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 5, add3Emb5 j = v :=
        ⟨⟨v.1 - 3, by omega⟩, Fin.ext (by simp [add3Emb5_apply]; omega)⟩
      exact (h2 j).trans (hM2 j).symm
  ext u v
  rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ 3 ≤ u.1) with hu | hu | hu | hu
  · have : u = 0 := Fin.ext hu; subst this; exact row0 v
  · have : u = 1 := Fin.ext hu; subst this; exact row1 v
  · have : u = 2 := Fin.ext hu; subst this; exact row2 v
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, add3Emb5 i = u :=
      ⟨⟨u.1 - 3, by omega⟩, Fin.ext (by simp [add3Emb5_apply]; omega)⟩
    rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ 3 ≤ v.1) with hv | hv | hv | hv
    · have : v = 0 := Fin.ext hv; subst this; rw [Γ.adj_comm, M.adj_comm]; exact row0 _
    · have : v = 1 := Fin.ext hv; subst this; rw [Γ.adj_comm, M.adj_comm]; exact row1 _
    · have : v = 2 := Fin.ext hv; subst this; rw [Γ.adj_comm, M.adj_comm]; exact row2 _
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 5, add3Emb5 j = v :=
        ⟨⟨v.1 - 3, by omega⟩, Fin.ext (by simp [add3Emb5_apply]; omega)⟩
      exact (h3 i j).trans (hM3 i j).symm

private lemma mk8From5_degree (e12 : Bool) (adj1 adj2 : Fin 5 → Bool)
    (Γ' : SimpleGraph (Fin 5)) [DecidableRel Γ'.Adj]
    [DecidableRel (mk8From5 e12 adj1 adj2 Γ').Adj] :
    let M := mk8From5 e12 adj1 adj2 Γ'
    M.degree 0 = 2 ∧
    M.degree 1 = 1 + (if e12 = true then 1 else 0) +
      (∑ j : Fin 5, if adj1 j = true then 1 else 0) ∧
    M.degree 2 = 1 + (if e12 = true then 1 else 0) +
      (∑ j : Fin 5, if adj2 j = true then 1 else 0) ∧
    ∀ i : Fin 5, M.degree (add3Emb5 i) =
      (if adj1 i = true then 1 else 0) + (if adj2 i = true then 1 else 0) + Γ'.degree i := by
  intro M
  have h01 : M.Adj 0 1 := (mk8From5_adj_zero e12 adj1 adj2 Γ' 1).mpr (by decide)
  have h02 : M.Adj 0 2 := (mk8From5_adj_zero e12 adj1 adj2 Γ' 2).mpr (by decide)
  have h10 : M.Adj 1 0 := h01.symm
  have h20 : M.Adj 2 0 := h02.symm
  have h12 : M.Adj 1 2 ↔ e12 = true := mk8From5_adj_one_two e12 adj1 adj2 Γ'
  have h21 : M.Adj 2 1 ↔ e12 = true := (M.adj_comm 2 1).trans h12
  have h1j : ∀ j : Fin 5, M.Adj 1 (add3Emb5 j) ↔ adj1 j = true :=
    mk8From5_adj_one_add3 e12 adj1 adj2 Γ'
  have hj1 : ∀ j : Fin 5, M.Adj (add3Emb5 j) 1 ↔ adj1 j = true := fun j ↦
    (M.adj_comm _ _).trans (h1j j)
  have h2j : ∀ j : Fin 5, M.Adj 2 (add3Emb5 j) ↔ adj2 j = true :=
    mk8From5_adj_two_add3 e12 adj1 adj2 Γ'
  have hj2 : ∀ j : Fin 5, M.Adj (add3Emb5 j) 2 ↔ adj2 j = true := fun j ↦
    (M.adj_comm _ _).trans (h2j j)
  have hjj : ∀ i j : Fin 5, M.Adj (add3Emb5 i) (add3Emb5 j) ↔ Γ'.Adj i j :=
    mk8From5_adj_add3 e12 adj1 adj2 Γ'
  have hn0 : ∀ j : Fin 5, ¬ M.Adj 0 (add3Emb5 j) := fun j h ↦ by
    have := (mk8From5_adj_zero e12 adj1 adj2 Γ' (add3Emb5 j)).mp h
    simp [add3Emb5_apply, Fin.ext_iff] at this
  have hn0' : ∀ j : Fin 5, ¬ M.Adj (add3Emb5 j) 0 := fun j h ↦ hn0 j h.symm
  refine ⟨?_, ?_, ?_, fun i ↦ ?_⟩
  · rw [degree_fin8_split]
    simp only [M.loopless.irrefl 0, h01, h02, hn0, ↓reduceIte, Finset.sum_const_zero, add_zero]
  · rw [degree_fin8_split]
    simp only [h10, M.loopless.irrefl 1, h12, h1j, ↓reduceIte, add_zero]
  · rw [degree_fin8_split]
    simp only [h20, h21, M.loopless.irrefl 2, h2j, ↓reduceIte, add_zero]
  · rw [degree_fin8_split, degree_eq_sum Γ']
    simp only [hn0' i, hj1 i, hj2 i, hjj i, ↓reduceIte, zero_add]

private lemma mk8From5_isRegular_inl (Γ' : SimpleGraph (Fin 5)) (hΓ' : IsRegularGraph 2 Γ') :
    IsRegularGraph 2 (mk8From5 true (fun _ ↦ false) (fun _ ↦ false) Γ') := by
  classical
  refine isRegularGraph_iff.mpr fun u ↦ ?_
  have hreg' := isRegularGraph_iff.mp hΓ'
  have hd := mk8From5_degree true (fun _ ↦ false) (fun _ ↦ false) Γ'
  rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ 3 ≤ u.1) with h | h | h | h
  · have : u = 0 := Fin.ext h; subst this; exact hd.1
  · have : u = 1 := Fin.ext h; subst this; simpa using hd.2.1
  · have : u = 2 := Fin.ext h; subst this; simpa using hd.2.2.1
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, add3Emb5 i = u :=
      ⟨⟨u.1 - 3, by omega⟩, Fin.ext (by simp [add3Emb5_apply]; omega)⟩
    simpa [hreg'.degree_eq i] using hd.2.2.2 i

private lemma mk8From5_isRegular_same (x : Fin 5) (Γ' : SimpleGraph (Fin 4))
    (hΓ' : IsRegularGraph 2 Γ') :
    IsRegularGraph 2 (mk8From5 false (· == x) (· == x) (Γ'.map (Fin.succAboveEmb x))) := by
  classical
  refine isRegularGraph_iff.mpr fun u ↦ ?_
  have hreg' := isRegularGraph_iff.mp hΓ'
  have hd := mk8From5_degree false (· == x) (· == x) (Γ'.map (Fin.succAboveEmb x))
  have hsum : (∑ j : Fin 5, if (j == x) = true then 1 else 0) = 1 := by
    rw [← Finset.card_filter,
      show Finset.univ.filter (fun j : Fin 5 ↦ (j == x) = true) = {x} by
        ext j; simp, Finset.card_singleton]
  rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ 3 ≤ u.1) with h | h | h | h
  · have : u = 0 := Fin.ext h; subst this; exact hd.1
  · have : u = 1 := Fin.ext h; subst this; rw [hd.2.1, hsum]; decide
  · have : u = 2 := Fin.ext h; subst this; rw [hd.2.2.1, hsum]; decide
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, add3Emb5 i = u :=
      ⟨⟨u.1 - 3, by omega⟩, Fin.ext (by simp [add3Emb5_apply]; omega)⟩
    rw [hd.2.2.2 i]
    by_cases hix : i = x
    · subst hix
      have hdx : (Γ'.map (Fin.succAboveEmb i)).degree i = 0 := by
        rw [degree_eq_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right_iff]
        simp only [SimpleGraph.map_adj, Fin.succAboveEmb_apply]
        rintro ⟨a, _, _, ha, _⟩
        exact absurd ha (Fin.succAbove_ne i a)
      rw [hdx]; simp
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hix
      have hdz : (Γ'.map (Fin.succAboveEmb x)).degree (x.succAbove z) = 2 := by
        have h1 : (Γ'.map (Fin.succAboveEmb x)).degree (x.succAbove z) =
            (Finset.univ.filter fun j : Fin 5 ↦
              (Γ'.map (Fin.succAboveEmb x)).Adj (x.succAbove z) j).card := by
          rw [degree_eq_sum, Finset.card_filter]
        have h2 : Γ'.degree z =
            (Finset.univ.filter fun w : Fin 4 ↦ Γ'.Adj z w).card := by
          rw [degree_eq_sum, Finset.card_filter]
        rw [h1, ← hreg'.degree_eq z, h2]
        symm
        refine Finset.card_bij (fun w _ ↦ x.succAbove w) (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) (fun b hb ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, SimpleGraph.map_adj,
            Fin.succAboveEmb_apply, true_and] at hw ⊢
          exact ⟨z, w, hw, rfl, rfl⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, SimpleGraph.map_adj,
            Fin.succAboveEmb_apply, true_and] at hb
          obtain ⟨a, b', hab', ha, hb'⟩ := hb
          have haz := Fin.succAbove_right_injective ha
          subst haz; exact ⟨b', by simp [hab'], hb'⟩
      rw [hdz]; simp [hix]

private lemma mk8From5_isRegular_diff {x y : Fin 5} (hxy : x ≠ y)
    (Γ' : SimpleGraph (Fin 5)) (hΓ' : IsDeg11222 x y Γ') :
    IsRegularGraph 2 (mk8From5 false (· == x) (· == y) Γ') := by
  classical
  refine isRegularGraph_iff.mpr fun u ↦ ?_
  have hreg' := isDeg11222_iff.mp hΓ'
  have hd := mk8From5_degree false (· == x) (· == y) Γ'
  have hsum : ∀ p : Fin 5, (∑ j : Fin 5, if (j == p) = true then 1 else 0) = 1 := fun p ↦ by
    rw [← Finset.card_filter,
      show Finset.univ.filter (fun j : Fin 5 ↦ (j == p) = true) = {p} by
        ext j; simp, Finset.card_singleton]
  rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ 3 ≤ u.1) with h | h | h | h
  · have : u = 0 := Fin.ext h; subst this; exact hd.1
  · have : u = 1 := Fin.ext h; subst this; rw [hd.2.1, hsum x]; decide
  · have : u = 2 := Fin.ext h; subst this; rw [hd.2.2.1, hsum y]; decide
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, add3Emb5 i = u :=
      ⟨⟨u.1 - 3, by omega⟩, Fin.ext (by simp [add3Emb5_apply]; omega)⟩
    rw [hd.2.2.2 i]
    by_cases hix : i = x
    · subst hix; simp [hxy, hreg'.1]
    · by_cases hiy : i = y
      · subst hiy; simp [hix, hreg'.2.1]
      · simp [hix, hiy, hreg'.2.2 i hix hiy]

private noncomputable def adjPartner8 (Γ : SimpleGraph (Fin 8)) (hΓ : IsRegularGraph 2 Γ)
    (h0 : ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 8))) (hn12 : ¬ Γ.Adj 1 2)
    (u : Fin 8) (hu : u = 1 ∨ u = 2) :
    {x : Fin 5 // ∀ j : Fin 5, Γ.Adj u (add3Emb5 j) ↔ j = x} := by
  classical
  have hreg := isRegularGraph_iff.mp hΓ
  have h0u : Γ.Adj u 0 :=
    (Γ.adj_comm u 0).mpr ((h0 u).mpr (by rcases hu with rfl | rfl <;> decide))
  have hsum : (∑ j : Fin 5, if Γ.Adj u (add3Emb5 j) then 1 else 0) = 1 := by
    have hs := degree_fin8_split Γ u
    rw [hreg.degree_eq u] at hs
    simp only [h0u, ↓reduceIte] at hs
    rcases hu with rfl | rfl
    · simp only [Γ.loopless.irrefl 1, hn12, ↓reduceIte, add_zero] at hs; omega
    · have hn21 : ¬ Γ.Adj 2 1 := fun h ↦ hn12 h.symm
      simp only [Γ.loopless.irrefl 2, hn21, ↓reduceIte, add_zero] at hs; omega
  rw [← Finset.card_filter] at hsum
  have hex : ∃ x : Fin 5, Finset.univ.filter (fun j : Fin 5 ↦ Γ.Adj u (add3Emb5 j)) = {x} :=
    Finset.card_eq_one.mp hsum
  refine ⟨hex.choose, fun j ↦ ?_⟩
  have hspec := hex.choose_spec
  rw [Finset.ext_iff] at hspec
  simpa using hspec j

private lemma can8_comap_add3_deg {Γ : SimpleGraph (Fin 8)} [DecidableRel Γ.Adj]
    (hreg : Γ.IsRegularOfDegree 2) (h0 : ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 8)))
    (i : Fin 5) :
    (if Γ.Adj 1 (add3Emb5 i) then 1 else 0) + (if Γ.Adj 2 (add3Emb5 i) then 1 else 0) +
      (Γ.comap add3Emb5).degree i = 2 := by
  have hs := degree_fin8_split Γ (add3Emb5 i)
  have hn0 : ¬ Γ.Adj 0 (add3Emb5 i) := fun h ↦ by
    have := (h0 (add3Emb5 i)).mp h
    simp [add3Emb5_apply, Fin.ext_iff] at this
  have h0i : Γ.Adj (add3Emb5 i) 0 ↔ Γ.Adj 0 (add3Emb5 i) := Γ.adj_comm _ _
  have h1i : Γ.Adj (add3Emb5 i) 1 ↔ Γ.Adj 1 (add3Emb5 i) := Γ.adj_comm _ _
  have h2i : Γ.Adj (add3Emb5 i) 2 ↔ Γ.Adj 2 (add3Emb5 i) := Γ.adj_comm _ _
  rw [hreg.degree_eq] at hs
  rw [degree_eq_sum (Γ.comap add3Emb5)]
  simp only [h0i, h1i, h2i, hn0, ↓reduceIte, zero_add, SimpleGraph.comap_adj] at hs ⊢
  exact hs.symm

private noncomputable def can8ToTgt
    (c : {Γ : SimpleGraph (Fin 8) //
      IsRegularGraph 2 Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 8))}) :
    {Γ' : SimpleGraph (Fin 5) // IsRegularGraph 2 Γ'} ⊕
    (Σ _x : Fin 5, {Γ' : SimpleGraph (Fin 4) // IsRegularGraph 2 Γ'}) ⊕
    (Σ p : {p : Fin 5 × Fin 5 // p.1 ≠ p.2},
      {Γ' : SimpleGraph (Fin 5) // IsDeg11222 p.1.1 p.1.2 Γ'}) :=
  let ⟨Γ, hΓ, h0⟩ := c
  have := Classical.decRel Γ.Adj
  have hreg := isRegularGraph_iff.mp hΓ
  if h12 : Γ.Adj 1 2 then
    have hn1 : ∀ i : Fin 5, ¬ Γ.Adj 1 (add3Emb5 i) := fun i hadj ↦ by
      have hs := degree_fin8_split Γ 1
      have h01 : Γ.Adj 1 0 := (Γ.adj_comm 1 0).mpr ((h0 1).mpr (by decide))
      rw [hreg.degree_eq 1] at hs
      simp only [h01, Γ.loopless.irrefl 1, h12, ↓reduceIte] at hs
      have hzero : (∑ j : Fin 5, if Γ.Adj 1 (add3Emb5 j) then 1 else 0) = 0 := by omega
      have h := Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
      simp [hadj] at h
    have hn2 : ∀ i : Fin 5, ¬ Γ.Adj 2 (add3Emb5 i) := fun i hadj ↦ by
      have hs := degree_fin8_split Γ 2
      have h02 : Γ.Adj 2 0 := (Γ.adj_comm 2 0).mpr ((h0 2).mpr (by decide))
      have h21 : Γ.Adj 2 1 := h12.symm
      rw [hreg.degree_eq 2] at hs
      simp only [h02, h21, Γ.loopless.irrefl 2, ↓reduceIte] at hs
      have hzero : (∑ j : Fin 5, if Γ.Adj 2 (add3Emb5 j) then 1 else 0) = 0 := by omega
      have h := Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
      simp [hadj] at h
    Sum.inl ⟨Γ.comap add3Emb5, isRegularGraph_iff.mpr fun i ↦ by
      have hc := can8_comap_add3_deg hreg h0 i
      simp only [hn1 i, hn2 i, ↓reduceIte, zero_add] at hc
      exact hc⟩
  else
    let px := adjPartner8 Γ hΓ h0 h12 1 (Or.inl rfl)
    let py := adjPartner8 Γ hΓ h0 h12 2 (Or.inr rfl)
    if hxy : px.1 = py.1 then
      let emb4 : Fin 4 ↪ Fin 8 := (Fin.succAboveEmb px.1).trans add3Emb5
      Sum.inr (Sum.inl ⟨px.1, ⟨Γ.comap emb4, isRegularGraph_iff.mpr fun z ↦ by
        have hne : px.1.succAbove z ≠ px.1 := Fin.succAbove_ne px.1 z
        have hc := can8_comap_add3_deg hreg h0 (px.1.succAbove z)
        have hdx : (Γ.comap add3Emb5).degree px.1 = 0 := by
          have hcx := can8_comap_add3_deg hreg h0 px.1
          simp only [(px.2 px.1).mpr rfl, (py.2 px.1).mpr hxy, ↓reduceIte] at hcx
          omega
        have hnz : ¬ (Γ.comap add3Emb5).Adj (px.1.succAbove z) px.1 := fun hadj ↦ by
          rw [degree_eq_sum] at hdx
          have h := Finset.sum_eq_zero_iff.mp hdx (px.1.succAbove z) (Finset.mem_univ _)
          simp only [hadj.symm, ↓reduceIte] at h
          cases h
        have hc' : (Γ.comap add3Emb5).degree (px.1.succAbove z) = 2 := by
          simpa [px.2, py.2, hne, hxy] using hc
        rw [degree_eq_sum] at hc' ⊢
        rw [← hc']
        have hsplit := Fin.sum_univ_succAbove
          (fun j : Fin 5 ↦ if (Γ.comap add3Emb5).Adj (px.1.succAbove z) j then 1 else 0) px.1
        simp only [hnz, ↓reduceIte, zero_add] at hsplit
        exact hsplit.symm⟩⟩)
    else
      Sum.inr (Sum.inr ⟨⟨(px.1, py.1), hxy⟩, ⟨Γ.comap add3Emb5, isDeg11222_iff.mpr <| by
        refine ⟨?_, ?_, fun z hzx hzy ↦ ?_⟩
        · have hc := can8_comap_add3_deg hreg h0 px.1
          simp only [px.2, py.2, hxy, ↓reduceIte, degree_eq_sum, SimpleGraph.comap_adj] at hc ⊢
          omega
        · have hc := can8_comap_add3_deg hreg h0 py.1
          simp only [px.2, py.2, Ne.symm hxy, ↓reduceIte, degree_eq_sum,
            SimpleGraph.comap_adj] at hc ⊢
          omega
        · have hc := can8_comap_add3_deg hreg h0 z
          simp only [px.2, py.2, hzx, hzy, ↓reduceIte, degree_eq_sum,
            SimpleGraph.comap_adj] at hc ⊢
          omega⟩⟩)

private def tgtToCan8
    (t : {Γ' : SimpleGraph (Fin 5) // IsRegularGraph 2 Γ'} ⊕
      (Σ _x : Fin 5, {Γ' : SimpleGraph (Fin 4) // IsRegularGraph 2 Γ'}) ⊕
      (Σ p : {p : Fin 5 × Fin 5 // p.1 ≠ p.2},
        {Γ' : SimpleGraph (Fin 5) // IsDeg11222 p.1.1 p.1.2 Γ'})) :
    {Γ : SimpleGraph (Fin 8) //
      IsRegularGraph 2 Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 8))} :=
  match t with
  | Sum.inl ⟨Γ', hΓ'⟩ =>
    ⟨mk8From5 true (fun _ ↦ false) (fun _ ↦ false) Γ',
      mk8From5_isRegular_inl Γ' hΓ', mk8From5_adj_zero _ _ _ _⟩
  | Sum.inr (Sum.inl ⟨x, Γ', hΓ'⟩) =>
    ⟨mk8From5 false (· == x) (· == x) (Γ'.map (Fin.succAboveEmb x)),
      mk8From5_isRegular_same x Γ' hΓ', mk8From5_adj_zero _ _ _ _⟩
  | Sum.inr (Sum.inr ⟨⟨(x, y), hxy⟩, Γ', hΓ'⟩) =>
    ⟨mk8From5 false (· == x) (· == y) Γ',
      mk8From5_isRegular_diff hxy Γ' hΓ', mk8From5_adj_zero _ _ _ _⟩

/-- Exact number of `2`-regular simple graphs on `Fin 8` is `3507`. -/
theorem card_regular_two_eight :
    Nat.card {Γ : SimpleGraph (Fin 8) // IsRegularGraph 2 Γ} = 3507 := by
  classical
  have hS₀ : ({1, 2} : Finset (Fin 8)) ∈ (Finset.univ.erase (0 : Fin 8)).powersetCard 2 := by
    decide
  rw [card_regular_eq_choose_mul ({1, 2} : Finset (Fin 8)) hS₀]
  let he : {Γ : SimpleGraph (Fin 8) //
      IsRegularGraph 2 Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2} : Finset (Fin 8))} ≃
      {Γ' : SimpleGraph (Fin 5) // IsRegularGraph 2 Γ'} ⊕
      (Σ _x : Fin 5, {Γ' : SimpleGraph (Fin 4) // IsRegularGraph 2 Γ'}) ⊕
      (Σ p : {p : Fin 5 × Fin 5 // p.1 ≠ p.2},
        {Γ' : SimpleGraph (Fin 5) // IsDeg11222 p.1.1 p.1.2 Γ'}) :=
    { toFun := can8ToTgt
      invFun := tgtToCan8
      left_inv := fun ⟨Γ, hΓ, h0⟩ ↦ Subtype.ext <| by
        dsimp only [can8ToTgt]
        have hreg := isRegularGraph_iff.mp hΓ
        by_cases h12 : Γ.Adj 1 2
        · simp only [h12, ↓reduceDIte, tgtToCan8]
          symm
          refine @eq_mk8From5 Γ true (fun _ ↦ false) (fun _ ↦ false) (Γ.comap add3Emb5)
            h0 (by simp [h12]) (fun i ↦ ?_) (fun i ↦ ?_) (fun i j ↦ Iff.rfl)
          · simp only [Bool.false_eq_true, iff_false]
            intro hadj
            have hs := degree_fin8_split Γ 1
            have h01 : Γ.Adj 1 0 := (Γ.adj_comm 1 0).mpr ((h0 1).mpr (by decide))
            rw [hreg.degree_eq 1] at hs
            simp only [h01, Γ.loopless.irrefl 1, h12, ↓reduceIte] at hs
            have hzero : (∑ j : Fin 5, if Γ.Adj 1 (add3Emb5 j) then 1 else 0) = 0 := by omega
            have h := Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
            simp [hadj] at h
          · simp only [Bool.false_eq_true, iff_false]
            intro hadj
            have hs := degree_fin8_split Γ 2
            have h02 : Γ.Adj 2 0 := (Γ.adj_comm 2 0).mpr ((h0 2).mpr (by decide))
            have h21 : Γ.Adj 2 1 := h12.symm
            rw [hreg.degree_eq 2] at hs
            simp only [h02, h21, Γ.loopless.irrefl 2, ↓reduceIte] at hs
            have hzero : (∑ j : Fin 5, if Γ.Adj 2 (add3Emb5 j) then 1 else 0) = 0 := by omega
            have h := Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
            simp [hadj] at h
        · simp only [h12, ↓reduceDIte]
          split_ifs with hxy
          · dsimp only [tgtToCan8]
            let px := adjPartner8 Γ hΓ h0 h12 1 (Or.inl rfl)
            let py := adjPartner8 Γ hΓ h0 h12 2 (Or.inr rfl)
            symm
            refine @eq_mk8From5 Γ false (· == px.1) (· == px.1)
              ((Γ.comap ((Fin.succAboveEmb px.1).trans add3Emb5)).map (Fin.succAboveEmb px.1))
              h0 (by simp [h12]) (fun i ↦ by simp [px.2 i])
              (fun i ↦ by simp [py.2 i, show px.1 = py.1 from hxy]) (fun i j ↦ ?_)
            have hdx : (Γ.comap add3Emb5).degree px.1 = 0 := by
              have hcx := can8_comap_add3_deg hreg h0 px.1
              simp only [(px.2 px.1).mpr rfl, (py.2 px.1).mpr hxy, ↓reduceIte] at hcx
              omega
            have hnx : ∀ k : Fin 5, ¬ Γ.Adj (add3Emb5 px.1) (add3Emb5 k) := fun k hk ↦ by
              rw [degree_eq_sum] at hdx
              have h := Finset.sum_eq_zero_iff.mp hdx k (Finset.mem_univ k)
              simp only [SimpleGraph.comap_adj, hk, ↓reduceIte] at h
              cases h
            simp only [SimpleGraph.map_adj, Fin.succAboveEmb_apply]
            by_cases hix : i = px.1
            · subst hix; simp [hnx j]
            · by_cases hjx : j = px.1
              · subst hjx; rw [Γ.adj_comm]; simp [hnx i]
              · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hix
                obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hjx
                simp [SimpleGraph.comap_adj, (Fin.succAbove_right_injective (p := px.1)).eq_iff]
          · dsimp only [tgtToCan8]
            let px := adjPartner8 Γ hΓ h0 h12 1 (Or.inl rfl)
            let py := adjPartner8 Γ hΓ h0 h12 2 (Or.inr rfl)
            exact (@eq_mk8From5 Γ false (· == px.1) (· == py.1) (Γ.comap add3Emb5)
              h0 (by simp [h12]) (fun i ↦ by simp [px.2 i])
              (fun i ↦ by simp [py.2 i]) (fun i j ↦ Iff.rfl)).symm
      right_inv := fun t ↦ by
        rcases t with ⟨Γ', hΓ'⟩ | ⟨x, Γ', hΓ'⟩ | ⟨⟨⟨x, y⟩, hxy⟩, Γ', hΓ'⟩
        · dsimp only [tgtToCan8, can8ToTgt]
          have h12 : (mk8From5 true (fun _ ↦ false) (fun _ ↦ false) Γ').Adj 1 2 :=
            (mk8From5_adj_one_two true _ _ _).mpr rfl
          simp only [h12, ↓reduceDIte]
          congr 1
        · dsimp only [tgtToCan8, can8ToTgt]
          have hn12 : ¬ (mk8From5 false (· == x) (· == x)
              (Γ'.map (Fin.succAboveEmb x))).Adj 1 2 := by
            simp [mk8From5_adj_one_two]
          simp only [hn12, ↓reduceDIte]
          have hx_eq : (adjPartner8 _ (mk8From5_isRegular_same x Γ' hΓ')
              (mk8From5_adj_zero _ _ _ _) hn12 1 (Or.inl rfl)).1 = x := by
            have hp := ((adjPartner8 _ (mk8From5_isRegular_same x Γ' hΓ')
              (mk8From5_adj_zero _ _ _ _) hn12 1 (Or.inl rfl)).2 x).mp
              ((mk8From5_adj_one_add3 _ _ _ _ x).mpr (by simp))
            exact hp.symm
          have hy_eq : (adjPartner8 _ (mk8From5_isRegular_same x Γ' hΓ')
              (mk8From5_adj_zero _ _ _ _) hn12 2 (Or.inr rfl)).1 = x := by
            have hp := ((adjPartner8 _ (mk8From5_isRegular_same x Γ' hΓ')
              (mk8From5_adj_zero _ _ _ _) hn12 2 (Or.inr rfl)).2 x).mp
              ((mk8From5_adj_two_add3 _ _ _ _ x).mpr (by simp))
            exact hp.symm
          have hxy' : _ = _ := hx_eq.trans hy_eq.symm
          split_ifs with h_eq
          · congr 2
            refine Sigma.ext hx_eq ?_
            refine Subtype.heq_iff_coe_eq (fun _ ↦ Iff.rfl) |>.mpr ?_
            ext i j
            simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, hx_eq]
            rw [mk8From5_adj_add3, SimpleGraph.map_adj]
            simp only [Fin.succAboveEmb_apply]
            exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦
              (Fin.succAbove_right_injective ha) ▸ (Fin.succAbove_right_injective hb) ▸ hab,
              fun h ↦ ⟨i, j, h, rfl, rfl⟩⟩
          · exact absurd hxy' h_eq
        · dsimp only [tgtToCan8, can8ToTgt]
          have hn12 : ¬ (mk8From5 false (· == x) (· == y) Γ').Adj 1 2 := by
            simp [mk8From5_adj_one_two]
          simp only [hn12, ↓reduceDIte]
          have hx_eq : (adjPartner8 _ (mk8From5_isRegular_diff hxy Γ' hΓ')
              (mk8From5_adj_zero _ _ _ _) hn12 1 (Or.inl rfl)).1 = x := by
            have hp := ((adjPartner8 _ (mk8From5_isRegular_diff hxy Γ' hΓ')
              (mk8From5_adj_zero _ _ _ _) hn12 1 (Or.inl rfl)).2 x).mp
              ((mk8From5_adj_one_add3 _ _ _ _ x).mpr (by simp))
            exact hp.symm
          have hy_eq : (adjPartner8 _ (mk8From5_isRegular_diff hxy Γ' hΓ')
              (mk8From5_adj_zero _ _ _ _) hn12 2 (Or.inr rfl)).1 = y := by
            have hp := ((adjPartner8 _ (mk8From5_isRegular_diff hxy Γ' hΓ')
              (mk8From5_adj_zero _ _ _ _) hn12 2 (Or.inr rfl)).2 y).mp
              ((mk8From5_adj_two_add3 _ _ _ _ y).mpr (by simp))
            exact hp.symm
          split_ifs with h_eq
          · exact absurd (hx_eq.symm.trans (h_eq.trans hy_eq)) hxy
          · congr 2
            have hp_eq : (⟨(_, _), h_eq⟩ : {p : Fin 5 × Fin 5 // p.1 ≠ p.2}) = ⟨(x, y), hxy⟩ :=
              Subtype.ext (Prod.ext hx_eq hy_eq)
            refine Sigma.ext hp_eq ?_
            refine Subtype.heq_iff_coe_eq (fun G ↦ by simp [hx_eq, hy_eq]) |>.mpr ?_
            ext i j; simp [mk8From5_adj_add3] }
  have hP5_card : Nat.card {p : Fin 5 × Fin 5 // p.1 ≠ p.2} = 20 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [Nat.card_congr he, Nat.card_sum, Nat.card_sum, Nat.card_sigma, Nat.card_sigma]
  simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
  have hdeg_all : (∑ p : {p : Fin 5 × Fin 5 // p.1 ≠ p.2},
      Nat.card {Γ' : SimpleGraph (Fin 5) // IsDeg11222 p.1.1 p.1.2 Γ'}) = 20 * 7 := by
    have hconst : ∀ p : {p : Fin 5 × Fin 5 // p.1 ≠ p.2},
        Nat.card {Γ' : SimpleGraph (Fin 5) // IsDeg11222 p.1.1 p.1.2 Γ'} = 7 := fun p ↦
      (card_isDeg11222_eq p.1.1 p.1.2 p.2).trans card_isDeg11222_zero_one
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, hP5_card]
  rw [card_regular_two_five, card_regular_two_four, hdeg_all]
  decide

end Papers.arxiv_2503_08627
