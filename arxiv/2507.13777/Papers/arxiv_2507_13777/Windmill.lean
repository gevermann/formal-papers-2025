module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Xueliang Li,
   "Intertwining local (adjacency) metric dimension with the clique number of a graph",
   arXiv:2507.13777 (v1), https://arxiv.org/abs/2507.13777v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Basic

/-!
# Extremal Windmill Clique Graphs `G_{t, ω}` (`arXiv:2507.13777`)

This module constructs and analyzes the extremal graph family `G_{t, ω}` (`windmillCliqueGraph`)
from Section 1 (lines 124–128) of Ali Ghalavand, Sandi Klavžar, and Xueliang Li,
*"Intertwining local (adjacency) metric dimension with the clique number of a graph"*
(`arXiv:2507.13777v1`):

1. **Construction and basic invariants**: `G_{t, ω}` is obtained from `t` vertex-disjoint copies
   of `K_ω` by identifying one vertex from each copy into a single universal vertex, yielding
   order `t * (ω - 1) + 1`, connectedness, and clique number `ω` (for `1 ≤ t`, `2 ≤ ω`).
2. **Exact local and local adjacency metric dimensions**: for `2 ≤ t` and `3 ≤ ω`, both
   `localAdjMetricDim` and `localMetricDim` equal `t * (ω - 2)`, matching
   `⌊((ω - 2) / (ω - 1)) * (t * (ω - 1) + 1)⌋` for infinitely many graphs.
3. **Boundary case `ω = 2`**: for `2 ≤ t` and `ω = 2` (`G_{t, 2} ≅ K_{1, t}`), both
   `localAdjMetricDim` and `localMetricDim` equal `1 ≠ 0 = t * (2 - 2)`.

## Main declarations

* `Papers.arxiv_2507_13777.windmillCliqueGraph`,
  `Papers.arxiv_2507_13777.card_windmillCliqueGraph`,
  `Papers.arxiv_2507_13777.connected_windmillCliqueGraph`,
  `Papers.arxiv_2507_13777.cliqueNum_windmillCliqueGraph`.
* `Papers.arxiv_2507_13777.localAdjMetricDim_windmillCliqueGraph`,
  `Papers.arxiv_2507_13777.localMetricDim_windmillCliqueGraph`,
  `Papers.arxiv_2507_13777.windmillCliqueGraph_bound_eq`.
* `Papers.arxiv_2507_13777.localAdjMetricDim_windmillCliqueGraph_two`,
  `Papers.arxiv_2507_13777.localMetricDim_windmillCliqueGraph_two`.

## Source correspondence

* `metric-dimension-GKL__18_7_2025_.tex` (`arXiv:2507.13777v1`),
  Section 1, lines 124–128: `windmillCliqueGraph`, `card_windmillCliqueGraph`,
  `cliqueNum_windmillCliqueGraph`, `localAdjMetricDim_windmillCliqueGraph`,
  `localMetricDim_windmillCliqueGraph`, `windmillCliqueGraph_bound_eq`.

## Formalization Notes

* Section 1, lines 124–125 states `dim_{A,l}(G_{t,ω}) = dim_l(G_{t,ω}) = t(ω - 2)` for `t ≥ 2`
  and `ω ≥ 2`; at `ω = 2`, `G_{t,2} ≅ K_{1,t}` has `dim_{A,l}(G_{t,2}) = dim_l(G_{t,2}) = 1 ≠ 0`
  (`localAdjMetricDim_windmillCliqueGraph_two`, `localMetricDim_windmillCliqueGraph_two`), whereas
  for `ω ≥ 3` (`ω + 1 ≥ 4`, the regime of Theorem 1.5 and Conjecture 1.1) `t(ω - 2)` holds.
-/

public section

namespace Papers.arxiv_2507_13777

open SimpleGraph

/-- The windmill clique graph `G_{t, ω}` obtained from the disjoint union of `t` copies of `K_ω`
by identifying one vertex from each copy into a single universal vertex `none`. -/
def windmillCliqueGraph (t ω : ℕ) : SimpleGraph (Option (Fin t × Fin (ω - 1))) where
  Adj u v := match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some (i₁, j₁), some (i₂, j₂) => i₁ = i₂ ∧ j₁ ≠ j₂
  symm := ⟨by
    intro u v
    rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩ <;> simp only [imp_self]
    rintro ⟨rfl, hne⟩; exact ⟨rfl, hne.symm⟩⟩
  loopless := ⟨by
    intro u
    rcases u with _ | ⟨i, j⟩ <;> simp⟩

instance (t ω : ℕ) : DecidableRel (windmillCliqueGraph t ω).Adj :=
  fun u v ↦ match u, v with
    | none, none => inferInstanceAs (Decidable False)
    | none, some _ => inferInstanceAs (Decidable True)
    | some _, none => inferInstanceAs (Decidable True)
    | some (i₁, j₁), some (i₂, j₂) => inferInstanceAs (Decidable (i₁ = i₂ ∧ j₁ ≠ j₂))

@[simp] theorem windmillCliqueGraph_adj_none_some (t ω : ℕ)
    (p : Fin t × Fin (ω - 1)) : (windmillCliqueGraph t ω).Adj none (some p) := trivial

@[simp] theorem windmillCliqueGraph_adj_some_none (t ω : ℕ)
    (p : Fin t × Fin (ω - 1)) : (windmillCliqueGraph t ω).Adj (some p) none := trivial

@[simp, grind =] theorem windmillCliqueGraph_adj_some_some (t ω : ℕ)
    (p q : Fin t × Fin (ω - 1)) :
    (windmillCliqueGraph t ω).Adj (some p) (some q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

theorem not_windmillCliqueGraph_adj_none_none (t ω : ℕ) :
    ¬ (windmillCliqueGraph t ω).Adj none none := id

/-- Exact vertex count `n(G_{t, ω}) = t * (ω - 1) + 1`. -/
theorem card_windmillCliqueGraph (t ω : ℕ) :
    Fintype.card (Option (Fin t × Fin (ω - 1))) = t * (ω - 1) + 1 := by
  simp [Fintype.card_option, Fintype.card_prod]

/-- `windmillCliqueGraph t ω` is connected for all `t` and `ω`. -/
theorem connected_windmillCliqueGraph (t ω : ℕ) :
    (windmillCliqueGraph t ω).Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨none⟩ }
  rcases u with _ | p <;> rcases v with _ | q
  · exact Reachable.refl none
  · exact (windmillCliqueGraph_adj_none_some t ω q).reachable
  · exact (windmillCliqueGraph_adj_some_none t ω p).reachable
  · exact (windmillCliqueGraph_adj_some_none t ω p).reachable.trans
      (windmillCliqueGraph_adj_none_some t ω q).reachable

/-- For `1 ≤ t` and `2 ≤ ω`, `(windmillCliqueGraph t ω).cliqueNum = ω`. -/
theorem cliqueNum_windmillCliqueGraph {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) :
    (windmillCliqueGraph t ω).cliqueNum = ω := by
  have hle : (windmillCliqueGraph t ω).cliqueNum ≤ ω := by
    by_contra! hgt
    obtain ⟨s, hs⟩ := (windmillCliqueGraph t ω).exists_isNClique_cliqueNum
    let s' : Finset (Fin t × Fin (ω - 1)) := s.preimage some (fun _ _ _ _ h ↦ Option.some.inj h)
    have hs'_card : s.card ≤ s'.card + 1 := by
      have hsub : s ⊆ insert none (s'.image some) := by
        intro x hx
        rcases x with _ | p
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_preimage.mpr hx))
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le none (s'.image some)
      have hle3 := Finset.card_image_le (f := some) (s := s')
      omega
    have hsc : s.card = (windmillCliqueGraph t ω).cliqueNum := hs.card_eq
    have hs'_ge2 : 2 ≤ s'.card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < s'.card)
    have hadj := hs.isClique (Finset.mem_preimage.mp hp) (Finset.mem_preimage.mp hq)
      (fun h ↦ hpq (Option.some.inj h))
    rw [windmillCliqueGraph_adj_some_some] at hadj
    have hsub_block : s' ⊆ Finset.univ.image (fun j : Fin (ω - 1) ↦ (p.1, j)) := by
      intro r hr
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      by_cases hrp : r = p
      · exact ⟨p.2, hrp ▸ rfl⟩
      · have hadj_pr := hs.isClique (Finset.mem_preimage.mp hp) (Finset.mem_preimage.mp hr)
          (fun h ↦ hrp (Option.some.inj h).symm)
        rw [windmillCliqueGraph_adj_some_some] at hadj_pr
        exact ⟨r.2, Prod.ext hadj_pr.1 rfl⟩
    have hs'_le : s'.card ≤ ω - 1 := by
      calc s'.card ≤ (Finset.univ.image (fun j : Fin (ω - 1) ↦ (p.1, j))).card :=
            Finset.card_le_card hsub_block
        _ ≤ (Finset.univ : Finset (Fin (ω - 1))).card := Finset.card_image_le
        _ = ω - 1 := Fintype.card_fin (ω - 1)
    omega
  refine le_antisymm hle ?_
  let i₀ : Fin t := ⟨0, by omega⟩
  let cl : Finset (Option (Fin t × Fin (ω - 1))) :=
    insert none (Finset.univ.image fun j : Fin (ω - 1) ↦ some (i₀, j))
  have hcl_isClique : (windmillCliqueGraph t ω).IsClique (cl : Set _) := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range, cl] at hu hv
    rcases hu with rfl | ⟨j₁, rfl⟩ <;> rcases hv with rfl | ⟨j₂, rfl⟩
    · exact (huv rfl).elim
    · exact windmillCliqueGraph_adj_none_some t ω (i₀, j₂)
    · exact windmillCliqueGraph_adj_some_none t ω (i₀, j₁)
    · rw [windmillCliqueGraph_adj_some_some]
      exact ⟨rfl, fun hj ↦ huv (congrArg some (Prod.ext rfl hj))⟩
  have hcl_card : cl.card = ω := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective,
      Finset.card_univ, Fintype.card_fin]
    · omega
    · intro a b hab
      exact (Prod.mk.inj (Option.some.inj hab)).2
  simpa [hcl_card] using hcl_isClique.card_le_cliqueNum

private lemma windmillCliqueGraph_adj_iff_of_fst_eq {t ω : ℕ} {i : Fin t} {j₁ j₂ : Fin (ω - 1)}
    {w : Option (Fin t × Fin (ω - 1))} (hw1 : w ≠ some (i, j₁)) (hw2 : w ≠ some (i, j₂)) :
    (windmillCliqueGraph t ω).Adj w (some (i, j₁)) ↔
      (windmillCliqueGraph t ω).Adj w (some (i, j₂)) := by
  rcases w with _ | ⟨iw, jw⟩
  · simp
  · simp only [windmillCliqueGraph_adj_some_some]
    refine ⟨fun ⟨hi, _⟩ ↦ ⟨hi, fun h ↦ hw2 (by simp [hi, h])⟩,
      fun ⟨hi, _⟩ ↦ ⟨hi, fun h ↦ hw1 (by simp [hi, h])⟩⟩

/-- For `2 ≤ t` and `3 ≤ ω`, `(windmillCliqueGraph t ω).localAdjMetricDim = t * (ω - 2)`. -/
theorem localAdjMetricDim_windmillCliqueGraph {t ω : ℕ} (ht : 2 ≤ t) (hω : 3 ≤ ω) :
    (windmillCliqueGraph t ω).localAdjMetricDim = t * (ω - 2) := by
  let j₀ : Fin (ω - 1) := ⟨0, by omega⟩
  let S : Finset (Option (Fin t × Fin (ω - 1))) :=
    (Finset.univ.filter fun p : Fin t × Fin (ω - 1) ↦ p.2 ≠ j₀).image some
  have hS_gen : (windmillCliqueGraph t ω).IsLocalAdjMetricGenerator (S : Set _) := by
    intro u v hu hv huv
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq, S] at hu hv
    rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
    · exact ((windmillCliqueGraph t ω).loopless.irrefl none huv).elim
    · have hj₂ : j₂ = j₀ := by
        by_contra hne
        exact hv ⟨(i₂, j₂), hne, rfl⟩
      subst hj₂
      have hex_i : ∃ i' : Fin t, i' ≠ i₂ := by
        by_cases hi2 : i₂.val = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ hi2 (congrArg Fin.val h).symm⟩
      obtain ⟨i', hii'⟩ := hex_i
      let j₁' : Fin (ω - 1) := ⟨1, by omega⟩
      have hj₁' : j₁' ≠ j₀ := fun h ↦ by
        have hval := congrArg Fin.val h
        dsimp only [j₁', j₀] at hval
        omega
      refine ⟨some (i', j₁'), Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁'⟩)), ?_⟩
      simp [hii']
    · have hj₁ : j₁ = j₀ := by
        by_contra hne
        exact hu ⟨(i₁, j₁), hne, rfl⟩
      subst hj₁
      have hex_i : ∃ i' : Fin t, i' ≠ i₁ := by
        by_cases hi1 : i₁.val = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ hi1 (congrArg Fin.val h).symm⟩
      obtain ⟨i', hii'⟩ := hex_i
      let j₁' : Fin (ω - 1) := ⟨1, by omega⟩
      have hj₁' : j₁' ≠ j₀ := fun h ↦ by
        have hval := congrArg Fin.val h
        dsimp only [j₁', j₀] at hval
        omega
      refine ⟨some (i', j₁'), Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁'⟩)), ?_⟩
      simp [hii']
    · rw [windmillCliqueGraph_adj_some_some] at huv
      have hj₁ : j₁ = j₀ := by
        by_contra hne
        exact hu ⟨(i₁, j₁), hne, rfl⟩
      have hj₂ : j₂ = j₀ := by
        by_contra hne
        exact hv ⟨(i₂, j₂), hne, rfl⟩
      exact (huv.2 (hj₁.trans hj₂.symm)).elim
  have hS_card : S.card = t * (ω - 2) := by
    rw [Finset.card_image_of_injective _ (fun _ _ ↦ Option.some.inj)]
    have hbij : (Finset.univ.filter fun p : Fin t × Fin (ω - 1) ↦ p.2 ≠ j₀) =
        Finset.univ ×ˢ (Finset.univ.erase j₀) := by
      ext ⟨i, j⟩
      simp [and_comm]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have hsub : ω - 1 - 1 = ω - 2 := by omega
    rw [hsub]
  have hle : (windmillCliqueGraph t ω).localAdjMetricDim ≤ t * (ω - 2) :=
    hS_card ▸ localAdjMetricDim_le_of_isLocalAdjMetricGenerator hS_gen
  refine le_antisymm hle ?_
  obtain ⟨T, hT_card, hT_gen⟩ := (windmillCliqueGraph t ω).exists_finset_card_eq_localAdjMetricDim
  rw [← hT_card]
  have hblock : ∀ i : Fin t,
      ((Finset.univ : Finset (Fin (ω - 1))).filter fun j ↦ some (i, j) ∉ T).card ≤ 1 := by
    intro i
    by_contra! hgt
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp hgt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hadj : (windmillCliqueGraph t ω).Adj (some (i, j₁)) (some (i, j₂)) :=
      (windmillCliqueGraph_adj_some_some t ω (i, j₁) (i, j₂)).mpr ⟨rfl, hj12⟩
    obtain ⟨w, hwT, hdiff⟩ := hT_gen hj₁ hj₂ hadj
    have hw1 : w ≠ some (i, j₁) := fun h ↦ hj₁ (h ▸ hwT)
    have hw2 : w ≠ some (i, j₂) := fun h ↦ hj₂ (h ▸ hwT)
    have hsame := windmillCliqueGraph_adj_iff_of_fst_eq hw1 hw2
    tauto
  have hblock_in : ∀ i : Fin t,
      ω - 2 ≤ ((Finset.univ : Finset (Fin (ω - 1))).filter fun j ↦ some (i, j) ∈ T).card := by
    intro i
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (ω - 1)))) (p := fun j ↦ some (i, j) ∈ T)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hle1 := hblock i
    omega
  let f : Fin t → Finset (Option (Fin t × Fin (ω - 1))) := fun i ↦
    ((Finset.univ : Finset (Fin (ω - 1))).filter fun j ↦ some (i, j) ∈ T).image
      (fun j ↦ some (i, j))
  have hf_disj : Pairwise (Function.onFun Disjoint f) := by
    intro i₁ i₂ hii
    rw [Function.onFun, Finset.disjoint_left]
    simp only [f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨j₁, _, rfl⟩ ⟨j₂, _, hEq⟩
    exact hii (Prod.mk.inj (Option.some.inj hEq)).1.symm
  have hf_sub : Finset.univ.biUnion f ⊆ T := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, _, hi⟩ := hx
    rw [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact (Finset.mem_filter.mp hj).2
  calc t * (ω - 2) = ∑ _i : Fin t, (ω - 2) := by simp
    _ ≤ ∑ i : Fin t, (f i).card := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj (Option.some.inj h)).2]
      exact hblock_in i
    _ = (Finset.univ.biUnion f).card :=
      (Finset.card_biUnion (fun i _ j _ hij ↦ hf_disj hij)).symm
    _ ≤ T.card := Finset.card_le_card hf_sub

/-- For `2 ≤ t` and `3 ≤ ω`, `(windmillCliqueGraph t ω).localMetricDim = t * (ω - 2)`. -/
theorem localMetricDim_windmillCliqueGraph {t ω : ℕ} (ht : 2 ≤ t) (hω : 3 ≤ ω) :
    (windmillCliqueGraph t ω).localMetricDim = t * (ω - 2) := by
  have hle : (windmillCliqueGraph t ω).localMetricDim ≤ t * (ω - 2) :=
    (windmillCliqueGraph t ω).localMetricDim_le_localAdjMetricDim.trans_eq
      (localAdjMetricDim_windmillCliqueGraph ht hω)
  refine le_antisymm hle ?_
  obtain ⟨T, hT_card, hT_gen⟩ := (windmillCliqueGraph t ω).exists_finset_card_eq_localMetricDim
  rw [← hT_card]
  have hblock : ∀ i : Fin t,
      ((Finset.univ : Finset (Fin (ω - 1))).filter fun j ↦ some (i, j) ∉ T).card ≤ 1 := by
    intro i
    by_contra! hgt
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp hgt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hadj : (windmillCliqueGraph t ω).Adj (some (i, j₁)) (some (i, j₂)) :=
      (windmillCliqueGraph_adj_some_some t ω (i, j₁) (i, j₂)).mpr ⟨rfl, hj12⟩
    obtain ⟨w, hwT, hdiff⟩ := hT_gen hadj
    have hw1 : w ≠ some (i, j₁) := fun h ↦ hj₁ (h ▸ hwT)
    have hw2 : w ≠ some (i, j₂) := fun h ↦ hj₂ (h ▸ hwT)
    let hsw : (windmillCliqueGraph t ω) ≃g (windmillCliqueGraph t ω) := {
      toEquiv := Equiv.swap (some (i, j₁)) (some (i, j₂))
      map_rel_iff' := by
        intro a b
        by_cases ha1 : a = some (i, j₁)
        · subst ha1
          by_cases hb1 : b = some (i, j₁)
          · subst hb1; simp
          · by_cases hb2 : b = some (i, j₂)
            · subst hb2; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, adj_comm]
            · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
              rw [adj_comm (windmillCliqueGraph t ω) (some (i, j₂)) b,
                adj_comm (windmillCliqueGraph t ω) (some (i, j₁)) b]
              exact (windmillCliqueGraph_adj_iff_of_fst_eq hb1 hb2).symm
        · by_cases ha2 : a = some (i, j₂)
          · subst ha2
            by_cases hb1 : b = some (i, j₁)
            · subst hb1; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, adj_comm]
            · by_cases hb2 : b = some (i, j₂)
              · subst hb2; simp
              · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
                rw [adj_comm (windmillCliqueGraph t ω) (some (i, j₁)) b,
                  adj_comm (windmillCliqueGraph t ω) (some (i, j₂)) b]
                exact windmillCliqueGraph_adj_iff_of_fst_eq hb1 hb2
          · simp only [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
            by_cases hb1 : b = some (i, j₁)
            · subst hb1; simp only [Equiv.swap_apply_left]
              exact (windmillCliqueGraph_adj_iff_of_fst_eq (j₁ := j₁) (j₂ := j₂) ha1 ha2).symm
            · by_cases hb2 : b = some (i, j₂)
              · subst hb2; simp only [Equiv.swap_apply_right]
                exact windmillCliqueGraph_adj_iff_of_fst_eq (j₁ := j₁) (j₂ := j₂) ha1 ha2
              · simp [Equiv.swap_apply_of_ne_of_ne hb1 hb2]
    }
    have hed : (windmillCliqueGraph t ω).edist (hsw w) (hsw (some (i, j₁))) =
        (windmillCliqueGraph t ω).edist w (some (i, j₁)) := hsw.edist_eq w (some (i, j₁))
    have hsw_w : hsw w = w := Equiv.swap_apply_of_ne_of_ne hw1 hw2
    have hsw_1 : hsw (some (i, j₁)) = some (i, j₂) := Equiv.swap_apply_left _ _
    rw [hsw_w, hsw_1] at hed
    exact hdiff hed.symm
  have hblock_in : ∀ i : Fin t,
      ω - 2 ≤ ((Finset.univ : Finset (Fin (ω - 1))).filter fun j ↦ some (i, j) ∈ T).card := by
    intro i
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (ω - 1)))) (p := fun j ↦ some (i, j) ∈ T)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hle1 := hblock i
    omega
  let f : Fin t → Finset (Option (Fin t × Fin (ω - 1))) := fun i ↦
    ((Finset.univ : Finset (Fin (ω - 1))).filter fun j ↦ some (i, j) ∈ T).image
      (fun j ↦ some (i, j))
  have hf_disj : Pairwise (Function.onFun Disjoint f) := by
    intro i₁ i₂ hii
    rw [Function.onFun, Finset.disjoint_left]
    simp only [f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨j₁, _, rfl⟩ ⟨j₂, _, hEq⟩
    exact hii (Prod.mk.inj (Option.some.inj hEq)).1.symm
  have hf_sub : Finset.univ.biUnion f ⊆ T := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, _, hi⟩ := hx
    rw [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact (Finset.mem_filter.mp hj).2
  calc t * (ω - 2) = ∑ _i : Fin t, (ω - 2) := by simp
    _ ≤ ∑ i : Fin t, (f i).card := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj (Option.some.inj h)).2]
      exact hblock_in i
    _ = (Finset.univ.biUnion f).card :=
      (Finset.card_biUnion (fun i _ j _ hij ↦ hf_disj hij)).symm
    _ ≤ T.card := Finset.card_le_card hf_sub

/-- Arithmetic evaluation of the clique-number bound on `G_{t, ω}` (Section 1, lines 126–127):
`((ω - 2) * (t * (ω - 1) + 1)) / (ω - 1) = t * (ω - 2)` for `2 ≤ ω`. -/
theorem windmillCliqueGraph_bound_eq {t ω : ℕ} (hω : 2 ≤ ω) :
    (ω - 2) * (t * (ω - 1) + 1) / (ω - 1) = t * (ω - 2) := by
  have hpos : 0 < ω - 1 := by omega
  have hlt : ω - 2 < ω - 1 := by omega
  have hexp : (ω - 2) * (t * (ω - 1) + 1) = (ω - 2) + (t * (ω - 2)) * (ω - 1) := by ring
  rw [hexp, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]

/-- For `2 ≤ t` and `ω = 2`, `(windmillCliqueGraph t 2).localAdjMetricDim = 1` (not
`t * (2 - 2) = 0`), illustrating that the `t * (ω - 2)` formula requires `ω ≥ 3`. -/
theorem localAdjMetricDim_windmillCliqueGraph_two {t : ℕ} (ht : 2 ≤ t) :
    (windmillCliqueGraph t 2).localAdjMetricDim = 1 := by
  have hge : 1 ≤ (windmillCliqueGraph t 2).localAdjMetricDim :=
    one_le_localAdjMetricDim_of_exists_adj ⟨none, some (⟨0, by omega⟩, ⟨0, by omega⟩),
      windmillCliqueGraph_adj_none_some t 2 _⟩
  have hgen : (windmillCliqueGraph t 2).IsLocalAdjMetricGenerator
      (({none} : Finset (Option (Fin t × Fin (2 - 1)))) : Set _) := by
    intro u v hu hv huv
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
    · exact (hu rfl).elim
    · exact (hu rfl).elim
    · exact (hv rfl).elim
    · rw [windmillCliqueGraph_adj_some_some] at huv
      have hj1 : j₁.val = 0 := by omega
      have hj2 : j₂.val = 0 := by omega
      exact (huv.2 (Fin.ext (hj1.trans hj2.symm))).elim
  have hle : (windmillCliqueGraph t 2).localAdjMetricDim ≤ 1 := by
    simpa using localAdjMetricDim_le_of_isLocalAdjMetricGenerator hgen
  exact le_antisymm hle hge

/-- For `2 ≤ t` and `ω = 2`, `(windmillCliqueGraph t 2).localMetricDim = 1` (not
`t * (2 - 2) = 0`), illustrating that the `t * (ω - 2)` formula for `dim_l` also requires
`ω ≥ 3`. -/
theorem localMetricDim_windmillCliqueGraph_two {t : ℕ} (ht : 2 ≤ t) :
    (windmillCliqueGraph t 2).localMetricDim = 1 := by
  have hge : 1 ≤ (windmillCliqueGraph t 2).localMetricDim :=
    one_le_localMetricDim_of_exists_adj ⟨none, some (⟨0, by omega⟩, ⟨0, by omega⟩),
      windmillCliqueGraph_adj_none_some t 2 _⟩
  have hle : (windmillCliqueGraph t 2).localMetricDim ≤ 1 :=
    (windmillCliqueGraph t 2).localMetricDim_le_localAdjMetricDim.trans_eq
      (localAdjMetricDim_windmillCliqueGraph_two ht)
  exact le_antisymm hle hge

end Papers.arxiv_2507_13777
