module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_01294.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01294.Inequalities
import Papers.arxiv_2501_01294.Katona

/-!
# Local Lemmata for Edge-Weight Sums in Simplicial Complexes

Formalization of Section 4 ("Local lemmata") of Christian Reiher and Bjarne
Schülke, *Minimum degree in simplicial complexes* (`arXiv:2501.01294v1`), establishing lower bounds
on `∑_{F ∈ 𝒜} 1 / (|F| + 1)` for finite simplicial complexes `𝒜`.

## Main declarations

- `Papers.arxiv_2501_01294.sum_inv_card_add_one_ge_of_card_vertices_eq`: lower bound when
  `|V(𝒜)| = d`, `|𝒜| ≥ 2 ^ d - m + 1`, and `𝒜` has `d - s` faces of size `d - 1`.
- `Papers.arxiv_2501_01294.sum_inv_card_add_one_ge_of_card_vertices_gt`: unconditional lower
  bound `(2 ^ (d + 1) - m) / (d + 1) ≤ ∑_{F ∈ 𝒜} 1 / (|F| + 1)` for `|V(𝒜)| ≥ d + 1`.
- `Papers.arxiv_2501_01294.exists_sum_inv_card_add_one_ge_of_card_vertices_gt`: refined
  `(d - 1)`-layer lower bound for `|V(𝒜)| ≥ d + 1` and `s ≤ m - 2`.
- `Papers.arxiv_2501_01294.sum_inv_card_add_one_ge_simple`: coarse lower bound when `d ≥ 4` and
  `|𝒜| ≥ 2 ^ d - 2 * d + 2`.

## Source correspondence

- `main.tex`, Section 4 (`\label{sec:local}`, lines 1262–1514):
  - `\label{lem:local}`, `\eqref{eq:locweight1}`: `sum_inv_card_add_one_ge_of_card_vertices_eq`.
  - `\label{lem:unified}`, `\label{it:lub}`:
    `sum_inv_card_add_one_ge_of_card_vertices_gt`,
    `exists_sum_inv_card_add_one_ge_of_card_vertices_gt`.
  - `\label{lem:weightboundsimple}`: `sum_inv_card_add_one_ge_simple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01294

open Finset Colex

private lemma inv_card_add_one_nonneg {α : Type*} (F : Finset α) :
    (0 : ℝ) ≤ (1 : ℝ) / ((#F : ℝ) + 1) :=
  div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg #F) zero_le_one)

private lemma card_powersetCard_pred {α : Type*} {V : Finset α} {d : ℕ}
    (hd : 1 ≤ d) (hV : #V = d) : #(V.powersetCard (d - 1)) = d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [card_powersetCard, hV]; simp [Nat.choose_succ_self_right]

private lemma sum_powerset_erase_self {α : Type*} [DecidableEq α] {V : Finset α} {d : ℕ}
    (hV : #V = d) : ∑ F ∈ V.powerset.erase V, (1 : ℝ) / ((#F : ℝ) + 1) =
      ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) := by
  have hadd := add_sum_erase V.powerset (fun F ↦ (1 : ℝ) / ((#F : ℝ) + 1)) (mem_powerset_self V)
  rw [sum_powerset_inv_card_add_one V, hV] at hadd
  have : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hdiff : ∑ F ∈ V.powerset.erase V, (1 : ℝ) / ((#F : ℝ) + 1) =
      ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) - (1 : ℝ) / ((d : ℝ) + 1) := by linarith
  rw [hdiff]; field_simp; ring

private lemma powerset_erase_sdiff_spec {α : Type*} [DecidableEq α] {V : Finset α} {d : ℕ}
    (hd : 2 ≤ d) (hV : #V = d) {S : Finset (Finset α)} (hS : S ⊆ V.powersetCard (d - 1)) :
    #((V.powerset.erase V) \ S) = 2 ^ d - 1 - #S ∧
      ∑ F ∈ (V.powerset.erase V) \ S, (1 : ℝ) / ((#F : ℝ) + 1) =
        ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) - (#S : ℝ) / (d : ℝ) := by
  have hS_sub : S ⊆ V.powerset.erase V := fun F hF ↦ let ⟨hFV, hc⟩ := mem_powersetCard.mp (hS hF)
    mem_erase.mpr ⟨fun hEq ↦ by rw [hEq, hV] at hc; omega, mem_powerset.mpr hFV⟩
  have hcongr : ∀ F ∈ S, (1 : ℝ) / ((#F : ℝ) + 1) = (1 : ℝ) / (d : ℝ) := fun F hF ↦ by
    rw [(mem_powersetCard.mp (hS hF)).2, Nat.cast_sub (by omega : 1 ≤ d)]; ring_nf
  have hsplit := sum_sdiff hS_sub (f := fun F ↦ (1 : ℝ) / ((#F : ℝ) + 1))
  rw [sum_powerset_erase_self hV, sum_congr rfl hcongr, sum_const, nsmul_eq_mul,
    mul_one_div] at hsplit; refine ⟨?_, by linarith⟩
  rw [card_sdiff_of_subset hS_sub, card_erase_of_mem (mem_powerset_self V), card_powerset, hV]

/-- For a simplicial complex `𝒜` on `d` vertices (`d ≥ max s 2`, `m ≥ s + 2`) with at least
`2 ^ d - m + 1` edges and `d - s` edges of cardinality `d - 1`, there exists `r ≤ s` with
`2 ^ r ≤ m - 1` such that `∑_{F ∈ 𝒜} 1 / (|F| + 1)` is bounded below by
`(2 ^ (d + 1) - 2) / (d + 1) - (s / d + (m - 2 - s) / (d + 1 - r))`. -/
theorem sum_inv_card_add_one_ge_of_card_vertices_eq {α : Type*} [DecidableEq α]
    {d m s : ℕ} (hds : max s 2 ≤ d) (hms : s + 2 ≤ m)
    (𝒜 : FinSimplicialComplex α) (hV : #𝒜.vertices = d) (hcard : 2 ^ d - m + 1 ≤ #𝒜.edges)
    (hlayer : #(𝒜.edges.filter (#· = d - 1)) = d - s) :
    ∃ r : ℕ, r ≤ s ∧ 2 ^ r ≤ m - 1 ∧ ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) -
      ((s : ℝ) / (d : ℝ) + ((m : ℝ) - 2 - (s : ℝ)) / ((d : ℝ) + 1 - (r : ℝ))) ≤
        ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
  have hd2 : 2 ≤ d := le_trans (le_max_right s 2) hds
  have hsd : s ≤ d := le_trans (le_max_left s 2) hds; set V := 𝒜.vertices
  have hsub_pow : 𝒜.edges ⊆ V.powerset := fun F hF ↦ mem_powerset.mpr (𝒜.subset_vertices_of_mem hF)
  have hcard_sum : 2 ^ d + 1 ≤ #𝒜.edges + m := by have := 𝒜.one_le_card_edges; omega
  by_cases hVmem : V ∈ 𝒜.edges
  · have hpow_eq : 𝒜.edges = V.powerset := Subset.antisymm hsub_pow
      fun F hF ↦ 𝒜.down_closed hVmem (mem_powerset.mp hF)
    have hs0 : s = 0 := by
      have hc := card_powersetCard_pred (by omega) hV
      have hf : 𝒜.edges.filter (#· = d - 1) = V.powersetCard (d - 1) := by
        rw [hpow_eq]; ext F; simp [mem_powersetCard]
      rw [← hf, hlayer] at hc; omega
    refine ⟨0, by omega, by simp; omega, ?_⟩
    rw [hpow_eq, sum_powerset_inv_card_add_one V, hV, hs0]
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_add]
    have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    exact (sub_le_self _ (div_nonneg (by linarith) hpos.le)).trans
      (div_le_div_of_nonneg_right (by linarith) hpos.le)
  · let M₁ : Finset (Finset α) := V.powersetCard (d - 1) \ 𝒜.edges
    let ℬ : Finset (Finset α) := (V.powerset.erase V) \ M₁
    have hcard_M₁ : #M₁ = s := by
      have hinter : V.powersetCard (d - 1) ∩ 𝒜.edges = 𝒜.edges.filter (#· = d - 1) := by
        ext F; simp only [mem_inter, mem_powersetCard, mem_filter]
        exact ⟨fun ⟨⟨_, hc⟩, hF⟩ ↦ ⟨hF, hc⟩, fun ⟨hF, hc⟩ ↦ ⟨⟨𝒜.subset_vertices_of_mem hF, hc⟩, hF⟩⟩
      have hpart := card_sdiff_add_card_inter (V.powersetCard (d - 1)) 𝒜.edges
      rw [hinter, hlayer, card_powersetCard_pred (by omega) hV] at hpart; dsimp only [M₁]; omega
    obtain ⟨hcard_ℬ, hsum_ℬ⟩ := powerset_erase_sdiff_spec hd2 hV (sdiff_subset (t := 𝒜.edges))
    rw [hcard_M₁] at hcard_ℬ hsum_ℬ
    have h𝒜_sub_ℬ : 𝒜.edges ⊆ ℬ := fun F hF ↦ mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨fun hEq ↦ hVmem (hEq ▸ hF), hsub_pow hF⟩, fun hM ↦ (mem_sdiff.mp hM).2 hF⟩
    have hsplit_ℬ := sum_sdiff h𝒜_sub_ℬ (f := fun F ↦ (1 : ℝ) / ((#F : ℝ) + 1))
    by_cases hdiff_empty : ℬ \ 𝒜.edges = ∅
    · refine ⟨0, by omega, by simp; omega, ?_⟩
      rw [hdiff_empty, sum_empty, zero_add] at hsplit_ℬ; simp only [Nat.cast_zero, sub_zero]
      have hms_r : (s : ℝ) + 2 ≤ m := by exact_mod_cast hms
      linarith [div_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) - 2 - (s : ℝ))
        (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
    · obtain ⟨A_star, hA_mem, hA_min⟩ := exists_min_image (ℬ \ 𝒜.edges) card
        (Finset.nonempty_iff_ne_empty.mpr hdiff_empty)
      obtain ⟨hA_in_ℬ, hA_not_𝒜⟩ := mem_sdiff.mp hA_mem
      obtain ⟨hA_er, hA_not_M₁⟩ := mem_sdiff.mp hA_in_ℬ
      obtain ⟨hA_ne_V, hA_pow⟩ := mem_erase.mp hA_er
      have hA_sub_V : A_star ⊆ V := mem_powerset.mp hA_pow
      have hA_le : #A_star ≤ d - 2 := by
        have hlt : #A_star < d := lt_of_le_of_ne (hV ▸ card_le_card hA_sub_V)
          fun hc ↦ hA_ne_V (eq_of_subset_of_card_le hA_sub_V (hV ▸ hc.ge))
        by_contra hgt
        exact hA_not_M₁ (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hA_sub_V, by omega⟩, hA_not_𝒜⟩)
      set r := d - #A_star
      have hcard_sdiff_V : #(V \ A_star) = r := by rw [card_sdiff_of_subset hA_sub_V, hV]
      have hrs : r ≤ s := by
        have hinj : Set.InjOn (V.erase ·) ↑(V \ A_star) := fun x _ y hy hEq ↦ by
          dsimp only at hEq; by_contra hxy
          exact notMem_erase y V (hEq ▸ mem_erase.mpr ⟨Ne.symm hxy, (mem_sdiff.mp hy).1⟩)
        have himg : (V \ A_star).image (V.erase ·) ⊆ M₁ := fun F hF ↦ by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hF; rw [mem_sdiff] at hx
          refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨erase_subset x V, ?_⟩,
            fun hm ↦ hA_not_𝒜 (𝒜.down_closed hm (subset_erase.mpr ⟨hA_sub_V, hx.2⟩))⟩
          rw [card_erase_of_mem hx.1, hV]
        have hc := card_le_card himg; rwa [card_image_of_injOn hinj, hcard_sdiff_V, hcard_M₁] at hc
      have h2r : 2 ^ r ≤ m - 1 := by
        let supA := (V.powerset \ 𝒜.edges).filter (A_star ⊆ ·)
        have hsub_sup : (V \ A_star).powerset ⊆ supA.image (· \ A_star) := fun T hT ↦ by
          rw [mem_powerset] at hT
          have hmem : A_star ∪ T ∈ supA := mem_filter.mpr ⟨mem_sdiff.mpr
            ⟨mem_powerset.mpr (Finset.union_subset hA_sub_V (hT.trans sdiff_subset)),
              fun hm ↦ hA_not_𝒜 (𝒜.down_closed hm Finset.subset_union_left)⟩,
            Finset.subset_union_left⟩
          have hd : Disjoint A_star T :=
            Finset.disjoint_left.mpr fun x hxA hxT ↦ (mem_sdiff.mp (hT hxT)).2 hxA
          exact mem_image.mpr ⟨A_star ∪ T, hmem, by
            rw [union_comm, union_sdiff_cancel_right hd.symm]⟩
        have hc1 := (card_le_card hsub_sup).trans card_image_le
        have hc2 : #supA ≤ #(V.powerset \ 𝒜.edges) := card_filter_le _ _
        rw [card_powerset, hcard_sdiff_V] at hc1
        rw [card_sdiff_of_subset hsub_pow, card_powerset, hV] at hc2; omega
      have hcard_diff_le : #(ℬ \ 𝒜.edges) ≤ m - 2 - s := by
        have : d < 2 ^ d := Nat.lt_two_pow_self; rw [card_sdiff_of_subset h𝒜_sub_ℬ, hcard_ℬ]; omega
      have hden_pos : (0 : ℝ) < (d : ℝ) + 1 - (r : ℝ) := by
        linarith [show (r : ℝ) ≤ d by exact_mod_cast (le_trans hrs hsd)]
      have hsum_diff_le : ∑ F ∈ ℬ \ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1) ≤
          ((m : ℝ) - 2 - (s : ℝ)) / ((d : ℝ) + 1 - (r : ℝ)) := by
        refine (sum_le_card_nsmul _ _ ((1 : ℝ) / ((d : ℝ) + 1 - (r : ℝ))) fun F hF ↦ ?_).trans ?_
        · refine one_div_le_one_div_of_le hden_pos ?_
          have hcast : ((d - r : ℕ) : ℝ) ≤ #F := by exact_mod_cast (by have := hA_min F hF; omega)
          rw [Nat.cast_sub (le_trans hrs hsd)] at hcast; linarith
        · rw [nsmul_eq_mul, mul_one_div]
          refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_diff_le) hden_pos.le).trans_eq
            (by rw [Nat.cast_sub (by omega : s ≤ m - 2), Nat.cast_sub (by omega : 2 ≤ m)]
                push_cast; ring)
      exact ⟨r, hrs, h2r, by linarith⟩

private lemma card_filter_card_eq_one {α : Type*} [DecidableEq α]
    (𝒮 : FinSimplicialComplex α) : #(𝒮.edges.filter (#· = 1)) = #𝒮.vertices := by
  have heq : 𝒮.edges.filter (#· = 1) = 𝒮.vertices.image (fun x ↦ ({x} : Finset α)) := by
    ext F; simp only [mem_filter, mem_image]
    exact ⟨fun ⟨hF, h1⟩ ↦ let ⟨x, hx⟩ := card_eq_one.mp h1
        ⟨x, FinSimplicialComplex.singleton_mem_iff_mem_vertices.mp (hx ▸ hF), hx.symm⟩,
      fun ⟨x, hx, hEq⟩ ↦ hEq ▸
        ⟨FinSimplicialComplex.singleton_mem_iff_mem_vertices.mpr hx, card_singleton x⟩⟩
  rw [heq, card_image_of_injective _ singleton_injective]

private lemma exists_nat_complex_eq {α : Type*} [DecidableEq α] (𝒜 : FinSimplicialComplex α) :
    ∃ 𝒜' : FinSimplicialComplex ℕ, #𝒜'.edges = #𝒜.edges ∧ #𝒜'.vertices = #𝒜.vertices ∧
      (∀ k : ℕ, #(𝒜'.edges.filter (#· = k)) = #(𝒜.edges.filter (#· = k))) ∧
      ∑ F ∈ 𝒜'.edges, (1 : ℝ) / ((#F : ℝ) + 1) = ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
  classical
  let e : ↥𝒜.vertices ≃ Fin #𝒜.vertices := Fintype.equivFinOfCardEq (Fintype.card_coe 𝒜.vertices)
  let f : α → ℕ := fun x ↦ if hx : x ∈ 𝒜.vertices then (e ⟨x, hx⟩).val else 0
  have hfinj : Set.InjOn f 𝒜.vertices := fun x hx y hy hxy ↦ by
    rw [mem_coe] at hx hy; simp only [f, hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (e.injective (Fin.ext hxy))
  have hcard_img : ∀ S ∈ 𝒜.edges, #(S.image f) = #S := fun S hS ↦
    card_image_of_injOn (hfinj.mono (𝒜.subset_vertices_of_mem hS))
  have hsub_img : ∀ {A B}, A ∈ 𝒜.edges → B ∈ 𝒜.edges → A.image f = B.image f → A ⊆ B :=
    fun hA hB hEq x hx ↦ let ⟨y, hy, hfy⟩ := mem_image.mp (hEq ▸ mem_image_of_mem f hx)
      hfinj (𝒜.subset_vertices_of_mem hB hy) (𝒜.subset_vertices_of_mem hA hx) hfy ▸ hy
  have hinj_edges : Set.InjOn (image f) ↑𝒜.edges := fun S₁ hS₁ S₂ hS₂ hEq ↦
    Subset.antisymm (hsub_img hS₁ hS₂ hEq) (hsub_img hS₂ hS₁ hEq.symm)
  let 𝒜' : FinSimplicialComplex ℕ :=
    { edges := 𝒜.edges.image (image f), nonempty := 𝒜.nonempty.image _
      down_closed := fun T T' hT hsub ↦ by
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
        refine mem_image.mpr ⟨S.filter (f · ∈ T'), 𝒜.down_closed hS (filter_subset _ S), ?_⟩
        ext n; simp only [mem_image, mem_filter]
        exact ⟨fun ⟨a, ⟨_, hfa⟩, hEq⟩ ↦ hEq ▸ hfa,
          fun hn ↦ let ⟨a, ha, hEq⟩ := mem_image.mp (hsub hn); ⟨a, ⟨ha, hEq ▸ hn⟩, hEq⟩⟩ }
  have hlayer : ∀ k : ℕ, #(𝒜'.edges.filter (#· = k)) = #(𝒜.edges.filter (#· = k)) := fun k ↦ by
    have himg : 𝒜'.edges.filter (#· = k) = (𝒜.edges.filter (#· = k)).image (image f) := by
      ext T; simp only [𝒜', mem_filter, mem_image]
      exact ⟨fun ⟨⟨S, hS, hEq⟩, hc⟩ ↦ ⟨S, ⟨hS, (hcard_img S hS).symm.trans (hEq ▸ hc)⟩, hEq⟩,
        fun ⟨S, ⟨hS, hc⟩, hEq⟩ ↦ ⟨⟨S, hS, hEq⟩, hEq ▸ (hcard_img S hS).trans hc⟩⟩
    rw [himg, card_image_of_injOn (hinj_edges.mono (coe_subset.mpr (filter_subset _ _)))]
  refine ⟨𝒜', card_image_of_injOn hinj_edges, ?_, hlayer, ?_⟩
  · rw [← card_filter_card_eq_one 𝒜', ← card_filter_card_eq_one 𝒜, hlayer 1]
  · change ∑ F ∈ 𝒜.edges.image (image f), _ = _
    rw [sum_image hinj_edges]; exact sum_congr rfl fun S hS ↦ by rw [hcard_img S hS]

private def UnifiedConclusion (d m : ℕ) (𝒜 : FinSimplicialComplex ℕ) : Prop :=
  (((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) ≤ ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1)) ∧
    ∀ s : ℕ, s ≤ m - 2 → #(𝒜.edges.filter (#· = d - 1)) = d - s - 1 →
      ∃ r : ℕ, r ≤ s + 1 ∧ 2 ^ r ≤ m ∧ ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) -
        (((s : ℝ) + 1) / (d : ℝ) + ((m : ℝ) - 2 - (s : ℝ)) / ((d : ℝ) + 1 - (r : ℝ)) - 1 / 2) ≤
          ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1)

private lemma UnifiedConclusion.mono {d m : ℕ} {𝒜' 𝒜 : FinSimplicialComplex ℕ}
    (h : UnifiedConclusion d m 𝒜')
    (hsum : ∑ F ∈ 𝒜'.edges, (1 : ℝ) / ((#F : ℝ) + 1) ≤ ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1))
    (hlayer : #(𝒜'.edges.filter (#· = d - 1)) = #(𝒜.edges.filter (#· = d - 1))) :
    UnifiedConclusion d m 𝒜 := ⟨h.1.trans hsum, fun s hs hl ↦
  let ⟨r, hr1, hr2, hrs⟩ := h.2 s hs (hlayer.trans hl); ⟨r, hr1, hr2, hrs.trans hsum⟩⟩

private lemma exists_erase_maximal (d : ℕ) (𝒮 : FinSimplicialComplex ℕ) {M : Finset ℕ}
    (hM : M ∈ 𝒮.edges) (h2 : 2 ≤ #M) (hne : #M ≠ d - 1)
    (hmax : ∀ ⦃F : Finset ℕ⦄, F ∈ 𝒮.edges → M ⊆ F → F = M) :
    ∃ 𝒮' : FinSimplicialComplex ℕ, #𝒮'.edges = #𝒮.edges - 1 ∧ #𝒮'.vertices = #𝒮.vertices ∧
      #(𝒮'.edges.filter (#· = d - 1)) = #(𝒮.edges.filter (#· = d - 1)) ∧
      ∑ F ∈ 𝒮'.edges, (1 : ℝ) / ((#F : ℝ) + 1) ≤ ∑ F ∈ 𝒮.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
  have hM_ne : M ≠ ∅ := (card_pos.mp (by omega)).ne_empty
  let 𝒮' : FinSimplicialComplex ℕ :=
    { edges := 𝒮.edges.erase M, nonempty := ⟨∅, mem_erase.mpr ⟨hM_ne.symm, 𝒮.empty_mem⟩⟩
      down_closed := fun F F' hF hsub ↦ by rw [mem_erase] at hF ⊢; exact
        ⟨fun hEq ↦ hF.1 (hmax hF.2 (hEq ▸ hsub)), 𝒮.down_closed hF.2 hsub⟩ }
  have hV : 𝒮'.vertices = 𝒮.vertices := by
    ext x; rw [← FinSimplicialComplex.singleton_mem_iff_mem_vertices,
      ← FinSimplicialComplex.singleton_mem_iff_mem_vertices]
    change {x} ∈ 𝒮.edges.erase M ↔ {x} ∈ 𝒮.edges; rw [mem_erase]
    exact ⟨And.right, fun hx ↦ ⟨fun hEq ↦ by have := congrArg card hEq; simp at this; omega, hx⟩⟩
  have hl : 𝒮'.edges.filter (#· = d - 1) = 𝒮.edges.filter (#· = d - 1) := by
    ext F; simp only [𝒮', mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, hF⟩, hc⟩ ↦ ⟨hF, hc⟩, fun ⟨hF, hc⟩ ↦ ⟨⟨fun hEq ↦ hne (hEq ▸ hc), hF⟩, hc⟩⟩
  exact ⟨𝒮', card_erase_of_mem hM, congrArg card hV, congrArg card hl,
    sum_le_sum_of_subset_of_nonneg (erase_subset M 𝒮.edges) (fun F _ _ ↦ inv_card_add_one_nonneg F)⟩

private lemma exists_colex_layers {d : ℕ} (𝒜 : FinSimplicialComplex ℕ)
    (hlt : ∀ F ∈ 𝒜.edges, #F < d) :
    ∃ 𝒜₁ : FinSimplicialComplex ℕ, #𝒜₁.edges = #𝒜.edges ∧ 𝒜₁.vertices = range #𝒜.vertices ∧
      (∀ μ : ℕ, 𝒜₁.edges.filter (#· = μ) = colexInitSegLayer μ #(𝒜₁.edges.filter (#· = μ))) ∧
      #(𝒜₁.edges.filter (#· = d - 1)) = #(𝒜.edges.filter (#· = d - 1)) ∧
      (∀ F ∈ 𝒜₁.edges, #F < d) ∧
      ∑ F ∈ 𝒜₁.edges, (1 : ℝ) / ((#F : ℝ) + 1) = ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
  obtain ⟨_, hdown₁, hlayer_eq₁, hcard_layer₁, hcard_tot₁⟩ :=
    biUnion_colexInitSegLayer_spec (M := Set.univ) (ℱ := 𝒜.edges)
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ hy hxy _ ↦ 𝒜.down_closed hy hxy)
  set E₁ := (𝒜.edges.image card).biUnion (fun μ ↦ colexInitSegLayer μ #(𝒜.edges.filter (#· = μ)))
  let 𝒜₁ : FinSimplicialComplex ℕ :=
    { edges := E₁, nonempty := card_pos.mp (hcard_tot₁ ▸ 𝒜.one_le_card_edges)
      down_closed := fun y x hy hxy ↦ hdown₁ hy hxy (Set.mem_univ _) }
  have hlt₁ : ∀ F ∈ 𝒜₁.edges, #F < d := fun F hF ↦ by
    obtain ⟨μ, hμ, hFμ⟩ := mem_biUnion.mp hF; obtain ⟨G, hG, rfl⟩ := mem_image.mp hμ
    exact card_eq_of_mem_colexInitSegLayer hFμ ▸ hlt G hG
  have hV₁ : 𝒜₁.vertices = range #𝒜.vertices := by
    have hl1 : 𝒜₁.edges.filter (#· = 1) = (range #𝒜.vertices).image (fun i ↦ ({i} : Finset ℕ)) := by
      change E₁.filter (#· = 1) = _
      rw [hlayer_eq₁ 1, card_filter_card_eq_one 𝒜, colexInitSegLayer_one]
    ext x; rw [← FinSimplicialComplex.singleton_mem_iff_mem_vertices]
    have hiff : {x} ∈ 𝒜₁.edges ↔ {x} ∈ 𝒜₁.edges.filter (#· = 1) := by simp
    rw [hiff, hl1, mem_image]; simp [singleton_inj]
  have hsum : ∑ F ∈ 𝒜₁.edges, (1 : ℝ) / ((#F : ℝ) + 1) =
      ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
    rw [← sum_fiberwise_of_maps_to (t := range d) (fun F hF ↦ mem_range.mpr (hlt₁ F hF)),
      ← sum_fiberwise_of_maps_to (t := range d) (fun F hF ↦ mem_range.mpr (hlt F hF))]
    refine sum_congr rfl fun μ _ ↦ ?_
    have hc₁ : ∀ F ∈ 𝒜₁.edges.filter (#· = μ), (1 : ℝ) / ((#F : ℝ) + 1) = 1 / ((μ : ℝ) + 1) :=
      fun F hF ↦ by rw [(mem_filter.mp hF).2]
    have hc₀ : ∀ F ∈ 𝒜.edges.filter (#· = μ), (1 : ℝ) / ((#F : ℝ) + 1) = 1 / ((μ : ℝ) + 1) :=
      fun F hF ↦ by rw [(mem_filter.mp hF).2]
    rw [sum_congr rfl hc₁, sum_congr rfl hc₀, sum_const, sum_const,
      show #(𝒜₁.edges.filter (#· = μ)) = #(𝒜.edges.filter (#· = μ)) from hcard_layer₁ μ]
  refine ⟨𝒜₁, hcard_tot₁, hV₁, fun μ ↦ ?_, hcard_layer₁ (d - 1), hlt₁, hsum⟩
  change E₁.filter (#· = μ) = colexInitSegLayer μ #(E₁.filter (#· = μ))
  rw [hcard_layer₁ μ, hlayer_eq₁ μ]

private lemma sum_powerset_le_pred_two {d : ℕ} (hd : 3 ≤ d) :
    ∑ F ∈ (range d).powerset.filter (#· ≤ d - 2), (1 : ℝ) / ((#F : ℝ) + 1) =
      ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) - 1 ∧
    #((range d).powerset.filter (#· ≤ d - 2)) = 2 ^ d - d - 1 ∧
    #((range d).powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2)) = 2 ^ d - 2 * d - 2 ∧
    2 * d + 2 ≤ 2 ^ d := by
  set V := range d; set ℰ := V.powerset.filter (#· ≤ d - 2)
  have hEq : ℰ = (V.powerset.erase V) \ V.powersetCard (d - 1) := by
    ext F; simp only [ℰ, mem_filter, mem_sdiff, mem_erase, mem_powerset, mem_powersetCard]
    refine ⟨fun ⟨hFV, hle⟩ ↦ ⟨⟨fun h ↦ by rw [h, card_range] at hle; omega, hFV⟩,
      fun ⟨_, hc⟩ ↦ by omega⟩, fun ⟨⟨hne, hFV⟩, hnot⟩ ↦ ⟨hFV, ?_⟩⟩
    have hlt : #F < d := lt_of_le_of_ne (by simpa [V] using card_le_card hFV)
      fun hc ↦ hne (eq_of_subset_of_card_le hFV (by simp [V, hc]))
    by_contra hgt; exact hnot ⟨hFV, by omega⟩
  obtain ⟨hc, hs⟩ := powerset_erase_sdiff_spec (by omega) (card_range d) Subset.rfl
  rw [card_powersetCard_pred (by omega) (card_range d)] at hc hs
  rw [div_self (by positivity : (d : ℝ) ≠ 0)] at hs; have hlt2d : d < 2 ^ d := Nat.lt_two_pow_self
  have hcℰ : #ℰ = 2 ^ d - d - 1 := by rw [hEq]; dsimp only [V]; omega
  have hpart := card_filter_add_card_filter_not (s := ℰ) (p := (2 ≤ #·))
  have hlow : ℰ.filter (fun F ↦ ¬ 2 ≤ #F) = insert ∅ (V.image (fun i ↦ ({i} : Finset ℕ))) := by
    ext F; simp only [ℰ, mem_filter, mem_powerset, not_le, mem_insert, mem_image]
    refine ⟨fun ⟨⟨hFV, _⟩, hlt⟩ ↦ ?_, ?_⟩
    · rcases (by omega : #F = 0 ∨ #F = 1) with h0 | h1
      · exact Or.inl (card_eq_zero.mp h0)
      · obtain ⟨x, rfl⟩ := card_eq_one.mp h1; exact Or.inr ⟨x, hFV (mem_singleton_self x), rfl⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨⟨Finset.empty_subset _, by simp⟩, by simp⟩
      · exact ⟨⟨singleton_subset_iff.mpr hx, by simp; omega⟩, by simp⟩
  have hclow : #(ℰ.filter (fun F ↦ ¬ 2 ≤ #F)) = d + 1 := by
    rw [hlow, card_insert_of_notMem (by simp), card_image_of_injective _ singleton_injective,
      card_range]
  have hmid : ℰ.filter (2 ≤ #·) = V.powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2) := by
    ext F; simp only [ℰ, mem_filter]; tauto
  rw [hclow, hmid, hcℰ] at hpart; exact ⟨hEq ▸ hs, hcℰ, by omega, by omega⟩

private lemma isColexInitSegOn_not_subset_top {d k : ℕ} :
    let M : Set ℕ := {μ : ℕ | 2 ≤ μ ∧ μ ≤ d - 2}
    IsColexInitSegOn M (((range d).powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2)).filter
      (fun A ↦ ¬ Ico (d - k) d ⊆ A)) := by
  intro M; have hbase := isColexInitSegOn_powerset_filter M d
  refine ⟨fun A hA ↦ (mem_filter.mp (mem_filter.mp hA).1).2, fun A B hA hBM hBA ↦ ?_⟩
  have hA1 := (mem_filter.mp hA).1; refine mem_filter.mpr ⟨hbase.2 hA1 hBM hBA, fun hIsubB ↦ ?_⟩
  obtain ⟨w, hwA, hwB, hwmax⟩ := toColex_lt_toColex_iff_exists_forall_lt.mp hBA
  have hwd : w < d := mem_range.mp (mem_powerset.mp (mem_filter.mp hA1).1 hwA)
  have hw_not_I : w ∉ Ico (d - k) d := fun hwI ↦ hwB (hIsubB hwI)
  obtain ⟨j, hjI, hjA⟩ := Finset.not_subset.mp (mem_filter.mp hA).2
  have hj_lt_w : j < w := hwmax j (hIsubB hjI) hjA
  have hj_ge : d - k ≤ j := (mem_Ico.mp hjI).1; rw [mem_Ico] at hw_not_I; omega

private noncomputable def baseEdges (d D k : ℕ) : Finset (Finset ℕ) :=
  insert ∅ ((range D).image (fun i ↦ ({i} : Finset ℕ)) ∪ colexInitSegLayer (d - 1) k)

private lemma card_of_mem_baseEdges {d D k : ℕ} {F : Finset ℕ} (hF : F ∈ baseEdges d D k) :
    #F = 0 ∨ #F = 1 ∨ (#F = d - 1 ∧ F ∈ colexInitSegLayer (d - 1) k) := by
  simp only [baseEdges, mem_insert, mem_union] at hF; rcases hF with rfl | h1 | hFL
  · exact Or.inl card_empty
  · obtain ⟨i, _, rfl⟩ := mem_image.mp h1; exact Or.inr (Or.inl (card_singleton i))
  · exact Or.inr (Or.inr ⟨card_eq_of_mem_colexInitSegLayer hFL, hFL⟩)

private lemma baseEdges_union_spec {d D k : ℕ} (hd : 3 ≤ d) {ℱ : Finset (Finset ℕ)}
    (hℱ : ∀ F ∈ ℱ, 2 ≤ #F ∧ #F ≤ d - 2) : #(baseEdges d D k ∪ ℱ) = 1 + D + #ℱ + k ∧
      (baseEdges d D k ∪ ℱ).filter (#· = d - 1) = colexInitSegLayer (d - 1) k ∧
      (∀ x : ℕ, {x} ∈ baseEdges d D k ∪ ℱ ↔ x ∈ range D) ∧
      ∑ F ∈ baseEdges d D k ∪ ℱ, (1 : ℝ) / ((#F : ℝ) + 1) =
        1 + (D : ℝ) / 2 + (k : ℝ) / (d : ℝ) + ∑ F ∈ ℱ, (1 : ℝ) / ((#F : ℝ) + 1) := by
  set S₁ := (range D).image (fun i ↦ ({i} : Finset ℕ)); set L := colexInitSegLayer (d - 1) k
  have hcardL : #L = k := card_colexInitSegLayer_of_pos (by omega) k
  have hd_S₁_L : Disjoint S₁ L := Finset.disjoint_right.mpr fun F hFL hFS ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hFS
    have hc := card_eq_of_mem_colexInitSegLayer hFL; simp at hc; omega
  have hnot0 : (∅ : Finset ℕ) ∉ S₁ ∪ L := by
    rw [mem_union]; rintro (h1 | hL)
    · simp [S₁] at h1
    · have hc := card_eq_of_mem_colexInitSegLayer hL; simp at hc; omega
  have hd_all : Disjoint (baseEdges d D k) ℱ := Finset.disjoint_right.mpr fun F hFF hB ↦ by
    have := hℱ F hFF; rcases card_of_mem_baseEdges hB with h | h | ⟨h, _⟩ <;> omega
  have hsumS₁ : ∑ F ∈ S₁, (1 : ℝ) / ((#F : ℝ) + 1) = (D : ℝ) / 2 := by
    rw [sum_image (fun _ _ _ _ h ↦ singleton_injective h)]; norm_num [sum_const, mul_one_div]
  have hsumL : ∑ F ∈ L, (1 : ℝ) / ((#F : ℝ) + 1) = (k : ℝ) / (d : ℝ) := by
    have hc : ∀ F ∈ L, (1 : ℝ) / ((#F : ℝ) + 1) = (1 : ℝ) / (d : ℝ) := fun F hF ↦ by
      rw [card_eq_of_mem_colexInitSegLayer hF, Nat.cast_sub (by omega : 1 ≤ d)]; ring_nf
    rw [sum_congr rfl hc, sum_const, hcardL, nsmul_eq_mul, mul_one_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hd_all, baseEdges, card_insert_of_notMem hnot0,
      card_union_of_disjoint hd_S₁_L, card_image_of_injective _ singleton_injective, card_range,
      hcardL]; omega
  · ext F; simp only [mem_filter, mem_union]; refine ⟨fun ⟨hFB, hc⟩ ↦ ?_, fun hFL ↦
      ⟨Or.inl (mem_insert_of_mem (mem_union_right _ hFL)), card_eq_of_mem_colexInitSegLayer hFL⟩⟩
    rcases hFB with hB | hFF
    · rcases card_of_mem_baseEdges hB with h | h | ⟨_, hFL⟩ <;> [omega; omega; exact hFL]
    · have := hℱ F hFF; omega
  · intro x; rw [mem_union]; refine ⟨fun h ↦ ?_, fun hx ↦
      Or.inl (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨x, hx, rfl⟩)))⟩
    rcases h with hB | hFF
    · simp only [baseEdges, mem_insert, mem_union] at hB; rcases hB with h0 | h1 | hFL
      · exact absurd h0 (singleton_ne_empty x)
      · obtain ⟨i, hi, hEq⟩ := mem_image.mp h1; exact singleton_injective hEq ▸ hi
      · have := card_eq_of_mem_colexInitSegLayer hFL; simp at this; omega
    · have := (hℱ {x} hFF).1; simp at this
  · rw [sum_union hd_all, baseEdges, sum_insert hnot0, sum_union hd_S₁_L, hsumS₁, hsumL]
    norm_num; ring

private lemma exists_midComplex {d D k ℓ : ℕ} (hd : 3 ≤ d) (hdD : d ≤ D) (hk : k ≤ d - 1)
    (hℓ : ℓ ≤ #((range D).powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2)))
    (h𝒬 : ((range d).powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2)).filter
      (fun A ↦ ¬ Ico (d - k) d ⊆ A) ⊆ colexInitSegOn {μ : ℕ | 2 ≤ μ ∧ μ ≤ d - 2} ℓ) :
    ∃ ℬ : FinSimplicialComplex ℕ, ℬ.vertices = range D ∧ #ℬ.edges = 1 + D + ℓ + k ∧
      ℬ.edges.filter (#· = d - 1) = (Ico (d - k) d).image ((range d).erase ·) ∧
      #(ℬ.edges.filter (#· = d - 1)) = k ∧
      (∀ F : Finset ℕ, F ∈ colexInitSegOn {μ : ℕ | 2 ≤ μ ∧ μ ≤ d - 2} ℓ ↔
        F ∈ ℬ.edges ∧ 2 ≤ #F ∧ #F ≤ d - 2) ∧ (∀ F ∈ ℬ.edges, #F < d) ∧
      ∑ F ∈ ℬ.edges, (1 : ℝ) / ((#F : ℝ) + 1) = 1 + (D : ℝ) / 2 + (k : ℝ) / (d : ℝ) +
        ∑ F ∈ colexInitSegOn {μ : ℕ | 2 ≤ μ ∧ μ ≤ d - 2} ℓ, (1 : ℝ) / ((#F : ℝ) + 1) := by
  let M_set : Set ℕ := {μ : ℕ | 2 ≤ μ ∧ μ ≤ d - 2}; set 𝒯 := colexInitSegOn M_set ℓ
  have h𝒯_init := isColexInitSegOn_colexInitSegOn M_set ℓ
  have h𝒯_M : ∀ F ∈ 𝒯, 2 ≤ #F ∧ #F ≤ d - 2 := h𝒯_init.1
  have hcard𝒯 : #𝒯 = ℓ := card_colexInitSegOn_of_exists (fun A hA ↦ (mem_filter.mp hA).2) hℓ
  have h𝒯_sub := h𝒯_init.subset_of_card_le (isColexInitSegOn_powerset_filter M_set D)
    (le_of_eq_of_le hcard𝒯 hℓ)
  have hL_eq : colexInitSegLayer (d - 1) k = (Ico (d - k) d).image ((range d).erase ·) :=
    colexInitSegLayer_pred_of_le (by omega) (by omega)
  let ℬ : FinSimplicialComplex ℕ :=
    { edges := baseEdges d D k ∪ 𝒯, nonempty := ⟨∅, mem_union_left _ (mem_insert_self _ _)⟩
      down_closed := fun F F' hF hsub ↦ by
        have hFD : F ⊆ range D ∧ #F ≤ d - 1 := by
          simp only [baseEdges, mem_union, mem_insert] at hF; rcases hF with (rfl | h1 | hl) | hT
          · exact ⟨Finset.empty_subset _, by simp⟩
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
            exact ⟨singleton_subset_iff.mpr hi, by simp; omega⟩
          · rw [hL_eq] at hl; obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
            exact ⟨(erase_subset i _).trans (range_mono hdD), by
              rw [card_erase_of_mem (mem_range.mpr (mem_Ico.mp hi).2), card_range]⟩
          · exact ⟨mem_powerset.mp (mem_filter.mp (h𝒯_sub hT)).1, (h𝒯_M F hT).2.trans (by omega)⟩
        have hF'_le : #F' ≤ #F := card_le_card hsub; by_cases hc0 : #F' = 0
        · exact card_eq_zero.mp hc0 ▸ mem_union_left _ (mem_insert_self _ _)
        · by_cases hc1 : #F' = 1
          · obtain ⟨x, rfl⟩ := card_eq_one.mp hc1
            exact mem_union_left _ (mem_insert_of_mem (mem_union_left _
              (mem_image.mpr ⟨x, hFD.1 (hsub (mem_singleton_self x)), rfl⟩)))
          · by_cases hcd1 : #F' = d - 1
            · exact (eq_of_subset_of_card_le hsub (by omega)) ▸ hF
            · have hF'_M : 2 ≤ #F' ∧ #F' ≤ d - 2 := ⟨by omega, by omega⟩
              refine mem_union_right _ ?_; rcases mem_union.mp hF with hB | hT
              · rcases card_of_mem_baseEdges hB with h0 | h1 | ⟨_, hl⟩ <;> try omega
                rw [hL_eq] at hl; obtain ⟨i, hiI, rfl⟩ := mem_image.mp hl
                exact h𝒬 (mem_filter.mpr ⟨mem_filter.mpr
                  ⟨mem_powerset.mpr (hsub.trans (erase_subset i _)), hF'_M⟩,
                  fun hIsub ↦ notMem_erase i _ (hsub (hIsub hiI))⟩)
              · exact if hEq : F' = F then hEq ▸ hT else h𝒯_init.2 hT hF'_M
                  (lt_of_le_of_ne (toColex_le_toColex_of_subset hsub) (mt toColex_inj.mp hEq)) }
  obtain ⟨hc_edges, hl_filt, hsing, hsum⟩ := baseEdges_union_spec (d := d) (D := D) (k := k) hd h𝒯_M
  rw [hcard𝒯] at hc_edges; have hV : ℬ.vertices = range D := by
    ext x; rw [← FinSimplicialComplex.singleton_mem_iff_mem_vertices]; exact hsing x
  refine ⟨ℬ, hV, hc_edges, hl_filt.trans hL_eq,
    hl_filt.symm ▸ card_colexInitSegLayer_of_pos (by omega) k, ?_, ?_, hsum⟩
  · intro F; change F ∈ 𝒯 ↔ F ∈ baseEdges d D k ∪ 𝒯 ∧ 2 ≤ #F ∧ #F ≤ d - 2; rw [mem_union]
    refine ⟨fun hFT ↦ ⟨Or.inr hFT, h𝒯_M F hFT⟩, fun ⟨hBT, hM⟩ ↦ hBT.resolve_left fun hB ↦ ?_⟩
    rcases card_of_mem_baseEdges hB with h | h | ⟨h, _⟩ <;> omega
  · intro F hF; change F ∈ baseEdges d D k ∪ 𝒯 at hF; rcases mem_union.mp hF with hB | hFT
    · rcases card_of_mem_baseEdges hB with h | h | ⟨h, _⟩ <;> omega
    · have := h𝒯_M F hFT; omega

private lemma unified_first_case_eq {d m D : ℕ} (hd3 : 3 ≤ d) (hmd : m ≤ d) (hD : d + 1 ≤ D)
    {ℬ : FinSimplicialComplex ℕ} {𝒯 : Finset (Finset ℕ)}
    (h𝒯_init : IsColexInitSegOn {μ : ℕ | 2 ≤ μ ∧ μ ≤ d - 2} 𝒯) (hV_ℬ : ℬ.vertices = range D)
    (h𝒯_mem : ∀ F : Finset ℕ, F ∈ 𝒯 ↔ F ∈ ℬ.edges ∧ 2 ≤ #F ∧ #F ≤ d - 2)
    (hlt_ℬ : ∀ F ∈ ℬ.edges, #F < d) (h𝒯_ge : 2 ^ d - 2 * d - 2 ≤ #𝒯)
    (heq_edges : #ℬ.edges = 2 ^ d - m + 1) :
    ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) ≤ ∑ F ∈ ℬ.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
  set ℰ := (range d).powerset.filter (#· ≤ d - 2)
  obtain ⟨hsum_ℰ, hcard_ℰ, hcard_PM, _⟩ := sum_powerset_le_pred_two hd3
  have hPM_sub_𝒯 := (isColexInitSegOn_powerset_filter _ d).subset_of_card_le h𝒯_init
    (le_of_eq_of_le hcard_PM h𝒯_ge)
  have hℰ_sub_ℬ : ℰ ⊆ ℬ.edges := fun F hF ↦ by
    obtain ⟨hFd, hFle⟩ := mem_filter.mp hF; rw [mem_powerset] at hFd
    rcases (by omega : #F = 0 ∨ #F = 1 ∨ 2 ≤ #F) with h0 | h1 | h2
    · exact card_eq_zero.mp h0 ▸ ℬ.empty_mem
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1; have hxd := mem_range.mp (hFd (mem_singleton_self x))
      rw [FinSimplicialComplex.singleton_mem_iff_mem_vertices, hV_ℬ, mem_range]; omega
    · exact ((h𝒯_mem F).mp (hPM_sub_𝒯 (mem_filter.mpr ⟨mem_powerset.mpr hFd, h2, hFle⟩))).1
  have hd_mem_diff : ({d} : Finset ℕ) ∈ ℬ.edges \ ℰ := mem_sdiff.mpr ⟨by
    rw [FinSimplicialComplex.singleton_mem_iff_mem_vertices, hV_ℬ, mem_range]; omega, fun hE ↦ by
    have := mem_range.mp (mem_powerset.mp (mem_filter.mp hE).1 (mem_singleton_self d)); omega⟩
  set ℛ' := (ℬ.edges \ ℰ).erase {d}
  have hcard_ℛ' : #ℛ' = d - m + 1 := by
    have : d < 2 ^ d := Nat.lt_two_pow_self
    rw [card_erase_of_mem hd_mem_diff, card_sdiff_of_subset hℰ_sub_ℬ, heq_edges, hcard_ℰ]; omega
  have hsplit1 := sum_sdiff hℰ_sub_ℬ (f := fun F ↦ (1 : ℝ) / ((#F : ℝ) + 1))
  have hsplit2 := add_sum_erase (ℬ.edges \ ℰ) (fun F ↦ (1 : ℝ) / ((#F : ℝ) + 1)) hd_mem_diff
  have hsum_ℛ' : ((d : ℝ) - (m : ℝ) + 1) / ((d : ℝ) + 1) ≤
      ∑ F ∈ ℛ', (1 : ℝ) / ((#F : ℝ) + 1) := by
    have hle := card_nsmul_le_sum ℛ' (fun F ↦ (1 : ℝ) / ((#F : ℝ) + 1))
      ((1 : ℝ) / ((d : ℝ) + 1)) fun F hF ↦ one_div_le_one_div_of_le (by positivity) (by
        exact_mod_cast Nat.add_le_add_right (hlt_ℬ F (mem_sdiff.mp (mem_erase.mp hF).2).1).le 1)
    rwa [hcard_ℛ', nsmul_eq_mul, mul_one_div, Nat.cast_add, Nat.cast_sub hmd, Nat.cast_one] at hle
  rw [show (1 : ℝ) / ((#({d} : Finset ℕ) : ℝ) + 1) = 1 / 2 by norm_num] at hsplit2
  have hd_half : (2 : ℝ) / ((d : ℝ) + 1) ≤ 1 / 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have halg : ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) - 1 + 1 / 2 +
      ((d : ℝ) - (m : ℝ) + 1) / ((d : ℝ) + 1) =
        ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) + (1 / 2 - (2 : ℝ) / ((d : ℝ) + 1)) := by
    field_simp; ring
  linarith

private lemma unified_nat {d m : ℕ} (hm : 3 ≤ m) (hmd : m ≤ d) :
    ∀ N : ℕ, ∀ 𝒜 : FinSimplicialComplex ℕ,
      #𝒜.edges + #𝒜.vertices = N → d + 1 ≤ #𝒜.vertices → 2 ^ d - m + 1 ≤ #𝒜.edges →
      UnifiedConclusion d m 𝒜 := by
  have hd3 : 3 ≤ d := le_trans hm hmd
  have hm_lt_pow : m < 2 ^ d := lt_of_le_of_lt hmd Nat.lt_two_pow_self
  obtain ⟨_, _, hcard_PM_val, hpow_ge_2d⟩ := sum_powerset_le_pred_two hd3
  let M_set : Set ℕ := {μ : ℕ | 2 ≤ μ ∧ μ ≤ d - 2}
  set P_M := (range d).powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2)
  have hPM_sub_D : ∀ D' : ℕ, d ≤ D' →
      P_M ⊆ (range D').powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2) :=
    fun D' hdD' F hF ↦ mem_filter.mpr ⟨mem_powerset.mpr
      ((mem_powerset.mp (mem_filter.mp hF).1).trans (range_mono hdD')), (mem_filter.mp hF).2⟩
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro 𝒜 hN hV hcard; by_cases hex_ge : ∃ F ∈ 𝒜.edges, d ≤ #F
  · obtain ⟨F₀, hF₀, hF₀_ge⟩ := hex_ge
    obtain ⟨M, hM, hM_max_card⟩ := exists_max_image 𝒜.edges card ⟨F₀, hF₀⟩
    have hdM : d ≤ #M := le_trans hF₀_ge (hM_max_card F₀ hF₀)
    have hpow_le : 2 ^ d ≤ #𝒜.edges := (Nat.pow_le_pow_right (by norm_num) hdM).trans
      ((card_powerset M).symm ▸ card_le_card fun S hS ↦ 𝒜.down_closed hM (mem_powerset.mp hS))
    obtain ⟨𝒜', hc', hV', hl', hs'⟩ := exists_erase_maximal d 𝒜 hM (by omega) (by omega)
      fun F hF hsub ↦ (eq_of_subset_of_card_le hsub (hM_max_card F hF)).symm
    exact (ih (#𝒜'.edges + #𝒜'.vertices) (by omega) 𝒜' rfl (by omega) (by omega)).mono hs' hl'
  · push Not at hex_ge
    obtain ⟨𝒜₁, hc₁, hV₁, hl₁, hcd1_₁, hlt₁, hsum₁⟩ := exists_colex_layers 𝒜 hex_ge
    suffices h₁ : UnifiedConclusion d m 𝒜₁ from h₁.mono hsum₁.le hcd1_₁
    set D := #𝒜.vertices; set k := #(𝒜₁.edges.filter (#· = d - 1))
    by_cases hkd : d ≤ k
    · refine ⟨?_, fun s hs hk_eq ↦ by omega⟩
      have hsub_l : colexInitSegLayer (d - 1) d ⊆ 𝒜₁.edges :=
        (colexInitSegLayer_mono hkd).trans ((hl₁ (d - 1)).symm.subset.trans (filter_subset _ _))
      have hpow_sub : (range d).powerset.erase (range d) ⊆ 𝒜₁.edges := fun F hF ↦ by
        rw [mem_erase, mem_powerset] at hF
        obtain ⟨i, hi, hiF⟩ := Finset.not_subset.mp fun h ↦ hF.1 (Subset.antisymm hF.2 h)
        have her : (range d).erase i ∈ colexInitSegLayer (d - 1) d := by
          rw [colexInitSegLayer_pred_of_le (by omega) le_rfl]
          exact mem_image.mpr ⟨i, mem_Ico.mpr ⟨by omega, mem_range.mp hi⟩, rfl⟩
        exact 𝒜₁.down_closed (hsub_l her) (subset_erase.mpr ⟨hF.2, hiF⟩)
      have hsum_ge := sum_le_sum_of_subset_of_nonneg hpow_sub
        (fun F _ _ ↦ inv_card_add_one_nonneg F)
      rw [sum_powerset_erase_self (card_range d)] at hsum_ge
      have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans hsum_ge
    · have hk_le : k ≤ d - 1 := by omega
      set 𝔤𝒜₁ := 𝒜₁.edges.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2)
      set ℓ := #𝔤𝒜₁; set 𝒯 := colexInitSegOn M_set ℓ
      have h𝒯_init := isColexInitSegOn_colexInitSegOn M_set ℓ
      have hcard𝒯 : #𝒯 = ℓ :=
        card_colexInitSegOn_of_exists (fun F hF ↦ (mem_filter.mp hF).2) le_rfl
      have hℓ_le_D : ℓ ≤ #((range D).powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2)) :=
        card_le_card fun F hF ↦ mem_filter.mpr
          ⟨mem_powerset.mpr (hV₁ ▸ 𝒜₁.subset_vertices_of_mem (mem_filter.mp hF).1),
            (mem_filter.mp hF).2⟩
      have h𝒬_sub : (P_M.filter (fun A ↦ ¬ Ico (d - k) d ⊆ A)) ⊆ 𝒯 := by
        refine isColexInitSegOn_not_subset_top.subset_of_card_le h𝒯_init
          (le_of_le_of_eq (card_le_card fun A hA ↦ ?_) hcard𝒯.symm)
        obtain ⟨j, hjI, hjA⟩ := Finset.not_subset.mp (mem_filter.mp hA).2
        have hmem : (range d).erase j ∈ 𝒜₁.edges.filter (#· = d - 1) := by
          rw [hl₁ (d - 1), colexInitSegLayer_pred_of_le (by omega) (by omega)]
          exact mem_image.mpr ⟨j, hjI, rfl⟩
        exact mem_filter.mpr ⟨𝒜₁.down_closed (mem_filter.mp hmem).1 (subset_erase.mpr
          ⟨mem_powerset.mp (mem_filter.mp (mem_filter.mp hA).1).1, hjA⟩),
          (mem_filter.mp (mem_filter.mp hA).1).2⟩
      obtain ⟨ℬ, hV_ℬ, hdecomp_ℬ, hl_ℬ, hcl_ℬ, h𝒯_mem, hlt_ℬ, hsum_ℬ_eq⟩ :=
        exists_midComplex hd3 (by omega : d ≤ D) hk_le hℓ_le_D h𝒬_sub
      have h𝒜₁_eq_base : 𝒜₁.edges = baseEdges d D k ∪ 𝔤𝒜₁ := by
        have hl1_eq : 𝒜₁.edges.filter (#· = 1) = (range D).image (fun i ↦ ({i} : Finset ℕ)) := by
          rw [hl₁ 1, card_filter_card_eq_one 𝒜₁, hV₁, card_range, colexInitSegLayer_one]
        ext F; simp only [baseEdges, 𝔤𝒜₁, mem_union, mem_insert, mem_filter]
        rw [← hl1_eq, ← hl₁ (d - 1)]; simp only [mem_filter]; refine ⟨fun hF ↦ ?_, ?_⟩
        · have := hlt₁ F hF; by_cases hM : 2 ≤ #F ∧ #F ≤ d - 2
          · exact Or.inr ⟨hF, hM⟩
          · rcases (by omega : #F = 0 ∨ #F = 1 ∨ #F = d - 1) with h0 | h1 | hd1
            · exact Or.inl (Or.inl (card_eq_zero.mp h0))
            · exact Or.inl (Or.inr (Or.inl ⟨hF, h1⟩))
            · exact Or.inl (Or.inr (Or.inr ⟨hF, hd1⟩))
        · rintro ((rfl | ⟨hF, _⟩ | ⟨hF, _⟩) | ⟨hF, _⟩)
            <;> [exact 𝒜₁.empty_mem; exact hF; exact hF; exact hF]
      obtain ⟨h𝒜₁_card, _, _, h𝒜₁_sum⟩ := baseEdges_union_spec (d := d) (D := D) (k := k) hd3
        (ℱ := 𝔤𝒜₁) (fun F hF ↦ (mem_filter.mp hF).2)
      rw [← h𝒜₁_eq_base] at h𝒜₁_card h𝒜₁_sum
      have hkat := weighted_katona_sum (M := M_set) (ℱ := 𝔤𝒜₁) (fun F hF ↦ (mem_filter.mp hF).2)
        (fun x y hy hxy hxM ↦ mem_filter.mpr ⟨𝒜₁.down_closed (mem_filter.mp hy).1 hxy, hxM⟩)
        (w := fun μ ↦ (1 : ℝ) / ((μ : ℝ) + 1)) (fun μ μ' _ _ hle ↦ one_div_le_one_div_of_le
          (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1))
      suffices hℬ : UnifiedConclusion d m ℬ from
        hℬ.mono (by linarith [hsum_ℬ_eq, h𝒜₁_sum, hkat]) hcl_ℬ
      have hc_ℬ_eq : #ℬ.edges = #𝒜.edges := by omega
      have hc_ℬ_ge : 2 ^ d - m + 1 ≤ #ℬ.edges := hc_ℬ_eq ▸ hcard
      have hc_ℬ_pos : 1 ≤ #ℬ.edges := ℬ.one_le_card_edges
      have hVc_ℬ : #ℬ.vertices = D := by rw [hV_ℬ, card_range]
      have hD1_cast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      by_cases hcase1 : 2 ^ d - 2 * d - 2 ≤ ℓ ∧ 2 ^ d - d ≤ ℓ + D
      · rcases lt_or_eq_of_le hc_ℬ_ge with hgt_edges | heq_edges
        · rcases lt_or_eq_of_le hcase1.1 with hℓ_gt | hℓ_eq
          · have hne_diff : (𝒯 \ P_M).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
              have := card_le_card (sdiff_eq_empty_iff_subset.mp hemp); omega
            obtain ⟨X, hX_mem, hX_max⟩ := exists_max_image (𝒯 \ P_M) card hne_diff
            have hX_T : X ∈ 𝒯 := (mem_sdiff.mp hX_mem).1
            have hXM : 2 ≤ #X ∧ #X ≤ d - 2 := h𝒯_init.1 X hX_T
            have hX_not_d : ¬ X ⊆ range d := fun hsub ↦
              (mem_sdiff.mp hX_mem).2 (mem_filter.mpr ⟨mem_powerset.mpr hsub, hXM⟩)
            have hmax_X : ∀ ⦃F : Finset ℕ⦄, F ∈ ℬ.edges → X ⊆ F → F = X := fun F hF hsub ↦ by
              have hleF : #X ≤ #F := card_le_card hsub; have hltF : #F < d := hlt_ℬ F hF
              by_cases hcd1 : #F = d - 1
              · have hFl : F ∈ ℬ.edges.filter (#· = d - 1) := mem_filter.mpr ⟨hF, hcd1⟩
                rw [hl_ℬ] at hFl; obtain ⟨i, _, rfl⟩ := mem_image.mp hFl
                exact absurd (hsub.trans (erase_subset i _)) hX_not_d
              · have hFT : F ∈ 𝒯 := (h𝒯_mem F).mpr ⟨hF, by omega, by omega⟩
                have hF_not_PM : F ∉ P_M := fun hFPM ↦
                  hX_not_d (hsub.trans (mem_powerset.mp (mem_filter.mp hFPM).1))
                exact (eq_of_subset_of_card_le hsub
                  (hX_max F (mem_sdiff.mpr ⟨hFT, hF_not_PM⟩))).symm
            obtain ⟨ℬ', hc_ℬ', hV_ℬ', hl_ℬ', hs_ℬ'⟩ :=
              exists_erase_maximal d ℬ ((h𝒯_mem X).mp hX_T).1 hXM.1 (by omega) hmax_X
            exact (ih (#ℬ'.edges + #ℬ'.vertices) (by omega) ℬ' rfl (by omega) (by omega)).mono
              hs_ℬ' hl_ℬ'
          · have hℓ_D1 : ℓ ≤ #((range (D - 1)).powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2)) :=
              (hℓ_eq.symm.trans hcard_PM_val.symm).le.trans
                (card_le_card (hPM_sub_D (D - 1) (by omega)))
            obtain ⟨ℬ', hV_ℬ', hc_ℬ', _, hcl_ℬ', _, _, hsum_ℬ'⟩ :=
              exists_midComplex hd3 (by omega : d ≤ D - 1) hk_le hℓ_D1 h𝒬_sub
            have hVc_ℬ' : #ℬ'.vertices = D - 1 := by rw [hV_ℬ', card_range]
            exact (ih (#ℬ'.edges + #ℬ'.vertices) (by omega) ℬ' rfl (by omega) (by omega)).mono
              (by rw [hsum_ℬ', hsum_ℬ_eq, hD1_cast]; linarith) (hcl_ℬ'.trans hcl_ℬ.symm)
        · exact ⟨unified_first_case_eq hd3 hmd hV h𝒯_init hV_ℬ h𝒯_mem hlt_ℬ
            (le_of_le_of_eq hcase1.1 hcard𝒯.symm) heq_edges.symm, fun s hs hk_s ↦ by omega⟩
      · have hcase2 : ℓ < 2 ^ d - 2 * d - 2 ∨ ℓ + D < 2 ^ d - d := by
          by_contra hnot; push Not at hnot; exact hcase1 hnot
        rcases lt_or_eq_of_le hV with hD_gt | hD_eq1
        · have hℓ1_D1 :
              ℓ + 1 ≤ #((range (D - 1)).powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ d - 2)) :=
            (le_of_le_of_eq (by omega : ℓ + 1 ≤ 2 ^ d - 2 * d - 2) hcard_PM_val.symm).trans
              (card_le_card (hPM_sub_D (D - 1) (by omega)))
          obtain ⟨𝒞, hV_𝒞, hc_𝒞, _, hcl_𝒞, _, _, hsum_𝒞⟩ := exists_midComplex hd3
            (by omega : d ≤ D - 1) hk_le hℓ1_D1
            (h𝒬_sub.trans (colexInitSegOn_mono (Nat.le_succ ℓ)))
          have hVc_𝒞 : #𝒞.vertices = D - 1 := by rw [hV_𝒞, card_range]
          set 𝒯' := colexInitSegOn M_set (ℓ + 1)
          have hcard𝒯' : #𝒯' = ℓ + 1 :=
            card_colexInitSegOn_of_exists (fun A hA ↦ (mem_filter.mp hA).2) hℓ1_D1
          have hsub_𝒯' : 𝒯 ⊆ 𝒯' := colexInitSegOn_mono (Nat.le_succ ℓ)
          obtain ⟨U, hU_eq⟩ := card_eq_one.mp
            (by rw [card_sdiff_of_subset hsub_𝒯', hcard𝒯', hcard𝒯]; omega : #(𝒯' \ 𝒯) = 1)
          have hU2 : 2 ≤ #U := ((isColexInitSegOn_colexInitSegOn M_set (ℓ + 1)).1 U
            (mem_sdiff.mp (hU_eq ▸ mem_singleton_self U)).1).1
          have hsplit_𝒯' := sum_sdiff hsub_𝒯' (f := fun F ↦ (1 : ℝ) / ((#F : ℝ) + 1))
          rw [hU_eq, sum_singleton] at hsplit_𝒯'
          have hU_le : (1 : ℝ) / ((#U : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
            (by linarith [show (2 : ℝ) ≤ #U by exact_mod_cast hU2])
          exact (ih (#𝒞.edges + #𝒞.vertices) (by omega) 𝒞 rfl (by omega) (by omega)).mono
            (by rw [hsum_𝒞, hsum_ℬ_eq, hD1_cast]; linarith) (hcl_𝒞.trans hcl_ℬ.symm)
        · have hD_val : D = d + 1 := hD_eq1.symm; set s₀ := d - 1 - k
          have hℓ_le_PM : ℓ ≤ #P_M :=
            le_of_le_of_eq (by omega : ℓ ≤ 2 ^ d - 2 * d - 2) hcard_PM_val.symm
          obtain ⟨ℬ₀, hV_ℬ₀, hc_ℬ₀_eq, _, hcl_ℬ₀, _, _, hsum_ℬ₀⟩ :=
            exists_midComplex hd3 le_rfl hk_le hℓ_le_PM h𝒬_sub
          have hVc_ℬ₀ : #ℬ₀.vertices = d := by rw [hV_ℬ₀, card_range]
          obtain ⟨r, hr_le, h2r_le, hloc_sum⟩ :=
            sum_inv_card_add_one_ge_of_card_vertices_eq (s := s₀ + 1) (m := m + 1)
              (by omega) (by omega) ℬ₀ hVc_ℬ₀ (by omega) (by omega)
          have hsum_r : ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) - (((s₀ : ℝ) + 1) / (d : ℝ) +
              ((m : ℝ) - 2 - (s₀ : ℝ)) / ((d : ℝ) + 1 - (r : ℝ)) - 1 / 2) ≤
              ∑ F ∈ ℬ.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
            have hm_c : ((m + 1 : ℕ) : ℝ) - 2 - ((s₀ + 1 : ℕ) : ℝ) = (m : ℝ) - 2 - (s₀ : ℝ) := by
              push_cast; ring
            rw [hm_c, show ((s₀ + 1 : ℕ) : ℝ) = (s₀ : ℝ) + 1 by push_cast; ring,
              hsum_ℬ₀] at hloc_sum
            rw [hsum_ℬ_eq, show (D : ℝ) = (d : ℝ) + 1 by exact_mod_cast hD_val]; linarith
          refine ⟨?_, fun s hs hk_s ↦
            (by omega : s = s₀) ▸ ⟨r, hr_le, by simpa using h2r_le, hsum_r⟩⟩
          have hcor := cor_ineq2 hm hmd hr_le (by omega : s₀ + 1 ≤ m - 1) (by simpa using h2r_le)
          have hid : ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) - ((m : ℝ) - 2) / ((d : ℝ) + 1) =
              ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) := by field_simp; ring
          linarith

/-- For integers `3 ≤ m ≤ d` and any finite simplicial complex `𝒜` with at least `d + 1` vertices
and at least `2 ^ d - m + 1` edges, `(2 ^ (d + 1) - m) / (d + 1) ≤ ∑_{F ∈ 𝒜} 1 / (|F| + 1)`. -/
theorem sum_inv_card_add_one_ge_of_card_vertices_gt {α : Type*} [DecidableEq α] {d m : ℕ}
    (hm : 3 ≤ m) (hmd : m ≤ d) (𝒜 : FinSimplicialComplex α) (hV : d + 1 ≤ #𝒜.vertices)
    (hcard : 2 ^ d - m + 1 ≤ #𝒜.edges) :
    ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) ≤ ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
  obtain ⟨𝒜', he, hv, _, hsum⟩ := exists_nat_complex_eq 𝒜
  exact hsum ▸ (unified_nat hm hmd (#𝒜'.edges + #𝒜'.vertices) 𝒜' rfl (hv ▸ hV) (he ▸ hcard)).1

/-- For integers `3 ≤ m ≤ d`, `s ≤ m - 2`, and any finite simplicial complex `𝒜` with at least
`d + 1` vertices, at least `2 ^ d - m + 1` edges, and `d - s - 1` edges of cardinality `d - 1`,
there exists `r ≤ s + 1` with `2 ^ r ≤ m` such that `∑_{F ∈ 𝒜} 1 / (|F| + 1)` is bounded below by
`(2 ^ (d + 1) - 2) / (d + 1) - ((s + 1) / d + (m - 2 - s) / (d + 1 - r) - 1 / 2)`. -/
theorem exists_sum_inv_card_add_one_ge_of_card_vertices_gt {α : Type*} [DecidableEq α]
    {d m s : ℕ} (hm : 3 ≤ m) (hmd : m ≤ d) (hs : s ≤ m - 2) (𝒜 : FinSimplicialComplex α)
    (hV : d + 1 ≤ #𝒜.vertices) (hcard : 2 ^ d - m + 1 ≤ #𝒜.edges)
    (hlayer : #(𝒜.edges.filter (#· = d - 1)) = d - s - 1) :
    ∃ r : ℕ, r ≤ s + 1 ∧ 2 ^ r ≤ m ∧ ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) -
      (((s : ℝ) + 1) / (d : ℝ) + ((m : ℝ) - 2 - (s : ℝ)) / ((d : ℝ) + 1 - (r : ℝ)) - 1 / 2) ≤
        ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
  obtain ⟨𝒜', he, hv, hl, hsum⟩ := exists_nat_complex_eq 𝒜
  exact hsum ▸ (unified_nat hm hmd (#𝒜'.edges + #𝒜'.vertices) 𝒜' rfl (hv ▸ hV) (he ▸ hcard)).2
    s hs ((hl (d - 1)).trans hlayer)

private lemma two_mul_le_two_pow_pred_add_one {d : ℕ} (hd : 4 ≤ d) : 2 * d ≤ 2 ^ (d - 1) + 1 := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih ⊢
    have : 2 ^ (j + 1) = 2 * 2 ^ j := by simp [Nat.pow_succ']
    omega

/-- For any integer `d ≥ 4` and any finite simplicial complex `𝒜` with at least `2 ^ d - 2 * d + 2`
edges, `(2 ^ (d + 1) - 1) / (d + 1) - (2 * d - 2) / 3 ≤ ∑_{F ∈ 𝒜} 1 / (|F| + 1)`. -/
theorem sum_inv_card_add_one_ge_simple {α : Type*} {d : ℕ} (hd : 4 ≤ d)
    (𝒜 : FinSimplicialComplex α) (hcard : 2 ^ d - 2 * d + 2 ≤ #𝒜.edges) :
    ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) - (2 * (d : ℝ) - 2) / 3 ≤
      ∑ F ∈ 𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1) := by
  have hkat := weighted_katona_sum (M := Set.univ) (ℱ := 𝒜.edges) (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ hy hxy _ ↦ 𝒜.down_closed hy hxy) (w := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1))
    (fun k k' _ _ hle ↦ one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hle 1))
  rw [← colexInitSeg_def] at hkat; set ℓ := 2 ^ d - 2 * d + 2; set ℛ := colexInitSeg ℓ
  have hmono_sum : ∑ F ∈ ℛ, (1 : ℝ) / ((#F : ℝ) + 1) ≤
      ∑ F ∈ colexInitSeg #𝒜.edges, (1 : ℝ) / ((#F : ℝ) + 1) :=
    sum_le_sum_of_subset_of_nonneg (colexInitSeg_mono hcard) (fun F _ _ ↦ inv_card_add_one_nonneg F)
  have h2d_eq : 2 ^ d = 2 * 2 ^ (d - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); simp [Nat.pow_succ']
  have h2mul := two_mul_le_two_pow_pred_add_one hd
  have hℛ_sub : ℛ ⊆ (range d).powerset := colexInitSeg_two_pow d ▸ colexInitSeg_mono (by omega)
  have hℛ_init : IsColexInitSegOn Set.univ ℛ := isColexInitSegOn_colexInitSeg ℓ
  have hℛ_down : ∀ ⦃A B : Finset ℕ⦄, A ∈ ℛ → B ⊆ A → B ∈ ℛ := fun A B hA hBA ↦
    if hEq : B = A then hEq ▸ hA else hℛ_init.2 hA (Set.mem_univ _)
      (lt_of_le_of_ne (toColex_le_toColex_of_subset hBA) (mt toColex_inj.mp hEq))
  have htop_mem_ℛ : ({d - 1} : Finset ℕ) ∈ ℛ := by
    by_contra hnot
    have hsub : ℛ ⊆ (range (d - 1)).powerset := fun A hA ↦
      mem_powerset.mpr fun x hx ↦ mem_range.mpr (by
        have hxd := mem_range.mp (mem_powerset.mp (hℛ_sub hA) hx)
        have hne : x ≠ d - 1 := fun hEq ↦ hnot (hℛ_down hA (singleton_subset_iff.mpr (hEq ▸ hx)))
        omega)
    have hc := card_le_card hsub; rw [card_colexInitSeg, card_powerset, card_range] at hc; omega
  have hsum_comp : ∑ F ∈ (range d).powerset \ ℛ, (1 : ℝ) / ((#F : ℝ) + 1) ≤
      (2 * (d : ℝ) - 2) / 3 := by
    refine (sum_le_card_nsmul _ _ ((1 : ℝ) / 3) fun F hF ↦ ?_).trans ?_
    · rw [mem_sdiff, mem_powerset] at hF; have h2 : 2 ≤ #F := by
        by_contra hlt2; rcases (by omega : #F = 0 ∨ #F = 1) with h0 | h1
        · exact hF.2 (card_eq_zero.mp h0 ▸ hℛ_down htop_mem_ℛ (Finset.empty_subset _))
        · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
          have hi : i < d := mem_range.mp (hF.1 (mem_singleton_self i))
          rcases lt_or_eq_of_le (by omega : i ≤ d - 1) with hlt | rfl
          · exact hF.2 (hℛ_init.2 htop_mem_ℛ (Set.mem_univ _) (singleton_lt_singleton.mpr hlt))
          · exact hF.2 htop_mem_ℛ
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [show (2 : ℝ) ≤ #F by exact_mod_cast h2])
    · rw [card_sdiff_of_subset hℛ_sub, card_powerset, card_range, card_colexInitSeg,
        show 2 ^ d - ℓ = 2 * d - 2 by omega, nsmul_eq_mul, mul_one_div,
        Nat.cast_sub (by omega : 2 ≤ 2 * d)]; push_cast; linarith
  have hsplit := sum_sdiff hℛ_sub (f := fun F ↦ (1 : ℝ) / ((#F : ℝ) + 1))
  rw [sum_powerset_inv_card_add_one (range d), card_range] at hsplit; linarith

end Papers.arxiv_2501_01294
