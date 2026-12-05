module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_01294.NewRegimesQuadruples
public import Papers.arxiv_2501_01294.UpperBounds

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex Weights, Quadruple Averaging, and `α(11) = 53 / 10`

Formalization of Section 6, Part 2 and Theorem 1.2 of
Reiher and Schülke (*Minimum degree in simplicial complexes*, `arXiv:2501.01294v1`): vertex
quadruple counts `λ(x)`, local weight bounds, quadruple-normalized weight averaging, the
multi-weight mountain bound for `d_⋆(x) ≥ 11`, and `α(11) = 53 / 10`.

## Main declarations

- `Papers.arxiv_2501_01294.quadrupleCount`, `Papers.arxiv_2501_01294.quadrupleCount_def`
- `Papers.arxiv_2501_01294.beyondVertexWeight_ge_of_quadrupleCount_eq_zero`,
  `Papers.arxiv_2501_01294.eq_and_neighborhood_of_quadrupleCount_eq_one`,
  `Papers.arxiv_2501_01294.beyondVertexWeight_ge_of_two_le_quadrupleCount`
- `Papers.arxiv_2501_01294.sum_beyondVertexWeight_div_quadrupleCount_ge`
- `Papers.arxiv_2501_01294.beyond_mountain_bound`,
  `Papers.arxiv_2501_01294.isBeyondValid_beyondComplex_four`,
  `Papers.arxiv_2501_01294.alpha_eleven_eq`

## Source correspondence & errata

- `main.tex`: line 2493 (`quadrupleCount`), Claim 6.3 (lines
  2496–2575), Claim 6.4 (lines 2578–2636), Theorem 6.1 (lines 2333–2353, 2638–2643), and
  Theorem 1.2 (lines 569–571, 2355–2365). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2501_01294

open Finset

/-- The number `λ(x)` of quadruples (`4`-element edges) in a mountain `𝔅₁` containing `x`. -/
def quadrupleCount {α : Type*} [DecidableEq α] (𝔅₁ : Mountain α) (x : α) : ℕ :=
  #((𝔅₁.edges.filter (fun Q ↦ #Q = 4)).filter (x ∈ ·))

/-- Definitional unfolding of `quadrupleCount`. -/
theorem quadrupleCount_def {α : Type*} [DecidableEq α] (𝔅₁ : Mountain α) (x : α) :
    quadrupleCount 𝔅₁ x = #((𝔅₁.edges.filter (fun Q ↦ #Q = 4)).filter (x ∈ ·)) := by rfl

section SmallWeightAndAveraging

variable {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t]
variable {V : Finset α} {𝔅 : Fin t → Mountain α} {f g h : α → ℕ}

private def layerDeg (k : ℕ) (M : Mountain α) (x : α) : ℕ :=
  #((M.edges.filter (fun F ↦ #F = k)).filter (x ∈ ·))

private lemma card_powersetCard_filter_mem {S : Finset α} {x : α} (hx : x ∈ S) {k : ℕ}
    (hk : 1 ≤ k) : #((S.powersetCard k).filter (x ∈ ·)) = (#S - 1).choose (k - 1) := by
  simpa only [singleton_subset_iff, card_singleton] using
    card_filter_powersetCard_subset {x} S k (singleton_subset_iff.mpr hx) (by simpa)

private lemma weight_nonneg (𝔅 : Mountain α) (x : α) : (0 : ℝ) ≤ 𝔅.weight x :=
  Mountain.weight_def 𝔅 x ▸ sum_nonneg fun _ _ ↦ by positivity

private lemma mountain_layer_four_decomp (M : Mountain α) (h4 : ∀ ⦃F⦄, F ∈ M.edges → #F ≤ 4)
    (x : α) : M.degree x = layerDeg 2 M x + layerDeg 3 M x + layerDeg 4 M x ∧
      M.weight x = (layerDeg 2 M x : ℝ) / 2 + (layerDeg 3 M x : ℝ) / 3 +
        (layerDeg 4 M x : ℝ) / 4 := by
  set E := M.edges.filter (x ∈ ·)
  have hmaps : ∀ F ∈ E, #F ∈ range 5 := fun _ hF ↦
    mem_range.mpr (by have := h4 (mem_filter.mp hF).1; omega)
  have hlow : ∀ k < 2, layerDeg k M x = 0 := fun k _ ↦ card_eq_zero.mpr <|
    filter_eq_empty_iff.mpr fun _ hF _ ↦ by
      have := M.two_le_card (mem_filter.mp hF).1; have := (mem_filter.mp hF).2; omega
  have hfilt (k) : #(E.filter (#· = k)) = layerDeg k M x := by rw [layerDeg, filter_comm]
  have hls (k) : ∑ F ∈ E.filter (#· = k), (1 : ℝ) / (#F : ℝ) = (layerDeg k M x : ℝ) / k := by
    rw [sum_congr rfl fun _ hF ↦ by rw [(mem_filter.mp hF).2], sum_const, hfilt, nsmul_eq_mul,
      mul_one_div]
  have hc := (card_eq_sum_card_fiberwise hmaps).symm
  have hs := (sum_fiberwise_of_maps_to hmaps (fun F ↦ (1 : ℝ) / (#F : ℝ))).symm
  simp only [sum_range_succ, sum_range_zero, hfilt, hls, hlow 0 (by decide),
    hlow 1 (by decide)] at hc hs; dsimp only [E] at hc hs
  exact ⟨by rw [Mountain.degree_def]; omega, by rw [Mountain.weight_def, hs]; norm_num⟩

private lemma pairNbrs_spec {V : Finset α} {M : Mountain α} (hV : ∀ ⦃F⦄, F ∈ M.edges → F ⊆ V)
    (x : α) :
    let N := (V.erase x).filter (fun y ↦ {x, y} ∈ M.edges)
    #N = layerDeg 2 M x ∧ (∀ F ∈ M.edges, x ∈ F → F.erase x ⊆ N) ∧
      ((M.edges.filter (#· = 3)).filter (x ∈ ·)).image (·.erase x) ⊆ N.powersetCard 2 ∧
      Set.InjOn (fun F : Finset α ↦ F.erase x) ↑((M.edges.filter (#· = 3)).filter (x ∈ ·)) ∧
      layerDeg 3 M x ≤ (layerDeg 2 M x).choose 2 := by
  set N := (V.erase x).filter (fun y ↦ {x, y} ∈ M.edges)
  have her_sub : ∀ F ∈ M.edges, x ∈ F → F.erase x ⊆ N := fun F hF hxF y hy ↦
    let ⟨hyx, hyF⟩ := mem_erase.mp hy; mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hV hF hyF⟩,
      M.down_closed hF (by simp [insert_subset_iff, hxF, hyF]) (by rw [card_pair hyx.symm])⟩
  have hinj (k) : Set.InjOn (fun F : Finset α ↦ F.erase x)
      ↑((M.edges.filter (#· = k)).filter (x ∈ ·)) := fun _ h₁ _ h₂ hEq ↦ by
    rw [← insert_erase (mem_filter.mp h₁).2, dsimp% hEq, insert_erase (mem_filter.mp h₂).2]
  have himg_sub (k) (_ : 1 ≤ k) : ((M.edges.filter (#· = k)).filter (x ∈ ·)).image (·.erase x) ⊆
      N.powersetCard (k - 1) := fun _ hS ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hS; obtain ⟨hFk, hxF⟩ := mem_filter.mp hF
    exact mem_powersetCard.mpr ⟨her_sub F (mem_filter.mp hFk).1 hxF,
      by have := card_erase_add_one hxF; have := (mem_filter.mp hFk).2; omega⟩
  have himg2 : ((M.edges.filter (#· = 2)).filter (x ∈ ·)).image (·.erase x) = N.powersetCard 1 :=
    subset_antisymm (himg_sub 2 (by decide)) fun A hA ↦ by
      obtain ⟨hAN, hA1⟩ := mem_powersetCard.mp hA; obtain ⟨y, rfl⟩ := card_eq_one.mp hA1
      obtain ⟨hyV, hxyM⟩ := mem_filter.mp (hAN (mem_singleton_self y))
      have hyx := (mem_erase.mp hyV).1
      exact mem_image.mpr ⟨{x, y}, mem_filter.mpr ⟨mem_filter.mpr ⟨hxyM, card_pair hyx.symm⟩,
        mem_insert_self x {y}⟩, erase_insert (by simp [hyx.symm])⟩
  have hc_nbrs : #N = layerDeg 2 M x := by
    have hc2 := congrArg card himg2
    rw [card_image_of_injOn (hinj 2), card_powersetCard, Nat.choose_one_right] at hc2
    exact hc2.symm
  have hc3 := (card_image_of_injOn (hinj 3)).symm.trans_le (card_le_card (himg_sub 3 (by decide)))
  rw [card_powersetCard, hc_nbrs] at hc3
  exact ⟨hc_nbrs, her_sub, himg_sub 3 (by decide), hinj 3, hc3⟩

private lemma three_le_layerDeg_of_quadruple_pos {M : Mountain α} {x : α}
    (hpos : 1 ≤ layerDeg 4 M x) : 3 ≤ layerDeg 2 M x ∧ 3 ≤ layerDeg 3 M x := by
  obtain ⟨Q, hQ⟩ := card_pos.mp (by omega : 0 < layerDeg 4 M x)
  obtain ⟨hQ4_f, hxQ⟩ := mem_filter.mp hQ; obtain ⟨hQM, hQ4⟩ := mem_filter.mp hQ4_f
  have hle (k) (hk : 2 ≤ k) : (3).choose (k - 1) ≤ layerDeg k M x := by
    have hc := card_le_card (show (Q.powersetCard k).filter (x ∈ ·) ⊆
        (M.edges.filter (#· = k)).filter (x ∈ ·) from fun _ hF ↦
      let ⟨hQk, hxF⟩ := mem_filter.mp hF; let ⟨hFQ, hcF⟩ := mem_powersetCard.mp hQk
      mem_filter.mpr ⟨mem_filter.mpr ⟨M.down_closed hQM hFQ (hcF ▸ hk), hcF⟩, hxF⟩)
    rwa [card_powersetCard_filter_mem hxQ (by omega), hQ4] at hc
  exact ⟨hle 2 (by decide), hle 3 (by decide)⟩

private lemma insert_quadruple_pairs_triples_sum {K Q : Finset α} (hQ4 : #Q = 4) {x : α}
    (hxK : x ∈ K) :
    let E := insert Q (((K.powersetCard 2).filter (x ∈ ·)) ∪ ((K.powersetCard 3).filter (x ∈ ·)))
    #E = 1 + (#K - 1) + (#K - 1).choose 2 ∧ ∑ F ∈ E, (1 : ℝ) / (#F : ℝ) =
      (1 : ℝ) / 4 + ((#K - 1 : ℕ) : ℝ) / 2 + (((#K - 1).choose 2 : ℕ) : ℝ) / 3 := by
  set P₂ := (K.powersetCard 2).filter (x ∈ ·); set P₃ := (K.powersetCard 3).filter (x ∈ ·)
  have hQ_not : Q ∉ P₂ ∪ P₃ := by simp [P₂, P₃, hQ4]
  have hd23 : Disjoint P₂ P₃ := disjoint_left.mpr fun _ h2 h3 ↦ by
    have := (mem_powersetCard.mp (mem_filter.mp h2).1).2
    have := (mem_powersetCard.mp (mem_filter.mp h3).1).2; omega
  have hsk (k : ℕ) (hk : 1 ≤ k) : ∑ F ∈ (K.powersetCard k).filter (x ∈ ·), (1 : ℝ) / (#F : ℝ) =
      (((#K - 1).choose (k - 1) : ℕ) : ℝ) / k := by
    rw [sum_congr rfl fun _ hF ↦ by rw [(mem_powersetCard.mp (mem_filter.mp hF).1).2], sum_const,
      card_powersetCard_filter_mem hxK hk, nsmul_eq_mul, mul_one_div]
  have hc2 : #P₂ = #K - 1 := by
    dsimp only [P₂]; rw [card_powersetCard_filter_mem hxK (by decide), Nat.choose_one_right]
  have hc3 : #P₃ = (#K - 1).choose 2 := card_powersetCard_filter_mem hxK (by decide)
  refine ⟨by rw [card_insert_of_notMem hQ_not, card_union_of_disjoint hd23, hc2, hc3]; omega, ?_⟩
  rw [sum_insert hQ_not, sum_union hd23, hQ4, hsk 2 (by decide), hsk 3 (by decide),
    Nat.choose_one_right]; norm_num; ring

private lemma small_lambda_cases {x : α} (hvalid : IsBeyondValid V 𝔅 f g h)
    (hcard4 : ∀ ⦃F : Finset α⦄, F ∈ (𝔅 0).edges → #F ≤ 4) (hx : x ∈ V)
    (hlam : quadrupleCount (𝔅 0) x ≤ 1) :
    (quadrupleCount (𝔅 0) x = 0 → (53 : ℝ) / 10 ≤ beyondVertexWeight 𝔅 f g h x) ∧
    (quadrupleCount (𝔅 0) x = 1 → beyondVertexWeight 𝔅 f g h x < (53 : ℝ) / 10 + 1 / 12 →
      f x = 0 ∧ g x = 0 ∧ h x = 0 ∧ (∀ τ : Fin t, τ ≠ 0 → (𝔅 τ).degree x = 0) ∧
        layerDeg 2 (𝔅 0) x = 4 ∧ layerDeg 3 (𝔅 0) x = 6 ∧ (𝔅 0).degree x = 11 ∧
        beyondVertexWeight 𝔅 f g h x = (53 : ℝ) / 10 - 1 / 20) := by
  have hV_sub (τ : Fin t) : ∀ ⦃F⦄, F ∈ (𝔅 τ).edges → F ⊆ V := fun _ hF ↦ hvalid.subset_of_mem τ hF
  have hcard4_all (τ : Fin t) : ∀ ⦃F⦄, F ∈ (𝔅 τ).edges → #F ≤ 4 := fun _ hF ↦
    if hτ : τ = 0 then hcard4 (hτ ▸ hF) else (hvalid.card_le_three hτ hF).trans (by decide)
  have hd4_zero (τ : Fin t) (hτ : τ ≠ 0) : layerDeg 4 (𝔅 τ) x = 0 := card_eq_zero.mpr <|
    filter_eq_empty_iff.mpr fun _ hF _ ↦ by
      obtain ⟨hF0, _⟩ := mem_filter.mp hF; have := hvalid.card_le_three hτ hF0; omega
  set c : Fin t → ℕ := fun τ ↦ layerDeg 2 (𝔅 τ) x
  set μ := f x + ∑ τ : Fin t, c τ; set a₂ := ∑ τ : Fin t, layerDeg 3 (𝔅 τ) x
  set lam := quadrupleCount (𝔅 0) x
  have hsum_d4 : ∑ τ : Fin t, layerDeg 4 (𝔅 τ) x = lam := by
    rw [← add_sum_erase _ _ (mem_univ 0),
      sum_eq_zero fun τ hτ ↦ hd4_zero τ (mem_erase.mp hτ).1, add_zero]; rfl
  have hdeg_tot : ∑ τ : Fin t, (𝔅 τ).degree x = (∑ τ : Fin t, c τ) + a₂ + lam := by
    rw [sum_congr rfl fun τ _ ↦ (mountain_layer_four_decomp (𝔅 τ) (hcard4_all τ) x).1,
      sum_add_distrib, sum_add_distrib, hsum_d4]
  have hw_tot : beyondVertexWeight 𝔅 f g h x = 1 + (μ : ℝ) / 2 + (a₂ : ℝ) / 3 + (lam : ℝ) / 4 +
      51 * (g x : ℝ) / 20 + 19 * (h x : ℝ) / 5 := by
    rw [beyondVertexWeight_def,
      sum_congr rfl fun τ _ ↦ (mountain_layer_four_decomp (𝔅 τ) (hcard4_all τ) x).2,
      sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div, ← Nat.cast_sum,
      ← Nat.cast_sum, ← Nat.cast_sum, hsum_d4]; dsimp only [μ, a₂, c]; push_cast; ring
  have h11 := hvalid.eleven_le_starDeg hx; rw [beyondStarDeg_def, hdeg_tot] at h11
  have ha2_le_sum : a₂ ≤ ∑ τ : Fin t, (c τ).choose 2 :=
    sum_le_sum fun τ _ ↦ (pairNbrs_spec (hV_sub τ) x).2.2.2.2
  have hc_le_μ (τ : Fin t) : c τ ≤ μ :=
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ τ)).trans (Nat.le_add_left _ _)
  have h2a2_le (m : ℕ) (hm : m ≤ 3) (hbd : ∀ τ, c τ ≤ m + 1) : 2 * a₂ ≤ m * ∑ τ, c τ := by
    have hch (n : ℕ) (hn : n ≤ m + 1) : 2 * n.choose 2 ≤ m * n := by
      have : n ≤ 4 := by omega
      revert hn; rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with
          rfl | rfl | rfl | rfl | rfl <;> decide
    exact (Nat.mul_le_mul_left 2 ha2_le_sum).trans <| (mul_sum _ _ _).le.trans <|
      (sum_le_sum fun τ _ ↦ hch _ (hbd τ)).trans (mul_sum _ _ _).ge
  have hlam_pos_imp (hpos : 1 ≤ lam) : 3 ≤ c 0 ∧ 3 ≤ a₂ :=
    let ⟨h2, h3⟩ := three_le_layerDeg_of_quadruple_pos hpos
    ⟨h2, h3.trans (single_le_sum (f := fun τ ↦ layerDeg 3 (𝔅 τ) x)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ 0))⟩
  have hlam0_of : μ < 3 → lam = 0 := fun _ ↦ by
    by_contra hl; have := (hlam_pos_imp (by omega)).1; have := hc_le_μ 0; omega
  by_cases hbig : (53 : ℝ) / 10 + (lam : ℝ) / 12 ≤ beyondVertexWeight 𝔅 f g h x
  · exact ⟨fun h0 ↦ by linarith [show (lam : ℝ) = 0 by exact_mod_cast h0],
      fun h1 _ ↦ by linarith [show (lam : ℝ) = 1 by exact_mod_cast h1]⟩
  have hμ_nn : (0 : ℝ) ≤ μ := Nat.cast_nonneg _; have ha2_nn : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg _
  have hlam_nn : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have hlam_le1 : (lam : ℝ) ≤ 1 := by exact_mod_cast hlam
  have hgh_lt : g x + h x < 2 := by
    by_contra h2; apply hbig; rw [hw_tot]; linarith [Nat.cast_nonneg (α := ℝ) (g x),
      Nat.cast_nonneg (α := ℝ) (h x), show (2 : ℝ) ≤ g x + h x by exact_mod_cast Nat.not_lt.mp h2]
  have hh0 : h x = 0 := by
    by_contra hh; have hh1 : h x = 1 := by omega
    have hμ1 : 1 ≤ μ := by
      by_contra h0; have := hlam0_of (by omega)
      have := h2a2_le 0 (by decide) (fun τ ↦ by have := hc_le_μ τ; omega); omega
    apply hbig; rw [hw_tot, show g x = 0 by omega, hh1]; push_cast
    linarith [show (1 : ℝ) ≤ μ by exact_mod_cast hμ1]
  have hg0 : g x = 0 := by
    by_contra hg; have hg1 : g x = 1 := by omega
    have hμ3 : 3 ≤ μ := by
      by_contra hlt3; have := hlam0_of (by omega)
      have := h2a2_le 1 (by decide) (fun τ ↦ by have := hc_le_μ τ; omega); omega
    apply hbig; rw [hw_tot, hg1, hh0]; push_cast; by_cases hμ4 : 4 ≤ μ
    · linarith [show (4 : ℝ) ≤ μ by exact_mod_cast hμ4]
    · have ha2_1 : 1 ≤ a₂ := by
        by_cases hl0 : lam = 0 <;> [omega; (have := (hlam_pos_imp (by omega)).2; omega)]
      linarith [show (μ : ℝ) = 3 by exact_mod_cast (by omega : μ = 3),
        show (1 : ℝ) ≤ a₂ by exact_mod_cast ha2_1]
  have hμ_le4 : μ ≤ 4 := by
    by_contra hgt4; apply hbig; rw [hw_tot, hg0, hh0]; push_cast
    linarith [show (5 : ℝ) ≤ μ by exact_mod_cast (by omega : 5 ≤ μ),
      show (11 : ℝ) ≤ (μ : ℝ) + a₂ + lam by exact_mod_cast (by omega : 11 ≤ μ + a₂ + lam)]
  have _ := h2a2_le 3 (by decide) fun τ ↦ (hc_le_μ τ).trans hμ_le4
  refine ⟨fun h0 ↦ by omega, fun h1 _ ↦ ?_⟩
  have _ := (hlam_pos_imp (by omega)).1; have _ := (add_sum_erase _ c (mem_univ 0)).symm
  have hch0 (τ : Fin t) (hτ : τ ≠ 0) : (c τ).choose 2 = 0 := by
    have := single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨hτ, mem_univ τ⟩)
    rcases (by omega : c τ = 0 ∨ c τ = 1) with hc | hc <;> simp [hc]
  rw [← add_sum_erase _ _ (mem_univ 0),
    sum_eq_zero fun τ hτ ↦ hch0 τ (mem_erase.mp hτ).1, add_zero] at ha2_le_sum
  have hc0_4 : c 0 = 4 := by
    rcases (by omega : c 0 = 3 ∨ c 0 = 4) with hc | hc <;> [rw [hc] at ha2_le_sum; exact hc]
    norm_num at ha2_le_sum; omega
  have hc0_of (τ : Fin t) (hτ : τ ≠ 0) : layerDeg 2 (𝔅 τ) x = 0 := by
    have := single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨hτ, mem_univ τ⟩)
    change c τ = 0; omega
  have hd_other (τ : Fin t) (hτ : τ ≠ 0) : (𝔅 τ).degree x = 0 := by
    have hle := (pairNbrs_spec (hV_sub τ) x).2.2.2.2; rw [hc0_of τ hτ] at hle
    rw [(mountain_layer_four_decomp (𝔅 τ) (hcard4_all τ) x).1, hc0_of τ hτ,
      Nat.eq_zero_of_le_zero hle, hd4_zero τ hτ]
  rw [← add_sum_erase _ _ (mem_univ 0),
    sum_eq_zero fun τ hτ ↦ hd_other τ (mem_erase.mp hτ).1, add_zero] at hdeg_tot
  have _ : layerDeg 2 (𝔅 0) x = 4 := hc0_4
  have _ := (mountain_layer_four_decomp (𝔅 0) (hcard4_all 0) x).1
  have _ : layerDeg 4 (𝔅 0) x = 1 := h1
  exact ⟨by omega, hg0, hh0, hd_other, hc0_4, by omega, by omega,
    by rw [hw_tot, show μ = 4 by omega, show a₂ = 6 by omega, h1, hg0, hh0]; norm_num⟩

/-- In a valid configuration `(V, 𝔅, f, g, h)` whose primary mountain `𝔅 0` has all edges of
cardinality at most `4`, every vertex `x ∈ V` lying in no quadruple of `𝔅 0` satisfies
`53 / 10 ≤ beyondVertexWeight 𝔅 f g h x`. -/
theorem beyondVertexWeight_ge_of_quadrupleCount_eq_zero {x : α} (hvalid : IsBeyondValid V 𝔅 f g h)
    (hcard4 : ∀ ⦃F : Finset α⦄, F ∈ (𝔅 0).edges → #F ≤ 4) (hx : x ∈ V)
    (h0 : quadrupleCount (𝔅 0) x = 0) : (53 : ℝ) / 10 ≤ beyondVertexWeight 𝔅 f g h x :=
  (small_lambda_cases hvalid hcard4 hx (by omega)).1 h0

private def fiveClumpEdges (Q : Finset α) (y : α) : Finset (Finset α) :=
  insert Q ((insert y Q).powersetCard 2 ∪ (insert y Q).powersetCard 3)

private lemma subset_insert_of_mem_fiveClumpEdges {Q F : Finset α} {y : α}
    (hF : F ∈ fiveClumpEdges Q y) : F ⊆ insert y Q :=
  (mem_insert.mp hF).elim (fun hEq ↦ hEq.le.trans (subset_insert y Q)) fun h23 ↦
    (mem_union.mp h23).elim (fun h2 ↦ (mem_powersetCard.mp h2).1)
      (fun h3 ↦ (mem_powersetCard.mp h3).1)

private lemma fiveClumpEdges_spec {Q : Finset α} (hQ4 : #Q = 4) {y : α} (hyQ : y ∉ Q) :
    #(fiveClumpEdges Q y) = 21 ∧ #((fiveClumpEdges Q y).filter (y ∈ ·)) = 10 ∧
    (∀ z : α, z ∉ insert y Q → #((fiveClumpEdges Q y).filter (z ∈ ·)) = 0) ∧
    (∀ x ∈ Q, #((fiveClumpEdges Q y).filter (x ∈ ·)) = 11 ∧
      ∑ F ∈ (fiveClumpEdges Q y).filter (x ∈ ·), (1 : ℝ) / (#F : ℝ) = (17 : ℝ) / 4) := by
  set K := insert y Q; have hK5 : #K = 5 := by rw [card_insert_of_notMem hyQ, hQ4]
  have hQ_not : Q ∉ K.powersetCard 2 ∪ K.powersetCard 3 := by
    simp only [mem_union, mem_powersetCard]; omega
  have hd23 : Disjoint (K.powersetCard 2) (K.powersetCard 3) := disjoint_left.mpr fun _ h2 h3 ↦ by
    have := (mem_powersetCard.mp h2).2; have := (mem_powersetCard.mp h3).2; omega
  refine ⟨by rw [fiveClumpEdges, card_insert_of_notMem hQ_not, card_union_of_disjoint hd23,
    card_powersetCard, card_powersetCard, hK5]; decide, by
    simp only [fiveClumpEdges, filter_insert, hyQ, ↓reduceIte, filter_union]
    rw [card_union_of_disjoint (hd23.mono (filter_subset _ _) (filter_subset _ _)),
      card_powersetCard_filter_mem (mem_insert_self y Q) (by decide),
      card_powersetCard_filter_mem (mem_insert_self y Q) (by decide), hK5]; decide,
    fun _ hzK ↦ card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun _ hF hzF ↦
      hzK (subset_insert_of_mem_fiveClumpEdges hF hzF), fun x hxQ ↦ by
    obtain ⟨hcx, hsx⟩ := insert_quadruple_pairs_triples_sum hQ4 (mem_insert_of_mem hxQ : x ∈ K)
    simp only [fiveClumpEdges, filter_insert, hxQ, ↓reduceIte, filter_union]
    rw [hcx, hsx, hK5, show Nat.choose (5 - 1) 2 = 6 by decide]; exact ⟨by decide, by norm_num⟩⟩

private lemma quadruple_low_vertex_clump (hvalid : IsBeyondValid V 𝔅 f g h)
    (hcard4 : ∀ ⦃F : Finset α⦄, F ∈ (𝔅 0).edges → #F ≤ 4) {Q : Finset α}
    (hQ : IsQuadruple (𝔅 0) Q) {x : α} (hxQ : x ∈ Q) (h1 : quadrupleCount (𝔅 0) x = 1)
    (hlt : beyondVertexWeight 𝔅 f g h x < (53 : ℝ) / 10 + 1 / 12) :
    beyondVertexWeight 𝔅 f g h x = (53 : ℝ) / 10 - 1 / 20 ∧
      beyondStarDeg 𝔅 f g h x = 11 ∧ (𝔅 0).degree x = 11 ∧
      (f x = 0 ∧ g x = 0 ∧ h x = 0) ∧ (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, x ∉ F) ∧
      ∃ w ∈ V \ Q, (𝔅 0).edges.filter (x ∈ ·) = (fiveClumpEdges Q w).filter (x ∈ ·) := by
  obtain ⟨hQ0, hQ4⟩ := (isQuadruple_def _ _).mp hQ
  obtain ⟨hf0, hg0, hh0, hd_other, hd2_4, hd3_6, hd0_11, hk_eq⟩ :=
    (small_lambda_cases hvalid hcard4 (hvalid.subset_of_mem 0 hQ0 hxQ) (by omega)).2 h1 hlt
  have hstar_11 : beyondStarDeg 𝔅 f g h x = 11 := by
    rw [beyondStarDeg_def, hf0, hg0, hh0, ← add_sum_erase _ _ (mem_univ 0), hd0_11,
      sum_eq_zero fun τ hτ ↦ hd_other τ (mem_erase.mp hτ).1]; rfl
  have hno_other (τ : Fin t) (hτ : τ ≠ 0) (F) (hF : F ∈ (𝔅 τ).edges) (hxF : x ∈ F) : False := by
    have hdz := hd_other τ hτ; rw [Mountain.degree_def, card_eq_zero, filter_eq_empty_iff] at hdz
    exact hdz hF hxF
  obtain ⟨hc_nbrs, her_sub, h3_sub, hinj3, _⟩ :=
    pairNbrs_spec (fun _ hF ↦ hvalid.subset_of_mem 0 hF) x
  set N := (V.erase x).filter (fun y ↦ {x, y} ∈ (𝔅 0).edges)
  have hN_card : #N = 4 := hc_nbrs.trans hd2_4
  have h3_eq : (((𝔅 0).edges.filter (#· = 3)).filter (x ∈ ·)).image (·.erase x) =
      N.powersetCard 2 := eq_of_subset_of_card_le h3_sub (by
    rw [card_powersetCard, hN_card, card_image_of_injOn hinj3]; rw [layerDeg] at hd3_6
    rw [hd3_6]; decide)
  have hQer_sub : Q.erase x ⊆ N := her_sub Q hQ0 hxQ
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hQer_sub, hN_card,
    show #(Q.erase x) = 3 by have := card_erase_add_one hxQ; omega] : #(N \ Q.erase x) = 1)
  obtain ⟨hw_N, hw_not_er⟩ := mem_sdiff.mp (hw_eq ▸ mem_singleton_self w)
  have hw_not_Q : w ∉ Q := fun hwQ ↦
    hw_not_er (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hw_N).1).1, hwQ⟩)
  have hins_eq : insert w Q = insert x N := by
    rw [show N = insert w (Q.erase x) by rw [← sdiff_union_of_subset hQer_sub, hw_eq,
      singleton_union], insert_comm x w, insert_erase hxQ]
  have hx_not_N : x ∉ N := fun hxN ↦ (mem_erase.mp (mem_filter.mp hxN).1).1 rfl
  have hsub_clump : (fiveClumpEdges Q w).filter (x ∈ ·) ⊆ (𝔅 0).edges.filter (x ∈ ·) := by
    intro F hF; obtain ⟨hFc, hxF⟩ := mem_filter.mp hF; refine mem_filter.mpr ⟨?_, hxF⟩
    rcases mem_insert.mp hFc with hFQ | h23; · exact hFQ ▸ hQ0
    have hFer_N : F.erase x ⊆ N := (erase_subset_erase x
      (hins_eq ▸ subset_insert_of_mem_fiveClumpEdges hFc)).trans (by rw [erase_insert hx_not_N])
    rcases mem_union.mp h23 with h2 | h3
    · obtain ⟨z, hz⟩ := card_eq_one.mp (by
        have := card_erase_add_one hxF
        have := (mem_powersetCard.mp h2).2; omega : #(F.erase x) = 1)
      exact (show F = {x, z} by rw [← insert_erase hxF, hz]) ▸
        (mem_filter.mp (hFer_N (hz ▸ mem_singleton_self z))).2
    · obtain ⟨G, hG, hGeq⟩ := mem_image.mp (h3_eq ▸ mem_powersetCard.mpr ⟨hFer_N,
        by have := card_erase_add_one hxF; have := (mem_powersetCard.mp h3).2; omega⟩)
      obtain ⟨hG3, hxG⟩ := mem_filter.mp hG
      exact (show F = G by rw [← insert_erase hxF, ← hGeq, insert_erase hxG]) ▸
        (mem_filter.mp hG3).1
  exact ⟨hk_eq, hstar_11, hd0_11, ⟨hf0, hg0, hh0⟩, hno_other, w,
    mem_sdiff.mpr ⟨(mem_erase.mp (mem_filter.mp hw_N).1).2, hw_not_Q⟩,
    (eq_of_subset_of_card_le hsub_clump (by
      rw [← Mountain.degree_def, hd0_11, ((fiveClumpEdges_spec hQ4 hw_not_Q).2.2.2 x hxQ).1])).symm⟩

/-- In a valid configuration `(V, 𝔅, f, g, h)` whose primary mountain `𝔅 0` has all edges of
cardinality at most `4`, if `x` lies in exactly one quadruple of `𝔅 0` and has vertex weight
strictly below `53 / 10 + 1 / 12`, then `beyondVertexWeight 𝔅 f g h x = 53 / 10 - 1 / 20`,
`beyondStarDeg 𝔅 f g h x = 11`, `(𝔅 0).degree x = 11`, and there exist four distinct vertices
`y 0, y 1, y 2, y 3 ∈ V.erase x` such that `𝔅 0` contains all four pairs `{x, y i}`, all six
triples `{x, y i, y j}` (`i < j`), and the quadruple `{x, y 0, y 1, y 2}`. -/
theorem eq_and_neighborhood_of_quadrupleCount_eq_one {x : α} (hvalid : IsBeyondValid V 𝔅 f g h)
    (hcard4 : ∀ ⦃F : Finset α⦄, F ∈ (𝔅 0).edges → #F ≤ 4) (h1 : quadrupleCount (𝔅 0) x = 1)
    (hlt : beyondVertexWeight 𝔅 f g h x < (53 : ℝ) / 10 + 1 / 12) :
    beyondVertexWeight 𝔅 f g h x = (53 : ℝ) / 10 - 1 / 20 ∧
      beyondStarDeg 𝔅 f g h x = 11 ∧ (𝔅 0).degree x = 11 ∧
      ∃ y : Fin 4 → α, Function.Injective y ∧ (∀ i : Fin 4, y i ∈ V.erase x) ∧
        (∀ i : Fin 4, {x, y i} ∈ (𝔅 0).edges) ∧
        (∀ i j : Fin 4, i < j → {x, y i, y j} ∈ (𝔅 0).edges) ∧
        {x, y 0, y 1, y 2} ∈ (𝔅 0).edges := by
  obtain ⟨Q, hQ_filt⟩ := card_pos.mp ((quadrupleCount_def (𝔅 0) x ▸ h1).symm ▸ Nat.one_pos)
  obtain ⟨hQ_4, hxQ⟩ := mem_filter.mp hQ_filt; obtain ⟨hQ0, hQ_card⟩ := mem_filter.mp hQ_4
  obtain ⟨hk_eq, hstar, hd0, _, _, w, hw_sdiff, hclump⟩ :=
    quadruple_low_vertex_clump hvalid hcard4 ((isQuadruple_def _ _).mpr ⟨hQ0, hQ_card⟩) hxQ h1 hlt
  obtain ⟨hw_V, hw_notQ⟩ := mem_sdiff.mp hw_sdiff
  obtain ⟨y₀, y₁, y₂, hy₀₁, hy₀₂, hy₁₂, hQer_eq⟩ :=
    card_eq_three.mp (by have := card_erase_add_one hxQ; omega : #(Q.erase x) = 3)
  let y : Fin 4 → α := fun i ↦ if i = 0 then y₀ else if i = 1 then y₁ else if i = 2 then y₂ else w
  have her := erase_subset_erase x (subset_insert w Q)
  have hy_K (i : Fin 4) : y i ∈ (insert w Q).erase x := by
    fin_cases i <;> simp only [y, Fin.isValue] <;> [exact her (hQer_eq ▸ mem_insert_self _ _);
      exact her (hQer_eq ▸ mem_insert_of_mem (mem_insert_self _ _));
      exact her (hQer_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)));
      exact mem_erase.mpr ⟨fun hEq : w = x ↦ hw_notQ (hEq ▸ hxQ), mem_insert_self w Q⟩]
  have hy_V (i) : y i ∈ V.erase x :=
    erase_subset_erase x (insert_subset hw_V (hvalid.subset_of_mem 0 hQ0)) (hy_K i)
  have hw_not_er : w ∉ ({y₀, y₁, y₂} : Finset α) := hQer_eq ▸ fun h ↦ hw_notQ (erase_subset x Q h)
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [y, Fin.isValue] at hij ⊢
    all_goals exfalso; simp only [mem_insert, mem_singleton] at hw_not_er; tauto
  have hmem_B {F : Finset α} (hxF : x ∈ F) (hs : F ⊆ insert w Q) (hc : #F = 2 ∨ #F = 3) :
      F ∈ (𝔅 0).edges :=
    (mem_filter.mp (hclump.symm ▸ mem_filter.mpr ⟨mem_insert_of_mem <| hc.elim
      (fun h2 ↦ mem_union_left _ (mem_powersetCard.mpr ⟨hs, h2⟩))
      (fun h3 ↦ mem_union_right _ (mem_powersetCard.mpr ⟨hs, h3⟩)), hxF⟩)).1
  have hy_in (i) : y i ∈ insert w Q := erase_subset x _ (hy_K i)
  have hy_ne (i) : x ≠ y i := (mem_erase.mp (hy_K i)).1.symm
  refine ⟨hk_eq, hstar, hd0, y, hy_inj, hy_V, fun i ↦ hmem_B (mem_insert_self _ _)
    (by simp [insert_subset_iff, hxQ, hy_in i]) (Or.inl (card_pair (hy_ne i))),
    fun i j hij ↦ hmem_B (mem_insert_self _ _) (by simp [insert_subset_iff, hxQ, hy_in i, hy_in j])
      (Or.inr (by rw [card_insert_of_notMem (by simp [hy_ne i, hy_ne j]),
        card_pair fun hEq ↦ hij.ne (hy_inj hEq)])),
    (show {x, y 0, y 1, y 2} = Q by simp [y, Fin.isValue, ← hQer_eq, insert_erase hxQ]) ▸ hQ0⟩

/-- Whenever any two distinct quadruples of `𝔅 0` intersect in at most one vertex, every vertex
`x` lying in `λ(x) ≥ 2` quadruples of `𝔅 0` satisfies
`53 / 10 + (3 / 5) * λ(x) ≤ beyondVertexWeight 𝔅 f g h x`. -/
theorem beyondVertexWeight_ge_of_two_le_quadrupleCount (f g h : α → ℕ) {x : α}
    (hinter : ∀ ⦃Q₁ Q₂ : Finset α⦄,
      IsQuadruple (𝔅 0) Q₁ → IsQuadruple (𝔅 0) Q₂ → Q₁ ≠ Q₂ → #(Q₁ ∩ Q₂) ≤ 1)
    (h2 : 2 ≤ quadrupleCount (𝔅 0) x) :
    (53 : ℝ) / 10 + (3 : ℝ) / 5 * (quadrupleCount (𝔅 0) x : ℝ) ≤ beyondVertexWeight 𝔅 f g h x := by
  set 𝒬x := ((𝔅 0).edges.filter (fun Q ↦ #Q = 4)).filter (x ∈ ·)
  let subQ (Q : Finset α) :=
    insert Q ((Q.powersetCard 2).filter (x ∈ ·) ∪ (Q.powersetCard 3).filter (x ∈ ·))
  have h2_of_mem {Q A : Finset α} (hQ4 : #Q = 4) (hxQ : x ∈ Q) (hA : A ∈ subQ Q) :
      A ⊆ Q ∧ x ∈ A ∧ 2 ≤ #A := (mem_insert.mp hA).elim
    (fun hEq ↦ ⟨hEq.le, hEq ▸ hxQ, by rw [hEq, hQ4]; decide⟩) fun h23 ↦ (mem_union.mp h23).elim
      (fun h2 ↦ ⟨(mem_powersetCard.mp (mem_filter.mp h2).1).1, (mem_filter.mp h2).2,
        (mem_powersetCard.mp (mem_filter.mp h2).1).2.ge⟩)
      (fun h3 ↦ ⟨(mem_powersetCard.mp (mem_filter.mp h3).1).1, (mem_filter.mp h3).2,
        by have := (mem_powersetCard.mp (mem_filter.mp h3).1).2; omega⟩)
  have hpdisj : (𝒬x : Set (Finset α)).PairwiseDisjoint subQ := fun _ h₁ _ h₂ hne ↦ by
    rw [mem_coe, mem_filter, mem_filter] at h₁ h₂; refine disjoint_left.mpr fun _ hA₁ hA₂ ↦ ?_
    obtain ⟨hAQ₁, _, hA2⟩ := h2_of_mem h₁.1.2 h₁.2 hA₁
    have := (card_le_card (subset_inter hAQ₁ (h2_of_mem h₂.1.2 h₂.2 hA₂).1)).trans
      (hinter ((isQuadruple_def _ _).mpr h₁.1) ((isQuadruple_def _ _).mpr h₂.1) hne); omega
  have hsub_all : 𝒬x.biUnion subQ ⊆ (𝔅 0).edges.filter (x ∈ ·) := fun _ hA ↦ by
    obtain ⟨Q, hQ, hAQ⟩ := mem_biUnion.mp hA
    obtain ⟨hQ04, hxQ⟩ := mem_filter.mp hQ; obtain ⟨hQ0, hQ4⟩ := mem_filter.mp hQ04
    obtain ⟨hsub, hxA, hA2⟩ := h2_of_mem hQ4 hxQ hAQ
    exact mem_filter.mpr ⟨(𝔅 0).down_closed hQ0 hsub hA2, hxA⟩
  have hw0_ge : (11 : ℝ) / 4 * (quadrupleCount (𝔅 0) x : ℝ) ≤ (𝔅 0).weight x := by
    rw [Mountain.weight_def]; have hle := sum_le_sum_of_subset_of_nonneg hsub_all
      (f := fun A ↦ (1 : ℝ) / (#A : ℝ)) (fun _ _ _ ↦ by positivity)
    rw [sum_biUnion hpdisj, sum_congr rfl (g := fun _ ↦ (11 : ℝ) / 4) fun Q hQ ↦ by
      obtain ⟨hQ04, hxQ⟩ := mem_filter.mp hQ; have hQ4 := (mem_filter.mp hQ04).2
      dsimp only [subQ]; rw [(insert_quadruple_pairs_triples_sum hQ4 hxQ).2, hQ4,
        show Nat.choose (4 - 1) 2 = 3 by decide]; norm_num,
      sum_const, nsmul_eq_mul, mul_comm, ← quadrupleCount_def] at hle; exact hle
  rw [beyondVertexWeight_def]
  linarith [single_le_sum (fun τ _ ↦ weight_nonneg (𝔅 τ) x) (mem_univ 0),
    show (2 : ℝ) ≤ quadrupleCount (𝔅 0) x by exact_mod_cast h2,
    Nat.cast_nonneg (α := ℝ) (f x), Nat.cast_nonneg (α := ℝ) (g x), Nat.cast_nonneg (α := ℝ) (h x)]

omit [DecidableEq α] in
private lemma sum_map_ite_nat (φ : Mountain α → ℕ) (𝔅 : Fin t → Mountain α) (B : Mountain α) :
    (∑ τ : Fin t, φ (if τ = 0 then B else 𝔅 τ)) + φ (𝔅 0) = φ B + ∑ τ : Fin t, φ (𝔅 τ) := by
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin t)), ← add_sum_erase _ (fun τ ↦ φ (𝔅 τ)) (mem_univ 0),
    sum_congr rfl (g := fun τ ↦ φ (𝔅 τ)) fun _ hτ ↦ by simp [(mem_erase.mp hτ).1]]
  simp only [↓reduceIte]; omega

private lemma contra_of_fiveClump (hvalid : IsBeyondValid V 𝔅 f g h)
    (hmin : IsBeyondMinimal V 𝔅 f g h) (hcontra : beyondObjective V 𝔅 f g h < (53 : ℝ) / 10 * #V)
    {Q : Finset α} (hQ : IsQuadruple (𝔅 0) Q) {y : α} (hy_sdiff : y ∈ V \ Q)
    (hclump_sub : fiveClumpEdges Q y ⊆ (𝔅 0).edges)
    (hall_Q : ∀ x ∈ Q, (f x = 0 ∧ g x = 0 ∧ h x = 0) ∧
      (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, x ∉ F) ∧
      (𝔅 0).edges.filter (x ∈ ·) = (fiveClumpEdges Q y).filter (x ∈ ·)) : False := by
  obtain ⟨hQ0, hQ4⟩ := (isQuadruple_def _ _).mp hQ
  obtain ⟨hc21, hcy10, hz_out, _⟩ := fiveClumpEdges_spec hQ4 (mem_sdiff.mp hy_sdiff).2
  set ℰ := (𝔅 0).edges.filter (fun F ↦ ¬ Disjoint F Q)
  have hℰ_eq : ℰ = fiveClumpEdges Q y := by
    ext F; simp only [ℰ, mem_filter]
    refine ⟨fun ⟨hF0, hnd⟩ ↦ ?_, fun hFc ↦ ⟨hclump_sub hFc, fun hd ↦ ?_⟩⟩
    · obtain ⟨x, hxF, hxQ⟩ := not_disjoint_iff.mp hnd
      exact (mem_filter.mp ((hall_Q x hxQ).2.2 ▸ mem_filter.mpr ⟨hF0, hxF⟩)).1
    · have hF_sub_y : F ⊆ {y} := fun z hzF ↦ mem_singleton.mpr <| (mem_insert.mp
        (subset_insert_of_mem_fiveClumpEdges hFc hzF)).resolve_right (disjoint_left.mp hd hzF)
      have := (card_le_card hF_sub_y).trans_eq (card_singleton y)
      have := (𝔅 0).two_le_card (hclump_sub hFc); omega
  let B₁' : Mountain α := ⟨(𝔅 0).edges.filter (fun F ↦ Disjoint F Q),
    fun _ hF ↦ (𝔅 0).two_le_card (mem_filter.mp hF).1, fun _ _ hF hsub h2 ↦ mem_filter.mpr
      ⟨(𝔅 0).down_closed (mem_filter.mp hF).1 hsub h2, (mem_filter.mp hF).2.mono_left hsub⟩⟩
  have hB₁'_card : #B₁'.edges + 21 = #(𝔅 0).edges := by
    have hp := card_filter_add_card_filter_not (s := (𝔅 0).edges) (p := (Disjoint · Q))
    change #B₁'.edges + #ℰ = #(𝔅 0).edges at hp; rwa [hℰ_eq, hc21] at hp
  set V' := V \ Q; let 𝔅' (τ : Fin t) := if τ = 0 then B₁' else 𝔅 τ
  let h' (z : α) := if z = y then h z + 1 else h z
  have hvalid' : IsBeyondValid V' 𝔅' f g h' := by
    rw [isBeyondValid_def]; refine ⟨fun τ F hF ↦ ?_, fun τ hτ0 F hF ↦ ?_, fun z hzV' ↦ ?_⟩
    · dsimp only [𝔅'] at hF; split_ifs at hF with hτ0
      · exact subset_sdiff.mpr ⟨hvalid.subset_of_mem 0 (mem_filter.mp hF).1, (mem_filter.mp hF).2⟩
      · exact subset_sdiff.mpr ⟨hvalid.subset_of_mem τ hF,
          disjoint_left.mpr fun x hxF hxQ ↦ (hall_Q x hxQ).2.1 τ hτ0 F hF hxF⟩
    · simp only [hτ0, ↓reduceIte, 𝔅'] at hF; exact hvalid.card_le_three hτ0 hF
    · obtain ⟨hzV, hz_notQ⟩ := mem_sdiff.mp hzV'
      have h11 := hvalid.eleven_le_starDeg hzV; rw [beyondStarDeg_def] at h11
      have hdeg_split : B₁'.degree z + #(ℰ.filter (z ∈ ·)) = (𝔅 0).degree z := by
        rw [Mountain.degree_def, Mountain.degree_def]; simpa only [B₁', ℰ, filter_comm] using
          card_filter_add_card_filter_not (s := (𝔅 0).edges.filter (z ∈ ·)) (p := (Disjoint · Q))
      have hup := sum_map_ite_nat (fun M ↦ M.degree z) 𝔅 B₁'
      change (∑ τ : Fin t, (𝔅' τ).degree z) + _ = _ at hup
      rw [hℰ_eq] at hdeg_split; rcases eq_or_ne z y with rfl | hzy
      · rw [hcy10] at hdeg_split; simp only [↓reduceIte, h']; omega
      · rw [hz_out z (by simp [hzy, hz_notQ])] at hdeg_split; simp only [hzy, ↓reduceIte, h']; omega
  have hobj_ge := ((isBeyondMinimal_def _ _ _ _ _).mp hmin) V' 𝔅' f g h' hvalid'
    (Or.inl (by change #B₁'.edges < #(𝔅 0).edges; omega))
  have hsum_e : (∑ τ : Fin t, (#(𝔅' τ).edges : ℝ)) + 21 = ∑ τ : Fin t, (#(𝔅 τ).edges : ℝ) := by
    have hup : (∑ τ, #(𝔅' τ).edges) + #(𝔅 0).edges = #B₁'.edges + ∑ τ, #(𝔅 τ).edges :=
      sum_map_ite_nat (fun M ↦ #M.edges) 𝔅 B₁'
    exact_mod_cast (by omega : (∑ τ : Fin t, #(𝔅' τ).edges) + 21 = ∑ τ : Fin t, #(𝔅 τ).edges)
  let vbase (φ : α → ℕ) (w : α) : ℝ := 1 + (f w : ℝ) / 2 + 51 * (g w : ℝ) / 20 + 19 * (φ w : ℝ) / 5
  have hsum_h' : ∑ z ∈ V', vbase h' z = (∑ z ∈ V', vbase h z) + (19 : ℝ) / 5 := by
    rw [← add_sum_erase _ _ hy_sdiff, ← add_sum_erase _ (vbase h) hy_sdiff,
      sum_congr rfl (g := vbase h) fun _ hz ↦ by simp [vbase, h', (mem_erase.mp hz).1]]
    dsimp only [vbase, h']; simp only [↓reduceIte]; push_cast; ring
  have hQ_sub_V : Q ⊆ V := hvalid.subset_of_mem 0 hQ0
  have hV_split : ∑ z ∈ V, vbase h z = (∑ z ∈ V', vbase h z) + 4 := by
    have hsum_Q : ∑ x ∈ Q, vbase h x = 4 := by
      rw [sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun x hxQ ↦ by
        obtain ⟨a, b, c⟩ := (hall_Q x hxQ).1; simp [vbase, a, b, c], sum_const, hQ4,
        nsmul_eq_mul, mul_one]; norm_num
    rw [← hsum_Q, ← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hQ_sub_V]
  have hV'_card_r : (#V' : ℝ) + 4 = (#V : ℝ) := by
    have hsd := card_sdiff_add_card_eq_card hQ_sub_V; rw [hQ4] at hsd; exact_mod_cast hsd
  rw [beyondObjective_def] at hobj_ge hcontra
  linarith [show ∑ z ∈ V', vbase h' z = _ from rfl, show ∑ z ∈ V, vbase h z = _ from rfl]

private lemma exists_max_low_of_sum_lt (hvalid : IsBeyondValid V 𝔅 f g h)
    (hcard4 : ∀ ⦃F⦄, F ∈ (𝔅 0).edges → #F ≤ 4)
    (hinter : ∀ ⦃Q₁ Q₂⦄,
      IsQuadruple (𝔅 0) Q₁ → IsQuadruple (𝔅 0) Q₂ → Q₁ ≠ Q₂ → #(Q₁ ∩ Q₂) ≤ 1)
    {Q : Finset α} (hQ : IsQuadruple (𝔅 0) Q)
    (hlt_sum : ¬ (53 : ℝ) / 10 * (∑ x ∈ Q, (1 : ℝ) / (quadrupleCount (𝔅 0) x : ℝ)) ≤
      ∑ x ∈ Q, beyondVertexWeight 𝔅 f g h x / (quadrupleCount (𝔅 0) x : ℝ)) :
    (∀ x ∈ Q, quadrupleCount (𝔅 0) x = 1) ∧
    ∑ x ∈ Q, (beyondVertexWeight 𝔅 f g h x - (53 : ℝ) / 10) < 0 ∧
    ∃ x₄ ∈ Q, ∀ x ∈ Q.erase x₄, beyondVertexWeight 𝔅 f g h x < (53 : ℝ) / 10 + 1 / 12 := by
  obtain ⟨hQ0, hQ4⟩ := (isQuadruple_def _ _).mp hQ
  have hlam_pos (x) (hxQ : x ∈ Q) : 1 ≤ quadrupleCount (𝔅 0) x :=
    card_pos.mpr ⟨Q, mem_filter.mpr ⟨mem_filter.mpr ⟨hQ0, hQ4⟩, hxQ⟩⟩
  let term (x : α) := (beyondVertexWeight 𝔅 f g h x - (53 : ℝ) / 10) / (quadrupleCount (𝔅 0) x : ℝ)
  have hsum_neg : ∑ x ∈ Q, term x < 0 := by
    have h : ∑ x ∈ Q, term x =
        (∑ x ∈ Q, beyondVertexWeight 𝔅 f g h x / (quadrupleCount (𝔅 0) x : ℝ)) -
          (53 : ℝ) / 10 * ∑ x ∈ Q, 1 / (quadrupleCount (𝔅 0) x : ℝ) := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring
    linarith
  have hterm_two (x) (h2x : 2 ≤ quadrupleCount (𝔅 0) x) : (3 : ℝ) / 5 ≤ term x :=
    (le_div_iff₀ (by positivity)).mpr
      (by linarith [beyondVertexWeight_ge_of_two_le_quadrupleCount f g h hinter h2x])
  have hterm_ge (x) (hxQ : x ∈ Q) : -(1 : ℝ) / 20 ≤ term x := by
    have h1x := hlam_pos x hxQ; by_cases h2x : 2 ≤ quadrupleCount (𝔅 0) x
    · linarith [hterm_two x h2x]
    · have h1_eq : quadrupleCount (𝔅 0) x = 1 := by omega
      dsimp only [term]; rw [h1_eq]; norm_num
      by_cases hk_lt : beyondVertexWeight 𝔅 f g h x < (53 : ℝ) / 10 + 1 / 12
      · linarith [(eq_and_neighborhood_of_quadrupleCount_eq_one hvalid hcard4 h1_eq hk_lt).1]
      · linarith
  have hall_lam1 (x₀) (hx₀ : x₀ ∈ Q) : quadrupleCount (𝔅 0) x₀ = 1 := by
    have h1x₀ := hlam_pos x₀ hx₀; by_contra hne1; have ht₀ := hterm_two x₀ (by omega)
    have her_ge : ∑ x ∈ Q.erase x₀, (-(1 : ℝ) / 20) ≤ ∑ x ∈ Q.erase x₀, term x :=
      sum_le_sum fun x hx ↦ hterm_ge x (erase_subset x₀ Q hx)
    rw [sum_const, show #(Q.erase x₀) = 3 by have := card_erase_add_one hx₀; omega,
      nsmul_eq_mul] at her_ge; linarith [(add_sum_erase Q term hx₀).symm]
  let d (x : α) := beyondVertexWeight 𝔅 f g h x - (53 : ℝ) / 10
  have hd_eq (x) (hx : x ∈ Q) : d x = term x := by dsimp only [d, term]; rw [hall_lam1 x hx]; simp
  have hdiff_neg : ∑ x ∈ Q, d x < 0 := by linarith [sum_congr rfl hd_eq]
  obtain ⟨x₄, hx₄Q, hx₄_max⟩ :=
    Q.exists_max_image (beyondVertexWeight 𝔅 f g h) (card_pos.mp (by omega))
  refine ⟨hall_lam1, hdiff_neg, x₄, hx₄Q, fun x hx ↦ ?_⟩
  by_contra hge; have hx_max := hx₄_max x (erase_subset x₄ Q hx)
  have hrem : ∑ z ∈ (Q.erase x₄).erase x, (-(1 : ℝ) / 20) ≤ ∑ z ∈ (Q.erase x₄).erase x, d z :=
    sum_le_sum fun z hz ↦ by
      have hzQ := erase_subset x₄ Q (erase_subset x _ hz); linarith [hterm_ge z hzQ, hd_eq z hzQ]
  rw [sum_const, show #((Q.erase x₄).erase x) = 2 by
    rw [card_erase_of_mem hx, card_erase_of_mem hx₄Q, hQ4], nsmul_eq_mul] at hrem
  have hsp1 := (add_sum_erase Q d hx₄Q).symm; have hsp2 := (add_sum_erase (Q.erase x₄) d hx).symm
  dsimp only [d] at hsp1 hsp2; linarith

private lemma clump_fourth_vertex_of_lt (hvalid : IsBeyondValid V 𝔅 f g h)
    (hcard4 : ∀ ⦃F⦄, F ∈ (𝔅 0).edges → #F ≤ 4) {Q : Finset α} (hQ4 : #Q = 4)
    {y : α} (hy_notQ : y ∉ Q) {x₄ : α} (hx₄Q : x₄ ∈ Q)
    (hx₄_sub : (fiveClumpEdges Q y).filter (x₄ ∈ ·) ⊆ (𝔅 0).edges.filter (x₄ ∈ ·))
    (hk_lt : beyondVertexWeight 𝔅 f g h x₄ < (53 : ℝ) / 10 + 1 / 5) :
    (f x₄ = 0 ∧ g x₄ = 0 ∧ h x₄ = 0) ∧ (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, x₄ ∉ F) ∧
      (𝔅 0).edges.filter (x₄ ∈ ·) = (fiveClumpEdges Q y).filter (x₄ ∈ ·) := by
  set D := (𝔅 0).edges.filter (x₄ ∈ ·) \ (fiveClumpEdges Q y).filter (x₄ ∈ ·)
  have hD_nn : (0 : ℝ) ≤ ∑ F ∈ D, (1 : ℝ) / (#F : ℝ) := sum_nonneg fun _ _ ↦ by positivity
  have hrest_nn : (0 : ℝ) ≤ ∑ τ ∈ univ.erase (0 : Fin t), (𝔅 τ).weight x₄ :=
    sum_nonneg fun τ _ ↦ weight_nonneg (𝔅 τ) x₄
  have hk_eq : beyondVertexWeight 𝔅 f g h x₄ = 1 + (f x₄ : ℝ) / 2 + 51 * (g x₄ : ℝ) / 20 +
      19 * (h x₄ : ℝ) / 5 + ((∑ F ∈ D, (1 : ℝ) / (#F : ℝ)) + (17 : ℝ) / 4 +
        ∑ τ ∈ univ.erase (0 : Fin t), (𝔅 τ).weight x₄) := by
    rw [beyondVertexWeight_def, ← add_sum_erase _ (fun τ : Fin t ↦ (𝔅 τ).weight x₄) (mem_univ 0),
      Mountain.weight_def, ← sum_sdiff hx₄_sub,
      ((fiveClumpEdges_spec hQ4 hy_notQ).2.2.2 x₄ hx₄Q).2]
  have hfgh_nn : (0 : ℝ) ≤ f x₄ ∧ (0 : ℝ) ≤ g x₄ ∧ (0 : ℝ) ≤ h x₄ :=
    ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  have hz_nat {n : ℕ} (hn : ¬ (1 : ℝ) ≤ n) : n = 0 :=
    Nat.eq_zero_of_not_pos fun hp ↦ hn (by exact_mod_cast hp)
  have h14_of (τ : Fin t) {F : Finset α} (hF : F ∈ (𝔅 τ).edges) : (1 : ℝ) / 4 ≤ 1 / (#F : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast Nat.zero_lt_two.trans_le ((𝔅 τ).two_le_card hF))
      (by exact_mod_cast if h0 : τ = 0 then hcard4 (h0 ▸ hF)
          else (hvalid.card_le_three h0 hF).trans (by decide))
  refine ⟨⟨hz_nat (by linarith), hz_nat (by linarith), hz_nat (by linarith)⟩,
    fun τ hτ F hF hx₄F ↦ ?_, ?_⟩
  · have h1 : (1 : ℝ) / 4 ≤ (𝔅 τ).weight x₄ := (h14_of τ hF).trans <| by
      rw [Mountain.weight_def]; exact single_le_sum (f := fun G ↦ (1 : ℝ) / (#G : ℝ))
        (fun _ _ ↦ by positivity) (mem_filter.mpr ⟨hF, hx₄F⟩)
    linarith [single_le_sum (fun σ _ ↦ weight_nonneg (𝔅 σ) x₄) (mem_erase.mpr ⟨hτ, mem_univ τ⟩)]
  · by_contra hne_set; obtain ⟨F, hF_in, hF_not⟩ := exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hx₄_sub, Ne.symm hne_set⟩)
    linarith [(h14_of 0 (mem_filter.mp hF_in).1).trans <| single_le_sum
      (f := fun G ↦ (1 : ℝ) / (#G : ℝ)) (fun _ _ ↦ by positivity) (mem_sdiff.mpr ⟨hF_in, hF_not⟩)]

/-- In any minimal counterexample `(V, 𝔅, f, g, h)` violating `(53 / 10) * #V ≤ Ω`, every
quadruple `Q` of `𝔅 0` satisfies `(53 / 10) * ∑_{x ∈ Q} 1 / λ(x) ≤ ∑_{x ∈ Q} k(x) / λ(x)`. -/
theorem sum_beyondVertexWeight_div_quadrupleCount_ge (hvalid : IsBeyondValid V 𝔅 f g h)
    (hmin : IsBeyondMinimal V 𝔅 f g h)
    (hcontra : beyondObjective V 𝔅 f g h < (53 : ℝ) / 10 * (#V : ℝ))
    {Q : Finset α} (hQ : IsQuadruple (𝔅 0) Q) :
    (53 : ℝ) / 10 * (∑ x ∈ Q, (1 : ℝ) / (quadrupleCount (𝔅 0) x : ℝ)) ≤
      ∑ x ∈ Q, beyondVertexWeight 𝔅 f g h x / (quadrupleCount (𝔅 0) x : ℝ) := by
  by_contra hlt_sum; obtain ⟨hQ0, hQ4⟩ := (isQuadruple_def _ _).mp hQ
  have hcard4 : ∀ ⦃F⦄, F ∈ (𝔅 0).edges → #F ≤ 4 := fun _ ↦
    card_le_four_of_mem_first hvalid hmin hcontra
  obtain ⟨hall_lam1, hdiff_neg, x₄, hx₄Q, hT_low⟩ := exists_max_low_of_sum_lt hvalid hcard4
    (fun _ _ h₁ h₂ ↦ card_inter_le_one_of_isQuadruple hvalid hmin hcontra h₁ h₂) hQ hlt_sum
  set T := Q.erase x₄; have hTQ : T ⊆ Q := erase_subset x₄ Q
  have hT_card : #T = 3 := by rw [card_erase_of_mem hx₄Q, hQ4]
  obtain ⟨x₁, hx₁T⟩ := card_pos.mp (by omega : 0 < #T)
  have hclump_T (x) (hxT : x ∈ T) : beyondVertexWeight 𝔅 f g h x = (53 : ℝ) / 10 - 1 / 20 ∧
      (f x = 0 ∧ g x = 0 ∧ h x = 0) ∧ (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, x ∉ F) ∧
      ∃ y ∈ V \ Q, (𝔅 0).edges.filter (x ∈ ·) = (fiveClumpEdges Q y).filter (x ∈ ·) :=
    let ⟨hk, _, _, hfgh, hno, hex⟩ := quadruple_low_vertex_clump hvalid hcard4 hQ (hTQ hxT)
      (hall_lam1 x (hTQ hxT)) (hT_low x hxT); ⟨hk, hfgh, hno, hex⟩
  obtain ⟨_, _, _, y, hy_sdiff, hy_x₁⟩ := hclump_T x₁ hx₁T
  have hy_notQ : y ∉ Q := (mem_sdiff.mp hy_sdiff).2
  have htri_clump (u) (huQ : u ∈ Q) (v) (hvQ : v ∈ Q) (huv : u ≠ v) :
      ({u, v, y} : Finset α) ∈ fiveClumpEdges Q y :=
    mem_insert_of_mem <| mem_union_right _ <| mem_powersetCard.mpr
      ⟨by simp [insert_subset_iff, huQ, hvQ], by
        rw [card_insert_of_notMem (by rw [mem_insert, mem_singleton, not_or]; exact
          ⟨huv, fun h : u = y ↦ hy_notQ (h ▸ huQ)⟩), card_pair (fun h : v = y ↦ hy_notQ (h ▸ hvQ))]⟩
  have hy_all_T (x) (hxT : x ∈ T) :
      (𝔅 0).edges.filter (x ∈ ·) = (fiveClumpEdges Q y).filter (x ∈ ·) := by
    rcases eq_or_ne x x₁ with rfl | hxx₁; · exact hy_x₁
    obtain ⟨_, _, _, y', _, hy'_x⟩ := hclump_T x hxT
    have hmem₁ : ({x₁, x, y} : Finset α) ∈ (𝔅 0).edges.filter (x₁ ∈ ·) := by
      rw [hy_x₁]; exact mem_filter.mpr
        ⟨htri_clump x₁ (hTQ hx₁T) x (hTQ hxT) hxx₁.symm, mem_insert_self _ _⟩
    have hmem₂ : ({x₁, x, y} : Finset α) ∈ (fiveClumpEdges Q y').filter (x ∈ ·) := by
      rw [← hy'_x]; exact mem_filter.mpr
        ⟨(mem_filter.mp hmem₁).1, mem_insert_of_mem (mem_insert_self _ _)⟩
    have hy_in_ins := subset_insert_of_mem_fiveClumpEdges (mem_filter.mp hmem₂).1
      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self y)))
    exact ((mem_insert.mp hy_in_ins).resolve_right hy_notQ) ▸ hy'_x
  have hclump_sub : fiveClumpEdges Q y ⊆ (𝔅 0).edges := fun F hF ↦ by
    rcases mem_insert.mp hF with hFQ | h23; · exact hFQ ▸ hQ0
    by_cases hdisj : Disjoint F T
    · have hmem₁ : ({x₁, x₄, y} : Finset α) ∈ (𝔅 0).edges.filter (x₁ ∈ ·) :=
        (hy_all_T x₁ hx₁T).symm ▸ mem_filter.mpr
          ⟨htri_clump x₁ (hTQ hx₁T) x₄ hx₄Q (mem_erase.mp hx₁T).1, mem_insert_self _ _⟩
      refine (𝔅 0).down_closed (mem_filter.mp hmem₁).1 (fun z hzF ↦ ?_) ((mem_union.mp h23).elim
        (fun h2 ↦ (mem_powersetCard.mp h2).2.ge)
        (fun h3 ↦ by have := (mem_powersetCard.mp h3).2; omega))
      rcases mem_insert.mp (subset_insert_of_mem_fiveClumpEdges hF hzF) with rfl | hzQ
      · simp
      · have hz4 : z = x₄ := by_contra fun hn ↦ disjoint_left.mp hdisj hzF (mem_erase.mpr ⟨hn, hzQ⟩)
        simp [hz4]
    · obtain ⟨x, hxF, hxT⟩ := not_disjoint_iff.mp hdisj
      exact (mem_filter.mp (hy_all_T x hxT ▸ mem_filter.mpr ⟨hF, hxF⟩)).1
  have hkT_sum : ∑ x ∈ T, (beyondVertexWeight 𝔅 f g h x - (53 : ℝ) / 10) = -(3 : ℝ) / 20 := by
    rw [sum_congr rfl (g := fun _ ↦ -(1 : ℝ) / 20) fun x hxT ↦ by rw [(hclump_T x hxT).1]; ring,
      sum_const, hT_card, nsmul_eq_mul]; ring
  have hk_x₄_lt : beyondVertexWeight 𝔅 f g h x₄ < (53 : ℝ) / 10 + 1 / 5 := by
    rw [← insert_erase hx₄Q, sum_insert (notMem_erase x₄ Q), hkT_sum] at hdiff_neg; linarith
  have hx₄_exact := clump_fourth_vertex_of_lt hvalid hcard4 hQ4 hy_notQ hx₄Q
    (filter_subset_filter _ hclump_sub) hk_x₄_lt
  exact contra_of_fiveClump hvalid hmin hcontra hQ hy_sdiff hclump_sub fun x hxQ ↦
    (eq_or_ne x x₄).elim (fun h ↦ h ▸ hx₄_exact) fun hxx₄ ↦
      let hxT := mem_erase.mpr ⟨hxx₄, hxQ⟩
      ⟨(hclump_T x hxT).2.1, (hclump_T x hxT).2.2.1, hy_all_T x hxT⟩

private lemma beyondObjective_ge_of_minimal (hvalid : IsBeyondValid V 𝔅 f g h)
    (hmin : IsBeyondMinimal V 𝔅 f g h) : (53 : ℝ) / 10 * (#V : ℝ) ≤ beyondObjective V 𝔅 f g h := by
  by_contra hlt; push Not at hlt
  have hcard4 : ∀ ⦃F⦄, F ∈ (𝔅 0).edges → #F ≤ 4 := fun _ ↦ card_le_four_of_mem_first hvalid hmin hlt
  set 𝒬 := (𝔅 0).edges.filter (fun Q ↦ #Q = 4); set V_Q := 𝒬.biUnion id
  have hVQ_sub : V_Q ⊆ V := fun _ hx ↦
    let ⟨_, hQ, hxQ⟩ := mem_biUnion.mp hx; hvalid.subset_of_mem 0 (mem_filter.mp hQ).1 hxQ
  let φ (x : α) := beyondVertexWeight 𝔅 f g h x - (53 : ℝ) / 10
  have hVQ_nn : 0 ≤ ∑ x ∈ V_Q, φ x := by
    have hQ_nn : 0 ≤ ∑ Q ∈ 𝒬, ∑ x ∈ Q, φ x / (quadrupleCount (𝔅 0) x : ℝ) :=
      sum_nonneg fun Q hQ ↦ by
        have hge := sum_beyondVertexWeight_div_quadrupleCount_ge hvalid hmin hlt
          ((isQuadruple_def _ _).mpr ⟨(mem_filter.mp hQ).1, (mem_filter.mp hQ).2⟩)
        rw [mul_sum] at hge; linarith [show ∑ x ∈ Q, φ x / (quadrupleCount (𝔅 0) x : ℝ) =
          (∑ x ∈ Q, beyondVertexWeight 𝔅 f g h x / (quadrupleCount (𝔅 0) x : ℝ)) -
            ∑ x ∈ Q, (53 : ℝ) / 10 * ((1 : ℝ) / (quadrupleCount (𝔅 0) x : ℝ)) by
              rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by dsimp only [φ]; ring]
    have h1 (Q) (hQ : Q ∈ 𝒬) : ∑ x ∈ Q, φ x / (quadrupleCount (𝔅 0) x : ℝ) =
        ∑ x ∈ V_Q, if x ∈ Q then φ x / (quadrupleCount (𝔅 0) x : ℝ) else 0 := by
      rw [← sum_filter, show V_Q.filter (· ∈ Q) = Q by ext x; exact ⟨fun h ↦ (mem_filter.mp h).2,
        fun hxQ ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨Q, hQ, hxQ⟩, hxQ⟩⟩]
    rw [sum_congr rfl h1, sum_comm] at hQ_nn
    rwa [sum_congr rfl (g := φ) fun x hx ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul]; obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hx
      have hpos : 1 ≤ quadrupleCount (𝔅 0) x := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQ, hxQ⟩⟩
      change (#(𝒬.filter (x ∈ ·)) : ℝ) * _ = _
      rw [← quadrupleCount_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]] at hQ_nn
  have hrem_nn : 0 ≤ ∑ x ∈ V \ V_Q, φ x := sum_nonneg fun x hx ↦ by
    obtain ⟨hxV, hx_not⟩ := mem_sdiff.mp hx
    refine sub_nonneg.mpr (beyondVertexWeight_ge_of_quadrupleCount_eq_zero hvalid hcard4 hxV ?_)
    rw [quadrupleCount_def, card_eq_zero, filter_eq_empty_iff]
    exact fun Q hQ hxQ ↦ hx_not (mem_biUnion.mpr ⟨Q, hQ, hxQ⟩)
  have htot : ∑ x ∈ V, φ x = beyondObjective V 𝔅 f g h - (53 : ℝ) / 10 * (#V : ℝ) := by
    dsimp only [φ]; rw [sum_sub_distrib, sum_beyondVertexWeight_eq_beyondObjective
      ((isBeyondValid_def _ _ _ _ _).mp hvalid).1, sum_const, nsmul_eq_mul, mul_comm]
  have hsplit := sum_union (f := φ) (s₁ := V \ V_Q) (s₂ := V_Q) disjoint_sdiff_self_left
  rw [sdiff_union_of_subset hVQ_sub, htot] at hsplit; linarith

end SmallWeightAndAveraging

/-- For any finite vertex set `V`, any non-empty family of mountains `𝔅 : Fin t → Mountain α` on
`V` whose secondary mountains (`τ ≠ 0`) contain only edges of size at most `3`, and any functions
`f, g, h : α → ℕ` satisfying `11 ≤ f(x) + 7 * g(x) + 10 * h(x) + ∑ τ, (𝔅 τ).degree x` for all
`x ∈ V`, the combined edge-and-vertex objective is at least `(53 / 10) * #V`. -/
theorem beyond_mountain_bound {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t]
    (V : Finset α) (𝔅 : Fin t → Mountain α) (f g h : α → ℕ)
    (hV : ∀ τ : Fin t, ∀ F ∈ (𝔅 τ).edges, F ⊆ V)
    (hcard : ∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, #F ≤ 3)
    (hdeg : ∀ x ∈ V, 11 ≤ f x + 7 * g x + 10 * h x + ∑ τ : Fin t, (𝔅 τ).degree x) :
    (53 : ℝ) / 10 * (#V : ℝ) ≤ (∑ τ : Fin t, (#(𝔅 τ).edges : ℝ)) +
      ∑ x ∈ V, (1 + (f x : ℝ) / 2 + 51 * (g x : ℝ) / 20 + 19 * (h x : ℝ) / 5) := by
  have hind : ∀ (n₁ n₂ n₃ : ℕ) {t : ℕ} [NeZero t] (V : Finset α) (𝔅 : Fin t → Mountain α)
      (f g h : α → ℕ), #(𝔅 0).edges = n₁ → (∑ τ : Fin t, #(𝔅 τ).edges) = n₂ →
      (∑ x ∈ V, (f x + g x + h x)) = n₃ → IsBeyondValid V 𝔅 f g h →
      (53 : ℝ) / 10 * (#V : ℝ) ≤ beyondObjective V 𝔅 f g h := by
    intro n₁; induction n₁ using Nat.strong_induction_on with | ind n₁ ih₁ =>
    intro n₂; induction n₂ using Nat.strong_induction_on with | ind n₂ ih₂ =>
    intro n₃; induction n₃ using Nat.strong_induction_on with | ind n₃ ih₃ =>
    intro t _ V 𝔅 f g h hn₁ hn₂ hn₃ hvalid
    refine beyondObjective_ge_of_minimal hvalid ((isBeyondMinimal_def _ _ _ _ _).mpr ?_)
    intro t' _ V' 𝔅' f' g' h' hvalid' hlex
    rcases hlex with hlt₁ | ⟨heq₁, hlt₂ | ⟨heq₂, hlt₃⟩⟩
    · exact ih₁ #(𝔅' 0).edges (hn₁ ▸ hlt₁) _ _ V' 𝔅' f' g' h' rfl rfl rfl hvalid'
    · exact ih₂ _ (hn₂ ▸ hlt₂) _ V' 𝔅' f' g' h' (heq₁.trans hn₁) rfl rfl hvalid'
    · exact ih₃ _ (hn₃ ▸ hlt₃) V' 𝔅' f' g' h' (heq₁.trans hn₁) (heq₂.trans hn₂) rfl hvalid'
  rw [← beyondObjective_def]
  exact hind _ _ _ V 𝔅 f g h rfl rfl rfl ((isBeyondValid_def V 𝔅 f g h).mpr ⟨hV, hcard, hdeg⟩)

/-- Sharpness and joint non-vacuity witness for `beyond_mountain_bound`: the mountain associated
with `beyondComplex 4` on `10` vertices (`43` mountain edges) satisfies all hypotheses of
`beyond_mountain_bound` with `t = 1` and `f = g = h = 0` and attains exact equality
`(53 / 10) * 10 = 53`. -/
theorem isBeyondValid_beyondComplex_four :
    IsBeyondValid (beyondComplex 4 (by decide)).vertices
      (fun _ : Fin 1 ↦ (beyondComplex 4 (by decide)).toMountain) 0 0 0 ∧
    beyondObjective (beyondComplex 4 (by decide)).vertices
      (fun _ : Fin 1 ↦ (beyondComplex 4 (by decide)).toMountain) 0 0 0 =
        (53 : ℝ) / 10 * (#(beyondComplex 4 (by decide)).vertices : ℝ) := by
  have hgoal : ∀ 𝒮 : FinSimplicialComplex ℕ,
      ((12 : ℕ) : ℕ∞) ≤ 𝒮.minDegree → #𝒮.edges = 54 → #𝒮.vertices = 10 →
      IsBeyondValid 𝒮.vertices (fun _ : Fin 1 ↦ 𝒮.toMountain) 0 0 0 ∧
        beyondObjective 𝒮.vertices (fun _ : Fin 1 ↦ 𝒮.toMountain) 0 0 0 =
          (53 : ℝ) / 10 * (#𝒮.vertices : ℝ) := fun 𝒮 hmin he hv ↦ by
    refine ⟨(isBeyondValid_def _ _ _ _ _).mpr ⟨fun _ _ hF ↦ 𝒮.subset_vertices_of_mem
      (mem_filter.mp hF).1, fun τ hτ ↦ absurd (Subsingleton.elim τ 0) hτ, fun x hx ↦ ?_⟩, ?_⟩
    · have := FinSimplicialComplex.le_minDegree_iff.mp hmin x hx
      have := 𝒮.degree_eq_toMountain_degree_add_one hx
      simp only [Pi.zero_apply]; rw [Fintype.sum_unique]; omega
    · have := 𝒮.card_edges_eq_card_toMountain_add_card_vertices_add_one
      rw [beyondObjective_def, Fintype.sum_unique, show #𝒮.toMountain.edges = 43 by omega, hv]
      simp only [Pi.zero_apply, Nat.cast_zero, zero_div, mul_zero, add_zero, sum_const, hv,
        nsmul_eq_mul]; norm_num
  exact hgoal _ (by rw [minDegree_beyondComplex 4 (by decide)]; norm_num)
    (by rw [card_edges_beyondComplex 4 (by decide)]; decide)
    (card_vertices_beyondComplex 4 (by decide))

/-- The exact minimum-degree threshold at `d = 11` is `α(11) = 53 / 10`. -/
theorem alpha_eleven_eq : alpha 11 = (53 : ℝ) / 10 := by
  refine le_antisymm alpha_eleven_le (le_alpha_iff.mpr fun 𝒮 hdeg ↦ ?_)
  have hbound := beyond_mountain_bound 𝒮.vertices (fun _ : Fin 1 ↦ 𝒮.toMountain) 0 0 0
    (fun _ _ hF ↦ 𝒮.subset_vertices_of_mem (mem_filter.mp hF).1)
    (fun τ hτ ↦ absurd (Subsingleton.elim τ 0) hτ) fun x hx ↦ by
      have := FinSimplicialComplex.lt_minDegree_iff.mp hdeg x hx
      have := 𝒮.degree_eq_toMountain_degree_add_one hx
      simp only [Pi.zero_apply]; rw [Fintype.sum_unique]; omega
  rw [Fintype.sum_unique] at hbound; simp only [Pi.zero_apply, Nat.cast_zero, zero_div, mul_zero,
    add_zero, sum_const, nsmul_eq_mul, mul_one] at hbound
  linarith [show (#𝒮.edges : ℝ) = (#𝒮.toMountain.edges : ℝ) + (#𝒮.vertices : ℝ) + 1 from by
    exact_mod_cast 𝒮.card_edges_eq_card_toMountain_add_card_vertices_add_one]

end Papers.arxiv_2501_01294
