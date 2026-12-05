module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I.D. Shkredov, "On common energies and
   sumsets II", arXiv:2502.20702, https://arxiv.org/abs/2502.20702, DOI:
   https://doi.org/10.1016/j.disc.2026.115296. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CommonEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.EnergySubadditivity
import PaperLib.Combinatorics.Additive.SchoenBSG
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2502_20702.LargeSubset

/-!
# Subexponential Doubling Bound from Disjoint Common Energy

Formalization of Shkredov's subexponential bound on the doubling constant `σ[A]` in terms of the
disjoint common additive energy ratio `Finset.disjointAddCommonEnergyRatio A` from
`main.tex` (Section 3).

## Main declarations

* `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio`: explicit subexponential
  bound
  `(σ[A] : ℝ) ≤ Real.exp (2 ^ 15 * M ^ (1 / 3 : ℝ) * (max 1 (Real.log M)) ^ 2)` where
  `M := disjointAddCommonEnergyRatio A`, valid for every finite subset `A` of an additive
  commutative group.
* `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_exists`:
  existential-constant form of
  `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio`.
* `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le`: unshifted
  `Real.log M`
  bound when `Real.exp 1 ≤ disjointAddCommonEnergyRatio A`.
* `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le_exists`:
  existential-constant
  form when `Real.exp 1 ≤ disjointAddCommonEnergyRatio A`.
* `Papers.arxiv_2502_20702.erratum_main_sidon_four`: counterexample on `ℤ` (`A = {0, 1, 3, 7}`)
  showing that the
  unshifted `(Real.log M) ^ 2` factor in the source theorem fails at `M = 1`.
* `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_witness_int`: non-vacuous
  witness on
  `A = {0, 1, 2} : Finset ℤ` (`2 ≤ #A`, `M = 2 / 3 < 1`).
* `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_exp_witness_int`:
  non-vacuous witness on
  `A = {2 ^ 0, ..., 2 ^ 11} : Finset ℤ` satisfying `Real.exp 1 ≤ M`.

## Source correspondence

* `main.tex`:
  - `\label{t:main}`:
    `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio`,
    `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_exists`,
    `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le`,
    `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le_exists`.

## Formalization Notes

1. `\label{t:main}` writes
   `\exp(O(\mathcal{E}_*^{1/3}[A] \log^2 \mathcal{E}_*[A]))` without shifting `\log M` away from `0`
   (leaving `\log M` undefined when `|A| ≤ 1` where `M = 0`).
   For the 4-element Sidon set `A = {0, 1, 3, 7} : Finset ℤ`, one has
   `disjointAddCommonEnergyRatio A = 1`, so `(Real.log 1) ^ 2 = 0` and
   `Real.exp (C * M ^ (1 / 3) * (Real.log M) ^ 2) = 1 < 5 / 2 = σ[A]` for every `C : ℝ`,
   refuted by `Papers.arxiv_2502_20702.erratum_main_sidon_four`. Using `max 1 (Real.log M)` (or
   assuming `Real.exp 1 ≤ M`) repairs the bound for every finite subset `A`.
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Papers.arxiv_2502_20702

open Finset

section GreedyAndEnergy

private lemma exists_greedy_vadd_cover_aux {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A Y₀ : Finset G) (hY₀ : Y₀.Nonempty) {T : ℝ} (hT : 0 < T) :
    ∀ (n : ℕ) (S : Finset G),
      #(A \ (Y₀ ∪ (A ∩ (S + Y₀)))) ≤ n →
      (#S : ℝ) * ((#Y₀ : ℝ) / T) ≤ (#((Y₀ ∪ (A ∩ (S + Y₀))) \ Y₀) : ℝ) →
      ∃ S' : Finset G,
        (#S' : ℝ) * ((#Y₀ : ℝ) / T) ≤ (#((Y₀ ∪ (A ∩ (S' + Y₀))) \ Y₀) : ℝ) ∧
        ∀ x : G, (#((A \ (Y₀ ∪ (A ∩ (S' + Y₀)))) ∩ (x +ᵥ Y₀)) : ℝ) ≤ (#Y₀ : ℝ) / T := by
  intro n
  have hθpos : 0 < (#Y₀ : ℝ) / T := div_pos (Nat.cast_pos.2 hY₀.card_pos) hT
  induction n with
  | zero =>
    intro S hn hinv
    refine ⟨S, hinv, fun x ↦ ?_⟩
    have hempty : A \ (Y₀ ∪ (A ∩ (S + Y₀))) = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hn)
    simpa [hempty] using hθpos.le
  | succ n ih =>
    intro S hn hinv
    let Y := Y₀ ∪ (A ∩ (S + Y₀))
    change #(A \ Y) ≤ n + 1 at hn
    by_cases hex : ∃ x : G, (#Y₀ : ℝ) / T < (#((A \ Y) ∩ (x +ᵥ Y₀)) : ℝ)
    · obtain ⟨x, hx⟩ := hex
      have hinter_pos : 0 < #((A \ Y) ∩ (x +ᵥ Y₀)) := by
        rw [← @Nat.cast_pos ℝ]
        exact hθpos.trans hx
      have hx_not : x ∉ S := fun hxS ↦ by
        obtain ⟨z, hz⟩ := card_pos.1 hinter_pos
        rw [mem_inter, mem_sdiff] at hz
        exact hz.1.2 (mem_union_right _ (mem_inter.2 ⟨hz.1.1, vadd_finset_subset_add hxS hz.2⟩))
      let S₁ := insert x S
      let Y₁ := Y₀ ∪ (A ∩ (S₁ + Y₀))
      have hS₁Y₀ : S₁ + Y₀ = (x +ᵥ Y₀) ∪ (S + Y₀) := by
        dsimp only [S₁]
        rw [insert_eq, union_add, singleton_add]
      have hY₁_eq : Y₁ = Y ∪ ((A \ Y) ∩ (x +ᵥ Y₀)) := by
        ext z; simp only [Y₁, Y, hS₁Y₀, mem_union, mem_inter, mem_sdiff]; tauto
      have hsdiff_eq : A \ Y₁ = (A \ Y) \ (x +ᵥ Y₀) := by
        ext z; simp only [hY₁_eq, mem_sdiff, mem_union, mem_inter]; tauto
      have hcard_rem : #(A \ Y₁) ≤ n := by
        have hpart := card_sdiff_add_card_inter (A \ Y) (x +ᵥ Y₀)
        rw [hsdiff_eq]; omega
      have hdisj : Disjoint (Y \ Y₀) ((A \ Y) ∩ (x +ᵥ Y₀)) := by
        rw [disjoint_left]; intro z hz₁ hz₂
        exact (mem_sdiff.1 (mem_inter.1 hz₂).1).2 (mem_sdiff.1 hz₁).1
      have hsdiff₁ : Y₁ \ Y₀ = (Y \ Y₀) ∪ ((A \ Y) ∩ (x +ᵥ Y₀)) := by
        ext z; simp only [hY₁_eq, mem_sdiff, mem_union, mem_inter]
        constructor
        · rintro ⟨hzY | ⟨⟨hzA, hznY⟩, hzx⟩, hznY₀⟩
          · exact Or.inl ⟨hzY, hznY₀⟩
          · exact Or.inr ⟨⟨hzA, hznY⟩, hzx⟩
        · rintro (⟨hzY, hznY₀⟩ | ⟨⟨hzA, hznY⟩, hzx⟩)
          · exact ⟨Or.inl hzY, hznY₀⟩
          · refine ⟨Or.inr ⟨⟨hzA, hznY⟩, hzx⟩, fun hzY₀ ↦ hznY (mem_union_left _ hzY₀)⟩
      refine ih S₁ hcard_rem ?_
      change (#S₁ : ℝ) * ((#Y₀ : ℝ) / T) ≤ (#(Y₁ \ Y₀) : ℝ)
      rw [card_insert_of_notMem hx_not, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hcard_union : (#(Y₁ \ Y₀) : ℝ) =
          (#(Y \ Y₀) : ℝ) + (#((A \ Y) ∩ (x +ᵥ Y₀)) : ℝ) := by
        exact_mod_cast (by rw [hsdiff₁, card_union_of_disjoint hdisj])
      linarith
    · push Not at hex; exact ⟨S, hinv, hex⟩

private lemma exists_greedy_vadd_cover {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A Y₀ : Finset G} (hY₀A : Y₀ ⊆ A) (hY₀ : Y₀.Nonempty) {T : ℝ} (hT : 0 < T) :
    ∃ U Y : Finset G,
      Y₀ ⊆ Y ∧ Y ⊆ A ∧ Y ⊆ Y₀ + U ∧
      (#U : ℝ) ≤ T * (#A : ℝ) / (#Y₀ : ℝ) + 1 ∧
      ∀ x : G, (#((A \ Y) ∩ (x +ᵥ Y₀)) : ℝ) ≤ (#Y₀ : ℝ) / T := by
  obtain ⟨S, hinv, hcov⟩ := exists_greedy_vadd_cover_aux A Y₀ hY₀ hT #(A \ Y₀) ∅ (by simp) (by simp)
  let Y := Y₀ ∪ (A ∩ (S + Y₀))
  let U := insert (0 : G) S
  have hY₀Y : Y₀ ⊆ Y := subset_union_left
  have hYA : Y ⊆ A := union_subset hY₀A inter_subset_left
  have hYU : Y ⊆ Y₀ + U := fun y hy ↦ by
    rcases mem_union.1 hy with hy₀ | hyS
    · exact mem_add.2 ⟨y, hy₀, 0, mem_insert_self 0 S, add_zero y⟩
    · exact add_subset_add_left (subset_insert 0 S) (add_comm S Y₀ ▸ (mem_inter.1 hyS).2)
  have hY₀pos : (0 : ℝ) < #Y₀ := Nat.cast_pos.2 hY₀.card_pos
  have hS_le : (#S : ℝ) ≤ T * (#A : ℝ) / (#Y₀ : ℝ) := by
    have hsub : (#(Y \ Y₀) : ℝ) ≤ (#A : ℝ) := by
      exact_mod_cast card_le_card (sdiff_subset.trans hYA)
    have h1 : (#S : ℝ) * ((#Y₀ : ℝ) / T) ≤ (#A : ℝ) := hinv.trans hsub
    have h2 := mul_le_mul_of_nonneg_right h1 hT.le
    have h3 : (#S : ℝ) * ((#Y₀ : ℝ) / T) * T = (#S : ℝ) * (#Y₀ : ℝ) := by field_simp [hT.ne']
    exact (le_div_iff₀ hY₀pos).2 (by linarith)
  have hU_le : (#U : ℝ) ≤ T * (#A : ℝ) / (#Y₀ : ℝ) + 1 := by
    have hcard : (#U : ℝ) ≤ (#S : ℝ) + 1 := by exact_mod_cast card_insert_le 0 S
    linarith
  exact ⟨U, Y, hY₀Y, hYA, hYU, hU_le, hcov⟩

private lemma addEnergy_le_addEnergy_sdiff_add_two_mul_addEnergyFour
    {G : Type*} [AddCommGroup G] [DecidableEq G] (Y Y₀ Z : Finset G) :
    E[Y, Z] ≤ E[Y \ Y₀, Z] + 2 * addEnergyFour Y Z Y₀ Z := by
  let Q := ((Y ×ˢ Y) ×ˢ (Z ×ˢ Z)).filter fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2
  let Q₀ := (((Y \ Y₀) ×ˢ (Y \ Y₀)) ×ˢ (Z ×ˢ Z)).filter fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2
  let Q₁ := Q.filter fun q ↦ q.1.1 ∈ Y₀
  let Q₂ := Q.filter fun q ↦ q.1.2 ∈ Y₀
  have hsub : Q ⊆ Q₀ ∪ (Q₁ ∪ Q₂) := fun q hq ↦ by
    have hq' := mem_filter.1 hq; have hp := mem_product.1 hq'.1; have hp1 := mem_product.1 hp.1
    by_cases h1 : q.1.1 ∈ Y₀
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hq, h1⟩))
    · by_cases h2 : q.1.2 ∈ Y₀
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hq, h2⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨mem_product.2
          ⟨mem_product.2 ⟨mem_sdiff.2 ⟨hp1.1, h1⟩, mem_sdiff.2 ⟨hp1.2, h2⟩⟩, hp.2⟩, hq'.2⟩)
  let Q₄ := ((Y ×ˢ Z) ×ˢ (Y₀ ×ˢ Z)).filter fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2
  have hQ₁ : #Q₁ ≤ #Q₄ := by
    refine card_le_card_of_injOn (fun q ↦ ((q.1.2, q.2.2), (q.1.1, q.2.1))) ?_ ?_
    · rintro ⟨⟨y₁, y₂⟩, z₁, z₂⟩ hq
      simp only [Q₁, Q, Q₄, mem_coe, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1.2, hq.1.1.2.2⟩, hq.2, hq.1.1.2.1⟩, hq.1.2.symm⟩
    · rintro ⟨⟨_, _⟩, _, _⟩ _ ⟨⟨_, _⟩, _, _⟩ _ h; simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; rfl
  have hQ₂ : #Q₂ ≤ #Q₄ := by
    refine card_le_card_of_injOn (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_
    · rintro ⟨⟨y₁, y₂⟩, z₁, z₂⟩ hq
      simp only [Q₂, Q, Q₄, mem_coe, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1.1, hq.1.1.2.1⟩, hq.2, hq.1.1.2.2⟩, hq.1.2⟩
    · rintro ⟨⟨_, _⟩, _, _⟩ _ ⟨⟨_, _⟩, _, _⟩ _ h; simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; rfl
  have hmain := (card_le_card hsub).trans (card_union_le _ _)
  have hunion := card_union_le Q₁ Q₂
  rw [addEnergy, addEnergy, addEnergyFour_def]
  change #Q ≤ #Q₀ + 2 * #Q₄
  linarith

private lemma addEnergyFour_le_card_mul_of_inter_vadd_le
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y Z Y₀ : Finset G) {θ : ℝ} (hθ : ∀ x : G, (#(Z ∩ (x +ᵥ Y₀)) : ℝ) ≤ θ) :
    (addEnergyFour Y Z Y₀ Z : ℝ) ≤ (#Y : ℝ) * (#Z : ℝ) * θ := by
  let f : ((G × G) × (G × G)) → (G × G) × G := fun q ↦ ((q.1.1, q.2.2), q.1.2)
  let S := (Y ×ˢ Z).biUnion fun p ↦ ({p} : Finset (G × G)) ×ˢ (Z ∩ ((p.2 - p.1) +ᵥ Y₀))
  let Q₄ := ((Y ×ˢ Z) ×ˢ (Y₀ ×ˢ Z)).filter fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2
  have hinj : #Q₄ ≤ #S := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨⟨y, z₁⟩, y₀, z₂⟩ hq
      simp only [Q₄, mem_coe, mem_filter, mem_product] at hq
      obtain ⟨⟨⟨hy, hz₁⟩, hy₀, hz₂⟩, heq⟩ := hq
      simp only [S, f, mem_coe, mem_biUnion, mem_product, mem_singleton, mem_inter]
      refine ⟨(y, z₂), ⟨hy, hz₂⟩, rfl, hz₁, mem_vadd_finset.2 ⟨y₀, hy₀, ?_⟩⟩
      dsimp only [vadd_eq_add]
      calc z₂ - y + y₀ = (y₀ + z₂) - y := by abel
        _ = (y + z₁) - y := by rw [heq]
        _ = z₁ := by abel
    · rintro ⟨⟨y, z₁⟩, y₀, z₂⟩ hq ⟨⟨y', z₁'⟩, y₀', z₂'⟩ hq' hf
      simp only [f, Prod.mk.injEq] at hf; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hf
      simp only [Q₄, mem_coe, mem_filter] at hq hq'
      have hy₀ : y₀ = y₀' := add_right_cancel (hq.2.symm.trans hq'.2)
      subst hy₀; rfl
  have hdisj : ((Y ×ˢ Z : Finset (G × G)) : Set (G × G)).PairwiseDisjoint
      fun p ↦ ({p} : Finset (G × G)) ×ˢ (Z ∩ ((p.2 - p.1) +ᵥ Y₀)) := by
    intro p₁ _ p₂ _ hne; simp only [Function.onFun, disjoint_left, mem_product, mem_singleton]
    rintro ⟨_, _⟩ ⟨rfl, _⟩ ⟨h, _⟩; exact hne h
  have hS_real : (#S : ℝ) = ∑ p ∈ Y ×ˢ Z, (#(Z ∩ ((p.2 - p.1) +ᵥ Y₀)) : ℝ) := by
    rw [card_biUnion hdisj, Nat.cast_sum]
    refine sum_congr rfl fun p _ ↦ by rw [card_product, card_singleton, one_mul]
  have hbound : (#S : ℝ) ≤ (#Y : ℝ) * (#Z : ℝ) * θ := by
    rw [hS_real]
    calc ∑ p ∈ Y ×ˢ Z, (#(Z ∩ ((p.2 - p.1) +ᵥ Y₀)) : ℝ)
        ≤ ∑ _p ∈ Y ×ˢ Z, θ := sum_le_sum fun p _ ↦ hθ (p.2 - p.1)
      _ = (#Y : ℝ) * (#Z : ℝ) * θ := by rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
  rw [addEnergyFour_def]
  exact (Nat.cast_le.2 hinj).trans hbound

private lemma card_sq_mul_le_addEnergy_sdiff
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A Y₀ Y : Finset G} {M₁ : ℝ} (hM₁pos : 0 < M₁)
    (hM_le : disjointAddCommonEnergyRatio A ≤ M₁) (hY₀Y : Y₀ ⊆ Y) (hYA : Y ⊆ A)
    (hZ_lb : (#A : ℝ) / (64 * M₁) ≤ (#(A \ Y) : ℝ))
    (hcov : ∀ x : G, (#((A \ Y) ∩ (x +ᵥ Y₀)) : ℝ) ≤ (#Y₀ : ℝ) / (512 * M₁ ^ 2)) :
    (#Y : ℝ) ^ 2 * (#(A \ Y) : ℝ) ^ 2 / (2 * M₁ * (#A : ℝ)) ≤ (E[Y \ Y₀, A \ Y] : ℝ) := by
  by_cases hA0 : #A = 0
  · rw [card_eq_zero.1 hA0]; simp
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hA0)
  let Z := A \ Y
  have hMbound : (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 ≤ M₁ * (#A : ℝ) * (E[Y, Z] : ℝ) := by
    have h1 := card_pow_mul_le_disjointAddCommonEnergyRatio
      (disjoint_sdiff_self_right : Disjoint Y Z) (union_sdiff_of_subset hYA)
    exact h1.trans (by gcongr)
  have hcut : (E[Y, Z] : ℝ) ≤ (E[Y \ Y₀, Z] : ℝ) + 2 * (addEnergyFour Y Z Y₀ Z : ℝ) := by
    exact_mod_cast addEnergy_le_addEnergy_sdiff_add_two_mul_addEnergyFour Y Y₀ Z
  have hfour := addEnergyFour_le_card_mul_of_inter_vadd_le Y Z Y₀ hcov
  have hY₀_le_Y : (#Y₀ : ℝ) ≤ (#Y : ℝ) := by exact_mod_cast card_le_card hY₀Y
  have hfour_bound : 2 * M₁ * (#A : ℝ) * (2 * (addEnergyFour Y Z Y₀ Z : ℝ)) ≤
      (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 := by
    have h1 : 2 * (addEnergyFour Y Z Y₀ Z : ℝ) ≤
        2 * ((#Y : ℝ) * (#Z : ℝ) * ((#Y : ℝ) / (512 * M₁ ^ 2))) := by
      have : (#Y₀ : ℝ) / (512 * M₁ ^ 2) ≤ (#Y : ℝ) / (512 * M₁ ^ 2) :=
        div_le_div_of_nonneg_right hY₀_le_Y (by positivity)
      exact mul_le_mul_of_nonneg_left (hfour.trans (by gcongr)) (by norm_num)
    have h2 : (#A : ℝ) ≤ 64 * M₁ * (#Z : ℝ) := by
      linarith [(div_le_iff₀ (by positivity : 0 < 64 * M₁)).1 hZ_lb]
    calc 2 * M₁ * (#A : ℝ) * (2 * (addEnergyFour Y Z Y₀ Z : ℝ))
        ≤ 2 * M₁ * (64 * M₁ * (#Z : ℝ)) *
            (2 * ((#Y : ℝ) * (#Z : ℝ) * ((#Y : ℝ) / (512 * M₁ ^ 2)))) := by gcongr
      _ = (1 / 2 : ℝ) * ((#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2) := by field_simp [hM₁pos.ne']; ring
      _ ≤ (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 := by
          linarith [show 0 ≤ (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 by positivity]
  have hdiv : (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 ≤
      M₁ * (#A : ℝ) * (E[Y \ Y₀, Z] : ℝ) + (1 / 2 : ℝ) * (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ M₁ * (#A : ℝ))
    linarith
  have hfinal : (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 ≤ (E[Y \ Y₀, Z] : ℝ) * (2 * M₁ * (#A : ℝ)) := by
    linarith
  exact (div_le_iff₀ (by positivity)).2 hfinal

end GreedyAndEnergy

section Iteration

private lemma inv_one_add_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u)⁻¹ ≤ 1 - u / 2 := by
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith

private lemma one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ Real.exp (-(k : ℝ) * x) := by
  calc (1 - x) ^ k ≤ (Real.exp (-x)) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) k
    _ = Real.exp (-x) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
    _ = Real.exp (-(k : ℝ) * x) := by rw [← Real.exp_mul]; ring_nf

private lemma log_bound_contradiction {M₁ R m : ℝ} {k : ℕ} (hM₁ : 1 ≤ M₁) (hR : 0 < R)
    (hlogR : Real.log R ≤ m * max 1 (Real.log M₁))
    (hk_gt : 4 * m * M₁ ^ (1 / 3 : ℝ) * max 1 (Real.log M₁) < (k : ℝ))
    (hpow : (1 : ℝ) / R ≤ (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k) : False := by
  have hM₁pos : 0 < M₁ := by linarith
  have hc1 : (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ) ≤ 1 := by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hM₁ (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
  have hexp_pow := one_sub_pow_le_exp hc1 k
  have hexp_le : Real.exp ((k : ℝ) * ((1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ))) ≤ R := by
    rw [neg_mul, Real.exp_neg] at hexp_pow
    have h1 : (1 : ℝ) / R ≤ (Real.exp ((k : ℝ) * ((1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ))))⁻¹ :=
      hpow.trans hexp_pow
    rwa [one_div, inv_le_inv₀ hR (Real.exp_pos _)] at h1
  have hlog_le : (k : ℝ) * ((1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ≤ Real.log R := by
    rw [← Real.log_exp ((k : ℝ) * ((1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hmul : (k : ℝ) * ((1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) * (4 * M₁ ^ (1 / 3 : ℝ)) ≤
      m * max 1 (Real.log M₁) * (4 * M₁ ^ (1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (hlog_le.trans hlogR) (by positivity)
  have hcancel : M₁ ^ (-1 / 3 : ℝ) * M₁ ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hM₁pos, show (-1 / 3 : ℝ) + 1 / 3 = 0 by norm_num, Real.rpow_zero]
  have heq : (k : ℝ) * ((1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) * (4 * M₁ ^ (1 / 3 : ℝ)) = (k : ℝ) := by
    calc _ = (k : ℝ) * (M₁ ^ (-1 / 3 : ℝ) * M₁ ^ (1 / 3 : ℝ)) := by ring
      _ = (k : ℝ) := by rw [hcancel, mul_one]
  linarith

private lemma rpow_one_third_div_self {M₁ : ℝ} (hM₁ : 0 < M₁) :
    M₁ ^ (1 / 3 : ℝ) / M₁ = (M₁ ^ (-1 / 3 : ℝ)) ^ 2 := by
  nth_rw 2 [← Real.rpow_one M₁]
  rw [← Real.rpow_sub hM₁, ← Real.rpow_natCast, ← Real.rpow_mul hM₁.le]
  norm_num

private lemma step_energy_cut {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A Y₀ Y : Finset G} {M₁ : ℝ} (hA : A.Nonempty) (hM₁ : 1 ≤ M₁)
    (hM_le : disjointAddCommonEnergyRatio A ≤ M₁)
    (hY₀ : Y₀.Nonempty) (hY₀Y : Y₀ ⊆ Y) (hYA : Y ⊆ A)
    (hZ_lb : (#A : ℝ) / (64 * M₁) ≤ (#(A \ Y) : ℝ))
    (hcov : ∀ x : G, (#((A \ Y) ∩ (x +ᵥ Y₀)) : ℝ) ≤ (#Y₀ : ℝ) / (512 * M₁ ^ 2)) :
    ∃ (Y₁ X : Finset G) (Tstar : ℝ),
      Y ⊆ Y₁ ∧ Y₁ ⊆ A ∧ Y₁ ⊆ Y + insert (0 : G) X ∧
      1 ≤ Tstar ∧ Tstar ≤ 2 * M₁ * (#A : ℝ) / (#(A \ Y) : ℝ) ∧
      (#Y : ℝ) ^ 2 * (#(A \ Y) : ℝ) / (2 * M₁ * (#A : ℝ)) ≤ (#(Y \ Y₀) : ℝ) ^ 2 / Tstar ∧
      (#X : ℝ) ≤ 2 * Tstar * (#(A \ Y) : ℝ) / (#(Y \ Y₀) : ℝ) ∧
      (#(A \ Y₁) : ℝ) ≤ (1 - 1 / (4 * Tstar)) * (#(A \ Y) : ℝ) := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hM₁pos : 0 < M₁ := by linarith
  have hY₀pos : (0 : ℝ) < #Y₀ := Nat.cast_pos.2 hY₀.card_pos
  have hYpos : (0 : ℝ) < #Y := lt_of_lt_of_le hY₀pos (by exact_mod_cast card_le_card hY₀Y)
  let Z := A \ Y
  let Ystar := Y \ Y₀
  have hZpos : (0 : ℝ) < #Z := lt_of_lt_of_le (by positivity) hZ_lb
  have hEYZ := card_sq_mul_le_addEnergy_sdiff hM₁pos hM_le hY₀Y hYA hZ_lb hcov
  have hEpos : (0 : ℝ) < (E[Z, Ystar] : ℝ) := by
    rw [addEnergy_comm]; exact lt_of_lt_of_le (by positivity) hEYZ
  have hYstar_ne : Ystar.Nonempty := (addEnergy_pos_iff.1 (Nat.cast_pos.1 hEpos)).2
  have hYstar_pos : (0 : ℝ) < #Ystar := Nat.cast_pos.2 hYstar_ne.card_pos
  let Tstar : ℝ := (#Ystar : ℝ) ^ 2 * (#Z : ℝ) / (E[Z, Ystar] : ℝ)
  have hE_le : (E[Z, Ystar] : ℝ) ≤ (#Z : ℝ) * (#Ystar : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_le_card_mul_sq Z Ystar
  have hTstar_ge1 : 1 ≤ Tstar := (one_le_div hEpos).2 (by linarith)
  have hTstar_pos : 0 < Tstar := by linarith
  have hETstar : (#Z : ℝ) * (#Ystar : ℝ) ^ 2 / Tstar ≤ (E[Z, Ystar] : ℝ) := by
    have heq : (#Z : ℝ) * (#Ystar : ℝ) ^ 2 / Tstar = (E[Z, Ystar] : ℝ) := by
      dsimp [Tstar]; field_simp [hEpos.ne', hZpos.ne', hYstar_pos.ne']
    exact heq.le
  obtain ⟨X, -, hX_le, hX_cov⟩ :=
    exists_vadd_card_inter_ge_of_le_addEnergy hYstar_ne hTstar_pos hETstar
  have hEYZ_T : (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 / (2 * M₁ * (#A : ℝ)) ≤
      (#Ystar : ℝ) ^ 2 * (#Z : ℝ) / Tstar := by
    have heq : (#Ystar : ℝ) ^ 2 * (#Z : ℝ) / Tstar = (E[Ystar, Z] : ℝ) := by
      rw [addEnergy_comm Ystar Z]; dsimp [Tstar]; field_simp [hEpos.ne', hZpos.ne', hYstar_pos.ne']
    rwa [heq]
  have hYstar_le_Y : (#Ystar : ℝ) ≤ (#Y : ℝ) := by exact_mod_cast card_le_card sdiff_subset
  have hTstar_le : Tstar ≤ 2 * M₁ * (#A : ℝ) / (#Z : ℝ) := by
    have h1 : (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 / (2 * M₁ * (#A : ℝ)) ≤
        (#Y : ℝ) ^ 2 * (#Z : ℝ) / Tstar := hEYZ_T.trans (by gcongr)
    have h2 : (#Z : ℝ) / (2 * M₁ * (#A : ℝ)) ≤ 1 / Tstar := by
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (#Y : ℝ) ^ 2 * (#Z : ℝ))
      calc (#Y : ℝ) ^ 2 * (#Z : ℝ) * ((#Z : ℝ) / (2 * M₁ * (#A : ℝ)))
            = (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 / (2 * M₁ * (#A : ℝ)) := by ring
        _ ≤ (#Y : ℝ) ^ 2 * (#Z : ℝ) / Tstar := h1
        _ = (#Y : ℝ) ^ 2 * (#Z : ℝ) * (1 / Tstar) := by ring
    rw [div_le_div_iff₀ (by positivity) hTstar_pos, one_mul] at h2
    exact (le_div_iff₀ hZpos).2 (by linarith)
  have hY_div_T : (#Y : ℝ) ^ 2 * (#Z : ℝ) / (2 * M₁ * (#A : ℝ)) ≤ (#Ystar : ℝ) ^ 2 / Tstar := by
    refine le_of_mul_le_mul_right ?_ hZpos
    calc (#Y : ℝ) ^ 2 * (#Z : ℝ) / (2 * M₁ * (#A : ℝ)) * (#Z : ℝ)
          = (#Y : ℝ) ^ 2 * (#Z : ℝ) ^ 2 / (2 * M₁ * (#A : ℝ)) := by ring
      _ ≤ (#Ystar : ℝ) ^ 2 * (#Z : ℝ) / Tstar := hEYZ_T
      _ = (#Ystar : ℝ) ^ 2 / Tstar * (#Z : ℝ) := by ring
  let Y₁ := Y ∪ (Z ∩ (X + Ystar))
  have hY₁_sub_A : Y₁ ⊆ A := union_subset hYA (inter_subset_left.trans sdiff_subset)
  have hY₁_cov : Y₁ ⊆ Y + insert (0 : G) X := fun y hy ↦ by
    rcases mem_union.1 hy with hyY | hyZ
    · exact mem_add.2 ⟨y, hyY, 0, mem_insert_self 0 X, add_zero y⟩
    · obtain ⟨x, hxX, ystar, hystar, rfl⟩ := mem_add.1 (mem_inter.1 hyZ).2
      exact mem_add.2 ⟨ystar, sdiff_subset hystar, x, mem_insert_of_mem hxX, add_comm ystar x⟩
  have hZ₁_eq : A \ Y₁ = Z \ (Z ∩ (X + Ystar)) := by
    ext z; simp only [Y₁, Z, mem_sdiff, mem_union, mem_inter]; tauto
  have hZ₁_le : (#(A \ Y₁) : ℝ) ≤ (1 - 1 / (4 * Tstar)) * (#Z : ℝ) := by
    have hcard : (#(A \ Y₁) : ℝ) = (#Z : ℝ) - (#(Z ∩ (X + Ystar)) : ℝ) := by
      rw [hZ₁_eq]
      have h1 : (#(Z \ (Z ∩ (X + Ystar))) : ℝ) + (#(Z ∩ (X + Ystar)) : ℝ) = (#Z : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card inter_subset_left
      linarith
    have hX_cov' : (1 / (4 * Tstar)) * (#Z : ℝ) ≤ (#(Z ∩ (X + Ystar)) : ℝ) := by
      linarith [show (#Z : ℝ) / (4 * Tstar) = (1 / (4 * Tstar)) * (#Z : ℝ) by ring]
    linarith
  exact ⟨Y₁, X, Tstar, subset_union_left, hY₁_sub_A, hY₁_cov, hTstar_ge1, hTstar_le,
    hY_div_T, hX_le, hZ₁_le⟩

private lemma sdiff_card_le_of_lt_rpow {M₁ Tstar z₀ z z₁ : ℝ}
    (hM₁pos : 0 < M₁) (hTstar_ge1 : 1 ≤ Tstar) (hT_lt : Tstar < M₁ ^ (1 / 3 : ℝ))
    (hz₀_nonneg : 0 ≤ z₀) (hz_le : z ≤ z₀) (hz₁_le : z₁ ≤ (1 - 1 / (4 * Tstar)) * z) :
    z₁ ≤ (1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * z₀ := by
  have hTstar_pos : 0 < Tstar := by linarith
  have hT_nonneg : 0 ≤ 1 - 1 / (4 * Tstar) := by
    have : 1 / (4 * Tstar) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have hrec : (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ) ≤ 1 / (4 * Tstar) := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3) by ring, Real.rpow_neg hM₁pos.le]
    calc (1 / 4 : ℝ) * (M₁ ^ (1 / 3 : ℝ))⁻¹ = 1 / (4 * M₁ ^ (1 / 3 : ℝ)) := by ring
      _ ≤ 1 / (4 * Tstar) := by gcongr
  calc z₁ ≤ (1 - 1 / (4 * Tstar)) * z := hz₁_le
    _ ≤ (1 - 1 / (4 * Tstar)) * z₀ := mul_le_mul_of_nonneg_left hz_le hT_nonneg
    _ ≤ (1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * z₀ := by gcongr

private lemma phase_one_step {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A' Y₀ : Finset G} {M₁ : ℝ} (hA : A.Nonempty) (hM₁ : 1 ≤ M₁)
    (hM_le : disjointAddCommonEnergyRatio A ≤ M₁)
    (hA'Y₀ : A' ⊆ Y₀) (hY₀A : Y₀ ⊆ A)
    (hA'_lb : (#A : ℝ) / (144 * M₁) ≤ (#A' : ℝ)) :
    ∃ Y₁ U : Finset G,
      Y₀ ⊆ Y₁ ∧ Y₁ ⊆ A ∧ Y₁ ⊆ Y₀ + U ∧ (#U : ℝ) ≤ 2 ^ 27 * M₁ ^ 5 ∧
      ((#(A \ Y₁) : ℝ) < (#A : ℝ) / 2 ∨
        (#(A \ Y₁) : ℝ) / (#Y₁ : ℝ) ≤
          (1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * ((#(A \ Y₀) : ℝ) / (#Y₀ : ℝ))) := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hM₁pos : 0 < M₁ := by linarith
  have hA'pos : (0 : ℝ) < #A' := lt_of_lt_of_le (by positivity) hA'_lb
  have hY₀pos : (0 : ℝ) < #Y₀ := lt_of_lt_of_le hA'pos (by exact_mod_cast card_le_card hA'Y₀)
  have hY₀ne : Y₀.Nonempty := card_pos.1 (Nat.cast_pos.1 hY₀pos)
  obtain ⟨U_g, Y, hY₀Y, hYA, hYU, hU_g_le, hcov⟩ :=
    exists_greedy_vadd_cover hY₀A hY₀ne (T := 512 * M₁ ^ 2) (by positivity)
  have hA_div_Y₀ : (#A : ℝ) / (#Y₀ : ℝ) ≤ 144 * M₁ := by
    have h1 : (#A : ℝ) / (144 * M₁) ≤ (#Y₀ : ℝ) :=
      hA'_lb.trans (by exact_mod_cast card_le_card hA'Y₀)
    have h2 : (#A : ℝ) ≤ 144 * M₁ * (#Y₀ : ℝ) := by
      linarith [(div_le_iff₀ (by positivity : 0 < 144 * M₁)).1 h1]
    exact (div_le_iff₀ hY₀pos).2 (by linarith)
  have hU_g_bound : (#U_g : ℝ) ≤ 73729 * M₁ ^ 3 := by
    have h1 : 512 * M₁ ^ 2 * (#A : ℝ) / (#Y₀ : ℝ) ≤ 512 * M₁ ^ 2 * (144 * M₁) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hA_div_Y₀ (by positivity)
    linarith [one_le_pow₀ hM₁ (n := 3)]
  by_cases hZlt : (#(A \ Y) : ℝ) < (#A : ℝ) / 2
  · refine ⟨Y, U_g, hY₀Y, hYA, hYU, ?_, Or.inl hZlt⟩
    have hM_pow : M₁ ^ 3 ≤ M₁ ^ 5 := by
      calc M₁ ^ 3 = M₁ ^ 3 * 1 := (mul_one _).symm
        _ ≤ M₁ ^ 3 * M₁ ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hM₁) (by positivity)
        _ = M₁ ^ 5 := by ring
    nlinarith
  push Not at hZlt
  have hZ_64 : (#A : ℝ) / (64 * M₁) ≤ (#(A \ Y) : ℝ) :=
    (div_le_div_of_nonneg_left hApos.le (by norm_num) (by linarith)).trans hZlt
  obtain ⟨Y₁, X, Tstar, hYY₁, hY₁A, hY₁X, hTstar_ge1, hTstar_le, hY_div_T, hX_le, hZ₁_le⟩ :=
    step_energy_cut hA hM₁ hM_le hY₀ne hY₀Y hYA hZ_64 hcov
  have hTstar_pos : 0 < Tstar := by linarith
  have hZpos : (0 : ℝ) < #(A \ Y) := lt_of_lt_of_le (by positivity) hZlt
  have hYpos : (0 : ℝ) < #Y := lt_of_lt_of_le hY₀pos (by exact_mod_cast card_le_card hY₀Y)
  have hTstar_le4 : Tstar ≤ 4 * M₁ := by
    refine hTstar_le.trans ((div_le_iff₀ hZpos).2 ?_)
    calc 2 * M₁ * (#A : ℝ) = 4 * M₁ * ((#A : ℝ) / 2) := by ring
      _ ≤ 4 * M₁ * (#(A \ Y) : ℝ) := mul_le_mul_of_nonneg_left hZlt (by positivity)
  have hYstar_sq_lb : (Tstar / (4 * M₁)) * (#Y : ℝ) ^ 2 ≤ (#(Y \ Y₀) : ℝ) ^ 2 := by
    have hZ_div_A : 1 / (4 * M₁) ≤ (#(A \ Y) : ℝ) / (2 * M₁ * (#A : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * (2 * M₁ * (#A : ℝ)) = 4 * M₁ * ((#A : ℝ) / 2) := by ring
        _ ≤ 4 * M₁ * (#(A \ Y) : ℝ) := mul_le_mul_of_nonneg_left hZlt (by positivity)
        _ = (#(A \ Y) : ℝ) * (4 * M₁) := mul_comm _ _
    have h1 : (#Y : ℝ) ^ 2 / (4 * M₁) ≤ (#(Y \ Y₀) : ℝ) ^ 2 / Tstar := by
      calc (#Y : ℝ) ^ 2 / (4 * M₁) = (#Y : ℝ) ^ 2 * (1 / (4 * M₁)) := by ring
        _ ≤ (#Y : ℝ) ^ 2 * ((#(A \ Y) : ℝ) / (2 * M₁ * (#A : ℝ))) :=
            mul_le_mul_of_nonneg_left hZ_div_A (by positivity)
        _ = (#Y : ℝ) ^ 2 * (#(A \ Y) : ℝ) / (2 * M₁ * (#A : ℝ)) := by ring
        _ ≤ (#(Y \ Y₀) : ℝ) ^ 2 / Tstar := hY_div_T
    rw [div_le_div_iff₀ (by positivity) hTstar_pos] at h1
    calc (Tstar / (4 * M₁)) * (#Y : ℝ) ^ 2 = (#Y : ℝ) ^ 2 * Tstar / (4 * M₁) := by ring
      _ ≤ (#(Y \ Y₀) : ℝ) ^ 2 := (div_le_iff₀ (by positivity)).2 h1
  have hX_bound : (#X : ℝ) ≤ 1152 * M₁ ^ 2 := by
    have hZ_le_A : (#(A \ Y) : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card sdiff_subset
    have hA_div_Y : (#A : ℝ) / (#Y : ℝ) ≤ 144 * M₁ :=
      (div_le_div_of_nonneg_left hApos.le hY₀pos
        (by exact_mod_cast card_le_card hY₀Y)).trans hA_div_Y₀
    have hX_sq : (#X : ℝ) ^ 2 ≤ (1152 * M₁ ^ 2) ^ 2 := by
      calc (#X : ℝ) ^ 2 ≤ (2 * Tstar * (#(A \ Y) : ℝ) / (#(Y \ Y₀) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le 2
        _ = 4 * Tstar ^ 2 * (#(A \ Y) : ℝ) ^ 2 / (#(Y \ Y₀) : ℝ) ^ 2 := by ring
        _ ≤ 4 * Tstar ^ 2 * (#(A \ Y) : ℝ) ^ 2 / ((Tstar / (4 * M₁)) * (#Y : ℝ) ^ 2) := by gcongr
        _ = 16 * M₁ * Tstar * ((#(A \ Y) : ℝ) / (#Y : ℝ)) ^ 2 := by
            field_simp [hM₁pos.ne', hTstar_pos.ne', hYpos.ne']; ring
        _ ≤ 16 * M₁ * (4 * M₁) * ((#A : ℝ) / (#Y : ℝ)) ^ 2 := by gcongr
        _ ≤ 64 * M₁ ^ 2 * (144 * M₁) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hA_div_Y 2
            nlinarith [sq_nonneg M₁]
        _ = (1152 * M₁ ^ 2) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hX_sq
  let U := U_g + insert (0 : G) X
  have hY₀Y₁ : Y₀ ⊆ Y₁ := hY₀Y.trans hYY₁
  have hY₁U : Y₁ ⊆ Y₀ + U :=
    hY₁X.trans ((add_subset_add_right hYU).trans_eq (add_assoc Y₀ U_g (insert 0 X)))
  have hU_bound : (#U : ℝ) ≤ 2 ^ 27 * M₁ ^ 5 := by
    have hU_card : (#U : ℝ) ≤ (#U_g : ℝ) * ((#X : ℝ) + 1) := by
      exact_mod_cast (card_add_le.trans (Nat.mul_le_mul_left _ (card_insert_le 0 X)))
    have hX1 : (#X : ℝ) + 1 ≤ 1153 * M₁ ^ 2 := by linarith [one_le_pow₀ hM₁ (n := 2)]
    calc (#U : ℝ) ≤ (#U_g : ℝ) * ((#X : ℝ) + 1) := hU_card
      _ ≤ (73729 * M₁ ^ 3) * (1153 * M₁ ^ 2) := by gcongr
      _ = 85009537 * M₁ ^ 5 := by ring
      _ ≤ 2 ^ 27 * M₁ ^ 5 := by linarith [show (0 : ℝ) ≤ M₁ ^ 5 by positivity]
  have hY₀_le_Y₁ : (#Y₀ : ℝ) ≤ (#Y₁ : ℝ) := by exact_mod_cast card_le_card hY₀Y₁
  have hY_le_Y₁ : (#Y : ℝ) ≤ (#Y₁ : ℝ) := by exact_mod_cast card_le_card hYY₁
  have hY₁pos : (0 : ℝ) < (#Y₁ : ℝ) := lt_of_lt_of_le hY₀pos hY₀_le_Y₁
  have hZ_le_Z₀ : (#(A \ Y) : ℝ) ≤ (#(A \ Y₀) : ℝ) := by
    exact_mod_cast card_le_card (sdiff_subset_sdiff Subset.rfl hY₀Y)
  have hc_nonneg : 0 ≤ 1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ) := by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hM₁ (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
  have hcontr : (#(A \ Y₁) : ℝ) / (#Y₁ : ℝ) ≤
      (1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * ((#(A \ Y₀) : ℝ) / (#Y₀ : ℝ)) := by
    by_cases hT_r : M₁ ^ (1 / 3 : ℝ) ≤ Tstar
    · have hYstar_lb : (1 / 2 : ℝ) * M₁ ^ (-1 / 3 : ℝ) * (#Y₀ : ℝ) ≤ (#(Y \ Y₀) : ℝ) := by
        have hY₀_le_Y : (#Y₀ : ℝ) ≤ (#Y : ℝ) := by exact_mod_cast card_le_card hY₀Y
        have hsq : ((1 / 2 : ℝ) * M₁ ^ (-1 / 3 : ℝ) * (#Y₀ : ℝ)) ^ 2 ≤ (#(Y \ Y₀) : ℝ) ^ 2 := by
          calc ((1 / 2 : ℝ) * M₁ ^ (-1 / 3 : ℝ) * (#Y₀ : ℝ)) ^ 2
                = (1 / 4 : ℝ) * (M₁ ^ (-1 / 3 : ℝ)) ^ 2 * (#Y₀ : ℝ) ^ 2 := by ring
            _ = (M₁ ^ (1 / 3 : ℝ) / (4 * M₁)) * (#Y₀ : ℝ) ^ 2 := by
                rw [← rpow_one_third_div_self hM₁pos]; ring
            _ ≤ (Tstar / (4 * M₁)) * (#Y : ℝ) ^ 2 := by gcongr
            _ ≤ (#(Y \ Y₀) : ℝ) ^ 2 := hYstar_sq_lb
        exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) hsq
      have hY_sum : (#Y₀ : ℝ) + (#(Y \ Y₀) : ℝ) = (#Y : ℝ) := by
        exact_mod_cast (by rw [add_comm]; exact card_sdiff_add_card_eq_card hY₀Y)
      set u : ℝ := (1 / 2 : ℝ) * M₁ ^ (-1 / 3 : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 := by
        dsimp [u]
        linarith [Real.rpow_le_one_of_one_le_of_nonpos hM₁ (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
      have hY₁_lb : (1 + u) * (#Y₀ : ℝ) ≤ (#Y₁ : ℝ) := by linarith
      have hZ₁_le_Z₀ : (#(A \ Y₁) : ℝ) ≤ (#(A \ Y₀) : ℝ) := by
        exact_mod_cast card_le_card (sdiff_subset_sdiff Subset.rfl hY₀Y₁)
      have hinv := inv_one_add_le_one_sub_half hu0 hu1
      calc (#(A \ Y₁) : ℝ) / (#Y₁ : ℝ) ≤ (#(A \ Y₀) : ℝ) / ((1 + u) * (#Y₀ : ℝ)) := by gcongr
        _ = (1 + u)⁻¹ * ((#(A \ Y₀) : ℝ) / (#Y₀ : ℝ)) := by
            rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm _ (1 + u)⁻¹,
              mul_assoc, div_eq_mul_inv]
        _ ≤ (1 - u / 2) * ((#(A \ Y₀) : ℝ) / (#Y₀ : ℝ)) := by gcongr
        _ = (1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * ((#(A \ Y₀) : ℝ) / (#Y₀ : ℝ)) := by
            dsimp [u]; ring_nf
    · push Not at hT_r
      have hZ₁_le' := sdiff_card_le_of_lt_rpow hM₁pos hTstar_ge1 hT_r
        (Nat.cast_nonneg _) hZ_le_Z₀ hZ₁_le
      calc (#(A \ Y₁) : ℝ) / (#Y₁ : ℝ)
            ≤ ((1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * (#(A \ Y₀) : ℝ)) / (#Y₀ : ℝ) :=
              div_le_div₀ (by positivity) hZ₁_le' hY₀pos hY₀_le_Y₁
        _ = (1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * ((#(A \ Y₀) : ℝ) / (#Y₀ : ℝ)) := by ring
  exact ⟨Y₁, U, hY₀Y₁, hY₁A, hY₁U, hU_bound, Or.inr hcontr⟩

private lemma greedy_iter {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A Y₀ : Finset G} (hY₀A : Y₀ ⊆ A) (stop : Finset G → Prop) (Φ : Finset G → ℝ) {B c : ℝ}
    (hB : 1 ≤ B) (hc : 0 ≤ c)
    (hstep : ∀ Y : Finset G, Y₀ ⊆ Y → Y ⊆ A → ¬ stop Y →
      ∃ Y' U_step : Finset G,
        Y ⊆ Y' ∧ Y' ⊆ A ∧ Y' ⊆ Y + U_step ∧ (#U_step : ℝ) ≤ B ∧
        (stop Y' ∨ Φ Y' ≤ c * Φ Y)) :
    ∀ k : ℕ, ∃ Y U : Finset G,
      Y₀ ⊆ Y ∧ Y ⊆ A ∧ Y ⊆ Y₀ + U ∧ (#U : ℝ) ≤ B ^ k ∧ (stop Y ∨ Φ Y ≤ c ^ k * Φ Y₀) := by
  intro k
  induction k with
  | zero =>
    refine ⟨Y₀, {0}, Subset.rfl, hY₀A,
      fun a ha ↦ mem_add.2 ⟨a, ha, 0, mem_singleton_self 0, add_zero a⟩, by simp, Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨Y_k, U_k, hY₀Y_k, hY_kA, hY_kU, hU_k_le, hcase⟩ := ih
    have hU_succ : (#U_k : ℝ) ≤ B ^ (k + 1) := by
      calc (#U_k : ℝ) ≤ B ^ k * 1 := by simpa using hU_k_le
        _ ≤ B ^ k * B := mul_le_mul_of_nonneg_left hB (by positivity)
        _ = B ^ (k + 1) := (pow_succ _ _).symm
    rcases hcase with hstop | hratio
    · exact ⟨Y_k, U_k, hY₀Y_k, hY_kA, hY_kU, hU_succ, Or.inl hstop⟩
    · by_cases hstop_k : stop Y_k
      · exact ⟨Y_k, U_k, hY₀Y_k, hY_kA, hY_kU, hU_succ, Or.inl hstop_k⟩
      · obtain ⟨Y', U_step, hY_kY', hY'A, hY'U, hU_step_le, hstep'⟩ :=
          hstep Y_k hY₀Y_k hY_kA hstop_k
        refine ⟨Y', U_k + U_step, hY₀Y_k.trans hY_kY', hY'A,
          hY'U.trans ((add_subset_add_right hY_kU).trans_eq (add_assoc Y₀ U_k U_step)), ?_, ?_⟩
        · have hcard : (#(U_k + U_step) : ℝ) ≤ (#U_k : ℝ) * (#U_step : ℝ) := by
            exact_mod_cast card_add_le
          calc (#(U_k + U_step) : ℝ) ≤ (#U_k : ℝ) * (#U_step : ℝ) := hcard
            _ ≤ B ^ k * B := by gcongr
            _ = B ^ (k + 1) := (pow_succ _ _).symm
        · rcases hstep' with hstop' | hratio'
          · exact Or.inl hstop'
          · refine Or.inr ?_
            calc Φ Y' ≤ c * Φ Y_k := hratio'
              _ ≤ c * (c ^ k * Φ Y₀) := mul_le_mul_of_nonneg_left hratio hc
              _ = c ^ (k + 1) * Φ Y₀ := by rw [pow_succ']; ring

private lemma phase_one_finish {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A' : Finset G} {M₁ : ℝ} (hA : A.Nonempty) (hM₁ : 1 ≤ M₁)
    (hM_le : disjointAddCommonEnergyRatio A ≤ M₁) (hA'A : A' ⊆ A)
    (hA'_lb : (#A : ℝ) / (144 * M₁) ≤ (#A' : ℝ)) :
    let k₁ := ⌊28 * M₁ ^ (1 / 3 : ℝ) * max 1 (Real.log M₁)⌋₊ + 1
    ∃ Y₁ U₁ : Finset G,
      A' ⊆ Y₁ ∧ Y₁ ⊆ A ∧ Y₁ ⊆ A' + U₁ ∧
      (#U₁ : ℝ) ≤ (2 ^ 27 * M₁ ^ 5) ^ k₁ ∧ (#(A \ Y₁) : ℝ) < (#A : ℝ) / 2 := by
  let L := max 1 (Real.log M₁)
  let k₁ := ⌊28 * M₁ ^ (1 / 3 : ℝ) * L⌋₊ + 1
  have hc_nonneg : 0 ≤ 1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ) := by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hM₁ (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
  have hB : 1 ≤ 2 ^ 27 * M₁ ^ 5 := by linarith [one_le_pow₀ hM₁ (n := 5)]
  obtain ⟨Y₁, U₁, hA'Y₁, hY₁A, hY₁U, hU₁_le, hcase⟩ := greedy_iter hA'A
    (fun Y ↦ (#(A \ Y) : ℝ) < (#A : ℝ) / 2) (fun Y ↦ (#(A \ Y) : ℝ) / (#Y : ℝ)) hB hc_nonneg
    (fun Y hA'Y hYA _ ↦ phase_one_step hA hM₁ hM_le hA'Y hYA hA'_lb) k₁
  refine ⟨Y₁, U₁, hA'Y₁, hY₁A, hY₁U, hU₁_le, ?_⟩
  rcases hcase with hlt | hratio
  · exact hlt
  by_contra! hZge
  have hM₁pos : 0 < M₁ := by linarith
  have hY₁_le_A : (#Y₁ : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card hY₁A
  have hA'pos : (0 : ℝ) < #A' := lt_of_lt_of_le (by positivity) hA'_lb
  have hY₁pos : (0 : ℝ) < #Y₁ := lt_of_lt_of_le hA'pos (by exact_mod_cast card_le_card hA'Y₁)
  have hratio_lb : (1 / 2 : ℝ) ≤ (#(A \ Y₁) : ℝ) / (#Y₁ : ℝ) := (le_div_iff₀ hY₁pos).2 (by linarith)
  have hinit_ub : (#(A \ A') : ℝ) / (#A' : ℝ) ≤ 144 * M₁ := by
    have hsub : (#(A \ A') : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card sdiff_subset
    have hmul : (#A : ℝ) ≤ 144 * M₁ * (#A' : ℝ) := by
      linarith [(div_le_iff₀ (by positivity : 0 < 144 * M₁)).1 hA'_lb]
    exact (div_le_div_of_nonneg_right hsub hA'pos.le).trans ((div_le_iff₀ hA'pos).2 (by linarith))
  have hcomb : (1 / 2 : ℝ) ≤ (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₁ * (144 * M₁) :=
    hratio_lb.trans (hratio.trans (mul_le_mul_of_nonneg_left hinit_ub (pow_nonneg hc_nonneg k₁)))
  have hpow : (1 : ℝ) / (288 * M₁) ≤ (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₁ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlog288 : Real.log (288 * M₁) ≤ 7 * L := by
    rw [Real.log_mul (by norm_num) hM₁pos.ne']
    have hlog_lt : Real.log 288 < 6 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (288 : ℝ) < (2.7 : ℝ) ^ 6 := by norm_num
        _ < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
        _ = Real.exp 6 := Real.exp_one_pow 6
    linarith [le_max_left 1 (Real.log M₁), le_max_right 1 (Real.log M₁)]
  have hk₁_gt : 4 * 7 * M₁ ^ (1 / 3 : ℝ) * L < (k₁ : ℝ) := by
    dsimp [k₁]; push_cast; linarith [Nat.lt_floor_add_one (28 * M₁ ^ (1 / 3 : ℝ) * L)]
  exact log_bound_contradiction hM₁ (by positivity) hlog288 hk₁_gt hpow

private lemma phase_two_step {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A Y₀ : Finset G} {M₁ : ℝ} (hA : A.Nonempty) (hM₁ : 1 ≤ M₁)
    (hM_le : disjointAddCommonEnergyRatio A ≤ M₁)
    (hY₀A : Y₀ ⊆ A) (hY₀_lb : (#A : ℝ) / 2 ≤ (#Y₀ : ℝ)) :
    ∃ Y₁ U : Finset G,
      Y₀ ⊆ Y₁ ∧ Y₁ ⊆ A ∧ Y₁ ⊆ Y₀ + U ∧ (#U : ℝ) ≤ 2 ^ 15 * M₁ ^ 3 ∧
      ((#(A \ Y₁) : ℝ) < (#A : ℝ) / (64 * M₁) ∨
        (#(A \ Y₁) : ℝ) ≤ (1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * (#(A \ Y₀) : ℝ)) := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hM₁pos : 0 < M₁ := by linarith
  have hY₀pos : (0 : ℝ) < #Y₀ := lt_of_lt_of_le (by positivity) hY₀_lb
  have hY₀ne : Y₀.Nonempty := card_pos.1 (Nat.cast_pos.1 hY₀pos)
  obtain ⟨U_g, Y, hY₀Y, hYA, hYU, hU_g_le, hcov⟩ :=
    exists_greedy_vadd_cover hY₀A hY₀ne (T := 512 * M₁ ^ 2) (by positivity)
  have hA_div_Y₀ : (#A : ℝ) / (#Y₀ : ℝ) ≤ 2 := (div_le_iff₀ hY₀pos).2 (by linarith)
  have hU_g_bound : (#U_g : ℝ) ≤ 1025 * M₁ ^ 2 := by
    have h1 : 512 * M₁ ^ 2 * (#A : ℝ) / (#Y₀ : ℝ) ≤ 512 * M₁ ^ 2 * 2 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hA_div_Y₀ (by positivity)
    linarith [one_le_pow₀ hM₁ (n := 2)]
  by_cases hZlt : (#(A \ Y) : ℝ) < (#A : ℝ) / (64 * M₁)
  · refine ⟨Y, U_g, hY₀Y, hYA, hYU, ?_, Or.inl hZlt⟩
    have hM_pow : M₁ ^ 2 ≤ M₁ ^ 3 := by
      calc M₁ ^ 2 = M₁ ^ 2 * 1 := (mul_one _).symm
        _ ≤ M₁ ^ 2 * M₁ := mul_le_mul_of_nonneg_left hM₁ (by positivity)
        _ = M₁ ^ 3 := by ring
    nlinarith
  push Not at hZlt
  obtain ⟨Y₁, X, Tstar, hYY₁, hY₁A, hY₁X, hTstar_ge1, hTstar_le, hY_div_T, hX_le, hZ₁_le⟩ :=
    step_energy_cut hA hM₁ hM_le hY₀ne hY₀Y hYA hZlt hcov
  have hTstar_pos : 0 < Tstar := by linarith
  have hZpos : (0 : ℝ) < #(A \ Y) := lt_of_lt_of_le (by positivity) hZlt
  have hYstar_sq_lb : Tstar * (#A : ℝ) * (#(A \ Y) : ℝ) / (8 * M₁) ≤ (#(Y \ Y₀) : ℝ) ^ 2 := by
    have hY_lb : (#A : ℝ) / 2 ≤ (#Y : ℝ) := hY₀_lb.trans (by exact_mod_cast card_le_card hY₀Y)
    have hY_sq : (#A : ℝ) ^ 2 / 4 ≤ (#Y : ℝ) ^ 2 := by
      linarith [pow_le_pow_left₀ (by positivity) hY_lb 2]
    have h1 : (#A : ℝ) * (#(A \ Y) : ℝ) / (8 * M₁) ≤ (#(Y \ Y₀) : ℝ) ^ 2 / Tstar := by
      calc (#A : ℝ) * (#(A \ Y) : ℝ) / (8 * M₁)
            = ((#A : ℝ) ^ 2 / 4) * (#(A \ Y) : ℝ) / (2 * M₁ * (#A : ℝ)) := by
              field_simp [hApos.ne', hM₁pos.ne']; ring
        _ ≤ (#Y : ℝ) ^ 2 * (#(A \ Y) : ℝ) / (2 * M₁ * (#A : ℝ)) := by gcongr
        _ ≤ (#(Y \ Y₀) : ℝ) ^ 2 / Tstar := hY_div_T
    calc Tstar * (#A : ℝ) * (#(A \ Y) : ℝ) / (8 * M₁)
          = (#A : ℝ) * (#(A \ Y) : ℝ) / (8 * M₁) * Tstar := by ring
      _ ≤ (#(Y \ Y₀) : ℝ) ^ 2 / Tstar * Tstar := mul_le_mul_of_nonneg_right h1 hTstar_pos.le
      _ = (#(Y \ Y₀) : ℝ) ^ 2 := by field_simp [hTstar_pos.ne']
  have hX_bound : (#X : ℝ) ≤ 8 * M₁ := by
    have hTZ_le : Tstar * (#(A \ Y) : ℝ) / (#A : ℝ) ≤ 2 * M₁ :=
      (div_le_iff₀ hApos).2 (by linarith [(le_div_iff₀ hZpos).1 hTstar_le])
    have hX_sq : (#X : ℝ) ^ 2 ≤ (8 * M₁) ^ 2 := by
      calc (#X : ℝ) ^ 2 ≤ (2 * Tstar * (#(A \ Y) : ℝ) / (#(Y \ Y₀) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le 2
        _ = 4 * Tstar ^ 2 * (#(A \ Y) : ℝ) ^ 2 / (#(Y \ Y₀) : ℝ) ^ 2 := by ring
        _ ≤ 4 * Tstar ^ 2 * (#(A \ Y) : ℝ) ^ 2 /
              (Tstar * (#A : ℝ) * (#(A \ Y) : ℝ) / (8 * M₁)) := by gcongr
        _ = 32 * M₁ * (Tstar * (#(A \ Y) : ℝ) / (#A : ℝ)) := by
            field_simp [hM₁pos.ne', hTstar_pos.ne', hApos.ne', hZpos.ne']; ring
        _ ≤ 32 * M₁ * (2 * M₁) := mul_le_mul_of_nonneg_left hTZ_le (by positivity)
        _ = (8 * M₁) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hX_sq
  let U := U_g + insert (0 : G) X
  have hY₀Y₁ : Y₀ ⊆ Y₁ := hY₀Y.trans hYY₁
  have hY₁U : Y₁ ⊆ Y₀ + U :=
    hY₁X.trans ((add_subset_add_right hYU).trans_eq (add_assoc Y₀ U_g (insert 0 X)))
  have hU_bound : (#U : ℝ) ≤ 2 ^ 15 * M₁ ^ 3 := by
    have hU_card : (#U : ℝ) ≤ (#U_g : ℝ) * ((#X : ℝ) + 1) := by
      exact_mod_cast (card_add_le.trans (Nat.mul_le_mul_left _ (card_insert_le 0 X)))
    have hX1 : (#X : ℝ) + 1 ≤ 9 * M₁ := by linarith
    calc (#U : ℝ) ≤ (#U_g : ℝ) * ((#X : ℝ) + 1) := hU_card
      _ ≤ (1025 * M₁ ^ 2) * (9 * M₁) := by gcongr
      _ = 9225 * M₁ ^ 3 := by ring
      _ ≤ 2 ^ 15 * M₁ ^ 3 := by linarith [show (0 : ℝ) ≤ M₁ ^ 3 by positivity]
  have hZ_le_Z₀ : (#(A \ Y) : ℝ) ≤ (#(A \ Y₀) : ℝ) := by
    exact_mod_cast card_le_card (sdiff_subset_sdiff Subset.rfl hY₀Y)
  have hcontr : (#(A \ Y₁) : ℝ) ≤ (1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * (#(A \ Y₀) : ℝ) := by
    by_cases hT_r : M₁ ^ (1 / 3 : ℝ) ≤ Tstar
    · have hZ₀_half : 2 * (#(A \ Y) : ℝ) ≤ (#A : ℝ) := by
        have hpart : (#(A \ Y₀) : ℝ) + (#Y₀ : ℝ) = (#A : ℝ) := by
          exact_mod_cast card_sdiff_add_card_eq_card hY₀A
        linarith
      have hYstar_lb :
          (1 / 2 : ℝ) * M₁ ^ (-1 / 3 : ℝ) * (#(A \ Y) : ℝ) ≤ (#(Y \ Y₀) : ℝ) := by
        have hsq : ((1 / 2 : ℝ) * M₁ ^ (-1 / 3 : ℝ) * (#(A \ Y) : ℝ)) ^ 2 ≤
            (#(Y \ Y₀) : ℝ) ^ 2 := by
          calc ((1 / 2 : ℝ) * M₁ ^ (-1 / 3 : ℝ) * (#(A \ Y) : ℝ)) ^ 2
                = (1 / 4 : ℝ) * (M₁ ^ (-1 / 3 : ℝ)) ^ 2 * (#(A \ Y) : ℝ) ^ 2 := by ring
            _ = M₁ ^ (1 / 3 : ℝ) / (4 * M₁) * (#(A \ Y) : ℝ) ^ 2 := by
                rw [← rpow_one_third_div_self hM₁pos]; ring
            _ = M₁ ^ (1 / 3 : ℝ) * (2 * (#(A \ Y) : ℝ)) * (#(A \ Y) : ℝ) / (8 * M₁) := by ring
            _ ≤ Tstar * (#A : ℝ) * (#(A \ Y) : ℝ) / (8 * M₁) := by gcongr
            _ ≤ (#(Y \ Y₀) : ℝ) ^ 2 := hYstar_sq_lb
        exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) hsq
      have hZ_sum : (#(A \ Y) : ℝ) + (#(Y \ Y₀) : ℝ) = (#(A \ Y₀) : ℝ) := by
        have h1 := card_sdiff_add_card_eq_card hYA
        have h2 := card_sdiff_add_card_eq_card hY₀Y
        have h3 := card_sdiff_add_card_eq_card hY₀A
        exact_mod_cast (by omega : #(A \ Y) + #(Y \ Y₀) = #(A \ Y₀))
      set u : ℝ := (1 / 2 : ℝ) * M₁ ^ (-1 / 3 : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 := by
        dsimp [u]
        linarith [Real.rpow_le_one_of_one_le_of_nonpos hM₁ (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
      have hZ₁_le_Z' : (#(A \ Y₁) : ℝ) ≤ (#(A \ Y) : ℝ) := by
        exact_mod_cast card_le_card (sdiff_subset_sdiff Subset.rfl hYY₁)
      have hinv := inv_one_add_le_one_sub_half hu0 hu1
      calc (#(A \ Y₁) : ℝ) ≤ (#(A \ Y) : ℝ) := hZ₁_le_Z'
        _ ≤ (#(A \ Y₀) : ℝ) / (1 + u) := (le_div_iff₀ (by linarith)).2 (by linarith)
        _ = (1 + u)⁻¹ * (#(A \ Y₀) : ℝ) := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ (1 - u / 2) * (#(A \ Y₀) : ℝ) := by gcongr
        _ = (1 - (1 / 4) * M₁ ^ (-1 / 3 : ℝ)) * (#(A \ Y₀) : ℝ) := by dsimp [u]; ring_nf
    · push Not at hT_r
      exact sdiff_card_le_of_lt_rpow hM₁pos hTstar_ge1 hT_r
        (Nat.cast_nonneg _) hZ_le_Z₀ hZ₁_le
  exact ⟨Y₁, U, hY₀Y₁, hY₁A, hY₁U, hU_bound, Or.inr hcontr⟩

private lemma phase_two_finish {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A Y₁ : Finset G} {M₁ : ℝ} (hA : A.Nonempty) (hM₁ : 1 ≤ M₁)
    (hM_le : disjointAddCommonEnergyRatio A ≤ M₁) (hY₁A : Y₁ ⊆ A)
    (hZ₁_lt : (#(A \ Y₁) : ℝ) < (#A : ℝ) / 2) :
    let k₂ := ⌊20 * M₁ ^ (1 / 3 : ℝ) * max 1 (Real.log M₁)⌋₊ + 1
    ∃ Y₂ U₂ : Finset G,
      Y₁ ⊆ Y₂ ∧ Y₂ ⊆ A ∧ Y₂ ⊆ Y₁ + U₂ ∧
      (#U₂ : ℝ) ≤ (2 ^ 15 * M₁ ^ 3) ^ k₂ ∧ (#(A \ Y₂) : ℝ) < (#A : ℝ) / (64 * M₁) := by
  let L := max 1 (Real.log M₁)
  let k₂ := ⌊20 * M₁ ^ (1 / 3 : ℝ) * L⌋₊ + 1
  have hY₁_lb : (#A : ℝ) / 2 ≤ (#Y₁ : ℝ) := by
    have hpart : (#(A \ Y₁) : ℝ) + (#Y₁ : ℝ) = (#A : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hY₁A
    linarith
  have hc_nonneg : 0 ≤ 1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ) := by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hM₁ (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
  have hB : 1 ≤ 2 ^ 15 * M₁ ^ 3 := by linarith [one_le_pow₀ hM₁ (n := 3)]
  obtain ⟨Y₂, U₂, hY₁Y₂, hY₂A, hY₂U, hU₂_le, hcase⟩ := greedy_iter hY₁A
    (fun Y ↦ (#(A \ Y) : ℝ) < (#A : ℝ) / (64 * M₁)) (fun Y ↦ (#(A \ Y) : ℝ)) hB hc_nonneg
    (fun Y hY₁Y hYA _ ↦
      phase_two_step hA hM₁ hM_le hYA (hY₁_lb.trans (by exact_mod_cast card_le_card hY₁Y))) k₂
  refine ⟨Y₂, U₂, hY₁Y₂, hY₂A, hY₂U, hU₂_le, ?_⟩
  rcases hcase with hlt | hratio
  · exact hlt
  by_contra! hZ₂_lb
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hM₁pos : 0 < M₁ := by linarith
  have hpow_nn : 0 ≤ (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₂ := pow_nonneg hc_nonneg k₂
  have hcomb : (#A : ℝ) / (64 * M₁) <
      (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₂ * ((#A : ℝ) / 2) := by
    by_cases hpow0 : (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₂ = 0
    · rw [hpow0, zero_mul] at hratio
      linarith [show (0 : ℝ) < (#A : ℝ) / (64 * M₁) by positivity]
    have hpow_pos : 0 < (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₂ :=
      lt_of_le_of_ne hpow_nn (Ne.symm hpow0)
    exact hZ₂_lb.trans_lt (hratio.trans_lt (mul_lt_mul_of_pos_left hZ₁_lt hpow_pos))
  have hpow : (1 : ℝ) / (32 * M₁) ≤ (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₂ := by
    have h2 : (#A : ℝ) * (1 / (32 * M₁)) <
        (#A : ℝ) * (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₂ := by
      have hmul2 := mul_lt_mul_of_pos_right hcomb zero_lt_two
      calc (#A : ℝ) * (1 / (32 * M₁)) = (#A : ℝ) / (64 * M₁) * 2 := by ring
        _ < (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₂ * ((#A : ℝ) / 2) * 2 := hmul2
        _ = (#A : ℝ) * (1 - (1 / 4 : ℝ) * M₁ ^ (-1 / 3 : ℝ)) ^ k₂ := by ring
    exact (lt_of_mul_lt_mul_left h2 hApos.le).le
  have hlog32 : Real.log (32 * M₁) ≤ 5 * L := by
    rw [Real.log_mul (by norm_num) hM₁pos.ne']
    have hlog_lt : Real.log 32 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (32 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
        _ = Real.exp 4 := Real.exp_one_pow 4
    linarith [le_max_left 1 (Real.log M₁), le_max_right 1 (Real.log M₁)]
  have hk₂_gt : 4 * 5 * M₁ ^ (1 / 3 : ℝ) * L < (k₂ : ℝ) := by
    dsimp [k₂]; push_cast; linarith [Nat.lt_floor_add_one (20 * M₁ ^ (1 / 3 : ℝ) * L)]
  exact log_bound_contradiction hM₁ (by positivity) hlog32 hk₂_gt hpow

end Iteration

section MainTheorem

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le n
    _ = Real.exp n := Real.exp_one_pow n

private lemma pow_le_exp_mul_log {x : ℝ} (hx : 0 < x) (L : ℝ) (hL : Real.log x ≤ L) (n : ℕ) :
    x ^ n ≤ Real.exp (n * L) := by
  calc x ^ n = (Real.exp (Real.log x)) ^ n := by rw [Real.exp_log hx]
    _ = Real.exp (Real.log x) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ = Real.exp (n * Real.log x) := by rw [← Real.exp_mul, mul_comm]
    _ ≤ Real.exp (n * L) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg n))

private lemma doubling_exp_bound {M M₁ : ℝ} (hM_half : (1 / 2 : ℝ) ≤ M) (hM_le : M ≤ M₁)
    (hM₁_le : M₁ ≤ 2 * M) (hM₁ : 1 ≤ M₁) :
    let L := max 1 (Real.log M₁)
    let k₁ := ⌊28 * M₁ ^ (1 / 3 : ℝ) * L⌋₊ + 1
    let k₂ := ⌊20 * M₁ ^ (1 / 3 : ℝ) * L⌋₊ + 1
    let Kfin : ℝ :=
      (4096 * (36 * M₁) ^ 4) ^ 2 * (2 ^ 27 * M₁ ^ 5) ^ (2 * k₁) * (2 ^ 15 * M₁ ^ 3) ^ (2 * k₂)
    1024 * Kfin ^ 4 * M ^ 2 ≤ Real.exp (2 ^ 15 * M ^ (1 / 3 : ℝ) * L ^ 2) := by
  intro L k₁ k₂ Kfin
  have hMpos : 0 < M := by linarith
  have hM₁pos : 0 < M₁ := by linarith
  have hL1 : 1 ≤ L := le_max_left 1 (Real.log M₁)
  have hLM₁ : Real.log M₁ ≤ L := le_max_right 1 (Real.log M₁)
  have hXr_ge1 : 1 ≤ M₁ ^ (1 / 3 : ℝ) * L :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM₁ (by norm_num)) hL1
  have hk₁_le : (k₁ : ℝ) ≤ 29 * (M₁ ^ (1 / 3 : ℝ) * L) := by
    have hfl : (⌊28 * M₁ ^ (1 / 3 : ℝ) * L⌋₊ : ℝ) ≤ 28 * M₁ ^ (1 / 3 : ℝ) * L :=
      Nat.floor_le (by positivity)
    dsimp [k₁]; push_cast; linarith
  have hk₂_le : (k₂ : ℝ) ≤ 21 * (M₁ ^ (1 / 3 : ℝ) * L) := by
    have hfl : (⌊20 * M₁ ^ (1 / 3 : ℝ) * L⌋₊ : ℝ) ≤ 20 * M₁ ^ (1 / 3 : ℝ) * L :=
      Nat.floor_le (by positivity)
    dsimp [k₂]; push_cast; linarith
  have h36 : (4096 * (36 * M₁) ^ 4 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 288 * M₁ ^ 32 := by
    calc (4096 * (36 * M₁) ^ 4 : ℝ) ^ 8
          = ((2 : ℝ) ^ 12 * 36 ^ 4) ^ 8 * M₁ ^ 32 := by
            rw [mul_pow, mul_pow, show (4096 : ℝ) = (2 : ℝ) ^ 12 by norm_num]; ring
      _ ≤ ((2 : ℝ) ^ 12 * ((2 : ℝ) ^ 6) ^ 4) ^ 8 * M₁ ^ 32 := by gcongr; norm_num
      _ = (2 : ℝ) ^ 288 * M₁ ^ 32 := by
          rw [← pow_mul, ← pow_add, ← pow_mul]
  have hKfin_expand : 1024 * Kfin ^ 4 * M ^ 2 ≤
      ((2 : ℝ) ^ 298 * M₁ ^ 34) * (2 ^ 27 * M₁ ^ 5) ^ (8 * k₁) * (2 ^ 15 * M₁ ^ 3) ^ (8 * k₂) := by
    have hM2 : M ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ hMpos.le hM_le 2
    have h4096 : 1024 * (4096 * (36 * M₁) ^ 4 : ℝ) ^ 8 * M₁ ^ 2 ≤ (2 : ℝ) ^ 298 * M₁ ^ 34 := by
      have h2pow : (2 : ℝ) ^ 10 * (2 : ℝ) ^ 288 = (2 : ℝ) ^ 298 := by rw [← pow_add]
      have hMpow : M₁ ^ 32 * M₁ ^ 2 = M₁ ^ 34 := by ring
      calc 1024 * (4096 * (36 * M₁) ^ 4 : ℝ) ^ 8 * M₁ ^ 2
            ≤ (2 : ℝ) ^ 10 * ((2 : ℝ) ^ 288 * M₁ ^ 32) * M₁ ^ 2 := by
              rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num]; gcongr
        _ = (2 : ℝ) ^ 298 * M₁ ^ 34 := by
            rw [← mul_assoc ((2 : ℝ) ^ 10), mul_assoc ((2 : ℝ) ^ 10 * (2 : ℝ) ^ 288),
              h2pow, hMpow]
    have hKeq : 1024 * Kfin ^ 4 * M ^ 2 =
        (1024 * (4096 * (36 * M₁) ^ 4) ^ 8 * M ^ 2) *
          (2 ^ 27 * M₁ ^ 5) ^ (8 * k₁) * (2 ^ 15 * M₁ ^ 3) ^ (8 * k₂) := by
      dsimp [Kfin]
      generalize (4096 * (36 * M₁) ^ 4 : ℝ) = cA
      generalize (2 ^ 27 * M₁ ^ 5 : ℝ) = cB
      generalize (2 ^ 15 * M₁ ^ 3 : ℝ) = cC
      simp only [mul_pow, ← pow_mul]
      rw [show 2 * 4 = 8 by norm_num, show 2 * k₁ * 4 = 8 * k₁ by ring,
        show 2 * k₂ * 4 = 8 * k₂ by ring]
      ring
    rw [hKeq]
    have h1024_le : 1024 * (4096 * (36 * M₁) ^ 4) ^ 8 * M ^ 2 ≤ (2 : ℝ) ^ 298 * M₁ ^ 34 :=
      (by gcongr : 1024 * (4096 * (36 * M₁) ^ 4) ^ 8 * M ^ 2 ≤
        1024 * (4096 * (36 * M₁) ^ 4) ^ 8 * M₁ ^ 2).trans h4096
    gcongr
  have hL_sq : L ≤ M₁ ^ (1 / 3 : ℝ) * L ^ 2 := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ (M₁ ^ (1 / 3 : ℝ) * L) * L := mul_le_mul_of_nonneg_right hXr_ge1 (by positivity)
      _ = M₁ ^ (1 / 3 : ℝ) * L ^ 2 := by ring
  have h1_le_sq : 1 ≤ M₁ ^ (1 / 3 : ℝ) * L ^ 2 := hL1.trans hL_sq
  have hf1 : (2 : ℝ) ^ 298 * M₁ ^ 34 ≤ Real.exp (332 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) := by
    have h1 := mul_le_mul (two_pow_le_exp 298) (pow_le_exp_mul_log hM₁pos L hLM₁ 34)
      (by positivity) (by positivity)
    rw [← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    calc ((298 : ℕ) : ℝ) + ((34 : ℕ) : ℝ) * L
          = 298 * 1 + 34 * L := by norm_num
      _ ≤ 298 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2) + 34 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2) := by gcongr
      _ = 332 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2) := by ring
  have hf2 : (2 ^ 27 * M₁ ^ 5) ^ (8 * k₁) ≤ Real.exp (7424 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) := by
    have hbase : (2 : ℝ) ^ 27 * M₁ ^ 5 ≤ Real.exp (32 * L) := by
      have h1 := mul_le_mul (two_pow_le_exp 27) (pow_le_exp_mul_log hM₁pos L hLM₁ 5)
        (by positivity) (by positivity)
      rw [← Real.exp_add] at h1
      refine h1.trans (Real.exp_le_exp.2 ?_)
      simp only [Nat.cast_ofNat]; linarith
    calc (2 ^ 27 * M₁ ^ 5) ^ (8 * k₁) ≤ (Real.exp (32 * L)) ^ (8 * k₁) :=
          pow_le_pow_left₀ (by positivity) hbase (8 * k₁)
      _ = Real.exp (32 * L) ^ ((8 * k₁ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = Real.exp (((8 * k₁ : ℕ) : ℝ) * (32 * L)) := by rw [← Real.exp_mul, mul_comm]
      _ ≤ Real.exp (7424 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) := by
          refine Real.exp_le_exp.2 ?_; push_cast
          calc (8 : ℝ) * (k₁ : ℝ) * (32 * L)
                ≤ 8 * (29 * (M₁ ^ (1 / 3 : ℝ) * L)) * (32 * L) := by gcongr
            _ = 7424 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2) := by ring
  have hf3 : (2 ^ 15 * M₁ ^ 3) ^ (8 * k₂) ≤ Real.exp (3024 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) := by
    have hbase : (2 : ℝ) ^ 15 * M₁ ^ 3 ≤ Real.exp (18 * L) := by
      have h1 := mul_le_mul (two_pow_le_exp 15) (pow_le_exp_mul_log hM₁pos L hLM₁ 3)
        (by positivity) (by positivity)
      rw [← Real.exp_add] at h1
      refine h1.trans (Real.exp_le_exp.2 ?_)
      simp only [Nat.cast_ofNat]; linarith
    calc (2 ^ 15 * M₁ ^ 3) ^ (8 * k₂) ≤ (Real.exp (18 * L)) ^ (8 * k₂) :=
          pow_le_pow_left₀ (by positivity) hbase (8 * k₂)
      _ = Real.exp (18 * L) ^ ((8 * k₂ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = Real.exp (((8 * k₂ : ℕ) : ℝ) * (18 * L)) := by rw [← Real.exp_mul, mul_comm]
      _ ≤ Real.exp (3024 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) := by
          refine Real.exp_le_exp.2 ?_; push_cast
          calc (8 : ℝ) * (k₂ : ℝ) * (18 * L)
                ≤ 8 * (21 * (M₁ ^ (1 / 3 : ℝ) * L)) * (18 * L) := by gcongr
            _ = 3024 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2) := by ring
  have hexp_M₁ : ((2 : ℝ) ^ 298 * M₁ ^ 34) * (2 ^ 27 * M₁ ^ 5) ^ (8 * k₁) *
      (2 ^ 15 * M₁ ^ 3) ^ (8 * k₂) ≤ Real.exp (10780 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) := by
    calc ((2 : ℝ) ^ 298 * M₁ ^ 34) * (2 ^ 27 * M₁ ^ 5) ^ (8 * k₁) * (2 ^ 15 * M₁ ^ 3) ^ (8 * k₂)
          ≤ Real.exp (332 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) *
              Real.exp (7424 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) *
              Real.exp (3024 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) := by gcongr
      _ = Real.exp (10780 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hM₁_rpow_le : M₁ ^ (1 / 3 : ℝ) ≤ 2 * M ^ (1 / 3 : ℝ) := by
    have h2_le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc M₁ ^ (1 / 3 : ℝ) ≤ (2 * M) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hM₁pos.le hM₁_le (by norm_num)
      _ = (2 : ℝ) ^ (1 / 3 : ℝ) * M ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hMpos.le
      _ ≤ 2 * M ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right h2_le (by positivity)
  have hexp_final : Real.exp (10780 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)) ≤
      Real.exp (2 ^ 15 * M ^ (1 / 3 : ℝ) * L ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
    calc 10780 * (M₁ ^ (1 / 3 : ℝ) * L ^ 2)
          ≤ 10780 * ((2 * M ^ (1 / 3 : ℝ)) * L ^ 2) := by gcongr
      _ = 21560 * (M ^ (1 / 3 : ℝ) * L ^ 2) := by ring
      _ ≤ 2 ^ 15 * (M ^ (1 / 3 : ℝ) * L ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 ^ 15 * M ^ (1 / 3 : ℝ) * L ^ 2 := by ring
  exact hKfin_expand.trans (hexp_M₁.trans hexp_final)

/-- Subexponential bound on the doubling constant `σ[A]` in terms of the disjoint common
additive energy ratio `M := disjointAddCommonEnergyRatio A`:
`(σ[A] : ℝ) ≤ Real.exp (2 ^ 15 * M ^ (1 / 3 : ℝ) * (max 1 (Real.log M)) ^ 2)`. -/
theorem addConst_le_exp_disjointAddCommonEnergyRatio
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    (σ[A] : ℝ) ≤
      Real.exp (2 ^ 15 * (disjointAddCommonEnergyRatio A) ^ (1 / 3 : ℝ) *
        (max 1 (Real.log (disjointAddCommonEnergyRatio A))) ^ 2) := by
  by_cases hA0 : #A = 0
  · rw [card_eq_zero.1 hA0, addConst_empty_left, NNRat.cast_zero]
    exact (Real.exp_pos _).le
  by_cases hA1 : #A = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.1 hA1
    rw [disjointAddCommonEnergyRatio_singleton, Real.zero_rpow (by norm_num)]
    simp only [mul_zero, zero_mul, Real.exp_zero, cast_addConst, singleton_add_singleton,
      card_singleton, Nat.cast_one, div_one, le_refl]
  have hA2 : 2 ≤ #A := by omega
  have hA : A.Nonempty := card_pos.1 (by omega)
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  let M : ℝ := disjointAddCommonEnergyRatio A
  have hM_half : (1 / 2 : ℝ) ≤ M := half_le_disjointAddCommonEnergyRatio hA2
  have hMpos : 0 < M := by linarith
  let M₁ : ℝ := max 1 M
  have hM₁ : 1 ≤ M₁ := le_max_left 1 M
  have hM_le : M ≤ M₁ := le_max_right 1 M
  have hM₁_le : M₁ ≤ 2 * M := max_le (by linarith) (by linarith)
  let L : ℝ := max 1 (Real.log M₁)
  have hL_eq : L = max 1 (Real.log M) := by
    by_cases hM_gt : 1 < M
    · dsimp [L, M₁]; rw [max_eq_right hM_gt.le]
    · push Not at hM_gt
      have hlog_M : Real.log M ≤ 0 := Real.log_nonpos hMpos.le hM_gt
      dsimp [L, M₁]
      rw [max_eq_left hM_gt, Real.log_one, max_eq_left (by norm_num), max_eq_left (by linarith)]
  obtain ⟨A₁, hA₁A, hA₁card⟩ := exists_subset_card_eq (Nat.div_le_self #A 2)
  let A₂ := A \ A₁
  have hA₁_lb : (#A : ℝ) ≤ 3 * (#A₁ : ℝ) := by
    exact_mod_cast (by omega : #A ≤ 3 * (#A / 2)).trans (by rw [hA₁card])
  have hA₂_lb : (#A : ℝ) ≤ 2 * (#A₂ : ℝ) := by
    have hpart := card_sdiff_add_card_eq_card hA₁A
    exact_mod_cast (by dsimp [A₂]; omega : #A ≤ 2 * #A₂)
  have hEA_lb : (#A : ℝ) ^ 3 / (36 * M₁) ≤ (E[A] : ℝ) := by
    have hdisj := card_pow_mul_le_disjointAddCommonEnergyRatio
      (disjoint_sdiff_self_right : Disjoint A₁ A₂) (union_sdiff_of_subset hA₁A)
    have hE_r : (E[A₁, A₂] : ℝ) ≤ (E[A] : ℝ) := by
      exact_mod_cast addEnergy_mono hA₁A sdiff_subset
    have h1 : ((#A : ℝ) / 3) ^ 2 ≤ (#A₁ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((#A : ℝ) / 2) ^ 2 ≤ (#A₂ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hEA4 : (#A : ℝ) ^ 4 ≤ 36 * M₁ * (#A : ℝ) * (E[A] : ℝ) := by
      calc (#A : ℝ) ^ 4 = 36 * (((#A : ℝ) / 3) ^ 2 * ((#A : ℝ) / 2) ^ 2) := by ring
        _ ≤ 36 * ((#A₁ : ℝ) ^ 2 * (#A₂ : ℝ) ^ 2) := by gcongr
        _ ≤ 36 * (M * (#A : ℝ) * (E[A₁, A₂] : ℝ)) := mul_le_mul_of_nonneg_left hdisj (by norm_num)
        _ ≤ 36 * (M₁ * (#A : ℝ) * (E[A] : ℝ)) := by gcongr
        _ = 36 * M₁ * (#A : ℝ) * (E[A] : ℝ) := by ring
    have hEA3 : (#A : ℝ) ^ 3 ≤ 36 * M₁ * (E[A] : ℝ) :=
      le_of_mul_le_mul_left (by nlinarith) hApos
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  obtain ⟨A', hA'A, hA'_lb_raw, hA'A'_ub⟩ :=
    schoen_balog_szemeredi_gowers_add (by linarith : 1 ≤ 36 * M₁) hA hEA_lb
  have hA'_lb : (#A : ℝ) / (144 * M₁) ≤ (#A' : ℝ) := by
    rwa [show 4 * (36 * M₁) = 144 * M₁ by ring] at hA'_lb_raw
  obtain ⟨Y₁, U₁, hA'Y₁, hY₁A, hY₁U, hU₁_le, hZ₁_lt⟩ :=
    phase_one_finish hA hM₁ hM_le hA'A hA'_lb
  obtain ⟨Y₂, U₂, hY₁Y₂, hY₂A, hY₂U, hU₂_le, hZ₂_lt⟩ :=
    phase_two_finish hA hM₁ hM_le hY₁A hZ₁_lt
  let k₁ : ℕ := ⌊28 * M₁ ^ (1 / 3 : ℝ) * L⌋₊ + 1
  let k₂ : ℕ := ⌊20 * M₁ ^ (1 / 3 : ℝ) * L⌋₊ + 1
  have hY₂_cov : Y₂ ⊆ A' + (U₁ + U₂) :=
    hY₂U.trans ((add_subset_add_right hY₁U).trans_eq (add_assoc A' U₁ U₂))
  let Kfin : ℝ :=
    (4096 * (36 * M₁) ^ 4) ^ 2 * (2 ^ 27 * M₁ ^ 5) ^ (2 * k₁) * (2 ^ 15 * M₁ ^ 3) ^ (2 * k₂)
  have hY₂_doub : (#(Y₂ + Y₂) : ℝ) ≤ Kfin * (#Y₂ : ℝ) := by
    have hsub_add : Y₂ + Y₂ ⊆ (A' + A') + ((U₁ + U₂) + (U₁ + U₂)) :=
      (add_subset_add hY₂_cov hY₂_cov).trans_eq (add_add_add_comm A' (U₁ + U₂) A' (U₁ + U₂))
    have hcard_add : (#(Y₂ + Y₂) : ℝ) ≤
        (#(A' + A') : ℝ) * (#U₁ : ℝ) ^ 2 * (#U₂ : ℝ) ^ 2 := by
      have hnat : #(Y₂ + Y₂) ≤ #(A' + A') * #U₁ ^ 2 * #U₂ ^ 2 := by
        calc #(Y₂ + Y₂) ≤ #((A' + A') + ((U₁ + U₂) + (U₁ + U₂))) := card_le_card hsub_add
          _ ≤ #(A' + A') * #((U₁ + U₂) + (U₁ + U₂)) := card_add_le
          _ ≤ #(A' + A') * (#(U₁ + U₂) * #(U₁ + U₂)) := Nat.mul_le_mul_left _ card_add_le
          _ ≤ #(A' + A') * ((#U₁ * #U₂) * (#U₁ * #U₂)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul card_add_le card_add_le)
          _ = #(A' + A') * #U₁ ^ 2 * #U₂ ^ 2 := by ring
      exact_mod_cast hnat
    have hU₁_sq : (#U₁ : ℝ) ^ 2 ≤ (2 ^ 27 * M₁ ^ 5) ^ (2 * k₁) := by
      calc (#U₁ : ℝ) ^ 2 ≤ ((2 ^ 27 * M₁ ^ 5) ^ k₁) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hU₁_le 2
        _ = (2 ^ 27 * M₁ ^ 5) ^ (2 * k₁) := by rw [← pow_mul, mul_comm k₁ 2]
    have hU₂_sq : (#U₂ : ℝ) ^ 2 ≤ (2 ^ 15 * M₁ ^ 3) ^ (2 * k₂) := by
      calc (#U₂ : ℝ) ^ 2 ≤ ((2 ^ 15 * M₁ ^ 3) ^ k₂) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hU₂_le 2
        _ = (2 ^ 15 * M₁ ^ 3) ^ (2 * k₂) := by rw [← pow_mul, mul_comm k₂ 2]
    have hA'Y₂ : (#A' : ℝ) ≤ (#Y₂ : ℝ) := by exact_mod_cast card_le_card (hA'Y₁.trans hY₁Y₂)
    calc (#(Y₂ + Y₂) : ℝ) ≤ (#(A' + A') : ℝ) * (#U₁ : ℝ) ^ 2 * (#U₂ : ℝ) ^ 2 := hcard_add
      _ ≤ ((4096 * (36 * M₁) ^ 4) ^ 2 * (#A' : ℝ)) *
            (2 ^ 27 * M₁ ^ 5) ^ (2 * k₁) * (2 ^ 15 * M₁ ^ 3) ^ (2 * k₂) := by gcongr
      _ = Kfin * (#A' : ℝ) := by dsimp [Kfin]; ring
      _ ≤ Kfin * (#Y₂ : ℝ) := mul_le_mul_of_nonneg_left hA'Y₂ (by positivity)
  have hY₂_size : (1 - (64 * M)⁻¹) * (#A : ℝ) ≤ (#Y₂ : ℝ) := by
    have hpart : (#(A \ Y₂) : ℝ) + (#Y₂ : ℝ) = (#A : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hY₂A
    have hinv_le : (64 * M₁)⁻¹ ≤ (64 * M)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have hZ₂_M : (#(A \ Y₂) : ℝ) ≤ (64 * M)⁻¹ * (#A : ℝ) := by
      calc (#(A \ Y₂) : ℝ) ≤ (#A : ℝ) / (64 * M₁) := hZ₂_lt.le
        _ = (64 * M₁)⁻¹ * (#A : ℝ) := by ring
        _ ≤ (64 * M)⁻¹ * (#A : ℝ) := mul_le_mul_of_nonneg_right hinv_le hApos.le
    linarith
  have hσ_ub : (σ[A] : ℝ) ≤ 1024 * Kfin ^ 4 * M ^ 2 := by
    rw [cast_addConst]
    exact (div_le_iff₀ hApos).2 (card_add_self_le_of_subset_addConst hA1 hY₂A hY₂_doub hY₂_size)
  have hexp := doubling_exp_bound hM_half hM_le hM₁_le hM₁
  dsimp only at hexp
  change 1024 * Kfin ^ 4 * M ^ 2 ≤ Real.exp (2 ^ 15 * M ^ (1 / 3 : ℝ) * L ^ 2) at hexp
  rw [hL_eq] at hexp
  exact hσ_ub.trans hexp

/-- Existential-constant form of
`Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio`. -/
theorem addConst_le_exp_disjointAddCommonEnergyRatio_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G),
      (σ[A] : ℝ) ≤
        Real.exp (C * (disjointAddCommonEnergyRatio A) ^ (1 / 3 : ℝ) *
          (max 1 (Real.log (disjointAddCommonEnergyRatio A))) ^ 2) :=
  ⟨2 ^ 15, by norm_num, fun A ↦ addConst_le_exp_disjointAddCommonEnergyRatio A⟩

/-- Unshifted `Real.log` subexponential bound on `σ[A]` when
`Real.exp 1 ≤ disjointAddCommonEnergyRatio A`. -/
theorem addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (hM : Real.exp 1 ≤ disjointAddCommonEnergyRatio A) :
    (σ[A] : ℝ) ≤
      Real.exp (2 ^ 15 * (disjointAddCommonEnergyRatio A) ^ (1 / 3 : ℝ) *
        (Real.log (disjointAddCommonEnergyRatio A)) ^ 2) := by
  have hlog : 1 ≤ Real.log (disjointAddCommonEnergyRatio A) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM
  simpa only [max_eq_right hlog] using addConst_le_exp_disjointAddCommonEnergyRatio A

/-- Existential-constant unshifted `Real.log` bound when
`Real.exp 1 ≤ disjointAddCommonEnergyRatio A`. -/
theorem addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G},
      Real.exp 1 ≤ disjointAddCommonEnergyRatio A →
        (σ[A] : ℝ) ≤
          Real.exp (C * (disjointAddCommonEnergyRatio A) ^ (1 / 3 : ℝ) *
            (Real.log (disjointAddCommonEnergyRatio A)) ^ 2) :=
  ⟨2 ^ 15, by norm_num, fun hM ↦ addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le hM⟩

end MainTheorem

section ErrataAndWitnesses

/-- Source erratum counterexample on `ℤ`: for the 4-element Sidon set `A = {0, 1, 3, 7}`,
`disjointAddCommonEnergyRatio A = 1`, so `(Real.log 1) ^ 2 = 0` and
`Real.exp (C * M ^ (1 / 3) * (Real.log M) ^ 2) = 1 < 5 / 2 = σ[A]` for every `C : ℝ`. -/
theorem erratum_main_sidon_four (C : ℝ) :
    let A : Finset ℤ := {0, 1, 3, 7}
    disjointAddCommonEnergyRatio A = 1 ∧
      Real.exp (C * (disjointAddCommonEnergyRatio A) ^ (1 / 3 : ℝ) *
        (Real.log (disjointAddCommonEnergyRatio A)) ^ 2) < (σ[A] : ℝ) := by
  let A : Finset ℤ := {0, 1, 3, 7}
  have hA4 : #A = 4 := by decide
  have hM_le : disjointAddCommonEnergyRatio A ≤ 1 := by
    rw [disjointAddCommonEnergyRatio_le_iff]
    intro X Y hXY hU
    by_cases hX0 : #X = 0
    · simp [card_eq_zero.1 hX0]
    by_cases hY0 : #Y = 0
    · simp [card_eq_zero.1 hY0]
    have hsum : (#X : ℝ) + (#Y : ℝ) = 4 := by
      exact_mod_cast (by rw [← card_union_of_disjoint hXY, hU, hA4] : #X + #Y = 4)
    have hprod_le : (#X : ℝ) * (#Y : ℝ) ≤ 4 := by
      nlinarith [sq_nonneg ((#X : ℝ) - (#Y : ℝ))]
    have hE_ge : (#X : ℝ) * (#Y : ℝ) ≤ (E[X, Y] : ℝ) := by exact_mod_cast le_addEnergy
    have hXpos : (0 : ℝ) < #X := Nat.cast_pos.2 (Nat.pos_of_ne_zero hX0)
    have hYpos : (0 : ℝ) < #Y := Nat.cast_pos.2 (Nat.pos_of_ne_zero hY0)
    have hEpos : (0 : ℝ) < E[X, Y] := lt_of_lt_of_le (mul_pos hXpos hYpos) hE_ge
    rw [hA4, Nat.cast_ofNat, div_le_one (by positivity)]
    calc (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 = ((#X : ℝ) * (#Y : ℝ)) * ((#X : ℝ) * (#Y : ℝ)) := by ring
      _ ≤ 4 * (E[X, Y] : ℝ) := mul_le_mul hprod_le hE_ge (by positivity) (by norm_num)
  have hM_ge : 1 ≤ disjointAddCommonEnergyRatio A := by
    let X : Finset ℤ := {0, 1}
    let Y : Finset ℤ := {3, 7}
    have hdiv := div_le_disjointAddCommonEnergyRatio (by decide : Disjoint X Y)
      (by decide : X ∪ Y = A)
    rw [show #X = 2 by decide, show #Y = 2 by decide, hA4, show E[X, Y] = 4 by decide] at hdiv
    norm_num at hdiv; exact hdiv
  have hM_eq : disjointAddCommonEnergyRatio A = 1 := le_antisymm hM_le hM_ge
  refine ⟨hM_eq, ?_⟩
  rw [hM_eq, Real.log_one, cast_addConst, hA4, show #(A + A) = 10 by decide]
  norm_num

/-- Non-vacuous witness on `A = {0, 1, 2} : Finset ℤ` (`2 ≤ #A`, `M = 2 / 3 < 1`) for
`Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio`. -/
theorem addConst_le_exp_disjointAddCommonEnergyRatio_witness_int :
    let A : Finset ℤ := {0, 1, 2}
    2 ≤ #A ∧ disjointAddCommonEnergyRatio A = 2 / 3 ∧
      (σ[A] : ℝ) ≤
        Real.exp (2 ^ 15 * (disjointAddCommonEnergyRatio A) ^ (1 / 3 : ℝ) *
          (max 1 (Real.log (disjointAddCommonEnergyRatio A))) ^ 2) :=
  ⟨by decide, disjointAddCommonEnergyRatio_zero_one_two_int,
    addConst_le_exp_disjointAddCommonEnergyRatio {0, 1, 2}⟩

private lemma two_pow_add_two_pow_inj {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : (2 : ℤ) ^ a + (2 : ℤ) ^ b = (2 : ℤ) ^ c + (2 : ℤ) ^ d) : a = c ∧ b = d := by
  wlog hac : a ≤ c generalizing a b c d
  · have hca : c ≤ a := le_of_not_ge hac
    obtain ⟨hc, hd⟩ := this hcd hab heq.symm hca
    exact ⟨hc.symm, hd.symm⟩
  have hnat : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d := by exact_mod_cast heq
  obtain rfl | hlt := eq_or_lt_of_le hac
  · exact ⟨rfl, Nat.pow_right_injective (by norm_num) (by omega : 2 ^ b = 2 ^ d)⟩
  · exfalso
    have hdiv1 : 2 ^ (a + 1) ∣ 2 ^ c + 2 ^ d :=
      dvd_add (Nat.pow_dvd_pow 2 hlt) (Nat.pow_dvd_pow 2 (hlt.trans hcd))
    have hdiv3 : 2 ^ (a + 1) ∣ 2 ^ a :=
      (Nat.dvd_add_left (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hab))).1 (hnat ▸ hdiv1)
    have hle : 2 ^ (a + 1) ≤ 2 ^ a := Nat.le_of_dvd (by positivity) hdiv3
    have : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self a)
    omega

/-- Non-vacuous witness on `ℤ` with `Real.exp 1 ≤ disjointAddCommonEnergyRatio A`: taking
`A = {2 ^ 0, ..., 2 ^ 11}`, we have `#A = 12` and `3 ≤ disjointAddCommonEnergyRatio A`. -/
theorem addConst_le_exp_disjointAddCommonEnergyRatio_exp_witness_int :
    let A : Finset ℤ := (range 12).image (fun k : ℕ ↦ (2 : ℤ) ^ k)
    #A = 12 ∧ Real.exp 1 ≤ disjointAddCommonEnergyRatio A ∧
      (σ[A] : ℝ) ≤
        Real.exp (2 ^ 15 * (disjointAddCommonEnergyRatio A) ^ (1 / 3 : ℝ) *
          (Real.log (disjointAddCommonEnergyRatio A)) ^ 2) := by
  let f : ℕ → ℤ := fun k ↦ (2 : ℤ) ^ k
  have hf_inj : Function.Injective f := fun a b h ↦ by
    dsimp [f] at h
    have hnat : (2 : ℕ) ^ a = 2 ^ b := by exact_mod_cast h
    exact Nat.pow_right_injective (by norm_num) hnat
  let A : Finset ℤ := (range 12).image f
  let X : Finset ℤ := (range 6).image f
  let Y : Finset ℤ := ((range 12) \ range 6).image f
  have hA12 : #A = 12 := by rw [card_image_of_injective _ hf_inj, card_range]
  have hX6 : #X = 6 := by rw [card_image_of_injective _ hf_inj, card_range]
  have hY6 : #Y = 6 := by
    rw [card_image_of_injective _ hf_inj]
    have := card_sdiff_add_card_eq_card (range_mono (by norm_num) : range 6 ⊆ range 12)
    rw [card_range, card_range] at this; omega
  have hXY_disj : Disjoint X Y := by
    rw [disjoint_left]; intro z hzX hzY
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hzX
    obtain ⟨b, hb, hb_eq⟩ := mem_image.1 hzY
    have hab : a = b := hf_inj hb_eq.symm
    subst hab
    exact (mem_sdiff.1 hb).2 ha
  have hXY_union : X ∪ Y = A := by
    rw [← image_union, union_sdiff_of_subset (range_mono (by norm_num))]
  have hcard_add : #(X + Y) = #X * #Y := by
    have heq : X + Y = (X ×ˢ Y).image fun p ↦ p.1 + p.2 := by
      ext z; simp only [mem_add, mem_image, mem_product]
      exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨(x, y), ⟨hx, hy⟩, h⟩,
        fun ⟨p, hp, h⟩ ↦ ⟨p.1, hp.1, p.2, hp.2, h⟩⟩
    rw [heq, ← card_product]
    refine card_image_of_injOn ?_
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hsum
    rw [mem_coe, mem_product] at h₁ h₂
    obtain ⟨a₁, ha₁, rfl⟩ := mem_image.1 h₁.1
    obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 h₁.2
    obtain ⟨a₂, ha₂, rfl⟩ := mem_image.1 h₂.1
    obtain ⟨b₂, hb₂, rfl⟩ := mem_image.1 h₂.2
    rw [mem_range] at ha₁ ha₂
    rw [mem_sdiff, mem_range, mem_range, not_lt] at hb₁ hb₂
    obtain ⟨rfl, rfl⟩ := two_pow_add_two_pow_inj (ha₁.trans_le hb₁.2)
      (ha₂.trans_le hb₂.2) hsum
    rfl
  have hE_eq : E[X, Y] = #X * #Y := addEnergy_eq_card_mul_of_card_add_eq hcard_add
  have hM_ge3 : 3 ≤ disjointAddCommonEnergyRatio A := by
    have hdiv := div_le_disjointAddCommonEnergyRatio hXY_disj hXY_union
    rw [hE_eq, hX6, hY6, hA12] at hdiv; norm_num at hdiv; exact hdiv
  have hM_exp : Real.exp 1 ≤ disjointAddCommonEnergyRatio A :=
    Real.exp_one_lt_three.le.trans hM_ge3
  exact ⟨hA12, hM_exp, addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le hM_exp⟩

end ErrataAndWitnesses

end Papers.arxiv_2502_20702
