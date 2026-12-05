/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrityunjoy Charan, Jaban Meher, and Siddhi
   Pathak, "Variant of Ramanujan polynomials and a conjecture of Maji & Sarkar",
   arXiv:2507.12080 (v1), https://arxiv.org/abs/2507.12080. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12080.RealZeros

import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_2507_12080.RealZeroBounds
import Papers.arxiv_2507_12080.UnitCircleSignChanges

/-!
# Unit-Circle Zeros, Simplicity, and Real-Zero Classification for Ramanujan Polynomials

This module completes the formalization of Charan, Meher, and Pathak's proof of the
Maji–Sarkar conjecture (`On_Maji-Sarkar_conjecture.tex`,
arXiv:2507.12080). Combining the trigonometric unit-circle zero lower bound for `k ≥ 3` with
the canonical real roots `alphaZero` and `betaZero`, degree counting, and algebraic closure of `ℂ`,
it proves that every zero of `ramanujanVariantPoly k ℓ` (`k ≥ 1`, `ℓ ≥ 1`) other than
`alphaZero k ℓ` and `(alphaZero k ℓ)⁻¹` lies on the unit circle and that all zeros are simple. It
also deduces the corresponding unit-circle and simplicity theorems for `monicEvenCounterpart k ℓ`
and the unsigned variant `ramanujanVariantTildePoly k ℓ`, the exact parity-dependent real-zero
classification and largest-real-zero characterization for both `ramanujanVariantPoly k ℓ` and
`monicEvenCounterpart k ℓ`, the Murty–Smyth–Wang theorem for `classicalRamanujanPoly k`, and
concrete non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2507_12080.MajiSarkarConjecture`,
  `Papers.arxiv_2507_12080.MajiSarkarConjecture_def`,
  `Papers.arxiv_2507_12080.majiSarkarConjecture_holds`: statement and unconditional proof of the
  Maji–Sarkar conjecture for all `k ≥ 1` and `ℓ ≥ 1`.
* `Papers.arxiv_2507_12080.unit_circle_and_separable_ramanujanVariantPoly`,
  `Papers.arxiv_2507_12080.separable_ramanujanVariantPoly`,
  `Papers.arxiv_2507_12080.card_complex_roots_ramanujanVariantPoly`,
  `Papers.arxiv_2507_12080.card_unitCircle_roots_ramanujanVariantPoly`: full zero-location and
  simplicity characterization for `ramanujanVariantPoly k ℓ`.
* `Papers.arxiv_2507_12080.unit_circle_and_separable_monicEvenCounterpart`,
  `Papers.arxiv_2507_12080.separable_monicEvenCounterpart`,
  `Papers.arxiv_2507_12080.card_unitCircle_roots_monicEvenCounterpart`,
  `Papers.arxiv_2507_12080.unit_circle_and_separable_ramanujanVariantTildePoly`,
  `Papers.arxiv_2507_12080.nonreal_unit_circle_ramanujanVariantTildePoly`: unit-circle and
  simplicity consequences for `monicEvenCounterpart k ℓ` and `ramanujanVariantTildePoly k ℓ`.
* `Papers.arxiv_2507_12080.eval_neg_one_ramanujanVariantPoly_pos_of_even`,
  `Papers.arxiv_2507_12080.eval_neg_one_ramanujanVariantPoly_ne_zero_of_odd`,
  `Papers.arxiv_2507_12080.isRoot_real_ramanujanVariantPoly_iff_of_odd_k`,
  `Papers.arxiv_2507_12080.isRoot_real_ramanujanVariantPoly_iff_of_even_odd`,
  `Papers.arxiv_2507_12080.isRoot_real_ramanujanVariantPoly_iff_of_even_even`,
  `Papers.arxiv_2507_12080.card_roots_real_ramanujanVariantPoly_of_odd_k`,
  `Papers.arxiv_2507_12080.card_roots_real_ramanujanVariantPoly_of_even_odd`,
  `Papers.arxiv_2507_12080.card_roots_real_ramanujanVariantPoly_of_even_even`,
  `Papers.arxiv_2507_12080.isRoot_real_monicEvenCounterpart_iff_of_odd_k`,
  `Papers.arxiv_2507_12080.card_roots_monicEvenCounterpart_of_odd_k`,
  `Papers.arxiv_2507_12080.isRoot_real_monicEvenCounterpart_iff_of_even_even`,
  `Papers.arxiv_2507_12080.card_roots_monicEvenCounterpart_of_even_even`: exact real-zero
  classifications and simplicity across all parities.
* `Papers.arxiv_2507_12080.existsUnique_gt_one_isRoot_monicEvenCounterpart`,
  `Papers.arxiv_2507_12080.betaZero_eq_of_isRoot`,
  `Papers.arxiv_2507_12080.le_betaZero_of_isRoot`,
  `Papers.arxiv_2507_12080.isGreatest_real_roots_monicEvenCounterpart`,
  `Papers.arxiv_2507_12080.existsUnique_gt_one_isRoot_ramanujanVariantPoly`,
  `Papers.arxiv_2507_12080.alphaZero_eq_of_isRoot`,
  `Papers.arxiv_2507_12080.le_alphaZero_of_isRoot`,
  `Papers.arxiv_2507_12080.isGreatest_real_roots_ramanujanVariantPoly`,
  `Papers.arxiv_2507_12080.inv_alphaZero_le_of_isRoot_of_pos`,
  `Papers.arxiv_2507_12080.inv_alphaZero_le_of_isRoot`: canonical uniqueness in `(1, ∞)` and
  largest/smallest-positive real-root characterizations for `betaZero` and `alphaZero`.
* `Papers.arxiv_2507_12080.classicalRamanujanPoly_zero`,
  `Papers.arxiv_2507_12080.murty_smyth_wang_zero`,
  `Papers.arxiv_2507_12080.murty_smyth_wang_nonreal_zeros`,
  `Papers.arxiv_2507_12080.murty_smyth_wang_real_zeros`,
  `Papers.arxiv_2507_12080.murty_smyth_wang`: Murty–Smyth–Wang theorem for
  `classicalRamanujanPoly k`.
* `Papers.arxiv_2507_12080.exists_nonreal_unitCircle_root_ramanujanVariantPoly`,
  `Papers.arxiv_2507_12080.ramanujanVariantPoly_one_one`,
  `Papers.arxiv_2507_12080.alphaZero_one_one`,
  `Papers.arxiv_2507_12080.ramanujanVariantPoly_three_one`,
  `Papers.arxiv_2507_12080.alphaZero_three_one`,
  `Papers.arxiv_2507_12080.witness_nonreal_unitCircle_three_one`: non-vacuity and concrete
  witnesses.

## Source correspondence

* `On_Maji-Sarkar_conjecture.tex`:
  * `\label{ms-conj}` (lines 185–191): `Papers.arxiv_2507_12080.MajiSarkarConjecture`,
    `Papers.arxiv_2507_12080.MajiSarkarConjecture_def`,
    `Papers.arxiv_2507_12080.majiSarkarConjecture_holds`.
  * `\label{main-thm-unit-circle}` (lines 196–203):
    `Papers.arxiv_2507_12080.unit_circle_and_separable_ramanujanVariantPoly`,
    `Papers.arxiv_2507_12080.separable_ramanujanVariantPoly`,
    `Papers.arxiv_2507_12080.card_complex_roots_ramanujanVariantPoly`,
    `Papers.arxiv_2507_12080.card_unitCircle_roots_ramanujanVariantPoly`.
  * `\label{main-thm-real-zeros}` (lines 206–214) and Section 3 parity classification:
    `Papers.arxiv_2507_12080.isRoot_real_ramanujanVariantPoly_iff_of_odd_k`,
    `Papers.arxiv_2507_12080.isRoot_real_ramanujanVariantPoly_iff_of_even_odd`,
    `Papers.arxiv_2507_12080.isRoot_real_ramanujanVariantPoly_iff_of_even_even`,
    `Papers.arxiv_2507_12080.card_roots_real_ramanujanVariantPoly_of_odd_k`,
    `Papers.arxiv_2507_12080.card_roots_real_ramanujanVariantPoly_of_even_odd`,
    `Papers.arxiv_2507_12080.card_roots_real_ramanujanVariantPoly_of_even_even`,
    `Papers.arxiv_2507_12080.isRoot_real_monicEvenCounterpart_iff_of_odd_k`,
    `Papers.arxiv_2507_12080.card_roots_monicEvenCounterpart_of_odd_k`,
    `Papers.arxiv_2507_12080.isRoot_real_monicEvenCounterpart_iff_of_even_even`,
    `Papers.arxiv_2507_12080.card_roots_monicEvenCounterpart_of_even_even`.
  * Largest-real-zero definitions (`\label{main-thm-real-l-odd}`, Section 5):
    `Papers.arxiv_2507_12080.existsUnique_gt_one_isRoot_monicEvenCounterpart`,
    `Papers.arxiv_2507_12080.isGreatest_real_roots_monicEvenCounterpart`,
    `Papers.arxiv_2507_12080.existsUnique_gt_one_isRoot_ramanujanVariantPoly`,
    `Papers.arxiv_2507_12080.isGreatest_real_roots_ramanujanVariantPoly`.
  * Remark on `\widetilde{R}_{k,\ell}` (lines 225–229):
    `Papers.arxiv_2507_12080.unit_circle_and_separable_ramanujanVariantTildePoly`,
    `Papers.arxiv_2507_12080.nonreal_unit_circle_ramanujanVariantTildePoly`.
  * Murty–Smyth–Wang theorem (lines 156–165):
    `Papers.arxiv_2507_12080.classicalRamanujanPoly_zero`,
    `Papers.arxiv_2507_12080.murty_smyth_wang_zero`,
    `Papers.arxiv_2507_12080.murty_smyth_wang_nonreal_zeros`,
    `Papers.arxiv_2507_12080.murty_smyth_wang_real_zeros`,
    `Papers.arxiv_2507_12080.murty_smyth_wang`.

## Formalization Notes

None in this module (the `(k, j) = (3, 2)` odd-ratio strict inequality repair, the `k ≥ 7`,
`ℓ = 1` real-zero upper-bound repair, and the omitted discriminant root-product norm bars are
localized in `ZetaBounds`, `RealZeroBounds`, `DiscriminantMahler`, `AlgebraicWitnesses`, and
`Errata`).
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Filter Finset Polynomial
open scoped Topology

/-! ### Conjecture Statement and Main Unit-Circle Theorem -/

section UnitCircleMain

/-- The Maji–Sarkar conjecture: for all positive integers `k ≥ 1` and `ℓ ≥ 1`, every non-real
complex zero of `ramanujanVariantPoly k ℓ` lies on the unit circle `‖z‖ = 1`. -/
def MajiSarkarConjecture : Prop :=
  ∀ k ℓ : ℕ, 1 ≤ k → 1 ≤ ℓ →
    ∀ z : ℂ, aeval z (ramanujanVariantPoly k ℓ) = 0 → z.im ≠ 0 → ‖z‖ = 1

/-- Definitional equivalence for `Papers.arxiv_2507_12080.MajiSarkarConjecture`. -/
theorem MajiSarkarConjecture_def :
    MajiSarkarConjecture ↔
      ∀ k ℓ : ℕ, 1 ≤ k → 1 ≤ ℓ →
        ∀ z : ℂ, aeval z (ramanujanVariantPoly k ℓ) = 0 → z.im ≠ 0 → ‖z‖ = 1 :=
  Iff.rfl

private lemma aeval_eq_zero_iff_isRoot_map {p : ℝ[X]} {z : ℂ} :
    aeval z p = 0 ↔ (p.map (algebraMap ℝ ℂ)).IsRoot z := by
  rw [IsRoot.def, ← eval₂_eq_eval_map, aeval_def]

private lemma aeval_ofReal_eq_zero_iff {p : ℝ[X]} {x : ℝ} :
    aeval (x : ℂ) p = 0 ↔ p.eval x = 0 := by
  rw [aeval_def, ← Complex.coe_algebraMap, eval₂_hom, Complex.coe_algebraMap,
    Complex.ofReal_eq_zero]

private lemma eq_roots_toFinset_and_separable_of_card_le {p : ℝ[X]} (hp : p ≠ 0)
    {S : Finset ℂ} (hcard : p.natDegree ≤ S.card) (hroots : ∀ z ∈ S, aeval z p = 0) :
    (∀ z : ℂ, aeval z p = 0 → z ∈ S) ∧
      (p.map (algebraMap ℝ ℂ)).Separable ∧
      (p.map (algebraMap ℝ ℂ)).roots.card = p.natDegree ∧
      (p.map (algebraMap ℝ ℂ)).roots.Nodup := by
  classical
  let f : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hf : f ≠ 0 := map_ne_zero hp
  have hf_deg : f.natDegree = p.natDegree := natDegree_map (algebraMap ℝ ℂ)
  have hsub : S ⊆ f.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hf, ← aeval_eq_zero_iff_isRoot_map]
    exact hroots z hz
  have hle1 : S.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
  have hle3 : f.roots.card ≤ p.natDegree := hf_deg ▸ f.card_roots'
  have hcard_eq : f.roots.toFinset.card = S.card := by omega
  have hcard_f : f.roots.card = p.natDegree := by omega
  have hroots_eq_S : f.roots.toFinset = S :=
    (Finset.eq_of_subset_of_card_le hsub hcard_eq.le).symm
  have hnodup : f.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have hsep : f.Separable :=
    (nodup_roots_iff_of_splits hf (IsAlgClosed.splits f)).mp hnodup
  refine ⟨fun z hz ↦ ?_, hsep, hcard_f, hnodup⟩
  rw [← hroots_eq_S, Multiset.mem_toFinset, mem_roots hf, ← aeval_eq_zero_iff_isRoot_map]
  exact hz

private lemma aeval_alphaZero_and_inv_eq_zero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    aeval (alphaZero k ℓ : ℂ) (ramanujanVariantPoly k ℓ) = 0 ∧
      aeval ((alphaZero k ℓ : ℂ)⁻¹) (ramanujanVariantPoly k ℓ) = 0 := by
  refine ⟨aeval_ofReal_eq_zero_iff.mpr (eval_alphaZero_ramanujanVariantPoly hk hℓ), ?_⟩
  rw [← Complex.ofReal_inv, aeval_ofReal_eq_zero_iff]
  exact eval_inv_alphaZero_ramanujanVariantPoly hk hℓ

private lemma alphaZero_complex_props {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (alphaZero k ℓ : ℂ) ≠ (alphaZero k ℓ : ℂ)⁻¹ ∧
      ‖(alphaZero k ℓ : ℂ)‖ ≠ 1 ∧ ‖(alphaZero k ℓ : ℂ)⁻¹‖ ≠ 1 := by
  have h1 : 1 < alphaZero k ℓ := one_lt_alphaZero hk hℓ
  have hpos : 0 < alphaZero k ℓ := zero_lt_one.trans h1
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    rw [← Complex.ofReal_inv, Complex.ofReal_inj] at heq
    have hinv_lt : (alphaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  · rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact h1.ne'
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    intro heq
    have hmul := congrArg (· * alphaZero k ℓ) heq
    rw [inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    linarith

private lemma ramanujanVariantPoly_roots_finset_full {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ∃ U : Finset ℂ,
      (∀ z ∈ U, ‖z‖ = 1) ∧
      ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).roots.toFinset =
        insert (alphaZero k ℓ : ℂ) (insert (alphaZero k ℓ : ℂ)⁻¹ U) ∧
      ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).Separable ∧
      ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).roots.card = k + 1 ∧
      ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).roots.Nodup := by
  classical
  have hpair := aeval_alphaZero_and_inv_eq_zero hk hℓ
  obtain ⟨hne, hnorm_a, hnorm_ai⟩ := alphaZero_complex_props hk hℓ
  have hk_cases : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hk_cases with rfl | rfl | hk3
  · let S : Finset ℂ := {(alphaZero 1 ℓ : ℂ), (alphaZero 1 ℓ : ℂ)⁻¹}
    have hcard : (ramanujanVariantPoly 1 ℓ).natDegree ≤ S.card := by
      rw [natDegree_ramanujanVariantPoly, Finset.card_pair hne]
    have hS_roots : ∀ z ∈ S, aeval z (ramanujanVariantPoly 1 ℓ) = 0 := by
      intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hpair.1
      · exact hpair.2
    obtain ⟨hall, hsep, hrcard, hrnodup⟩ := eq_roots_toFinset_and_separable_of_card_le
      (ramanujanVariantPoly_ne_zero 1 ℓ) hcard hS_roots
    rw [natDegree_ramanujanVariantPoly] at hrcard
    refine ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_, hsep, hrcard, hrnodup⟩
    ext z
    rw [Multiset.mem_toFinset, mem_roots (map_ne_zero (ramanujanVariantPoly_ne_zero 1 ℓ)),
      ← aeval_eq_zero_iff_isRoot_map]
    exact ⟨fun hz ↦ by simpa [S] using hall z hz, fun hz ↦ hS_roots z (by simpa [S] using hz)⟩
  · let w : ℂ := if Even ℓ then (1 : ℂ) else (-1 : ℂ)
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      split_ifs <;> simp
    have hw_root : aeval w (ramanujanVariantPoly 2 ℓ) = 0 := by
      dsimp only [w]
      split_ifs with hℓe
      · rw [← Complex.ofReal_one, aeval_ofReal_eq_zero_iff]
        exact eval_one_ramanujanVariantPoly_eq_zero even_two hℓe
      · have hℓo : Odd ℓ := Nat.not_even_iff_odd.mp hℓe
        rw [← Complex.ofReal_one, ← Complex.ofReal_neg, aeval_ofReal_eq_zero_iff]
        exact eval_neg_one_ramanujanVariantPoly_eq_zero even_two hℓo
    have ha_not_w : (alphaZero 2 ℓ : ℂ) ≠ w := fun h ↦ hnorm_a (h ▸ hw_norm)
    have hai_not_w : (alphaZero 2 ℓ : ℂ)⁻¹ ≠ w := fun h ↦ hnorm_ai (h ▸ hw_norm)
    let U : Finset ℂ := {w}
    let S : Finset ℂ := insert (alphaZero 2 ℓ : ℂ) (insert (alphaZero 2 ℓ : ℂ)⁻¹ U)
    have hcard : (ramanujanVariantPoly 2 ℓ).natDegree ≤ S.card := by
      rw [natDegree_ramanujanVariantPoly,
        Finset.card_insert_of_notMem (by simp [U, hne, ha_not_w]),
        Finset.card_insert_of_notMem (by simp [U, hai_not_w]), Finset.card_singleton]
    have hS_roots : ∀ z ∈ S, aeval z (ramanujanVariantPoly 2 ℓ) = 0 := by
      intro z hz
      simp only [S, U, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hpair.1
      · exact hpair.2
      · exact hw_root
    obtain ⟨hall, hsep, hrcard, hrnodup⟩ := eq_roots_toFinset_and_separable_of_card_le
      (ramanujanVariantPoly_ne_zero 2 ℓ) hcard hS_roots
    rw [natDegree_ramanujanVariantPoly] at hrcard
    refine ⟨U, fun z hz ↦ by simp only [U, Finset.mem_singleton] at hz; exact hz ▸ hw_norm,
      ?_, hsep, hrcard, hrnodup⟩
    ext z
    rw [Multiset.mem_toFinset, mem_roots (map_ne_zero (ramanujanVariantPoly_ne_zero 2 ℓ)),
      ← aeval_eq_zero_iff_isRoot_map]
    exact ⟨hall z, fun hz ↦ hS_roots z hz⟩
  · obtain ⟨S₀, hS₀_card, hS₀⟩ := exists_finset_unitCircle_roots_monicEvenCounterpart hk3 hℓ
    let U : Finset ℂ := S₀.image (· ^ 2)
    have hU_norm : ∀ z ∈ U, ‖z‖ = 1 := fun z hz ↦
      norm_eq_one_of_mem_image_sq (fun w hw ↦ (hS₀ w hw).1) hz
    have hU_card : k - 1 ≤ U.card :=
      half_card_le_card_image_sq (by omega : 2 * (k - 1) ≤ S₀.card)
    have ha_not : (alphaZero k ℓ : ℂ) ∉ U := fun hmem ↦ hnorm_a (hU_norm _ hmem)
    have hai_not : (alphaZero k ℓ : ℂ)⁻¹ ∉ U := fun hmem ↦ hnorm_ai (hU_norm _ hmem)
    let S : Finset ℂ := insert (alphaZero k ℓ : ℂ) (insert (alphaZero k ℓ : ℂ)⁻¹ U)
    have hcard : (ramanujanVariantPoly k ℓ).natDegree ≤ S.card := by
      rw [natDegree_ramanujanVariantPoly,
        Finset.card_insert_of_notMem (by simp [hne, ha_not]),
        Finset.card_insert_of_notMem hai_not]
      omega
    have hS_roots : ∀ z ∈ S, aeval z (ramanujanVariantPoly k ℓ) = 0 := by
      intro z hz
      simp only [S, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hzU
      · exact hpair.1
      · exact hpair.2
      · rw [Finset.mem_image] at hzU
        obtain ⟨w, hw, rfl⟩ := hzU
        exact (aeval_monicEvenCounterpart_eq_zero_iff k ℓ w).mp (hS₀ w hw).2
    obtain ⟨hall, hsep, hrcard, hrnodup⟩ := eq_roots_toFinset_and_separable_of_card_le
      (ramanujanVariantPoly_ne_zero k ℓ) hcard hS_roots
    rw [natDegree_ramanujanVariantPoly] at hrcard
    refine ⟨U, hU_norm, ?_, hsep, hrcard, hrnodup⟩
    ext z
    rw [Multiset.mem_toFinset, mem_roots (map_ne_zero (ramanujanVariantPoly_ne_zero k ℓ)),
      ← aeval_eq_zero_iff_isRoot_map]
    exact ⟨hall z, fun hz ↦ hS_roots z hz⟩

/-- For all `k ≥ 1` and `ℓ ≥ 1`, every complex zero `z` of `ramanujanVariantPoly k ℓ` is either
`alphaZero k ℓ`, `(alphaZero k ℓ)⁻¹`, or lies on the unit circle `‖z‖ = 1`, and all complex zeros
are simple. -/
theorem unit_circle_and_separable_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (∀ z : ℂ, aeval z (ramanujanVariantPoly k ℓ) = 0 →
      z = (alphaZero k ℓ : ℂ) ∨ z = (alphaZero k ℓ : ℂ)⁻¹ ∨ ‖z‖ = 1) ∧
    ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).Separable := by
  obtain ⟨U, hU_norm, hroots, hsep, _, _⟩ := ramanujanVariantPoly_roots_finset_full hk hℓ
  refine ⟨fun z hz ↦ ?_, hsep⟩
  have hmem : z ∈ insert (alphaZero k ℓ : ℂ) (insert (alphaZero k ℓ : ℂ)⁻¹ U) := by
    rw [← hroots, Multiset.mem_toFinset,
      mem_roots (map_ne_zero (ramanujanVariantPoly_ne_zero k ℓ)), ← aeval_eq_zero_iff_isRoot_map]
    exact hz
  simp only [Finset.mem_insert] at hmem
  rcases hmem with rfl | rfl | hzU
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (hU_norm z hzU))

/-- For all `k ≥ 1` and `ℓ ≥ 1`, `ramanujanVariantPoly k ℓ` is separable over `ℝ`. -/
theorem separable_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ramanujanVariantPoly k ℓ).Separable :=
  (separable_map (algebraMap ℝ ℂ)).mp
    (unit_circle_and_separable_ramanujanVariantPoly hk hℓ).2

/-- For all `k ≥ 1` and `ℓ ≥ 1`, `(ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)` has `k + 1`
simple complex roots. -/
theorem card_complex_roots_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).roots.card = k + 1 ∧
      ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).roots.Nodup := by
  obtain ⟨_, _, _, _, hcard, hnodup⟩ := ramanujanVariantPoly_roots_finset_full hk hℓ
  exact ⟨hcard, hnodup⟩

/-- For all `k ≥ 1` and `ℓ ≥ 1`, `ramanujanVariantPoly k ℓ` has exactly `k - 1` distinct complex
zeros on the unit circle `‖z‖ = 1`. -/
theorem card_unitCircle_roots_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).roots.toFinset.filter
      (fun z ↦ ‖z‖ = 1)).card = k - 1 := by
  classical
  obtain ⟨U, hU_norm, hroots, _, hcard, hnodup⟩ := ramanujanVariantPoly_roots_finset_full hk hℓ
  obtain ⟨hne, hnorm_a, hnorm_ai⟩ := alphaZero_complex_props hk hℓ
  have ha_not : (alphaZero k ℓ : ℂ) ∉ U := fun h ↦ hnorm_a (hU_norm _ h)
  have hai_not : (alphaZero k ℓ : ℂ)⁻¹ ∉ U := fun h ↦ hnorm_ai (hU_norm _ h)
  have hfilt :
      ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).roots.toFinset.filter (fun z ↦ ‖z‖ = 1) =
        U := by
    rw [hroots]
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hzU, hzn⟩
      · exact False.elim (hnorm_a hzn)
      · exact False.elim (hnorm_ai hzn)
      · exact hzU
    · intro hzU
      exact ⟨Or.inr (Or.inr hzU), hU_norm z hzU⟩
  have htofin_card : ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).roots.toFinset.card =
      k + 1 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  rw [hroots, Finset.card_insert_of_notMem (by simp [hne, ha_not]),
    Finset.card_insert_of_notMem hai_not] at htofin_card
  rw [hfilt]
  omega

/-- Proof of `Papers.arxiv_2507_12080.MajiSarkarConjecture`: for all `k ≥ 1` and `ℓ ≥ 1`, every
non-real zero of `ramanujanVariantPoly k ℓ` lies on the unit circle `‖z‖ = 1`. -/
theorem majiSarkarConjecture_holds : MajiSarkarConjecture := by
  intro k ℓ hk hℓ z hz hzim
  rcases (unit_circle_and_separable_ramanujanVariantPoly hk hℓ).1 z hz with
    rfl | rfl | hnorm
  · exact False.elim (hzim (Complex.ofReal_im _))
  · exact False.elim (hzim (by rw [← Complex.ofReal_inv, Complex.ofReal_im]))
  · exact hnorm

end UnitCircleMain

/-! ### Monic Even Counterparts and Unsigned Variants -/

section CounterpartAndTilde

/-- For all `k ≥ 1` and `ℓ ≥ 1`, every complex zero `z` of `monicEvenCounterpart k ℓ` is either
`± betaZero k ℓ`, `± (betaZero k ℓ)⁻¹`, or lies on the unit circle `‖z‖ = 1`, and
`(monicEvenCounterpart k ℓ).map (algebraMap ℝ ℂ)` is separable. -/
theorem unit_circle_and_separable_monicEvenCounterpart {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (∀ z : ℂ, aeval z (monicEvenCounterpart k ℓ) = 0 →
      z = (betaZero k ℓ : ℂ) ∨ z = -(betaZero k ℓ : ℂ) ∨
      z = (betaZero k ℓ : ℂ)⁻¹ ∨ z = -(betaZero k ℓ : ℂ)⁻¹ ∨ ‖z‖ = 1) ∧
    ((monicEvenCounterpart k ℓ).map (algebraMap ℝ ℂ)).Separable := by
  have hmain := unit_circle_and_separable_ramanujanVariantPoly hk hℓ
  refine ⟨fun z hz ↦ ?_, (separable_ramanujanVariantPoly_map_complex_iff k ℓ).mp hmain.2⟩
  rw [aeval_monicEvenCounterpart_eq_zero_iff] at hz
  rcases hmain.1 (z ^ 2) hz with h | h | h
  · rw [alphaZero_def, Complex.ofReal_pow, sq_eq_sq_iff_eq_or_eq_neg] at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [alphaZero_def, Complex.ofReal_pow, ← inv_pow, sq_eq_sq_iff_eq_or_eq_neg] at h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [norm_pow] at h
    have hnorm : ‖z‖ ^ 2 = 1 ^ 2 := by simpa using h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hnorm with hn | hn
    · exact Or.inr (Or.inr (Or.inr (Or.inr hn)))
    · linarith [norm_nonneg z]

/-- For all `k ≥ 1` and `ℓ ≥ 1`, `monicEvenCounterpart k ℓ` is separable over `ℝ`. -/
theorem separable_monicEvenCounterpart {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (monicEvenCounterpart k ℓ).Separable :=
  (separable_map (algebraMap ℝ ℂ)).mp
    (unit_circle_and_separable_monicEvenCounterpart hk hℓ).2

private lemma card_four_of_one_lt {β : ℝ} (hβ : 1 < β) :
    ({β, -β, β⁻¹, -β⁻¹} : Finset ℝ).card = 4 := by
  have hinv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hinv_pos : 0 < β⁻¹ := inv_pos.mpr (zero_lt_one.trans hβ)
  simp [show β ≠ -β by linarith, show β ≠ β⁻¹ by linarith, show β ≠ -β⁻¹ by linarith,
    show -β ≠ β⁻¹ by linarith, show -β ≠ -β⁻¹ by linarith, show β⁻¹ ≠ -β⁻¹ by linarith]

private lemma card_six_of_one_lt {β : ℝ} (hβ : 1 < β) :
    ({-1, 1, β, -β, β⁻¹, -β⁻¹} : Finset ℝ).card = 6 := by
  have hinv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hinv_pos : 0 < β⁻¹ := inv_pos.mpr (zero_lt_one.trans hβ)
  simp [show (-1 : ℝ) ≠ 1 by linarith, show (-1 : ℝ) ≠ β by linarith,
    show (-1 : ℝ) ≠ -β by linarith, show (-1 : ℝ) ≠ β⁻¹ by linarith,
    show (-1 : ℝ) ≠ -β⁻¹ by linarith, show (1 : ℝ) ≠ β by linarith,
    show (1 : ℝ) ≠ -β by linarith, show (1 : ℝ) ≠ β⁻¹ by linarith,
    show (1 : ℝ) ≠ -β⁻¹ by linarith, show β ≠ -β by linarith,
    show β ≠ β⁻¹ by linarith, show β ≠ -β⁻¹ by linarith,
    show -β ≠ β⁻¹ by linarith, show -β ≠ -β⁻¹ by linarith,
    show β⁻¹ ≠ -β⁻¹ by linarith]

/-- For all `k ≥ 1` and `ℓ ≥ 1`, `monicEvenCounterpart k ℓ` has exactly `2 * k - 2` distinct
complex zeros on the unit circle `‖z‖ = 1`. -/
theorem card_unitCircle_roots_monicEvenCounterpart {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (((monicEvenCounterpart k ℓ).map (algebraMap ℝ ℂ)).roots.toFinset.filter
      (fun z ↦ ‖z‖ = 1)).card = 2 * k - 2 := by
  classical
  let f : ℂ[X] := (monicEvenCounterpart k ℓ).map (algebraMap ℝ ℂ)
  have hf_ne : f ≠ 0 := map_ne_zero (monicEvenCounterpart_ne_zero k ℓ)
  have hmain := unit_circle_and_separable_monicEvenCounterpart hk hℓ
  have hnodup : f.roots.Nodup := nodup_roots hmain.2
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = 2 * k + 2 := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map, natDegree_monicEvenCounterpart]
  have hβ1 : 1 < betaZero k ℓ := one_lt_betaZero hk hℓ
  have hβpos : 0 < betaZero k ℓ := zero_lt_one.trans hβ1
  have hβr : (monicEvenCounterpart k ℓ).IsRoot (betaZero k ℓ) :=
    isRoot_betaZero_monicEvenCounterpart hk hℓ
  have hβir : (monicEvenCounterpart k ℓ).IsRoot (betaZero k ℓ)⁻¹ :=
    eval_inv_betaZero_monicEvenCounterpart hk hℓ
  let R4 : Finset ℂ := {(betaZero k ℓ : ℂ), -(betaZero k ℓ : ℂ),
    (betaZero k ℓ : ℂ)⁻¹, -(betaZero k ℓ : ℂ)⁻¹}
  have hR4 : R4.card = 4 := by
    have hinj : Function.Injective (fun x : ℝ ↦ (x : ℂ)) := Complex.ofReal_injective
    convert (Finset.card_image_of_injective _ hinj).trans (card_four_of_one_lt hβ1)
    ext z
    simp [R4, Complex.ofReal_inv]
  have hR4_sub : R4 ⊆ f.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hf_ne, ← aeval_eq_zero_iff_isRoot_map]
    simp only [R4, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact aeval_ofReal_eq_zero_iff.mpr hβr
    · rw [aeval_neg_monicEvenCounterpart]; exact aeval_ofReal_eq_zero_iff.mpr hβr
    · rw [← Complex.ofReal_inv]; exact aeval_ofReal_eq_zero_iff.mpr hβir
    · rw [aeval_neg_monicEvenCounterpart, ← Complex.ofReal_inv]
      exact aeval_ofReal_eq_zero_iff.mpr hβir
  have hR4_norm : ∀ z ∈ R4, ‖z‖ ≠ 1 := by
    intro z hz
    simp only [R4, Finset.mem_insert, Finset.mem_singleton] at hz
    have hinv_lt : (betaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ1
    rcases hz with rfl | rfl | rfl | rfl
    · rw [Complex.norm_real, Real.norm_of_nonneg hβpos.le]; exact hβ1.ne'
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hβpos.le]; exact hβ1.ne'
    · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hβpos.le]
      exact hinv_lt.ne
    · rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hβpos.le]
      exact hinv_lt.ne
  have hdisj : Disjoint (f.roots.toFinset.filter (fun z ↦ ‖z‖ = 1)) R4 := by
    rw [Finset.disjoint_left]
    intro z hzf hzR
    rw [Finset.mem_filter] at hzf
    exact hR4_norm z hzR hzf.2
  have hunion : f.roots.toFinset.filter (fun z ↦ ‖z‖ = 1) ∪ R4 = f.roots.toFinset := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hf_ne]
    constructor
    · rintro (⟨hz, _⟩ | hzR)
      · exact hz
      · exact (mem_roots hf_ne).mp ((Multiset.mem_toFinset).mp (hR4_sub hzR))
    · intro hz
      rcases hmain.1 z (aeval_eq_zero_iff_isRoot_map.mpr hz) with rfl | rfl | rfl | rfl | hn
      · exact Or.inr (by simp [R4])
      · exact Or.inr (by simp [R4])
      · exact Or.inr (by simp [R4])
      · exact Or.inr (by simp [R4])
      · exact Or.inl ⟨hz, hn⟩
  have hsum_card := Finset.card_union_of_disjoint hdisj
  rw [hunion, Multiset.toFinset_card_of_nodup hnodup, hcard, hR4] at hsum_card
  dsimp only [f] at hsum_card
  omega

/-- For all `k ≥ 1` and `ℓ ≥ 1`, every complex zero `z` of `ramanujanVariantTildePoly k ℓ` is
either `(-1 : ℂ) ^ (ℓ + 1) * alphaZero k ℓ`, `(-1 : ℂ) ^ (ℓ + 1) * (alphaZero k ℓ)⁻¹`, or lies
on the unit circle `‖z‖ = 1`, and `(ramanujanVariantTildePoly k ℓ).map (algebraMap ℝ ℂ)` is
separable. -/
theorem unit_circle_and_separable_ramanujanVariantTildePoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (∀ z : ℂ, aeval z (ramanujanVariantTildePoly k ℓ) = 0 →
      z = (-1 : ℂ) ^ (ℓ + 1) * (alphaZero k ℓ : ℂ) ∨
      z = (-1 : ℂ) ^ (ℓ + 1) * (alphaZero k ℓ : ℂ)⁻¹ ∨ ‖z‖ = 1) ∧
    ((ramanujanVariantTildePoly k ℓ).map (algebraMap ℝ ℂ)).Separable := by
  have hmain := unit_circle_and_separable_ramanujanVariantPoly hk hℓ
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [aeval_ramanujanVariantTildePoly_eq_zero_iff] at hz
    let s : ℂ := (-1 : ℂ) ^ (ℓ + 1)
    have hs_sq : s * s = 1 := by
      dsimp only [s]
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hs_norm : ‖s‖ = 1 := by
      dsimp only [s]
      rw [norm_pow, norm_neg, norm_one, one_pow]
    rcases hmain.1 (s * z) hz with h | h | h
    · left
      calc z = s * (s * z) := by rw [← mul_assoc, hs_sq, one_mul]
        _ = s * (alphaZero k ℓ : ℂ) := by rw [h]
    · right; left
      calc z = s * (s * z) := by rw [← mul_assoc, hs_sq, one_mul]
        _ = s * (alphaZero k ℓ : ℂ)⁻¹ := by rw [h]
    · rw [norm_mul, hs_norm, one_mul] at h
      exact Or.inr (Or.inr h)
  · rcases Nat.even_or_odd ℓ with hℓe | hℓo
    · let f : ℂ[X] := (ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)
      let g : ℂ[X] := (ramanujanVariantTildePoly k ℓ).map (algebraMap ℝ ℂ)
      have hg_eq : g = f.comp (-X) := by
        dsimp only [g, f]
        rw [ramanujanVariantTildePoly_eq_comp_neg_X_of_even hℓe, map_comp, Polynomial.map_neg,
          map_X]
      have hg_ne : g ≠ 0 := map_ne_zero (ramanujanVariantTildePoly_ne_zero k ℓ)
      have hnodup : g.roots.Nodup := by
        rw [hg_eq, roots_comp_neg_X]
        exact (nodup_roots hmain.2).map neg_injective
      exact (nodup_roots_iff_of_splits hg_ne (IsAlgClosed.splits g)).mp hnodup
    · rw [ramanujanVariantTildePoly_eq_ramanujanVariantPoly_of_odd hℓo]
      exact hmain.2

/-- For all `k ≥ 1` and `ℓ ≥ 1`, every non-real complex zero of `ramanujanVariantTildePoly k ℓ`
lies on the unit circle `‖z‖ = 1`. -/
theorem nonreal_unit_circle_ramanujanVariantTildePoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {z : ℂ} (hz : aeval z (ramanujanVariantTildePoly k ℓ) = 0) (hzim : z.im ≠ 0) :
    ‖z‖ = 1 := by
  have him : ∀ r : ℝ, ((-1 : ℂ) ^ (ℓ + 1) * (r : ℂ)).im = 0 := by
    intro r
    rw [show ((-1 : ℂ) ^ (ℓ + 1) * (r : ℂ)) = (((-1 : ℝ) ^ (ℓ + 1) * r : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_im]
  rcases (unit_circle_and_separable_ramanujanVariantTildePoly hk hℓ).1 z hz with
    rfl | rfl | hnorm
  · exact False.elim (hzim (him _))
  · exact False.elim (hzim (by rw [← Complex.ofReal_inv]; exact him _))
  · exact hnorm

end CounterpartAndTilde

/-! ### Parity-Complete Real-Zero Classifications and Simplicity -/

section RealZeroClassification

/-- For every `k : ℕ` and even `ℓ`, `(ramanujanVariantPoly k ℓ).eval (-1) > 0`. -/
theorem eval_neg_one_ramanujanVariantPoly_pos_of_even {k ℓ : ℕ} (hℓ : Even ℓ) :
    0 < (ramanujanVariantPoly k ℓ).eval (-1) := by
  rw [← eval_ramanujanVariantTildePoly_of_even hℓ 1, ramanujanVariantTildePoly_eq_sum_div,
    eval_finsetSum]
  obtain ⟨r, rfl⟩ := hℓ
  have hterm_nonneg : ∀ j ∈ Finset.range (k + 2),
      0 ≤ (C (((bernoulli (2 * j) : ℝ) * (bernoulli (2 * k + 2 - 2 * j) : ℝ) /
        (((2 * j).factorial : ℝ) * ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ (r + r)) *
        X ^ j).eval 1 := by
    intro j _
    rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, show r + r = r * 2 by ring,
      pow_mul]
    exact sq_nonneg _
  have hterm0_pos :
      0 < (C (((bernoulli (2 * 0) : ℝ) * (bernoulli (2 * k + 2 - 2 * 0) : ℝ) /
        (((2 * 0).factorial : ℝ) * ((2 * k + 2 - 2 * 0).factorial : ℝ))) ^ (r + r)) *
        X ^ 0).eval 1 := by
    rw [eval_mul, eval_C, pow_zero, eval_one, mul_one, show r + r = r * 2 by ring, pow_mul,
      sq_pos_iff]
    refine pow_ne_zero _ ?_
    have hne := eval_zero_ramanujanVariantPoly_ne_zero k 1
    rw [← coeff_zero_eq_eval_zero, coeff_ramanujanVariantPoly_zero, pow_one] at hne
    simpa using hne
  exact lt_of_lt_of_le hterm0_pos (Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr
    (Nat.zero_lt_succ _)))

private lemma sum_Icc_one_two_mul_neg_one_pow_mul_qCoeff_nonpos {k ℓ : ℕ} :
    ∀ t : ℕ, 2 * t ≤ (k + 1) / 2 →
      ∑ j ∈ Icc 1 (2 * t), (-1 : ℝ) ^ j * (qCoeff k j) ^ ℓ ≤ 0 := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hsplit : Icc 1 (2 * (t + 1)) =
        insert (2 * t + 2) (insert (2 * t + 1) (Icc 1 (2 * t))) := by
      ext j; rw [mem_insert, mem_insert, mem_Icc, mem_Icc]; omega
    rw [hsplit, sum_insert (by rw [mem_insert, mem_Icc]; omega),
      sum_insert (by rw [mem_Icc]; omega)]
    have hq_pow : (qCoeff k (2 * t + 2)) ^ ℓ ≤ (qCoeff k (2 * t + 1)) ^ ℓ :=
      pow_le_pow_left₀ (zero_le_one.trans (one_lt_qCoeff (by omega) (by omega) (by omega)).le)
        (qCoeff_lt_of_lt (by omega) (by omega) (by omega)).le ℓ
    have hsign1 : (-1 : ℝ) ^ (2 * t + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hsign2 : (-1 : ℝ) ^ (2 * t + 2) = 1 := by
      rw [show 2 * t + 2 = 2 * (t + 1) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hsign1, hsign2, neg_one_mul, one_mul]
    linarith [ih (by omega)]

private lemma sum_Icc_one_neg_one_pow_mul_qCoeff_lt_neg_one {k ℓ : ℕ} (hk : Odd k)
    (hℓ : 1 ≤ ℓ) :
    ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ j * (qCoeff k j) ^ ℓ < -1 := by
  obtain ⟨m, rfl⟩ := hk
  have hsplit : ∑ j ∈ Icc 1 (2 * m + 1), (-1 : ℝ) ^ j * (qCoeff (2 * m + 1) j) ^ ℓ =
      2 * (∑ j ∈ Icc 1 m, (-1 : ℝ) ^ j * (qCoeff (2 * m + 1) j) ^ ℓ) +
        (-1 : ℝ) ^ (m + 1) * (qCoeff (2 * m + 1) (m + 1)) ^ ℓ := by
    have hunion : Icc 1 (2 * m + 1) =
        insert (m + 1) (Icc 1 m ∪ Icc (m + 2) (2 * m + 1)) := by
      ext j; rw [mem_insert, mem_union, mem_Icc, mem_Icc, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 m) (Icc (m + 2) (2 * m + 1)) := by
      rw [disjoint_left]; intro j hj1 hj2; rw [mem_Icc] at hj1 hj2; omega
    have hsymm :
        ∑ j ∈ Icc (m + 2) (2 * m + 1), (-1 : ℝ) ^ j * (qCoeff (2 * m + 1) j) ^ ℓ =
          ∑ j ∈ Icc 1 m, (-1 : ℝ) ^ j * (qCoeff (2 * m + 1) j) ^ ℓ := by
      refine sum_bij (fun j _ ↦ 2 * m + 2 - j)
        (fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
        (fun j hj ↦ by rw [mem_Icc] at hj; exact ⟨2 * m + 2 - j, mem_Icc.mpr (by omega), by omega⟩)
        fun j hj ↦ ?_
      rw [mem_Icc] at hj
      have hq := qCoeff_symm (k := 2 * m + 1) (j := j) (by omega)
      rw [show (2 * m + 1) + 1 - j = 2 * m + 2 - j by omega] at hq
      have hmul : (-1 : ℝ) ^ (2 * m + 2 - j) * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, show 2 * m + 2 - j + j = 2 * (m + 1) by omega,
          pow_mul, neg_one_sq, one_pow]
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsign := mul_right_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0))
        (hmul.trans hsq.symm)
      rw [hsign, hq]
    rw [hunion, sum_insert (by rw [mem_union, mem_Icc, mem_Icc]; omega),
      sum_union hdisj, hsymm]; ring
  rw [hsplit]
  have hmid_gt : 1 < (qCoeff (2 * m + 1) (m + 1)) ^ ℓ :=
    one_lt_pow₀ (one_lt_qCoeff (by omega) (by omega) (by omega)) (by omega)
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hsum_le :
        ∑ j ∈ Icc 1 (t + t), (-1 : ℝ) ^ j * (qCoeff (2 * (t + t) + 1) j) ^ ℓ ≤ 0 := by
      rw [show t + t = 2 * t by ring]
      exact sum_Icc_one_two_mul_neg_one_pow_mul_qCoeff_nonpos t (by omega)
    have hsign : (-1 : ℝ) ^ (t + t + 1) = -1 := by
      rw [show t + t + 1 = 2 * t + 1 by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
        pow_one]
    rw [hsign, neg_one_mul]; linarith
  · have hu : Icc 1 (2 * t + 1) = insert (2 * t + 1) (Icc 1 (2 * t)) := by
      ext j; rw [mem_insert, mem_Icc, mem_Icc]; omega
    have hsign1 : (-1 : ℝ) ^ (2 * t + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hsum_split :
        ∑ j ∈ Icc 1 (2 * t + 1), (-1 : ℝ) ^ j * (qCoeff (2 * (2 * t + 1) + 1) j) ^ ℓ =
          (∑ j ∈ Icc 1 (2 * t), (-1 : ℝ) ^ j * (qCoeff (2 * (2 * t + 1) + 1) j) ^ ℓ) -
            (qCoeff (2 * (2 * t + 1) + 1) (2 * t + 1)) ^ ℓ := by
      rw [hu, sum_insert (by rw [mem_Icc]; omega), hsign1, neg_one_mul]; ring
    have hsum_le := sum_Icc_one_two_mul_neg_one_pow_mul_qCoeff_nonpos
      (k := 2 * (2 * t + 1) + 1) (ℓ := ℓ) t (by omega)
    have hq_pow_lt : (qCoeff (2 * (2 * t + 1) + 1) (2 * t + 2)) ^ ℓ <
        (qCoeff (2 * (2 * t + 1) + 1) (2 * t + 1)) ^ ℓ :=
      pow_lt_pow_left₀ (qCoeff_lt_of_lt (by omega) (by omega) (by omega))
        (zero_le_one.trans (one_lt_qCoeff (by omega) (by omega) (by omega)).le) (by omega)
    have hprev_gt : 1 < (qCoeff (2 * (2 * t + 1) + 1) (2 * t + 1)) ^ ℓ :=
      one_lt_pow₀ (one_lt_qCoeff (by omega) (by omega) (by omega)) (by omega)
    have hsign2 : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hsum_split, hsign2, one_mul]; linarith

/-- For odd `k` and odd `ℓ`, `(ramanujanVariantPoly k ℓ).eval (-1) ≠ 0`. -/
theorem eval_neg_one_ramanujanVariantPoly_ne_zero_of_odd {k ℓ : ℕ} (hk : Odd k) (hℓ : Odd ℓ) :
    (ramanujanVariantPoly k ℓ).eval (-1) ≠ 0 := by
  have hsum := sum_Icc_one_neg_one_pow_mul_qCoeff_lt_neg_one hk hℓ.pos
  have hI : aeval Complex.I (monicEvenCounterpart k ℓ) =
      ((2 - (2 : ℝ) ^ ℓ * ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ j * (qCoeff k j) ^ ℓ : ℝ) : ℂ) := by
    rw [monicEvenCounterpart_eq_sum_zeta, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul,
      aeval_C, map_sum]
    have hI2 : Complex.I ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, Complex.I_sq,
        (hk.add_one).neg_one_pow]
    have hsign0 : (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) = 1 :=
      ((hℓ.add_one).mul_right (k + 1)).neg_one_pow
    have hsum_eq :
        ∑ j ∈ Icc 1 k, aeval Complex.I
            (C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) *
              ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
                (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
                (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ) * X ^ (2 * j)) =
          ((∑ j ∈ Icc 1 k, (-1 : ℝ) ^ j * (qCoeff k j) ^ ℓ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, aeval_C, map_pow, aeval_X,
        show Complex.I ^ (2 * j) = (-1 : ℂ) ^ j by rw [pow_mul, Complex.I_sq],
        ((hℓ.add_one).mul_right (k + j)).neg_one_pow, one_mul, ← qCoeff_def]
      simp only [Complex.coe_algebraMap, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_one]
      ring
    rw [hI2, hsign0, hsum_eq]
    simp only [Complex.coe_algebraMap, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hne_I : aeval Complex.I (monicEvenCounterpart k ℓ) ≠ 0 := by
    rw [hI]
    intro heq
    have hre := congrArg Complex.re heq
    rw [Complex.ofReal_re, Complex.zero_re] at hre
    have h2 : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    nlinarith
  have hne_neg1 : aeval (-1 : ℂ) (ramanujanVariantPoly k ℓ) ≠ 0 := by
    have h := mt (aeval_monicEvenCounterpart_eq_zero_iff k ℓ Complex.I).mpr hne_I
    rwa [Complex.I_sq] at h
  intro heval
  apply hne_neg1
  rw [← Complex.ofReal_one, ← Complex.ofReal_neg]
  exact aeval_ofReal_eq_zero_iff.mpr heval

private lemma isRoot_real_ramanujanVariantPoly_mem {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {x : ℝ} (hx : (ramanujanVariantPoly k ℓ).IsRoot x) :
    x = 1 ∨ x = -1 ∨ x = alphaZero k ℓ ∨ x = (alphaZero k ℓ)⁻¹ := by
  have hcx : aeval (x : ℂ) (ramanujanVariantPoly k ℓ) = 0 := aeval_ofReal_eq_zero_iff.mpr hx
  rcases (unit_circle_and_separable_ramanujanVariantPoly hk hℓ).1 (x : ℂ) hcx with h | h | h
  · exact Or.inr (Or.inr (Or.inl (Complex.ofReal_inj.mp h)))
  · rw [← Complex.ofReal_inv, Complex.ofReal_inj] at h
    exact Or.inr (Or.inr (Or.inr h))
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- For odd `k` and `1 ≤ ℓ`, the real roots of `ramanujanVariantPoly k ℓ` are precisely
`alphaZero k ℓ` and `(alphaZero k ℓ)⁻¹`. -/
theorem isRoot_real_ramanujanVariantPoly_iff_of_odd_k {k ℓ : ℕ} (hk : Odd k) (hℓ : 1 ≤ ℓ)
    (x : ℝ) :
    (ramanujanVariantPoly k ℓ).IsRoot x ↔ x = alphaZero k ℓ ∨ x = (alphaZero k ℓ)⁻¹ := by
  have hk1 : 1 ≤ k := hk.pos
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases isRoot_real_ramanujanVariantPoly_mem hk1 hℓ hx with rfl | rfl | rfl | rfl
    · rcases Nat.even_or_odd ℓ with hℓe | hℓo
      · have hℓ2 : 2 ≤ ℓ := by rcases hℓe with ⟨r, rfl⟩; omega
        have hlt := eval_one_monicEvenCounterpart_lt_zero_of_even_odd hk hℓe hℓ2
        rw [IsRoot.def, ← one_pow 2, ← eval_monicEvenCounterpart_eq_zero_iff] at hx
        exact False.elim (hlt.ne hx)
      · have hlt := eval_one_monicEvenCounterpart_lt_zero_of_odd hk1 hℓo
        rw [IsRoot.def, ← one_pow 2, ← eval_monicEvenCounterpart_eq_zero_iff] at hx
        exact False.elim (hlt.ne hx)
    · rcases Nat.even_or_odd ℓ with hℓe | hℓo
      · exact False.elim ((eval_neg_one_ramanujanVariantPoly_pos_of_even hℓe).ne' hx)
      · exact False.elim (eval_neg_one_ramanujanVariantPoly_ne_zero_of_odd hk hℓo hx)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hx with rfl | rfl
    · exact isRoot_alphaZero_ramanujanVariantPoly hk1 hℓ
    · exact eval_inv_alphaZero_ramanujanVariantPoly hk1 hℓ

/-- For even `k ≥ 1` and odd `ℓ`, the real roots of `ramanujanVariantPoly k ℓ` are precisely
`-1`, `alphaZero k ℓ`, and `(alphaZero k ℓ)⁻¹`. -/
theorem isRoot_real_ramanujanVariantPoly_iff_of_even_odd {k ℓ : ℕ} (hk1 : 1 ≤ k) (hke : Even k)
    (hℓo : Odd ℓ) (x : ℝ) :
    (ramanujanVariantPoly k ℓ).IsRoot x ↔
      x = -1 ∨ x = alphaZero k ℓ ∨ x = (alphaZero k ℓ)⁻¹ := by
  have hℓ1 : 1 ≤ ℓ := hℓo.pos
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases isRoot_real_ramanujanVariantPoly_mem hk1 hℓ1 hx with rfl | rfl | rfl | rfl
    · have hlt := eval_one_monicEvenCounterpart_lt_zero_of_odd hk1 hℓo
      rw [IsRoot.def, ← one_pow 2, ← eval_monicEvenCounterpart_eq_zero_iff] at hx
      exact False.elim (hlt.ne hx)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rcases hx with rfl | rfl | rfl
    · exact eval_neg_one_ramanujanVariantPoly_eq_zero hke hℓo
    · exact isRoot_alphaZero_ramanujanVariantPoly hk1 hℓ1
    · exact eval_inv_alphaZero_ramanujanVariantPoly hk1 hℓ1

/-- For even `k ≥ 1` and even `ℓ ≥ 1`, the real roots of `ramanujanVariantPoly k ℓ` are precisely
`1`, `alphaZero k ℓ`, and `(alphaZero k ℓ)⁻¹`. -/
theorem isRoot_real_ramanujanVariantPoly_iff_of_even_even {k ℓ : ℕ} (hk1 : 1 ≤ k) (hke : Even k)
    (hℓe : Even ℓ) (hℓ1 : 1 ≤ ℓ) (x : ℝ) :
    (ramanujanVariantPoly k ℓ).IsRoot x ↔
      x = 1 ∨ x = alphaZero k ℓ ∨ x = (alphaZero k ℓ)⁻¹ := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases isRoot_real_ramanujanVariantPoly_mem hk1 hℓ1 hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim ((eval_neg_one_ramanujanVariantPoly_pos_of_even hℓe).ne' hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rcases hx with rfl | rfl | rfl
    · exact eval_one_ramanujanVariantPoly_eq_zero hke hℓe
    · exact isRoot_alphaZero_ramanujanVariantPoly hk1 hℓ1
    · exact eval_inv_alphaZero_ramanujanVariantPoly hk1 hℓ1

private lemma card_real_roots_two_or_three {p : ℝ[X]} (hp : p ≠ 0) (hsep : p.Separable)
    {S : Finset ℝ} (hiff : ∀ x : ℝ, p.IsRoot x ↔ x ∈ S) :
    p.roots.card = S.card ∧ p.roots.Nodup := by
  have hnodup : p.roots.Nodup := nodup_roots hsep
  have htofin : p.roots.toFinset = S := by
    ext x
    rw [Multiset.mem_toFinset, mem_roots hp, hiff x]
  refine ⟨?_, hnodup⟩
  rw [← Multiset.toFinset_card_of_nodup hnodup, htofin]

/-- For odd `k` and `1 ≤ ℓ`, `ramanujanVariantPoly k ℓ` has exactly 2 simple real roots. -/
theorem card_roots_real_ramanujanVariantPoly_of_odd_k {k ℓ : ℕ} (hk : Odd k) (hℓ : 1 ≤ ℓ) :
    (ramanujanVariantPoly k ℓ).roots.card = 2 ∧ (ramanujanVariantPoly k ℓ).roots.Nodup := by
  have h1 : 1 < alphaZero k ℓ := one_lt_alphaZero hk.pos hℓ
  have hinv_lt : (alphaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  let S : Finset ℝ := {alphaZero k ℓ, (alphaZero k ℓ)⁻¹}
  have hS : S.card = 2 := Finset.card_pair (by linarith)
  rw [← hS]
  exact card_real_roots_two_or_three (ramanujanVariantPoly_ne_zero k ℓ)
    (separable_ramanujanVariantPoly hk.pos hℓ) fun x ↦ by
      simpa [S] using isRoot_real_ramanujanVariantPoly_iff_of_odd_k hk hℓ x

/-- For even `k ≥ 1` and odd `ℓ`, `ramanujanVariantPoly k ℓ` has exactly 3 simple real roots. -/
theorem card_roots_real_ramanujanVariantPoly_of_even_odd {k ℓ : ℕ} (hk1 : 1 ≤ k) (hke : Even k)
    (hℓo : Odd ℓ) :
    (ramanujanVariantPoly k ℓ).roots.card = 3 ∧ (ramanujanVariantPoly k ℓ).roots.Nodup := by
  have h1 : 1 < alphaZero k ℓ := one_lt_alphaZero hk1 hℓo.pos
  have hinv_lt : (alphaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hinv_pos : 0 < (alphaZero k ℓ)⁻¹ := inv_pos.mpr (zero_lt_one.trans h1)
  let S : Finset ℝ := {-1, alphaZero k ℓ, (alphaZero k ℓ)⁻¹}
  have hS : S.card = 3 := by
    simp [S, show (-1 : ℝ) ≠ alphaZero k ℓ by linarith,
      show (-1 : ℝ) ≠ (alphaZero k ℓ)⁻¹ by linarith,
      show alphaZero k ℓ ≠ (alphaZero k ℓ)⁻¹ by linarith]
  rw [← hS]
  exact card_real_roots_two_or_three (ramanujanVariantPoly_ne_zero k ℓ)
    (separable_ramanujanVariantPoly hk1 hℓo.pos) fun x ↦ by
      simpa [S] using isRoot_real_ramanujanVariantPoly_iff_of_even_odd hk1 hke hℓo x

/-- For even `k ≥ 1` and even `ℓ ≥ 1`, `ramanujanVariantPoly k ℓ` has exactly 3 simple real
roots. -/
theorem card_roots_real_ramanujanVariantPoly_of_even_even {k ℓ : ℕ} (hk1 : 1 ≤ k) (hke : Even k)
    (hℓe : Even ℓ) (hℓ1 : 1 ≤ ℓ) :
    (ramanujanVariantPoly k ℓ).roots.card = 3 ∧ (ramanujanVariantPoly k ℓ).roots.Nodup := by
  have h1 : 1 < alphaZero k ℓ := one_lt_alphaZero hk1 hℓ1
  have hinv_lt : (alphaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  let S : Finset ℝ := {1, alphaZero k ℓ, (alphaZero k ℓ)⁻¹}
  have hS : S.card = 3 := by
    simp [S, show (1 : ℝ) ≠ alphaZero k ℓ by linarith,
      show (1 : ℝ) ≠ (alphaZero k ℓ)⁻¹ by linarith,
      show alphaZero k ℓ ≠ (alphaZero k ℓ)⁻¹ by linarith]
  rw [← hS]
  exact card_real_roots_two_or_three (ramanujanVariantPoly_ne_zero k ℓ)
    (separable_ramanujanVariantPoly hk1 hℓ1) fun x ↦ by
      simpa [S] using isRoot_real_ramanujanVariantPoly_iff_of_even_even hk1 hke hℓe hℓ1 x

private lemma sq_eq_alphaZero_iff {k ℓ : ℕ} {x : ℝ} :
    x ^ 2 = alphaZero k ℓ ↔ x = betaZero k ℓ ∨ x = -betaZero k ℓ := by
  rw [alphaZero_def, sq_eq_sq_iff_eq_or_eq_neg]

private lemma sq_eq_inv_alphaZero_iff {k ℓ : ℕ} {x : ℝ} :
    x ^ 2 = (alphaZero k ℓ)⁻¹ ↔ x = (betaZero k ℓ)⁻¹ ∨ x = -(betaZero k ℓ)⁻¹ := by
  rw [alphaZero_def, ← inv_pow, sq_eq_sq_iff_eq_or_eq_neg]

/-- For odd `k` and `1 ≤ ℓ`, the real roots of `monicEvenCounterpart k ℓ` are precisely
`± betaZero k ℓ` and `± (betaZero k ℓ)⁻¹`. -/
theorem isRoot_real_monicEvenCounterpart_iff_of_odd_k {k ℓ : ℕ} (hk : Odd k) (hℓ : 1 ≤ ℓ)
    (x : ℝ) :
    (monicEvenCounterpart k ℓ).IsRoot x ↔
      x = betaZero k ℓ ∨ x = -betaZero k ℓ ∨ x = (betaZero k ℓ)⁻¹ ∨ x = -(betaZero k ℓ)⁻¹ := by
  rw [IsRoot.def, eval_monicEvenCounterpart_eq_zero_iff,
    show (ramanujanVariantPoly k ℓ).eval (x ^ 2) = 0 ↔ (ramanujanVariantPoly k ℓ).IsRoot (x ^ 2)
      from Iff.rfl,
    isRoot_real_ramanujanVariantPoly_iff_of_odd_k hk hℓ (x ^ 2),
    sq_eq_alphaZero_iff, sq_eq_inv_alphaZero_iff, or_assoc]

/-- For odd `k` and `1 ≤ ℓ`, `monicEvenCounterpart k ℓ` has exactly 4 simple real roots. -/
theorem card_roots_monicEvenCounterpart_of_odd_k {k ℓ : ℕ} (hk : Odd k) (hℓ : 1 ≤ ℓ) :
    (monicEvenCounterpart k ℓ).roots.card = 4 ∧ (monicEvenCounterpart k ℓ).roots.Nodup := by
  have h1 : 1 < betaZero k ℓ := one_lt_betaZero hk.pos hℓ
  let S : Finset ℝ := {betaZero k ℓ, -betaZero k ℓ, (betaZero k ℓ)⁻¹, -(betaZero k ℓ)⁻¹}
  have hS : S.card = 4 := card_four_of_one_lt h1
  rw [← hS]
  exact card_real_roots_two_or_three (monicEvenCounterpart_ne_zero k ℓ)
    (separable_monicEvenCounterpart hk.pos hℓ) fun x ↦ by
      simpa [S] using isRoot_real_monicEvenCounterpart_iff_of_odd_k hk hℓ x

/-- For even `k ≥ 1` and even `ℓ ≥ 1`, the real roots of `monicEvenCounterpart k ℓ` are precisely
`-1`, `1`, `± betaZero k ℓ`, and `± (betaZero k ℓ)⁻¹`. -/
theorem isRoot_real_monicEvenCounterpart_iff_of_even_even {k ℓ : ℕ} (hk1 : 1 ≤ k) (hke : Even k)
    (hℓe : Even ℓ) (hℓ1 : 1 ≤ ℓ) (x : ℝ) :
    (monicEvenCounterpart k ℓ).IsRoot x ↔
      x = -1 ∨ x = 1 ∨ x = betaZero k ℓ ∨ x = -betaZero k ℓ ∨
      x = (betaZero k ℓ)⁻¹ ∨ x = -(betaZero k ℓ)⁻¹ := by
  rw [IsRoot.def, eval_monicEvenCounterpart_eq_zero_iff,
    show (ramanujanVariantPoly k ℓ).eval (x ^ 2) = 0 ↔ (ramanujanVariantPoly k ℓ).IsRoot (x ^ 2)
      from Iff.rfl,
    isRoot_real_ramanujanVariantPoly_iff_of_even_even hk1 hke hℓe hℓ1 (x ^ 2),
    sq_eq_one_iff, sq_eq_alphaZero_iff, sq_eq_inv_alphaZero_iff]
  tauto

/-- For even `k ≥ 1` and even `ℓ ≥ 1`, `monicEvenCounterpart k ℓ` has exactly 6 simple real
roots. -/
theorem card_roots_monicEvenCounterpart_of_even_even {k ℓ : ℕ} (hk1 : 1 ≤ k) (hke : Even k)
    (hℓe : Even ℓ) (hℓ1 : 1 ≤ ℓ) :
    (monicEvenCounterpart k ℓ).roots.card = 6 ∧ (monicEvenCounterpart k ℓ).roots.Nodup := by
  have h1 : 1 < betaZero k ℓ := one_lt_betaZero hk1 hℓ1
  let S : Finset ℝ := {-1, 1, betaZero k ℓ, -betaZero k ℓ, (betaZero k ℓ)⁻¹, -(betaZero k ℓ)⁻¹}
  have hS : S.card = 6 := card_six_of_one_lt h1
  rw [← hS]
  exact card_real_roots_two_or_three (monicEvenCounterpart_ne_zero k ℓ)
    (separable_monicEvenCounterpart hk1 hℓ1) fun x ↦ by
      simpa [S] using isRoot_real_monicEvenCounterpart_iff_of_even_even hk1 hke hℓe hℓ1 x

private lemma isRoot_real_monicEvenCounterpart_mem {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {x : ℝ} (hx : (monicEvenCounterpart k ℓ).IsRoot x) :
    x = -1 ∨ x = 1 ∨ x = betaZero k ℓ ∨ x = -betaZero k ℓ ∨
      x = (betaZero k ℓ)⁻¹ ∨ x = -(betaZero k ℓ)⁻¹ := by
  have hcx : aeval (x : ℂ) (monicEvenCounterpart k ℓ) = 0 := aeval_ofReal_eq_zero_iff.mpr hx
  rcases (unit_circle_and_separable_monicEvenCounterpart hk hℓ).1 (x : ℂ) hcx with
    h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (Complex.ofReal_inj.mp h)))
  · rw [← Complex.ofReal_neg, Complex.ofReal_inj] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rw [← Complex.ofReal_inv, Complex.ofReal_inj] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_inj] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `betaZero k ℓ` is the unique real root of
`monicEvenCounterpart k ℓ` in `(1, ∞)`. -/
theorem betaZero_eq_of_isRoot {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {β : ℝ} (hβ1 : 1 < β)
    (hβr : (monicEvenCounterpart k ℓ).IsRoot β) :
    betaZero k ℓ = β := by
  have h1 : 1 < betaZero k ℓ := one_lt_betaZero hk hℓ
  have hpos : 0 < betaZero k ℓ := zero_lt_one.trans h1
  have hinv_lt : (betaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hinv_pos : 0 < (betaZero k ℓ)⁻¹ := inv_pos.mpr hpos
  rcases isRoot_real_monicEvenCounterpart_mem hk hℓ hβr with
    rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `monicEvenCounterpart k ℓ` has a unique real root strictly greater
than `1`, namely `betaZero k ℓ`. -/
theorem existsUnique_gt_one_isRoot_monicEvenCounterpart {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ∃! β : ℝ, 1 < β ∧ (monicEvenCounterpart k ℓ).IsRoot β :=
  ⟨betaZero k ℓ, ⟨one_lt_betaZero hk hℓ, isRoot_betaZero_monicEvenCounterpart hk hℓ⟩,
    fun _ ⟨hβ1, hβr⟩ ↦ (betaZero_eq_of_isRoot hk hℓ hβ1 hβr).symm⟩

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `alphaZero k ℓ` is the unique real root of
`ramanujanVariantPoly k ℓ` in `(1, ∞)`. -/
theorem alphaZero_eq_of_isRoot {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {α : ℝ} (hα1 : 1 < α)
    (hαr : (ramanujanVariantPoly k ℓ).IsRoot α) :
    alphaZero k ℓ = α := by
  have h1 : 1 < alphaZero k ℓ := one_lt_alphaZero hk hℓ
  have hpos : 0 < alphaZero k ℓ := zero_lt_one.trans h1
  have hinv_lt : (alphaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  rcases isRoot_real_ramanujanVariantPoly_mem hk hℓ hαr with rfl | rfl | rfl | rfl <;> linarith

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `ramanujanVariantPoly k ℓ` has a unique real root strictly greater
than `1`, namely `alphaZero k ℓ`. -/
theorem existsUnique_gt_one_isRoot_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ∃! α : ℝ, 1 < α ∧ (ramanujanVariantPoly k ℓ).IsRoot α :=
  ⟨alphaZero k ℓ, ⟨one_lt_alphaZero hk hℓ, isRoot_alphaZero_ramanujanVariantPoly hk hℓ⟩,
    fun _ ⟨hα1, hαr⟩ ↦ (alphaZero_eq_of_isRoot hk hℓ hα1 hαr).symm⟩

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `betaZero k ℓ` bounds every real root of `monicEvenCounterpart k ℓ`
above. -/
theorem le_betaZero_of_isRoot {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {x : ℝ}
    (hx : (monicEvenCounterpart k ℓ).IsRoot x) :
    x ≤ betaZero k ℓ := by
  have h1 : 1 < betaZero k ℓ := one_lt_betaZero hk hℓ
  have hpos : 0 < betaZero k ℓ := zero_lt_one.trans h1
  have hinv_lt : (betaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hinv_pos : 0 < (betaZero k ℓ)⁻¹ := inv_pos.mpr hpos
  rcases isRoot_real_monicEvenCounterpart_mem hk hℓ hx with
    rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `betaZero k ℓ` is the greatest element of the real root set of
`monicEvenCounterpart k ℓ`. -/
theorem isGreatest_real_roots_monicEvenCounterpart {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    IsGreatest {x : ℝ | (monicEvenCounterpart k ℓ).IsRoot x} (betaZero k ℓ) :=
  ⟨isRoot_betaZero_monicEvenCounterpart hk hℓ, fun _ hx ↦ le_betaZero_of_isRoot hk hℓ hx⟩

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `alphaZero k ℓ` bounds every real root of
`ramanujanVariantPoly k ℓ` above. -/
theorem le_alphaZero_of_isRoot {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {x : ℝ}
    (hx : (ramanujanVariantPoly k ℓ).IsRoot x) :
    x ≤ alphaZero k ℓ := by
  have h1 : 1 < alphaZero k ℓ := one_lt_alphaZero hk hℓ
  have hpos : 0 < alphaZero k ℓ := zero_lt_one.trans h1
  have hinv_lt : (alphaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  rcases isRoot_real_ramanujanVariantPoly_mem hk hℓ hx with rfl | rfl | rfl | rfl <;> linarith

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `alphaZero k ℓ` is the greatest element of the real root set of
`ramanujanVariantPoly k ℓ`. -/
theorem isGreatest_real_roots_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    IsGreatest {x : ℝ | (ramanujanVariantPoly k ℓ).IsRoot x} (alphaZero k ℓ) :=
  ⟨isRoot_alphaZero_ramanujanVariantPoly hk hℓ, fun _ hx ↦ le_alphaZero_of_isRoot hk hℓ hx⟩

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `(alphaZero k ℓ)⁻¹` is the smallest positive real root of
`ramanujanVariantPoly k ℓ`. -/
theorem inv_alphaZero_le_of_isRoot_of_pos {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {x : ℝ}
    (hxpos : 0 < x) (hx : (ramanujanVariantPoly k ℓ).IsRoot x) :
    (alphaZero k ℓ)⁻¹ ≤ x := by
  have h1 : 1 < alphaZero k ℓ := one_lt_alphaZero hk hℓ
  have hpos : 0 < alphaZero k ℓ := zero_lt_one.trans h1
  have hinv_lt : (alphaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  rcases isRoot_real_ramanujanVariantPoly_mem hk hℓ hx with rfl | rfl | rfl | rfl <;> linarith

/-- Whenever `k` is odd or `ℓ` is even (all cases except `Even k ∧ Odd ℓ`, where `-1` is a root),
`(alphaZero k ℓ)⁻¹` bounds every real root of `ramanujanVariantPoly k ℓ` below. -/
theorem inv_alphaZero_le_of_isRoot {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hpar : Odd k ∨ Even ℓ) {x : ℝ} (hx : (ramanujanVariantPoly k ℓ).IsRoot x) :
    (alphaZero k ℓ)⁻¹ ≤ x := by
  have h1 : 1 < alphaZero k ℓ := one_lt_alphaZero hk hℓ
  have hpos : 0 < alphaZero k ℓ := zero_lt_one.trans h1
  have hinv_lt : (alphaZero k ℓ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  rcases isRoot_real_ramanujanVariantPoly_mem hk hℓ hx with rfl | rfl | rfl | rfl
  · linarith
  · rcases hpar with hko | hℓe
    · rcases Nat.even_or_odd ℓ with hℓe | hℓo
      · exact False.elim ((eval_neg_one_ramanujanVariantPoly_pos_of_even hℓe).ne' hx)
      · exact False.elim (eval_neg_one_ramanujanVariantPoly_ne_zero_of_odd hko hℓo hx)
    · exact False.elim ((eval_neg_one_ramanujanVariantPoly_pos_of_even hℓe).ne' hx)
  · linarith
  · exact le_rfl

end RealZeroClassification

/-! ### Murty–Smyth–Wang Theorem for Classical Ramanujan Polynomials -/

section MurtySmythWang

/-- Explicit formula for the degree-`2` classical Ramanujan polynomial:
`classicalRamanujanPoly 0 = C (1 / 12) * (X ^ 2 + 1)`. -/
theorem classicalRamanujanPoly_zero :
    classicalRamanujanPoly 0 = C (1 / 12 : ℝ) * (X ^ 2 + 1) := by
  rw [classicalRamanujanPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [bernoulli_zero, bernoulli_two, Nat.factorial]
  ring

private lemma classicalRamanujanPoly_eq_C_mul_monicEvenCounterpart (k : ℕ) :
    classicalRamanujanPoly k =
      C ((ramanujanVariantPoly k 1).leadingCoeff) * monicEvenCounterpart k 1 := by
  have hlc : (ramanujanVariantPoly k 1).leadingCoeff =
      ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) := by
    rw [leadingCoeff_ramanujanVariantPoly, pow_one, show (1 + 1) * (k + 1) = 2 * (k + 1) by ring,
      pow_mul, neg_one_sq, one_pow, one_mul]
  have hne : ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ≠ 0 := by
    have h := leadingCoeff_ramanujanVariantPoly_ne_zero k 1
    rwa [hlc] at h
  rw [monicEvenCounterpart_def, classicalRamanujanPoly_eq_comp_X_sq, ← mul_assoc, ← C_mul, hlc,
    pow_one, show (1 + 1) * (k + 1) = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow,
    mul_div_cancel₀ _ hne, C_1, one_mul]

/-- Base case `k = 0` of the Murty–Smyth–Wang theorem: `classicalRamanujanPoly 0` is separable
over `ℂ`, has complex roots `± i` on the unit circle, and has no real roots. -/
theorem murty_smyth_wang_zero :
    ((classicalRamanujanPoly 0).map (algebraMap ℝ ℂ)).Separable ∧
      (∀ z : ℂ, aeval z (classicalRamanujanPoly 0) = 0 → z = Complex.I ∨ z = -Complex.I) ∧
      (∀ z : ℂ, aeval z (classicalRamanujanPoly 0) = 0 → ‖z‖ = 1) ∧
      (∀ x : ℝ, ¬ (classicalRamanujanPoly 0).IsRoot x) := by
  have hsepX : (X ^ 2 + 1 : ℂ[X]).Separable := by
    have h := separable_X_pow_sub_C (-1 : ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by norm_num)
    simpa [sub_eq_add_neg, C_neg, C_1] using h
  have hmap : (classicalRamanujanPoly 0).map (algebraMap ℝ ℂ) = C (1 / 12 : ℂ) * (X ^ 2 + 1) := by
    rw [classicalRamanujanPoly_zero, Polynomial.map_mul, map_C, Polynomial.map_add,
      Polynomial.map_pow, map_X, Polynomial.map_one]
    norm_num
  have hsep : ((classicalRamanujanPoly 0).map (algebraMap ℝ ℂ)).Separable := by
    rw [hmap]
    exact Separable.unit_mul (isUnit_C.mpr (by norm_num)) hsepX
  have hroots : ∀ z : ℂ, aeval z (classicalRamanujanPoly 0) = 0 →
      z = Complex.I ∨ z = -Complex.I := by
    intro z hz
    rw [classicalRamanujanPoly_zero, map_mul, aeval_C, map_add, map_pow, aeval_X, map_one,
      mul_eq_zero] at hz
    rcases hz with h12 | hz2
    · norm_num at h12
    · have hsq : z ^ 2 = Complex.I ^ 2 := by
        rw [Complex.I_sq]
        exact eq_neg_of_add_eq_zero_left hz2
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  refine ⟨hsep, hroots, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hroots z hz with rfl | rfl <;> simp
  · rw [IsRoot.def, classicalRamanujanPoly_zero, eval_mul, eval_C, eval_add, eval_pow, eval_X,
      eval_one] at hx
    nlinarith [sq_nonneg x]

/-- For every integer `k ≥ 0`, every non-real complex zero of `classicalRamanujanPoly k` lies on
the unit circle `‖z‖ = 1`, and `(classicalRamanujanPoly k).map (algebraMap ℝ ℂ)` is separable. -/
theorem murty_smyth_wang_nonreal_zeros (k : ℕ) :
    (∀ z : ℂ, aeval z (classicalRamanujanPoly k) = 0 → z.im ≠ 0 → ‖z‖ = 1) ∧
      ((classicalRamanujanPoly k).map (algebraMap ℝ ℂ)).Separable := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun z hz _ ↦ murty_smyth_wang_zero.2.2.1 z hz, murty_smyth_wang_zero.1⟩
  · have hmain := unit_circle_and_separable_monicEvenCounterpart hk le_rfl
    have heq := classicalRamanujanPoly_eq_C_mul_monicEvenCounterpart k
    have hlc_ne : (ramanujanVariantPoly k 1).leadingCoeff ≠ 0 :=
      leadingCoeff_ramanujanVariantPoly_ne_zero k 1
    have hsep : ((classicalRamanujanPoly k).map (algebraMap ℝ ℂ)).Separable := by
      rw [heq, Polynomial.map_mul, map_C]
      exact Separable.unit_mul (isUnit_C.mpr (Complex.ofReal_ne_zero.mpr hlc_ne).isUnit) hmain.2
    refine ⟨fun z hz hzim ↦ ?_, hsep⟩
    have hmz : aeval z (monicEvenCounterpart k 1) = 0 := by
      rw [heq, map_mul, aeval_C, mul_eq_zero,
        or_iff_right (by simpa using hlc_ne)] at hz
      exact hz
    rcases hmain.1 z hmz with rfl | rfl | rfl | rfl | hnorm
    · exact False.elim (hzim (Complex.ofReal_im _))
    · exact False.elim (hzim (by simp))
    · exact False.elim (hzim (by rw [← Complex.ofReal_inv, Complex.ofReal_im]))
    · exact False.elim (hzim (by rw [Complex.neg_im, ← Complex.ofReal_inv, Complex.ofReal_im,
        neg_zero]))
    · exact hnorm

/-- For every integer `k ≥ 1`, `classicalRamanujanPoly k` has exactly four simple real zeros
`± betaZero k 1` and `± (betaZero k 1)⁻¹`, with `betaZero k 1 ∈ Set.Ioo 2 (22 / 10)`. -/
theorem murty_smyth_wang_real_zeros {k : ℕ} (hk : 1 ≤ k) :
    (∀ x : ℝ, (classicalRamanujanPoly k).IsRoot x ↔
      x = betaZero k 1 ∨ x = -betaZero k 1 ∨ x = (betaZero k 1)⁻¹ ∨ x = -(betaZero k 1)⁻¹) ∧
    (classicalRamanujanPoly k).roots.card = 4 ∧
    (classicalRamanujanPoly k).roots.Nodup ∧
    1 < betaZero k 1 ∧
    betaZero k 1 ∈ Set.Ioo (2 : ℝ) (22 / 10) := by
  have heq := classicalRamanujanPoly_eq_C_mul_monicEvenCounterpart k
  have hlc_ne : (ramanujanVariantPoly k 1).leadingCoeff ≠ 0 :=
    leadingCoeff_ramanujanVariantPoly_ne_zero k 1
  have hroots_eq : (classicalRamanujanPoly k).roots = (monicEvenCounterpart k 1).roots := by
    rw [heq, roots_C_mul _ hlc_ne]
  have hiff : ∀ x : ℝ, (classicalRamanujanPoly k).IsRoot x ↔
      x = betaZero k 1 ∨ x = -betaZero k 1 ∨ x = (betaZero k 1)⁻¹ ∨ x = -(betaZero k 1)⁻¹ := by
    intro x
    rw [IsRoot.def, heq, eval_mul, eval_C, mul_eq_zero, or_iff_right hlc_ne]
    exact isRoot_real_monicEvenCounterpart_iff_of_odd hk odd_one (one_lt_betaZero hk le_rfl)
      (isRoot_betaZero_monicEvenCounterpart hk le_rfl) x
  have hcard : (classicalRamanujanPoly k).roots.card = 4 := by
    rw [hroots_eq]
    exact card_roots_monicEvenCounterpart_of_odd hk odd_one
  have hnodup : (classicalRamanujanPoly k).roots.Nodup := by
    rw [hroots_eq]
    exact nodup_roots (separable_monicEvenCounterpart hk le_rfl)
  exact ⟨hiff, hcard, hnodup, one_lt_betaZero hk le_rfl,
    ⟨two_lt_betaZero_of_one hk, betaZero_lt_of_one hk⟩⟩

/-- Murty–Smyth–Wang theorem for the classical Ramanujan polynomials `classicalRamanujanPoly k`:
for all `k ≥ 0`, every non-real zero lies on the unit circle and all zeros are simple; for all
`k ≥ 1`, the real zeros are precisely the four simple roots `± betaZero k 1` and
`± (betaZero k 1)⁻¹` with `betaZero k 1 ∈ Set.Ioo 2 (22 / 10)`; and `betaZero k 1 → 2` as
`k → ∞`. -/
theorem murty_smyth_wang :
    (∀ k : ℕ, (∀ z : ℂ, aeval z (classicalRamanujanPoly k) = 0 → z.im ≠ 0 → ‖z‖ = 1) ∧
      ((classicalRamanujanPoly k).map (algebraMap ℝ ℂ)).Separable) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ x : ℝ, (classicalRamanujanPoly k).IsRoot x ↔
        x = betaZero k 1 ∨ x = -betaZero k 1 ∨ x = (betaZero k 1)⁻¹ ∨ x = -(betaZero k 1)⁻¹) ∧
      (classicalRamanujanPoly k).roots.card = 4 ∧
      (classicalRamanujanPoly k).roots.Nodup ∧
      betaZero k 1 ∈ Set.Ioo (2 : ℝ) (22 / 10)) ∧
    Tendsto (fun k ↦ betaZero k 1) atTop (𝓝 2) := by
  refine ⟨murty_smyth_wang_nonreal_zeros, fun k hk ↦ ?_, tendsto_betaZero_one⟩
  obtain ⟨hiff, hcard, hnodup, _, hIoo⟩ := murty_smyth_wang_real_zeros hk
  exact ⟨hiff, hcard, hnodup, hIoo⟩

end MurtySmythWang

/-! ### Non-Vacuity and Concrete Witness Computations -/

section ConcreteWitnesses

/-- For every `k ≥ 3` and `ℓ ≥ 1`, `ramanujanVariantPoly k ℓ` has at least one genuine non-real
complex zero on the unit circle `‖z‖ = 1`, confirming that `MajiSarkarConjecture` and
`unit_circle_and_separable_ramanujanVariantPoly` are non-vacuous for every `k ≥ 3`. -/
theorem exists_nonreal_unitCircle_root_ramanujanVariantPoly {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    ∃ z : ℂ, aeval z (ramanujanVariantPoly k ℓ) = 0 ∧ z.im ≠ 0 ∧ ‖z‖ = 1 := by
  classical
  have hk1 : 1 ≤ k := by omega
  let U : Finset ℂ := ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).roots.toFinset.filter
    (fun z ↦ ‖z‖ = 1)
  have hU_card : U.card = k - 1 := card_unitCircle_roots_ramanujanVariantPoly hk1 hℓ
  have hU_gt : 1 < U.card := by omega
  by_contra hno
  push Not at hno
  have hsub : U ⊆ ({1, -1} : Finset ℂ) := by
    intro z hz
    have hmem := hz
    rw [Finset.mem_filter, Multiset.mem_toFinset,
      mem_roots (map_ne_zero (ramanujanVariantPoly_ne_zero k ℓ)), ← aeval_eq_zero_iff_isRoot_map]
      at hmem
    have him : z.im = 0 := by
      by_contra him'
      exact hno z hmem.1 him' hmem.2
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hnorm : ‖(z.re : ℂ)‖ = 1 := hz_real ▸ hmem.2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at hnorm
    rcases hnorm with hr | hr
    · rw [hz_real, hr]; simp
    · rw [hz_real, hr]; simp
  have hle : U.card ≤ ({1, -1} : Finset ℂ).card := Finset.card_le_card hsub
  have h2 : ({1, -1} : Finset ℂ).card ≤ 2 := Finset.card_le_two
  have hex_one_and_neg_one : (1 : ℂ) ∈ U ∧ (-1 : ℂ) ∈ U := by
    by_contra hnot
    have hcard_le_one : U.card ≤ 1 := by
      rcases not_and_or.mp hnot with h1 | hm1
      · have hsub1 : U ⊆ ({-1} : Finset ℂ) := fun z hz ↦ by
          have hz2 := hsub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz2 ⊢
          rcases hz2 with rfl | rfl
          · exact False.elim (h1 hz)
          · rfl
        exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
      · have hsub1 : U ⊆ ({1} : Finset ℂ) := fun z hz ↦ by
          have hz2 := hsub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz2 ⊢
          rcases hz2 with rfl | rfl
          · rfl
          · exact False.elim (hm1 hz)
        exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
    omega
  have hr1 : (ramanujanVariantPoly k ℓ).eval 1 = 0 := by
    have hm1 := hex_one_and_neg_one.1
    rw [Finset.mem_filter, Multiset.mem_toFinset,
      mem_roots (map_ne_zero (ramanujanVariantPoly_ne_zero k ℓ)),
      ← aeval_eq_zero_iff_isRoot_map, ← Complex.ofReal_one] at hm1
    exact aeval_ofReal_eq_zero_iff.mp hm1.1
  have hrm1 : (ramanujanVariantPoly k ℓ).eval (-1) = 0 := by
    have hm1 := hex_one_and_neg_one.2
    rw [Finset.mem_filter, Multiset.mem_toFinset,
      mem_roots (map_ne_zero (ramanujanVariantPoly_ne_zero k ℓ)),
      ← aeval_eq_zero_iff_isRoot_map, ← Complex.ofReal_one, ← Complex.ofReal_neg] at hm1
    exact aeval_ofReal_eq_zero_iff.mp hm1.1
  rcases Nat.even_or_odd ℓ with hℓe | hℓo
  · exact (eval_neg_one_ramanujanVariantPoly_pos_of_even hℓe).ne' hrm1
  · have hlt := eval_one_monicEvenCounterpart_lt_zero_of_odd hk1 hℓo
    rw [← one_pow 2, ← eval_monicEvenCounterpart_eq_zero_iff] at hr1
    exact hlt.ne hr1

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

private lemma bernoulli_six : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [sum_range_succ, sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_four] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5)] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [sum_range_succ, sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_four, bernoulli_six] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7)] at h
  norm_num [Nat.choose] at h; linarith

/-- Explicit factorization `R_{1,1}(x) = (-1 / 720) * (x ^ 2 - 5 * x + 1)`. -/
theorem ramanujanVariantPoly_one_one :
    ramanujanVariantPoly 1 1 = C (-1 / 720 : ℝ) * (X ^ 2 - C 5 * X + 1) := by
  rw [ramanujanVariantPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [bernoulli_zero, bernoulli_two, bernoulli_four, Nat.factorial]
  have hc2 : C (1 / 144 : ℝ) = C (1 / 720 : ℝ) * C 5 := by rw [← C_mul]; norm_num
  rw [hc2]
  ring

/-- Exact closed form `alphaZero 1 1 = (5 + Real.sqrt 21) / 2`. -/
theorem alphaZero_one_one : alphaZero 1 1 = (5 + Real.sqrt 21) / 2 := by
  have hr := eval_alphaZero_ramanujanVariantPoly (k := 1) (ℓ := 1) le_rfl le_rfl
  rw [ramanujanVariantPoly_one_one, eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X,
    eval_mul, eval_C, eval_X, eval_one, mul_eq_zero, or_iff_right (by norm_num)] at hr
  have ha1 : 1 < alphaZero 1 1 := one_lt_alphaZero le_rfl le_rfl
  have hsq : (2 * alphaZero 1 1 - 5) ^ 2 = (Real.sqrt 21) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · linarith
  · have h4 : (4 : ℝ) < Real.sqrt 21 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- Explicit factorization
`R_{3,1}(x) = (-1 / 3628800) * (x ^ 2 + x + 1) * (3 * x ^ 2 - 13 * x + 3)`. -/
theorem ramanujanVariantPoly_three_one :
    ramanujanVariantPoly 3 1 =
      C (-1 / 3628800 : ℝ) * ((X ^ 2 + X + 1) * (C 3 * X ^ 2 - C 13 * X + C 3)) := by
  rw [ramanujanVariantPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [bernoulli_zero, bernoulli_two, bernoulli_four, bernoulli_six, bernoulli_eight,
    Nat.factorial]
  have hc0 : C (1 / 1209600 : ℝ) = C (1 / 3628800 : ℝ) * C 3 := by rw [← C_mul]; norm_num
  have hc1 : C (1 / 362880 : ℝ) = C (1 / 3628800 : ℝ) * C 10 := by rw [← C_mul]; norm_num
  have hc2 : C (1 / 518400 : ℝ) = C (1 / 3628800 : ℝ) * (C 10 - C 3) := by
    rw [← C_sub, ← C_mul]; norm_num
  have hc13 : C (13 : ℝ) = C 10 + C 3 := by rw [← C_add]; norm_num
  rw [hc0, hc1, hc2, hc13]
  ring

/-- Exact closed form `alphaZero 3 1 = (13 + Real.sqrt 133) / 6`. -/
theorem alphaZero_three_one : alphaZero 3 1 = (13 + Real.sqrt 133) / 6 := by
  have hr := eval_alphaZero_ramanujanVariantPoly (k := 3) (ℓ := 1) (by decide) le_rfl
  rw [ramanujanVariantPoly_three_one, eval_mul, eval_C, eval_mul, mul_eq_zero,
    or_iff_right (by norm_num), mul_eq_zero] at hr
  have ha1 : 1 < alphaZero 3 1 := one_lt_alphaZero (by decide) le_rfl
  have hpos_fac : (alphaZero 3 1) ^ 2 + alphaZero 3 1 + 1 ≠ 0 := by nlinarith
  have hquad : 3 * (alphaZero 3 1) ^ 2 - 13 * alphaZero 3 1 + 3 = 0 := by
    rcases hr with hbad | hok
    · exact False.elim (hpos_fac (by simpa using hbad))
    · simpa using hok
  have hsq : (6 * alphaZero 3 1 - 13) ^ 2 = (Real.sqrt 133) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · linarith
  · have h7 : (7 : ℝ) < Real.sqrt 133 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- Concrete non-vacuity witness at `(k, ℓ) = (3, 1)`: the primitive cube root of unity
`(-1 + i * sqrt 3) / 2` is a non-real unit-circle root of `ramanujanVariantPoly 3 1`, while
`alphaZero 3 1 = (13 + sqrt 133) / 6 > 1` is its real root outside the unit circle. -/
theorem witness_nonreal_unitCircle_three_one :
    let z₀ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
    aeval z₀ (ramanujanVariantPoly 3 1) = 0 ∧
      z₀.im ≠ 0 ∧
      ‖z₀‖ = 1 ∧
      1 < alphaZero 3 1 ∧
      aeval (alphaZero 3 1 : ℂ) (ramanujanVariantPoly 3 1) = 0 := by
  intro z₀
  have hsqrt3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcyc : z₀ ^ 2 + z₀ + 1 = 0 := by
    dsimp only [z₀]
    calc ((-1 + Complex.I * Real.sqrt 3) / 2) ^ 2 + (-1 + Complex.I * Real.sqrt 3) / 2 + 1
        = (1 - 2 * Complex.I * Real.sqrt 3 + Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 +
            2 * (-1 + Complex.I * Real.sqrt 3) + 4) / 4 := by ring
      _ = (1 - 2 * Complex.I * Real.sqrt 3 + (-1) * 3 + 2 * (-1 + Complex.I * Real.sqrt 3) + 4) /
            4 := by rw [Complex.I_sq, hsqrt3]
      _ = 0 := by ring
  have hz_root : aeval z₀ (ramanujanVariantPoly 3 1) = 0 := by
    rw [ramanujanVariantPoly_three_one, map_mul, map_mul, map_add, map_add, map_pow, aeval_X,
      map_one, hcyc, zero_mul, mul_zero]
  have him : z₀.im ≠ 0 := by
    dsimp only [z₀]
    have hzim : ((-1 + Complex.I * Real.sqrt 3) / 2).im = Real.sqrt 3 / 2 := by
      simp [Complex.add_im, Complex.mul_im]
    rw [hzim]
    positivity
  have hnorm_sq : Complex.normSq z₀ = 1 := by
    dsimp only [z₀]
    rw [Complex.normSq_apply]
    have hzre : ((-1 + Complex.I * Real.sqrt 3) / 2).re = -1 / 2 := by
      simp [Complex.add_re, Complex.mul_re]
    have hzim : ((-1 + Complex.I * Real.sqrt 3) / 2).im = Real.sqrt 3 / 2 := by
      simp [Complex.add_im, Complex.mul_im]
    rw [hzre, hzim]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hnorm : ‖z₀‖ = 1 := by
    have hsq : ‖z₀‖ ^ 2 = 1 ^ 2 := by rw [one_pow, Complex.sq_norm, hnorm_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · linarith [norm_nonneg z₀]
  exact ⟨hz_root, him, hnorm, one_lt_alphaZero (by decide) le_rfl,
    (aeval_alphaZero_and_inv_eq_zero (k := 3) (ℓ := 1) (by decide) le_rfl).1⟩

end ConcreteWitnesses

end Papers.arxiv_2507_12080
