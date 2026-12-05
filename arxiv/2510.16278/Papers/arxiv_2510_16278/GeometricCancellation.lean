module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16278.Cones
public import Papers.arxiv_2510_16278.Defs
public import Papers.arxiv_2510_16278.ReducedInequalities

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Cancellation and Face Characterizations

Formalization of Section 9 (`\label{ecua:cancelacion parcial}` through
`\label{prop:cancelacion geometrica}`) of *On the computation of Kronecker coefficients I:
column-row polytopes* (`arXiv:2510.16278`) under standard Lean axioms.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{ecua:cancelacion parcial}`: `rowMarginal_perturbZ`, `colMarginal_perturbZ`,
  `levelMarginal_perturbZ_{zero,one,of_two_le}`, `mem_marginalAffineSpace_cancelMap_iff`,
  `bijOn_cancelMap_marginalAffineSpace`.
* `\label{lema:cara-menos}` & faces: `cancelMap_mem_crPolytope_iff{_of_eq,_of_lt,_last_lt}`,
  `cancelMap_mem_crPolytope_iff_notMem_facesMinus`.
* `\label{lema:cara-mas}` & faces: `sub_perturbZ_mem_crPolytope{_zero,}_iff`,
  `sub_perturbZ_mem_crPolytope_iff_notMem_facesPlus`.
* `\label{prop:cancelacion geometrica}`: `intPointCount_crPolytope_sub_eq_faces`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_16278

/-! ### Marginals of `perturbZ` and affine bijection on marginal spaces -/

private lemma sum_fin_val_eq {p : ℕ} (ℓ : Fin p) (a : ℝ) :
    (∑ i : Fin p, if i.1 = ℓ.1 then a else 0) = a := by
  rw [Finset.sum_eq_single ℓ] <;> simp +contextual [Fin.ext_iff]

private lemma sum_fin_add_eq {q : ℕ} (ℓ c : ℕ) (hℓ : ℓ < q) (i : ℕ) (a : ℝ) :
    (∑ j : Fin q, if i + j.1 + c = ℓ then a else 0) = if i + c ≤ ℓ then a else 0 := by
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨ℓ - i - c, by omega⟩]
    · simp [show i + (ℓ - i - c) + c = ℓ by omega]
    · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private lemma row_sum_perturbZ_zero {p q r : ℕ} {ℓ : Fin p} (hℓ : ℓ.1 < q) {k : Fin r}
    (hk : k.1 = 0) (i : Fin p) :
    (∑ j : Fin q, perturbZ p q r ℓ k i j) = if i.1 = ℓ.1 then -1 else 0 := by
  have hs (j : Fin q) : perturbZ p q r ℓ k i j = (if i.1 + j.1 + 1 = ℓ.1 then (1 : ℝ) else 0) +
      (if i.1 + j.1 + 0 = ℓ.1 then (-1 : ℝ) else 0) := by
    rw [perturbZ_apply, hk]; simp only [show (0 : ℕ) ≠ 1 by omega, false_and, ↓reduceIte,
      true_and, Nat.add_zero]; split_ifs <;> first | ring1 | (exfalso; omega)
  simp_rw [hs, Finset.sum_add_distrib, sum_fin_add_eq ℓ.1 1 hℓ i.1,
    sum_fin_add_eq ℓ.1 0 hℓ i.1]; simp only [Nat.add_zero]; split_ifs <;> first | ring1 | omega

private lemma row_sum_perturbZ_one {p q r : ℕ} {ℓ : Fin p} (hℓ : ℓ.1 < q) {k : Fin r}
    (hk : k.1 = 1) (i : Fin p) :
    (∑ j : Fin q, perturbZ p q r ℓ k i j) = if i.1 = ℓ.1 then 1 else 0 := by
  rw [Finset.sum_eq_single ⟨ℓ.1, hℓ⟩] <;> simp +contextual [perturbZ_apply, hk, Fin.ext_iff]

private lemma perturbZ_of_two_le {p q r : ℕ} (ℓ : Fin p) {k : Fin r} (hk : 2 ≤ k.1)
    (i : Fin p) (j : Fin q) : perturbZ p q r ℓ k i j = 0 := by
  rw [perturbZ_apply]; simp [show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega]

private lemma rowMarginal_perturbZ_of_lt {p q r : ℕ} (hr : 2 ≤ r) {ℓ : Fin p} (hℓ : ℓ.1 < q)
    (i : Fin p) : rowMarginal (perturbZ p q r ℓ) i = 0 := by
  rw [rowMarginal_apply, ← Finset.sum_subset
    (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, hr⟩} : Finset (Fin r)))]
  · rw [Finset.sum_pair (by simp [Fin.ext_iff]), row_sum_perturbZ_zero hℓ rfl i,
      row_sum_perturbZ_one hℓ rfl i]; split_ifs <;> ring1
  · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
    exact Finset.sum_eq_zero fun j _ ↦ perturbZ_of_two_le ℓ (by omega) i j

/-- Levelwise transposition of `perturbZ p q r ℓ` yields `perturbZ q p r ℓ` when `p ≤ q`. -/
theorem transpose3_perturbZ {p q r : ℕ} (hpq : p ≤ q) (ℓ : Fin p) :
    transpose3 (perturbZ p q r ℓ) = perturbZ q p r ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩ := by
  ext k j i; rw [transpose3_apply, perturbZ_apply, perturbZ_apply]; simp [add_comm, and_comm]

/-- Every row marginal of `perturbZ p q r ℓ` vanishes when `2 ≤ r` and `p ≤ q`. -/
theorem rowMarginal_perturbZ {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p) (i : Fin p) :
    rowMarginal (perturbZ p q r ℓ) i = 0 :=
  rowMarginal_perturbZ_of_lt hr (lt_of_lt_of_le ℓ.isLt hpq) i

/-- Every column marginal of `perturbZ p q r ℓ` vanishes when `2 ≤ r` and `p ≤ q`. -/
theorem colMarginal_perturbZ {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p) (j : Fin q) :
    colMarginal (perturbZ p q r ℓ) j = 0 := by
  rw [← rowMarginal_transpose3, transpose3_perturbZ hpq ℓ]
  exact rowMarginal_perturbZ_of_lt hr (ℓ := ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩) ℓ.isLt j

/-- The first level marginal of `perturbZ p q r ℓ` equals `-1` when `2 ≤ r` and `p ≤ q`. -/
theorem levelMarginal_perturbZ_zero {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p) :
    levelMarginal (perturbZ p q r ℓ) ⟨0, by omega⟩ = -1 := by
  rw [levelMarginal_apply]; simp_rw [row_sum_perturbZ_zero (lt_of_lt_of_le ℓ.isLt hpq)
    (k := (⟨0, by omega⟩ : Fin r)) rfl]; exact sum_fin_val_eq ℓ (-1)

/-- The second level marginal of `perturbZ p q r ℓ` equals `1` when `2 ≤ r` and `p ≤ q`. -/
theorem levelMarginal_perturbZ_one {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p) :
    levelMarginal (perturbZ p q r ℓ) ⟨1, hr⟩ = 1 := by
  rw [levelMarginal_apply]; simp_rw [row_sum_perturbZ_one (lt_of_lt_of_le ℓ.isLt hpq)
    (k := (⟨1, hr⟩ : Fin r)) rfl]; exact sum_fin_val_eq ℓ 1

/-- Every higher level marginal (`2 ≤ k.1`) of `perturbZ p q r ℓ` vanishes. -/
theorem levelMarginal_perturbZ_of_two_le {p q r : ℕ} (ℓ : Fin p) {k : Fin r} (hk : 2 ≤ k.1) :
    levelMarginal (perturbZ p q r ℓ) k = 0 := by
  rw [levelMarginal_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ perturbZ_of_two_le ℓ hk _ _

/-- `cancelMap p q r ℓ` preserves row marginals when `2 ≤ r` and `p ≤ q`. -/
theorem rowMarginal_cancelMap {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) : rowMarginal (cancelMap p q r ℓ X) = rowMarginal X := by
  ext i; have hz := rowMarginal_perturbZ hr hpq ℓ i; simp only [cancelMap_def,
    rowMarginal_apply, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib] at hz ⊢; linarith

/-- `cancelMap p q r ℓ` preserves column marginals when `2 ≤ r` and `p ≤ q`. -/
theorem colMarginal_cancelMap {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) : colMarginal (cancelMap p q r ℓ X) = colMarginal X := by
  ext j; have hz := colMarginal_perturbZ hr hpq ℓ j; simp only [cancelMap_def,
    colMarginal_apply, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib] at hz ⊢; linarith

/-- `cancelMap p q r ℓ` decreases the first level marginal by `1`. -/
theorem levelMarginal_cancelMap_zero {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) :
    levelMarginal (cancelMap p q r ℓ X) ⟨0, by omega⟩ = levelMarginal X ⟨0, by omega⟩ - 1 := by
  have hz := levelMarginal_perturbZ_zero hr hpq ℓ; simp only [cancelMap_def, levelMarginal_apply,
    Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib] at hz ⊢; linarith

/-- `cancelMap p q r ℓ` increases the second level marginal by `1`. -/
theorem levelMarginal_cancelMap_one {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) :
    levelMarginal (cancelMap p q r ℓ X) ⟨1, hr⟩ = levelMarginal X ⟨1, hr⟩ + 1 := by
  have hz := levelMarginal_perturbZ_one hr hpq ℓ; simp only [cancelMap_def, levelMarginal_apply,
    Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib] at hz ⊢; linarith

/-- `cancelMap p q r ℓ` preserves level marginals at levels `k ≥ 2`. -/
theorem levelMarginal_cancelMap_of_two_le {p q r : ℕ} (ℓ : Fin p) (X : Tensor3 p q r ℝ)
    {k : Fin r} (hk : 2 ≤ k.1) : levelMarginal (cancelMap p q r ℓ X) k = levelMarginal X k := by
  have hz := levelMarginal_perturbZ_of_two_le (q := q) ℓ hk; simp only [cancelMap_def,
    levelMarginal_apply, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib] at hz ⊢; linarith

/-- Membership of `cancelMap _ _ _ ℓ X` in `marginalAffineSpace lam mu tau` is equivalent to
membership of `X` in `marginalAffineSpace lam mu tauBar` (`ecua:cancelacion parcial`). -/
theorem mem_marginalAffineSpace_cancelMap_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    cancelMap lam.parts.card mu.parts.card r ℓ X ∈ marginalAffineSpace lam mu tau ↔
      X ∈ marginalAffineSpace lam mu tauBar := by
  simp only [mem_marginalAffineSpace_iff, rowMarginal_cancelMap hr hpq,
    colMarginal_cancelMap hr hpq, funext_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have h0 : (tauBar ⟨0, by omega⟩ : ℝ) = (tau ⟨0, by omega⟩ : ℝ) + 1 := by exact_mod_cast htau0
  have h1 : (tau ⟨1, hr⟩ : ℝ) = (tauBar ⟨1, hr⟩ : ℝ) + 1 := by exact_mod_cast htau1
  rcases hk : k.1 with _ | _ | _
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk, levelMarginal_cancelMap_zero hr hpq ℓ X]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [show k = ⟨1, hr⟩ from Fin.ext hk, levelMarginal_cancelMap_one hr hpq ℓ X]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [levelMarginal_cancelMap_of_two_le ℓ X (by omega), htau2 k (by omega)]

/-- Membership of `X - perturbZ _ _ _ ℓ` in `marginalAffineSpace lam mu tauBar` is equivalent to
membership of `X` in `marginalAffineSpace lam mu tau`. -/
theorem mem_marginalAffineSpace_sub_perturbZ_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X - perturbZ lam.parts.card mu.parts.card r ℓ ∈ marginalAffineSpace lam mu tauBar ↔
      X ∈ marginalAffineSpace lam mu tau := by
  have h := mem_marginalAffineSpace_cancelMap_iff hr hpq htau0 htau1 htau2 ℓ
    (X := X - perturbZ lam.parts.card mu.parts.card r ℓ)
  rw [cancelMap_def, sub_add_cancel] at h; exact h.symm

/-- `cancelMap _ _ _ ℓ` restricts to a bijection between `marginalAffineSpace lam mu tauBar`
and `marginalAffineSpace lam mu tau` (`ecua:cancelacion parcial`). -/
theorem bijOn_cancelMap_marginalAffineSpace {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) :
    Set.BijOn (cancelMap lam.parts.card mu.parts.card r ℓ)
      (marginalAffineSpace lam mu tauBar) (marginalAffineSpace lam mu tau) :=
  ⟨fun _ hX ↦ (mem_marginalAffineSpace_cancelMap_iff hr hpq htau0 htau1 htau2 ℓ).mpr hX,
    (cancelMap_injective _ _ _ ℓ).injOn, fun Y hY ↦ ⟨Y - perturbZ _ _ _ ℓ,
      (mem_marginalAffineSpace_sub_perturbZ_iff hr hpq htau0 htau1 htau2 ℓ).mpr hY,
      by rw [cancelMap_def, sub_add_cancel]⟩⟩

/-- Subtracting `perturbZ p q r ℓ` preserves tensor integrality in both directions. -/
theorem isIntTensor_sub_perturbZ_iff {p q r : ℕ} (ℓ : Fin p) {X : Tensor3 p q r ℝ} :
    IsIntTensor (X - perturbZ p q r ℓ) ↔ IsIntTensor X := by
  have h := isIntTensor_cancelMap_iff ℓ (X := X - perturbZ p q r ℓ)
  rw [cancelMap_def, sub_add_cancel] at h; exact h.symm

/-! ### Shifts on vanishing, anti-diagonal constancy, `diagEntry`, and reduced sums -/

/-- `perturbZ p q r ℓ` satisfies the column and row vanishing conditions when `p ≤ q`. -/
theorem satisfiesVanishing_perturbZ {p q r : ℕ} (hpq : p ≤ q) (ℓ : Fin p) :
    SatisfiesVanishing (perturbZ p q r ℓ) := by
  rw [satisfiesVanishing_iff_entries]
  have hcol (k : Fin r) (i : Fin p) (j : Fin q) (h : p * (k.1 + 1) < i.1 + j.1 + 1) :
      perturbZ p q r ℓ k i j = 0 := by
    rw [perturbZ_apply]; have := ℓ.isLt; split_ifs with h0 h1 h2 <;>
      [exact absurd h (by rw [h0.1]; omega); exact absurd h (by rw [h1.1]; omega);
       exact absurd h (by rw [h2.1]; omega); rfl]
  exact ⟨hcol, fun k i j h ↦ hcol k i j (lt_of_le_of_lt (Nat.mul_le_mul_right _ hpq) h)⟩

private lemma satisfiesVanishing_add_of {p q r : ℕ} {X Z : Tensor3 p q r ℝ}
    (hZ : SatisfiesVanishing Z) : SatisfiesVanishing (X + Z) ↔ SatisfiesVanishing X := by
  simp only [satisfiesVanishing_iff_entries] at hZ ⊢
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun k i j h ↦ ?_, fun k i j h ↦ ?_⟩ <;>
    simp_all [Pi.add_apply, Matrix.add_apply]

/-- `cancelMap p q r ℓ` preserves `SatisfiesVanishing` when `p ≤ q`. -/
theorem satisfiesVanishing_cancelMap_iff {p q r : ℕ} (hpq : p ≤ q) (ℓ : Fin p)
    {X : Tensor3 p q r ℝ} : SatisfiesVanishing (cancelMap p q r ℓ X) ↔ SatisfiesVanishing X :=
  cancelMap_def p q r ℓ X ▸ satisfiesVanishing_add_of (satisfiesVanishing_perturbZ hpq ℓ)

/-- Subtracting `perturbZ p q r ℓ` preserves `SatisfiesVanishing` when `p ≤ q`. -/
theorem satisfiesVanishing_sub_perturbZ_iff {p q r : ℕ} (hpq : p ≤ q) (ℓ : Fin p)
    {X : Tensor3 p q r ℝ} : SatisfiesVanishing (X - perturbZ p q r ℓ) ↔ SatisfiesVanishing X := by
  have h := satisfiesVanishing_cancelMap_iff hpq ℓ (X := X - perturbZ p q r ℓ)
  rw [cancelMap_def, sub_add_cancel] at h; exact h.symm

/-- Level `0` of `perturbZ p q r ℓ` is anti-diagonal constant when `0 < r` and `p ≤ q`. -/
theorem isAntiDiagConstMatrix_perturbZ {p q r : ℕ} (hr : 0 < r) (hpq : p ≤ q) (ℓ : Fin p) :
    IsAntiDiagConstMatrix (perturbZ p q r ℓ ⟨0, hr⟩) := by
  rw [isAntiDiagConstMatrix_iff]; refine ⟨fun i j hlt ↦ ?_, fun i₁ i₂ j₁ j₂ hsum _ ↦ ?_⟩
  · rw [min_eq_left hpq] at hlt; have := ℓ.isLt; rw [perturbZ_apply]
    simp [show i.1 + j.1 + 1 ≠ ℓ.1 by omega, show i.1 + j.1 ≠ ℓ.1 by omega]
  · simp only [perturbZ_apply, hsum, show (0 : ℕ) ≠ 1 by omega, false_and, ↓reduceIte]

private lemma isAntiDiagConstMatrix_add_of {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℝ}
    (hB : IsAntiDiagConstMatrix B) : IsAntiDiagConstMatrix (A + B) ↔ IsAntiDiagConstMatrix A := by
  simp only [isAntiDiagConstMatrix_iff] at hB ⊢
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i j hlt ↦ ?_, fun i₁ i₂ j₁ j₂ hsum hlt ↦ ?_⟩
  · simpa [Matrix.add_apply, hB.1 i j hlt] using h1 i j hlt
  · have := h2 i₁ i₂ j₁ j₂ hsum hlt
    simp only [Matrix.add_apply, hB.2 i₁ i₂ j₁ j₂ hsum hlt] at this; exact add_right_cancel this
  · simp [Matrix.add_apply, h1 i j hlt, hB.1 i j hlt]
  · simp [Matrix.add_apply, h2 i₁ i₂ j₁ j₂ hsum hlt, hB.2 i₁ i₂ j₁ j₂ hsum hlt]

/-- `cancelMap p q r ℓ` preserves first-level anti-diagonal constancy. -/
theorem isAntiDiagConstMatrix_cancelMap_iff {p q r : ℕ} (hr : 0 < r) (hpq : p ≤ q) (ℓ : Fin p)
    {X : Tensor3 p q r ℝ} :
    IsAntiDiagConstMatrix (cancelMap p q r ℓ X ⟨0, hr⟩) ↔ IsAntiDiagConstMatrix (X ⟨0, hr⟩) := by
  rw [cancelMap_def, Pi.add_apply]
  exact isAntiDiagConstMatrix_add_of (isAntiDiagConstMatrix_perturbZ hr hpq ℓ)

/-- Subtracting `perturbZ p q r ℓ` preserves first-level anti-diagonal constancy. -/
theorem isAntiDiagConstMatrix_sub_perturbZ_iff {p q r : ℕ} (hr : 0 < r) (hpq : p ≤ q) (ℓ : Fin p)
    {X : Tensor3 p q r ℝ} : IsAntiDiagConstMatrix ((X - perturbZ p q r ℓ) ⟨0, hr⟩) ↔
      IsAntiDiagConstMatrix (X ⟨0, hr⟩) := by
  have h := isAntiDiagConstMatrix_cancelMap_iff hr hpq ℓ (X := X - perturbZ p q r ℓ)
  rw [cancelMap_def, sub_add_cancel] at h; exact h.symm

/-- Diagonal entry values of `perturbZ p q r ℓ` when `0 < r` and `p ≤ q`. -/
theorem diagEntry_perturbZ {p q r : ℕ} (hr : 0 < r) (hpq : p ≤ q) (ℓ : Fin p) (j : ℕ) :
    diagEntry (perturbZ p q r ℓ) j = if j + 1 = ℓ.1 then 1 else if j = ℓ.1 then -1 else 0 := by
  rw [diagEntry_def]; have := ℓ.isLt; split_ifs with h
  all_goals first | rfl | exact absurd ⟨hr, by omega, by omega⟩ h |
    (rw [perturbZ_apply]; dsimp; split_ifs <;> first | rfl | (exfalso; omega))

/-- Shift formula for `diagEntry (cancelMap p q r ℓ X) j`. -/
theorem diagEntry_cancelMap {p q r : ℕ} (hr : 0 < r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) (j : ℕ) : diagEntry (cancelMap p q r ℓ X) j =
      diagEntry X j + (if j + 1 = ℓ.1 then 1 else if j = ℓ.1 then -1 else 0) := by
  rw [cancelMap_def, ← diagEntry_perturbZ hr hpq ℓ j, diagEntry_def, diagEntry_def,
    diagEntry_def]; split_ifs <;> simp

/-- Shift formula for `diagEntry (X - perturbZ p q r ℓ) j`. -/
theorem diagEntry_sub_perturbZ {p q r : ℕ} (hr : 0 < r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) (j : ℕ) : diagEntry (X - perturbZ p q r ℓ) j =
      diagEntry X j - (if j + 1 = ℓ.1 then 1 else if j = ℓ.1 then -1 else 0) := by
  rw [← diagEntry_perturbZ hr hpq ℓ j, diagEntry_def, diagEntry_def, diagEntry_def]
  split_ifs <;> simp

private lemma reducedColSum_add_smul {p q r : ℕ} (t : ℝ) (X Y : Tensor3 p q r ℝ) (j s : ℕ) :
    reducedColSum (X + t • Y) j s = reducedColSum X j s + t * reducedColSum Y j s := by
  simp only [reducedColSum_def]; split_ifs
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  · ring

private lemma reducedColSum_perturbZ_of_lt {p q r : ℕ} (hr : 2 ≤ r) {ℓ : Fin p}
    (hℓ : ℓ.1 < q) (j s : ℕ) :
    reducedColSum (perturbZ p q r ℓ) j s = if j = ℓ.1 ∧ p - ℓ.1 ≤ s then 1 else 0 := by
  rw [reducedColSum_def]; have hℓp := ℓ.isLt; by_cases hcond : 0 < p ∧ j < q
  · simp only [hcond]
    have hterm (u : ℕ) : (if hu : 1 + u / p < r then perturbZ p q r ℓ ⟨1 + u / p, hu⟩
          ⟨p - 1 - u % p, by omega⟩ ⟨j, hcond.2⟩ else 0) =
        if u = p - 1 - ℓ.1 then (if j = ℓ.1 then (1 : ℝ) else 0) else 0 := by
      by_cases hu0 : u = p - 1 - ℓ.1
      · subst hu0; have hup : p - 1 - ℓ.1 < p := by omega
        simp [perturbZ_apply, Nat.div_eq_of_lt hup, Nat.mod_eq_of_lt hup,
          show p - 1 - (p - 1 - ℓ.1) = ℓ.1 by omega, show 1 < r by omega]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hu0)]; split_ifs with hu'
        · rw [perturbZ_apply]; simp only [show (⟨1 + u / p, hu'⟩ : Fin r).1 ≠ 0 from
            Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one _), false_and, ↓reduceIte]
          split_ifs with h3
          · have hup : u < p := (Nat.div_eq_zero_iff_lt hcond.1).mp (by omega)
            have := h3.2.1; rw [Nat.mod_eq_of_lt hup] at this; omega
          · rfl
        · rfl
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range,
      show p - 1 - ℓ.1 < s ↔ p - ℓ.1 ≤ s by omega]
    by_cases h1 : p - ℓ.1 ≤ s <;> by_cases h2 : j = ℓ.1 <;> simp [h1, h2]
  · simp only [hcond]; exact (ite_eq_right_iff.mpr fun _ ↦ absurd ⟨ℓ.pos, by omega⟩ hcond).symm

/-- Exact formula for `reducedColSum (perturbZ p q r ℓ) j s` under `2 ≤ r` and `p ≤ q`. -/
theorem reducedColSum_perturbZ {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p) (j s : ℕ) :
    reducedColSum (perturbZ p q r ℓ) j s = if j = ℓ.1 ∧ p - ℓ.1 ≤ s then 1 else 0 :=
  reducedColSum_perturbZ_of_lt hr (lt_of_lt_of_le ℓ.isLt hpq) j s

/-- Shift formula for `reducedColSum (X + t • perturbZ p q r ℓ) j s`. -/
theorem reducedColSum_add_smul_perturbZ {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (t : ℝ) (X : Tensor3 p q r ℝ) (j s : ℕ) : reducedColSum (X + t • perturbZ p q r ℓ) j s =
      reducedColSum X j s + (if j = ℓ.1 ∧ p - ℓ.1 ≤ s then t else 0) := by
  rw [reducedColSum_add_smul, reducedColSum_perturbZ hr hpq ℓ j s]; split_ifs <;> ring1

/-- Shift formula for `reducedColSum (cancelMap p q r ℓ X) j s`. -/
theorem reducedColSum_cancelMap {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) (j s : ℕ) : reducedColSum (cancelMap p q r ℓ X) j s =
      reducedColSum X j s + (if j = ℓ.1 ∧ p - ℓ.1 ≤ s then 1 else 0) := by
  simpa [cancelMap_def] using reducedColSum_add_smul_perturbZ hr hpq ℓ 1 X j s

/-- Shift formula for `reducedColSum (X - perturbZ p q r ℓ) j s`. -/
theorem reducedColSum_sub_perturbZ {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) (j s : ℕ) : reducedColSum (X - perturbZ p q r ℓ) j s =
      reducedColSum X j s - (if j = ℓ.1 ∧ p - ℓ.1 ≤ s then 1 else 0) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (perturbZ p q r ℓ),
    reducedColSum_add_smul_perturbZ hr hpq ℓ (-1) X j s]; split_ifs <;> ring1

/-- Exact formula for `reducedRowSum (perturbZ p q r ℓ) i s` under `2 ≤ r` and `p ≤ q`. -/
theorem reducedRowSum_perturbZ {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p) (i s : ℕ) :
    reducedRowSum (perturbZ p q r ℓ) i s = if i = ℓ.1 ∧ q - ℓ.1 ≤ s then 1 else 0 := by
  rw [reducedRowSum_eq_reducedColSum_transpose3, transpose3_perturbZ hpq ℓ]
  exact reducedColSum_perturbZ_of_lt hr (ℓ := ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩) ℓ.isLt i s

/-- Shift formula for `reducedRowSum (X + t • perturbZ p q r ℓ) i s`. -/
theorem reducedRowSum_add_smul_perturbZ {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (t : ℝ) (X : Tensor3 p q r ℝ) (i s : ℕ) : reducedRowSum (X + t • perturbZ p q r ℓ) i s =
      reducedRowSum X i s + (if i = ℓ.1 ∧ q - ℓ.1 ≤ s then t else 0) := by
  rw [reducedRowSum_eq_reducedColSum_transpose3, show transpose3 (X + t • perturbZ p q r ℓ) =
      transpose3 X + t • transpose3 (perturbZ p q r ℓ) from by ext; simp [transpose3_apply],
    reducedColSum_add_smul, transpose3_perturbZ hpq ℓ, reducedColSum_perturbZ_of_lt hr
      (ℓ := ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩) ℓ.isLt i s,
    ← reducedRowSum_eq_reducedColSum_transpose3]; split_ifs <;> ring1

/-- Shift formula for `reducedRowSum (cancelMap p q r ℓ X) i s`. -/
theorem reducedRowSum_cancelMap {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) (i s : ℕ) : reducedRowSum (cancelMap p q r ℓ X) i s =
      reducedRowSum X i s + (if i = ℓ.1 ∧ q - ℓ.1 ≤ s then 1 else 0) := by
  simpa [cancelMap_def] using reducedRowSum_add_smul_perturbZ hr hpq ℓ 1 X i s

/-- Shift formula for `reducedRowSum (X - perturbZ p q r ℓ) i s`. -/
theorem reducedRowSum_sub_perturbZ {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    (X : Tensor3 p q r ℝ) (i s : ℕ) : reducedRowSum (X - perturbZ p q r ℓ) i s =
      reducedRowSum X i s - (if i = ℓ.1 ∧ q - ℓ.1 ≤ s then 1 else 0) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (perturbZ p q r ℓ),
    reducedRowSum_add_smul_perturbZ hr hpq ℓ (-1) X i s]; split_ifs <;> ring1

/-! ### Face membership characterizations (`lema:cara-menos`, `lema:cara-mas`) -/

private lemma reducedColSum_nonneg {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (h0 : ∀ k i j, 0 ≤ X k i j) (j t : ℕ) : 0 ≤ reducedColSum X j t := by
  rw [reducedColSum_def]; split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact h0 _ _ _; exact le_rfl]
  · exact le_rfl

private lemma isInt_add {a b : ℝ} (ha : ∃ z : ℤ, a = z) (hb : ∃ z : ℤ, b = z) :
    ∃ z : ℤ, a + b = z := by
  obtain ⟨za, rfl⟩ := ha; obtain ⟨zb, rfl⟩ := hb; exact ⟨za + zb, by push_cast; rfl⟩

private lemma isInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, ∃ z : ℤ, f x = z) : ∃ z : ℤ, (∑ x ∈ s, f x) = z :=
  Finset.sum_induction f (fun x ↦ ∃ z : ℤ, x = z) (fun _ _ ↦ isInt_add) ⟨0, by simp⟩ hf

private lemma isInt_diagEntry {p q r : ℕ} {X : Tensor3 p q r ℝ} (hZ : IsIntTensor X) (j : ℕ) :
    ∃ z : ℤ, diagEntry X j = z := by
  rw [diagEntry_def]; split_ifs <;> [exact (isIntTensor_iff.mp hZ) _ _ _; exact ⟨0, by simp⟩]

private lemma isInt_reducedColSum {p q r : ℕ} {X : Tensor3 p q r ℝ} (hZ : IsIntTensor X)
    (j t : ℕ) : ∃ z : ℤ, reducedColSum X j t = z := by
  rw [reducedColSum_def]; split_ifs
  · exact isInt_sum _ _ fun _ _ ↦ by
      split_ifs <;> [exact (isIntTensor_iff.mp hZ) _ _ _; exact ⟨0, by simp⟩]
  · exact ⟨0, by simp⟩

private lemma isInt_reducedRowSum {p q r : ℕ} {X : Tensor3 p q r ℝ} (hZ : IsIntTensor X)
    (i s : ℕ) : ∃ z : ℤ, reducedRowSum X i s = z :=
  reducedRowSum_eq_reducedColSum_transpose3 X i s ▸ isInt_reducedColSum (isIntTensor_iff.mpr
    fun k j' i' ↦ by rw [transpose3_apply]; exact (isIntTensor_iff.mp hZ) k i' j') i s

private lemma int_one_add_le_iff_ne {a b : ℝ} (hab : a ≤ b)
    (hza : ∃ za : ℤ, a = za) (hzb : ∃ zb : ℤ, b = zb) : 1 + a ≤ b ↔ b ≠ a := by
  obtain ⟨za, rfl⟩ := hza; obtain ⟨zb, rfl⟩ := hzb; norm_cast at hab ⊢; omega

private lemma int_one_le_iff_ne_zero {a : ℝ} (ha : 0 ≤ a) (hz : ∃ z : ℤ, a = z) :
    1 ≤ a ↔ a ≠ 0 :=
  (add_zero (1 : ℝ)) ▸ int_one_add_le_iff_ne ha ⟨0, Int.cast_zero.symm⟩ hz

private lemma add_perturb_ineq_iff {r m₁ m₂ ℓ₀ : ℕ} (hr : 2 ≤ r) (hℓ1 : ℓ₀ < m₁)
    {D D' : ℕ → ℝ} {S S' : ℕ → ℕ → ℝ}
    (hD : ∀ j, D' j = D j + (if j + 1 = ℓ₀ then 1 else if j = ℓ₀ then -1 else 0))
    (hS : ∀ j t, S' j t = S j t + (if j = ℓ₀ ∧ m₁ - ℓ₀ ≤ t then 1 else 0))
    (hB : ∀ j, j + 1 < m₂ → ∀ t, 1 ≤ t → t ≤ m₁ * (r - 1) → S (j + 1) t ≤ D j + S j (t - 1)) :
    (∀ j, j + 1 < m₂ → ∀ t, 1 ≤ t → t ≤ m₁ * (r - 1) → S' (j + 1) t ≤ D' j + S' j (t - 1)) ↔
      (ℓ₀ + 1 < m₂ → ∀ t, 1 ≤ t → t + ℓ₀ ≤ m₁ → 1 + S (ℓ₀ + 1) t ≤ D ℓ₀ + S ℓ₀ (t - 1)) := by
  have hm : m₁ ≤ m₁ * (r - 1) := Nat.le_mul_of_pos_right m₁ (by omega)
  refine ⟨fun h hm2 t ht1 htm ↦ ?_, fun h j hj t ht1 htr ↦ ?_⟩
  · have hc := h ℓ₀ hm2 t ht1 (le_trans (by omega) hm); rw [hS, hS, hD] at hc
    simp only [show ℓ₀ + 1 ≠ ℓ₀ by omega, show ¬(m₁ - ℓ₀ ≤ t - 1) by omega,
      false_and, and_false, ↓reduceIte, add_zero] at hc; linarith
  · have hc := hB j hj t ht1 htr; rw [hS, hS, hD]; split_ifs
    all_goals first | linarith | (exfalso; omega) |
      (have hg := h (by omega) t ht1 (by omega); rw [show ℓ₀ = j by omega] at hg; linarith)

private lemma sub_perturb_ineq_iff {r m₁ m₂ ℓ₀ : ℕ} (hr : 2 ≤ r) (hℓ1 : ℓ₀ < m₁)
    (hℓ2 : ℓ₀ < m₂) {D D' : ℕ → ℝ} {S S' : ℕ → ℕ → ℝ}
    (hD : ∀ j, D' j = D j - (if j + 1 = ℓ₀ then 1 else if j = ℓ₀ then -1 else 0))
    (hS : ∀ j t, S' j t = S j t - (if j = ℓ₀ ∧ m₁ - ℓ₀ ≤ t then 1 else 0))
    (hB : ∀ j, j + 1 < m₂ → ∀ t, 1 ≤ t → t ≤ m₁ * (r - 1) → S (j + 1) t ≤ D j + S j (t - 1)) :
    (∀ j, j + 1 < m₂ → ∀ t, 1 ≤ t → t ≤ m₁ * (r - 1) → S' (j + 1) t ≤ D' j + S' j (t - 1)) ↔
      (0 < ℓ₀ → ∀ t, 1 ≤ t → t + ℓ₀ + 1 ≤ m₁ → 1 + S ℓ₀ t ≤ D (ℓ₀ - 1) + S (ℓ₀ - 1) (t - 1)) := by
  have hm : m₁ ≤ m₁ * (r - 1) := Nat.le_mul_of_pos_right m₁ (by omega)
  refine ⟨fun h hℓ t ht1 htm ↦ ?_, fun h j hj t ht1 htr ↦ ?_⟩
  · have hc := h (ℓ₀ - 1) (by omega) t ht1 (le_trans (by omega) hm)
    rw [hS, hS, hD, show ℓ₀ - 1 + 1 = ℓ₀ by omega] at hc
    simp only [show ¬(m₁ - ℓ₀ ≤ t) by omega, show ℓ₀ - 1 ≠ ℓ₀ by omega,
      and_false, false_and, ↓reduceIte, sub_zero] at hc; linarith
  · have hc := hB j hj t ht1 htr; rw [hS, hS, hD]; split_ifs
    all_goals first | linarith | (exfalso; omega) |
      (have hg := h (by omega) t ht1 (by omega)
       rw [show ℓ₀ - 1 = j by omega, show ℓ₀ = j + 1 by omega] at hg; linarith)

private lemma cancelMap_nonneg_iff {p q r : ℕ} (hr : 0 < r) (hpq : p ≤ q) (ℓ : Fin p)
    {X : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r) :
    (∀ k i j, 0 ≤ cancelMap p q r ℓ X k i j) ↔ 1 ≤ diagEntry X ℓ.1 := by
  have hX0 := (mem_crCone_iff.mp hX).1; refine ⟨fun h ↦ ?_, fun hdiag k i j ↦ ?_⟩
  · have he := h ⟨0, hr⟩ ⟨0, ℓ.pos⟩ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩
    rw [cancelMap_apply, perturbZ_apply, ← diagEntry_of_lt X hr ℓ.isLt
      (lt_of_lt_of_le ℓ.isLt hpq)] at he; simp at he; linarith
  · rw [cancelMap_apply, perturbZ_apply]; split_ifs with _ h2
    · linarith [hX0 k i j]
    · have hfl := firstLevel_apply_eq_diagEntry hpq hr hX i j
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), h2.2] at hfl
      rw [show k = ⟨0, hr⟩ from Fin.ext h2.1, hfl]; linarith
    all_goals linarith [hX0 k i j]

private lemma sub_perturbZ_nonneg_iff {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q) (ℓ : Fin p)
    {X : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r) :
    (∀ k i j, 0 ≤ (X - perturbZ p q r ℓ) k i j) ↔ (0 < ℓ.1 → 1 ≤ diagEntry X (ℓ.1 - 1)) ∧
      1 ≤ X ⟨1, hr⟩ ℓ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩ := by
  have hX0 := (mem_crCone_iff.mp hX).1
  refine ⟨fun h ↦ ⟨fun hℓ ↦ ?_, ?_⟩, fun ⟨hdiag, h2⟩ k i j ↦ ?_⟩
  · have he := h ⟨0, by omega⟩ ⟨0, ℓ.pos⟩ ⟨ℓ.1 - 1, by have := ℓ.isLt; omega⟩
    rw [Pi.sub_apply, Matrix.sub_apply, perturbZ_apply, ← diagEntry_of_lt X (by omega)
      (by have := ℓ.isLt; omega) (by have := ℓ.isLt; omega)] at he
    simp [show ℓ.1 - 1 + 1 = ℓ.1 by omega] at he; linarith
  · have he := h ⟨1, hr⟩ ℓ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩
    simp [perturbZ_apply] at he; linarith
  · rw [Pi.sub_apply, Matrix.sub_apply, perturbZ_apply]; split_ifs with h1 _ h3
    · have hfl := firstLevel_apply_eq_diagEntry hpq (by omega) hX i j
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hfl
      rw [show k = ⟨0, by omega⟩ from Fin.ext h1.1, hfl, show i.1 + j.1 = ℓ.1 - 1 by omega]
      linarith [hdiag (by omega)]
    · linarith [hX0 k i j]
    · rw [show k = ⟨1, hr⟩ from Fin.ext h3.1, show i = ℓ from Fin.ext h3.2.1,
        show j = ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩ from Fin.ext h3.2.2]; linarith
    · linarith [hX0 k i j]

private lemma cancelMap_mem_crPolytope_core {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tauBar) :
    cancelMap lam.parts.card mu.parts.card r ℓ X ∈ crPolytope lam mu tau ↔
      1 ≤ diagEntry X ℓ.1 ∧
      (ℓ.1 + 1 < mu.parts.card → ∀ t : ℕ, 1 ≤ t → t + ℓ.1 ≤ lam.parts.card →
        1 + reducedColSum X (ℓ.1 + 1) t ≤ diagEntry X ℓ.1 + reducedColSum X ℓ.1 (t - 1)) ∧
      (ℓ.1 + 1 < lam.parts.card → ∀ s : ℕ, 1 ≤ s → s + ℓ.1 ≤ mu.parts.card →
        1 + reducedRowSum X (ℓ.1 + 1) s ≤ diagEntry X ℓ.1 + reducedRowSum X ℓ.1 (s - 1)) := by
  have hr0 : 0 < r := by omega
  simp only [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff] at hX ⊢
  rw [mem_marginalAffineSpace_cancelMap_iff hr hpq htau0 htau1 htau2 ℓ, and_iff_right hX.1]
  have hXc := hX.2; rcases (mem_crCone_iff_reduced hpq hr0).mp hXc with ⟨_, hvan, hanti, hC, hR⟩
  rw [mem_crCone_iff_reduced hpq hr0, cancelMap_nonneg_iff hr0 hpq ℓ hXc,
    satisfiesVanishing_cancelMap_iff hpq ℓ, isAntiDiagConstMatrix_cancelMap_iff hr0 hpq ℓ]
  simp only [hvan, hanti, true_and, holdsColIneqC_iff, holdsRowIneqR_iff] at hC hR ⊢
  rw [add_perturb_ineq_iff hr ℓ.isLt (diagEntry_cancelMap hr0 hpq ℓ X)
      (reducedColSum_cancelMap hr hpq ℓ X) hC,
    add_perturb_ineq_iff hr (lt_of_lt_of_le ℓ.isLt hpq) (diagEntry_cancelMap hr0 hpq ℓ X)
      (reducedRowSum_cancelMap hr hpq ℓ X) hR]

/-- **Lemma `lema:cara-menos`, boundary case (`\ell + 1 = p` and `p = q`)**:
$\Phi_\ell(X) \in \mathrm{CR}(\lambda, \mu; \tau)$ iff $x_\ell \ge 1$. -/
theorem cancelMap_mem_crPolytope_iff_of_eq {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tauBar)
    (hcase : ℓ.1 + 1 = lam.parts.card ∧ lam.parts.card = mu.parts.card) :
    cancelMap lam.parts.card mu.parts.card r ℓ X ∈ crPolytope lam mu tau ↔
      1 ≤ diagEntry X ℓ.1 := by
  rw [cancelMap_mem_crPolytope_core hr hpq htau0 htau1 htau2 ℓ hX]
  simp [show ¬(ℓ.1 + 1 < mu.parts.card) by omega, show ¬(ℓ.1 + 1 < lam.parts.card) by omega]

/-- **Lemma `lema:cara-menos`, general case (`\ell + 1 < p` or `p < q`)**: characterization of
$\Phi_\ell(X) \in \mathrm{CR}(\lambda, \mu; \tau)$ via reduced column and row inequalities. -/
theorem cancelMap_mem_crPolytope_iff_of_lt {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tauBar)
    (hcase : ℓ.1 + 1 < lam.parts.card ∨ lam.parts.card < mu.parts.card) :
    cancelMap lam.parts.card mu.parts.card r ℓ X ∈ crPolytope lam mu tau ↔
      (∀ t : ℕ, 1 ≤ t → t + ℓ.1 ≤ lam.parts.card →
        1 + reducedColSum X (ℓ.1 + 1) t ≤ diagEntry X ℓ.1 + reducedColSum X ℓ.1 (t - 1)) ∧
      (ℓ.1 + 1 < lam.parts.card → ∀ s : ℕ, 1 ≤ s → s + ℓ.1 ≤ mu.parts.card →
        1 + reducedRowSum X (ℓ.1 + 1) s ≤ diagEntry X ℓ.1 + reducedRowSum X ℓ.1 (s - 1)) := by
  have hX0 := (mem_crCone_iff.mp
    (crPolytope_eq_marginalAffineSpace_inter_crCone lam mu tauBar ▸ hX).2).1
  have hq : ℓ.1 + 1 < mu.parts.card := by rcases hcase with h | h <;> omega
  rw [cancelMap_mem_crPolytope_core hr hpq htau0 htau1 htau2 ℓ hX]
  simp only [hq, forall_true_left]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hc, hr'⟩ ↦ ⟨?_, hc, hr'⟩⟩
  have ht1 := hc 1 le_rfl (by have := ℓ.isLt; omega)
  rw [Nat.sub_self, reducedColSum_zero, add_zero] at ht1
  linarith [reducedColSum_nonneg hX0 (ℓ.1 + 1) 1]

/-- Unified statement of Lemma `lema:cara-menos` covering both cases. -/
theorem cancelMap_mem_crPolytope_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tauBar) :
    cancelMap lam.parts.card mu.parts.card r ℓ X ∈ crPolytope lam mu tau ↔
      if ℓ.1 + 1 = lam.parts.card ∧ lam.parts.card = mu.parts.card then 1 ≤ diagEntry X ℓ.1
      else (∀ t : ℕ, 1 ≤ t → t + ℓ.1 ≤ lam.parts.card →
          1 + reducedColSum X (ℓ.1 + 1) t ≤ diagEntry X ℓ.1 + reducedColSum X ℓ.1 (t - 1)) ∧
        (ℓ.1 + 1 < lam.parts.card → ∀ s : ℕ, 1 ≤ s → s + ℓ.1 ≤ mu.parts.card →
          1 + reducedRowSum X (ℓ.1 + 1) s ≤ diagEntry X ℓ.1 + reducedRowSum X ℓ.1 (s - 1)) := by
  split_ifs with hcase
  · exact cancelMap_mem_crPolytope_iff_of_eq hr hpq htau0 htau1 htau2 ℓ hX hcase
  · exact cancelMap_mem_crPolytope_iff_of_lt hr hpq htau0 htau1 htau2 ℓ hX
      (by have := ℓ.isLt; omega)

/-- Last-row specialization (`\ell + 1 = p`, `p < q`) of Lemma `lema:cara-menos`: only column
inequalities remain. -/
theorem cancelMap_mem_crPolytope_iff_last_lt {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tauBar)
    (hlast : ℓ.1 + 1 = lam.parts.card) (hlt : lam.parts.card < mu.parts.card) :
    cancelMap lam.parts.card mu.parts.card r ℓ X ∈ crPolytope lam mu tau ↔
      ∀ t : ℕ, 1 ≤ t → t + ℓ.1 ≤ lam.parts.card →
        1 + reducedColSum X (ℓ.1 + 1) t ≤ diagEntry X ℓ.1 + reducedColSum X ℓ.1 (t - 1) := by
  rw [cancelMap_mem_crPolytope_iff_of_lt hr hpq htau0 htau1 htau2 ℓ hX (Or.inr hlt)]
  simp [show ¬(ℓ.1 + 1 < lam.parts.card) by omega]

private lemma int_faceP1_notMem_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} (hr0 : 0 < r)
    (hpq : lam.parts.card ≤ mu.parts.card) {tau : Fin r → ℕ}
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ} (hX : X ∈ crPolytope lam mu tau)
    (hZ : IsIntTensor X) (j : Fin lam.parts.card) :
    X ∉ faceP1 lam mu tau j ↔ 1 ≤ diagEntry X j.1 := by
  have hnn : 0 ≤ diagEntry X j.1 := by
    rw [diagEntry_of_lt X hr0 j.isLt (lt_of_lt_of_le j.isLt hpq)]
    exact (mem_crCone_iff.mp
      (crPolytope_eq_marginalAffineSpace_inter_crCone lam mu tau ▸ hX).2).1 _ _ _
  rw [mem_faceP1_iff, not_and, ← ne_eq, ← int_one_le_iff_ne_zero hnn (isInt_diagEntry hZ j.1)]
  exact ⟨fun h ↦ h hX, fun h _ ↦ h⟩

private lemma int_faceC_notMem_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} (hr : 2 ≤ r)
    (hpq : lam.parts.card ≤ mu.parts.card) {tau : Fin r → ℕ}
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ} (hX : X ∈ crPolytope lam mu tau)
    (hZ : IsIntTensor X) {j t : ℕ} (hj : j < lam.parts.card) (hjq : j + 1 < mu.parts.card)
    (ht1 : 1 ≤ t) (htp : t ≤ lam.parts.card) : X ∉ faceC lam mu tau j t ↔
      1 + reducedColSum X (j + 1) t ≤ diagEntry X j + reducedColSum X j (t - 1) := by
  have hcX := holdsColIneqC_iff.mp (holdsColIneqC_of_mem_crCone hpq (by omega)
    (crPolytope_eq_marginalAffineSpace_inter_crCone lam mu tau ▸ hX).2 hjq ht1
    (htp.trans (Nat.le_mul_of_pos_right _ (by omega))))
  rw [int_one_add_le_iff_ne hcX (isInt_reducedColSum hZ (j + 1) t)
    (isInt_add (isInt_diagEntry hZ j) (isInt_reducedColSum hZ j (t - 1))), mem_faceC_iff]
  simp [hX, show 1 < r by omega, hj, hjq, ht1, htp]

private lemma int_faceR_notMem_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} (hr : 2 ≤ r)
    (hpq : lam.parts.card ≤ mu.parts.card) {tau : Fin r → ℕ}
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ} (hX : X ∈ crPolytope lam mu tau)
    (hZ : IsIntTensor X) {i s : ℕ} (hi : i + 1 < lam.parts.card) (hs1 : 1 ≤ s)
    (hsq : s ≤ mu.parts.card) : X ∉ faceR lam mu tau i s ↔
      1 + reducedRowSum X (i + 1) s ≤ diagEntry X i + reducedRowSum X i (s - 1) := by
  have hrX := holdsRowIneqR_iff.mp (holdsRowIneqR_of_mem_crCone hpq (by omega)
    (crPolytope_eq_marginalAffineSpace_inter_crCone lam mu tau ▸ hX).2 hi hs1
    (hsq.trans (Nat.le_mul_of_pos_right _ (by omega))))
  rw [int_one_add_le_iff_ne hrX (isInt_reducedRowSum hZ (i + 1) s)
    (isInt_add (isInt_diagEntry hZ i) (isInt_reducedRowSum hZ i (s - 1))), mem_faceR_iff]
  simp [hX, show 1 < r by omega, hi, hs1, hsq]

/-- Integer-point face characterization for Lemma `lema:cara-menos`: an integer tensor
`X ∈ crPolytope lam mu tauBar` satisfies `cancelMap _ _ _ ℓ X ∈ crPolytope lam mu tau` iff
`X ∉ facesMinus lam mu tauBar ℓ`. -/
theorem cancelMap_mem_crPolytope_iff_notMem_facesMinus {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tauBar) (hZ : IsIntTensor X) :
    cancelMap lam.parts.card mu.parts.card r ℓ X ∈ crPolytope lam mu tau ↔
      X ∉ facesMinus lam mu tauBar ℓ := by
  rw [cancelMap_mem_crPolytope_iff hr hpq htau0 htau1 htau2 ℓ hX, mem_facesMinus_iff]
  by_cases hcase : ℓ.1 + 1 = lam.parts.card ∧ lam.parts.card = mu.parts.card
  · simp only [hcase]; exact (int_faceP1_notMem_iff (by omega) hpq hX hZ ℓ).symm
  · have hq : ℓ.1 + 1 < mu.parts.card := by have := ℓ.isLt; omega
    simp only [hcase, ↓reduceIte, Set.mem_union, not_or, Set.mem_iUnion, not_exists]
    refine and_congr ⟨fun h t ⟨ht1, htp⟩ ↦ (int_faceC_notMem_iff hr hpq hX hZ ℓ.isLt hq ht1
        (by omega)).mpr (h t ht1 htp), fun h t ht1 htp ↦
        (int_faceC_notMem_iff hr hpq hX hZ ℓ.isLt hq ht1 (by omega)).mp (h t ⟨ht1, htp⟩)⟩
      ⟨fun h s ⟨hs1, hsq⟩ ↦ if hp : ℓ.1 + 1 < lam.parts.card then
          (int_faceR_notMem_iff hr hpq hX hZ hp hs1 (by omega)).mpr (h hp s hs1 hsq)
        else by rw [mem_faceR_iff]; exact fun hc ↦ hp hc.2.2.1,
        fun h hp s hs1 hsq ↦ (int_faceR_notMem_iff hr hpq hX hZ hp hs1 (by omega)).mp
          (h s ⟨hs1, hsq⟩)⟩

/-- **Lemma `lema:cara-mas`**: characterization of when $X \in \mathrm{CR}(\lambda, \mu; \tau)$
satisfies $X - Z_\ell \in \mathrm{CR}(\lambda, \mu; \overline{\tau})$. -/
theorem sub_perturbZ_mem_crPolytope_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tau) :
    X - perturbZ lam.parts.card mu.parts.card r ℓ ∈ crPolytope lam mu tauBar ↔
      (0 < ℓ.1 → 1 ≤ diagEntry X (ℓ.1 - 1)) ∧
        1 ≤ X ⟨1, hr⟩ ℓ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩ ∧
        (0 < ℓ.1 → (∀ t : ℕ, 1 ≤ t → t + ℓ.1 + 1 ≤ lam.parts.card →
            1 + reducedColSum X ℓ.1 t ≤
              diagEntry X (ℓ.1 - 1) + reducedColSum X (ℓ.1 - 1) (t - 1)) ∧
          (∀ s : ℕ, 1 ≤ s → s + ℓ.1 + 1 ≤ mu.parts.card →
            1 + reducedRowSum X ℓ.1 s ≤
              diagEntry X (ℓ.1 - 1) + reducedRowSum X (ℓ.1 - 1) (s - 1))) := by
  have hr0 : 0 < r := by omega
  simp only [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff] at hX ⊢
  rw [mem_marginalAffineSpace_sub_perturbZ_iff hr hpq htau0 htau1 htau2 ℓ, and_iff_right hX.1]
  have hXc := hX.2; rcases (mem_crCone_iff_reduced hpq hr0).mp hXc with ⟨_, hvan, hanti, hC, hR⟩
  rw [mem_crCone_iff_reduced hpq hr0, sub_perturbZ_nonneg_iff hr hpq ℓ hXc,
    satisfiesVanishing_sub_perturbZ_iff hpq ℓ, isAntiDiagConstMatrix_sub_perturbZ_iff hr0 hpq ℓ]
  simp only [hvan, hanti, true_and, holdsColIneqC_iff, holdsRowIneqR_iff] at hC hR ⊢
  rw [sub_perturb_ineq_iff hr ℓ.isLt (lt_of_lt_of_le ℓ.isLt hpq)
      (diagEntry_sub_perturbZ hr0 hpq ℓ X) (reducedColSum_sub_perturbZ hr hpq ℓ X) hC,
    sub_perturb_ineq_iff hr (lt_of_lt_of_le ℓ.isLt hpq) ℓ.isLt
      (diagEntry_sub_perturbZ hr0 hpq ℓ X) (reducedRowSum_sub_perturbZ hr hpq ℓ X) hR]; tauto

/-- First-row specialization (`\ell = 0`) of Lemma `lema:cara-mas`: $X - Z_1$ lies in
$\mathrm{CR}(\lambda, \mu; \overline{\tau})$ iff $x_{1,1}^{(2)} \ge 1$. -/
theorem sub_perturbZ_mem_crPolytope_zero_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) (h0 : ℓ.1 = 0) {X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tau) :
    X - perturbZ lam.parts.card mu.parts.card r ℓ ∈ crPolytope lam mu tauBar ↔
      1 ≤ X ⟨1, hr⟩ ℓ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩ := by
  rw [sub_perturbZ_mem_crPolytope_iff hr hpq htau0 htau1 htau2 ℓ hX]; simp [h0]

/-- Integer-point face characterization for Lemma `lema:cara-mas`: an integer tensor
`X ∈ crPolytope lam mu tau` satisfies `X - perturbZ _ _ _ ℓ ∈ crPolytope lam mu tauBar` iff
`X ∉ facesPlus lam mu tau ℓ`. -/
theorem sub_perturbZ_mem_crPolytope_iff_notMem_facesPlus {n : ℕ} {lam mu : n.Partition} {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) {X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tau) (hZ : IsIntTensor X) :
    X - perturbZ lam.parts.card mu.parts.card r ℓ ∈ crPolytope lam mu tauBar ↔
      X ∉ facesPlus lam mu tau ℓ := by
  have hX0 := (mem_crCone_iff.mp
    (crPolytope_eq_marginalAffineSpace_inter_crCone lam mu tau ▸ hX).2).1
  have hp2 : X ∉ faceP2 lam mu tau ℓ ℓ ↔ 1 ≤ X ⟨1, hr⟩ ℓ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hpq⟩ := by
    rw [mem_faceP2_iff, not_and, int_one_le_iff_ne_zero (hX0 ⟨1, hr⟩ ℓ _)
      ((isIntTensor_iff.mp hZ) ⟨1, hr⟩ ℓ _)]
    exact ⟨fun h heq ↦ h hX ⟨by omega, lt_of_lt_of_le ℓ.isLt hpq, heq⟩,
      fun h _ ⟨_, _, heq⟩ ↦ h heq⟩
  rw [sub_perturbZ_mem_crPolytope_iff hr hpq htau0 htau1 htau2 ℓ hX, mem_facesPlus_iff]
  by_cases hpos : 0 < ℓ.1
  · have hℓ1 : ℓ.1 - 1 + 1 = ℓ.1 := by omega
    simp only [hpos, ↓reduceIte, Set.mem_union, not_or, Set.mem_iUnion, not_exists]
    have hp1 := (int_faceP1_notMem_iff (by omega) hpq hX hZ
      ⟨ℓ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ℓ.isLt⟩).symm
    have hC1 (t) (ht1 : 1 ≤ t) (htp : t + ℓ.1 + 1 ≤ lam.parts.card) :=
      hℓ1 ▸ (int_faceC_notMem_iff hr hpq hX hZ (j := ℓ.1 - 1) (t := t) (by omega)
        (by have := ℓ.isLt; omega) ht1 (by omega)).symm
    have hR1 (s) (hs1 : 1 ≤ s) (hsq : s + ℓ.1 + 1 ≤ mu.parts.card) :=
      hℓ1 ▸ (int_faceR_notMem_iff hr hpq hX hZ (i := ℓ.1 - 1) (s := s)
        (by have := ℓ.isLt; omega) hs1 (by omega)).symm
    simp only [forall_true_left, hp1, hp2]
    refine ⟨fun ⟨h1, h2, hc, hr'⟩ ↦ ⟨⟨⟨h1, h2⟩, fun t ⟨ht1, htp⟩ ↦
        (hC1 t ht1 htp).mp (hc t ht1 htp)⟩,
        fun s ⟨hs1, hsq⟩ ↦ (hR1 s hs1 hsq).mp (hr' s hs1 hsq)⟩,
      fun ⟨⟨⟨h1, h2⟩, hc⟩, hr'⟩ ↦ ⟨h1, h2, fun t ht1 htp ↦ (hC1 t ht1 htp).mpr (hc t ⟨ht1, htp⟩),
        fun s hs1 hsq ↦ (hR1 s hs1 hsq).mpr (hr' s ⟨hs1, hsq⟩)⟩⟩
  · simp only [hpos, ↓reduceIte, false_implies, true_and, and_true]; exact hp2.symm

/-! ### Geometric cancellation identity (`prop:cancelacion geometrica`) -/

private lemma intPointCount_eq_add_compl {p q r : ℕ} (P Q : Set (Tensor3 p q r ℝ)) (hPQ : Q ⊆ P)
    [Finite {X // X ∈ P ∧ IsIntTensor X}] :
    intPointCount P = intPointCount Q + Nat.card {X // (X ∈ P ∧ IsIntTensor X) ∧ X ∉ Q} := by
  classical
  have e : {X // X ∈ P ∧ IsIntTensor X} ≃
      {X // X ∈ Q ∧ IsIntTensor X} ⊕ {X // (X ∈ P ∧ IsIntTensor X) ∧ X ∉ Q} :=
    { toFun := fun X ↦ if hQ : X.1 ∈ Q then Sum.inl ⟨X.1, hQ, X.2.2⟩ else Sum.inr ⟨X.1, X.2, hQ⟩
      invFun := fun | Sum.inl X => ⟨X.1, hPQ X.2.1, X.2.2⟩ | Sum.inr X => ⟨X.1, X.2.1⟩
      left_inv := fun X ↦ by by_cases hQ : X.1 ∈ Q <;> simp [hQ]
      right_inv := fun | Sum.inl X => by simp [X.2.1] | Sum.inr X => by simp [X.2.2] }
  have : Finite {X // X ∈ Q ∧ IsIntTensor X} :=
    Finite.of_injective (β := {X // X ∈ P ∧ IsIntTensor X}) (fun X ↦ ⟨X.1, hPQ X.2.1, X.2.2⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have : Finite {X // (X ∈ P ∧ IsIntTensor X) ∧ X ∉ Q} :=
    Finite.of_injective (β := {X // X ∈ P ∧ IsIntTensor X}) (fun X ↦ ⟨X.1, X.2.1⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [intPointCount_def, intPointCount_def, Nat.card_congr e, Nat.card_sum]

/-- **Proposition `prop:cancelacion geometrica`**:
for $2 \le r$ and $p \le q$, $\#\mathrm{CR}(\lambda, \mu; \tau) - \#\mathrm{CR}(\lambda,
\mu; \overline{\tau}) = \# F^+_\ell(\lambda, \mu, \tau) - \# F^-_\ell(\lambda, \mu,
\overline{\tau})$. -/
theorem intPointCount_crPolytope_sub_eq_faces {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card) {tau tauBar : Fin r → ℕ}
    (htau0 : tauBar ⟨0, by omega⟩ = tau ⟨0, by omega⟩ + 1)
    (htau1 : tau ⟨1, hr⟩ = tauBar ⟨1, hr⟩ + 1) (htau2 : ∀ k : Fin r, 2 ≤ k.1 → tauBar k = tau k)
    (ℓ : Fin lam.parts.card) :
    (intPointCount (crPolytope lam mu tau) : ℤ) -
        (intPointCount (crPolytope lam mu tauBar) : ℤ) =
      (intPointCount (facesPlus lam mu tau ℓ) : ℤ) -
        (intPointCount (facesMinus lam mu tauBar ℓ) : ℤ) := by
  let M := {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
    (X ∈ crPolytope lam mu tauBar ∧ IsIntTensor X) ∧ X ∉ facesMinus lam mu tauBar ℓ}
  let P := {Y : Tensor3 lam.parts.card mu.parts.card r ℝ //
    (Y ∈ crPolytope lam mu tau ∧ IsIntTensor Y) ∧ Y ∉ facesPlus lam mu tau ℓ}
  let eGood : M ≃ P :=
    { toFun := fun X ↦
        have hY := (cancelMap_mem_crPolytope_iff_notMem_facesMinus hr hpq htau0 htau1 htau2 ℓ
          X.2.1.1 X.2.1.2).mpr X.2.2
        have hYZ := (isIntTensor_cancelMap_iff ℓ).mpr X.2.1.2
        ⟨cancelMap _ _ _ ℓ X.1, ⟨hY, hYZ⟩, by
          rw [← sub_perturbZ_mem_crPolytope_iff_notMem_facesPlus hr hpq htau0 htau1 htau2 ℓ hY
            hYZ, cancelMap_def, add_sub_cancel_right]; exact X.2.1.1⟩
      invFun := fun Y ↦
        have hX := (sub_perturbZ_mem_crPolytope_iff_notMem_facesPlus hr hpq htau0 htau1 htau2 ℓ
          Y.2.1.1 Y.2.1.2).mpr Y.2.2
        have hXZ := (isIntTensor_sub_perturbZ_iff ℓ).mpr Y.2.1.2
        ⟨Y.1 - perturbZ _ _ _ ℓ, ⟨hX, hXZ⟩, by
          rw [← cancelMap_mem_crPolytope_iff_notMem_facesMinus hr hpq htau0 htau1 htau2 ℓ hX hXZ,
            cancelMap_def, sub_add_cancel]; exact Y.2.1.1⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [cancelMap_def])
      right_inv := fun _ ↦ Subtype.ext (by simp [cancelMap_def]) }
  have hPlus := intPointCount_eq_add_compl _ _ (facesPlus_subset_crPolytope lam mu tau ℓ)
  have hMinus := intPointCount_eq_add_compl _ _ (facesMinus_subset_crPolytope lam mu tauBar ℓ)
  have heq : Nat.card M = Nat.card P := Nat.card_congr eGood
  dsimp only [M, P] at heq; omega

end Papers.arxiv_2510_16278
