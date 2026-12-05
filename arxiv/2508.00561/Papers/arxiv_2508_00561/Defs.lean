module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, "Multivariate Tutte polynomials
   of semimatroids", arXiv:2508.00561, https://arxiv.org/abs/2508.00561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.SemimatroidActivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Polynomial Invariants of Semimatroids: Core Definitions

Defines the multivariate Tutte polynomial `Z(C; λ, x)`, dichromatic polynomial `Z(C; λ, x)`,
standard Tutte polynomial `T(C; λ, x)`, characteristic polynomial `χ(C; λ)`, subset-corank
polynomial `SC(C; λ, x)`, size-corank polynomial `SC(C; λ, x)`, and rank generating polynomial
`R(C; λ, x)` of a finite semimatroid `(E, C, rk)` over a commutative ring `R`, together with basic
monomial-product identities and polynomial transformation relations.

## Main declarations

- `Papers.arxiv_2508_00561.mvTutte`: multivariate Tutte polynomial `Z(C; λ, x)` for `λ : Rˣ`.
- `Papers.arxiv_2508_00561.dichromatic`: dichromatic polynomial `Z(C; λ, x)` for `λ : Rˣ`.
- `Papers.arxiv_2508_00561.tuttePoly`: standard Tutte polynomial `T(C; λ, x)`.
- `Papers.arxiv_2508_00561.charPoly`: characteristic polynomial `χ(C; λ)`.
- `Papers.arxiv_2508_00561.subsetCorank`: subset-corank polynomial `SC(C; λ, x)`.
- `Papers.arxiv_2508_00561.sizeCorank`: size-corank polynomial `SC(C; λ, x)`.
- `Papers.arxiv_2508_00561.rankGen`: rank generating polynomial `R(C; λ, x)`.
- `Papers.arxiv_2508_00561.charPoly_eq_tuttePoly`,
  `Papers.arxiv_2508_00561.tuttePoly_eq_dichromatic`,
  `Papers.arxiv_2508_00561.dichromatic_neg_one_eq_charPoly`,
  `Papers.arxiv_2508_00561.subsetCorank_eq_mvTutte`,
  `Papers.arxiv_2508_00561.sizeCorank_eq_rankGen`,
  `Papers.arxiv_2508_00561.rankGen_eq_sizeCorank`,
  `Papers.arxiv_2508_00561.sizeCorank_neg_one`, `Papers.arxiv_2508_00561.rankGen_neg_neg_one`,
  `Papers.arxiv_2508_00561.tuttePoly_eq_rankGen`: algebraic relations among the invariants.

## Source correspondence

From `Manuscript.tex` (`arXiv:2508.00561`, Section 2 and Section 3):
- Section 2.1: `tuttePoly`, `charPoly`,
  `charPoly_eq_tuttePoly`, `mvTutte`, `dichromatic`, `tuttePoly_eq_dichromatic`.
- Section 2.2: `dichromatic_neg_one_eq_charPoly`.
- Section 3: `subsetCorank`, `subsetCorank_eq_mvTutte`,
  `sizeCorank`, `rankGen`, `sizeCorank_eq_rankGen`, `rankGen_eq_sizeCorank`,
  `sizeCorank_neg_one`, `rankGen_neg_neg_one`, `tuttePoly_eq_rankGen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00561

open Finset Matroid

section Definitions

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

/-- The multivariate Tutte polynomial `Z(C; λ, x) = ∑_{A ∈ C} λ^{-r_C(A)} ∏_{e ∈ A} x_e` of a
semimatroid `S`, evaluated at an invertible scalar `lam : Rˣ` and element weights `x : α → R`. -/
def mvTutte (S : Semimatroid α) (lam : Rˣ) (x : α → R) : R :=
  ∑ A ∈ S.C, ((lam⁻¹ : Rˣ) : R) ^ S.rk A * ∏ e ∈ A, x e

/-- Unfolded definition of `mvTutte`. -/
lemma mvTutte_def (S : Semimatroid α) (lam : Rˣ) (x : α → R) :
    mvTutte S lam x = ∑ A ∈ S.C, ((lam⁻¹ : Rˣ) : R) ^ S.rk A * ∏ e ∈ A, x e := by
  rfl

/-- The dichromatic polynomial `Z(C; λ, x) = ∑_{A ∈ C} λ^{-r_C(A)} x^{|A|}` of a semimatroid `S`,
obtained from `mvTutte` by specializing all variables `x_e` to `x`. -/
def dichromatic (S : Semimatroid α) (lam : Rˣ) (x : R) : R :=
  ∑ A ∈ S.C, ((lam⁻¹ : Rˣ) : R) ^ S.rk A * x ^ A.card

/-- Unfolded definition of `dichromatic`. -/
lemma dichromatic_def (S : Semimatroid α) (lam : Rˣ) (x : R) :
    dichromatic S lam x = ∑ A ∈ S.C, ((lam⁻¹ : Rˣ) : R) ^ S.rk A * x ^ A.card := by
  rfl

/-- `dichromatic` is the specialization of `mvTutte` at constant weight `fun _ ↦ x`. -/
lemma mvTutte_const (S : Semimatroid α) (lam : Rˣ) (x : R) :
    mvTutte S lam (fun _ ↦ x) = dichromatic S lam x := by
  simp [mvTutte_def, dichromatic_def]

/-- The standard Tutte polynomial
`T(C; λ, x) = ∑_{A ∈ C} (λ - 1)^{r(C) - r_C(A)} (x - 1)^{|A| - r_C(A)}` of a semimatroid `S`. -/
def tuttePoly (S : Semimatroid α) (lam x : R) : R :=
  ∑ A ∈ S.C, (lam - 1) ^ (S.totalRank - S.rk A) * (x - 1) ^ (A.card - S.rk A)

/-- Unfolded definition of `tuttePoly`. -/
lemma tuttePoly_def (S : Semimatroid α) (lam x : R) :
    tuttePoly S lam x =
      ∑ A ∈ S.C, (lam - 1) ^ (S.totalRank - S.rk A) * (x - 1) ^ (A.card - S.rk A) := by
  rfl

/-- The characteristic polynomial `χ(C; λ) = ∑_{A ∈ C} (-1)^{|A|} λ^{r(C) - r_C(A)}` of a
semimatroid `S`. -/
def charPoly (S : Semimatroid α) (lam : R) : R :=
  ∑ A ∈ S.C, (-1 : R) ^ A.card * lam ^ (S.totalRank - S.rk A)

/-- Unfolded definition of `charPoly`. -/
lemma charPoly_def (S : Semimatroid α) (lam : R) :
    charPoly S lam = ∑ A ∈ S.C, (-1 : R) ^ A.card * lam ^ (S.totalRank - S.rk A) := by
  rfl

/-- The subset-corank polynomial `SC(C; λ, x) = ∑_{A ∈ C} λ^{r(C) - r_C(A)} ∏_{e ∈ A} x_e` of a
semimatroid `S`. -/
def subsetCorank (S : Semimatroid α) (lam : R) (x : α → R) : R :=
  ∑ A ∈ S.C, lam ^ (S.totalRank - S.rk A) * ∏ e ∈ A, x e

/-- Unfolded definition of `subsetCorank`. -/
lemma subsetCorank_def (S : Semimatroid α) (lam : R) (x : α → R) :
    subsetCorank S lam x = ∑ A ∈ S.C, lam ^ (S.totalRank - S.rk A) * ∏ e ∈ A, x e := by
  rfl

/-- The size-corank polynomial `SC(C; λ, x) = ∑_{A ∈ C} λ^{r(C) - r_C(A)} x^{|A|}` of a
semimatroid `S`. -/
def sizeCorank (S : Semimatroid α) (lam x : R) : R :=
  ∑ A ∈ S.C, lam ^ (S.totalRank - S.rk A) * x ^ A.card

/-- Unfolded definition of `sizeCorank`. -/
lemma sizeCorank_def (S : Semimatroid α) (lam x : R) :
    sizeCorank S lam x = ∑ A ∈ S.C, lam ^ (S.totalRank - S.rk A) * x ^ A.card := by
  rfl

/-- `sizeCorank` is the specialization of `subsetCorank` at constant weight `fun _ ↦ x`. -/
lemma subsetCorank_const (S : Semimatroid α) (lam x : R) :
    subsetCorank S lam (fun _ ↦ x) = sizeCorank S lam x := by
  simp [subsetCorank_def, sizeCorank_def]

/-- The rank generating polynomial `R(C; λ, x) = ∑_{A ∈ C} λ^{r(C) - r_C(A)} x^{|A| - r_C(A)}` of
a semimatroid `S`. -/
def rankGen (S : Semimatroid α) (lam x : R) : R :=
  ∑ A ∈ S.C, lam ^ (S.totalRank - S.rk A) * x ^ (A.card - S.rk A)

/-- Unfolded definition of `rankGen`. -/
lemma rankGen_def (S : Semimatroid α) (lam x : R) :
    rankGen S lam x = ∑ A ∈ S.C, lam ^ (S.totalRank - S.rk A) * x ^ (A.card - S.rk A) := by
  rfl

/-! ### Fundamental Relations Among Polynomial Invariants -/

/-- When `S.E = ∅`, both `tuttePoly` and `charPoly` equal `1`. -/
lemma tuttePoly_of_ground_empty (S : Semimatroid α) (hE : S.E = ∅) (lam x : R) :
    tuttePoly S lam x = 1 := by
  have hC : S.C = {∅} := by
    ext A
    simp only [mem_singleton]
    exact ⟨fun hA ↦ subset_empty.mp (hE ▸ S.subset_ground hA), fun h ↦ h ▸ S.empty_mem⟩
  rw [tuttePoly_def, hC, sum_singleton]
  simp [Semimatroid.totalRank_def, hC]

lemma charPoly_of_ground_empty (S : Semimatroid α) (hE : S.E = ∅) (lam : R) :
    charPoly S lam = 1 := by
  have hC : S.C = {∅} := by
    ext A
    simp only [mem_singleton]
    exact ⟨fun hA ↦ subset_empty.mp (hE ▸ S.subset_ground hA), fun h ↦ h ▸ S.empty_mem⟩
  rw [charPoly_def, hC, sum_singleton]
  simp [Semimatroid.totalRank_def, hC]

/-- Relation between `charPoly` and `tuttePoly`: `χ(C; λ) = (-1)^{r(C)} T(C; 1 - λ, 0)`. -/
theorem charPoly_eq_tuttePoly (S : Semimatroid α) (lam : R) :
    charPoly S lam = (-1 : R) ^ S.totalRank * tuttePoly S (1 - lam) 0 := by
  rw [charPoly_def, tuttePoly_def, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  have hr1 : S.rk A ≤ S.totalRank := S.rk_le_totalRank A
  have hr2 : S.rk A ≤ A.card := S.rk_le_card A
  have h1 : (1 - lam - 1 : R) = (-1 : R) * lam := by ring
  have h2 : (0 - 1 : R) = -1 := by ring
  rw [h1, h2, mul_pow]
  have hp1 : (-1 : R) ^ S.totalRank * ((-1 : R) ^ (S.totalRank - S.rk A) *
      lam ^ (S.totalRank - S.rk A) * (-1 : R) ^ (A.card - S.rk A)) =
      ((-1 : R) ^ S.totalRank * (-1 : R) ^ (S.totalRank - S.rk A) *
      (-1 : R) ^ (A.card - S.rk A)) * lam ^ (S.totalRank - S.rk A) := by ring
  rw [hp1]
  congr 1
  rw [← pow_add, ← pow_add]
  have hexp : S.totalRank + (S.totalRank - S.rk A) + (A.card - S.rk A) =
      A.card + 2 * (S.totalRank - S.rk A) := by omega
  rw [hexp, pow_add, pow_mul]
  norm_num

/-- Equation (2.9): for units `u, v : Rˣ` with `u = λ - 1` and `v = x - 1`,
`T(C; λ, x) = (λ - 1)^{r(C)} Z(C; (λ - 1)(x - 1), x - 1)`. -/
theorem tuttePoly_eq_dichromatic (S : Semimatroid α) {lam x : R} {u v : Rˣ}
    (hu : (u : R) = lam - 1) (hv : (v : R) = x - 1) :
    tuttePoly S lam x = (lam - 1) ^ S.totalRank * dichromatic S (u * v) (x - 1) := by
  rw [tuttePoly_def, dichromatic_def, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  have hr1 : S.rk A ≤ S.totalRank := S.rk_le_totalRank A
  have hr2 : S.rk A ≤ A.card := S.rk_le_card A
  rw [← hu, ← hv, mul_inv, Units.val_mul, mul_pow]
  have hsplit1 : (u : R) ^ S.totalRank = (u : R) ^ (S.totalRank - S.rk A) * (u : R) ^ S.rk A := by
    rw [← pow_add, Nat.sub_add_cancel hr1]
  have hsplit2 : (v : R) ^ A.card = (v : R) ^ (A.card - S.rk A) * (v : R) ^ S.rk A := by
    rw [← pow_add, Nat.sub_add_cancel hr2]
  rw [hsplit1, hsplit2]
  have hcancel_u : (u : R) ^ S.rk A * ((u⁻¹ : Rˣ) : R) ^ S.rk A = 1 := by
    rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  have hcancel_v : (v : R) ^ S.rk A * ((v⁻¹ : Rˣ) : R) ^ S.rk A = 1 := by
    rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  calc (u : R) ^ (S.totalRank - S.rk A) * (v : R) ^ (A.card - S.rk A)
      = (u : R) ^ (S.totalRank - S.rk A) * (v : R) ^ (A.card - S.rk A) *
          ((u : R) ^ S.rk A * ((u⁻¹ : Rˣ) : R) ^ S.rk A) *
          ((v : R) ^ S.rk A * ((v⁻¹ : Rˣ) : R) ^ S.rk A) := by rw [hcancel_u, hcancel_v]; ring
    _ = (u : R) ^ (S.totalRank - S.rk A) * (u : R) ^ S.rk A *
          (((u⁻¹ : Rˣ) : R) ^ S.rk A * ((v⁻¹ : Rˣ) : R) ^ S.rk A *
            ((v : R) ^ (A.card - S.rk A) * (v : R) ^ S.rk A)) := by ring

/-- Equation (2.11): `Z(C; λ, -1) = λ^{-r(C)} χ(C; λ)`. -/
theorem dichromatic_neg_one_eq_charPoly (S : Semimatroid α) (lam : Rˣ) :
    dichromatic S lam (-1) = ((lam⁻¹ : Rˣ) : R) ^ S.totalRank * charPoly S (lam : R) := by
  rw [dichromatic_def, charPoly_def, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  have hr : S.rk A ≤ S.totalRank := S.rk_le_totalRank A
  have hsplit : ((lam⁻¹ : Rˣ) : R) ^ S.totalRank =
      ((lam⁻¹ : Rˣ) : R) ^ S.rk A * ((lam⁻¹ : Rˣ) : R) ^ (S.totalRank - S.rk A) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hcancel : ((lam⁻¹ : Rˣ) : R) ^ (S.totalRank - S.rk A) *
      (lam : R) ^ (S.totalRank - S.rk A) = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  rw [hsplit]
  calc ((lam⁻¹ : Rˣ) : R) ^ S.rk A * (-1 : R) ^ A.card
      = ((lam⁻¹ : Rˣ) : R) ^ S.rk A * (-1 : R) ^ A.card *
          (((lam⁻¹ : Rˣ) : R) ^ (S.totalRank - S.rk A) *
            (lam : R) ^ (S.totalRank - S.rk A)) := by rw [hcancel, mul_one]
    _ = ((lam⁻¹ : Rˣ) : R) ^ S.rk A * ((lam⁻¹ : Rˣ) : R) ^ (S.totalRank - S.rk A) *
          ((-1 : R) ^ A.card * (lam : R) ^ (S.totalRank - S.rk A)) := by ring

/-- Equation (3.1): `SC(C; λ, x) = λ^{r(C)} Z(C; λ, x)` for `λ : Rˣ`. -/
theorem subsetCorank_eq_mvTutte (S : Semimatroid α) (lam : Rˣ) (x : α → R) :
    subsetCorank S (lam : R) x = (lam : R) ^ S.totalRank * mvTutte S lam x := by
  rw [subsetCorank_def, mvTutte_def, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  have hr : S.rk A ≤ S.totalRank := S.rk_le_totalRank A
  have hsplit : (lam : R) ^ S.totalRank =
      (lam : R) ^ (S.totalRank - S.rk A) * (lam : R) ^ S.rk A := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hcancel : (lam : R) ^ S.rk A * ((lam⁻¹ : Rˣ) : R) ^ S.rk A = 1 := by
    rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  rw [hsplit]
  calc (lam : R) ^ (S.totalRank - S.rk A) * ∏ e ∈ A, x e
      = (lam : R) ^ (S.totalRank - S.rk A) *
          ((lam : R) ^ S.rk A * ((lam⁻¹ : Rˣ) : R) ^ S.rk A) * ∏ e ∈ A, x e := by
        rw [hcancel, mul_one]
    _ = (lam : R) ^ (S.totalRank - S.rk A) * (lam : R) ^ S.rk A *
          (((lam⁻¹ : Rˣ) : R) ^ S.rk A * ∏ e ∈ A, x e) := by ring

/-- Relation between `sizeCorank` and `rankGen`: `x^{-r(C)} SC(C; x λ, x) = R(C; λ, x)` for
`x : Rˣ` (and the division-free identity `SC(C; x λ, x) = x^{r(C)} R(C; λ, x)` for all `x`). -/
theorem sizeCorank_mul_eq_rankGen (S : Semimatroid α) (lam x : R) :
    sizeCorank S (x * lam) x = x ^ S.totalRank * rankGen S lam x := by
  rw [sizeCorank_def, rankGen_def, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  have hr1 : S.rk A ≤ S.totalRank := S.rk_le_totalRank A
  have hr2 : S.rk A ≤ A.card := S.rk_le_card A
  rw [mul_pow]
  have h1 : x ^ (S.totalRank - S.rk A) * x ^ A.card =
      x ^ S.totalRank * x ^ (A.card - S.rk A) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc x ^ (S.totalRank - S.rk A) * lam ^ (S.totalRank - S.rk A) * x ^ A.card
      = (x ^ (S.totalRank - S.rk A) * x ^ A.card) * lam ^ (S.totalRank - S.rk A) := by ring
    _ = x ^ S.totalRank * x ^ (A.card - S.rk A) * lam ^ (S.totalRank - S.rk A) := by rw [h1]
    _ = x ^ S.totalRank * (lam ^ (S.totalRank - S.rk A) * x ^ (A.card - S.rk A)) := by ring

/-- Unit version of `x^{-r(C)} SC(C; x λ, x) = R(C; λ, x)`. -/
theorem rankGen_eq_sizeCorank (S : Semimatroid α) (lam : R) (x : Rˣ) :
    ((x⁻¹ : Rˣ) : R) ^ S.totalRank * sizeCorank S ((x : R) * lam) (x : R) =
      rankGen S lam (x : R) := by
  rw [sizeCorank_mul_eq_rankGen, ← mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_pow, one_mul]

/-- Equation (3.2): `SC(C; λ, x) = x^{r(C)} R(C; λ x⁻¹, x)` for `x : Rˣ`. -/
theorem sizeCorank_eq_rankGen (S : Semimatroid α) (lam : R) (x : Rˣ) :
    sizeCorank S lam (x : R) =
      (x : R) ^ S.totalRank * rankGen S (lam * ((x⁻¹ : Rˣ) : R)) (x : R) := by
  have h := sizeCorank_mul_eq_rankGen S (lam * ((x⁻¹ : Rˣ) : R)) (x : R)
  have harg : (x : R) * (lam * ((x⁻¹ : Rˣ) : R)) = lam := by
    rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rwa [harg] at h

/-- Specialization of `sizeCorank` to `charPoly`: `SC(C; λ, -1) = χ(C; λ)`. -/
theorem sizeCorank_neg_one (S : Semimatroid α) (lam : R) :
    sizeCorank S lam (-1) = charPoly S lam := by
  rw [sizeCorank_def, charPoly_def]
  refine sum_congr rfl fun A _ ↦ mul_comm _ _

/-- Specialization of `rankGen` to `charPoly`: `R(C; -λ, -1) = (-1)^{r(C)} χ(C; λ)`. -/
theorem rankGen_neg_neg_one (S : Semimatroid α) (lam : R) :
    rankGen S (-lam) (-1) = (-1 : R) ^ S.totalRank * charPoly S lam := by
  have h := sizeCorank_mul_eq_rankGen S (-lam) (-1 : R)
  have h1 : (-1 : R) * (-lam) = lam := by ring
  rw [h1, sizeCorank_neg_one] at h
  have hsq : (-1 : R) ^ S.totalRank * (-1 : R) ^ S.totalRank = 1 := by
    rw [← mul_pow]; norm_num
  calc rankGen S (-lam) (-1)
      = (-1 : R) ^ S.totalRank * ((-1 : R) ^ S.totalRank * rankGen S (-lam) (-1)) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : R) ^ S.totalRank * charPoly S lam := by rw [← h]

/-- Fundamental relation between `tuttePoly` and `rankGen`: `T(C; λ, x) = R(C; λ - 1, x - 1)`. -/
theorem tuttePoly_eq_rankGen (S : Semimatroid α) (lam x : R) :
    tuttePoly S lam x = rankGen S (lam - 1) (x - 1) := by
  rfl

end Definitions

end Papers.arxiv_2508_00561
