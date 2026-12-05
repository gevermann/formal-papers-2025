module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Rings as unions of
   proper ideals", arXiv:2508.05455 (v2), https://arxiv.org/abs/2508.05455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2508_05455.CoveringThree

import PaperLib.GroupTheory.PGroup.CoveringNumber
import Papers.arxiv_2508_05455.PrimePowerReduction
import Papers.arxiv_2508_05455.SmallOrder

/-!
# Finite-Field $3 \times 3$ Matrix Rings and Open-Question Results

This module formalizes the finite-field $3 \times 3$ matrix ring constructions and open-question
special cases from Section 3 (lines 207–214) of Malcolm Hoong Wai Chen, *Rings as unions of proper
ideals* (`arXiv:2508.05455v2`), under standard Lean axioms:

1. **Finite-field $3 \times 3$ matrix rings**: over any finite field `K` (and specifically
   `GaloisField p d` of size $q = p^d$), `topRowMatrixSubring K` has $\eta_\ell = q + 1$ and
   $\eta_r = \eta = \top$, while its transpose dual `leftColMatrixSubring K` has $\eta_r = q + 1$
   and $\eta_\ell = \eta = \top$.
2. **Question 3 at `p = 2`**: characterization of associative non-unital rings with
   $\eta(R) = 3$, $\eta_\ell(R) = 3$, or $\eta_r(R) = 3$ via factor rings isomorphic to `RingR1 2`,
   `RingR2 2`, and `RingR3 2`.
3. **Question 2 strict-inequality witnesses**: concrete rings witnessing strict inequalities along
   the covering-number chain $\sigma(R^+) \le \sigma(R) \le \eta_\ell(R), \eta_r(R) \le \eta(R)$,
   including `topRowMatrixSubring (GaloisField 2 2)` with $\sigma(R^+) = 3 < 5 = \eta_\ell(R) <
   \top = \eta_r(R) = \eta(R)$.

## Main declarations

- `Papers.«arxiv-2508.05455».topRowMatrixSubring`
- `Papers.«arxiv-2508.05455».leftColMatrixSubring`
- `Papers.«arxiv-2508.05455».topRowMatrixSubringOpEquivLeftCol`
- `Papers.«arxiv-2508.05455».coveringNumbers_topRowMatrixSubring`
- `Papers.«arxiv-2508.05455».coveringNumbers_leftColMatrixSubring`
- `Papers.«arxiv-2508.05455».werner_galoisField_matrix_rings`
- `Papers.«arxiv-2508.05455».question3_prime_two_characterization`
- `Papers.«arxiv-2508.05455».strict_inequalities_covering_chain`

## Source correspondence

- `rings-unions-of-ideals-v2.tex` (`arXiv:2508.05455v2`):
  - Section 3, line 207: `topRowMatrixSubring`, `leftColMatrixSubring`,
    `topRowMatrixSubringOpEquivLeftCol`, `coveringNumbers_topRowMatrixSubring`,
    `coveringNumbers_leftColMatrixSubring`, `werner_galoisField_matrix_rings`.
  - Section 3, lines 209–214: `question3_prime_two_characterization`,
    `strict_inequalities_covering_chain`.
-/

public section

namespace Papers.arxiv_2508_05455

/-- The top-left $1 \times 2$ row subring of $3 \times 3$ matrices over `K`, consisting of matrices
supported in entries `(0, 0)` and `(0, 1)`. -/
@[expose] def topRowMatrixSubring (K : Type*) [Ring K] :
    NonUnitalSubring (Matrix (Fin 3) (Fin 3) K) where
  carrier :=
    {M | M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' {M N} hM hN :=
    ⟨by simp [hM.1, hN.1], by simp [hM.2.1, hN.2.1], by simp [hM.2.2.1, hN.2.2.1],
     by simp [hM.2.2.2.1, hN.2.2.2.1], by simp [hM.2.2.2.2.1, hN.2.2.2.2.1],
     by simp [hM.2.2.2.2.2.1, hN.2.2.2.2.2.1], by simp [hM.2.2.2.2.2.2, hN.2.2.2.2.2.2]⟩
  neg_mem' {M} hM :=
    ⟨by simp [hM.1], by simp [hM.2.1], by simp [hM.2.2.1], by simp [hM.2.2.2.1],
     by simp [hM.2.2.2.2.1], by simp [hM.2.2.2.2.2.1], by simp [hM.2.2.2.2.2.2]⟩
  mul_mem' {M N} hM hN := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1,
        hM.2.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2, hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1,
        hN.2.2.2.2.1, hN.2.2.2.2.2.1, hN.2.2.2.2.2.2]

theorem topRowMatrixSubring_def (K : Type*) [Ring K] :
    (topRowMatrixSubring K : Set (Matrix (Fin 3) (Fin 3) K)) =
      {M | M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0} :=
  rfl

@[simp, grind =] theorem mem_topRowMatrixSubring_iff {K : Type*} [Ring K]
    {M : Matrix (Fin 3) (Fin 3) K} :
    M ∈ topRowMatrixSubring K ↔
      M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0 :=
  Iff.rfl

/-- The top-left $2 \times 1$ column subring of $3 \times 3$ matrices over `K`, consisting of
matrices supported in entries `(0, 0)` and `(1, 0)`. -/
@[expose] def leftColMatrixSubring (K : Type*) [Ring K] :
    NonUnitalSubring (Matrix (Fin 3) (Fin 3) K) where
  carrier :=
    {M | M 2 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0 ∧ M 2 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' {M N} hM hN :=
    ⟨by simp [hM.1, hN.1], by simp [hM.2.1, hN.2.1], by simp [hM.2.2.1, hN.2.2.1],
     by simp [hM.2.2.2.1, hN.2.2.2.1], by simp [hM.2.2.2.2.1, hN.2.2.2.2.1],
     by simp [hM.2.2.2.2.2.1, hN.2.2.2.2.2.1], by simp [hM.2.2.2.2.2.2, hN.2.2.2.2.2.2]⟩
  neg_mem' {M} hM :=
    ⟨by simp [hM.1], by simp [hM.2.1], by simp [hM.2.2.1], by simp [hM.2.2.2.1],
     by simp [hM.2.2.2.2.1], by simp [hM.2.2.2.2.2.1], by simp [hM.2.2.2.2.2.2]⟩
  mul_mem' {M N} hM hN := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1,
        hM.2.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2, hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1,
        hN.2.2.2.2.1, hN.2.2.2.2.2.1, hN.2.2.2.2.2.2]

theorem leftColMatrixSubring_def (K : Type*) [Ring K] :
    (leftColMatrixSubring K : Set (Matrix (Fin 3) (Fin 3) K)) =
      {M | M 2 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0 ∧ M 2 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0} :=
  rfl

@[simp, grind =] theorem mem_leftColMatrixSubring_iff {K : Type*} [Ring K]
    {M : Matrix (Fin 3) (Fin 3) K} :
    M ∈ leftColMatrixSubring K ↔
      M 2 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0 ∧ M 2 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 :=
  Iff.rfl

/-- Matrix transpose isomorphism `(topRowMatrixSubring K)ᵐᵒᵖ ≃+* leftColMatrixSubring K` over a
commutative ring `K`. -/
def topRowMatrixSubringOpEquivLeftCol (K : Type*) [CommRing K] :
    (topRowMatrixSubring K)ᵐᵒᵖ ≃+* leftColMatrixSubring K where
  toFun w := ⟨w.unop.1.transpose, by
    obtain ⟨h02, h10, h11, h12, h20, h21, h22⟩ := mem_topRowMatrixSubring_iff.mp w.unop.2
    exact ⟨h02, h10, h11, h12, h20, h21, h22⟩⟩
  invFun N := MulOpposite.op ⟨N.1.transpose, by
    obtain ⟨h20, h01, h11, h21, h02, h12, h22⟩ := mem_leftColMatrixSubring_iff.mp N.2
    exact ⟨h20, h01, h11, h21, h02, h12, h22⟩⟩
  left_inv w := MulOpposite.unop_injective (Subtype.ext (Matrix.transpose_transpose w.unop.1))
  right_inv N := Subtype.ext (Matrix.transpose_transpose N.1)
  map_mul' w₁ w₂ := Subtype.ext (Matrix.transpose_mul w₂.unop.1 w₁.unop.1)
  map_add' _ _ := Subtype.ext rfl

private def topRowCoordEquiv (K : Type*) [Ring K] : topRowMatrixSubring K ≃+ K × K where
  toFun M := (M.1 0 0, M.1 0 1)
  invFun p :=
    ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then p.1 else if i = 0 ∧ j = 1 then p.2 else 0,
     by simp [mem_topRowMatrixSubring_iff]⟩
  left_inv M := by
    obtain ⟨h02, h10, h11, h12, h20, h21, h22⟩ := mem_topRowMatrixSubring_iff.mp M.2
    ext i j; fin_cases i <;> fin_cases j <;> simp [h02, h10, h11, h12, h20, h21, h22]
  right_inv p := by cases p; simp
  map_add' _ _ := rfl

private def topRowE00 (K : Type*) [Ring K] (c : K) : topRowMatrixSubring K :=
  (topRowCoordEquiv K).symm (c, 0)

private lemma topRowE00_apply_zero_zero {K : Type*} [Ring K] (c : K) :
    (topRowE00 K c).1 0 0 = c := rfl

private lemma topRowCoordEquiv_mul {K : Type*} [Ring K] (M N : topRowMatrixSubring K) :
    topRowCoordEquiv K (M * N) = (M.1 0 0 * N.1 0 0, M.1 0 0 * N.1 0 1) := by
  obtain ⟨h02, _, _, _, _, _, _⟩ := mem_topRowMatrixSubring_iff.mp M.2
  obtain ⟨_, k10, k11, _, k20, k21, _⟩ := mem_topRowMatrixSubring_iff.mp N.2
  refine Prod.ext ?_ ?_
  · change (M.1 * N.1) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_three, h02, k10, k20]
  · change (M.1 * N.1) 0 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_three, h02, k11, k21]

private lemma topRowE00_mul {K : Type*} [Ring K] (c : K) (M : topRowMatrixSubring K) :
    topRowCoordEquiv K (topRowE00 K c * M) = (c * M.1 0 0, c * M.1 0 1) := by
  rw [topRowCoordEquiv_mul, topRowE00_apply_zero_zero]

private lemma card_leftIdeal_le_of_ne_top {K : Type*} [Field K] [Fintype K]
    {L : NonUnitalSubring (topRowMatrixSubring K)} (hL : L.IsLeftIdeal) (htop : L ≠ ⊤) :
    Nat.card L ≤ Fintype.card K := by
  by_cases hbot : ∀ v ∈ L, v = 0
  · have : Subsingleton L := ⟨fun u v ↦ Subtype.ext ((hbot u.1 u.2).trans (hbot v.1 v.2).symm)⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr this).trans Fintype.card_pos
  · push Not at hbot
    obtain ⟨v₀, hv₀L, hv₀_ne⟩ := hbot
    set x₀ := v₀.1 0 0; set y₀ := v₀.1 0 1
    have hxy0 : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
      by_contra! hboth
      apply hv₀_ne
      apply (topRowCoordEquiv K).injective
      exact Prod.ext hboth.1 hboth.2
    have hdet0 : ∀ w ∈ L, x₀ * w.1 0 1 - w.1 0 0 * y₀ = 0 := by
      intro w hwL
      by_contra hdet
      have hd : x₀ * w.1 0 1 - w.1 0 0 * y₀ ≠ 0 := hdet
      apply htop
      rw [eq_top_iff]
      intro z _
      set d := x₀ * w.1 0 1 - w.1 0 0 * y₀
      set c₁ := (z.1 0 0 * w.1 0 1 - w.1 0 0 * z.1 0 1) / d
      set c₂ := (x₀ * z.1 0 1 - z.1 0 0 * y₀) / d
      have heq : topRowE00 K c₁ * v₀ + topRowE00 K c₂ * w = z := by
        apply (topRowCoordEquiv K).injective
        rw [map_add, topRowE00_mul, topRowE00_mul]
        refine Prod.ext ?_ ?_
        · change c₁ * x₀ + c₂ * w.1 0 0 = z.1 0 0
          dsimp only [c₁, c₂]; field_simp; dsimp only [d]; ring
        · change c₁ * y₀ + c₂ * w.1 0 1 = z.1 0 1
          dsimp only [c₁, c₂]; field_simp; dsimp only [d]; ring
      exact heq ▸ L.add_mem (hL hv₀L) (hL hwL)
    let f : K → topRowMatrixSubring K := fun c ↦ topRowE00 K c * v₀
    have hsub : ∀ u : L, ∃ c : K, f c = u.1 := fun ⟨u, huL⟩ ↦ by
      have hd := hdet0 u huL
      rcases hxy0 with hx₀ | hy₀
      · refine ⟨u.1 0 0 / x₀, (topRowCoordEquiv K).injective ?_⟩
        rw [topRowE00_mul]
        have hu1 : u.1 0 0 / x₀ * y₀ = u.1 0 1 := by
          have : x₀ * u.1 0 1 = u.1 0 0 * y₀ := sub_eq_zero.mp hd
          field_simp; linear_combination -this
        refine Prod.ext ?_ hu1
        change u.1 0 0 / x₀ * x₀ = u.1 0 0
        exact div_mul_cancel₀ _ hx₀
      · refine ⟨u.1 0 1 / y₀, (topRowCoordEquiv K).injective ?_⟩
        rw [topRowE00_mul]
        have hu0 : u.1 0 1 / y₀ * x₀ = u.1 0 0 := by
          have : x₀ * u.1 0 1 = u.1 0 0 * y₀ := sub_eq_zero.mp hd
          field_simp; linear_combination this
        refine Prod.ext hu0 ?_
        change u.1 0 1 / y₀ * y₀ = u.1 0 1
        exact div_mul_cancel₀ _ hy₀
    let g : L → K := fun u ↦ (hsub u).choose
    have hginj : Function.Injective g := fun u₁ u₂ hg ↦ Subtype.ext (by
      rw [← (hsub u₁).choose_spec, ← (hsub u₂).choose_spec]
      exact congrArg f hg)
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective g hginj

private def topRowLineLeftIdeal (K : Type*) [Field K] :
    Option K → NonUnitalSubring (topRowMatrixSubring K)
  | some c =>
    { carrier := {M | M.1 0 1 = c * M.1 0 0}
      zero_mem' := by simp
      add_mem' {M N} hM hN := by
        change M.1 0 1 + N.1 0 1 = c * (M.1 0 0 + N.1 0 0); rw [hM, hN, mul_add]
      neg_mem' {M} hM := by change -M.1 0 1 = c * -M.1 0 0; rw [hM, mul_neg]
      mul_mem' {M N} _ hN := by
        have hmul := topRowCoordEquiv_mul M N
        have hx : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 := (Prod.ext_iff.mp hmul).1
        have hy : (M * N).1 0 1 = M.1 0 0 * N.1 0 1 := (Prod.ext_iff.mp hmul).2
        change (M * N).1 0 1 = c * (M * N).1 0 0
        rw [hx, hy, show N.1 0 1 = c * N.1 0 0 from hN]; ring }
  | none =>
    { carrier := {M | M.1 0 0 = 0}
      zero_mem' := rfl
      add_mem' {M N} hM hN := by change M.1 0 0 + N.1 0 0 = 0; rw [hM, hN, add_zero]
      neg_mem' {M} hM := by change -M.1 0 0 = 0; rw [hM, neg_zero]
      mul_mem' {M N} _ hN := by
        have hx : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 :=
          (Prod.ext_iff.mp (topRowCoordEquiv_mul M N)).1
        change (M * N).1 0 0 = 0
        rw [hx, show N.1 0 0 = 0 from hN, mul_zero] }

private lemma isLeftIdeal_topRowLineLeftIdeal (K : Type*) [Field K] (o : Option K) :
    (topRowLineLeftIdeal K o).IsLeftIdeal := by
  intro M N hN
  cases o with
  | none =>
    have hx : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 :=
      (Prod.ext_iff.mp (topRowCoordEquiv_mul M N)).1
    change (M * N).1 0 0 = 0
    rw [hx, show N.1 0 0 = 0 from hN, mul_zero]
  | some c =>
    have hmul := topRowCoordEquiv_mul M N
    have hx : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 := (Prod.ext_iff.mp hmul).1
    have hy : (M * N).1 0 1 = M.1 0 0 * N.1 0 1 := (Prod.ext_iff.mp hmul).2
    change (M * N).1 0 1 = c * (M * N).1 0 0
    rw [hx, hy, show N.1 0 1 = c * N.1 0 0 from hN]; ring

private lemma topRowLineLeftIdeal_ne_top (K : Type*) [Field K] (o : Option K) :
    topRowLineLeftIdeal K o ≠ ⊤ := by
  intro htop
  cases o with
  | none =>
    have hmem : topRowE00 K 1 ∈ topRowLineLeftIdeal K none := by rw [htop]; trivial
    exact one_ne_zero (show (1 : K) = 0 from hmem)
  | some c =>
    have hmem : (topRowCoordEquiv K).symm (0, 1) ∈ topRowLineLeftIdeal K (some c) := by
      rw [htop]; trivial
    have h10 : (1 : K) = c * 0 := hmem
    rw [mul_zero] at h10; exact one_ne_zero h10

private lemma mem_topRowLineLeftIdeal_none_iff {K : Type*} [Field K]
    {M : topRowMatrixSubring K} :
    M ∈ topRowLineLeftIdeal K none ↔ M.1 0 0 = 0 := Iff.rfl

private lemma mem_topRowLineLeftIdeal_some_iff {K : Type*} [Field K] {c : K}
    {M : topRowMatrixSubring K} :
    M ∈ topRowLineLeftIdeal K (some c) ↔ M.1 0 1 = c * M.1 0 0 := Iff.rfl

/-- Covering-number profile of `topRowMatrixSubring K` over any finite field `K`:
$\eta_\ell = |K| + 1$ while $\eta_r = \eta = \top$. -/
theorem coveringNumbers_topRowMatrixSubring (K : Type*) [Field K] [Fintype K] :
    NonUnitalSubring.leftIdealCoveringNumber (topRowMatrixSubring K) = (Fintype.card K + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (topRowMatrixSubring K) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (topRowMatrixSubring K) = ⊤ := by
  classical
  have he_id : ∃ e : topRowMatrixSubring K, ∀ M, e * M = M :=
    ⟨topRowE00 K 1, fun M ↦ (topRowCoordEquiv K).injective (by
      rw [topRowE00_mul, one_mul, one_mul]; rfl)⟩
  obtain ⟨hr_top, ht_top⟩ :=
    NonUnitalSubring.rightIdealCoveringNumber_eq_top_of_exists_left_id he_id
  refine ⟨le_antisymm ?_ ?_, hr_top, ht_top⟩
  · let eOpt := Fintype.equivFin (Option K)
    have hcard_opt : Fintype.card (Option K) = Fintype.card K + 1 := Fintype.card_option
    have hcast : ∀ x : Fin (Fintype.card (Option K)),
        Fin.cast hcard_opt.symm (Fin.cast hcard_opt x) = x := fun _ ↦ Fin.ext rfl
    let L : Fin (Fintype.card K + 1) → NonUnitalSubring (topRowMatrixSubring K) := fun i ↦
      topRowLineLeftIdeal K (eOpt.symm (Fin.cast hcard_opt.symm i))
    refine NonUnitalSubring.leftIdealCoveringNumber_le_of_cover L
      (fun i ↦ ⟨isLeftIdeal_topRowLineLeftIdeal K _, topRowLineLeftIdeal_ne_top K _⟩) ?_
    ext M; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    by_cases h00 : M.1 0 0 = 0
    · refine ⟨Fin.cast hcard_opt (eOpt none), ?_⟩
      change M ∈ topRowLineLeftIdeal K (eOpt.symm (Fin.cast hcard_opt.symm (Fin.cast hcard_opt
        (eOpt none))))
      rw [hcast, Equiv.symm_apply_apply, mem_topRowLineLeftIdeal_none_iff]
      exact h00
    · refine ⟨Fin.cast hcard_opt (eOpt (some (M.1 0 1 / M.1 0 0))), ?_⟩
      change M ∈ topRowLineLeftIdeal K (eOpt.symm (Fin.cast hcard_opt.symm (Fin.cast hcard_opt
        (eOpt (some (M.1 0 1 / M.1 0 0))))))
      rw [hcast, Equiv.symm_apply_apply, mem_topRowLineLeftIdeal_some_iff]
      exact (div_mul_cancel₀ _ h00).symm
  · rw [NonUnitalSubring.le_leftIdealCoveringNumber_iff]
    intro m L hproper hcov
    rw [Nat.cast_le]
    let _ : Fintype (topRowMatrixSubring K) :=
      Fintype.ofEquiv (K × K) (topRowCoordEquiv K).symm.toEquiv
    have hcardR : Fintype.card (topRowMatrixSubring K) = Fintype.card K ^ 2 := by
      rw [Fintype.card_congr (topRowCoordEquiv K).toEquiv, Fintype.card_prod, sq]
    let S : Finset (topRowMatrixSubring K) := Finset.univ.erase 0
    let Ti : Fin m → Finset (topRowMatrixSubring K) :=
      fun i ↦ Finset.univ.filter fun x ↦ x ∈ L i ∧ x ≠ 0
    have hsub : S ⊆ Finset.univ.biUnion Ti := by
      intro x hx; rw [Finset.mem_erase] at hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hi, hx.1⟩⟩
    have hcard_Ti : ∀ i : Fin m, (Ti i).card ≤ Fintype.card K - 1 := fun i ↦ by
      have hLi : Nat.card (L i) ≤ Fintype.card K :=
        card_leftIdeal_le_of_ne_top (hproper i).1 (hproper i).2
      have hfin_eq : (Finset.univ.filter fun x : topRowMatrixSubring K ↦ x ∈ L i).card =
          Nat.card (L i) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hti_eq :
          Ti i = (Finset.univ.filter fun x : topRowMatrixSubring K ↦ x ∈ L i).erase 0 := by
        ext x; simp [Ti, and_comm]
      have h0 : (0 : topRowMatrixSubring K) ∈ Finset.univ.filter fun x ↦ x ∈ L i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, (L i).zero_mem⟩
      rw [hti_eq, Finset.card_erase_of_mem h0, hfin_eq]
      exact Nat.sub_le_sub_right hLi 1
    have hcount : Fintype.card K ^ 2 - 1 ≤ m * (Fintype.card K - 1) := by
      calc Fintype.card K ^ 2 - 1
          = S.card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardR]
        _ ≤ (Finset.univ.biUnion Ti).card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin m, (Ti i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin m, (Fintype.card K - 1) := Finset.sum_le_sum fun i _ ↦ hcard_Ti i
        _ = m * (Fintype.card K - 1) := by simp
    have hq2 : 1 < Fintype.card K := Fintype.one_lt_card
    have hfact : Fintype.card K ^ 2 - 1 = (Fintype.card K + 1) * (Fintype.card K - 1) := by
      zify [Nat.one_le_of_lt hq2, Nat.one_le_pow 2 _ (lt_trans Nat.zero_lt_one hq2)]; ring
    rw [hfact] at hcount
    exact Nat.le_of_mul_le_mul_right hcount (Nat.sub_pos_of_lt hq2)

/-- Covering-number profile of `leftColMatrixSubring K` over any finite field `K`:
$\eta_r = |K| + 1$ while $\eta_\ell = \eta = \top$. -/
theorem coveringNumbers_leftColMatrixSubring (K : Type*) [Field K] [Fintype K] :
    NonUnitalSubring.rightIdealCoveringNumber (leftColMatrixSubring K) = (Fintype.card K + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (leftColMatrixSubring K) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (leftColMatrixSubring K) = ⊤ := by
  have he := topRowMatrixSubringOpEquivLeftCol K
  obtain ⟨hl, hr, ht⟩ := coveringNumbers_topRowMatrixSubring K
  refine ⟨?_, ?_, ?_⟩
  · rw [← he.rightIdealCoveringNumber_eq, NonUnitalSubring.rightIdealCoveringNumber_op, hl]
  · rw [← he.leftIdealCoveringNumber_eq, NonUnitalSubring.leftIdealCoveringNumber_op, hr]
  · rw [← he.twoSidedIdealCoveringNumber_eq, TwoSidedIdeal.coveringNumber_op, ht]

/-- Instantiation over $\mathbb{F}_q = \mathrm{GaloisField}\, p\, d$ ($q = p^d$): explicit
$3 \times 3$ matrix rings over $\mathbb{F}_q$ with $\eta_\ell(R) = q + 1$ (resp.
$\eta_r(R') = q + 1$). -/
theorem werner_galoisField_matrix_rings (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) :
    (NonUnitalSubring.leftIdealCoveringNumber (topRowMatrixSubring (GaloisField p d)) =
        (p ^ d + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (topRowMatrixSubring (GaloisField p d)) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (topRowMatrixSubring (GaloisField p d)) = ⊤) ∧
    (NonUnitalSubring.rightIdealCoveringNumber (leftColMatrixSubring (GaloisField p d)) =
        (p ^ d + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (leftColMatrixSubring (GaloisField p d)) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (leftColMatrixSubring (GaloisField p d)) = ⊤) := by
  have hfin : Finite (GaloisField p d) :=
    Nat.finite_of_card_ne_zero (by
      rw [GaloisField.card p d hd]
      exact pow_ne_zero d (Fact.out : p.Prime).ne_zero)
  let _ : Fintype (GaloisField p d) := Fintype.ofFinite (GaloisField p d)
  have hcard : Fintype.card (GaloisField p d) = p ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p d hd]
  obtain ⟨h1, h2, h3⟩ := coveringNumbers_topRowMatrixSubring (GaloisField p d)
  obtain ⟨k1, k2, k3⟩ := coveringNumbers_leftColMatrixSubring (GaloisField p d)
  rw [hcard] at h1 k1
  exact ⟨⟨h1, h2, h3⟩, ⟨k1, k2, k3⟩⟩

/-- Affirmative answer to Question 3 at `p = 2`: an associative non-unital ring `R` has two-sided
(resp. left, right) ideal covering number `3` iff `R` has a factor ring isomorphic to `RingR1 2`
(resp. `RingR1 2` or `RingR2 2`; `RingR1 2` or `RingR3 2`). -/
theorem question3_prime_two_characterization (R : Type*) [NonUnitalRing R] :
    (TwoSidedIdeal.coveringNumber R = 3 ↔
      ∃ I : TwoSidedIdeal R, Nonempty ((R ⧸ I) ≃+* RingR1 2)) ∧
    (NonUnitalSubring.leftIdealCoveringNumber R = 3 ↔
      ∃ I : TwoSidedIdeal R,
        Nonempty ((R ⧸ I) ≃+* RingR1 2) ∨ Nonempty ((R ⧸ I) ≃+* RingR2 2)) ∧
    (NonUnitalSubring.rightIdealCoveringNumber R = 3 ↔
      ∃ I : TwoSidedIdeal R,
        Nonempty ((R ⧸ I) ≃+* RingR1 2) ∨ Nonempty ((R ⧸ I) ≃+* RingR3 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [twoSidedIdealCoveringNumber_eq_three_iff]
    exact ⟨fun ⟨I, ⟨e⟩⟩ ↦ ⟨I, ⟨e.trans subringXEquivR1⟩⟩,
      fun ⟨I, ⟨e⟩⟩ ↦ ⟨I, ⟨e.trans subringXEquivR1.symm⟩⟩⟩
  · rw [leftIdealCoveringNumber_eq_three_iff]
    constructor
    · rintro ⟨I, h | h⟩
      · obtain ⟨e⟩ := h; exact ⟨I, Or.inl ⟨e.trans subringXEquivR1⟩⟩
      · obtain ⟨e⟩ := h; exact ⟨I, Or.inr ⟨e.trans subringYEquivR2⟩⟩
    · rintro ⟨I, h | h⟩
      · obtain ⟨e⟩ := h; exact ⟨I, Or.inl ⟨e.trans subringXEquivR1.symm⟩⟩
      · obtain ⟨e⟩ := h; exact ⟨I, Or.inr ⟨e.trans subringYEquivR2.symm⟩⟩
  · rw [rightIdealCoveringNumber_eq_three_iff]
    constructor
    · rintro ⟨I, h | h⟩
      · obtain ⟨e⟩ := h; exact ⟨I, Or.inl ⟨e.trans subringXEquivR1⟩⟩
      · obtain ⟨e⟩ := h; exact ⟨I, Or.inr ⟨e.trans subringZEquivR3⟩⟩
    · rintro ⟨I, h | h⟩
      · obtain ⟨e⟩ := h; exact ⟨I, Or.inl ⟨e.trans subringXEquivR1.symm⟩⟩
      · obtain ⟨e⟩ := h; exact ⟨I, Or.inr ⟨e.trans subringZEquivR3.symm⟩⟩

/-- Strict-inequality witnesses for Question 2 across inequalities in the covering-number chain
$\sigma(R^+) \le \sigma(R) \le \eta_\ell(R), \eta_r(R) \le \eta(R)$. -/
theorem strict_inequalities_covering_chain :
    (AddSubgroup.coveringNumber (ZMod 3 × ZMod 3) <
      NonUnitalSubring.coveringNumber (ZMod 3 × ZMod 3)) ∧
    (AddSubgroup.coveringNumber (topRowMatrixSubring (GaloisField 2 2)) <
        NonUnitalSubring.leftIdealCoveringNumber (topRowMatrixSubring (GaloisField 2 2)) ∧
      NonUnitalSubring.leftIdealCoveringNumber (topRowMatrixSubring (GaloisField 2 2)) <
        NonUnitalSubring.rightIdealCoveringNumber (topRowMatrixSubring (GaloisField 2 2))) ∧
    (NonUnitalSubring.coveringNumber subringV < NonUnitalSubring.leftIdealCoveringNumber subringV ∧
      NonUnitalSubring.coveringNumber subringV <
        NonUnitalSubring.rightIdealCoveringNumber subringV) ∧
    (NonUnitalSubring.leftIdealCoveringNumber (RingR4 2) <
        TwoSidedIdeal.coveringNumber (RingR4 2) ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR4 2) <
        TwoSidedIdeal.coveringNumber (RingR4 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hz3 : AddSubgroup.coveringNumber (ZMod 3 × ZMod 3) <
      NonUnitalSubring.coveringNumber (ZMod 3 × ZMod 3) := by
    rw [AddSubgroup.coveringNumber_zmod_three_prod_zmod_three, coveringNumber_zmod3_prod_zmod3]
    decide
  have hf4_card : Nat.card (topRowMatrixSubring (GaloisField 2 2)) = 2 ^ 4 := by
    rw [Nat.card_congr (topRowCoordEquiv (GaloisField 2 2)).toEquiv, Nat.card_prod,
      GaloisField.card 2 2 (by decide)]
    norm_num
  have hchar : (2 : GaloisField 2 2) = 0 :=
    (CharP.cast_eq_zero_iff (GaloisField 2 2) 2 2).mpr dvd_rfl
  have hf4_ncyc : ¬ IsAddCyclic (topRowMatrixSubring (GaloisField 2 2)) := by
    intro hcyc
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := topRowMatrixSubring (GaloisField 2 2))
    have h2g : 2 • g = 0 := by
      apply (topRowCoordEquiv (GaloisField 2 2)).injective
      rw [map_nsmul, map_zero, two_nsmul]
      ext <;> simp [← two_mul, hchar]
    have heq_card :
        Nat.card (AddSubgroup.zmultiples g) = Nat.card (topRowMatrixSubring (GaloisField 2 2)) := by
      let eqv : AddSubgroup.zmultiples g ≃ topRowMatrixSubring (GaloisField 2 2) :=
        Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, hg x⟩, rfl⟩⟩
      exact Nat.card_congr eqv
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h2g
    rw [← Nat.card_zmultiples g, heq_card, hf4_card] at hd
    norm_num at hd
  have hf4_add : AddSubgroup.coveringNumber (topRowMatrixSubring (GaloisField 2 2)) = 3 := by
    have hcov := addSubgroup_isCoverable_iff_of_card_eq_prime_pow Nat.prime_two hf4_card
    exact hcov.2.2 (hcov.2.1.mpr ⟨by decide, hf4_ncyc⟩)
  obtain ⟨⟨hf4_left, hf4_right, _⟩, _⟩ := werner_galoisField_matrix_rings 2 2 (by decide)
  have hf4_chain :
      AddSubgroup.coveringNumber (topRowMatrixSubring (GaloisField 2 2)) <
        NonUnitalSubring.leftIdealCoveringNumber (topRowMatrixSubring (GaloisField 2 2)) ∧
      NonUnitalSubring.leftIdealCoveringNumber (topRowMatrixSubring (GaloisField 2 2)) <
        NonUnitalSubring.rightIdealCoveringNumber (topRowMatrixSubring (GaloisField 2 2)) := by
    rw [hf4_add, hf4_left, hf4_right]
    norm_num
    decide
  have hv_chain :
      NonUnitalSubring.coveringNumber subringV < NonUnitalSubring.leftIdealCoveringNumber subringV ∧
      NonUnitalSubring.coveringNumber subringV <
        NonUnitalSubring.rightIdealCoveringNumber subringV := by
    rw [coveringNumber_subringV, leftIdealCoveringNumber_subringV,
      rightIdealCoveringNumber_subringV]
    exact ⟨by decide, by decide⟩
  obtain ⟨_, _, hr4_left, hr4_right, hr4_two⟩ := idealCoveringNumbers_ringR4 Nat.prime_two
  have hr4_chain :
      NonUnitalSubring.leftIdealCoveringNumber (RingR4 2) <
        TwoSidedIdeal.coveringNumber (RingR4 2) ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR4 2) <
        TwoSidedIdeal.coveringNumber (RingR4 2) := by
    rw [hr4_left, hr4_right, hr4_two]
    exact ⟨by decide, by decide⟩
  exact ⟨hz3, hf4_chain, hv_chain, hr4_chain⟩

end Papers.arxiv_2508_05455
