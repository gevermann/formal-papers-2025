module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aguinaldo Fraddosio, Celeste Lasorella,
   Mario Daniele Piccioni, Elio Sacco, "Limit Analysis Approach for Optimal Reinforcement Design
   of Masonry Structures: the Weak Reinforcement Concept", arXiv:2509.02559,
   https://arxiv.org/abs/2509.02559v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Mixed Free-Plus-Nonnegative Linear Programming Duality and Farkas Unboundedness

Strong linear programming duality, attainment, complementary slackness, and Farkas unboundedness
for mixed free-plus-nonnegative linear programs over arbitrary linearly ordered fields `K` (with
definitions and weak duality over ordered commutative semirings `R`):

* **Primal (free `u : α → R`, nonnegative `b : β → R`)**:
  `IsMixPrimalFeasible A1 A2 r u b` (`A1 *ᵥ u + A2 *ᵥ b = r ∧ ∀ j, 0 ≤ b j`) and
  `IsMixPrimalOptimal A1 A2 r c1 c2 u b`.
* **Dual (free `y : γ → R`)**:
  `IsMixDualFeasible A1 A2 c1 c2 y` (`A1ᵀ *ᵥ y = c1 ∧ ∀ j, (A2ᵀ *ᵥ y) j ≤ c2 j`) and
  `IsMixDualOptimal A1 A2 r c1 c2 y`.
* **Weak duality and complementary slackness**: `mix_primalObj_sub_dualObj_eq`,
  `mix_weak_duality`, `mix_complementary_slackness_iff`,
  `isMixPrimalOptimal_of_complementary_slackness`, `isMixDualOptimal_of_complementary_slackness`.
* **Strong duality, attainment, and Farkas unboundedness**: splitting `u = uPos - uNeg` (`uPos,
  uNeg ≥ 0`) and reducing via `PaperLib.Optimization.LinearProgramming.StrongDuality`,
  `Matrix.farkas_affine`, and `Matrix.exists_mulVec_le_iff_not_exists_dual`.

## Main declarations

* `Papers.arxiv_2509_02559.IsMixPrimalFeasible`,
  `Papers.arxiv_2509_02559.IsMixPrimalOptimal`,
  `Papers.arxiv_2509_02559.IsMixDualFeasible`,
  `Papers.arxiv_2509_02559.IsMixDualOptimal`,
  `Papers.arxiv_2509_02559.mix_primalObj_sub_dualObj_eq`,
  `Papers.arxiv_2509_02559.mix_weak_duality`,
  `Papers.arxiv_2509_02559.mix_complementary_slackness_iff`,
  `Papers.arxiv_2509_02559.isMixPrimalOptimal_of_complementary_slackness`,
  `Papers.arxiv_2509_02559.isMixDualOptimal_of_complementary_slackness`,
  `Papers.arxiv_2509_02559.exists_isMixPrimalOptimal_and_isMixDualOptimal_of_feasible`,
  `Papers.arxiv_2509_02559.exists_isMixPrimalOptimal_and_isMixDualOptimal_of_bddBelow`,
  `Papers.arxiv_2509_02559.exists_isMixPrimalOptimal_and_isMixDualOptimal_of_dual_bddAbove`,
  `Papers.arxiv_2509_02559.exists_recession_neg_of_mixDual_infeasible`,
  `Papers.arxiv_2509_02559.not_bddBelow_mixPrimal_of_dual_infeasible`,
  `Papers.arxiv_2509_02559.exists_isMixDualFeasible_of_isMixPrimalOptimal`,
  `Papers.arxiv_2509_02559.exists_isMixDualOptimal_of_isMixPrimalOptimal`,
  `Papers.arxiv_2509_02559.exists_isMixPrimalFeasible_of_isMixDualOptimal`,
  `Papers.arxiv_2509_02559.exists_isMixPrimalOptimal_of_isMixDualOptimal`,
  `Papers.arxiv_2509_02559.isMixPrimalOptimal_iff_exists_isMixDualFeasible_eq`,
  `Papers.arxiv_2509_02559.isMixDualOptimal_iff_exists_isMixPrimalFeasible_eq`,
  `Papers.arxiv_2509_02559.IsMixPrimalOptimal.obj_eq_sInf`,
  `Papers.arxiv_2509_02559.IsMixDualOptimal.dotProduct_eq_sSup`,
  `Papers.arxiv_2509_02559.sInf_mixPrimalObj_eq_sSup_mixDualObj_of_feasible`.

## Source correspondence

Supports the polyhedral linear programs in `paper_05.tex`
(`arXiv:2509.02559`): static limit analysis, iterative
kinematic limit analysis, and total potential energy.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_02559

open LinearProgramming
open scoped Matrix

/-! ### Mixed free-plus-nonnegative LP definitions -/

section MixPrimalDefs
variable {α β γ R : Type*} [Fintype α] [Fintype β] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for a mixed LP: `A1 *ᵥ u + A2 *ᵥ b = r` and `0 ≤ b j` for all `j`. -/
def IsMixPrimalFeasible (A1 : Matrix γ α R) (A2 : Matrix γ β R) (r : γ → R)
    (u : α → R) (b : β → R) : Prop :=
  A1 *ᵥ u + A2 *ᵥ b = r ∧ ∀ j, 0 ≤ b j

lemma isMixPrimalFeasible_def (A1 : Matrix γ α R) (A2 : Matrix γ β R) (r : γ → R)
    (u : α → R) (b : β → R) :
    IsMixPrimalFeasible A1 A2 r u b = (A1 *ᵥ u + A2 *ᵥ b = r ∧ ∀ j, 0 ≤ b j) := by rfl

variable {A1 : Matrix γ α R} {A2 : Matrix γ β R} {r : γ → R} {c1 u u' : α → R} {c2 b b' : β → R}

@[simp, grind =] lemma isMixPrimalFeasible_iff :
    IsMixPrimalFeasible A1 A2 r u b ↔ A1 *ᵥ u + A2 *ᵥ b = r ∧ ∀ j, 0 ≤ b j := .rfl
/-- A mixed primal feasible pair `(u, b)` satisfies `A1 *ᵥ u + A2 *ᵥ b = r`. -/
theorem IsMixPrimalFeasible.mulVec_eq (h : IsMixPrimalFeasible A1 A2 r u b) :
    A1 *ᵥ u + A2 *ᵥ b = r := h.1
/-- Every coordinate of the nonnegative component `b` of a mixed primal feasible pair is `≥ 0`. -/
theorem IsMixPrimalFeasible.nonneg (h : IsMixPrimalFeasible A1 A2 r u b) (j : β) : 0 ≤ b j := h.2 j

/-- Primal optimality for a mixed LP: `(u, b)` is primal feasible and minimizes
`c1 ⬝ᵥ u + c2 ⬝ᵥ b` over all mixed primal feasible pairs. -/
def IsMixPrimalOptimal (A1 : Matrix γ α R) (A2 : Matrix γ β R) (r : γ → R)
    (c1 : α → R) (c2 : β → R) (u : α → R) (b : β → R) : Prop :=
  IsMixPrimalFeasible A1 A2 r u b ∧
    ∀ u' b', IsMixPrimalFeasible A1 A2 r u' b' → c1 ⬝ᵥ u + c2 ⬝ᵥ b ≤ c1 ⬝ᵥ u' + c2 ⬝ᵥ b'

lemma isMixPrimalOptimal_def (A1 : Matrix γ α R) (A2 : Matrix γ β R) (r : γ → R)
    (c1 : α → R) (c2 : β → R) (u : α → R) (b : β → R) :
    IsMixPrimalOptimal A1 A2 r c1 c2 u b = (IsMixPrimalFeasible A1 A2 r u b ∧
      ∀ u' b', IsMixPrimalFeasible A1 A2 r u' b' →
        c1 ⬝ᵥ u + c2 ⬝ᵥ b ≤ c1 ⬝ᵥ u' + c2 ⬝ᵥ b') := by rfl
@[simp, grind =] lemma isMixPrimalOptimal_iff :
    IsMixPrimalOptimal A1 A2 r c1 c2 u b ↔ IsMixPrimalFeasible A1 A2 r u b ∧
      ∀ u' b', IsMixPrimalFeasible A1 A2 r u' b' →
        c1 ⬝ᵥ u + c2 ⬝ᵥ b ≤ c1 ⬝ᵥ u' + c2 ⬝ᵥ b' := .rfl
/-- A mixed primal optimal pair `(u, b)` is mixed primal feasible. -/
theorem IsMixPrimalOptimal.isMixPrimalFeasible (h : IsMixPrimalOptimal A1 A2 r c1 c2 u b) :
    IsMixPrimalFeasible A1 A2 r u b := h.1
/-- A mixed primal optimal pair minimizes `c1 ⬝ᵥ u + c2 ⬝ᵥ b` over all feasible pairs. -/
theorem IsMixPrimalOptimal.le (h : IsMixPrimalOptimal A1 A2 r c1 c2 u b)
    (h' : IsMixPrimalFeasible A1 A2 r u' b') :
    c1 ⬝ᵥ u + c2 ⬝ᵥ b ≤ c1 ⬝ᵥ u' + c2 ⬝ᵥ b' := h.2 u' b' h'

end MixPrimalDefs

section MixDualDefs
variable {α β γ R : Type*} [Fintype γ] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for a mixed LP: `A1ᵀ *ᵥ y = c1` and `(A2ᵀ *ᵥ y) j ≤ c2 j` for all `j`. -/
def IsMixDualFeasible (A1 : Matrix γ α R) (A2 : Matrix γ β R) (c1 : α → R) (c2 : β → R)
    (y : γ → R) : Prop :=
  A1ᵀ *ᵥ y = c1 ∧ ∀ j, (A2ᵀ *ᵥ y) j ≤ c2 j

lemma isMixDualFeasible_def (A1 : Matrix γ α R) (A2 : Matrix γ β R) (c1 : α → R) (c2 : β → R)
    (y : γ → R) :
    IsMixDualFeasible A1 A2 c1 c2 y = (A1ᵀ *ᵥ y = c1 ∧ ∀ j, (A2ᵀ *ᵥ y) j ≤ c2 j) := by rfl

variable {A1 : Matrix γ α R} {A2 : Matrix γ β R} {r y y' : γ → R} {c1 : α → R} {c2 : β → R}

@[simp, grind =] lemma isMixDualFeasible_iff :
    IsMixDualFeasible A1 A2 c1 c2 y ↔ A1ᵀ *ᵥ y = c1 ∧ ∀ j, (A2ᵀ *ᵥ y) j ≤ c2 j := .rfl
/-- A mixed dual feasible vector satisfies the equality constraints `A1ᵀ *ᵥ y = c1`. -/
theorem IsMixDualFeasible.eq (h : IsMixDualFeasible A1 A2 c1 c2 y) : A1ᵀ *ᵥ y = c1 := h.1
/-- Coordinatewise inequality `(A2ᵀ *ᵥ y) j ≤ c2 j` for a mixed dual feasible vector. -/
theorem IsMixDualFeasible.le (h : IsMixDualFeasible A1 A2 c1 c2 y) (j : β) :
    (A2ᵀ *ᵥ y) j ≤ c2 j := h.2 j

/-- Dual optimality for a mixed LP: `y` is dual feasible and maximizes `r ⬝ᵥ y`. -/
def IsMixDualOptimal (A1 : Matrix γ α R) (A2 : Matrix γ β R) (r : γ → R)
    (c1 : α → R) (c2 : β → R) (y : γ → R) : Prop :=
  IsMixDualFeasible A1 A2 c1 c2 y ∧ ∀ y', IsMixDualFeasible A1 A2 c1 c2 y' → r ⬝ᵥ y' ≤ r ⬝ᵥ y

lemma isMixDualOptimal_def (A1 : Matrix γ α R) (A2 : Matrix γ β R) (r : γ → R)
    (c1 : α → R) (c2 : β → R) (y : γ → R) :
    IsMixDualOptimal A1 A2 r c1 c2 y = (IsMixDualFeasible A1 A2 c1 c2 y ∧
      ∀ y', IsMixDualFeasible A1 A2 c1 c2 y' → r ⬝ᵥ y' ≤ r ⬝ᵥ y) := by rfl
@[simp, grind =] lemma isMixDualOptimal_iff :
    IsMixDualOptimal A1 A2 r c1 c2 y ↔ IsMixDualFeasible A1 A2 c1 c2 y ∧
      ∀ y', IsMixDualFeasible A1 A2 c1 c2 y' → r ⬝ᵥ y' ≤ r ⬝ᵥ y := .rfl
/-- A mixed dual optimal vector is mixed dual feasible. -/
theorem IsMixDualOptimal.isMixDualFeasible (h : IsMixDualOptimal A1 A2 r c1 c2 y) :
    IsMixDualFeasible A1 A2 c1 c2 y := h.1
/-- A mixed dual optimal vector maximizes `r ⬝ᵥ y` over all mixed dual feasible vectors. -/
theorem IsMixDualOptimal.dotProduct_le (h : IsMixDualOptimal A1 A2 r c1 c2 y)
    (h' : IsMixDualFeasible A1 A2 c1 c2 y') : r ⬝ᵥ y' ≤ r ⬝ᵥ y := h.2 y' h'

end MixDualDefs

/-! ### Weak duality, exact gap identity, and complementary slackness -/

section MixWeakDuality
variable {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

private lemma mulVec_dotProduct_eq_transpose {p q S : Type*} [Fintype p] [Fintype q]
    [CommSemiring S] (M : Matrix p q S) (v : q → S) (y : p → S) :
    (M *ᵥ v) ⬝ᵥ y = (Mᵀ *ᵥ y) ⬝ᵥ v := by
  rw [dotProduct_comm (M *ᵥ v) y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- **Mixed-form weak LP duality** over an ordered commutative semiring: for any mixed primal
feasible `(u, b)` and dual feasible `y`, `r ⬝ᵥ y ≤ c1 ⬝ᵥ u + c2 ⬝ᵥ b`. -/
theorem mix_weak_duality
    {A1 : Matrix γ α R} {A2 : Matrix γ β R} {r : γ → R} {c1 : α → R} {c2 : β → R}
    {u : α → R} {b : β → R} {y : γ → R}
    (hx : IsMixPrimalFeasible A1 A2 r u b) (hy : IsMixDualFeasible A1 A2 c1 c2 y) :
    r ⬝ᵥ y ≤ c1 ⬝ᵥ u + c2 ⬝ᵥ b := by
  rw [← hx.mulVec_eq, add_dotProduct, mulVec_dotProduct_eq_transpose A1,
    mulVec_dotProduct_eq_transpose A2, hy.eq]
  exact add_le_add_right
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy.le j) (hx.nonneg j)) _

end MixWeakDuality

section MixComplementarySlackness
variable {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [CommRing R] [PartialOrder R]
  {A1 : Matrix γ α R} {A2 : Matrix γ β R} {r : γ → R} {c1 : α → R} {c2 : β → R}
  {u : α → R} {b : β → R} {y : γ → R}

/-- Exact mixed-form LP duality gap identity: for any mixed primal feasible `(u, b)` and `y`,
`(c1 ⬝ᵥ u + c2 ⬝ᵥ b) - r ⬝ᵥ y = (c1 - A1ᵀ *ᵥ y) ⬝ᵥ u + (c2 - A2ᵀ *ᵥ y) ⬝ᵥ b`. -/
theorem mix_primalObj_sub_dualObj_eq (hx : IsMixPrimalFeasible A1 A2 r u b) (y : γ → R) :
    (c1 ⬝ᵥ u + c2 ⬝ᵥ b) - r ⬝ᵥ y = (c1 - A1ᵀ *ᵥ y) ⬝ᵥ u + (c2 - A2ᵀ *ᵥ y) ⬝ᵥ b := by
  rw [← hx.mulVec_eq, add_dotProduct, mulVec_dotProduct_eq_transpose A1,
    mulVec_dotProduct_eq_transpose A2, sub_dotProduct, sub_dotProduct]
  abel

variable [IsOrderedRing R]

/-- **Mixed-form complementary slackness characterization**: for mixed primal feasible `(u, b)` and
dual feasible `y`, `c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y` iff `(c2 j - (A2ᵀ *ᵥ y) j) * b j = 0` for all
`j`. -/
theorem mix_complementary_slackness_iff
    (hx : IsMixPrimalFeasible A1 A2 r u b) (hy : IsMixDualFeasible A1 A2 c1 c2 y) :
    c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y ↔ ∀ j, (c2 j - (A2ᵀ *ᵥ y) j) * b j = 0 := by
  rw [← sub_eq_zero, mix_primalObj_sub_dualObj_eq hx y, hy.eq, sub_self, zero_dotProduct,
    zero_add]
  simp only [dotProduct, Pi.sub_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (sub_nonneg.mpr (hy.le j)) (hx.nonneg j)]
  simp

/-- Complementary slackness certifies mixed-form primal optimality. -/
theorem isMixPrimalOptimal_of_complementary_slackness
    (hx : IsMixPrimalFeasible A1 A2 r u b) (hy : IsMixDualFeasible A1 A2 c1 c2 y)
    (hcs : ∀ j, (c2 j - (A2ᵀ *ᵥ y) j) * b j = 0) :
    IsMixPrimalOptimal A1 A2 r c1 c2 u b :=
  ⟨hx, fun _ _ hx' ↦
    ((mix_complementary_slackness_iff hx hy).mpr hcs).trans_le (mix_weak_duality hx' hy)⟩

/-- Complementary slackness certifies mixed-form dual optimality. -/
theorem isMixDualOptimal_of_complementary_slackness
    (hx : IsMixPrimalFeasible A1 A2 r u b) (hy : IsMixDualFeasible A1 A2 c1 c2 y)
    (hcs : ∀ j, (c2 j - (A2ᵀ *ᵥ y) j) * b j = 0) :
    IsMixDualOptimal A1 A2 r c1 c2 y :=
  ⟨hy, fun _ hy' ↦
    (mix_weak_duality hx hy').trans_eq ((mix_complementary_slackness_iff hx hy).mpr hcs)⟩

end MixComplementarySlackness

/-! ### Strong duality, attainment, and Farkas unboundedness via `u = uPos - uNeg` -/

section MixStrongDuality

private def mixStdMat {α β γ R : Type*} [Neg R] (A1 : Matrix γ α R) (A2 : Matrix γ β R) :
    Matrix γ (α ⊕ α ⊕ β) R :=
  Matrix.of fun i k ↦ match k with
    | .inl j => A1 i j | .inr (.inl j) => -A1 i j | .inr (.inr j) => A2 i j
private def mixStdCost {α β R : Type*} [Neg R] (c1 : α → R) (c2 : β → R) : α ⊕ α ⊕ β → R :=
  Sum.elim c1 (Sum.elim (-c1) c2)
private def mixFreePart {α β R : Type*} [Sub R] (z : α ⊕ α ⊕ β → R) : α → R :=
  fun j ↦ z (.inl j) - z (.inr (.inl j))
private def mixNonnegPart {α β R : Type*} (z : α ⊕ α ⊕ β → R) : β → R :=
  fun j ↦ z (.inr (.inr j))
private def splitMixPrimal {α β K : Type*} [LinearOrder K] [Neg K] [Zero K]
    (u : α → K) (b : β → K) : α ⊕ α ⊕ β → K :=
  Sum.elim (fun j ↦ max (u j) 0) (Sum.elim (fun j ↦ max (-u j) 0) b)

private lemma mixStdMat_mulVec {α β γ R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (A1 : Matrix γ α R) (A2 : Matrix γ β R) (z : α ⊕ α ⊕ β → R) :
    mixStdMat A1 A2 *ᵥ z = A1 *ᵥ mixFreePart z + A2 *ᵥ mixNonnegPart z := by
  ext i
  simp only [mixStdMat, mixFreePart, mixNonnegPart, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.of_apply, Pi.add_apply, neg_mul, mul_sub,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  abel

private lemma mixStdCost_dotProduct {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (c1 : α → R) (c2 : β → R) (z : α ⊕ α ⊕ β → R) :
    mixStdCost c1 c2 ⬝ᵥ z = c1 ⬝ᵥ mixFreePart z + c2 ⬝ᵥ mixNonnegPart z := by
  simp only [mixStdCost, mixFreePart, mixNonnegPart, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, mul_sub, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  abel

private lemma splitMixPrimal_nonneg {α β K : Type*} [Field K] [LinearOrder K]
    {u : α → K} {b : β → K} (hb : ∀ j, 0 ≤ b j) : ∀ k, 0 ≤ splitMixPrimal u b k := by
  rintro (j | j | j) <;> [exact le_max_right _ _; exact le_max_right _ _; exact hb j]

private lemma mixFreePart_splitMixPrimal {α β K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (u : α → K) (b : β → K) :
    mixFreePart (splitMixPrimal u b) = u := by
  ext j; simp only [mixFreePart, splitMixPrimal, Sum.elim_inl, Sum.elim_inr]
  rcases le_total 0 (u j) with hj | hj
  · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
  · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]

private lemma mixNonnegPart_splitMixPrimal {α β K : Type*} [LinearOrder K] [Neg K] [Zero K]
    (u : α → K) (b : β → K) : mixNonnegPart (splitMixPrimal u b) = b := rfl

private lemma isDualFeasible_mixStd_iff {α β γ K : Type*} [Fintype γ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A1 : Matrix γ α K} {A2 : Matrix γ β K} {c1 : α → K} {c2 : β → K} {y : γ → K} :
    IsDualFeasible (mixStdMat A1 A2) (mixStdCost c1 c2) y ↔ IsMixDualFeasible A1 A2 c1 c2 y := by
  rw [isDualFeasible_iff, isMixDualFeasible_iff, Sum.forall, Sum.forall]
  have h1 : ∀ j : α, ((mixStdMat A1 A2)ᵀ *ᵥ y) (.inl j) = (A1ᵀ *ᵥ y) j := fun j ↦ by
    simp [mixStdMat, Matrix.mulVec, dotProduct]
  have h2 : ∀ j : α, ((mixStdMat A1 A2)ᵀ *ᵥ y) (.inr (.inl j)) = -(A1ᵀ *ᵥ y) j := fun j ↦ by
    simp [mixStdMat, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have h3 : ∀ j : β, ((mixStdMat A1 A2)ᵀ *ᵥ y) (.inr (.inr j)) = (A2ᵀ *ᵥ y) j := fun j ↦ by
    simp [mixStdMat, Matrix.mulVec, dotProduct]
  simp only [h1, h2, h3, mixStdCost, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_le_neg_iff]
  exact ⟨fun ⟨hle, hge, h2le⟩ ↦ ⟨funext fun j ↦ le_antisymm (hle j) (hge j), h2le⟩,
    fun ⟨heq, h2le⟩ ↦ ⟨fun j ↦ (congrFun heq j).le, fun j ↦ (congrFun heq j).ge, h2le⟩⟩

private lemma isDualOptimal_mixStd_iff {α β γ K : Type*} [Fintype γ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A1 : Matrix γ α K} {A2 : Matrix γ β K} {r : γ → K} {c1 : α → K} {c2 : β → K}
    {y : γ → K} :
    IsDualOptimal (mixStdMat A1 A2) r (mixStdCost c1 c2) y ↔
      IsMixDualOptimal A1 A2 r c1 c2 y := by
  simp only [isDualOptimal_iff, isMixDualOptimal_iff, isDualFeasible_mixStd_iff]

section Transfer
variable {α β γ K : Type*} [Fintype α] [Fintype β] [Field K] [LinearOrder K]
private lemma isMixPrimalFeasible_of_mixStd {A1 : Matrix γ α K} {A2 : Matrix γ β K}
    {r : γ → K} {z : α ⊕ α ⊕ β → K} (hz : IsPrimalFeasible (mixStdMat A1 A2) r z) :
    IsMixPrimalFeasible A1 A2 r (mixFreePart z) (mixNonnegPart z) :=
  ⟨by rw [← mixStdMat_mulVec, hz.mulVec_eq], fun j ↦ hz.nonneg (.inr (.inr j))⟩
variable [IsStrictOrderedRing K]
private lemma isPrimalFeasible_splitMixPrimal {A1 : Matrix γ α K} {A2 : Matrix γ β K}
    {r : γ → K} {u : α → K} {b : β → K} (h : IsMixPrimalFeasible A1 A2 r u b) :
    IsPrimalFeasible (mixStdMat A1 A2) r (splitMixPrimal u b) :=
  ⟨by rw [mixStdMat_mulVec, mixFreePart_splitMixPrimal, mixNonnegPart_splitMixPrimal,
      h.mulVec_eq],
    splitMixPrimal_nonneg h.nonneg⟩
private lemma isMixPrimalOptimal_of_mixStd {A1 : Matrix γ α K} {A2 : Matrix γ β K}
    {r : γ → K} {c1 : α → K} {c2 : β → K} {z : α ⊕ α ⊕ β → K}
    (hz : IsPrimalOptimal (mixStdMat A1 A2) r (mixStdCost c1 c2) z) :
    IsMixPrimalOptimal A1 A2 r c1 c2 (mixFreePart z) (mixNonnegPart z) :=
  ⟨isMixPrimalFeasible_of_mixStd hz.isPrimalFeasible, fun u' b' h' ↦ by
    have hle := hz.le_dotProduct (isPrimalFeasible_splitMixPrimal h')
    rwa [mixStdCost_dotProduct, mixStdCost_dotProduct, mixFreePart_splitMixPrimal,
      mixNonnegPart_splitMixPrimal] at hle⟩
end Transfer

variable {α β γ K : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Mixed-form strong LP duality from joint feasibility**: over any linearly ordered field `K`,
if a mixed LP is both primal and dual feasible, then there exist primal optimal `(u, b)` and dual
optimal `y` attaining `c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y`. -/
theorem exists_isMixPrimalOptimal_and_isMixDualOptimal_of_feasible
    {A1 : Matrix γ α K} {A2 : Matrix γ β K} {r : γ → K} {c1 : α → K} {c2 : β → K}
    (hP : ∃ u b, IsMixPrimalFeasible A1 A2 r u b)
    (hD : ∃ y, IsMixDualFeasible A1 A2 c1 c2 y) :
    ∃ u b y, IsMixPrimalOptimal A1 A2 r c1 c2 u b ∧ IsMixDualOptimal A1 A2 r c1 c2 y ∧
      c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y := by
  obtain ⟨u₀, b₀, hP₀⟩ := hP; obtain ⟨y₀, hD₀⟩ := hD
  obtain ⟨z, y, hz, hy, hEq⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    ⟨splitMixPrimal u₀ b₀, isPrimalFeasible_splitMixPrimal hP₀⟩
    ⟨y₀, isDualFeasible_mixStd_iff.mpr hD₀⟩
  rw [mixStdCost_dotProduct] at hEq
  exact ⟨mixFreePart z, mixNonnegPart z, y,
    isMixPrimalOptimal_of_mixStd hz, isDualOptimal_mixStd_iff.mp hy, hEq⟩

/-- **Mixed-form strong LP duality from primal feasibility and boundedness below**: over any
linearly ordered field `K`, if a mixed LP is primal feasible and bounded below, then both primal
and dual attain optimality with `c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y`. -/
theorem exists_isMixPrimalOptimal_and_isMixDualOptimal_of_bddBelow
    {A1 : Matrix γ α K} {A2 : Matrix γ β K} {r : γ → K} {c1 : α → K} {c2 : β → K}
    (hP : ∃ u b, IsMixPrimalFeasible A1 A2 r u b)
    (hbdd : ∃ δ, ∀ u b, IsMixPrimalFeasible A1 A2 r u b → δ ≤ c1 ⬝ᵥ u + c2 ⬝ᵥ b) :
    ∃ u b y, IsMixPrimalOptimal A1 A2 r c1 c2 u b ∧ IsMixDualOptimal A1 A2 r c1 c2 y ∧
      c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y := by
  obtain ⟨u₀, b₀, hP₀⟩ := hP; obtain ⟨δ, hδ⟩ := hbdd
  have hbdd' :
      BddBelow ((mixStdCost c1 c2 ⬝ᵥ ·) '' {z | IsPrimalFeasible (mixStdMat A1 A2) r z}) :=
    ⟨δ, by
      rintro _ ⟨z, hz, rfl⟩; change δ ≤ mixStdCost c1 c2 ⬝ᵥ z
      rw [mixStdCost_dotProduct]; exact hδ _ _ (isMixPrimalFeasible_of_mixStd hz)⟩
  obtain ⟨z, y, hz, hy, hEq⟩ := exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow
    ⟨splitMixPrimal u₀ b₀, isPrimalFeasible_splitMixPrimal hP₀⟩ hbdd'
  rw [mixStdCost_dotProduct] at hEq
  exact ⟨mixFreePart z, mixNonnegPart z, y,
    isMixPrimalOptimal_of_mixStd hz, isDualOptimal_mixStd_iff.mp hy, hEq⟩

/-- **Mixed-form strong LP duality from dual feasibility and boundedness above**: over any
linearly ordered field `K`, if a mixed LP is dual feasible and its dual objective is bounded above,
then both primal and dual attain optimality with `c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y`. -/
theorem exists_isMixPrimalOptimal_and_isMixDualOptimal_of_dual_bddAbove
    {A1 : Matrix γ α K} {A2 : Matrix γ β K} {r : γ → K} {c1 : α → K} {c2 : β → K}
    (hD : ∃ y, IsMixDualFeasible A1 A2 c1 c2 y)
    (hbdd : ∃ δ, ∀ y, IsMixDualFeasible A1 A2 c1 c2 y → r ⬝ᵥ y ≤ δ) :
    ∃ u b y, IsMixPrimalOptimal A1 A2 r c1 c2 u b ∧ IsMixDualOptimal A1 A2 r c1 c2 y ∧
      c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y := by
  obtain ⟨y₀, hy₀⟩ := hD; obtain ⟨δ, hδ⟩ := hbdd
  have hne : ∃ y : γ → K, (mixStdMat A1 A2)ᵀ *ᵥ y ≤ mixStdCost c1 c2 :=
    ⟨y₀, isDualFeasible_mixStd_iff.mpr hy₀⟩
  obtain ⟨z, hz0, hAz, -⟩ := ((mixStdMat A1 A2)ᵀ.farkas_affine hne r δ).mp
    fun y hy ↦ hδ y (isDualFeasible_mixStd_iff.mp hy)
  rw [Matrix.transpose_transpose] at hAz
  exact exists_isMixPrimalOptimal_and_isMixDualOptimal_of_feasible
    ⟨mixFreePart z, mixNonnegPart z, isMixPrimalFeasible_of_mixStd ⟨hAz, hz0⟩⟩ ⟨y₀, hy₀⟩

/-- **Farkas recession certificate for dual infeasibility**: over any linearly ordered field `K`,
if the mixed dual problem is infeasible, then there exists a recession pair `(u, b)` with
`A1 *ᵥ u + A2 *ᵥ b = 0`, `0 ≤ b j` for all `j`, and `c1 ⬝ᵥ u + c2 ⬝ᵥ b < 0`. -/
theorem exists_recession_neg_of_mixDual_infeasible
    {A1 : Matrix γ α K} {A2 : Matrix γ β K} {c1 : α → K} {c2 : β → K}
    (hinfeas : ¬ ∃ y, IsMixDualFeasible A1 A2 c1 c2 y) :
    ∃ u b, A1 *ᵥ u + A2 *ᵥ b = 0 ∧ (∀ j, 0 ≤ b j) ∧ c1 ⬝ᵥ u + c2 ⬝ᵥ b < 0 := by
  have hno : ¬ ∃ y : γ → K, (mixStdMat A1 A2)ᵀ *ᵥ y ≤ mixStdCost c1 c2 := fun ⟨y, hy⟩ ↦
    hinfeas ⟨y, isDualFeasible_mixStd_iff.mp hy⟩
  rw [(mixStdMat A1 A2)ᵀ.exists_mulVec_le_iff_not_exists_dual (mixStdCost c1 c2), not_not] at hno
  obtain ⟨z, hz0, hAz, hzd⟩ := hno
  rw [Matrix.transpose_transpose, mixStdMat_mulVec] at hAz
  rw [dotProduct_comm, mixStdCost_dotProduct] at hzd
  exact ⟨mixFreePart z, mixNonnegPart z, hAz, fun j ↦ hz0 (.inr (.inr j)), hzd⟩

/-- **Farkas unboundedness from dual infeasibility**: over any linearly ordered field `K`, if a
mixed LP is primal feasible and dual infeasible, then its primal objective is unbounded below. -/
theorem not_bddBelow_mixPrimal_of_dual_infeasible
    {A1 : Matrix γ α K} {A2 : Matrix γ β K} {r : γ → K} {c1 : α → K} {c2 : β → K}
    (hP : ∃ u₀ b₀, IsMixPrimalFeasible A1 A2 r u₀ b₀)
    (hinfeas : ¬ ∃ y, IsMixDualFeasible A1 A2 c1 c2 y) :
    ∀ M : K, ∃ u b, IsMixPrimalFeasible A1 A2 r u b ∧ c1 ⬝ᵥ u + c2 ⬝ᵥ b < M := by
  obtain ⟨u₀, b₀, hfeas⟩ := hP
  obtain ⟨d, v, hdv_eq, hv0, hdv_neg⟩ := exists_recession_neg_of_mixDual_infeasible hinfeas
  intro M
  let val₀ : K := c1 ⬝ᵥ u₀ + c2 ⬝ᵥ b₀; let step : K := -(c1 ⬝ᵥ d + c2 ⬝ᵥ v)
  have hstep : 0 < step := neg_pos.mpr hdv_neg
  let t : K := (max 0 (val₀ - M) + 1) / step
  have ht : 0 < t := div_pos (add_pos_of_nonneg_of_pos (le_max_left 0 _) zero_lt_one) hstep
  refine ⟨u₀ + t • d, b₀ + t • v, ⟨?_, fun j ↦ add_nonneg (hfeas.nonneg j)
    (mul_nonneg ht.le (hv0 j))⟩, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      add_add_add_comm, ← smul_add, hfeas.mulVec_eq, hdv_eq, smul_zero, add_zero]
  · rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hmul : t * step = max 0 (val₀ - M) + 1 := div_mul_cancel₀ _ hstep.ne'
    have hlin : (c1 ⬝ᵥ u₀ + t * (c1 ⬝ᵥ d)) + (c2 ⬝ᵥ b₀ + t * (c2 ⬝ᵥ v)) =
        val₀ - t * step := by dsimp [val₀, step]; ring
    rw [hlin, hmul]; linarith [le_max_right (0 : K) (val₀ - M)]

/-- Every mixed primal optimal pair `(u, b)` admits a dual feasible `y` with equal value. -/
theorem exists_isMixDualFeasible_of_isMixPrimalOptimal {A1 : Matrix γ α K} {A2 : Matrix γ β K}
    {r : γ → K} {c1 : α → K} {c2 : β → K} {u : α → K} {b : β → K}
    (hx : IsMixPrimalOptimal A1 A2 r c1 c2 u b) :
    ∃ y : γ → K, IsMixDualFeasible A1 A2 c1 c2 y ∧ r ⬝ᵥ y = c1 ⬝ᵥ u + c2 ⬝ᵥ b := by
  obtain ⟨u', b', y, hx', hy, hEq⟩ := exists_isMixPrimalOptimal_and_isMixDualOptimal_of_bddBelow
    ⟨u, b, hx.isMixPrimalFeasible⟩ ⟨c1 ⬝ᵥ u + c2 ⬝ᵥ b, fun _ _ h' ↦ hx.le h'⟩
  exact ⟨y, hy.isMixDualFeasible, hEq.symm.trans
    (le_antisymm (hx.le hx'.isMixPrimalFeasible) (hx'.le hx.isMixPrimalFeasible)).symm⟩

/-- Every mixed primal optimal pair `(u, b)` admits a dual optimal `y` with equal value. -/
theorem exists_isMixDualOptimal_of_isMixPrimalOptimal {A1 : Matrix γ α K} {A2 : Matrix γ β K}
    {r : γ → K} {c1 : α → K} {c2 : β → K} {u : α → K} {b : β → K}
    (hx : IsMixPrimalOptimal A1 A2 r c1 c2 u b) :
    ∃ y : γ → K, IsMixDualOptimal A1 A2 r c1 c2 y ∧ r ⬝ᵥ y = c1 ⬝ᵥ u + c2 ⬝ᵥ b := by
  obtain ⟨y, hy, hEq⟩ := exists_isMixDualFeasible_of_isMixPrimalOptimal hx
  exact ⟨y, ⟨hy, fun _ hy' ↦
    (mix_weak_duality hx.isMixPrimalFeasible hy').trans_eq hEq.symm⟩, hEq⟩

/-- Every mixed dual optimal `y` admits a primal feasible `(u, b)` with equal value. -/
theorem exists_isMixPrimalFeasible_of_isMixDualOptimal {A1 : Matrix γ α K} {A2 : Matrix γ β K}
    {r : γ → K} {c1 : α → K} {c2 : β → K} {y : γ → K}
    (hy : IsMixDualOptimal A1 A2 r c1 c2 y) :
    ∃ (u : α → K) (b : β → K),
      IsMixPrimalFeasible A1 A2 r u b ∧ c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y := by
  obtain ⟨u, b, y', hx, hy', hEq⟩ := exists_isMixPrimalOptimal_and_isMixDualOptimal_of_dual_bddAbove
    ⟨y, hy.isMixDualFeasible⟩ ⟨r ⬝ᵥ y, fun _ h' ↦ hy.dotProduct_le h'⟩
  exact ⟨u, b, hx.isMixPrimalFeasible, hEq.trans
    (le_antisymm (hy.dotProduct_le hy'.isMixDualFeasible) (hy'.dotProduct_le hy.isMixDualFeasible))⟩

/-- Every mixed dual optimal `y` admits a primal optimal `(u, b)` with equal value. -/
theorem exists_isMixPrimalOptimal_of_isMixDualOptimal {A1 : Matrix γ α K} {A2 : Matrix γ β K}
    {r : γ → K} {c1 : α → K} {c2 : β → K} {y : γ → K}
    (hy : IsMixDualOptimal A1 A2 r c1 c2 y) :
    ∃ (u : α → K) (b : β → K),
      IsMixPrimalOptimal A1 A2 r c1 c2 u b ∧ c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y := by
  obtain ⟨u, b, hx, hEq⟩ := exists_isMixPrimalFeasible_of_isMixDualOptimal hy
  exact ⟨u, b, ⟨hx, fun _ _ hx' ↦ hEq.trans_le (mix_weak_duality hx' hy.isMixDualFeasible)⟩, hEq⟩

/-- **Zero-gap optimality (mixed primal)**: `(u, b)` is primal optimal iff it is primal feasible
and matches some dual feasible objective value. -/
theorem isMixPrimalOptimal_iff_exists_isMixDualFeasible_eq {A1 : Matrix γ α K} {A2 : Matrix γ β K}
    {r : γ → K} {c1 : α → K} {c2 : β → K} {u : α → K} {b : β → K} :
    IsMixPrimalOptimal A1 A2 r c1 c2 u b ↔ IsMixPrimalFeasible A1 A2 r u b ∧
      ∃ y : γ → K, IsMixDualFeasible A1 A2 c1 c2 y ∧ c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, y, hy, hEq⟩ ↦
    ⟨hx, fun _ _ hx' ↦ hEq.trans_le (mix_weak_duality hx' hy)⟩⟩
  obtain ⟨y, hy, hEq⟩ := exists_isMixDualFeasible_of_isMixPrimalOptimal hx
  exact ⟨hx.isMixPrimalFeasible, y, hy, hEq.symm⟩

/-- **Zero-gap optimality (mixed dual)**: `y` is dual optimal iff it is dual feasible and matches
some primal feasible objective value. -/
theorem isMixDualOptimal_iff_exists_isMixPrimalFeasible_eq {A1 : Matrix γ α K} {A2 : Matrix γ β K}
    {r : γ → K} {c1 : α → K} {c2 : β → K} {y : γ → K} :
    IsMixDualOptimal A1 A2 r c1 c2 y ↔ IsMixDualFeasible A1 A2 c1 c2 y ∧
      ∃ (u : α → K) (b : β → K),
        IsMixPrimalFeasible A1 A2 r u b ∧ c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y := by
  refine ⟨fun hy ↦ ?_, fun ⟨hy, u, b, hx, hEq⟩ ↦
    ⟨hy, fun _ hy' ↦ (mix_weak_duality hx hy').trans_eq hEq⟩⟩
  obtain ⟨u, b, hx, hEq⟩ := exists_isMixPrimalFeasible_of_isMixDualOptimal hy
  exact ⟨hy.isMixDualFeasible, u, b, hx, hEq⟩

end MixStrongDuality

/-! ### Real `sInf` / `sSup` optimal-value equalities -/

section MixRealInfSup
variable {α β γ : Type*}

/-- Objective value of a mixed primal optimal pair over `ℝ` equals `sInf` of primal values. -/
theorem IsMixPrimalOptimal.obj_eq_sInf [Fintype α] [Fintype β]
    {A1 : Matrix γ α ℝ} {A2 : Matrix γ β ℝ} {r : γ → ℝ} {c1 : α → ℝ} {c2 : β → ℝ}
    {u : α → ℝ} {b : β → ℝ} (hx : IsMixPrimalOptimal A1 A2 r c1 c2 u b) :
    c1 ⬝ᵥ u + c2 ⬝ᵥ b =
      sInf {z : ℝ | ∃ u' b', IsMixPrimalFeasible A1 A2 r u' b' ∧ z = c1 ⬝ᵥ u' + c2 ⬝ᵥ b'} :=
  (show IsLeast
      {z : ℝ | ∃ u' b', IsMixPrimalFeasible A1 A2 r u' b' ∧ z = c1 ⬝ᵥ u' + c2 ⬝ᵥ b'}
      (c1 ⬝ᵥ u + c2 ⬝ᵥ b) from
    ⟨⟨u, b, hx.isMixPrimalFeasible, rfl⟩,
      by rintro _ ⟨u', b', hx', rfl⟩; exact hx.le hx'⟩).csInf_eq.symm

/-- Objective value of a mixed dual optimal vector over `ℝ` equals `sSup` of dual values. -/
theorem IsMixDualOptimal.dotProduct_eq_sSup [Fintype γ]
    {A1 : Matrix γ α ℝ} {A2 : Matrix γ β ℝ} {r : γ → ℝ} {c1 : α → ℝ} {c2 : β → ℝ}
    {y : γ → ℝ} (hy : IsMixDualOptimal A1 A2 r c1 c2 y) :
    r ⬝ᵥ y = sSup ((r ⬝ᵥ ·) '' {y' : γ → ℝ | IsMixDualFeasible A1 A2 c1 c2 y'}) :=
  (show IsGreatest ((r ⬝ᵥ ·) '' {y' : γ → ℝ | IsMixDualFeasible A1 A2 c1 c2 y'}) (r ⬝ᵥ y) from
    ⟨⟨y, hy.isMixDualFeasible, rfl⟩,
      by rintro _ ⟨y', hy', rfl⟩; exact hy.dotProduct_le hy'⟩).csSup_eq.symm

/-- For a mixed LP over `ℝ` that is primal and dual feasible, primal `sInf` equals dual `sSup`. -/
theorem sInf_mixPrimalObj_eq_sSup_mixDualObj_of_feasible [Fintype α] [Fintype β] [Fintype γ]
    {A1 : Matrix γ α ℝ} {A2 : Matrix γ β ℝ} {r : γ → ℝ} {c1 : α → ℝ} {c2 : β → ℝ}
    (hP : ∃ u b, IsMixPrimalFeasible A1 A2 r u b)
    (hD : ∃ y, IsMixDualFeasible A1 A2 c1 c2 y) :
    sInf {z : ℝ | ∃ u b, IsMixPrimalFeasible A1 A2 r u b ∧ z = c1 ⬝ᵥ u + c2 ⬝ᵥ b} =
      sSup ((r ⬝ᵥ ·) '' {y : γ → ℝ | IsMixDualFeasible A1 A2 c1 c2 y}) := by
  obtain ⟨u, b, y, hx, hy, hEq⟩ := exists_isMixPrimalOptimal_and_isMixDualOptimal_of_feasible hP hD
  rw [← hx.obj_eq_sInf, ← hy.dotProduct_eq_sSup, hEq]

end MixRealInfSup

/-! ### Nontrivial `Fin 2` non-vacuity and unboundedness witnesses -/

section Witnesses

/-- Coupled `2 × 2` mixed LP witness attaining primal optimality (`u 1 = -1 < 0`, `b 0 = 1 > 0`),
dual optimality, and zero duality gap. -/
theorem exists_mixStrongDuality_witness_fin2 :
    ∃ (A1 A2 : Matrix (Fin 2) (Fin 2) ℝ) (r c1 c2 u b y : Fin 2 → ℝ),
      u 1 < 0 ∧ 0 < b 0 ∧
        IsMixPrimalOptimal A1 A2 r c1 c2 u b ∧ IsMixDualOptimal A1 A2 r c1 c2 y ∧
        c1 ⬝ᵥ u + c2 ⬝ᵥ b = r ⬝ᵥ y := by
  let A1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
  let A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 0
  let c1 : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  let c2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 6
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -1
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  have hP : IsMixPrimalFeasible A1 A2 r u b := by
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        norm_num [A1, A2, r, u, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [b]
  have hD : IsMixDualFeasible A1 A2 c1 c2 y := by
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [A1, c1, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [A2, c2, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcs : ∀ j : Fin 2, (c2 j - (A2ᵀ *ᵥ y) j) * b j = 0 := fun j ↦ by
    fin_cases j <;> norm_num [A2, c2, b, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨A1, A2, r, c1, c2, u, b, y, by norm_num [u], by norm_num [b],
    isMixPrimalOptimal_of_complementary_slackness hP hD hcs,
    isMixDualOptimal_of_complementary_slackness hP hD hcs,
    (mix_complementary_slackness_iff hP hD).mpr hcs⟩

/-- Negative `Fin 2` witnesses separating all four mixed LP predicates. -/
theorem exists_not_mixLP_predicates_fin2 :
    (∃ u b : Fin 2 → ℝ, ¬ IsMixPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) u b) ∧
    (∃ y : Fin 2 → ℝ, ¬ IsMixDualFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) y) ∧
    (∃ u b : Fin 2 → ℝ, ¬ IsMixPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) u b) ∧
    (∃ y : Fin 2 → ℝ, ¬ IsMixDualOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) y) := by
  refine ⟨⟨0, fun _ ↦ -1, fun h ↦ by have h0 := h.nonneg 0; norm_num at h0⟩,
    ⟨0, fun h ↦ by have h0 := congrFun h.eq 0; simp at h0⟩,
    ⟨fun _ ↦ 1, 0, fun h ↦ ?_⟩,
    ⟨0, fun h ↦ by have h0 := congrFun h.isMixDualFeasible.eq 0; simp at h0⟩⟩
  have hfeas : IsMixPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) 0 (fun _ ↦ 1) := ⟨by simp, fun _ ↦ zero_le_one⟩
  have hle := h.le hfeas
  simp [dotProduct] at hle

/-- Dual-infeasible `Fin 2` witness certifying unboundedness below of the mixed primal LP. -/
theorem exists_not_bddBelow_mixPrimal_fin2 :
    ∃ (A1 A2 : Matrix (Fin 2) (Fin 2) ℝ) (r c1 c2 : Fin 2 → ℝ),
      (∃ u₀ b₀, IsMixPrimalFeasible A1 A2 r u₀ b₀) ∧
      (¬ ∃ y, IsMixDualFeasible A1 A2 c1 c2 y) ∧
      (∀ M : ℝ, ∃ u b, IsMixPrimalFeasible A1 A2 r u b ∧ c1 ⬝ᵥ u + c2 ⬝ᵥ b < M) := by
  let A1 : Matrix (Fin 2) (Fin 2) ℝ := 1; let A2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let r : Fin 2 → ℝ := 0; let c1 : Fin 2 → ℝ := ![1, 0]; let c2 : Fin 2 → ℝ := ![0, 0]
  have hP : ∃ u₀ b₀, IsMixPrimalFeasible A1 A2 r u₀ b₀ := ⟨0, 0, by simp [r]⟩
  have hinfeas : ¬ ∃ y, IsMixDualFeasible A1 A2 c1 c2 y := by
    rintro ⟨y, hy⟩
    have heq : y 0 = 1 := by simpa [A1, c1] using congrFun hy.eq 0
    have hle : y 0 ≤ 0 := by simpa [A2, c2] using hy.le 0
    linarith
  exact ⟨A1, A2, r, c1, c2, hP, hinfeas, not_bddBelow_mixPrimal_of_dual_infeasible hP hinfeas⟩

end Witnesses

end Papers.arxiv_2509_02559
