module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhsang Sudadama Lieko Liedokto, "Structures
   of (m,n)-seminearring", arXiv:2501.02678 (v1), https://arxiv.org/abs/2501.02678v1, DOI:
   https://doi.org/10.17632/vjf88c86gr.1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.MNSeminearring.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.1 Definitions and Canonical Examples (`arXiv:2501.02678v1`)

This module formalizes the Section 3 preliminaries and Section 3.1 definitions and canonical
examples from M. S. L. Liedokto, *Structures of $(m,n)$-seminearring* (`arXiv:2501.02678v1`,
`main.tex`, lines 86–158):
- $m$-groupoids (`PolyadicGroupoid`), $m$-semigroups (`PolyadicSemigroup`), $m$-commutative
  semigroups (`PolyadicCommSemigroup`, instantiated via `MNSemiring.addCommSemigroup` on powersets
  and rings), and equivalence with `PolyadicOp.IsAssociative` / `PolyadicOp.IsCommutative`;
- $(m, n)$-semirings (`MNSemiring`), $t$-distributivity, right/left/full distributivity,
  $t$-$(m, n)$-seminearrings (`MNSeminearring`, `RightMNSeminearring`, `LeftMNSeminearring`),
  and $t$-$(m, n)$-seminearrings with absorbing zero;
- Example 1 (powerset `MNSeminearring.powerset` / `MNSemiring.powerset`, with
  `MNSeminearring.isMNSemiring_powerset`), Example 2 (ring sum–product `ringExample` and
  `isMNSemiring_ringExample`), and Example 3 (`ex33Seminearring`, i.e.,
  $T = \mathbb{R} \times \mathbb{R}$ with binary componentwise addition and ternary semidirect
  multiplication, which is a left $(2, 3)$-seminearring failing both $1$-(right) and
  $2$-distributivity, hence not a $(2, 3)$-semiring).

## Main declarations

- `Papers.arxiv_2501_02678.ringExample`, `Papers.arxiv_2501_02678.isMNSemiring_ringExample`:
  ring-induced $t$-$(m, n)$-seminearring `(R, ∑, ∏)` and its $(m, n)$-semiring property, together
  with `Papers.arxiv_2501_02678.ringAddCommSemigroup` instantiating `PolyadicCommSemigroup`.
- `Papers.arxiv_2501_02678.ex33Add`, `Papers.arxiv_2501_02678.ex33Mul`,
  `Papers.arxiv_2501_02678.ex33Seminearring`:
  Example 3 ($T = \mathbb{R} \times \mathbb{R}$) left $(2, 3)$-seminearring.
- `Papers.arxiv_2501_02678.ex33_isLeftDistributive`,
  `Papers.arxiv_2501_02678.not_isRightDistributive_ex33`,
  `Papers.arxiv_2501_02678.not_isTDistributive_one_ex33`,
  `Papers.arxiv_2501_02678.not_isMNSemiring_ex33`:
  exact distributivity profile of `ex33Seminearring`, separating left $(2, 3)$-seminearrings from
  $(2, 3)$-semirings and from $t$-$(2, 3)$-seminearrings for $t \in \{0, 1\}$ (0-based).

## Source correspondence

- `main.tex` (`arXiv:2501.02678v1`, lines 86–158):
  - `PolyadicGroupoid`, `PolyadicSemigroup`, `PolyadicCommSemigroup`, `MNSemiring.addCommSemigroup`,
    `ringAddCommSemigroup`: lines 86–107.
  - `MNSemiring`, `MNSemiring.powerset`, `MNSemiring.ofSemiring`: lines 109–121.
  - $t$-distributivity & $t$-$(m, n)$-seminearring (`MNSeminearring`, `RightMNSeminearring`,
    `LeftMNSeminearring`): lines 123–138.
  - Example 3(1) (powerset): line 142 (`MNSeminearring.powerset`, `MNSemiring.powerset`,
    `MNSeminearring.isMNSemiring_powerset`).
  - Example 3(2) (ring): line 144 (`ringExample`, `isMNSemiring_ringExample`).
  - Example 3(3) ($T = \mathbb{R}^2$): line 146 (`ex33Seminearring`, `ex33_isLeftDistributive`,
    `not_isRightDistributive_ex33`, `not_isTDistributive_one_ex33`, `not_isMNSemiring_ex33`).
  - Absorbing zero: lines 149–155 (`MNSeminearring.IsAbsorbingZero`,
    `MNSeminearring.HasAbsorbingZero`).

## Formalization Notes

See `README.md#formalization-notes` for Example 3(3) (a left, i.e. $3$-$(2, 3)$-seminearring
that is neither $1$- nor $2$-distributive, whereas line 146 writes $t$-$(2, 3)$-seminearring without
restricting $t$ to $3$).
-/

@[expose] public section

namespace Papers.arxiv_2501_02678

open PaperLib
open PaperLib.MNSeminearring

section CanonicalExamples

/-- Any `Ring` `(R, +, ·)` induces a $t$-$(m, n)$-seminearring with `add a = ∑ i, a i` and
ordered product `mul b = (List.ofFn b).prod`. -/
def ringExample (R : Type*) [Ring R] (m n : ℕ) (t : Fin n) :
    MNSeminearring R m n t :=
  MNSeminearring.ofSemiring R m n t

/-- The ring-induced $t$-$(m, n)$-seminearring `ringExample R m n t` satisfies `IsMNSemiring`. -/
theorem isMNSemiring_ringExample (R : Type*) [Ring R] (m n : ℕ) (t : Fin n) :
    (ringExample R m n t).IsMNSemiring :=
  MNSeminearring.isMNSemiring_ofSemiring R m n t

/-- The additive commutative $m$-semigroup `(R, ∑)` underlying `ringExample R m n t`. -/
def ringAddCommSemigroup (R : Type*) [Ring R] (m n : ℕ) :
    PolyadicCommSemigroup R m :=
  (MNSemiring.ofSemiring R m n).addCommSemigroup

/-- Binary componentwise addition `((a₁, b₁), (a₂, b₂)) ↦ (a₁ + a₂, b₁ + b₂)` on `ℝ × ℝ`. -/
def ex33Add (x : Fin 2 → ℝ × ℝ) : ℝ × ℝ :=
  ((x 0).1 + (x 1).1, (x 0).2 + (x 1).2)

/-- Ternary semidirect multiplication
`((a₁, b₁), (a₂, b₂), (a₃, b₃)) ↦ (a₁a₂a₃, b₁a₂a₃ + b₂a₃ + b₃)` on `ℝ × ℝ`. -/
def ex33Mul (x : Fin 3 → ℝ × ℝ) : ℝ × ℝ :=
  ((x 0).1 * (x 1).1 * (x 2).1,
   (x 0).2 * (x 1).1 * (x 2).1 + (x 1).2 * (x 2).1 + (x 2).2)

@[simp, grind =]
theorem ex33Add_apply (x : Fin 2 → ℝ × ℝ) :
    ex33Add x = ((x 0).1 + (x 1).1, (x 0).2 + (x 1).2) :=
  rfl

@[simp, grind =]
theorem ex33Mul_apply (x : Fin 3 → ℝ × ℝ) :
    ex33Mul x = ((x 0).1 * (x 1).1 * (x 2).1,
      (x 0).2 * (x 1).1 * (x 2).1 + (x 1).2 * (x 2).1 + (x 2).2) :=
  rfl

/-- Associativity of `ex33Add`. -/
theorem ex33Add_isAssociative : PolyadicOp.IsAssociative ex33Add := by
  intro x i j
  have hval : ∀ p : Fin 2,
      ex33Add (PolyadicOp.spliceOuter x p (ex33Add (PolyadicOp.slice x p))) =
        ((x 0).1 + (x 1).1 + (x 2).1, (x 0).2 + (x 1).2 + (x 2).2) := by
    intro p
    fin_cases p
    · have h0 : ex33Add (PolyadicOp.spliceOuter x 0 (ex33Add (PolyadicOp.slice x 0))) =
          ((x 0).1 + (x 1).1 + (x 2).1, (x 0).2 + (x 1).2 + (x 2).2) := by
        simp [ex33Add_apply, PolyadicOp.spliceOuter_def, PolyadicOp.slice_def]
      exact h0
    · have h1 : ex33Add (PolyadicOp.spliceOuter x 1 (ex33Add (PolyadicOp.slice x 1))) =
          ((x 0).1 + ((x 1).1 + (x 2).1), (x 0).2 + ((x 1).2 + (x 2).2)) := by
        simp [ex33Add_apply, PolyadicOp.spliceOuter_def, PolyadicOp.slice_def]
      exact h1.trans (Prod.ext (by ring) (by ring))
  exact (hval i).trans (hval j).symm

/-- Associativity of `ex33Mul`. -/
theorem ex33Mul_isAssociative : PolyadicOp.IsAssociative ex33Mul := by
  intro x i j
  have hval : ∀ p : Fin 3,
      ex33Mul (PolyadicOp.spliceOuter x p (ex33Mul (PolyadicOp.slice x p))) =
        ((x 0).1 * (x 1).1 * (x 2).1 * (x 3).1 * (x 4).1,
         (x 0).2 * (x 1).1 * (x 2).1 * (x 3).1 * (x 4).1 +
           (x 1).2 * (x 2).1 * (x 3).1 * (x 4).1 +
           (x 2).2 * (x 3).1 * (x 4).1 +
           (x 3).2 * (x 4).1 +
           (x 4).2) := by
    intro p
    fin_cases p
    · have h0 : ex33Mul (PolyadicOp.spliceOuter x 0 (ex33Mul (PolyadicOp.slice x 0))) =
          (((x 0).1 * (x 1).1 * (x 2).1) * (x 3).1 * (x 4).1,
           ((x 0).2 * (x 1).1 * (x 2).1 + (x 1).2 * (x 2).1 + (x 2).2) * (x 3).1 * (x 4).1 +
             (x 3).2 * (x 4).1 + (x 4).2) := by
        simp [ex33Mul_apply, PolyadicOp.spliceOuter_def, PolyadicOp.slice_def]
      exact h0.trans (Prod.ext (by ring) (by ring))
    · have h1 : ex33Mul (PolyadicOp.spliceOuter x 1 (ex33Mul (PolyadicOp.slice x 1))) =
          ((x 0).1 * ((x 1).1 * (x 2).1 * (x 3).1) * (x 4).1,
           (x 0).2 * ((x 1).1 * (x 2).1 * (x 3).1) * (x 4).1 +
             ((x 1).2 * (x 2).1 * (x 3).1 + (x 2).2 * (x 3).1 + (x 3).2) * (x 4).1 +
             (x 4).2) := by
        simp [ex33Mul_apply, PolyadicOp.spliceOuter_def, PolyadicOp.slice_def]
      exact h1.trans (Prod.ext (by ring) (by ring))
    · have h2 : ex33Mul (PolyadicOp.spliceOuter x 2 (ex33Mul (PolyadicOp.slice x 2))) =
          ((x 0).1 * (x 1).1 * ((x 2).1 * (x 3).1 * (x 4).1),
           (x 0).2 * (x 1).1 * ((x 2).1 * (x 3).1 * (x 4).1) +
             (x 1).2 * ((x 2).1 * (x 3).1 * (x 4).1) +
             ((x 2).2 * (x 3).1 * (x 4).1 + (x 3).2 * (x 4).1 + (x 4).2)) := by
        simp [ex33Mul_apply, PolyadicOp.spliceOuter_def, PolyadicOp.slice_def]
      exact h2.trans (Prod.ext (by ring) (by ring))
  exact (hval i).trans (hval j).symm

/-- `ex33Mul` is left distributive (0-based slot `2 : Fin 3`) with respect to `ex33Add`. -/
theorem ex33_isLeftDistributive : PolyadicOp.IsLeftDistributive ex33Add ex33Mul := by
  intro a b
  have hL : ex33Mul (PolyadicOp.replaceAt b ⟨2, by decide⟩ (ex33Add a)) =
      ((b 0).1 * (b 1).1 * ((a 0).1 + (a 1).1),
       (b 0).2 * (b 1).1 * ((a 0).1 + (a 1).1) + (b 1).2 * ((a 0).1 + (a 1).1) +
         ((a 0).2 + (a 1).2)) := by
    simp [ex33Add_apply, ex33Mul_apply, PolyadicOp.replaceAt_def]
  have hR : ex33Add (fun k => ex33Mul (PolyadicOp.replaceAt b ⟨2, by decide⟩ (a k))) =
      ((b 0).1 * (b 1).1 * (a 0).1 + (b 0).1 * (b 1).1 * (a 1).1,
       ((b 0).2 * (b 1).1 * (a 0).1 + (b 1).2 * (a 0).1 + (a 0).2) +
         ((b 0).2 * (b 1).1 * (a 1).1 + (b 1).2 * (a 1).1 + (a 1).2)) := by
    simp [ex33Add_apply, ex33Mul_apply, PolyadicOp.replaceAt_def]
  change ex33Mul (PolyadicOp.replaceAt b ⟨2, by decide⟩ (ex33Add a)) =
    ex33Add (fun k => ex33Mul (PolyadicOp.replaceAt b ⟨2, by decide⟩ (a k)))
  rw [hL, hR]
  apply Prod.ext <;> ring

/-- `(ℝ × ℝ, ex33Add, ex33Mul)` forms a left (0-based slot `2`, 1-based slot `3`)
`(2, 3)`-seminearring. -/
def ex33Seminearring : LeftMNSeminearring (ℝ × ℝ) 2 3 where
  nonempty := ⟨(0, 0)⟩
  add := ex33Add
  mul := ex33Mul
  add_assoc := ex33Add_isAssociative
  mul_assoc := ex33Mul_isAssociative
  mul_distrib := ex33_isLeftDistributive

@[simp, grind =]
theorem ex33Seminearring_add : ex33Seminearring.add = ex33Add :=
  rfl

@[simp, grind =]
theorem ex33Seminearring_mul : ex33Seminearring.mul = ex33Mul :=
  rfl

/-- `ex33Seminearring` is not right distributive (0-based slot `0`). -/
theorem not_isRightDistributive_ex33 : ¬ ex33Seminearring.IsRightDistributive := by
  intro h
  have h0 := congrArg Prod.snd (h (fun _ => (0, 0))
    (fun i => match i with | 0 => (0, 0) | 1 => (0, 0) | 2 => (0, 1)))
  rw [ex33Seminearring_add, ex33Seminearring_mul] at h0
  simp only [ex33Add_apply, ex33Mul_apply, PolyadicOp.replaceAt_self,
    PolyadicOp.replaceAt_of_ne _ _ (by decide : (1 : Fin 3) ≠ 0),
    PolyadicOp.replaceAt_of_ne _ _ (by decide : (2 : Fin 3) ≠ 0)] at h0
  norm_num at h0

/-- `ex33Mul` is not `1`-distributive (0-based slot `1 : Fin 3`) with respect to `ex33Add`. -/
theorem not_isTDistributive_one_ex33 :
    ¬ PolyadicOp.IsTDistributive (1 : Fin 3) ex33Add ex33Mul := by
  intro h
  have h0 := congrArg Prod.snd (h (fun _ => (0, 0))
    (fun i => match i with | 0 => (0, 0) | 1 => (0, 0) | 2 => (0, 1)))
  simp only [ex33Add_apply, ex33Mul_apply, PolyadicOp.replaceAt_self,
    PolyadicOp.replaceAt_of_ne _ _ (by decide : (0 : Fin 3) ≠ 1),
    PolyadicOp.replaceAt_of_ne _ _ (by decide : (2 : Fin 3) ≠ 1)] at h0
  norm_num at h0

/-- `ex33Seminearring` is not a `(2, 3)`-semiring. -/
theorem not_isMNSemiring_ex33 : ¬ ex33Seminearring.IsMNSemiring := by
  intro h
  exact not_isRightDistributive_ex33 (h.2.2 0)

end CanonicalExamples

end Papers.arxiv_2501_02678
