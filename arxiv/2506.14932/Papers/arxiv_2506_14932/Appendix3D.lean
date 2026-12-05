module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Placidi, Anil Misra, Gabriele La
   Valle, Casey Rodriguez, "Revised identification of strain gradient elastic parameters",
   arXiv:2506.14932 (v1), https://arxiv.org/abs/2506.14932. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14932.Isotropic3D

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card

/-!
# Complete 3D Isotropic Second-Gradient Stiffness Classification

Appendix of Placidi, Misra, La Valle, and Rodriguez, *Revised identification of strain gradient
elastic parameters* (`arXiv:2506.14932v1`), classifying all `729 = 3^6` entries of the 3D
isotropic second-gradient stiffness tensor `stiffnessD3D` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Appendix scalar group constants: `d3D_1`–`d3D_7` and `d3D_eq_c3D`.
- Parity & bucket lists: `oddIndexParity3D`, `isOddIndexParity3D`, `appendixGroup1Indices3D`,
  `appendixGroup2Indices3D`, `appendixGroup3Indices3D`, `appendixGroup4Indices3D`,
  `appendixGroup5MainIndices3D`, `appendixGroup5ThirdIndices3D`, `appendixGroup6MainIndices3D`,
  `appendixGroup6TripleIndices3D`, `appendixGroup7Indices3D`, `inAppendixBucket3D`,
  `appendixBucketValue3D`.
- Component & exhaustion theorems: `stiffnessD3D_appendix_group1`–`group7`,
  `stiffnessD3D_zero_of_oddIndexParity3D`, `stiffnessD3D_all_729_classification`,
  `stiffnessD3D_all_729_cases`, `appendix3D_buckets_disjoint`, `appendix3D_bucket_cards`.
- Errata 4 & 5 and non-vacuity: `erratum_stiffnessD3D_212222_ne`,
  `erratum_stiffnessD3D_three_d5_ne`, `nonvacuity_appendix3D`.

## Source correspondence

- `ZAMM_correction_paper_am.tex` lines 663–747 (Appendix).
- Erratum 4 (`:676`): printed `\mathbb{D}_{212222}` has odd index parity (`0 ≠ d_2`); the
  remaining `d_2` component is `\mathbb{D}_{212111}`.
- Erratum 5 (`:709-714`): printed `3 d_5 = \mathbb{D}_{112233} = ...` has inverted factor
  `3`; the exact identity is `(1 / 3) * d_5 = \mathbb{D}_{112233} = ...`.
-/

public section

namespace Papers.arxiv_2506_14932

section AppendixGroupConstants

/-- First Appendix group constant `d₁ = (L⁴ / 560)(5 k̄_η + 8 k̄_τ)`. -/
noncomputable def d3D_1 (kη kτ L : ℝ) : ℝ := (L ^ 4 / 560) * (5 * kη + 8 * kτ)
theorem d3D_1_def : d3D_1 = fun kη kτ L ↦ (L ^ 4 / 560) * (5 * kη + 8 * kτ) := by rfl
@[simp, grind =]
theorem d3D_1_apply (kη kτ L : ℝ) : d3D_1 kη kτ L = (L ^ 4 / 560) * (5 * kη + 8 * kτ) := by rfl

/-- Second Appendix group constant `d₂ = (L⁴ / 1680)(3 k̄_η + 16 k̄_τ)`. -/
noncomputable def d3D_2 (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (3 * kη + 16 * kτ)
theorem d3D_2_def : d3D_2 = fun kη kτ L ↦ (L ^ 4 / 1680) * (3 * kη + 16 * kτ) := by rfl
@[simp, grind =]
theorem d3D_2_apply (kη kτ L : ℝ) : d3D_2 kη kτ L = (L ^ 4 / 1680) * (3 * kη + 16 * kτ) := by rfl

/-- Third Appendix group constant `d₃ = (L⁴ / 1680)(3 k̄_η - 40 k̄_τ)`. -/
noncomputable def d3D_3 (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (3 * kη - 40 * kτ)
theorem d3D_3_def : d3D_3 = fun kη kτ L ↦ (L ^ 4 / 1680) * (3 * kη - 40 * kτ) := by rfl
@[simp, grind =]
theorem d3D_3_apply (kη kτ L : ℝ) : d3D_3 kη kτ L = (L ^ 4 / 1680) * (3 * kη - 40 * kτ) := by rfl

/-- Fourth Appendix group constant `d₄ = (L⁴ / 1680)(3 k̄_η + 184 k̄_τ)`. -/
noncomputable def d3D_4 (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (3 * kη + 184 * kτ)
theorem d3D_4_def : d3D_4 = fun kη kτ L ↦ (L ^ 4 / 1680) * (3 * kη + 184 * kτ) := by rfl
@[simp, grind =]
theorem d3D_4_apply (kη kτ L : ℝ) : d3D_4 kη kτ L = (L ^ 4 / 1680) * (3 * kη + 184 * kτ) := by rfl

/-- Fifth Appendix group constant `d₅ = (L⁴ / 560)(k̄_η - 32 k̄_τ)`. -/
noncomputable def d3D_5 (kη kτ L : ℝ) : ℝ := (L ^ 4 / 560) * (kη - 32 * kτ)
theorem d3D_5_def : d3D_5 = fun kη kτ L ↦ (L ^ 4 / 560) * (kη - 32 * kτ) := by rfl
@[simp, grind =]
theorem d3D_5_apply (kη kτ L : ℝ) : d3D_5 kη kτ L = (L ^ 4 / 560) * (kη - 32 * kτ) := by rfl

/-- Sixth Appendix group constant `d₆ = (L⁴ / 1680)(k̄_η + 24 k̄_τ)`. -/
noncomputable def d3D_6 (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (kη + 24 * kτ)
theorem d3D_6_def : d3D_6 = fun kη kτ L ↦ (L ^ 4 / 1680) * (kη + 24 * kτ) := by rfl
@[simp, grind =]
theorem d3D_6_apply (kη kτ L : ℝ) : d3D_6 kη kτ L = (L ^ 4 / 1680) * (kη + 24 * kτ) := by rfl

/-- Seventh Appendix group constant `d₇ = (L⁴ / 1680)(k̄_η + 80 k̄_τ)`. -/
noncomputable def d3D_7 (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (kη + 80 * kτ)
theorem d3D_7_def : d3D_7 = fun kη kτ L ↦ (L ^ 4 / 1680) * (kη + 80 * kτ) := by rfl
@[simp, grind =]
theorem d3D_7_apply (kη kτ L : ℝ) : d3D_7 kη kτ L = (L ^ 4 / 1680) * (kη + 80 * kτ) := by rfl

/-- Linear relations expressing `d3D_1`–`d3D_7` in terms of `c3_3D`–`c7_3D`. -/
theorem d3D_eq_c3D (kBarEta kBarTau L : ℝ) :
    d3D_1 kBarEta kBarTau L = 4 * c3_3D kBarEta kBarTau L + c4_3D kBarEta kBarTau L +
        4 * c5_3D kBarEta kBarTau L + 2 * c6_3D kBarEta kBarTau L +
        4 * c7_3D kBarEta kBarTau L ∧
      d3D_2 kBarEta kBarTau L = 2 * c3_3D kBarEta kBarTau L + c6_3D kBarEta kBarTau L ∧
      d3D_3 kBarEta kBarTau L = 2 * c3_3D kBarEta kBarTau L + c4_3D kBarEta kBarTau L ∧
      d3D_4 kBarEta kBarTau L = c4_3D kBarEta kBarTau L + 2 * c6_3D kBarEta kBarTau L ∧
      d3D_5 kBarEta kBarTau L = 3 * c3_3D kBarEta kBarTau L ∧
      d3D_6 kBarEta kBarTau L = c4_3D kBarEta kBarTau L ∧
      d3D_7 kBarEta kBarTau L = c6_3D kBarEta kBarTau L := by
  have h560 : (560 : ℝ)⁻¹ = 3 * (1680 : ℝ)⁻¹ := by norm_num
  simp only [d3D_1_apply, d3D_2_apply, d3D_3_apply, d3D_4_apply, d3D_5_apply, d3D_6_apply,
    d3D_7_apply, c3_3D_apply, c4_3D_apply, c5_3D_apply, c6_3D_apply, c7_3D_apply,
    div_eq_mul_inv, h560]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial, trivial⟩ <;> ring

end AppendixGroupConstants

section ParityAndIndexBuckets

/-- Odd index parity on `Fin 3`: some coordinate value occurs an odd number of times. -/
def oddIndexParity3D (a b c' i j h : Fin 3) : Prop :=
  ∃ x : Fin 3, ([a, b, c', i, j, h].count x) % 2 = 1
theorem oddIndexParity3D_def : oddIndexParity3D =
    fun a b c' i j h ↦ ∃ x : Fin 3, ([a, b, c', i, j, h].count x) % 2 = 1 := by rfl
@[simp, grind =] theorem oddIndexParity3D_iff (a b c' i j h : Fin 3) :
    oddIndexParity3D a b c' i j h ↔ ∃ x : Fin 3, ([a, b, c', i, j, h].count x) % 2 = 1 := by
  rfl

/-- Boolean decision procedure for `oddIndexParity3D`. -/
def isOddIndexParity3D (a b c' i j h : Fin 3) : Bool :=
  ([a, b, c', i, j, h].count 0 % 2 == 1) || ([a, b, c', i, j, h].count 1 % 2 == 1) ||
    ([a, b, c', i, j, h].count 2 % 2 == 1)
theorem isOddIndexParity3D_def : isOddIndexParity3D = fun a b c' i j h ↦
    ([a, b, c', i, j, h].count 0 % 2 == 1) || ([a, b, c', i, j, h].count 1 % 2 == 1) ||
      ([a, b, c', i, j, h].count 2 % 2 == 1) := by rfl
@[simp, grind =] theorem isOddIndexParity3D_apply (a b c' i j h : Fin 3) :
    isOddIndexParity3D a b c' i j h =
      (([a, b, c', i, j, h].count 0 % 2 == 1) || ([a, b, c', i, j, h].count 1 % 2 == 1) ||
        ([a, b, c', i, j, h].count 2 % 2 == 1)) := by rfl

/-- Equivalence between `oddIndexParity3D` and `isOddIndexParity3D`. -/
theorem oddIndexParity3D_eq_isOdd (a b c' i j h : Fin 3) :
    oddIndexParity3D a b c' i j h ↔ isOddIndexParity3D a b c' i j h = true := by
  rw [oddIndexParity3D_iff, isOddIndexParity3D_apply, Bool.or_eq_true, Bool.or_eq_true,
    beq_iff_eq, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro ⟨x, hx⟩; fin_cases x
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · rintro ((h0 | h1) | h2); exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]

instance instDecidableOddIndexParity3D (a b c' i j h : Fin 3) :
    Decidable (oddIndexParity3D a b c' i j h) :=
  decidable_of_iff (isOddIndexParity3D a b c' i j h = true)
    (oddIndexParity3D_eq_isOdd a b c' i j h).symm

/-- Explicit 0-indexed 6-tuple list for Appendix Group 1 (`3` entries). -/
def appendixGroup1Indices3D : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0,0,0,0,0,0), (1,1,1,1,1,1), (2,2,2,2,2,2)]
theorem appendixGroup1Indices3D_def : appendixGroup1Indices3D =
    [(0,0,0,0,0,0), (1,1,1,1,1,1), (2,2,2,2,2,2)] := by rfl

/-- Explicit 0-indexed 6-tuple list for Appendix Group 2 (`24` entries, with repaired
`(1, 0, 1, 0, 0, 0)`). -/
def appendixGroup2Indices3D : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0,0,0,0,1,1), (0,0,0,0,2,2), (0,0,0,1,0,1), (0,0,0,2,0,2), (0,1,0,1,1,1), (0,1,1,0,0,0),
   (0,2,0,2,2,2), (0,2,2,0,0,0), (1,0,0,1,1,1), (1,0,1,0,0,0), (1,1,1,0,1,0), (1,1,1,1,0,0),
   (1,1,1,1,2,2), (1,1,1,2,1,2), (1,2,1,2,2,2), (1,2,2,1,1,1), (2,0,0,2,2,2), (2,0,2,0,0,0),
   (2,1,1,2,2,2), (2,1,2,1,1,1), (2,2,2,0,2,0), (2,2,2,1,2,1), (2,2,2,2,0,0), (2,2,2,2,1,1)]
theorem appendixGroup2Indices3D_def : appendixGroup2Indices3D =
    [(0,0,0,0,1,1), (0,0,0,0,2,2), (0,0,0,1,0,1), (0,0,0,2,0,2), (0,1,0,1,1,1), (0,1,1,0,0,0),
     (0,2,0,2,2,2), (0,2,2,0,0,0), (1,0,0,1,1,1), (1,0,1,0,0,0), (1,1,1,0,1,0), (1,1,1,1,0,0),
     (1,1,1,1,2,2), (1,1,1,2,1,2), (1,2,1,2,2,2), (1,2,2,1,1,1), (2,0,0,2,2,2), (2,0,2,0,0,0),
     (2,1,1,2,2,2), (2,1,2,1,1,1), (2,2,2,0,2,0), (2,2,2,1,2,1), (2,2,2,2,0,0), (2,2,2,2,1,1)] :=
  by rfl

/-- Explicit 0-indexed 6-tuple list for Appendix Group 3 (`12` entries). -/
def appendixGroup3Indices3D : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0,0,0,1,1,0), (0,0,0,2,2,0), (0,0,1,1,1,1), (0,0,2,2,2,2), (1,1,0,0,0,0), (1,1,1,0,0,1),
   (1,1,1,2,2,1), (1,1,2,2,2,2), (2,2,0,0,0,0), (2,2,1,1,1,1), (2,2,2,0,0,2), (2,2,2,1,1,2)]
theorem appendixGroup3Indices3D_def : appendixGroup3Indices3D =
    [(0,0,0,1,1,0), (0,0,0,2,2,0), (0,0,1,1,1,1), (0,0,2,2,2,2), (1,1,0,0,0,0), (1,1,1,0,0,1),
     (1,1,1,2,2,1), (1,1,2,2,2,2), (2,2,0,0,0,0), (2,2,1,1,1,1), (2,2,2,0,0,2), (2,2,2,1,1,2)] :=
  by rfl

/-- Explicit 0-indexed 6-tuple list for Appendix Group 4 (`6` entries). -/
def appendixGroup4Indices3D : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0,0,1,0,0,1), (0,0,2,0,0,2), (1,1,0,1,1,0), (1,1,2,1,1,2), (2,2,0,2,2,0), (2,2,1,2,2,1)]
theorem appendixGroup4Indices3D_def : appendixGroup4Indices3D =
    [(0,0,1,0,0,1), (0,0,2,0,0,2), (1,1,0,1,1,0),
     (1,1,2,1,1,2), (2,2,0,2,2,0), (2,2,1,2,2,1)] := by rfl

/-- Explicit 0-indexed 6-tuple list for Appendix Group 5 main branch (`24` entries). -/
def appendixGroup5MainIndices3D : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0,0,1,0,1,0), (0,0,1,1,0,0), (0,0,2,0,2,0), (0,0,2,2,0,0), (0,1,0,0,0,1), (0,1,1,1,1,0),
   (0,2,0,0,0,2), (0,2,2,2,2,0), (1,0,0,0,0,1), (1,0,1,1,1,0), (1,1,0,0,1,1), (1,1,0,1,0,1),
   (1,1,2,1,2,1), (1,1,2,2,1,1), (1,2,1,1,1,2), (1,2,2,2,2,1), (2,0,0,0,0,2), (2,0,2,2,2,0),
   (2,1,1,1,1,2), (2,1,2,2,2,1), (2,2,0,0,2,2), (2,2,0,2,0,2), (2,2,1,1,2,2), (2,2,1,2,1,2)]
theorem appendixGroup5MainIndices3D_def : appendixGroup5MainIndices3D =
    [(0,0,1,0,1,0), (0,0,1,1,0,0), (0,0,2,0,2,0), (0,0,2,2,0,0), (0,1,0,0,0,1), (0,1,1,1,1,0),
     (0,2,0,0,0,2), (0,2,2,2,2,0), (1,0,0,0,0,1), (1,0,1,1,1,0), (1,1,0,0,1,1), (1,1,0,1,0,1),
     (1,1,2,1,2,1), (1,1,2,2,1,1), (1,2,1,1,1,2), (1,2,2,2,2,1), (2,0,0,0,0,2), (2,0,2,2,2,0),
     (2,1,1,1,1,2), (2,1,2,2,2,1), (2,2,0,0,2,2), (2,2,0,2,0,2), (2,2,1,1,2,2), (2,2,1,2,1,2)] :=
  by rfl

/-- Explicit 0-indexed 6-tuple list for Appendix Group 5 `(1 / 3) d₅` branch (`48` entries). -/
def appendixGroup5ThirdIndices3D : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0,0,1,1,2,2), (0,0,1,2,1,2), (0,0,2,1,2,1), (0,0,2,2,1,1), (0,1,0,2,2,1), (0,1,1,2,2,0),
   (0,1,2,0,2,1), (0,1,2,1,2,0), (0,1,2,2,0,1), (0,1,2,2,1,0), (0,2,0,1,1,2), (0,2,1,0,1,2),
   (0,2,1,1,0,2), (0,2,1,1,2,0), (0,2,1,2,1,0), (0,2,2,1,1,0), (1,0,0,2,2,1), (1,0,1,2,2,0),
   (1,0,2,0,2,1), (1,0,2,1,2,0), (1,0,2,2,0,1), (1,0,2,2,1,0), (1,1,0,0,2,2), (1,1,0,2,0,2),
   (1,1,2,0,2,0), (1,1,2,2,0,0), (1,2,0,0,1,2), (1,2,0,0,2,1), (1,2,0,1,0,2), (1,2,0,2,0,1),
   (1,2,1,0,0,2), (1,2,2,0,0,1), (2,0,0,1,1,2), (2,0,1,0,1,2), (2,0,1,1,0,2), (2,0,1,1,2,0),
   (2,0,1,2,1,0), (2,0,2,1,1,0), (2,1,0,0,1,2), (2,1,0,0,2,1), (2,1,0,1,0,2), (2,1,0,2,0,1),
   (2,1,1,0,0,2), (2,1,2,0,0,1), (2,2,0,0,1,1), (2,2,0,1,0,1), (2,2,1,0,1,0), (2,2,1,1,0,0)]
theorem appendixGroup5ThirdIndices3D_def : appendixGroup5ThirdIndices3D =
    [(0,0,1,1,2,2), (0,0,1,2,1,2), (0,0,2,1,2,1), (0,0,2,2,1,1), (0,1,0,2,2,1), (0,1,1,2,2,0),
     (0,1,2,0,2,1), (0,1,2,1,2,0), (0,1,2,2,0,1), (0,1,2,2,1,0), (0,2,0,1,1,2), (0,2,1,0,1,2),
     (0,2,1,1,0,2), (0,2,1,1,2,0), (0,2,1,2,1,0), (0,2,2,1,1,0), (1,0,0,2,2,1), (1,0,1,2,2,0),
     (1,0,2,0,2,1), (1,0,2,1,2,0), (1,0,2,2,0,1), (1,0,2,2,1,0), (1,1,0,0,2,2), (1,1,0,2,0,2),
     (1,1,2,0,2,0), (1,1,2,2,0,0), (1,2,0,0,1,2), (1,2,0,0,2,1), (1,2,0,1,0,2), (1,2,0,2,0,1),
     (1,2,1,0,0,2), (1,2,2,0,0,1), (2,0,0,1,1,2), (2,0,1,0,1,2), (2,0,1,1,0,2), (2,0,1,1,2,0),
     (2,0,1,2,1,0), (2,0,2,1,1,0), (2,1,0,0,1,2), (2,1,0,0,2,1), (2,1,0,1,0,2), (2,1,0,2,0,1),
     (2,1,1,0,0,2), (2,1,2,0,0,1), (2,2,0,0,1,1), (2,2,0,1,0,1), (2,2,1,0,1,0), (2,2,1,1,0,0)] :=
  by rfl

/-- Explicit 0-indexed 6-tuple list for Appendix Group 6 main branch (`30` entries). -/
def appendixGroup6MainIndices3D : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0,0,1,2,2,1), (0,0,2,1,1,2), (0,1,0,1,2,2), (0,1,0,2,1,2), (0,1,1,0,2,2), (0,1,1,2,0,2),
   (0,2,0,1,2,1), (0,2,0,2,1,1), (0,2,2,0,1,1), (0,2,2,1,0,1), (1,0,0,1,2,2), (1,0,0,2,1,2),
   (1,0,1,0,2,2), (1,0,1,2,0,2), (1,1,0,2,2,0), (1,1,2,0,0,2), (1,2,1,0,2,0), (1,2,1,2,0,0),
   (1,2,2,0,1,0), (1,2,2,1,0,0), (2,0,0,1,2,1), (2,0,0,2,1,1), (2,0,2,0,1,1), (2,0,2,1,0,1),
   (2,1,1,0,2,0), (2,1,1,2,0,0), (2,1,2,0,1,0), (2,1,2,1,0,0), (2,2,0,1,1,0), (2,2,1,0,0,1)]
theorem appendixGroup6MainIndices3D_def : appendixGroup6MainIndices3D =
    [(0,0,1,2,2,1), (0,0,2,1,1,2), (0,1,0,1,2,2), (0,1,0,2,1,2), (0,1,1,0,2,2), (0,1,1,2,0,2),
     (0,2,0,1,2,1), (0,2,0,2,1,1), (0,2,2,0,1,1), (0,2,2,1,0,1), (1,0,0,1,2,2), (1,0,0,2,1,2),
     (1,0,1,0,2,2), (1,0,1,2,0,2), (1,1,0,2,2,0), (1,1,2,0,0,2), (1,2,1,0,2,0), (1,2,1,2,0,0),
     (1,2,2,0,1,0), (1,2,2,1,0,0), (2,0,0,1,2,1), (2,0,0,2,1,1), (2,0,2,0,1,1), (2,0,2,1,0,1),
     (2,1,1,0,2,0), (2,1,1,2,0,0), (2,1,2,0,1,0), (2,1,2,1,0,0), (2,2,0,1,1,0), (2,2,1,0,0,1)] :=
  by rfl

/-- Explicit 0-indexed 6-tuple list for Appendix Group 6 `3 d₆` branch (`24` entries). -/
def appendixGroup6TripleIndices3D : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0,1,0,0,1,0), (0,1,0,1,0,0), (0,1,1,0,1,1), (0,1,1,1,0,1), (0,2,0,0,2,0), (0,2,0,2,0,0),
   (0,2,2,0,2,2), (0,2,2,2,0,2), (1,0,0,0,1,0), (1,0,0,1,0,0), (1,0,1,0,1,1), (1,0,1,1,0,1),
   (1,2,1,1,2,1), (1,2,1,2,1,1), (1,2,2,1,2,2), (1,2,2,2,1,2), (2,0,0,0,2,0), (2,0,0,2,0,0),
   (2,0,2,0,2,2), (2,0,2,2,0,2), (2,1,1,1,2,1), (2,1,1,2,1,1), (2,1,2,1,2,2), (2,1,2,2,1,2)]
theorem appendixGroup6TripleIndices3D_def : appendixGroup6TripleIndices3D =
    [(0,1,0,0,1,0), (0,1,0,1,0,0), (0,1,1,0,1,1), (0,1,1,1,0,1), (0,2,0,0,2,0), (0,2,0,2,0,0),
     (0,2,2,0,2,2), (0,2,2,2,0,2), (1,0,0,0,1,0), (1,0,0,1,0,0), (1,0,1,0,1,1), (1,0,1,1,0,1),
     (1,2,1,1,2,1), (1,2,1,2,1,1), (1,2,2,1,2,2), (1,2,2,2,1,2), (2,0,0,0,2,0), (2,0,0,2,0,0),
     (2,0,2,0,2,2), (2,0,2,2,0,2), (2,1,1,1,2,1), (2,1,1,2,1,1), (2,1,2,1,2,2), (2,1,2,2,1,2)] :=
  by rfl

/-- Explicit 0-indexed 6-tuple list for Appendix Group 7 (`12` entries). -/
def appendixGroup7Indices3D : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0,1,2,0,1,2), (0,1,2,1,0,2), (0,2,1,0,2,1), (0,2,1,2,0,1), (1,0,2,0,1,2), (1,0,2,1,0,2),
   (1,2,0,1,2,0), (1,2,0,2,1,0), (2,0,1,0,2,1), (2,0,1,2,0,1), (2,1,0,1,2,0), (2,1,0,2,1,0)]
theorem appendixGroup7Indices3D_def : appendixGroup7Indices3D =
    [(0,1,2,0,1,2), (0,1,2,1,0,2), (0,2,1,0,2,1), (0,2,1,2,0,1), (1,0,2,0,1,2), (1,0,2,1,0,2),
     (1,2,0,1,2,0), (1,2,0,2,1,0), (2,0,1,0,2,1), (2,0,1,2,0,1), (2,1,0,1,2,0), (2,1,0,2,1,0)] :=
  by rfl

/-- Membership predicate for the `10` disjoint buckets of the 3D Appendix classification. -/
def inAppendixBucket3D (k : Fin 10) (p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) : Prop :=
  if k = 0 then oddIndexParity3D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  else if k = 1 then p ∈ appendixGroup1Indices3D else if k = 2 then p ∈ appendixGroup2Indices3D
  else if k = 3 then p ∈ appendixGroup3Indices3D else if k = 4 then p ∈ appendixGroup4Indices3D
  else if k = 5 then p ∈ appendixGroup5MainIndices3D
  else if k = 6 then p ∈ appendixGroup5ThirdIndices3D
  else if k = 7 then p ∈ appendixGroup6MainIndices3D
  else if k = 8 then p ∈ appendixGroup6TripleIndices3D else p ∈ appendixGroup7Indices3D
theorem inAppendixBucket3D_def : inAppendixBucket3D = fun k p ↦
    if k = 0 then oddIndexParity3D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
    else if k = 1 then p ∈ appendixGroup1Indices3D else if k = 2 then p ∈ appendixGroup2Indices3D
    else if k = 3 then p ∈ appendixGroup3Indices3D else if k = 4 then p ∈ appendixGroup4Indices3D
    else if k = 5 then p ∈ appendixGroup5MainIndices3D
    else if k = 6 then p ∈ appendixGroup5ThirdIndices3D
    else if k = 7 then p ∈ appendixGroup6MainIndices3D
    else if k = 8 then p ∈ appendixGroup6TripleIndices3D else p ∈ appendixGroup7Indices3D := by
  rfl
@[simp, grind =] theorem inAppendixBucket3D_iff (k : Fin 10)
    (p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) : inAppendixBucket3D k p ↔
    if k = 0 then oddIndexParity3D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
    else if k = 1 then p ∈ appendixGroup1Indices3D else if k = 2 then p ∈ appendixGroup2Indices3D
    else if k = 3 then p ∈ appendixGroup3Indices3D else if k = 4 then p ∈ appendixGroup4Indices3D
    else if k = 5 then p ∈ appendixGroup5MainIndices3D
    else if k = 6 then p ∈ appendixGroup5ThirdIndices3D
    else if k = 7 then p ∈ appendixGroup6MainIndices3D
    else if k = 8 then p ∈ appendixGroup6TripleIndices3D else p ∈ appendixGroup7Indices3D := by
  rfl

/-- Scalar value of `stiffnessD3D` on bucket `k : Fin 10`. -/
noncomputable def appendixBucketValue3D (k : Fin 10) (kη kτ L : ℝ) : ℝ :=
  if k = 0 then 0 else if k = 1 then d3D_1 kη kτ L else if k = 2 then d3D_2 kη kτ L
  else if k = 3 then d3D_3 kη kτ L else if k = 4 then d3D_4 kη kτ L
  else if k = 5 then d3D_5 kη kτ L else if k = 6 then (1 / 3 : ℝ) * d3D_5 kη kτ L
  else if k = 7 then d3D_6 kη kτ L else if k = 8 then 3 * d3D_6 kη kτ L else d3D_7 kη kτ L
theorem appendixBucketValue3D_def : appendixBucketValue3D = fun k kη kτ L ↦
    if k = 0 then 0 else if k = 1 then d3D_1 kη kτ L else if k = 2 then d3D_2 kη kτ L
    else if k = 3 then d3D_3 kη kτ L else if k = 4 then d3D_4 kη kτ L
    else if k = 5 then d3D_5 kη kτ L else if k = 6 then (1 / 3 : ℝ) * d3D_5 kη kτ L
    else if k = 7 then d3D_6 kη kτ L else if k = 8 then 3 * d3D_6 kη kτ L
    else d3D_7 kη kτ L := by rfl
@[simp, grind =] theorem appendixBucketValue3D_apply (k : Fin 10) (kη kτ L : ℝ) :
    appendixBucketValue3D k kη kτ L = if k = 0 then 0 else if k = 1 then d3D_1 kη kτ L
      else if k = 2 then d3D_2 kη kτ L else if k = 3 then d3D_3 kη kτ L
      else if k = 4 then d3D_4 kη kτ L else if k = 5 then d3D_5 kη kτ L
      else if k = 6 then (1 / 3 : ℝ) * d3D_5 kη kτ L else if k = 7 then d3D_6 kη kτ L
      else if k = 8 then 3 * d3D_6 kη kτ L else d3D_7 kη kτ L := by rfl

end ParityAndIndexBuckets

section ClassificationProofEngine

private def kronZ (i j : Fin 3) : ℤ := if i = j then 1 else 0

private def isoZ (c₃ c₄ c₅ c₆ c₇ : ℤ) (i j k l m n : Fin 3) : ℤ :=
  let δ := kronZ
  c₃ * (δ i j * δ k l * δ m n + δ i n * δ j k * δ l m + δ i j * δ k m * δ l n +
      δ i k * δ j n * δ l m) + c₄ * (δ i j * δ k n * δ m l) + c₅ * (δ i k * δ j l * δ m n +
      δ i m * δ j k * δ l n + δ i k * δ j m * δ l n + δ i l * δ j k * δ m n) +
    c₆ * (δ i l * δ j m * δ k n + δ i m * δ j l * δ k n) + c₇ * (δ i l * δ j n * δ m k +
      δ i m * δ j n * δ l k + δ i n * δ j l * δ k m + δ i n * δ j m * δ k l)

private def wEtaZ (a b c' i j h : Fin 3) : ℤ := isoZ 1 1 1 1 1 a b c' i j h
private def wTauZ (a b c' i j h : Fin 3) : ℤ := isoZ (-32) 24 24 80 (-32) a b c' i j h

private def d3DKind (p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 10 :=
  match (wEtaZ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2,
      wTauZ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) with
  | (15, 24) => 1 | (3, 16) => 2 | (3, -40) => 3 | (3, 184) => 4 | (3, -96) => 5
  | (1, -32) => 6 | (1, 24) => 7 | (3, 72) => 8 | (1, 80) => 9 | _ => 0

private lemma fin10_cases (k : Fin 10) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
  fin_cases k <;> decide

private lemma kronZ_cast (p q : Fin 3) : ((kronZ p q : ℤ) : ℝ) = kron p q := by
  dsimp only [kronZ]; rw [kron_apply]; split_ifs <;> norm_num

private lemma wEta_wTau_eq_match : ∀ a b c' i j h : Fin 3,
    (wEtaZ a b c' i j h, wTauZ a b c' i j h) =
      if d3DKind (a, b, c', i, j, h) = 0 then (0, 0)
      else if d3DKind (a, b, c', i, j, h) = 1 then (15, 24)
      else if d3DKind (a, b, c', i, j, h) = 2 then (3, 16)
      else if d3DKind (a, b, c', i, j, h) = 3 then (3, -40)
      else if d3DKind (a, b, c', i, j, h) = 4 then (3, 184)
      else if d3DKind (a, b, c', i, j, h) = 5 then (3, -96)
      else if d3DKind (a, b, c', i, j, h) = 6 then (1, -32)
      else if d3DKind (a, b, c', i, j, h) = 7 then (1, 24)
      else if d3DKind (a, b, c', i, j, h) = 8 then (3, 72)
      else (1, 80) := by decide

private lemma stiffnessD3D_eq_bucketValue (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 3) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h =
      appendixBucketValue3D (d3DKind (a, b, c', i, j, h)) kBarEta kBarTau L := by
  have hiso : stiffnessD3D kBarEta kBarTau L a b c' i j h = (L ^ 4 / 1680) *
      ((wEtaZ a b c' i j h : ℝ) * kBarEta + (wTauZ a b c' i j h : ℝ) * kBarTau) := by
    rw [stiffnessD3D_eq_isotropicSixthOrder, isotropicSixthOrder_apply, c3_3D_apply, c4_3D_apply,
      c5_3D_apply, c6_3D_apply, c7_3D_apply]
    dsimp only [wEtaZ, wTauZ, isoZ]; push_cast; simp only [kronZ_cast]; ring
  have hw := wEta_wTau_eq_match a b c' i j h
  have hw1 := congrArg (fun x ↦ (x.1 : ℝ)) hw
  have hw2 := congrArg (fun x ↦ (x.2 : ℝ)) hw
  have h560 : (560 : ℝ)⁻¹ = 3 * (1680 : ℝ)⁻¹ := by norm_num
  rcases fin10_cases (d3DKind (a, b, c', i, j, h)) with
    hk | hk | hk | hk | hk | hk | hk | hk | hk | hk <;>
    rw [hiso, hk] <;> rw [hk] at hw1 hw2 <;>
    simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat] at hw1 hw2 <;>
    simp only [hw1, hw2, appendixBucketValue3D_apply, Fin.reduceEq, ite_true, ite_false,
      d3D_1_apply, d3D_2_apply, d3D_3_apply, d3D_4_apply, d3D_5_apply, d3D_6_apply,
      d3D_7_apply, div_eq_mul_inv, h560] <;> ring

private lemma d3DKind_eq_zero_iff : ∀ a b c' i j h : Fin 3,
    d3DKind (a, b, c', i, j, h) = 0 ↔ isOddIndexParity3D a b c' i j h = true := by decide

private lemma filter_d3DKind_card (k : Fin 10) :
    (Finset.univ.filter (fun p ↦ d3DKind p = k)).card =
      match k with
      | 0 => 546 | 1 => 3 | 2 => 24 | 3 => 12 | 4 => 6
      | 5 => 24 | 6 => 48 | 7 => 30 | 8 => 24 | 9 => 12 := by
  rw [Finset.card_filter]; simp only [Fintype.sum_prod_type]; fin_cases k <;> decide

private lemma mem_list_iff_d3DKind (k : Fin 10)
    (L : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3))
    (hNodup : L.Nodup) (hSub : ∀ p ∈ L, d3DKind p = k)
    (hCard : (Finset.univ.filter (fun p ↦ d3DKind p = k)).card ≤ L.length)
    (p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) : p ∈ L ↔ d3DKind p = k := by
  have hsub : L.toFinset ⊆ Finset.univ.filter (fun q ↦ d3DKind q = k) := by
    intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hSub q (List.mem_toFinset.mp hq)
  have heq : L.toFinset = Finset.univ.filter (fun q ↦ d3DKind q = k) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hNodup]; exact hCard)
  rw [← List.mem_toFinset, heq]; simp [Finset.mem_filter]

private lemma inAppendixBucket3D_eq_d3DKind (k : Fin 10)
    (p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    inAppendixBucket3D k p ↔ d3DKind p = k := by
  rcases fin10_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [inAppendixBucket3D_iff, Fin.reduceEq, ite_true, ite_false]
  · rw [oddIndexParity3D_eq_isOdd, d3DKind_eq_zero_iff]
  all_goals (refine mem_list_iff_d3DKind _ _ ?_ ?_ ?_ p <;> decide)

end ClassificationProofEngine

section AppendixComponentEqualities

/-- Appendix Group 1: all `3` entries in `appendixGroup1Indices3D` equal `d3D_1`. -/
theorem stiffnessD3D_appendix_group1 (kBarEta kBarTau L : ℝ) {a b c' i j h : Fin 3}
    (hp : (a, b, c', i, j, h) ∈ appendixGroup1Indices3D) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_1 kBarEta kBarTau L := by
  rw [stiffnessD3D_eq_bucketValue, (inAppendixBucket3D_eq_d3DKind 1 _).mp hp]; rfl

/-- Appendix Group 2: all `24` entries in `appendixGroup2Indices3D` equal `d3D_2` (with repaired
`212111` at `(1, 0, 1, 0, 0, 0)`). -/
theorem stiffnessD3D_appendix_group2 (kBarEta kBarTau L : ℝ) {a b c' i j h : Fin 3}
    (hp : (a, b, c', i, j, h) ∈ appendixGroup2Indices3D) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_2 kBarEta kBarTau L := by
  rw [stiffnessD3D_eq_bucketValue, (inAppendixBucket3D_eq_d3DKind 2 _).mp hp]; rfl

/-- Appendix Group 3: all `12` entries in `appendixGroup3Indices3D` equal `d3D_3`. -/
theorem stiffnessD3D_appendix_group3 (kBarEta kBarTau L : ℝ) {a b c' i j h : Fin 3}
    (hp : (a, b, c', i, j, h) ∈ appendixGroup3Indices3D) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_3 kBarEta kBarTau L := by
  rw [stiffnessD3D_eq_bucketValue, (inAppendixBucket3D_eq_d3DKind 3 _).mp hp]; rfl

/-- Appendix Group 4: all `6` entries in `appendixGroup4Indices3D` equal `d3D_4`. -/
theorem stiffnessD3D_appendix_group4 (kBarEta kBarTau L : ℝ) {a b c' i j h : Fin 3}
    (hp : (a, b, c', i, j, h) ∈ appendixGroup4Indices3D) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_4 kBarEta kBarTau L := by
  rw [stiffnessD3D_eq_bucketValue, (inAppendixBucket3D_eq_d3DKind 4 _).mp hp]; rfl

/-- Appendix Group 5 main branch: all `24` entries in `appendixGroup5MainIndices3D` equal
`d3D_5`. -/
theorem stiffnessD3D_appendix_group5_main (kBarEta kBarTau L : ℝ) {a b c' i j h : Fin 3}
    (hp : (a, b, c', i, j, h) ∈ appendixGroup5MainIndices3D) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_5 kBarEta kBarTau L := by
  rw [stiffnessD3D_eq_bucketValue, (inAppendixBucket3D_eq_d3DKind 5 _).mp hp]; rfl

/-- Appendix Group 5 `(1 / 3) d₅` branch (sharp repair of printed `3 d₅`): all `48` entries
in `appendixGroup5ThirdIndices3D` equal `(1 / 3 : ℝ) * d3D_5`. -/
theorem stiffnessD3D_appendix_group5_third (kBarEta kBarTau L : ℝ) {a b c' i j h : Fin 3}
    (hp : (a, b, c', i, j, h) ∈ appendixGroup5ThirdIndices3D) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = (1 / 3 : ℝ) * d3D_5 kBarEta kBarTau L := by
  rw [stiffnessD3D_eq_bucketValue, (inAppendixBucket3D_eq_d3DKind 6 _).mp hp]; rfl

/-- Appendix Group 6 main branch: all `30` entries in `appendixGroup6MainIndices3D` equal
`d3D_6`. -/
theorem stiffnessD3D_appendix_group6_main (kBarEta kBarTau L : ℝ) {a b c' i j h : Fin 3}
    (hp : (a, b, c', i, j, h) ∈ appendixGroup6MainIndices3D) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_6 kBarEta kBarTau L := by
  rw [stiffnessD3D_eq_bucketValue, (inAppendixBucket3D_eq_d3DKind 7 _).mp hp]; rfl

/-- Appendix Group 6 `3 d₆` branch: all `24` entries in `appendixGroup6TripleIndices3D` equal
`3 * d3D_6`. -/
theorem stiffnessD3D_appendix_group6_triple (kBarEta kBarTau L : ℝ) {a b c' i j h : Fin 3}
    (hp : (a, b, c', i, j, h) ∈ appendixGroup6TripleIndices3D) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = 3 * d3D_6 kBarEta kBarTau L := by
  rw [stiffnessD3D_eq_bucketValue, (inAppendixBucket3D_eq_d3DKind 8 _).mp hp]; rfl

/-- Appendix Group 7: all `12` entries in `appendixGroup7Indices3D` equal `d3D_7`. -/
theorem stiffnessD3D_appendix_group7 (kBarEta kBarTau L : ℝ) {a b c' i j h : Fin 3}
    (hp : (a, b, c', i, j, h) ∈ appendixGroup7Indices3D) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_7 kBarEta kBarTau L := by
  rw [stiffnessD3D_eq_bucketValue, (inAppendixBucket3D_eq_d3DKind 9 _).mp hp]; rfl

end AppendixComponentEqualities

section CompleteClassificationAndErrata

/-- All `546` odd-parity components of `stiffnessD3D` vanish identically. -/
theorem stiffnessD3D_zero_of_oddIndexParity3D (kBarEta kBarTau L : ℝ)
    {a b c' i j h : Fin 3} (hodd : oddIndexParity3D a b c' i j h) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = 0 := by
  have hk : d3DKind (a, b, c', i, j, h) = 0 :=
    (d3DKind_eq_zero_iff a b c' i j h).mpr ((oddIndexParity3D_eq_isOdd a b c' i j h).mp hodd)
  rw [stiffnessD3D_eq_bucketValue, hk]; rfl

/-- Complete `729`-entry partition and value classification of `stiffnessD3D`: every 6-tuple
belongs to a unique bucket `k : Fin 10` with the corresponding Appendix scalar value. -/
theorem stiffnessD3D_all_729_classification (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 3) :
    ∃! k : Fin 10, inAppendixBucket3D k (a, b, c', i, j, h) ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h =
        appendixBucketValue3D k kBarEta kBarTau L := by
  refine ⟨d3DKind (a, b, c', i, j, h),
    ⟨(inAppendixBucket3D_eq_d3DKind _ _).mpr rfl, stiffnessD3D_eq_bucketValue _ _ _ _ _ _ _ _ _⟩,
    fun k ⟨hk, _⟩ ↦ ((inAppendixBucket3D_eq_d3DKind k (a, b, c', i, j, h)).mp hk).symm⟩

/-- Explicit 10-way disjunction classifying every 6-tuple `(a, b, c', i, j, h) : Fin 3^6` into the
odd-parity zero set or one of the 9 Appendix nonzero index lists. -/
theorem stiffnessD3D_all_729_cases (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 3) :
    (oddIndexParity3D a b c' i j h ∧ stiffnessD3D kBarEta kBarTau L a b c' i j h = 0) ∨
    ((a, b, c', i, j, h) ∈ appendixGroup1Indices3D ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_1 kBarEta kBarTau L) ∨
    ((a, b, c', i, j, h) ∈ appendixGroup2Indices3D ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_2 kBarEta kBarTau L) ∨
    ((a, b, c', i, j, h) ∈ appendixGroup3Indices3D ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_3 kBarEta kBarTau L) ∨
    ((a, b, c', i, j, h) ∈ appendixGroup4Indices3D ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_4 kBarEta kBarTau L) ∨
    ((a, b, c', i, j, h) ∈ appendixGroup5MainIndices3D ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_5 kBarEta kBarTau L) ∨
    ((a, b, c', i, j, h) ∈ appendixGroup5ThirdIndices3D ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h = (1 / 3 : ℝ) * d3D_5 kBarEta kBarTau L) ∨
    ((a, b, c', i, j, h) ∈ appendixGroup6MainIndices3D ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_6 kBarEta kBarTau L) ∨
    ((a, b, c', i, j, h) ∈ appendixGroup6TripleIndices3D ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h = 3 * d3D_6 kBarEta kBarTau L) ∨
    ((a, b, c', i, j, h) ∈ appendixGroup7Indices3D ∧
      stiffnessD3D kBarEta kBarTau L a b c' i j h = d3D_7 kBarEta kBarTau L) := by
  obtain ⟨k, ⟨hk, hv⟩, _⟩ := stiffnessD3D_all_729_classification kBarEta kBarTau L a b c' i j h
  rcases fin10_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [inAppendixBucket3D_iff, appendixBucketValue3D_apply, Fin.reduceEq, ite_true,
      ite_false] at hk hv <;>
    simp only [hk, hv, and_self, true_or, or_true]

/-- Pairwise disjointness of the `10` Appendix buckets over `Fin 3^6`. -/
theorem appendix3D_buckets_disjoint {k₁ k₂ : Fin 10} (hne : k₁ ≠ k₂)
    (p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    ¬ (inAppendixBucket3D k₁ p ∧ inAppendixBucket3D k₂ p) := by
  rintro ⟨h₁, h₂⟩; rw [inAppendixBucket3D_eq_d3DKind] at h₁ h₂; exact hne (h₁.symm.trans h₂)

/-- Exact cardinalities of all `10` disjoint Appendix buckets (`546` zero + `183` nonzero =
`729`). -/
theorem appendix3D_bucket_cards :
    (Finset.univ.filter (fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 ↦
      oddIndexParity3D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)).card = 546 ∧
    appendixGroup1Indices3D.Nodup ∧ appendixGroup1Indices3D.length = 3 ∧
    appendixGroup2Indices3D.Nodup ∧ appendixGroup2Indices3D.length = 24 ∧
    appendixGroup3Indices3D.Nodup ∧ appendixGroup3Indices3D.length = 12 ∧
    appendixGroup4Indices3D.Nodup ∧ appendixGroup4Indices3D.length = 6 ∧
    appendixGroup5MainIndices3D.Nodup ∧ appendixGroup5MainIndices3D.length = 24 ∧
    appendixGroup5ThirdIndices3D.Nodup ∧ appendixGroup5ThirdIndices3D.length = 48 ∧
    appendixGroup6MainIndices3D.Nodup ∧ appendixGroup6MainIndices3D.length = 30 ∧
    appendixGroup6TripleIndices3D.Nodup ∧ appendixGroup6TripleIndices3D.length = 24 ∧
    appendixGroup7Indices3D.Nodup ∧ appendixGroup7Indices3D.length = 12 ∧
    (3 + 24 + 12 + 6 + 24 + 48 + 30 + 24 + 12 : ℕ) = 183 ∧
    (546 + 183 : ℕ) = Fintype.card (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) := by
  have h0 : (Finset.univ.filter (fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 ↦
      oddIndexParity3D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)).card = 546 := by
    have heq : (Finset.univ.filter (fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 ↦
        oddIndexParity3D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)) =
        Finset.univ.filter (fun p ↦ d3DKind p = 0) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact inAppendixBucket3D_eq_d3DKind 0 p
    rw [heq]; exact filter_d3DKind_card 0
  refine ⟨h0, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, rfl,
    by simp only [Fintype.card_prod, Fintype.card_fin]⟩

/-- Erratum 4 disproof: printed `\mathbb{D}_{212222}` (`(1, 0, 1, 1, 1, 1)`) vanishes by odd
index parity and disagrees with `d3D_2` at `(5, 1, 1)`, whereas repaired `\mathbb{D}_{212111}`
(`(1, 0, 1, 0, 0, 0)`) equals `d3D_2`. -/
theorem erratum_stiffnessD3D_212222_ne :
    stiffnessD3D 5 1 1 1 0 1 1 1 1 = 0 ∧
      stiffnessD3D 5 1 1 1 0 1 1 1 1 ≠ d3D_2 5 1 1 ∧
      stiffnessD3D 5 1 1 1 0 1 0 0 0 = d3D_2 5 1 1 := by
  have hz : stiffnessD3D 5 1 1 1 0 1 1 1 1 = 0 :=
    stiffnessD3D_zero_of_oddIndexParity3D 5 1 1 (by decide)
  have hne : stiffnessD3D 5 1 1 1 0 1 1 1 1 ≠ d3D_2 5 1 1 := by
    rw [hz, d3D_2_apply]; norm_num
  exact ⟨hz, hne, stiffnessD3D_appendix_group2 5 1 1 (by decide)⟩

/-- Erratum 5 disproof: printed `3 d₅ = \mathbb{D}_{112233}` fails at `(5, 1, 1)`, whereas the
sharp repair `(1 / 3 : ℝ) * d3D_5 = \mathbb{D}_{112233}` holds. -/
theorem erratum_stiffnessD3D_three_d5_ne :
    3 * d3D_5 5 1 1 ≠ stiffnessD3D 5 1 1 0 0 1 1 2 2 ∧
      (1 / 3 : ℝ) * d3D_5 5 1 1 = stiffnessD3D 5 1 1 0 0 1 1 2 2 := by
  have h1 : stiffnessD3D 5 1 1 0 0 1 1 2 2 = (1 / 3 : ℝ) * d3D_5 5 1 1 :=
    stiffnessD3D_appendix_group5_third 5 1 1 (by decide)
  refine ⟨?_, h1.symm⟩
  rw [h1, d3D_5_apply]; norm_num

/-- Non-vacuity witness for the 3D Appendix at `(kBarEta, kBarTau, L) = (5, 1, 1)`: all `7`
group constants are nonzero, all `729` entries match the classification, and the 3D Lamé and
Young parameters are strictly positive. -/
theorem nonvacuity_appendix3D :
    0 < lameLambda3D 5 1 1 ∧ 0 < lameMu3D 5 1 1 ∧ 0 < young3D 5 1 1 ∧
      0 < poisson3D 5 1 1 ∧ poisson3D 5 1 1 < 1 / 2 ∧
      d3D_1 5 1 1 ≠ 0 ∧ d3D_2 5 1 1 ≠ 0 ∧ d3D_3 5 1 1 ≠ 0 ∧ d3D_4 5 1 1 ≠ 0 ∧
      d3D_5 5 1 1 ≠ 0 ∧ d3D_6 5 1 1 ≠ 0 ∧ d3D_7 5 1 1 ≠ 0 ∧
      (∀ a b c' i j h : Fin 3, ∃! k : Fin 10, inAppendixBucket3D k (a, b, c', i, j, h) ∧
        stiffnessD3D 5 1 1 a b c' i j h = appendixBucketValue3D k 5 1 1) := by
  obtain ⟨hl, hm, hy, hn1, hn2, _, _, _⟩ := nonvacuity_isotropic3D
  refine ⟨hl, hm, hy, hn1, hn2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    stiffnessD3D_all_729_classification 5 1 1⟩ <;>
    simp only [d3D_1_apply, d3D_2_apply, d3D_3_apply, d3D_4_apply, d3D_5_apply, d3D_6_apply,
      d3D_7_apply] <;> norm_num

end CompleteClassificationAndErrata

end Papers.arxiv_2506_14932
