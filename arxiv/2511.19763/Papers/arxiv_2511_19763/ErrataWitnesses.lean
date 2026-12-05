module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bat-Od Battseren, Bayarmagnai Gombodorj, "A quadratic form of $p=3k+1$ primes", arXiv:2511.19763
(dated 2025-11-24), https://arxiv.org/abs/2511.19763. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2511_19763.TripleAction

/-!
# Literal Formula Discrepancies and Concrete Witness Counterexamples

This module transcribes the literal printed formulas for the ten-region partition
$S_1, \dots, S_{10}$ and the piecewise map $g$ from Section 2 of Bat-Od Battseren and
Bayarmagnai Gombodorj, *A quadratic form of $p = 3k + 1$ primes* (`arXiv:2511.19763`,
`prime_numbers_in_a_quadratic_form.tex`, lines 105–135), and proves
concrete counterexample witnesses on genuine elements of `TripleSet p` satisfying all standing
hypotheses `p.Prime`, `3 < p`, and `p % 3 = 1` for the four typographical formula discrepancies
repaired in `Matrices` and `TripleAction`.

## Main declarations

- `Papers.arxiv_2511_19763.literalInPart`, `Papers.arxiv_2511_19763.literalInPart_def`,
  `Papers.arxiv_2511_19763.instDecidableLiteralInPart`
- `Papers.arxiv_2511_19763.literalG4`, `Papers.arxiv_2511_19763.literalG4_def`
- `Papers.arxiv_2511_19763.literalG8`, `Papers.arxiv_2511_19763.literalG8_def`
- `Papers.arxiv_2511_19763.literal_S3_empty`,
  `Papers.arxiv_2511_19763.erratum_S3_partition_gap_witness`
- `Papers.arxiv_2511_19763.erratum_S8_overlap_witness`
- `Papers.arxiv_2511_19763.erratum_g_S4_witness`
- `Papers.arxiv_2511_19763.erratum_g_S8_witness`

## Source correspondence

- `prime_numbers_in_a_quadratic_form.tex`, Section 2 (lines 105–135):
  - Literal partition $S_1, \dots, S_{10}$ (lines 110–120): `literalInPart`.
  - Literal branch formula for $g|_{S_4}$ (line 127): `literalG4`.
  - Literal branch formula for $g|_{S_8}$ (line 131): `literalG8`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19763

/-- Exact literal transcription of the ten-region inequalities `S₁, …, S₁₀` (indexed by `0, …, 9`)
from lines 110–120 of the source TeX, including `5 * (3 * x - 4 * z)` at index `2` (`S₃`) and
`6 * x ≤ 6 * y` at index `7` (`S₈`). -/
def literalInPart (i : Fin 10) (v : ℤ × ℤ × ℤ) : Prop :=
  let x := v.1
  let y := v.2.1
  let z := v.2.2
  match i.1 with
  | 0 => 6 * x ≤ y - 3 * z
  | 1 => 5 * (y - 3 * z) < 30 * x ∧ 30 * x ≤ 6 * (y - 2 * z)
  | 2 => 12 * (y - 2 * z) < 60 * x ∧ 60 * x ≤ 5 * (3 * x - 4 * z)
  | 3 => 7 * (3 * y - 4 * z) < 84 * x ∧ 84 * x ≤ 24 * (y - z)
  | 4 => 24 * (y - z) < 84 * x ∧ 84 * x ≤ 7 * (4 * y - 3 * z)
  | 5 => 5 * (4 * y - 3 * z) < 60 * x ∧ 60 * x ≤ 12 * (2 * y - z)
  | 6 => 6 * (2 * y - z) < 30 * x ∧ 30 * x ≤ 5 * (3 * y - z)
  | 7 => 3 * y - z < 6 * x ∧ 6 * x ≤ 6 * y
  | 8 => y < x
  | _ => y = x

/-- Definitional characterization of `literalInPart`. -/
theorem literalInPart_def (i : Fin 10) (v : ℤ × ℤ × ℤ) :
    literalInPart i v ↔
      match i.1 with
      | 0 => 6 * v.1 ≤ v.2.1 - 3 * v.2.2
      | 1 => 5 * (v.2.1 - 3 * v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 6 * (v.2.1 - 2 * v.2.2)
      | 2 => 12 * (v.2.1 - 2 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 5 * (3 * v.1 - 4 * v.2.2)
      | 3 => 7 * (3 * v.2.1 - 4 * v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 24 * (v.2.1 - v.2.2)
      | 4 => 24 * (v.2.1 - v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 7 * (4 * v.2.1 - 3 * v.2.2)
      | 5 => 5 * (4 * v.2.1 - 3 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 12 * (2 * v.2.1 - v.2.2)
      | 6 => 6 * (2 * v.2.1 - v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 5 * (3 * v.2.1 - v.2.2)
      | 7 => 3 * v.2.1 - v.2.2 < 6 * v.1 ∧ 6 * v.1 ≤ 6 * v.2.1
      | 8 => v.2.1 < v.1
      | _ => v.2.1 = v.1 := Iff.rfl

@[simp] theorem literalInPart_zero (v : ℤ × ℤ × ℤ) :
    literalInPart 0 v ↔ 6 * v.1 ≤ v.2.1 - 3 * v.2.2 := Iff.rfl

@[simp] theorem literalInPart_one (v : ℤ × ℤ × ℤ) :
    literalInPart 1 v ↔
      5 * (v.2.1 - 3 * v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 6 * (v.2.1 - 2 * v.2.2) := Iff.rfl

@[simp] theorem literalInPart_two (v : ℤ × ℤ × ℤ) :
    literalInPart 2 v ↔
      12 * (v.2.1 - 2 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 5 * (3 * v.1 - 4 * v.2.2) := Iff.rfl

@[simp] theorem literalInPart_three (v : ℤ × ℤ × ℤ) :
    literalInPart 3 v ↔
      7 * (3 * v.2.1 - 4 * v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 24 * (v.2.1 - v.2.2) := Iff.rfl

@[simp] theorem literalInPart_four (v : ℤ × ℤ × ℤ) :
    literalInPart 4 v ↔
      24 * (v.2.1 - v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 7 * (4 * v.2.1 - 3 * v.2.2) := Iff.rfl

@[simp] theorem literalInPart_five (v : ℤ × ℤ × ℤ) :
    literalInPart 5 v ↔
      5 * (4 * v.2.1 - 3 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 12 * (2 * v.2.1 - v.2.2) := Iff.rfl

@[simp] theorem literalInPart_six (v : ℤ × ℤ × ℤ) :
    literalInPart 6 v ↔
      6 * (2 * v.2.1 - v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 5 * (3 * v.2.1 - v.2.2) := Iff.rfl

@[simp] theorem literalInPart_seven (v : ℤ × ℤ × ℤ) :
    literalInPart 7 v ↔ 3 * v.2.1 - v.2.2 < 6 * v.1 ∧ 6 * v.1 ≤ 6 * v.2.1 := Iff.rfl

@[simp] theorem literalInPart_eight (v : ℤ × ℤ × ℤ) :
    literalInPart 8 v ↔ v.2.1 < v.1 := Iff.rfl

@[simp] theorem literalInPart_nine (v : ℤ × ℤ × ℤ) :
    literalInPart 9 v ↔ v.2.1 = v.1 := Iff.rfl

/-- Decidability of `literalInPart i v`. -/
instance instDecidableLiteralInPart (i : Fin 10) (v : ℤ × ℤ × ℤ) : Decidable (literalInPart i v) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Decidable (6 * v.1 ≤ v.2.1 - 3 * v.2.2))
  | ⟨1, _⟩ => inferInstanceAs
      (Decidable (5 * (v.2.1 - 3 * v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 6 * (v.2.1 - 2 * v.2.2)))
  | ⟨2, _⟩ => inferInstanceAs
      (Decidable (12 * (v.2.1 - 2 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 5 * (3 * v.1 - 4 * v.2.2)))
  | ⟨3, _⟩ => inferInstanceAs
      (Decidable (7 * (3 * v.2.1 - 4 * v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 24 * (v.2.1 - v.2.2)))
  | ⟨4, _⟩ => inferInstanceAs
      (Decidable (24 * (v.2.1 - v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 7 * (4 * v.2.1 - 3 * v.2.2)))
  | ⟨5, _⟩ => inferInstanceAs
      (Decidable (5 * (4 * v.2.1 - 3 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 12 * (2 * v.2.1 - v.2.2)))
  | ⟨6, _⟩ => inferInstanceAs
      (Decidable (6 * (2 * v.2.1 - v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 5 * (3 * v.2.1 - v.2.2)))
  | ⟨7, _⟩ => inferInstanceAs
      (Decidable (3 * v.2.1 - v.2.2 < 6 * v.1 ∧ 6 * v.1 ≤ 6 * v.2.1))
  | ⟨8, _⟩ => inferInstanceAs (Decidable (v.2.1 < v.1))
  | ⟨9, _⟩ => inferInstanceAs (Decidable (v.2.1 = v.1))
  | ⟨n + 10, hn⟩ => absurd hn (by omega)

/-- Exact literal branch formula printed for `g|_{S₄}` on line 127 of the source TeX:
`(-7x + 2 - 2z, -12x + 4y - 3z, 12x - 3y + 4z)`. -/
def literalG4 (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-7 * v.1 + 2 - 2 * v.2.2, -12 * v.1 + 4 * v.2.1 - 3 * v.2.2, 12 * v.1 - 3 * v.2.1 + 4 * v.2.2)

/-- Definitional formula for `literalG4`. -/
theorem literalG4_def (v : ℤ × ℤ × ℤ) :
    literalG4 v =
      (-7 * v.1 + 2 - 2 * v.2.2, -12 * v.1 + 4 * v.2.1 - 3 * v.2.2,
        12 * v.1 - 3 * v.2.1 + 4 * v.2.2) := rfl

/-- Exact literal branch formula printed for `g|_{S₈}` on line 131 of the source TeX:
`(-x + y, y, 6x - 3y - z)`. -/
def literalG8 (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-v.1 + v.2.1, v.2.1, 6 * v.1 - 3 * v.2.1 - v.2.2)

/-- Definitional formula for `literalG8`. -/
theorem literalG8_def (v : ℤ × ℤ × ℤ) :
    literalG8 v = (-v.1 + v.2.1, v.2.1, 6 * v.1 - 3 * v.2.1 - v.2.2) := rfl

/-- The literal `S₃` inequality `60 * x ≤ 5 * (3 * x - 4 * z)` is unsatisfiable whenever
`0 < x` and `0 < z`. -/
theorem literal_S3_empty {v : ℤ × ℤ × ℤ} (hx : 0 < v.1) (hz : 0 < v.2.2) :
    ¬ literalInPart 2 v := by
  rw [literalInPart_two]
  omega

/-- Statement discrepancy witness for literal `S₃`: for the prime `19 ≡ 1 [MOD 3]`,
`(1, 8, 2) ∈ TripleSet 19` lies in the repaired region `inPart 2`, yet satisfies none of the ten
literal region inequalities `literalInPart i`. -/
theorem erratum_S3_partition_gap_witness :
    Nat.Prime 19 ∧ 3 < 19 ∧ 19 % 3 = 1 ∧ (1, 8, 2) ∈ TripleSet 19 ∧
      inPart 2 (toIntTriple (1, 8, 2)) ∧
      ∀ i : Fin 10, ¬ literalInPart i (toIntTriple (1, 8, 2)) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [mem_tripleSet]
    decide
  · rw [toIntTriple_def, inPart_two]
    decide
  · rw [toIntTriple_def]
    decide

/-- Statement discrepancy witness for literal `S₈`: for the prime `7 ≡ 1 [MOD 3]`,
`(1, 1, 4) ∈ TripleSet 7` satisfies both `literalInPart 7` and `literalInPart 9`, and `applyMatT 7`
sends `(1, 1, 4)` to `(0, 1, 7) ∉ TripleSet 7`. -/
theorem erratum_S8_overlap_witness :
    Nat.Prime 7 ∧ 3 < 7 ∧ 7 % 3 = 1 ∧ (1, 1, 4) ∈ TripleSet 7 ∧
      literalInPart 7 (toIntTriple (1, 1, 4)) ∧ literalInPart 9 (toIntTriple (1, 1, 4)) ∧
      applyMatT 7 (toIntTriple (1, 1, 4)) = (0, 1, 7) ∧
      (applyMatT 7 (toIntTriple (1, 1, 4))).1 ≤ 0 ∧
      ∀ w ∈ TripleSet 7, toIntTriple w ≠ applyMatT 7 (toIntTriple (1, 1, 4)) := by
  have hT : applyMatT 7 (toIntTriple (1, 1, 4)) = (0, 1, 7) := by
    rw [toIntTriple_def, applyMatT_seven]
    rfl
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, hT, ?_, ?_⟩
  · rw [mem_tripleSet]
    decide
  · rw [toIntTriple_def, literalInPart_seven]
    decide
  · rw [toIntTriple_def, literalInPart_nine]
  · rw [hT]
  · intro w hw heq
    rw [hT, toIntTriple_def] at heq
    rw [mem_tripleSet] at hw
    have h1 := congrArg Prod.fst heq
    omega

/-- Statement discrepancy witness for literal `g|_{S₄}`: for the prime `163 ≡ 1 [MOD 3]`,
`(1, 16, 10) ∈ TripleSet 163` lies in `inPart 3`, `literalG4` maps it to `(-25, 22, 4)` with
first coordinate `≤ 0` and quadratic form value `≠ 163`, whereas `applyMatT 3` maps it to
`(5, 22, 4) ∈ TripleSet 163` inside `inPart 3`. -/
theorem erratum_g_S4_witness :
    Nat.Prime 163 ∧ 3 < 163 ∧ 163 % 3 = 1 ∧ (1, 16, 10) ∈ TripleSet 163 ∧
      inPart 3 (toIntTriple (1, 16, 10)) ∧
      literalG4 (toIntTriple (1, 16, 10)) = (-25, 22, 4) ∧
      quadForm3 (literalG4 (toIntTriple (1, 16, 10))) ≠ 163 ∧
      (literalG4 (toIntTriple (1, 16, 10))).1 ≤ 0 ∧
      applyMatT 3 (toIntTriple (1, 16, 10)) = (5, 22, 4) ∧
      (5, 22, 4) ∈ TripleSet 163 ∧ inPart 3 (toIntTriple (5, 22, 4)) := by
  have hG4 : literalG4 (toIntTriple (1, 16, 10)) = (-25, 22, 4) := by
    rw [toIntTriple_def, literalG4_def]
    rfl
  refine ⟨by decide, by decide, by decide, ?_, ?_, hG4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_tripleSet]
    decide
  · rw [toIntTriple_def, inPart_three]
    decide
  · rw [hG4, quadForm3_def]
    decide
  · rw [hG4]
    decide
  · rw [toIntTriple_def, applyMatT_three]
    rfl
  · rw [mem_tripleSet]
    decide
  · rw [toIntTriple_def, inPart_three]
    decide

/-- Statement discrepancy witness for literal `g|_{S₈}`: for the prime `7 ≡ 1 [MOD 3]`,
`(1, 2, 2) ∈ TripleSet 7` lies in `inPart 7`, `literalG8` maps it to `(1, 2, -2)` with
third coordinate `≤ 0` and quadratic form value `≠ 7`, whereas `applyMatT 7` fixes `(1, 2, 2)`. -/
theorem erratum_g_S8_witness :
    Nat.Prime 7 ∧ 3 < 7 ∧ 7 % 3 = 1 ∧ (1, 2, 2) ∈ TripleSet 7 ∧
      inPart 7 (toIntTriple (1, 2, 2)) ∧
      literalG8 (toIntTriple (1, 2, 2)) = (1, 2, -2) ∧
      quadForm3 (literalG8 (toIntTriple (1, 2, 2))) ≠ 7 ∧
      (literalG8 (toIntTriple (1, 2, 2))).2.2 ≤ 0 ∧
      applyMatT 7 (toIntTriple (1, 2, 2)) = (1, 2, 2) := by
  have hG8 : literalG8 (toIntTriple (1, 2, 2)) = (1, 2, -2) := by
    rw [toIntTriple_def, literalG8_def]
    rfl
  refine ⟨by decide, by decide, by decide, ?_, ?_, hG8, ?_, ?_, ?_⟩
  · rw [mem_tripleSet]
    decide
  · rw [toIntTriple_def, inPart_seven]
    decide
  · rw [hG8, quadForm3_def]
    decide
  · rw [hG8]
    decide
  · rw [toIntTriple_def, applyMatT_seven]
    rfl

end Papers.arxiv_2511_19763
