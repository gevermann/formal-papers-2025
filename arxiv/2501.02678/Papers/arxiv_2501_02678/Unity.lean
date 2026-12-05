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

public import PaperLib.Algebra.Semiring.MNSeminearring.Unity
public import Papers.arxiv_2501_02678.DefsAndExamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.4 Seminearrings with Unity and Invertible Elements (`arXiv:2501.02678v1`)

This module anchors Section 3.4 of M. S. L. Liedokto, *Structures of $(m,n)$-seminearring*
(`arXiv:2501.02678v1`, `main.tex`, lines 205–305), connecting the
general theorems in `PaperLib.Algebra.MNSeminearring.Unity` with compiling counterexamples to
the unguarded unary case (`n = 1`) and non-uniqueness of unities (`n = 3`), and a concrete
non-degenerate intended-domain witness on `ex33Seminearring` (`ℝ × ℝ`):
- Definition of unity (`g`-identity, lines 206–212): `MNSeminearring.IsUnity`,
  `MNSeminearring.HasUnity`.
- Unity insertion invariance (lines 214–227): `MNSeminearring.IsUnity.mul_insertAt_eq`.
- Ideal containing unity equals the whole seminearring (lines 228–233):
  `MNSeminearring.IsUnity.ideal_eq_univ_of_mem` (with exact sharp bound `2 ≤ n`) and
  `erratum_ideal_unity_unary_false` (compiling counterexample on `(ℤ, +, id)` for `n = 1`, where
  `{x : ℤ | 1 ≤ x}` is a `(2, 1)`-ideal containing unity `1` yet not equal to `Set.univ`).
- Invertible elements and `g`-inverse (`\mathcal{I}(R)`, lines 234–237):
  `MNSeminearring.IsInverse`, `MNSeminearring.IsInvertible`, `MNSeminearring.invertibleSet`.
- Boundary cancellation (`\label{xx-1}`, lines 238–270):
  `MNSeminearring.IsUnity.mul_consTwo_eq_snocTwo_one` (`g(x, x⁻¹, a) = g(x⁻¹, x, a) =
  g(a, x, x⁻¹) = g(a, x⁻¹, x) = g(a, 1, 1)` for `2 ≤ n`).
- Closure of invertible elements under `S.mul` (lines 272–305):
  `MNSeminearring.IsUnity.isInverse_mul_rev` and `MNSeminearring.IsUnity.isInvertible_mul` (for
  `2 ≤ n`).
- Non-degenerate `ex33Seminearring` unity & invertible-element witnesses (`ex33_isUnity_oneZero`,
  `ex33_isInverse_pair`, `ex33_invertible_witness`).

## Main declarations

- `Papers.arxiv_2501_02678.intUnarySeminearring`,
  `Papers.arxiv_2501_02678.intUnarySeminearring_isUnity_one`,
  `Papers.arxiv_2501_02678.erratum_ideal_unity_unary_false`:
  compiling `n = 1` counterexample on `(ℤ, +, id)` with ideal `{k : ℤ | 1 ≤ k}`.
- `Papers.arxiv_2501_02678.intTernarySeminearring_distinct_unities`:
  explicit witness showing `1 ≠ -1` are both unities of `(ℤ, +, abc)`.
- `Papers.arxiv_2501_02678.ex33_isUnity_oneZero`, `Papers.arxiv_2501_02678.ex33_isInverse_pair`,
  `Papers.arxiv_2501_02678.ex33_invertible_witness`:
  explicit unity `(1, 0)` and explicit `g`-inverse `(a⁻¹, -b * a⁻¹)` on `ex33Seminearring`
  (`ℝ × ℝ`).

## Source correspondence

- `main.tex` (`arXiv:2501.02678v1`,
  `\subsection{(m,n)-seminearring with unity}`, lines 205–305):
  - Lines 206–212: `MNSeminearring.IsUnity`, `MNSeminearring.HasUnity`.
  - Lines 214–227: `MNSeminearring.IsUnity.mul_insertAt_eq`.
  - Lines 228–233: `MNSeminearring.IsUnity.ideal_eq_univ_of_mem` (sharp guard `2 ≤ n`; `n = 1`
    disproved in `erratum_ideal_unity_unary_false`).
  - Lines 234–237: `MNSeminearring.IsInverse`, `MNSeminearring.IsInvertible`,
    `MNSeminearring.invertibleSet`, `MNSeminearring.IsUnity.isInverse_unique`.
  - Lines 238–270: `MNSeminearring.IsUnity.mul_consTwo_eq_snocTwo_one`.
  - Lines 272–305: `MNSeminearring.IsUnity.isInvertible_mul`,
    `MNSeminearring.IsUnity.isInverse_mul_rev`.

## Formalization Notes

See `README.md#formalization-notes` for:
- The omitted `n ≥ 2` restriction in Section 3.4's ideal-containing-unity theorem (lines 228–233),
  refuted at `n = 1` by `erratum_ideal_unity_unary_false`.
- Non-uniqueness of unities when `n ≥ 3` (`(ℤ, +, abc)` witness
  `intTernarySeminearring_distinct_unities`), requiring `IsInverse`, `IsInvertible`, and
  `invertibleSet` to be indexed by the chosen unity.
-/

@[expose] public section

namespace Papers.arxiv_2501_02678

open PaperLib
open PaperLib.MNSeminearring

section WitnessesAndCounterexamples

/-- Canonical `(2, 1)`-seminearring `(ℤ, +, id)` constructed from the ring `ℤ`. -/
def intUnarySeminearring : LeftMNSeminearring ℤ 2 1 :=
  MNSeminearring.ofSemiring ℤ 2 1 0

/-- `1 : ℤ` is a unity of `(ℤ, +, id)`. -/
theorem intUnarySeminearring_isUnity_one :
    intUnarySeminearring.IsUnity 1 := by
  intro a i
  fin_cases i
  have h : (MNSeminearring.ofSemiring ℤ 2 1 0).mul (PolyadicOp.constAt 1 0 a) = a := by
    rw [ofSemiring_mul_eq_prod, Fin.prod_univ_one, PolyadicOp.constAt_self]
  exact h

/-- The set of positive integers `{k : ℤ | 1 ≤ k}` is a `(2, 1)`-ideal of `intUnarySeminearring`
containing unity `1`, yet `{k : ℤ | 1 ≤ k} ≠ Set.univ`. -/
theorem erratum_ideal_unity_unary_false :
    ∃ (S : LeftMNSeminearring ℤ 2 1) (e : ℤ) (I : Set ℤ),
      S.IsUnity e ∧ S.IsIdeal I ∧ e ∈ I ∧ I ≠ Set.univ := by
  refine ⟨intUnarySeminearring, 1, {k : ℤ | 1 ≤ k}, intUnarySeminearring_isUnity_one, ?_, ?_, ?_⟩
  · rw [intUnarySeminearring.isIdeal_iff_add_and_absorb ⟨1, by norm_num⟩]
    constructor
    · intro a ha
      have h0 : 1 ≤ a 0 := ha 0
      have h1 : 1 ≤ a 1 := ha 1
      have hadd : intUnarySeminearring.add a = a 0 + a 1 := by
        change (MNSeminearring.ofSemiring ℤ 2 1 0).add a = a 0 + a 1
        rw [ofSemiring_add, Fin.sum_univ_two]
      rw [hadd]
      change 1 ≤ a 0 + a 1
      omega
    · intro i b x hx
      fin_cases i
      have hmul : intUnarySeminearring.mul (PolyadicOp.replaceAt b 0 x) = x := by
        change (MNSeminearring.ofSemiring ℤ 2 1 0).mul (PolyadicOp.replaceAt b 0 x) = x
        rw [ofSemiring_mul_eq_prod, Fin.prod_univ_one, PolyadicOp.replaceAt_self]
      have hmem : intUnarySeminearring.mul (PolyadicOp.replaceAt b 0 x) ∈ {k : ℤ | 1 ≤ k} := by
        rwa [hmul]
      exact hmem
  · change (1 : ℤ) ≤ 1
    exact le_rfl
  · intro heq
    have h0 : (0 : ℤ) ∈ ({k : ℤ | 1 ≤ k} : Set ℤ) := by
      rw [heq]
      trivial
    change (1 : ℤ) ≤ 0 at h0
    omega

/-- In the ternary ring-induced `(2, 3)`-seminearring `(ℤ, +, abc)`, both `1` and `-1` are
unities, showing that unities are in general not unique when `n ≥ 3`. -/
theorem intTernarySeminearring_distinct_unities :
    (MNSeminearring.ofSemiring ℤ 2 3 2).IsUnity 1 ∧
    (MNSeminearring.ofSemiring ℤ 2 3 2).IsUnity (-1) ∧
    (1 : ℤ) ≠ -1 := by
  refine ⟨?_, ?_, by decide⟩
  · intro a i
    rw [ofSemiring_mul_eq_prod, Fin.prod_univ_three]
    fin_cases i <;> simp
  · intro a i
    rw [ofSemiring_mul_eq_prod, Fin.prod_univ_three]
    fin_cases i <;> simp

/-- In `ex33Seminearring` on `ℝ × ℝ`, `(1, 0)` is a unity. -/
theorem ex33_isUnity_oneZero : ex33Seminearring.IsUnity (1, 0) := by
  intro a i
  rw [ex33Seminearring_mul, ex33Mul_apply]
  fin_cases i
  · have h :
        ((PolyadicOp.constAt (1, 0) (0 : Fin 3) a 0).1 *
            (PolyadicOp.constAt (1, 0) (0 : Fin 3) a 1).1 *
            (PolyadicOp.constAt (1, 0) (0 : Fin 3) a 2).1,
         (PolyadicOp.constAt (1, 0) (0 : Fin 3) a 0).2 *
            (PolyadicOp.constAt (1, 0) (0 : Fin 3) a 1).1 *
            (PolyadicOp.constAt (1, 0) (0 : Fin 3) a 2).1 +
          (PolyadicOp.constAt (1, 0) (0 : Fin 3) a 1).2 *
            (PolyadicOp.constAt (1, 0) (0 : Fin 3) a 2).1 +
          (PolyadicOp.constAt (1, 0) (0 : Fin 3) a 2).2) = a := by
      simp
    exact h
  · have h :
        ((PolyadicOp.constAt (1, 0) (1 : Fin 3) a 0).1 *
            (PolyadicOp.constAt (1, 0) (1 : Fin 3) a 1).1 *
            (PolyadicOp.constAt (1, 0) (1 : Fin 3) a 2).1,
         (PolyadicOp.constAt (1, 0) (1 : Fin 3) a 0).2 *
            (PolyadicOp.constAt (1, 0) (1 : Fin 3) a 1).1 *
            (PolyadicOp.constAt (1, 0) (1 : Fin 3) a 2).1 +
          (PolyadicOp.constAt (1, 0) (1 : Fin 3) a 1).2 *
            (PolyadicOp.constAt (1, 0) (1 : Fin 3) a 2).1 +
          (PolyadicOp.constAt (1, 0) (1 : Fin 3) a 2).2) = a := by
      simp
    exact h
  · have h :
        ((PolyadicOp.constAt (1, 0) (2 : Fin 3) a 0).1 *
            (PolyadicOp.constAt (1, 0) (2 : Fin 3) a 1).1 *
            (PolyadicOp.constAt (1, 0) (2 : Fin 3) a 2).1,
         (PolyadicOp.constAt (1, 0) (2 : Fin 3) a 0).2 *
            (PolyadicOp.constAt (1, 0) (2 : Fin 3) a 1).1 *
            (PolyadicOp.constAt (1, 0) (2 : Fin 3) a 2).1 +
          (PolyadicOp.constAt (1, 0) (2 : Fin 3) a 1).2 *
            (PolyadicOp.constAt (1, 0) (2 : Fin 3) a 2).1 +
          (PolyadicOp.constAt (1, 0) (2 : Fin 3) a 2).2) = a := by
      simp
    exact h

/-- In `ex33Seminearring`, an element `(a, b) ∈ ℝ × ℝ` with `a ≠ 0` has explicit `g`-inverse
`(a⁻¹, -b * a⁻¹)` with respect to unity `(1, 0)`. -/
theorem ex33_isInverse_pair {a b : ℝ} (ha : a ≠ 0) :
    ex33Seminearring.IsInverse (1, 0) (a, b) (a⁻¹, -b * a⁻¹) := by
  constructor
  · have h : ex33Seminearring.mul (PolyadicOp.pairConst (a, b) (a⁻¹, -b * a⁻¹) (1, 0)) =
        (a * a⁻¹ * 1, b * a⁻¹ * 1 + -b * a⁻¹ * 1 + 0) := by
      simp [ex33Seminearring_mul, ex33Mul_apply, PolyadicOp.pairConst_apply]
    rw [h]
    apply Prod.ext
    · dsimp; field_simp
    · dsimp; ring
  · have h : ex33Seminearring.mul (PolyadicOp.pairConst (a⁻¹, -b * a⁻¹) (a, b) (1, 0)) =
        (a⁻¹ * a * 1, -b * a⁻¹ * a * 1 + b * 1 + 0) := by
      simp [ex33Seminearring_mul, ex33Mul_apply, PolyadicOp.pairConst_apply]
    rw [h]
    apply Prod.ext
    · dsimp; field_simp
    · dsimp; field_simp; ring

/-- Non-degenerate intended-domain witness of `IsUnity.isInvertible_mul` and
`IsUnity.mul_consTwo_eq_snocTwo_one` in `ex33Seminearring` (`ℝ × ℝ`, a genuine non-semiring left
`(2, 3)`-seminearring). -/
theorem ex33_invertible_witness :
    let u : ℝ × ℝ := (2, 3)
    let v : ℝ × ℝ := (5, -1)
    let w : ℝ × ℝ := (-4, 7)
    u ∈ ex33Seminearring.invertibleSet (1, 0) ∧
    v ∈ ex33Seminearring.invertibleSet (1, 0) ∧
    w ∈ ex33Seminearring.invertibleSet (1, 0) ∧
    ex33Seminearring.mul (fun i => match i with | 0 => u | 1 => v | 2 => w) ∈
      ex33Seminearring.invertibleSet (1, 0) ∧
    ex33Seminearring.mul (PolyadicOp.consTwo u (1 / 2, -3 / 2) (fun _ => w)) =
      ex33Seminearring.mul (PolyadicOp.snocTwo (fun _ => w) (1, 0) (1, 0)) := by
  have hu_inv : ex33Seminearring.IsInverse (1, 0) (2, 3) (1 / 2, -3 / 2) := by
    have h := ex33_isInverse_pair (a := (2 : ℝ)) (b := 3) (by norm_num)
    have heq : ((2 : ℝ)⁻¹, -(3 : ℝ) * (2 : ℝ)⁻¹) = (1 / 2, -3 / 2) := by
      apply Prod.ext <;> norm_num
    rwa [heq] at h
  have hu : (2, 3) ∈ ex33Seminearring.invertibleSet (1, 0) := ⟨_, hu_inv⟩
  have hv : (5, -1) ∈ ex33Seminearring.invertibleSet (1, 0) :=
    ⟨_, ex33_isInverse_pair (a := (5 : ℝ)) (b := -1) (by norm_num)⟩
  have hw : (-4, 7) ∈ ex33Seminearring.invertibleSet (1, 0) :=
    ⟨_, ex33_isInverse_pair (a := (-4 : ℝ)) (b := 7) (by norm_num)⟩
  have hprod : ex33Seminearring.mul
      (fun i => match i with | 0 => (2, 3) | 1 => (5, -1) | 2 => (-4, 7)) ∈
      ex33Seminearring.invertibleSet (1, 0) := by
    refine ex33_isUnity_oneZero.isInvertible_mul (by decide) _ fun i => ?_
    fin_cases i <;> assumption
  have hcancel := (ex33_isUnity_oneZero.mul_consTwo_eq_snocTwo_one (by decide)
    hu_inv (fun _ => (-4, 7))).1
  exact ⟨hu, hv, hw, hprod, hcancel⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2501_02678
