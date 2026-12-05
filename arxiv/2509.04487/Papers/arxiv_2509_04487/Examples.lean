module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkon Kolderup, "A symmetry approach to
   number tricks", arXiv:2509.04487 (v4), https://arxiv.org/abs/2509.04487v4, DOI:
   https://doi.org/10.4171/EM/573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04487.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry Approach to Number Tricks: Classical 1089 and Transposition Examples

This module formalizes the classical and reversed $1089$ tricks and the three-digit transposition
carry tables from Sections 2, 3, and 4 of Håkon Kolderup's *"A symmetry approach to number
tricks"* (`arXiv:2509.04487v4`) under standard Lean axioms:

- **Classical and reversed 1089 tricks**: `tau13`, `f1089`, `g1089`, `f1089_mul_g1089`,
  `g1089_mul_f1089`,
  cell evaluations `ex_neg_gt`, `ex_neg_eq`, `ex_neg_lt`, the three-cell partition
  `ex_1089_partition`, formal number-trick and spectator-friendliness certificates
  `ex_1089_isFormalNumberTrick`, `ex_1089_isFormalNumberTrickOnDigits`,
  `ex_1089_spectatorFriendly`, the `{a = b}` counterexample `ex_1089_eq_ab_not_formalNumberTrick`,
  the carry-vector versus carry-sequence distinction `remark_carryVec_ne_carrySeq` at
  `![7, 4, 1]`, the noncommutativity witness `trickEval_noncomm_witness` at `![3, 5, 2]`, and the
  reversed 1089-trick `ex_reverse_1089`, `ex_reverse_1089_isFormalNumberTrick`,
  `ex_reverse_1089_isSpectatorFriendly`, `ex_reverse_1089_only_cell`, and
  `ex_reverse_1089_witness`.
- **Three-digit transposition carry tables (`\label{table}`, `\label{ex:null-rels}`(a))**:
  - Transposition `(12)`: `tau12`, `fSwap12`, `gSwap12`, `fSwap12_mul_gSwap12`, `table_swap12_gt`,
    `table_swap12_eq`, `table_swap12_lt`, `table_swap12_isFormalNumberTrick`, and
    `table_swap12_spectatorFriendly`.
  - Transposition `(23)`: `tau23`, `fSwap23`, `gSwap23`, `fSwap23_mul_gSwap23`, `table_swap23_gt`,
    `table_swap23_eq`, `table_swap23_lt`, `table_swap23_isFormalNumberTrick`, and
    `table_swap23_spectatorFriendly`.

## Main declarations

- `Papers.arxiv_2509_04487.tau13`, `Papers.arxiv_2509_04487.tau13_def`,
  `Papers.arxiv_2509_04487.f1089`, `Papers.arxiv_2509_04487.f1089_def`,
  `Papers.arxiv_2509_04487.g1089`, `Papers.arxiv_2509_04487.g1089_def`,
  `Papers.arxiv_2509_04487.f1089_mul_g1089`,
  `Papers.arxiv_2509_04487.g1089_mul_f1089`
- `Papers.arxiv_2509_04487.ex_neg_gt`, `Papers.arxiv_2509_04487.ex_neg_eq`,
  `Papers.arxiv_2509_04487.ex_neg_lt`, `Papers.arxiv_2509_04487.ex_1089_partition`,
  `Papers.arxiv_2509_04487.ex_1089_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.ex_1089_isFormalNumberTrickOnDigits`,
  `Papers.arxiv_2509_04487.ex_1089_spectatorFriendly`,
  `Papers.arxiv_2509_04487.ex_1089_eq_ab_not_formalNumberTrick`,
  `Papers.arxiv_2509_04487.remark_carryVec_ne_carrySeq`,
  `Papers.arxiv_2509_04487.trickEval_noncomm_witness`
- `Papers.arxiv_2509_04487.ex_reverse_1089`,
  `Papers.arxiv_2509_04487.ex_reverse_1089_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.ex_reverse_1089_isSpectatorFriendly`,
  `Papers.arxiv_2509_04487.ex_reverse_1089_only_cell`,
  `Papers.arxiv_2509_04487.ex_reverse_1089_witness`
- `Papers.arxiv_2509_04487.tau12`, `Papers.arxiv_2509_04487.tau12_def`,
  `Papers.arxiv_2509_04487.fSwap12`, `Papers.arxiv_2509_04487.fSwap12_def`,
  `Papers.arxiv_2509_04487.gSwap12`, `Papers.arxiv_2509_04487.gSwap12_def`,
  `Papers.arxiv_2509_04487.fSwap12_mul_gSwap12`,
  `Papers.arxiv_2509_04487.table_swap12_gt`,
  `Papers.arxiv_2509_04487.table_swap12_eq`,
  `Papers.arxiv_2509_04487.table_swap12_lt`,
  `Papers.arxiv_2509_04487.table_swap12_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.table_swap12_spectatorFriendly`
- `Papers.arxiv_2509_04487.tau23`, `Papers.arxiv_2509_04487.tau23_def`,
  `Papers.arxiv_2509_04487.fSwap23`, `Papers.arxiv_2509_04487.fSwap23_def`,
  `Papers.arxiv_2509_04487.gSwap23`, `Papers.arxiv_2509_04487.gSwap23_def`,
  `Papers.arxiv_2509_04487.fSwap23_mul_gSwap23`,
  `Papers.arxiv_2509_04487.table_swap23_gt`,
  `Papers.arxiv_2509_04487.table_swap23_eq`,
  `Papers.arxiv_2509_04487.table_swap23_lt`,
  `Papers.arxiv_2509_04487.table_swap23_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.table_swap23_spectatorFriendly`

## Source correspondence

- `number_tricks.tex`:
  - Section 2: `ex_1089_partition`,
    `ex_1089_isFormalNumberTrick`, `ex_1089_isFormalNumberTrickOnDigits`,
    `ex_1089_spectatorFriendly`, `ex_1089_eq_ab_not_formalNumberTrick`.
  - Section 2 (`\label{ex:null-rels}`(a)): `table_swap12_*`, `table_swap23_*`.
  - Section 3 (Remark on carry vectors):
    `tau13`, `f1089`, `g1089`, `f1089_mul_g1089`, `g1089_mul_f1089`,
    `remark_carryVec_ne_carrySeq`, `ex_neg_gt`, `ex_neg_eq`, `ex_neg_lt`,
    `trickEval_noncomm_witness`, `ex_reverse_1089`, `ex_reverse_1089_isFormalNumberTrick`,
    `ex_reverse_1089_isSpectatorFriendly`, `ex_reverse_1089_only_cell`,
    `ex_reverse_1089_witness`.
  - Section 4: `table_swap12_*`, `table_swap23_*`.

## Formalization notes

In Section 2 (`number_tricks.tex`, `arXiv:2509.04487v4`, line 676, following `\label{def:trick}`),
the text writes `{a = b}` instead of `{a = c}` when listing non-spectator-friendly cells of the
1089-trick. The theorem `ex_1089_eq_ab_not_formalNumberTrick` confirms that `{a = b}` is not a
formal number trick (witnessed by `![2, 2, 1]` giving `1089` and `![2, 2, 2]` giving `0`), while
the intended `{a = c}` cell from `\label{ex:1089-cells}` is established in `ex_neg_eq`,
`ex_1089_isFormalNumberTrick`, and `ex_1089_spectatorFriendly`.
-/

public section

namespace Papers.arxiv_2509_04487

open PaperLib

/-! ### Private Helpers for 3-Digit Carry Calculations and Group Ring Identities -/

private lemma one_add_mul_one_sub_single {G : Type*} [Monoid G] {σ : G} (hσ : σ * σ = 1) :
    (1 + MonoidAlgebra.single σ (1 : ℤ)) * (1 - MonoidAlgebra.single σ 1) = 0 := by
  rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, MonoidAlgebra.single_mul_single, hσ, mul_one,
    ← MonoidAlgebra.one_def]
  simp only [one_mul]
  abel_nf

private lemma permAct_three_single (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℤ) :
    permAct 3 (MonoidAlgebra.single σ 1) v = ![v (σ.symm 0), v (σ.symm 1), v (σ.symm 2)] := by
  rw [permAct_single]
  ext i
  fin_cases i <;> simp

private lemma digitEval_three (x₀ x₁ x₂ : ℤ) :
    digitEval 3 ![x₀, x₁, x₂] = 100 * x₀ + 10 * x₁ + x₂ := by
  rw [digitEval_apply, Fin.sum_univ_three]
  simp
  ring

private lemma vec3_add (a₀ a₁ a₂ b₀ b₁ b₂ : ℤ) :
    ![a₀, a₁, a₂] + ![b₀, b₁, b₂] = ![a₀ + b₀, a₁ + b₁, a₂ + b₂] := by
  ext i
  fin_cases i <;> rfl

private lemma carry_eval_triple {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))}
    (hfg : f * g = 0) (v u c k : Fin 3 → ℤ)
    (hu : permAct 3 g v = u)
    (hc : ∀ i, c i = Int.nextCarry k i - 10 * k i)
    (hineq : ∀ i, 10 * k i ≤ u i + Int.nextCarry k i ∧
      u i + Int.nextCarry k i ≤ 10 * k i + 9) :
    carrySeq 3 (permAct 3 g v) = k ∧
      carryVec 3 (permAct 3 g v) = c ∧
      normalize 3 (permAct 3 g v) = u + c ∧
      trickEval 3 f g v = digitEval 3 (permAct 3 f c) := by
  have hseq : carrySeq 3 (permAct 3 g v) = k := by
    apply carrySeq_eq_of_linear_ineq 3 g c v k hc
    rw [hu]
    exact hineq
  have hvec : carryVec 3 (permAct 3 g v) = c := by
    ext i
    rw [carryVec_apply_eq, hseq]
    exact (hc i).symm
  have hnorm : normalize 3 (permAct 3 g v) = u + c := by
    rw [normalize_eq_add_carryVec, hvec, hu]
  have htrick : trickEval 3 f g v = digitEval 3 (permAct 3 f c) := by
    rw [main_number_trick hfg v, hvec]
  exact ⟨hseq, hvec, hnorm, htrick⟩

private lemma carryCell_eq_of_partition3 {g : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))}
    (P₁ P₂ P₃ : (Fin 3 → ℤ) → Prop) (c₁ c₂ c₃ : Fin 3 → ℤ)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hexh : ∀ v : Fin 3 → ℤ, P₁ v ∨ P₂ v ∨ P₃ v)
    (hc1 : ∀ {v}, v ∈ digitVectors 3 → P₁ v → carryVec 3 (permAct 3 g v) = c₁)
    (hc2 : ∀ {v}, v ∈ digitVectors 3 → P₂ v → carryVec 3 (permAct 3 g v) = c₂)
    (hc3 : ∀ {v}, v ∈ digitVectors 3 → P₃ v → carryVec 3 (permAct 3 g v) = c₃) :
    carryCell 3 g c₁ = {v ∈ digitVectors 3 | P₁ v} ∧
      carryCell 3 g c₂ = {v ∈ digitVectors 3 | P₂ v} ∧
      carryCell 3 g c₃ = {v ∈ digitVectors 3 | P₃ v} := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    rw [mem_carryCell_iff]
    refine ⟨fun ⟨hv, hcv⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hp⟩ ↦ ⟨hv, hc1 hv hp⟩⟩
    rcases hexh v with h | h | h
    · exact h
    · exact absurd (hcv.symm.trans (hc2 hv h)) h12
    · exact absurd (hcv.symm.trans (hc3 hv h)) h13
  · ext v
    rw [mem_carryCell_iff]
    refine ⟨fun ⟨hv, hcv⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hp⟩ ↦ ⟨hv, hc2 hv hp⟩⟩
    rcases hexh v with h | h | h
    · exact absurd (hcv.symm.trans (hc1 hv h)) h12.symm
    · exact h
    · exact absurd (hcv.symm.trans (hc3 hv h)) h23
  · ext v
    rw [mem_carryCell_iff]
    refine ⟨fun ⟨hv, hcv⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hp⟩ ↦ ⟨hv, hc3 hv hp⟩⟩
    rcases hexh v with h | h | h
    · exact absurd (hcv.symm.trans (hc1 hv h)) h13.symm
    · exact absurd (hcv.symm.trans (hc2 hv h)) h23.symm
    · exact h

private lemma spectatorFriendly_of_carrySeq_zero
    {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))} {U : Set (Fin 3 → ℤ)}
    (hf : IsFormalNumberTrick f g U) {v₀ : Fin 3 → ℤ} (hv₀ : v₀ ∈ U)
    (hne : trickEval 3 f g v₀ ≠ 0)
    (hc : ∀ v ∈ U, carrySeq 3 (permAct 3 g v) 0 = 0) :
    IsSpectatorFriendly f g U := by
  rw [isSpectatorFriendly_iff_carrySeq_zero (by decide : 1 ≤ 3) hf ⟨v₀, hv₀, hne⟩]
  intro v hv
  exact hc v hv

private lemma not_spectatorFriendly_of_trickEval_eq_zero
    {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))} {U : Set (Fin 3 → ℤ)}
    (h0 : ∀ v ∈ U, trickEval 3 f g v = 0) :
    ¬ IsSpectatorFriendly f g U := by
  rintro ⟨_, _, v, hv, hne⟩
  exact hne (h0 v hv)

private lemma not_spectatorFriendly_of_carrySeq_ne_zero
    {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))} {U : Set (Fin 3 → ℤ)}
    {v₀ : Fin 3 → ℤ} (hv₀ : v₀ ∈ U)
    (hc : carrySeq 3 (permAct 3 g v₀) 0 ≠ 0) :
    ¬ IsSpectatorFriendly f g U := by
  rintro ⟨_, hdeg, _⟩
  exact hc ((digitEval_mem_digitNumbers_iff_carrySeq_zero (by decide : 1 ≤ 3) _).mp
    (hdeg v₀ hv₀))

/-! ### 1. Classical 1089-Trick and Reversed 1089-Trick -/

/-- The transposition `(0 2)` in `Equiv.Perm (Fin 3)` reversing a three-digit vector. -/
@[expose] def tau13 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 2

/-- Definitional equality for `tau13`. -/
theorem tau13_def : tau13 = Equiv.swap 0 2 :=
  rfl

/-- Left factor `1 + tau13` of the classical 1089-trick zero-divisor pair in
`MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`. -/
@[expose] noncomputable def f1089 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  1 + MonoidAlgebra.single tau13 1

/-- Definitional equality for `f1089`. -/
theorem f1089_def : f1089 = 1 + MonoidAlgebra.single tau13 1 :=
  rfl

/-- Right factor `1 - tau13` of the classical 1089-trick zero-divisor pair in
`MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`. -/
@[expose] noncomputable def g1089 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  1 - MonoidAlgebra.single tau13 1

/-- Definitional equality for `g1089`. -/
theorem g1089_def : g1089 = 1 - MonoidAlgebra.single tau13 1 :=
  rfl

/-- Zero-divisor relation `f1089 * g1089 = 0` in `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`. -/
theorem f1089_mul_g1089 : f1089 * g1089 = 0 :=
  one_add_mul_one_sub_single (Equiv.swap_mul_self 0 2)

/-- Reversed zero-divisor relation `g1089 * f1089 = 0` in
`MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`. -/
theorem g1089_mul_f1089 : g1089 * f1089 = 0 := by
  rw [g1089_def, f1089_def, tau13_def, sub_mul, mul_add, mul_add, one_mul, mul_one,
    MonoidAlgebra.single_mul_single, Equiv.swap_mul_self, mul_one, ← MonoidAlgebra.one_def]
  simp only [one_mul]
  abel_nf

private lemma permAct_g1089 (v : Fin 3 → ℤ) :
    permAct 3 g1089 v = ![v 0 - v 2, 0, v 2 - v 0] := by
  rw [g1089_def, permAct_sub, permAct_one, permAct_three_single]
  have h0 : tau13.symm 0 = 2 := by decide
  have h1 : tau13.symm 1 = 1 := by decide
  have h2 : tau13.symm 2 = 0 := by decide
  rw [h0, h1, h2]
  ext i
  fin_cases i <;> simp [sub_self]

private lemma permAct_f1089 (v : Fin 3 → ℤ) :
    permAct 3 f1089 v = ![v 0 + v 2, 2 * v 1, v 0 + v 2] := by
  rw [f1089_def, permAct_add, permAct_one, permAct_three_single]
  have h0 : tau13.symm 0 = 2 := by decide
  have h1 : tau13.symm 1 = 1 := by decide
  have h2 : tau13.symm 2 = 0 := by decide
  rw [h0, h1, h2]
  ext i
  fin_cases i <;> simp [two_mul, add_comm]

/-- Evaluation of the classical 1089-trick on the cell `v 2 < v 0` (`a > c`), yielding
carry sequence `![0, -1, -1]`, carry vector `![-1, 9, 10]`, normalized difference
`![v 0 - v 2 - 1, 9, 10 + v 2 - v 0]`, and constant output `1089`. -/
theorem ex_neg_gt {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (hgt : v 2 < v 0) :
    carrySeq 3 (permAct 3 g1089 v) = ![0, -1, -1] ∧
      carryVec 3 (permAct 3 g1089 v) = ![-1, 9, 10] ∧
      normalize 3 (permAct 3 g1089 v) = ![v 0 - v 2 - 1, 9, 10 + v 2 - v 0] ∧
      trickEval 3 f1089 g1089 v = 1089 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  obtain ⟨hseq, hvec, hnorm, htrick⟩ := carry_eval_triple f1089_mul_g1089 v
    ![v 0 - v 2, 0, v 2 - v 0] ![-1, 9, 10] ![0, -1, -1] (permAct_g1089 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_, ?_⟩
  · rw [hnorm, vec3_add]
    ext i
    fin_cases i <;> simp <;> ring
  · rw [htrick, permAct_f1089, digitEval_three]
    norm_num

/-- Evaluation of the classical 1089-trick on the diagonal cell `v 0 = v 2` (`a = c`),
yielding zero carry sequence, zero carry vector, and output `0`. -/
theorem ex_neg_eq {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (heq : v 0 = v 2) :
    carrySeq 3 (permAct 3 g1089 v) = 0 ∧
      carryVec 3 (permAct 3 g1089 v) = 0 ∧
      trickEval 3 f1089 g1089 v = 0 := by
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple f1089_mul_g1089 v
    ![v 0 - v 2, 0, v 2 - v 0] 0 0 (permAct_g1089 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by
      have hv0 := (mem_digitVectors_iff.mp hv) 0
      fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_f1089, digitEval_three]
  simp

/-- Evaluation of the classical 1089-trick on the cell `v 0 < v 2` (`a < c`), yielding
carry sequence `![-1, 0, 0]`, carry vector `![10, 0, 0]`, normalized difference
`![10 + v 0 - v 2, 0, v 2 - v 0]`, and constant output `1010`. -/
theorem ex_neg_lt {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (hlt : v 0 < v 2) :
    carrySeq 3 (permAct 3 g1089 v) = ![-1, 0, 0] ∧
      carryVec 3 (permAct 3 g1089 v) = ![10, 0, 0] ∧
      normalize 3 (permAct 3 g1089 v) = ![10 + v 0 - v 2, 0, v 2 - v 0] ∧
      trickEval 3 f1089 g1089 v = 1010 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  obtain ⟨hseq, hvec, hnorm, htrick⟩ := carry_eval_triple f1089_mul_g1089 v
    ![v 0 - v 2, 0, v 2 - v 0] ![10, 0, 0] ![-1, 0, 0] (permAct_g1089 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_, ?_⟩
  · rw [hnorm, vec3_add]
    ext i
    fin_cases i <;> dsimp <;> omega
  · rw [htrick, permAct_f1089, digitEval_three]
    norm_num

/-- Partition of `digitVectors 3` into the three cells `{v ∈ digitVectors 3 | v 2 < v 0}`,
`{v ∈ digitVectors 3 | v 0 = v 2}`, and `{v ∈ digitVectors 3 | v 0 < v 2}`, identified
with the carry cells of `g1089`. -/
theorem ex_1089_partition :
    digitVectors 3 =
      {v ∈ digitVectors 3 | v 2 < v 0} ∪
      {v ∈ digitVectors 3 | v 0 = v 2} ∪
      {v ∈ digitVectors 3 | v 0 < v 2} ∧
    Disjoint {v ∈ digitVectors 3 | v 2 < v 0} {v ∈ digitVectors 3 | v 0 = v 2} ∧
    Disjoint {v ∈ digitVectors 3 | v 2 < v 0} {v ∈ digitVectors 3 | v 0 < v 2} ∧
    Disjoint {v ∈ digitVectors 3 | v 0 = v 2} {v ∈ digitVectors 3 | v 0 < v 2} ∧
    carryCell 3 g1089 ![-1, 9, 10] = {v ∈ digitVectors 3 | v 2 < v 0} ∧
    carryCell 3 g1089 0 = {v ∈ digitVectors 3 | v 0 = v 2} ∧
    carryCell 3 g1089 ![10, 0, 0] = {v ∈ digitVectors 3 | v 0 < v 2} := by
  obtain ⟨hc1, hc2, hc3⟩ := carryCell_eq_of_partition3 (g := g1089)
    (fun v ↦ v 2 < v 0) (fun v ↦ v 0 = v 2) (fun v ↦ v 0 < v 2)
    ![-1, 9, 10] 0 ![10, 0, 0]
    (by decide) (by decide) (by decide)
    (fun v ↦ by
      rcases lt_trichotomy (v 0) (v 2) with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h)
    (fun hv h ↦ (ex_neg_gt hv h).2.1)
    (fun hv h ↦ (ex_neg_eq hv h).2.1)
    (fun hv h ↦ (ex_neg_lt hv h).2.1)
  refine ⟨?_, ?_, ?_, ?_, hc1, hc2, hc3⟩
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hv
      rcases lt_trichotomy (v 0) (v 2) with h | h | h <;> simp [hv, h]
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact absurd (h2.2 ▸ h1.2) (lt_irrefl _)
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact absurd (h1.2.trans h2.2) (lt_irrefl _)
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact absurd (h1.2 ▸ h2.2) (lt_irrefl _)

/-- Formal number-trick certificate `IsFormalNumberTrick` for `(f1089, g1089)` on each of the
three cells of `digitVectors 3`. -/
theorem ex_1089_isFormalNumberTrick :
    IsFormalNumberTrick f1089 g1089 {v ∈ digitVectors 3 | v 2 < v 0} ∧
    IsFormalNumberTrick f1089 g1089 {v ∈ digitVectors 3 | v 0 = v 2} ∧
    IsFormalNumberTrick f1089 g1089 {v ∈ digitVectors 3 | v 0 < v 2} := by
  obtain ⟨_, _, _, _, hc1, hc2, hc3⟩ := ex_1089_partition
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc1]
    exact main_isFormalNumberTrick f1089_mul_g1089 ![-1, 9, 10]
  · rw [← hc2]
    exact main_isFormalNumberTrick f1089_mul_g1089 0
  · rw [← hc3]
    exact main_isFormalNumberTrick f1089_mul_g1089 ![10, 0, 0]

private lemma digitVectorsEquivDigitNumbers_three_symm_coords {m : ℕ} (hm : m ∈ digitNumbers 3) :
    let v : Fin 3 → ℤ := ((digitVectorsEquivDigitNumbers 3).symm ⟨m, hm⟩ : Fin 3 → ℤ)
    v ∈ digitVectors 3 ∧ v 0 = (m / 100 : ℤ) ∧ v 2 = (m % 10 : ℤ) := by
  intro v
  have hv : v ∈ digitVectors 3 := ((digitVectorsEquivDigitNumbers 3).symm ⟨m, hm⟩).2
  have heval : digitEval 3 v = (m : ℤ) := digitEval_digitVectorsEquivDigitNumbers_symm 3 ⟨m, hm⟩
  rw [digitEval_apply, Fin.sum_univ_three] at heval
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at heval
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  refine ⟨hv, ?_, ?_⟩ <;> omega

/-- Formal number-trick certificate `IsFormalNumberTrickOnDigits` for `(f1089, g1089)` on the
three cells of `digitNumbers 3` (`m % 10 < m / 100`, `m / 100 = m % 10`, `m / 100 < m % 10`). -/
theorem ex_1089_isFormalNumberTrickOnDigits :
    IsFormalNumberTrickOnDigits f1089 g1089 {m ∈ digitNumbers 3 | m % 10 < m / 100} ∧
    IsFormalNumberTrickOnDigits f1089 g1089 {m ∈ digitNumbers 3 | m / 100 = m % 10} ∧
    IsFormalNumberTrickOnDigits f1089 g1089 {m ∈ digitNumbers 3 | m / 100 < m % 10} := by
  rw [isFormalNumberTrickOnDigits_iff, isFormalNumberTrickOnDigits_iff,
    isFormalNumberTrickOnDigits_iff]
  refine ⟨⟨f1089_mul_g1089, fun m hm ↦ (Set.mem_ofPred_eq.mp hm).1, 1089, fun m hmS hm ↦ ?_⟩,
    ⟨f1089_mul_g1089, fun m hm ↦ (Set.mem_ofPred_eq.mp hm).1, 0, fun m hmS hm ↦ ?_⟩,
    ⟨f1089_mul_g1089, fun m hm ↦ (Set.mem_ofPred_eq.mp hm).1, 1010, fun m hmS hm ↦ ?_⟩⟩
  · obtain ⟨hv, hv0, hv2⟩ := digitVectorsEquivDigitNumbers_three_symm_coords hm
    have hlt : m % 10 < m / 100 := (Set.mem_ofPred_eq.mp hmS).2
    exact (ex_neg_gt hv (by omega)).2.2.2
  · obtain ⟨hv, hv0, hv2⟩ := digitVectorsEquivDigitNumbers_three_symm_coords hm
    have heq : m / 100 = m % 10 := (Set.mem_ofPred_eq.mp hmS).2
    exact (ex_neg_eq hv (by omega)).2.2
  · obtain ⟨hv, hv0, hv2⟩ := digitVectorsEquivDigitNumbers_three_symm_coords hm
    have hlt : m / 100 < m % 10 := (Set.mem_ofPred_eq.mp hmS).2
    exact (ex_neg_lt hv (by omega)).2.2.2

/-- Spectator-friendliness classification for `(f1089, g1089)`: `{v ∈ digitVectors 3 | v 2 < v 0}`
(and the corresponding `digitNumbers 3` cell) is spectator friendly, while `{v 0 = v 2}` and
`{v 0 < v 2}` are not. -/
theorem ex_1089_spectatorFriendly :
    IsSpectatorFriendly f1089 g1089 {v ∈ digitVectors 3 | v 2 < v 0} ∧
    IsSpectatorFriendlyOnDigits f1089 g1089 {m ∈ digitNumbers 3 | m % 10 < m / 100} ∧
    ¬ IsSpectatorFriendly f1089 g1089 {v ∈ digitVectors 3 | v 0 = v 2} ∧
    ¬ IsSpectatorFriendly f1089 g1089 {v ∈ digitVectors 3 | v 0 < v 2} := by
  have hv100 : (![1, 0, 0] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hv001 : (![0, 0, 1] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine spectatorFriendly_of_carrySeq_zero ex_1089_isFormalNumberTrick.1
      ⟨hv100, by decide⟩ ?_ fun v hv ↦ ?_
    · rw [(ex_neg_gt hv100 (by decide)).2.2.2]
      decide
    · rw [(ex_neg_gt hv.1 hv.2).1]
      rfl
  · have hm741 : 741 ∈ digitNumbers 3 := mem_digitNumbers_iff.mpr (by decide)
    refine ⟨ex_1089_isFormalNumberTrickOnDigits.1, fun m hmS hm ↦ ?_, 741, hm741, ⟨hm741,
      by decide⟩,
      ?_⟩
    · obtain ⟨hv, hv0, hv2⟩ := digitVectorsEquivDigitNumbers_three_symm_coords hm
      have hlt : m % 10 < m / 100 := (Set.mem_ofPred_eq.mp hmS).2
      refine (digitEval_mem_digitNumbers_iff_carrySeq_zero (by decide : 1 ≤ 3) _).mpr ?_
      rw [(ex_neg_gt hv (by omega)).1]
      rfl
    · obtain ⟨hv, hv0, hv2⟩ := digitVectorsEquivDigitNumbers_three_symm_coords hm741
      rw [(ex_neg_gt hv (by omega)).2.2.2]
      decide
  · exact not_spectatorFriendly_of_trickEval_eq_zero fun v hv ↦ (ex_neg_eq hv.1 hv.2).2.2
  · refine not_spectatorFriendly_of_carrySeq_ne_zero (v₀ := ![0, 0, 1]) ⟨hv001, by decide⟩ ?_
    rw [(ex_neg_lt hv001 (by decide)).1]
    decide

/-- Counterexample to the typographical `{a = b}` claim following `\label{def:trick}`:
`(f1089, g1089, {v ∈ digitVectors 3 | v 0 = v 1})` is not a formal number trick, since
`![2, 2, 1]` evaluates to `1089` while `![2, 2, 2]` evaluates to `0`. -/
theorem ex_1089_eq_ab_not_formalNumberTrick :
    ¬ IsFormalNumberTrick f1089 g1089 {v ∈ digitVectors 3 | v 0 = v 1} := by
  rw [isFormalNumberTrick_iff]
  rintro ⟨_, _, c, hc⟩
  let v₁ : Fin 3 → ℤ := ![2, 2, 1]
  let v₂ : Fin 3 → ℤ := ![2, 2, 2]
  have hv₁ : v₁ ∈ digitVectors 3 := mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hv₂ : v₂ ∈ digitVectors 3 := mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hc₁ : trickEval 3 f1089 g1089 v₁ = c := hc v₁ ⟨hv₁, by decide⟩
  have hc₂ : trickEval 3 f1089 g1089 v₂ = c := hc v₂ ⟨hv₂, by decide⟩
  have h1089 : trickEval 3 f1089 g1089 v₁ = 1089 := (ex_neg_gt hv₁ (by decide)).2.2.2
  have h0 : trickEval 3 f1089 g1089 v₂ = 0 := (ex_neg_eq hv₂ (by decide)).2.2
  omega

/-- Witness at `![7, 4, 1]` showing that the carry vector `carryVec 3 (permAct 3 g1089 v) =
![-1, 9, 10]` differs from the outgoing carry sequence `carrySeq 3 (permAct 3 g1089 v) =
![0, -1, -1]`. -/
theorem remark_carryVec_ne_carrySeq :
    let v : Fin 3 → ℤ := ![7, 4, 1]
    v ∈ digitVectors 3 ∧
    carryVec 3 (permAct 3 g1089 v) = ![-1, 9, 10] ∧
    carrySeq 3 (permAct 3 g1089 v) = ![0, -1, -1] ∧
    carryVec 3 (permAct 3 g1089 v) ≠ carrySeq 3 (permAct 3 g1089 v) ∧
    normalize 3 (permAct 3 g1089 v) = ![5, 9, 4] ∧
    trickEval 3 f1089 g1089 v = 1089 := by
  intro v
  have hv : v ∈ digitVectors 3 := by
    rw [mem_digitVectors_iff]
    intro i
    fin_cases i <;> decide
  have hgt : v 2 < v 0 := by decide
  obtain ⟨hseq, hvec, hnorm, htrick⟩ := ex_neg_gt hv hgt
  refine ⟨hv, hvec, hseq, ?_, ?_, htrick⟩
  · rw [hvec, hseq]
    decide
  · rw [hnorm]
    decide

/-- Reversed 1089-trick with `f = g1089` and `g = f1089`: when
`v 0 + v 2 ≤ 8` and `5 ≤ v 1`, the carry sequence is `![0, 1, 0]`, the carry vector is
`![1, -10, 0]`, the normalized sum is `![v 0 + v 2 + 1, 2 * v 1 - 10, v 0 + v 2]`, and the
trick outputs `99`. -/
theorem ex_reverse_1089 {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3)
    (h1 : v 0 + v 2 ≤ 8) (h2 : 5 ≤ v 1) :
    carrySeq 3 (permAct 3 f1089 v) = ![0, 1, 0] ∧
      carryVec 3 (permAct 3 f1089 v) = ![1, -10, 0] ∧
      normalize 3 (permAct 3 f1089 v) = ![v 0 + v 2 + 1, 2 * v 1 - 10, v 0 + v 2] ∧
      trickEval 3 g1089 f1089 v = 99 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  obtain ⟨hseq, hvec, hnorm, htrick⟩ := carry_eval_triple g1089_mul_f1089 v
    ![v 0 + v 2, 2 * v 1, v 0 + v 2] ![1, -10, 0] ![0, 1, 0] (permAct_f1089 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_, ?_⟩
  · rw [hnorm, vec3_add]
    ext i
    fin_cases i <;> simp
    ring
  · rw [htrick, permAct_g1089, digitEval_three]
    norm_num

/-- Noncommutativity witness at `![3, 5, 2]` (spectator friendly in both directions) showing that
swapping `(f1089, g1089)` to `(g1089, f1089)` changes the output from `1089` to `99`. -/
theorem trickEval_noncomm_witness :
    let v : Fin 3 → ℤ := ![3, 5, 2]
    v ∈ digitVectors 3 ∧
      trickEval 3 f1089 g1089 v = 1089 ∧
      trickEval 3 g1089 f1089 v = 99 ∧
      trickEval 3 f1089 g1089 v ≠ trickEval 3 g1089 f1089 v := by
  intro v
  have hv : v ∈ digitVectors 3 := by
    rw [mem_digitVectors_iff]
    intro i
    fin_cases i <;> decide
  have hf : trickEval 3 f1089 g1089 v = 1089 := (ex_neg_gt hv (by decide)).2.2.2
  have hg : trickEval 3 g1089 f1089 v = 99 :=
    (ex_reverse_1089 hv (by decide) (by decide)).2.2.2
  refine ⟨hv, hf, hg, ?_⟩
  rw [hf, hg]
  decide

/-- Formal number-trick certificate `IsFormalNumberTrick` for `(g1089, f1089)` on the cell
`{v ∈ digitVectors 3 | v 0 + v 2 ≤ 8 ∧ 5 ≤ v 1}`. -/
theorem ex_reverse_1089_isFormalNumberTrick :
    IsFormalNumberTrick g1089 f1089 {v ∈ digitVectors 3 | v 0 + v 2 ≤ 8 ∧ 5 ≤ v 1} := by
  rw [isFormalNumberTrick_iff]
  exact ⟨g1089_mul_f1089, fun v hv ↦ (Set.mem_ofPred_eq.mp hv).1, 99, fun v hv ↦
    (ex_reverse_1089 (Set.mem_ofPred_eq.mp hv).1 (Set.mem_ofPred_eq.mp hv).2.1
      (Set.mem_ofPred_eq.mp hv).2.2).2.2.2⟩

/-- Spectator-friendliness certificate `IsSpectatorFriendly` for `(g1089, f1089)` on the cell
`{v ∈ digitVectors 3 | v 0 + v 2 ≤ 8 ∧ 5 ≤ v 1}`, witnessed at `![2, 5, 3]`. -/
theorem ex_reverse_1089_isSpectatorFriendly :
    IsSpectatorFriendly g1089 f1089 {v ∈ digitVectors 3 | v 0 + v 2 ≤ 8 ∧ 5 ≤ v 1} := by
  have hv253 : (![2, 5, 3] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  refine spectatorFriendly_of_carrySeq_zero ex_reverse_1089_isFormalNumberTrick
    ⟨hv253, by decide, by decide⟩ ?_ fun v hv ↦ ?_
  · rw [(ex_reverse_1089 hv253 (by decide) (by decide)).2.2.2]
    decide
  · rw [(ex_reverse_1089 hv.1 hv.2.1 hv.2.2).1]
    rfl

/-- Maximality of the reversed 1089-trick cell: any spectator-friendly set `U` for
`(g1089, f1089)` is contained in `{v ∈ digitVectors 3 | v 0 + v 2 ≤ 8 ∧ 5 ≤ v 1}`. -/
theorem ex_reverse_1089_only_cell (U : Set (Fin 3 → ℤ))
    (hU : IsSpectatorFriendly g1089 f1089 U) :
    U ⊆ {v ∈ digitVectors 3 | v 0 + v 2 ≤ 8 ∧ 5 ≤ v 1} := by
  obtain ⟨hf, hdeg, w₀, hw₀, hne⟩ := (isSpectatorFriendly_iff g1089 f1089 U).mp hU
  obtain ⟨_, hU_sub, c, hc⟩ := (isFormalNumberTrick_iff g1089 f1089 U).mp hf
  have hc_ne : c ≠ 0 := by
    intro h0
    exact hne ((hc w₀ hw₀).trans h0)
  intro v hvU
  have hv : v ∈ digitVectors 3 := hU_sub hvU
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  have hbound : 101 * (v 0 + v 2) + 20 * v 1 < 1000 := by
    have hlt := (hdeg v hvU).2
    rw [permAct_f1089, digitEval_three] at hlt
    linarith
  refine ⟨hv, ?_⟩
  by_contra hnot
  have hno_carry : v 0 + v 2 ≤ 9 ∧ v 1 ≤ 4 := by omega
  have hfv_mem : permAct 3 f1089 v ∈ digitVectors 3 := by
    rw [permAct_f1089, mem_digitVectors_iff]
    intro i
    fin_cases i <;> dsimp <;> omega
  have hzero : trickEval 3 g1089 f1089 v = 0 := by
    rw [trickEval_def, normalize_eq_self_of_mem_digitVectors hfv_mem, ← permAct_mul,
      g1089_mul_f1089, permAct_zero, map_zero]
  exact hc_ne ((hc v hvU).symm.trans hzero)

/-- Non-vacuity witness at `![2, 5, 3]` for the reversed 1089-trick (`ex_reverse_1089`). -/
theorem ex_reverse_1089_witness :
    let v : Fin 3 → ℤ := ![2, 5, 3]
    v ∈ digitVectors 3 ∧ v 0 + v 2 ≤ 8 ∧ 5 ≤ v 1 ∧
      carrySeq 3 (permAct 3 f1089 v) = ![0, 1, 0] ∧
      carryVec 3 (permAct 3 f1089 v) = ![1, -10, 0] ∧
      normalize 3 (permAct 3 f1089 v) = ![6, 0, 5] ∧
      trickEval 3 g1089 f1089 v = 99 := by
  intro v
  have hv : v ∈ digitVectors 3 := mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  obtain ⟨hseq, hvec, hnorm, htrick⟩ := ex_reverse_1089 hv (by decide) (by decide)
  refine ⟨hv, by decide, by decide, hseq, hvec, ?_, htrick⟩
  rw [hnorm]
  decide

/-! ### 2. Three-Digit Transposition Tricks: Tables for `(12)` and `(23)` -/

/-- The transposition `(0 1)` in `Equiv.Perm (Fin 3)`. -/
@[expose] def tau12 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1

/-- Definitional equality for `tau12`. -/
theorem tau12_def : tau12 = Equiv.swap 0 1 :=
  rfl

/-- Left factor `1 + tau12` of the `(12)`-transposition trick. -/
@[expose] noncomputable def fSwap12 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  1 + MonoidAlgebra.single tau12 1

/-- Definitional equality for `fSwap12`. -/
theorem fSwap12_def : fSwap12 = 1 + MonoidAlgebra.single tau12 1 :=
  rfl

/-- Right factor `1 - tau12` of the `(12)`-transposition trick. -/
@[expose] noncomputable def gSwap12 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  1 - MonoidAlgebra.single tau12 1

/-- Definitional equality for `gSwap12`. -/
theorem gSwap12_def : gSwap12 = 1 - MonoidAlgebra.single tau12 1 :=
  rfl

/-- Zero-divisor relation `fSwap12 * gSwap12 = 0`. -/
theorem fSwap12_mul_gSwap12 : fSwap12 * gSwap12 = 0 :=
  one_add_mul_one_sub_single (Equiv.swap_mul_self 0 1)

private lemma permAct_gSwap12 (v : Fin 3 → ℤ) :
    permAct 3 gSwap12 v = ![v 0 - v 1, v 1 - v 0, 0] := by
  rw [gSwap12_def, permAct_sub, permAct_one, permAct_three_single]
  have h0 : tau12.symm 0 = 1 := by decide
  have h1 : tau12.symm 1 = 0 := by decide
  have h2 : tau12.symm 2 = 2 := by decide
  rw [h0, h1, h2]
  ext i
  fin_cases i <;> simp [sub_self]

private lemma permAct_fSwap12 (v : Fin 3 → ℤ) :
    permAct 3 fSwap12 v = ![v 0 + v 1, v 0 + v 1, 2 * v 2] := by
  rw [fSwap12_def, permAct_add, permAct_one, permAct_three_single]
  have h0 : tau12.symm 0 = 1 := by decide
  have h1 : tau12.symm 1 = 0 := by decide
  have h2 : tau12.symm 2 = 2 := by decide
  rw [h0, h1, h2]
  ext i
  fin_cases i
  · simp
  · dsimp
    exact add_comm (v 1) (v 0)
  · simp [two_mul]

/-- First row of the `(12)`-transposition table (`v 1 < v 0`): algorithmic carries
`![0, -1, 0]`, carry vector `![-1, 10, 0]`, and output `990`. -/
theorem table_swap12_gt {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (hgt : v 1 < v 0) :
    carrySeq 3 (permAct 3 gSwap12 v) = ![0, -1, 0] ∧
      carryVec 3 (permAct 3 gSwap12 v) = ![-1, 10, 0] ∧
      trickEval 3 fSwap12 gSwap12 v = 990 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple fSwap12_mul_gSwap12 v
    ![v 0 - v 1, v 1 - v 0, 0] ![-1, 10, 0] ![0, -1, 0] (permAct_gSwap12 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fSwap12, digitEval_three]
  norm_num

/-- Second row of the `(12)`-transposition table (`v 0 = v 1`): zero algorithmic carries, zero
carry vector, and output `0`. -/
theorem table_swap12_eq {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (heq : v 0 = v 1) :
    carrySeq 3 (permAct 3 gSwap12 v) = 0 ∧
      carryVec 3 (permAct 3 gSwap12 v) = 0 ∧
      trickEval 3 fSwap12 gSwap12 v = 0 := by
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple fSwap12_mul_gSwap12 v
    ![v 0 - v 1, v 1 - v 0, 0] 0 0 (permAct_gSwap12 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by
      have hv0 := (mem_digitVectors_iff.mp hv) 0
      fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fSwap12, digitEval_three]
  simp

/-- Third row of the `(12)`-transposition table (`v 0 < v 1`): algorithmic carries
`![-1, 0, 0]`, carry vector `![10, 0, 0]`, and output `1100`. -/
theorem table_swap12_lt {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (hlt : v 0 < v 1) :
    carrySeq 3 (permAct 3 gSwap12 v) = ![-1, 0, 0] ∧
      carryVec 3 (permAct 3 gSwap12 v) = ![10, 0, 0] ∧
      trickEval 3 fSwap12 gSwap12 v = 1100 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple fSwap12_mul_gSwap12 v
    ![v 0 - v 1, v 1 - v 0, 0] ![10, 0, 0] ![-1, 0, 0] (permAct_gSwap12 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fSwap12, digitEval_three]
  norm_num

/-- Partition and `IsFormalNumberTrick` certificates for `(fSwap12, gSwap12)`. -/
theorem table_swap12_isFormalNumberTrick :
    IsFormalNumberTrick fSwap12 gSwap12 {v ∈ digitVectors 3 | v 1 < v 0} ∧
    IsFormalNumberTrick fSwap12 gSwap12 {v ∈ digitVectors 3 | v 0 = v 1} ∧
    IsFormalNumberTrick fSwap12 gSwap12 {v ∈ digitVectors 3 | v 0 < v 1} := by
  obtain ⟨hc1, hc2, hc3⟩ := carryCell_eq_of_partition3 (g := gSwap12)
    (fun v ↦ v 1 < v 0) (fun v ↦ v 0 = v 1) (fun v ↦ v 0 < v 1)
    ![-1, 10, 0] 0 ![10, 0, 0]
    (by decide) (by decide) (by decide)
    (fun v ↦ by omega)
    (fun hv h ↦ (table_swap12_gt hv h).2.1)
    (fun hv h ↦ (table_swap12_eq hv h).2.1)
    (fun hv h ↦ (table_swap12_lt hv h).2.1)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc1]
    exact main_isFormalNumberTrick fSwap12_mul_gSwap12 ![-1, 10, 0]
  · rw [← hc2]
    exact main_isFormalNumberTrick fSwap12_mul_gSwap12 0
  · rw [← hc3]
    exact main_isFormalNumberTrick fSwap12_mul_gSwap12 ![10, 0, 0]

/-- Spectator-friendliness classification for `(fSwap12, gSwap12)`:
`{v ∈ digitVectors 3 | v 1 < v 0}` is spectator friendly, while `{v 0 = v 1}` and `{v 0 < v 1}`
are not. -/
theorem table_swap12_spectatorFriendly :
    IsSpectatorFriendly fSwap12 gSwap12 {v ∈ digitVectors 3 | v 1 < v 0} ∧
    ¬ IsSpectatorFriendly fSwap12 gSwap12 {v ∈ digitVectors 3 | v 0 = v 1} ∧
    ¬ IsSpectatorFriendly fSwap12 gSwap12 {v ∈ digitVectors 3 | v 0 < v 1} := by
  have hv100 : (![1, 0, 0] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hv010 : (![0, 1, 0] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  refine ⟨?_, ?_, ?_⟩
  · refine spectatorFriendly_of_carrySeq_zero table_swap12_isFormalNumberTrick.1
      ⟨hv100, by decide⟩ ?_ fun v hv ↦ ?_
    · rw [(table_swap12_gt hv100 (by decide)).2.2]
      decide
    · rw [(table_swap12_gt hv.1 hv.2).1]
      rfl
  · exact not_spectatorFriendly_of_trickEval_eq_zero fun v hv ↦ (table_swap12_eq hv.1 hv.2).2.2
  · refine not_spectatorFriendly_of_carrySeq_ne_zero (v₀ := ![0, 1, 0]) ⟨hv010, by decide⟩ ?_
    rw [(table_swap12_lt hv010 (by decide)).1]
    decide

/-- The transposition `(1 2)` in `Equiv.Perm (Fin 3)`. -/
@[expose] def tau23 : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

/-- Definitional equality for `tau23`. -/
theorem tau23_def : tau23 = Equiv.swap 1 2 :=
  rfl

/-- Left factor `1 + tau23` of the `(23)`-transposition trick. -/
@[expose] noncomputable def fSwap23 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  1 + MonoidAlgebra.single tau23 1

/-- Definitional equality for `fSwap23`. -/
theorem fSwap23_def : fSwap23 = 1 + MonoidAlgebra.single tau23 1 :=
  rfl

/-- Right factor `1 - tau23` of the `(23)`-transposition trick. -/
@[expose] noncomputable def gSwap23 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  1 - MonoidAlgebra.single tau23 1

/-- Definitional equality for `gSwap23`. -/
theorem gSwap23_def : gSwap23 = 1 - MonoidAlgebra.single tau23 1 :=
  rfl

/-- Zero-divisor relation `fSwap23 * gSwap23 = 0`. -/
theorem fSwap23_mul_gSwap23 : fSwap23 * gSwap23 = 0 :=
  one_add_mul_one_sub_single (Equiv.swap_mul_self 1 2)

private lemma permAct_gSwap23 (v : Fin 3 → ℤ) :
    permAct 3 gSwap23 v = ![0, v 1 - v 2, v 2 - v 1] := by
  rw [gSwap23_def, permAct_sub, permAct_one, permAct_three_single]
  have h0 : tau23.symm 0 = 0 := by decide
  have h1 : tau23.symm 1 = 2 := by decide
  have h2 : tau23.symm 2 = 1 := by decide
  rw [h0, h1, h2]
  ext i
  fin_cases i <;> simp [sub_self]

private lemma permAct_fSwap23 (v : Fin 3 → ℤ) :
    permAct 3 fSwap23 v = ![2 * v 0, v 1 + v 2, v 1 + v 2] := by
  rw [fSwap23_def, permAct_add, permAct_one, permAct_three_single]
  have h0 : tau23.symm 0 = 0 := by decide
  have h1 : tau23.symm 1 = 2 := by decide
  have h2 : tau23.symm 2 = 1 := by decide
  rw [h0, h1, h2]
  ext i
  fin_cases i <;> simp [two_mul, add_comm]

/-- First row of the `(23)`-transposition table (`v 2 < v 1`): algorithmic carries
`![0, 0, -1]`, carry vector `![0, -1, 10]`, and output `99`. -/
theorem table_swap23_gt {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (hgt : v 2 < v 1) :
    carrySeq 3 (permAct 3 gSwap23 v) = ![0, 0, -1] ∧
      carryVec 3 (permAct 3 gSwap23 v) = ![0, -1, 10] ∧
      trickEval 3 fSwap23 gSwap23 v = 99 := by
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple fSwap23_mul_gSwap23 v
    ![0, v 1 - v 2, v 2 - v 1] ![0, -1, 10] ![0, 0, -1] (permAct_gSwap23 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fSwap23, digitEval_three]
  norm_num

/-- Second row of the `(23)`-transposition table (`v 1 = v 2`): zero algorithmic carries, zero
carry vector, and output `0`. -/
theorem table_swap23_eq {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (heq : v 1 = v 2) :
    carrySeq 3 (permAct 3 gSwap23 v) = 0 ∧
      carryVec 3 (permAct 3 gSwap23 v) = 0 ∧
      trickEval 3 fSwap23 gSwap23 v = 0 := by
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple fSwap23_mul_gSwap23 v
    ![0, v 1 - v 2, v 2 - v 1] 0 0 (permAct_gSwap23 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by
      have hv1 := (mem_digitVectors_iff.mp hv) 1
      fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fSwap23, digitEval_three]
  simp

/-- Third row of the `(23)`-transposition table (`v 1 < v 2`): algorithmic carries
`![-1, -1, 0]`, carry vector `![9, 10, 0]`, and output `1910`. -/
theorem table_swap23_lt {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (hlt : v 1 < v 2) :
    carrySeq 3 (permAct 3 gSwap23 v) = ![-1, -1, 0] ∧
      carryVec 3 (permAct 3 gSwap23 v) = ![9, 10, 0] ∧
      trickEval 3 fSwap23 gSwap23 v = 1910 := by
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple fSwap23_mul_gSwap23 v
    ![0, v 1 - v 2, v 2 - v 1] ![9, 10, 0] ![-1, -1, 0] (permAct_gSwap23 v)
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge])
    (fun i ↦ by fin_cases i <;> simp [Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fSwap23, digitEval_three]
  norm_num

/-- Partition and `IsFormalNumberTrick` certificates for `(fSwap23, gSwap23)`. -/
theorem table_swap23_isFormalNumberTrick :
    IsFormalNumberTrick fSwap23 gSwap23 {v ∈ digitVectors 3 | v 2 < v 1} ∧
    IsFormalNumberTrick fSwap23 gSwap23 {v ∈ digitVectors 3 | v 1 = v 2} ∧
    IsFormalNumberTrick fSwap23 gSwap23 {v ∈ digitVectors 3 | v 1 < v 2} := by
  obtain ⟨hc1, hc2, hc3⟩ := carryCell_eq_of_partition3 (g := gSwap23)
    (fun v ↦ v 2 < v 1) (fun v ↦ v 1 = v 2) (fun v ↦ v 1 < v 2)
    ![0, -1, 10] 0 ![9, 10, 0]
    (by decide) (by decide) (by decide)
    (fun v ↦ by omega)
    (fun hv h ↦ (table_swap23_gt hv h).2.1)
    (fun hv h ↦ (table_swap23_eq hv h).2.1)
    (fun hv h ↦ (table_swap23_lt hv h).2.1)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc1]
    exact main_isFormalNumberTrick fSwap23_mul_gSwap23 ![0, -1, 10]
  · rw [← hc2]
    exact main_isFormalNumberTrick fSwap23_mul_gSwap23 0
  · rw [← hc3]
    exact main_isFormalNumberTrick fSwap23_mul_gSwap23 ![9, 10, 0]

/-- Spectator-friendliness classification for `(fSwap23, gSwap23)`:
`{v ∈ digitVectors 3 | v 2 < v 1}` is spectator friendly, while `{v 1 = v 2}` and `{v 1 < v 2}`
are not. -/
theorem table_swap23_spectatorFriendly :
    IsSpectatorFriendly fSwap23 gSwap23 {v ∈ digitVectors 3 | v 2 < v 1} ∧
    ¬ IsSpectatorFriendly fSwap23 gSwap23 {v ∈ digitVectors 3 | v 1 = v 2} ∧
    ¬ IsSpectatorFriendly fSwap23 gSwap23 {v ∈ digitVectors 3 | v 1 < v 2} := by
  have hv010 : (![0, 1, 0] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hv001 : (![0, 0, 1] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  refine ⟨?_, ?_, ?_⟩
  · refine spectatorFriendly_of_carrySeq_zero table_swap23_isFormalNumberTrick.1
      ⟨hv010, by decide⟩ ?_ fun v hv ↦ ?_
    · rw [(table_swap23_gt hv010 (by decide)).2.2]
      decide
    · rw [(table_swap23_gt hv.1 hv.2).1]
      rfl
  · exact not_spectatorFriendly_of_trickEval_eq_zero fun v hv ↦ (table_swap23_eq hv.1 hv.2).2.2
  · refine not_spectatorFriendly_of_carrySeq_ne_zero (v₀ := ![0, 0, 1]) ⟨hv001, by decide⟩ ?_
    rw [(table_swap23_lt hv001 (by decide)).1]
    decide

end Papers.arxiv_2509_04487
