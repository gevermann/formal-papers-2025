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

public import Papers.arxiv_2509_04487.Examples
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry Approach to Number Tricks: Rotation Table and Null-Relation Examples

This module formalizes the three-digit rotation carry table, general $n$-cycle repunit and
digit-reversal zero-divisor tricks, the $\Sigma_3$ symmetry diagram and Cayley table, multi-term
null-relation tricks, and the four-digit $D_4$ example from Sections 2 and 4 of Håkon Kolderup's
*"A symmetry approach to number tricks"* (`arXiv:2509.04487v4`) under standard Lean axioms:

- **Three-digit rotation table (`\label{table}`, `\label{ex:null-rels}`(b))**: `rho123`,
  `fRot123`, `gRot123`, `fRot123_mul_gRot123`, the seven cell evaluations `table_rot123_cell1`
  through `table_rot123_cell7` (including `carrySeq`), cell predicates `rot123CellCond`, carry
  vectors `rot123CarryVec`, carry sequences `rot123CarrySeq`, `table_rot123_carrySeq`,
  exhaustiveness `table_rot123_exhaustive`, formal number-trick certificates
  `table_rot123_isFormalNumberTrick`, and spectator-friendliness classification
  `table_rot123_spectatorFriendly`.
- **General $n$-cycle repunit and reversal tricks (`\label{ex:null-rels}`(c)–(d))**: decimal
  repunits `repunit` and `nine_mul_repunit`, general $n$-cycle divisibility `ex_null_rels_cycle`
  and `ex_null_rels_cycle_isFormalNumberTrick`, and general digit-reversal zero divisors
  `ex_null_rels_rev` and `ex_null_rels_rev_isFormalNumberTrick`.
- **Multi-term null relations, Figure `\label{figure}`, and $\Sigma_3$/$D_4$ examples**:
  `multiTrickEval`, `remark_null`, `remark_null_const_on_cell`, the triangle reflections `mu1`,
  `mu2`, `mu3` and Cayley table `figure_sigma3_cayley_table`, the $\Sigma_3$ example
  `final_example_sigma3` and `final_example_sigma3_multiTrickEval`, and the four-digit $D_4$
  example `d4Tau`, `d4Mu`, `d4Sigma`, and `final_example_d4`.

## Main declarations

- `Papers.arxiv_2509_04487.rho123`, `Papers.arxiv_2509_04487.rho123_def`,
  `Papers.arxiv_2509_04487.fRot123`, `Papers.arxiv_2509_04487.fRot123_def`,
  `Papers.arxiv_2509_04487.gRot123`, `Papers.arxiv_2509_04487.gRot123_def`,
  `Papers.arxiv_2509_04487.fRot123_mul_gRot123`
- `Papers.arxiv_2509_04487.table_rot123_cell1`, `Papers.arxiv_2509_04487.table_rot123_cell2`,
  `Papers.arxiv_2509_04487.table_rot123_cell3`, `Papers.arxiv_2509_04487.table_rot123_cell4`,
  `Papers.arxiv_2509_04487.table_rot123_cell5`, `Papers.arxiv_2509_04487.table_rot123_cell6`,
  `Papers.arxiv_2509_04487.table_rot123_cell7`
- `Papers.arxiv_2509_04487.rot123CellCond`, `Papers.arxiv_2509_04487.rot123CellCond_def`,
  `Papers.arxiv_2509_04487.table_rot123_exhaustive`,
  `Papers.arxiv_2509_04487.rot123CarryVec`, `Papers.arxiv_2509_04487.rot123CarryVec_def`,
  `Papers.arxiv_2509_04487.rot123CarrySeq`, `Papers.arxiv_2509_04487.rot123CarrySeq_def`,
  `Papers.arxiv_2509_04487.table_rot123_carrySeq`,
  `Papers.arxiv_2509_04487.table_rot123_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.table_rot123_spectatorFriendly`
- `Papers.arxiv_2509_04487.repunit`, `Papers.arxiv_2509_04487.repunit_def`,
  `Papers.arxiv_2509_04487.nine_mul_repunit`, `Papers.arxiv_2509_04487.ex_null_rels_cycle`,
  `Papers.arxiv_2509_04487.ex_null_rels_cycle_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.ex_null_rels_rev`,
  `Papers.arxiv_2509_04487.ex_null_rels_rev_isFormalNumberTrick`
- `Papers.arxiv_2509_04487.multiTrickEval`, `Papers.arxiv_2509_04487.multiTrickEval_def`,
  `Papers.arxiv_2509_04487.remark_null`, `Papers.arxiv_2509_04487.remark_null_const_on_cell`,
  `Papers.arxiv_2509_04487.mu1`, `Papers.arxiv_2509_04487.mu1_def`,
  `Papers.arxiv_2509_04487.mu2`, `Papers.arxiv_2509_04487.mu2_def`,
  `Papers.arxiv_2509_04487.mu3`, `Papers.arxiv_2509_04487.mu3_def`,
  `Papers.arxiv_2509_04487.figure_sigma3_cayley_table`,
  `Papers.arxiv_2509_04487.final_example_sigma3`,
  `Papers.arxiv_2509_04487.final_example_sigma3_multiTrickEval`,
  `Papers.arxiv_2509_04487.d4Tau`, `Papers.arxiv_2509_04487.d4Tau_def`,
  `Papers.arxiv_2509_04487.d4Mu`, `Papers.arxiv_2509_04487.d4Mu_def`,
  `Papers.arxiv_2509_04487.d4Sigma`, `Papers.arxiv_2509_04487.d4Sigma_def`,
  `Papers.arxiv_2509_04487.final_example_d4`

## Source correspondence

- `number_tricks.tex`:
  - Section 2 (`\label{ex:null-rels}`(b)–(d)): `table_rot123_spectatorFriendly`, `repunit`,
    `nine_mul_repunit`, `ex_null_rels_cycle`, `ex_null_rels_cycle_isFormalNumberTrick`,
    `ex_null_rels_rev`, `ex_null_rels_rev_isFormalNumberTrick`.
  - Section 4: `rho123`, `fRot123`, `gRot123`, `fRot123_mul_gRot123`,
    `table_rot123_cell1`–`table_rot123_cell7`, `rot123CellCond`, `table_rot123_exhaustive`,
    `rot123CarryVec`, `rot123CarrySeq`, `table_rot123_carrySeq`,
    `table_rot123_isFormalNumberTrick`, `table_rot123_spectatorFriendly`.
  - Section 4 (`\label{remark:null}`, final $\Sigma_3$ example, and $D_4$
    four-digit example): `multiTrickEval`, `remark_null`, `remark_null_const_on_cell`,
    `mu1`, `mu2`, `mu3`, `figure_sigma3_cayley_table`, `final_example_sigma3`,
    `final_example_sigma3_multiTrickEval`, `d4Tau`, `d4Mu`, `d4Sigma`, `final_example_d4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_04487

open PaperLib

/-! ### Private Helpers for 3- and 4-Digit Carry Calculations and Group Ring Identities -/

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

private lemma permAct_four_single (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℤ) :
    permAct 4 (MonoidAlgebra.single σ 1) v =
      ![v (σ.symm 0), v (σ.symm 1), v (σ.symm 2), v (σ.symm 3)] := by
  rw [permAct_single]
  ext i
  fin_cases i <;> simp

private lemma digitEval_three (x₀ x₁ x₂ : ℤ) :
    digitEval 3 ![x₀, x₁, x₂] = 100 * x₀ + 10 * x₁ + x₂ := by
  rw [digitEval_apply, Fin.sum_univ_three]
  change x₀ * 10 ^ (3 - 1 - 0) + x₁ * 10 ^ (3 - 1 - 1) + x₂ * 10 ^ (3 - 1 - 2) =
    100 * x₀ + 10 * x₁ + x₂
  ring

private lemma digitEval_four (x₀ x₁ x₂ x₃ : ℤ) :
    digitEval 4 ![x₀, x₁, x₂, x₃] = 1000 * x₀ + 100 * x₁ + 10 * x₂ + x₃ := by
  rw [digitEval_apply, Fin.sum_univ_four]
  change x₀ * 10 ^ (4 - 1 - 0) + x₁ * 10 ^ (4 - 1 - 1) + x₂ * 10 ^ (4 - 1 - 2) +
    x₃ * 10 ^ (4 - 1 - 3) = 1000 * x₀ + 100 * x₁ + 10 * x₂ + x₃
  ring

private lemma vec3_add (a₀ a₁ a₂ b₀ b₁ b₂ : ℤ) :
    ![a₀, a₁, a₂] + ![b₀, b₁, b₂] = ![a₀ + b₀, a₁ + b₁, a₂ + b₂] := by
  ext i
  fin_cases i <;> rfl

private lemma vec4_add (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℤ) :
    ![a₀, a₁, a₂, a₃] + ![b₀, b₁, b₂, b₃] =
      ![a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃] := by
  ext i
  fin_cases i <;> rfl

private lemma nextCarry_three (k : Fin 3 → ℤ) (i : Fin 3) :
    Int.nextCarry k i = ![k 1, k 2, 0] i := by
  fin_cases i
  · exact Int.nextCarry_of_lt (by decide)
  · exact Int.nextCarry_of_lt (by decide)
  · exact Int.nextCarry_of_ge (by decide)

private lemma nextCarry_four (k : Fin 4 → ℤ) (i : Fin 4) :
    Int.nextCarry k i = ![k 1, k 2, k 3, 0] i := by
  fin_cases i
  · exact Int.nextCarry_of_lt (by decide)
  · exact Int.nextCarry_of_lt (by decide)
  · exact Int.nextCarry_of_lt (by decide)
  · exact Int.nextCarry_of_ge (by decide)

private lemma carrySeq_and_carryVec_eq {n : ℕ} (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v u c k : Fin n → ℤ) (hu : permAct n g v = u)
    (hc : ∀ i, c i = Int.nextCarry k i - 10 * k i)
    (hineq : ∀ i, 10 * k i ≤ u i + Int.nextCarry k i ∧
      u i + Int.nextCarry k i ≤ 10 * k i + 9) :
    carrySeq n (permAct n g v) = k ∧
      carryVec n (permAct n g v) = c ∧
      normalize n (permAct n g v) = u + c := by
  have hseq : carrySeq n (permAct n g v) = k := by
    apply carrySeq_eq_of_linear_ineq n g c v k hc
    rw [hu]
    exact hineq
  have hvec : carryVec n (permAct n g v) = c := by
    ext i
    rw [carryVec_apply_eq, hseq]
    exact (hc i).symm
  have hnorm : normalize n (permAct n g v) = u + c := by
    rw [normalize_eq_add_carryVec, hvec, hu]
  exact ⟨hseq, hvec, hnorm⟩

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
  obtain ⟨hseq, hvec, hnorm⟩ := carrySeq_and_carryVec_eq g v u c k hu hc hineq
  have htrick : trickEval 3 f g v = digitEval 3 (permAct 3 f c) := by
    rw [main_number_trick hfg v, hvec]
  exact ⟨hseq, hvec, hnorm, htrick⟩

private lemma carry_eval_triple_coords {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))}
    (hfg : f * g = 0) (v : Fin 3 → ℤ) (u₀ u₁ u₂ c₀ c₁ c₂ k₀ k₁ k₂ : ℤ)
    (hu : permAct 3 g v = ![u₀, u₁, u₂])
    (hc₀ : c₀ = k₁ - 10 * k₀) (hc₁ : c₁ = k₂ - 10 * k₁) (hc₂ : c₂ = -10 * k₂)
    (hi₀ : 10 * k₀ ≤ u₀ + k₁ ∧ u₀ + k₁ ≤ 10 * k₀ + 9)
    (hi₁ : 10 * k₁ ≤ u₁ + k₂ ∧ u₁ + k₂ ≤ 10 * k₁ + 9)
    (hi₂ : 10 * k₂ ≤ u₂ ∧ u₂ ≤ 10 * k₂ + 9) :
    carrySeq 3 (permAct 3 g v) = ![k₀, k₁, k₂] ∧
      carryVec 3 (permAct 3 g v) = ![c₀, c₁, c₂] ∧
      normalize 3 (permAct 3 g v) = ![u₀ + c₀, u₁ + c₁, u₂ + c₂] ∧
      trickEval 3 f g v = digitEval 3 (permAct 3 f ![c₀, c₁, c₂]) := by
  have hc : ∀ i : Fin 3, (![c₀, c₁, c₂] : Fin 3 → ℤ) i =
      Int.nextCarry ![k₀, k₁, k₂] i - 10 * (![k₀, k₁, k₂] : Fin 3 → ℤ) i := by
    intro i
    rw [nextCarry_three]
    fin_cases i
    · exact hc₀
    · exact hc₁
    · change c₂ = 0 - 10 * k₂
      omega
  have hineq : ∀ i : Fin 3,
      10 * (![k₀, k₁, k₂] : Fin 3 → ℤ) i ≤
        (![u₀, u₁, u₂] : Fin 3 → ℤ) i + Int.nextCarry ![k₀, k₁, k₂] i ∧
      (![u₀, u₁, u₂] : Fin 3 → ℤ) i + Int.nextCarry ![k₀, k₁, k₂] i ≤
        10 * (![k₀, k₁, k₂] : Fin 3 → ℤ) i + 9 := by
    intro i
    rw [nextCarry_three]
    fin_cases i
    · exact hi₀
    · exact hi₁
    · change 10 * k₂ ≤ u₂ + 0 ∧ u₂ + 0 ≤ 10 * k₂ + 9
      omega
  obtain ⟨hseq, hvec, hnorm, htrick⟩ := carry_eval_triple hfg v
    ![u₀, u₁, u₂] ![c₀, c₁, c₂] ![k₀, k₁, k₂] hu hc hineq
  refine ⟨hseq, hvec, ?_, htrick⟩
  rw [hnorm, vec3_add]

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

/-! ### 1. Three-Digit Rotation Trick Table for `(123)` -/

/-- The 3-cycle `finRotate 3` in `Equiv.Perm (Fin 3)`. -/
@[expose] def rho123 : Equiv.Perm (Fin 3) :=
  finRotate 3

/-- Definitional equality for `rho123`. -/
theorem rho123_def : rho123 = finRotate 3 :=
  rfl

/-- Left factor `1 + rho123 + rho123 ^ 2` of the 3-cycle trick in
`MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`. -/
@[expose] noncomputable def fRot123 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  1 + MonoidAlgebra.single rho123 1 + MonoidAlgebra.single (rho123 ^ 2) 1

/-- Definitional equality for `fRot123`. -/
theorem fRot123_def :
    fRot123 = 1 + MonoidAlgebra.single rho123 1 + MonoidAlgebra.single (rho123 ^ 2) 1 :=
  rfl

/-- Right factor `1 - rho123` of the 3-cycle trick in
`MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`. -/
@[expose] noncomputable def gRot123 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  1 - MonoidAlgebra.single rho123 1

/-- Definitional equality for `gRot123`. -/
theorem gRot123_def : gRot123 = 1 - MonoidAlgebra.single rho123 1 :=
  rfl

/-- Zero-divisor relation `fRot123 * gRot123 = 0` in
`MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`. -/
theorem fRot123_mul_gRot123 : fRot123 * gRot123 = 0 := by
  have hsq : rho123 * rho123 = rho123 ^ 2 := (sq rho123).symm
  have hcube : rho123 ^ 2 * rho123 = 1 := by decide
  rw [fRot123_def, gRot123_def, add_mul, add_mul, mul_sub, mul_sub, mul_sub, one_mul, mul_one,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hsq, hcube, mul_one,
    ← MonoidAlgebra.one_def]
  simp only [one_mul, mul_one]
  abel_nf

private lemma permAct_gRot123 (v : Fin 3 → ℤ) :
    permAct 3 gRot123 v = ![v 0 - v 2, v 1 - v 0, v 2 - v 1] := by
  rw [gRot123_def, permAct_sub, permAct_one, permAct_three_single]
  have h0 : rho123.symm 0 = 2 := by decide
  have h1 : rho123.symm 1 = 0 := by decide
  have h2 : rho123.symm 2 = 1 := by decide
  rw [h0, h1, h2]
  ext i
  fin_cases i <;> rfl

private lemma permAct_fRot123 (v : Fin 3 → ℤ) :
    permAct 3 fRot123 v =
      ![v 0 + v 2 + v 1, v 1 + v 0 + v 2, v 2 + v 1 + v 0] := by
  rw [fRot123_def, permAct_add, permAct_add, permAct_one, permAct_three_single,
    permAct_three_single]
  have h0 : rho123.symm 0 = 2 := by decide
  have h1 : rho123.symm 1 = 0 := by decide
  have h2 : rho123.symm 2 = 1 := by decide
  have k0 : (rho123 ^ 2).symm 0 = 1 := by decide
  have k1 : (rho123 ^ 2).symm 1 = 2 := by decide
  have k2 : (rho123 ^ 2).symm 2 = 0 := by decide
  rw [h0, h1, h2, k0, k1, k2]
  ext i
  fin_cases i <;> rfl

/-- Cell 1 of the `(123)`-rotation table (`v 0 = v 1 ∧ v 1 = v 2`): algorithmic carry sequence
`0`, carry vector `0`, and output `0`. -/
theorem table_rot123_cell1 {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3)
    (h : v 0 = v 1 ∧ v 1 = v 2) :
    carrySeq 3 (permAct 3 gRot123 v) = 0 ∧
      carryVec 3 (permAct 3 gRot123 v) = 0 ∧
      trickEval 3 fRot123 gRot123 v = 0 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple_coords fRot123_mul_gRot123 v
    (v 0 - v 2) (v 1 - v 0) (v 2 - v 1) 0 0 0 0 0 0 (permAct_gRot123 v)
    (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  have hzero : (![0, 0, 0] : Fin 3 → ℤ) = 0 := by decide
  rw [hzero] at hseq hvec htrick
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fRot123, digitEval_three]
  norm_num

/-- Cell 2 of the `(123)`-rotation table (`v 2 ≤ v 0 ∧ v 0 < v 1`): algorithmic carry sequence
`![0, 0, -1]`, carry vector `![0, -1, 10]`, and output `999`. -/
theorem table_rot123_cell2 {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3)
    (h : v 2 ≤ v 0 ∧ v 0 < v 1) :
    carrySeq 3 (permAct 3 gRot123 v) = ![0, 0, -1] ∧
      carryVec 3 (permAct 3 gRot123 v) = ![0, -1, 10] ∧
      trickEval 3 fRot123 gRot123 v = 999 := by
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple_coords fRot123_mul_gRot123 v
    (v 0 - v 2) (v 1 - v 0) (v 2 - v 1) 0 (-1) 10 0 0 (-1) (permAct_gRot123 v)
    (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fRot123, digitEval_three]
  norm_num

/-- Cell 3 of the `(123)`-rotation table (`v 1 ≤ v 2 ∧ v 2 < v 0`): algorithmic carry sequence
`![0, -1, 0]`, carry vector `![-1, 10, 0]`, and output `999`. -/
theorem table_rot123_cell3 {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3)
    (h : v 1 ≤ v 2 ∧ v 2 < v 0) :
    carrySeq 3 (permAct 3 gRot123 v) = ![0, -1, 0] ∧
      carryVec 3 (permAct 3 gRot123 v) = ![-1, 10, 0] ∧
      trickEval 3 fRot123 gRot123 v = 999 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple_coords fRot123_mul_gRot123 v
    (v 0 - v 2) (v 1 - v 0) (v 2 - v 1) (-1) 10 0 0 (-1) 0 (permAct_gRot123 v)
    (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fRot123, digitEval_three]
  norm_num

/-- Cell 4 of the `(123)`-rotation table (`v 2 < v 1 ∧ v 1 ≤ v 0`): algorithmic carry sequence
`![0, -1, -1]`, carry vector `![-1, 9, 10]`, and output `1998`. -/
theorem table_rot123_cell4 {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3)
    (h : v 2 < v 1 ∧ v 1 ≤ v 0) :
    carrySeq 3 (permAct 3 gRot123 v) = ![0, -1, -1] ∧
      carryVec 3 (permAct 3 gRot123 v) = ![-1, 9, 10] ∧
      trickEval 3 fRot123 gRot123 v = 1998 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple_coords fRot123_mul_gRot123 v
    (v 0 - v 2) (v 1 - v 0) (v 2 - v 1) (-1) 9 10 0 (-1) (-1) (permAct_gRot123 v)
    (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fRot123, digitEval_three]
  norm_num

/-- Cell 5 of the `(123)`-rotation table (`v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 0 < v 2`): algorithmic carry
sequence `![-1, 0, 0]`, carry vector `![10, 0, 0]`, and output `1110`. -/
theorem table_rot123_cell5 {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3)
    (h : v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 0 < v 2) :
    carrySeq 3 (permAct 3 gRot123 v) = ![-1, 0, 0] ∧
      carryVec 3 (permAct 3 gRot123 v) = ![10, 0, 0] ∧
      trickEval 3 fRot123 gRot123 v = 1110 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple_coords fRot123_mul_gRot123 v
    (v 0 - v 2) (v 1 - v 0) (v 2 - v 1) 10 0 0 (-1) 0 0 (permAct_gRot123 v)
    (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fRot123, digitEval_three]
  norm_num

/-- Cell 6 of the `(123)`-rotation table (`v 0 < v 2 ∧ v 2 < v 1`): algorithmic carry sequence
`![-1, 0, -1]`, carry vector `![10, -1, 10]`, and output `2109`. -/
theorem table_rot123_cell6 {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3)
    (h : v 0 < v 2 ∧ v 2 < v 1) :
    carrySeq 3 (permAct 3 gRot123 v) = ![-1, 0, -1] ∧
      carryVec 3 (permAct 3 gRot123 v) = ![10, -1, 10] ∧
      trickEval 3 fRot123 gRot123 v = 2109 := by
  have hv0 := (mem_digitVectors_iff.mp hv) 0
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple_coords fRot123_mul_gRot123 v
    (v 0 - v 2) (v 1 - v 0) (v 2 - v 1) 10 (-1) 10 (-1) 0 (-1) (permAct_gRot123 v)
    (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fRot123, digitEval_three]
  norm_num

/-- Cell 7 of the `(123)`-rotation table (`v 1 < v 0 ∧ v 0 ≤ v 2`): algorithmic carry sequence
`![-1, -1, 0]`, carry vector `![9, 10, 0]`, and output `2109`. -/
theorem table_rot123_cell7 {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3)
    (h : v 1 < v 0 ∧ v 0 ≤ v 2) :
    carrySeq 3 (permAct 3 gRot123 v) = ![-1, -1, 0] ∧
      carryVec 3 (permAct 3 gRot123 v) = ![9, 10, 0] ∧
      trickEval 3 fRot123 gRot123 v = 2109 := by
  have hv1 := (mem_digitVectors_iff.mp hv) 1
  have hv2 := (mem_digitVectors_iff.mp hv) 2
  obtain ⟨hseq, hvec, _, htrick⟩ := carry_eval_triple_coords fRot123_mul_gRot123 v
    (v 0 - v 2) (v 1 - v 0) (v 2 - v 1) 9 10 0 (-1) (-1) 0 (permAct_gRot123 v)
    (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  refine ⟨hseq, hvec, ?_⟩
  rw [htrick, permAct_fRot123, digitEval_three]
  norm_num

/-- Indexed family of the seven linear-inequality cell conditions for the `(123)`-rotation
trick. -/
@[expose] def rot123CellCond (idx : Fin 7) (v : Fin 3 → ℤ) : Prop :=
  match idx with
  | 0 => v 0 = v 1 ∧ v 1 = v 2
  | 1 => v 2 ≤ v 0 ∧ v 0 < v 1
  | 2 => v 1 ≤ v 2 ∧ v 2 < v 0
  | 3 => v 2 < v 1 ∧ v 1 ≤ v 0
  | 4 => v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 0 < v 2
  | 5 => v 0 < v 2 ∧ v 2 < v 1
  | 6 => v 1 < v 0 ∧ v 0 ≤ v 2

/-- Definitional equality for `rot123CellCond`. -/
theorem rot123CellCond_def (idx : Fin 7) (v : Fin 3 → ℤ) :
    rot123CellCond idx v =
      match idx with
      | 0 => v 0 = v 1 ∧ v 1 = v 2
      | 1 => v 2 ≤ v 0 ∧ v 0 < v 1
      | 2 => v 1 ≤ v 2 ∧ v 2 < v 0
      | 3 => v 2 < v 1 ∧ v 1 ≤ v 0
      | 4 => v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 0 < v 2
      | 5 => v 0 < v 2 ∧ v 2 < v 1
      | 6 => v 1 < v 0 ∧ v 0 ≤ v 2 :=
  rfl

/-- Exhaustiveness and pairwise disjointness of the seven cell conditions for the
`(123)`-rotation trick on all vectors `v : Fin 3 → ℤ`. -/
theorem table_rot123_exhaustive (v : Fin 3 → ℤ) :
    (∃! i : Fin 7, rot123CellCond i v) ∧
      ((v 0 = v 1 ∧ v 1 = v 2) ∨
       (v 2 ≤ v 0 ∧ v 0 < v 1) ∨
       (v 1 ≤ v 2 ∧ v 2 < v 0) ∨
       (v 2 < v 1 ∧ v 1 ≤ v 0) ∨
       (v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 0 < v 2) ∨
       (v 0 < v 2 ∧ v 2 < v 1) ∨
       (v 1 < v 0 ∧ v 0 ≤ v 2)) := by
  have hdisj : (v 0 = v 1 ∧ v 1 = v 2) ∨
      (v 2 ≤ v 0 ∧ v 0 < v 1) ∨
      (v 1 ≤ v 2 ∧ v 2 < v 0) ∨
      (v 2 < v 1 ∧ v 1 ≤ v 0) ∨
      (v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 0 < v 2) ∨
      (v 0 < v 2 ∧ v 2 < v 1) ∨
      (v 1 < v 0 ∧ v 0 ≤ v 2) := by
    omega
  have huniq : ∀ i j : Fin 7, rot123CellCond i v → rot123CellCond j v → i = j := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp only [rot123CellCond] at hi hj <;> first | rfl | omega
  refine ⟨?_, hdisj⟩
  rcases hdisj with h | h | h | h | h | h | h
  · exact ⟨0, h, fun j hj ↦ huniq j 0 hj h⟩
  · exact ⟨1, h, fun j hj ↦ huniq j 1 hj h⟩
  · exact ⟨2, h, fun j hj ↦ huniq j 2 hj h⟩
  · exact ⟨3, h, fun j hj ↦ huniq j 3 hj h⟩
  · exact ⟨4, h, fun j hj ↦ huniq j 4 hj h⟩
  · exact ⟨5, h, fun j hj ↦ huniq j 5 hj h⟩
  · exact ⟨6, h, fun j hj ↦ huniq j 6 hj h⟩

/-- Indexed family of the seven carry vectors for the `(123)`-rotation trick. -/
@[expose] def rot123CarryVec (idx : Fin 7) : Fin 3 → ℤ :=
  match idx with
  | 0 => 0
  | 1 => ![0, -1, 10]
  | 2 => ![-1, 10, 0]
  | 3 => ![-1, 9, 10]
  | 4 => ![10, 0, 0]
  | 5 => ![10, -1, 10]
  | 6 => ![9, 10, 0]

/-- Definitional equality for `rot123CarryVec`. -/
theorem rot123CarryVec_def (idx : Fin 7) :
    rot123CarryVec idx =
      match idx with
      | 0 => 0
      | 1 => ![0, -1, 10]
      | 2 => ![-1, 10, 0]
      | 3 => ![-1, 9, 10]
      | 4 => ![10, 0, 0]
      | 5 => ![10, -1, 10]
      | 6 => ![9, 10, 0] :=
  rfl

/-- Indexed family of the seven algorithmic carry sequences `(c_1, c_2, c_3)` for the
`(123)`-rotation trick. -/
@[expose] def rot123CarrySeq (idx : Fin 7) : Fin 3 → ℤ :=
  match idx with
  | 0 => 0
  | 1 => ![0, 0, -1]
  | 2 => ![0, -1, 0]
  | 3 => ![0, -1, -1]
  | 4 => ![-1, 0, 0]
  | 5 => ![-1, 0, -1]
  | 6 => ![-1, -1, 0]

/-- Definitional equality for `rot123CarrySeq`. -/
theorem rot123CarrySeq_def (idx : Fin 7) :
    rot123CarrySeq idx =
      match idx with
      | 0 => 0
      | 1 => ![0, 0, -1]
      | 2 => ![0, -1, 0]
      | 3 => ![0, -1, -1]
      | 4 => ![-1, 0, 0]
      | 5 => ![-1, 0, -1]
      | 6 => ![-1, -1, 0] :=
  rfl

private lemma rot123CarryVec_inj : Function.Injective rot123CarryVec := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij (by decide)

private lemma carryVec_rot123_eq {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (i : Fin 7)
    (hi : rot123CellCond i v) :
    carryVec 3 (permAct 3 gRot123 v) = rot123CarryVec i := by
  fin_cases i
  · exact (table_rot123_cell1 hv hi).2.1
  · exact (table_rot123_cell2 hv hi).2.1
  · exact (table_rot123_cell3 hv hi).2.1
  · exact (table_rot123_cell4 hv hi).2.1
  · exact (table_rot123_cell5 hv hi).2.1
  · exact (table_rot123_cell6 hv hi).2.1
  · exact (table_rot123_cell7 hv hi).2.1

/-- On each cell `{v ∈ digitVectors 3 | rot123CellCond i v}` of the `(123)`-rotation table,
the algorithmic carry sequence `carrySeq 3 (permAct 3 gRot123 v)` equals `rot123CarrySeq i`. -/
theorem table_rot123_carrySeq {v : Fin 3 → ℤ} (hv : v ∈ digitVectors 3) (i : Fin 7)
    (hi : rot123CellCond i v) :
    carrySeq 3 (permAct 3 gRot123 v) = rot123CarrySeq i := by
  fin_cases i
  · exact (table_rot123_cell1 hv hi).1
  · exact (table_rot123_cell2 hv hi).1
  · exact (table_rot123_cell3 hv hi).1
  · exact (table_rot123_cell4 hv hi).1
  · exact (table_rot123_cell5 hv hi).1
  · exact (table_rot123_cell6 hv hi).1
  · exact (table_rot123_cell7 hv hi).1

/-- Identification of the seven carry cells of `gRot123` and `IsFormalNumberTrick` certificates
on all seven cells. -/
theorem table_rot123_isFormalNumberTrick :
    (∀ i : Fin 7,
      carryCell 3 gRot123 (rot123CarryVec i) = {v ∈ digitVectors 3 | rot123CellCond i v}) ∧
    (∀ i : Fin 7,
      IsFormalNumberTrick fRot123 gRot123 {v ∈ digitVectors 3 | rot123CellCond i v}) := by
  have hcell : ∀ i : Fin 7,
      carryCell 3 gRot123 (rot123CarryVec i) = {v ∈ digitVectors 3 | rot123CellCond i v} := by
    intro i
    ext v
    rw [mem_carryCell_iff]
    refine ⟨fun ⟨hv, hcv⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hi⟩ ↦ ⟨hv, carryVec_rot123_eq hv i hi⟩⟩
    obtain ⟨⟨j, hj, _⟩, _⟩ := table_rot123_exhaustive v
    have hij : j = i := rot123CarryVec_inj ((carryVec_rot123_eq hv j hj).symm.trans hcv)
    rwa [← hij]
  refine ⟨hcell, fun i ↦ ?_⟩
  rw [← hcell i]
  exact main_isFormalNumberTrick fRot123_mul_gRot123 (rot123CarryVec i)

/-- Spectator-friendliness classification across all seven cells of the `(123)`-rotation table:
cells `1`, `2`, `3` (`c ≤ a < b`, `b ≤ c < a`, and `c < b ≤ a`, matching `\label{ex:null-rels}`(b))
are spectator friendly, whereas cells `0`, `4`, `5`, `6` are not. -/
theorem table_rot123_spectatorFriendly :
    IsSpectatorFriendly fRot123 gRot123 {v ∈ digitVectors 3 | rot123CellCond 1 v} ∧
    IsSpectatorFriendly fRot123 gRot123 {v ∈ digitVectors 3 | rot123CellCond 2 v} ∧
    IsSpectatorFriendly fRot123 gRot123 {v ∈ digitVectors 3 | rot123CellCond 3 v} ∧
    IsSpectatorFriendly fRot123 gRot123 {v ∈ digitVectors 3 | v 2 < v 1 ∧ v 1 ≤ v 0} ∧
    ¬ IsSpectatorFriendly fRot123 gRot123 {v ∈ digitVectors 3 | rot123CellCond 0 v} ∧
    ¬ IsSpectatorFriendly fRot123 gRot123 {v ∈ digitVectors 3 | rot123CellCond 4 v} ∧
    ¬ IsSpectatorFriendly fRot123 gRot123 {v ∈ digitVectors 3 | rot123CellCond 5 v} ∧
    ¬ IsSpectatorFriendly fRot123 gRot123 {v ∈ digitVectors 3 | rot123CellCond 6 v} := by
  have hf := table_rot123_isFormalNumberTrick.2
  have hv010 : (![0, 1, 0] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hv100 : (![1, 0, 0] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hv110 : (![1, 1, 0] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hv001 : (![0, 0, 1] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hv021 : (![0, 2, 1] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hv101 : (![1, 0, 1] : Fin 3 → ℤ) ∈ digitVectors 3 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hcell3 : IsSpectatorFriendly fRot123 gRot123 {v ∈ digitVectors 3 | rot123CellCond 3 v} := by
    refine spectatorFriendly_of_carrySeq_zero (hf 3)
      ⟨hv110, by rw [rot123CellCond_def]; decide⟩ ?_ fun v hv ↦ ?_
    · rw [(table_rot123_cell4 hv110 (by decide)).2.2]
      decide
    · rw [table_rot123_carrySeq hv.1 3 hv.2]
      rfl
  refine ⟨?_, ?_, hcell3, hcell3, ?_, ?_, ?_, ?_⟩
  · refine spectatorFriendly_of_carrySeq_zero (hf 1)
      ⟨hv010, by rw [rot123CellCond_def]; decide⟩ ?_ fun v hv ↦ ?_
    · rw [(table_rot123_cell2 hv010 (by decide)).2.2]
      decide
    · rw [table_rot123_carrySeq hv.1 1 hv.2]
      rfl
  · refine spectatorFriendly_of_carrySeq_zero (hf 2)
      ⟨hv100, by rw [rot123CellCond_def]; decide⟩ ?_ fun v hv ↦ ?_
    · rw [(table_rot123_cell3 hv100 (by decide)).2.2]
      decide
    · rw [table_rot123_carrySeq hv.1 2 hv.2]
      rfl
  · exact not_spectatorFriendly_of_trickEval_eq_zero fun v hv ↦
      (table_rot123_cell1 hv.1 hv.2).2.2
  · refine not_spectatorFriendly_of_carrySeq_ne_zero (v₀ := ![0, 0, 1])
      ⟨hv001, by rw [rot123CellCond_def]; decide⟩ ?_
    rw [table_rot123_carrySeq hv001 4 (by rw [rot123CellCond_def]; decide)]
    decide
  · refine not_spectatorFriendly_of_carrySeq_ne_zero (v₀ := ![0, 2, 1])
      ⟨hv021, by rw [rot123CellCond_def]; decide⟩ ?_
    rw [table_rot123_carrySeq hv021 5 (by rw [rot123CellCond_def]; decide)]
    decide
  · refine not_spectatorFriendly_of_carrySeq_ne_zero (v₀ := ![1, 0, 1])
      ⟨hv101, by rw [rot123CellCond_def]; decide⟩ ?_
    rw [table_rot123_carrySeq hv101 6 (by rw [rot123CellCond_def]; decide)]
    decide

/-! ### 2. General $n$-Cycle Repunit Trick and Generalized Reversal Trick -/

/-- The $n$-th decimal repunit `repunit n = ∑ m ∈ Finset.range n, (10 : ℤ) ^ m`. -/
@[expose] def repunit (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range n, (10 : ℤ) ^ m

/-- Definitional equality for `repunit`. -/
theorem repunit_def (n : ℕ) :
    repunit n = ∑ m ∈ Finset.range n, (10 : ℤ) ^ m :=
  rfl

/-- Algebraic identity `9 * repunit n = 10 ^ n - 1`. -/
theorem nine_mul_repunit (n : ℕ) : 9 * repunit n = 10 ^ n - 1 := by
  rw [repunit_def, Finset.mul_sum]
  have hterm : ∀ m : ℕ, (9 : ℤ) * (10 : ℤ) ^ m = (10 : ℤ) ^ (m + 1) - (10 : ℤ) ^ m := by
    intro m
    rw [pow_succ']
    ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun m ↦ (10 : ℤ) ^ m) n, pow_zero]

private lemma permAct_sum {ι : Type*} (s : Finset ι) (n : ℕ)
    (h : ι → MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (v : Fin n → ℤ) :
    permAct n (∑ i ∈ s, h i) v = ∑ i ∈ s, permAct n (h i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [permAct_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, permAct_add, ih]

private lemma permAct_map_add (n : ℕ) (f : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (u w : Fin n → ℤ) :
    permAct n f (u + w) = permAct n f u + permAct n f w := by
  rw [permAct_def, permAct_def, permAct_def]
  exact (permActHom n f).map_add u w

private lemma finRotate_pow_lt_apply (m j : ℕ) (hj : j < m + 1) (x : Fin (m + 1)) :
    (finRotate (m + 1) ^ j) x = x + ⟨j, hj⟩ := by
  induction j with
  | zero =>
    have h0 : (⟨0, hj⟩ : Fin (m + 1)) = 0 := rfl
    rw [pow_zero, Equiv.Perm.one_apply, h0, add_zero]
  | succ j ih =>
    have hj' : j < m + 1 := Nat.lt_of_succ_lt hj
    have hsucc : (⟨j + 1, hj⟩ : Fin (m + 1)) = ⟨j, hj'⟩ + 1 := by
      ext
      simp [Fin.add_def, Nat.mod_eq_of_lt hj]
    rw [pow_succ', Equiv.Perm.mul_apply, ih hj', finRotate_apply, hsucc, add_assoc]

private lemma finRotate_pow_self (m : ℕ) :
    finRotate (m + 1) ^ (m + 1) = 1 := by
  ext x
  have hm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  have hlast : Fin.last m + 1 = 0 := Fin.ext (by simp [Fin.add_def])
  rw [pow_succ', Equiv.Perm.mul_apply, finRotate_pow_lt_apply m m (Nat.lt_succ_self m) x,
    finRotate_apply, hm, add_assoc, hlast, add_zero, Equiv.Perm.one_apply]

private lemma finRotate_pow_symm_apply (m : ℕ) (i j : Fin (m + 1)) :
    (finRotate (m + 1) ^ i.val).symm j = j - i := by
  apply (finRotate (m + 1) ^ i.val).symm_apply_eq.mpr
  rw [finRotate_pow_lt_apply m i.val i.isLt (j - i), Fin.eta, sub_add_cancel]

/-- General $n$-cycle repunit trick: for `1 ≤ n` and `ρ = finRotate n`, the elements
`f = ∑ i ∈ Finset.range n, single (ρ ^ i) 1` and `g = 1 - single ρ 1` satisfy `f * g = 0`, and
`repunit n` divides `trickEval n f g v` for every `v : Fin n → ℤ`. -/
theorem ex_null_rels_cycle {n : ℕ} (hn : 1 ≤ n) :
    let ρ := finRotate n
    let f : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) :=
      ∑ i ∈ Finset.range n, MonoidAlgebra.single (ρ ^ i) 1
    let g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) :=
      1 - MonoidAlgebra.single ρ 1
    f * g = 0 ∧ ∀ v : Fin n → ℤ, repunit n ∣ trickEval n f g v := by
  have hne : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  intro ρ f g
  have hfg : f * g = 0 := by
    have hmul : f * MonoidAlgebra.single ρ (1 : ℤ) =
        ∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (ρ ^ (i + 1)) (1 : ℤ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MonoidAlgebra.single_mul_single, ← pow_succ, mul_one]
    rw [mul_sub, mul_one, hmul]
    dsimp [f]
    rw [← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun i ↦ MonoidAlgebra.single (ρ ^ i) (1 : ℤ)) (m + 1),
      pow_zero, finRotate_pow_self m, sub_self]
  refine ⟨hfg, fun v ↦ ?_⟩
  rw [main_number_trick hfg v]
  set w : Fin (m + 1) → ℤ := carryVec (m + 1) (permAct (m + 1) g v)
  have hcoord : ∀ j : Fin (m + 1), permAct (m + 1) f w j = ∑ k : Fin (m + 1), w k := by
    intro j
    have hf_univ : f = ∑ i : Fin (m + 1), MonoidAlgebra.single (ρ ^ i.val) (1 : ℤ) := by
      dsimp [f]
      rw [Finset.sum_range]
    rw [hf_univ, permAct_sum, Finset.sum_apply]
    have hterm :
        (∑ i : Fin (m + 1),
          permAct (m + 1) (MonoidAlgebra.single (ρ ^ i.val) (1 : ℤ)) w j) =
        ∑ i : Fin (m + 1), w (j - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [permAct_single]
      dsimp only
      rw [one_mul, finRotate_pow_symm_apply]
    rw [hterm]
    exact Equiv.sum_comp (Equiv.subLeft j) w
  have heval : digitEval (m + 1) (permAct (m + 1) f w) =
      (∑ k : Fin (m + 1), w k) * repunit (m + 1) := by
    rw [digitEval_apply]
    simp_rw [hcoord]
    rw [← Finset.mul_sum, repunit_def]
    congr 1
    refine (Equiv.sum_comp Fin.revPerm
      (fun k : Fin (m + 1) ↦ (10 : ℤ) ^ (m + 1 - 1 - k.val))).symm.trans ?_
    have hpow : (∑ k : Fin (m + 1), (10 : ℤ) ^ (m + 1 - 1 - (Fin.revPerm k).val)) =
        ∑ k : Fin (m + 1), (10 : ℤ) ^ k.val := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      congr 1
      omega
    exact hpow.trans (Finset.sum_range (fun k : ℕ ↦ (10 : ℤ) ^ k)).symm
  rw [heval]
  exact dvd_mul_left _ _

/-- Formal number-trick certificate `IsFormalNumberTrick` on every carry cell of `1 - single ρ 1`
for the general $n$-cycle repunit trick (`1 ≤ n`). -/
theorem ex_null_rels_cycle_isFormalNumberTrick {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℤ) :
    let ρ := finRotate n
    IsFormalNumberTrick
      (∑ i ∈ Finset.range n, MonoidAlgebra.single (ρ ^ i) 1)
      (1 - MonoidAlgebra.single ρ 1)
      (carryCell n (1 - MonoidAlgebra.single ρ 1) c) := by
  intro ρ
  exact main_isFormalNumberTrick (ex_null_rels_cycle hn).1 c

/-- Generalized reversal zero-divisor relation in `MonoidAlgebra ℤ (Equiv.Perm (Fin n))`
for the digit-reversal involution `Fin.rev`. -/
theorem ex_null_rels_rev (n : ℕ) :
    let σ : Equiv.Perm (Fin n) := Function.Involutive.toPerm Fin.rev Fin.rev_involutive
    (1 + MonoidAlgebra.single σ (1 : ℤ)) * (1 - MonoidAlgebra.single σ 1) = 0 := by
  intro σ
  refine one_add_mul_one_sub_single ?_
  exact Equiv.ext fun i ↦ Fin.rev_rev i

/-- Formal number-trick certificate `IsFormalNumberTrick` on every carry cell of `1 - single σ 1`
for the generalized digit-reversal trick. -/
theorem ex_null_rels_rev_isFormalNumberTrick (n : ℕ) (c : Fin n → ℤ) :
    let σ : Equiv.Perm (Fin n) := Function.Involutive.toPerm Fin.rev Fin.rev_involutive
    IsFormalNumberTrick
      (1 + MonoidAlgebra.single σ 1)
      (1 - MonoidAlgebra.single σ 1)
      (carryCell n (1 - MonoidAlgebra.single σ 1) c) := by
  intro σ
  exact main_isFormalNumberTrick (ex_null_rels_rev n) c

/-! ### 3. Generalized Null-Relation Tricks, Figure Cayley Table, and $\Sigma_3$ / $D_4$ Examples -/

/-- Multi-term number-trick evaluation `∑ i ∈ s, trickEval n (f i) (g i) v`. -/
@[expose] noncomputable def multiTrickEval {ι : Type*} (s : Finset ι) (n : ℕ)
    (f g : ι → MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (v : Fin n → ℤ) : ℤ :=
  ∑ i ∈ s, trickEval n (f i) (g i) v

/-- Definitional equality for `multiTrickEval`. -/
theorem multiTrickEval_def {ι : Type*} (s : Finset ι) (n : ℕ)
    (f g : ι → MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (v : Fin n → ℤ) :
    multiTrickEval s n f g v = ∑ i ∈ s, trickEval n (f i) (g i) v :=
  rfl

/-- Generalized null-relation trick formula: whenever `∑ i ∈ s, f i * g i = 0`,
`multiTrickEval s n f g v` depends only on the carry vectors `carryVec n (permAct n (g i) v)`. -/
theorem remark_null {ι : Type*} (s : Finset ι) (n : ℕ)
    (f g : ι → MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (hsum : ∑ i ∈ s, f i * g i = 0) (v : Fin n → ℤ) :
    multiTrickEval s n f g v =
      ∑ i ∈ s, digitEval n (permAct n (f i) (carryVec n (permAct n (g i) v))) := by
  rw [multiTrickEval_def]
  have hterm : ∀ i : ι, trickEval n (f i) (g i) v =
      digitEval n (permAct n (f i * g i) v) +
        digitEval n (permAct n (f i) (carryVec n (permAct n (g i) v))) := by
    intro i
    rw [trickEval_def, normalize_eq_add_carryVec, permAct_map_add, map_add, permAct_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hvanish : (∑ i ∈ s, digitEval n (permAct n (f i * g i) v)) = 0 := by
    rw [← map_sum, ← permAct_sum, hsum, permAct_zero, map_zero]
  rw [hvanish, zero_add]

/-- Constancy of `multiTrickEval s n f g v` on the intersection of carry cells
`∀ i ∈ s, v ∈ carryCell n (g i) (c i)` when `∑ i ∈ s, f i * g i = 0`. -/
theorem remark_null_const_on_cell {ι : Type*} (s : Finset ι) (n : ℕ)
    (f g : ι → MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (hsum : ∑ i ∈ s, f i * g i = 0) (c : ι → Fin n → ℤ) {v : Fin n → ℤ}
    (hv : ∀ i ∈ s, v ∈ carryCell n (g i) (c i)) :
    multiTrickEval s n f g v = ∑ i ∈ s, digitEval n (permAct n (f i) (c i)) := by
  rw [remark_null s n f g hsum v]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(main_constancy_on_cell (hv i hi)).1]

/-- Reflection `(1 2)` (`(23)` in 1-based indexing) across the altitude through vertex `a` of the
equilateral triangle in Figure `\label{figure}`. -/
@[expose] def mu1 : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

/-- Definitional equality for `mu1`. -/
theorem mu1_def : mu1 = Equiv.swap 1 2 :=
  rfl

/-- Reflection `(0 2)` (`(13)` in 1-based indexing) across the altitude through vertex `b` of the
equilateral triangle in Figure `\label{figure}`. -/
@[expose] def mu2 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 2

/-- Definitional equality for `mu2`. -/
theorem mu2_def : mu2 = Equiv.swap 0 2 :=
  rfl

/-- Reflection `(0 1)` (`(12)` in 1-based indexing) across the altitude through vertex `c` of the
equilateral triangle in Figure `\label{figure}`. -/
@[expose] def mu3 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1

/-- Definitional equality for `mu3`. -/
theorem mu3_def : mu3 = Equiv.swap 0 1 :=
  rfl

/-- Full nontrivial multiplication table of $\Sigma_3 = \{1, \rho, \rho^2, \mu_1, \mu_2, \mu_3\}$
from Figure `\label{figure}` (composition `row * col`). -/
theorem figure_sigma3_cayley_table :
    rho123 * rho123 = rho123 ^ 2 ∧
    rho123 * rho123 ^ 2 = 1 ∧
    rho123 * mu1 = mu3 ∧
    rho123 * mu2 = mu1 ∧
    rho123 * mu3 = mu2 ∧
    rho123 ^ 2 * rho123 = 1 ∧
    rho123 ^ 2 * rho123 ^ 2 = rho123 ∧
    rho123 ^ 2 * mu1 = mu2 ∧
    rho123 ^ 2 * mu2 = mu3 ∧
    rho123 ^ 2 * mu3 = mu1 ∧
    mu1 * rho123 = mu2 ∧
    mu1 * rho123 ^ 2 = mu3 ∧
    mu1 * mu1 = 1 ∧
    mu1 * mu2 = rho123 ∧
    mu1 * mu3 = rho123 ^ 2 ∧
    mu2 * rho123 = mu3 ∧
    mu2 * rho123 ^ 2 = mu1 ∧
    mu2 * mu1 = rho123 ^ 2 ∧
    mu2 * mu2 = 1 ∧
    mu2 * mu3 = rho123 ∧
    mu3 * rho123 = mu1 ∧
    mu3 * rho123 ^ 2 = mu2 ∧
    mu3 * mu1 = rho123 ∧
    mu3 * mu2 = rho123 ^ 2 ∧
    mu3 * mu3 = 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

/-- Final $\Sigma_3$ null-relation example: `(finRotate 3) * (Equiv.swap 0 1) = Equiv.swap 0 2`,
giving `(1 - single tau13 1) + single (finRotate 3) 1 * (single (Equiv.swap 0 1) 1 -
single (finRotate 3 ^ 2) 1) = 0`, which yields a spectator-friendly multi-term trick evaluating
constantly to `999` on `{v ∈ digitVectors 3 | v 2 < v 0}` (`a > c`) with both intermediate
actions landing in `digitNumbers 3` (`c_1 = 0`), witnessed at `![3, 2, 1]` (`198 + 801 = 999`). -/
theorem final_example_sigma3 :
    finRotate 3 * Equiv.swap 0 1 = Equiv.swap 0 2 ∧
    (1 - MonoidAlgebra.single tau13 (1 : ℤ)) +
      MonoidAlgebra.single (finRotate 3) 1 *
        (MonoidAlgebra.single (Equiv.swap 0 1) 1 -
          MonoidAlgebra.single (finRotate 3 ^ 2) 1) = 0 ∧
    (∀ v ∈ digitVectors 3, v 2 < v 0 →
      trickEval 3 1 g1089 v +
        trickEval 3 (MonoidAlgebra.single (finRotate 3) 1)
          (MonoidAlgebra.single (Equiv.swap 0 1) 1 -
            MonoidAlgebra.single (finRotate 3 ^ 2) 1) v = 999 ∧
      (∃ m ∈ digitNumbers 3, digitEval 3 (permAct 3 g1089 v) = (m : ℤ)) ∧
      carrySeq 3 (permAct 3 g1089 v) 0 = 0 ∧
      (∃ m ∈ digitNumbers 3,
        digitEval 3 (permAct 3 (MonoidAlgebra.single (Equiv.swap 0 1) 1 -
          MonoidAlgebra.single (finRotate 3 ^ 2) 1) v) = (m : ℤ)) ∧
      carrySeq 3 (permAct 3 (MonoidAlgebra.single (Equiv.swap 0 1) 1 -
        MonoidAlgebra.single (finRotate 3 ^ 2) 1) v) 0 = 0) ∧
    (let v₀ : Fin 3 → ℤ := ![3, 2, 1]
     v₀ ∈ digitVectors 3 ∧ v₀ 2 < v₀ 0 ∧
       normalize 3 (permAct 3 g1089 v₀) = ![1, 9, 8] ∧
       normalize 3 (permAct 3
         (MonoidAlgebra.single (Equiv.swap 0 1) 1 -
           MonoidAlgebra.single (finRotate 3 ^ 2) 1) v₀) = ![0, 1, 8] ∧
       permAct 3 (MonoidAlgebra.single (finRotate 3) 1) ![0, 1, 8] = ![8, 0, 1] ∧
       trickEval 3 1 g1089 v₀ = 198 ∧
       trickEval 3 (MonoidAlgebra.single (finRotate 3) 1)
         (MonoidAlgebra.single (Equiv.swap 0 1) 1 -
           MonoidAlgebra.single (finRotate 3 ^ 2) 1) v₀ = 801) := by
  have hperm : finRotate 3 * Equiv.swap 0 1 = Equiv.swap 0 2 := by decide
  have hcube : finRotate 3 * finRotate 3 ^ 2 = 1 := by decide
  let f₂ : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) := MonoidAlgebra.single (finRotate 3) 1
  let g₂ : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
    MonoidAlgebra.single (Equiv.swap 0 1) 1 - MonoidAlgebra.single (finRotate 3 ^ 2) 1
  have hrel : (1 - MonoidAlgebra.single tau13 (1 : ℤ)) + f₂ * g₂ = 0 := by
    dsimp [f₂, g₂]
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      hperm, hcube, mul_one, ← tau13_def, ← MonoidAlgebra.one_def]
    abel
  have hg₂_act : ∀ v : Fin 3 → ℤ, permAct 3 g₂ v = ![0, v 0 - v 2, v 2 - v 0] := by
    intro v
    have h0a : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
    have h1a : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
    have h2a : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
    have h0b : (finRotate 3 ^ 2).symm 0 = 1 := by decide
    have h1b : (finRotate 3 ^ 2).symm 1 = 2 := by decide
    have h2b : (finRotate 3 ^ 2).symm 2 = 0 := by decide
    dsimp [g₂]
    rw [permAct_sub, permAct_three_single, permAct_three_single,
      h0a, h1a, h2a, h0b, h1b, h2b]
    ext i
    fin_cases i <;> simp [sub_self]
  have hf₂_act : ∀ v : Fin 3 → ℤ, permAct 3 f₂ v = ![v 2, v 0, v 1] := by
    intro v
    have h0 : (finRotate 3).symm 0 = 2 := by decide
    have h1 : (finRotate 3).symm 1 = 0 := by decide
    have h2 : (finRotate 3).symm 2 = 1 := by decide
    dsimp [f₂]
    rw [permAct_three_single, h0, h1, h2]
  have hg₂_carry : ∀ {v : Fin 3 → ℤ}, v ∈ digitVectors 3 → v 2 < v 0 →
      carrySeq 3 (permAct 3 g₂ v) = ![0, 0, -1] ∧
        carryVec 3 (permAct 3 g₂ v) = ![0, -1, 10] := by
    intro v hv hgt
    have hv0 := (mem_digitVectors_iff.mp hv) 0
    have hv2 := (mem_digitVectors_iff.mp hv) 2
    have hseq : carrySeq 3 (permAct 3 g₂ v) = ![0, 0, -1] := by
      apply carrySeq_eq_of_linear_ineq 3 g₂ ![0, -1, 10] v ![0, 0, -1]
      · intro i
        rw [nextCarry_three]
        fin_cases i <;> decide
      · rw [hg₂_act v]
        intro i
        rw [nextCarry_three]
        fin_cases i
        · change 10 * (0 : ℤ) ≤ 0 + 0 ∧ 0 + 0 ≤ 10 * 0 + 9
          omega
        · change 10 * (0 : ℤ) ≤ v 0 - v 2 + (-1) ∧ v 0 - v 2 + (-1) ≤ 10 * 0 + 9
          omega
        · change 10 * (-1 : ℤ) ≤ v 2 - v 0 + 0 ∧ v 2 - v 0 + 0 ≤ 10 * (-1) + 9
          omega
    refine ⟨hseq, ?_⟩
    ext i
    rw [carryVec_apply_eq, hseq, nextCarry_three]
    fin_cases i <;> decide
  have hconst : ∀ v ∈ digitVectors 3, v 2 < v 0 →
      trickEval 3 1 g1089 v + trickEval 3 f₂ g₂ v = 999 ∧
      (∃ m ∈ digitNumbers 3, digitEval 3 (permAct 3 g1089 v) = (m : ℤ)) ∧
      carrySeq 3 (permAct 3 g1089 v) 0 = 0 ∧
      (∃ m ∈ digitNumbers 3, digitEval 3 (permAct 3 g₂ v) = (m : ℤ)) ∧
      carrySeq 3 (permAct 3 g₂ v) 0 = 0 := by
    intro v hv hgt
    let f : Fin 2 → MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) := ![1, f₂]
    let g : Fin 2 → MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) := ![g1089, g₂]
    let c : Fin 2 → Fin 3 → ℤ := ![![-1, 9, 10], ![0, -1, 10]]
    have hsum : ∑ i : Fin 2, f i * g i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, g1089_def]
      exact hrel
    have hg1_neg := ex_neg_gt hv hgt
    have hg2_data := hg₂_carry hv hgt
    have hcell : ∀ i ∈ (Finset.univ : Finset (Fin 2)), v ∈ carryCell 3 (g i) (c i) := by
      intro i _
      fin_cases i
      · exact mem_carryCell_iff.mpr ⟨hv, hg1_neg.2.1⟩
      · exact mem_carryCell_iff.mpr ⟨hv, hg2_data.2⟩
    have hmulti := remark_null_const_on_cell Finset.univ 3 f g hsum c hcell
    rw [multiTrickEval_def, Fin.sum_univ_two, Fin.sum_univ_two] at hmulti
    simp only [f, g, c, Matrix.cons_val_zero, Matrix.cons_val_one] at hmulti
    have hc1 : carrySeq 3 (permAct 3 g1089 v) 0 = 0 := by rw [hg1_neg.1]; rfl
    have hc2 : carrySeq 3 (permAct 3 g₂ v) 0 = 0 := by rw [hg2_data.1]; rfl
    refine ⟨?_, ?_, hc1, ?_, hc2⟩
    · rw [hmulti, permAct_one, hf₂_act, digitEval_three, digitEval_three]
      norm_num
    · exact (digitEval_mem_digitNumbers_iff_carrySeq_zero (by decide : 1 ≤ 3) _).mpr hc1
    · exact (digitEval_mem_digitNumbers_iff_carrySeq_zero (by decide : 1 ≤ 3) _).mpr hc2
  refine ⟨hperm, hrel, hconst, ?_⟩
  intro v₀
  have hv₀ : v₀ ∈ digitVectors 3 := by
    rw [mem_digitVectors_iff]
    intro i
    fin_cases i <;> decide
  have hgt₀ : v₀ 2 < v₀ 0 := by decide
  have hnorm₁ : normalize 3 (permAct 3 g1089 v₀) = ![1, 9, 8] := by
    rw [(ex_neg_gt hv₀ hgt₀).2.2.1]
    decide
  have hcv₂ : carryVec 3 (permAct 3 g₂ v₀) = ![0, -1, 10] := (hg₂_carry hv₀ hgt₀).2
  have hnorm₂ : normalize 3 (permAct 3 g₂ v₀) = ![0, 1, 8] := by
    rw [normalize_eq_add_carryVec, hcv₂, hg₂_act v₀, vec3_add]
    decide
  have hrot₂ : permAct 3 f₂ ![0, 1, 8] = ![8, 0, 1] := by
    rw [hf₂_act]
    decide
  have ht₁ : trickEval 3 1 g1089 v₀ = 198 := by
    rw [trickEval_def, hnorm₁, permAct_one, digitEval_three]
    norm_num
  have ht₂ : trickEval 3 f₂ g₂ v₀ = 801 := by
    rw [trickEval_def, hnorm₂, hrot₂, digitEval_three]
    norm_num
  exact ⟨hv₀, hgt₀, hnorm₁, hnorm₂, hrot₂, ht₁, ht₂⟩

/-- Multi-term `multiTrickEval` packaging of `final_example_sigma3` on
`{v ∈ digitVectors 3 | v 2 < v 0}` (`a > c`), including spectator-friendliness for both terms. -/
theorem final_example_sigma3_multiTrickEval :
    let f : Fin 2 → MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
      ![1, MonoidAlgebra.single (finRotate 3) 1]
    let g : Fin 2 → MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
      ![g1089, MonoidAlgebra.single (Equiv.swap 0 1) 1 - MonoidAlgebra.single (finRotate 3 ^ 2) 1]
    (∑ i : Fin 2, f i * g i = 0) ∧
      ∀ v ∈ digitVectors 3, v 2 < v 0 →
        multiTrickEval Finset.univ 3 f g v = 999 ∧
        (∀ i : Fin 2, ∃ m ∈ digitNumbers 3, digitEval 3 (permAct 3 (g i) v) = (m : ℤ)) ∧
        (∀ i : Fin 2, carrySeq 3 (permAct 3 (g i) v) 0 = 0) := by
  intro f g
  obtain ⟨_, hrel, hconst, _⟩ := final_example_sigma3
  refine ⟨?_, fun v hv hgt ↦ ?_⟩
  · rw [Fin.sum_univ_two]
    simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, g1089_def]
    exact hrel
  · obtain ⟨hval, hm1, hc1, hm2, hc2⟩ := hconst v hv hgt
    refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [multiTrickEval_def, Fin.sum_univ_two]
      simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hval
    · fin_cases i
      · exact hm1
      · exact hm2
    · fin_cases i
      · exact hc1
      · exact hc2

/-! ### 4. Four-Digit $D_4$ Null-Relation Example -/

/-- The transposition `(0 3)` (`(14)` in 1-based indexing) in `Equiv.Perm (Fin 4)`. -/
@[expose] def d4Tau : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 3

/-- Definitional equality for `d4Tau`. -/
theorem d4Tau_def : d4Tau = Equiv.swap 0 3 :=
  rfl

/-- The transposition `(1 2)` (`(23)` in 1-based indexing) in `Equiv.Perm (Fin 4)`. -/
@[expose] def d4Mu : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 2

/-- Definitional equality for `d4Mu`. -/
theorem d4Mu_def : d4Mu = Equiv.swap 1 2 :=
  rfl

/-- The $D_4$ symmetry `d4Tau * d4Mu` (`(14)(23)` in 1-based indexing) in
`Equiv.Perm (Fin 4)`. -/
@[expose] def d4Sigma : Equiv.Perm (Fin 4) :=
  d4Tau * d4Mu

/-- Definitional equality for `d4Sigma`. -/
theorem d4Sigma_def : d4Sigma = d4Tau * d4Mu :=
  rfl

private lemma carrySeq_and_carryVec_four_coords
    (g : MonoidAlgebra ℤ (Equiv.Perm (Fin 4))) (v : Fin 4 → ℤ)
    (u₀ u₁ u₂ u₃ c₀ c₁ c₂ c₃ k₀ k₁ k₂ k₃ : ℤ)
    (hu : permAct 4 g v = ![u₀, u₁, u₂, u₃])
    (hc₀ : c₀ = k₁ - 10 * k₀) (hc₁ : c₁ = k₂ - 10 * k₁)
    (hc₂ : c₂ = k₃ - 10 * k₂) (hc₃ : c₃ = -10 * k₃)
    (hi₀ : 10 * k₀ ≤ u₀ + k₁ ∧ u₀ + k₁ ≤ 10 * k₀ + 9)
    (hi₁ : 10 * k₁ ≤ u₁ + k₂ ∧ u₁ + k₂ ≤ 10 * k₁ + 9)
    (hi₂ : 10 * k₂ ≤ u₂ + k₃ ∧ u₂ + k₃ ≤ 10 * k₂ + 9)
    (hi₃ : 10 * k₃ ≤ u₃ ∧ u₃ ≤ 10 * k₃ + 9) :
    carrySeq 4 (permAct 4 g v) = ![k₀, k₁, k₂, k₃] ∧
      carryVec 4 (permAct 4 g v) = ![c₀, c₁, c₂, c₃] ∧
      normalize 4 (permAct 4 g v) = ![u₀ + c₀, u₁ + c₁, u₂ + c₂, u₃ + c₃] := by
  have hc : ∀ i : Fin 4, (![c₀, c₁, c₂, c₃] : Fin 4 → ℤ) i =
      Int.nextCarry ![k₀, k₁, k₂, k₃] i - 10 * (![k₀, k₁, k₂, k₃] : Fin 4 → ℤ) i := by
    intro i
    rw [nextCarry_four]
    fin_cases i
    · exact hc₀
    · exact hc₁
    · exact hc₂
    · change c₃ = 0 - 10 * k₃
      omega
  have hineq : ∀ i : Fin 4,
      10 * (![k₀, k₁, k₂, k₃] : Fin 4 → ℤ) i ≤
        (![u₀, u₁, u₂, u₃] : Fin 4 → ℤ) i + Int.nextCarry ![k₀, k₁, k₂, k₃] i ∧
      (![u₀, u₁, u₂, u₃] : Fin 4 → ℤ) i + Int.nextCarry ![k₀, k₁, k₂, k₃] i ≤
        10 * (![k₀, k₁, k₂, k₃] : Fin 4 → ℤ) i + 9 := by
    intro i
    rw [nextCarry_four]
    fin_cases i
    · exact hi₀
    · exact hi₁
    · exact hi₂
    · change 10 * k₃ ≤ u₃ + 0 ∧ u₃ + 0 ≤ 10 * k₃ + 9
      omega
  obtain ⟨hseq, hvec, hnorm⟩ := carrySeq_and_carryVec_eq g v
    ![u₀, u₁, u₂, u₃] ![c₀, c₁, c₂, c₃] ![k₀, k₁, k₂, k₃] hu hc hineq
  refine ⟨hseq, hvec, ?_⟩
  rw [hnorm, vec4_add]

/-- Four-digit $D_4$ null-relation example (`number_tricks.tex`, lines 1036–1040):
`(1 - single d4Sigma 1) + single d4Tau 1 * (single d4Mu 1 - single d4Tau 1) = 0`, which yields
a spectator-friendly multi-term trick evaluating constantly to `10989` on
`{v ∈ digitVectors 4 | v 3 < v 0 ∧ v 2 < v 1}` (`a > d, b > c`), with both intermediate actions
landing in `digitNumbers 4` (`c_1 = 0`), witnessed at `![4, 3, 2, 1]` (`3087 + 7902 = 10989`). -/
theorem final_example_d4 :
    let f : Fin 2 → MonoidAlgebra ℤ (Equiv.Perm (Fin 4)) :=
      ![1, MonoidAlgebra.single d4Tau 1]
    let g : Fin 2 → MonoidAlgebra ℤ (Equiv.Perm (Fin 4)) :=
      ![1 - MonoidAlgebra.single d4Sigma 1,
        MonoidAlgebra.single d4Mu 1 - MonoidAlgebra.single d4Tau 1]
    (1 - MonoidAlgebra.single d4Sigma (1 : ℤ)) +
      MonoidAlgebra.single d4Tau 1 *
        (MonoidAlgebra.single d4Mu 1 - MonoidAlgebra.single d4Tau 1) = 0 ∧
    (∑ i : Fin 2, f i * g i = 0) ∧
    (∀ v ∈ digitVectors 4, v 3 < v 0 ∧ v 2 < v 1 →
      multiTrickEval Finset.univ 4 f g v = 10989 ∧
      (∀ i : Fin 2, ∃ m ∈ digitNumbers 4, digitEval 4 (permAct 4 (g i) v) = (m : ℤ)) ∧
      (∀ i : Fin 2, carrySeq 4 (permAct 4 (g i) v) 0 = 0)) ∧
    (let v₀ : Fin 4 → ℤ := ![4, 3, 2, 1]
     v₀ ∈ digitVectors 4 ∧ v₀ 3 < v₀ 0 ∧ v₀ 2 < v₀ 1 ∧
       normalize 4 (permAct 4 (g 0) v₀) = ![3, 0, 8, 7] ∧
       normalize 4 (permAct 4 (g 1) v₀) = ![2, 9, 0, 7] ∧
       permAct 4 (f 1) ![2, 9, 0, 7] = ![7, 9, 0, 2] ∧
       trickEval 4 (f 0) (g 0) v₀ = 3087 ∧
       trickEval 4 (f 1) (g 1) v₀ = 7902 ∧
       multiTrickEval Finset.univ 4 f g v₀ = 10989) := by
  intro f g
  have hperm : d4Tau * d4Mu = d4Sigma := rfl
  have htau_sq : d4Tau * d4Tau = 1 := Equiv.swap_mul_self 0 3
  have hrel : (1 - MonoidAlgebra.single d4Sigma (1 : ℤ)) +
      MonoidAlgebra.single d4Tau 1 *
        (MonoidAlgebra.single d4Mu 1 - MonoidAlgebra.single d4Tau 1) = 0 := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      hperm, htau_sq, mul_one, ← MonoidAlgebra.one_def]
    abel
  have hsum : ∑ i : Fin 2, f i * g i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact hrel
  have hg0_act : ∀ v : Fin 4 → ℤ,
      permAct 4 (g 0) v = ![v 0 - v 3, v 1 - v 2, v 2 - v 1, v 3 - v 0] := by
    intro v
    have h0 : d4Sigma.symm 0 = 3 := by decide
    have h1 : d4Sigma.symm 1 = 2 := by decide
    have h2 : d4Sigma.symm 2 = 1 := by decide
    have h3 : d4Sigma.symm 3 = 0 := by decide
    simp only [g, Matrix.cons_val_zero]
    rw [permAct_sub, permAct_one, permAct_four_single, h0, h1, h2, h3]
    ext i
    fin_cases i <;> rfl
  have hg1_act : ∀ v : Fin 4 → ℤ,
      permAct 4 (g 1) v = ![v 0 - v 3, v 2 - v 1, v 1 - v 2, v 3 - v 0] := by
    intro v
    have h0a : d4Mu.symm 0 = 0 := by decide
    have h1a : d4Mu.symm 1 = 2 := by decide
    have h2a : d4Mu.symm 2 = 1 := by decide
    have h3a : d4Mu.symm 3 = 3 := by decide
    have h0b : d4Tau.symm 0 = 3 := by decide
    have h1b : d4Tau.symm 1 = 1 := by decide
    have h2b : d4Tau.symm 2 = 2 := by decide
    have h3b : d4Tau.symm 3 = 0 := by decide
    change permAct 4 (MonoidAlgebra.single d4Mu 1 - MonoidAlgebra.single d4Tau 1) v =
      ![v 0 - v 3, v 2 - v 1, v 1 - v 2, v 3 - v 0]
    rw [permAct_sub, permAct_four_single, permAct_four_single,
      h0a, h1a, h2a, h3a, h0b, h1b, h2b, h3b]
    ext i
    fin_cases i <;> rfl
  have hf1_act : ∀ v : Fin 4 → ℤ,
      permAct 4 (MonoidAlgebra.single d4Tau 1) v = ![v 3, v 1, v 2, v 0] := by
    intro v
    have h0 : d4Tau.symm 0 = 3 := by decide
    have h1 : d4Tau.symm 1 = 1 := by decide
    have h2 : d4Tau.symm 2 = 2 := by decide
    have h3 : d4Tau.symm 3 = 0 := by decide
    rw [permAct_four_single, h0, h1, h2, h3]
  have hcell_data : ∀ {v : Fin 4 → ℤ}, v ∈ digitVectors 4 → v 3 < v 0 ∧ v 2 < v 1 →
      (carrySeq 4 (permAct 4 (g 0) v) = ![0, 0, -1, -1] ∧
        carryVec 4 (permAct 4 (g 0) v) = ![0, -1, 9, 10] ∧
        normalize 4 (permAct 4 (g 0) v) =
          ![v 0 - v 3, v 1 - v 2 - 1, v 2 - v 1 + 9, v 3 - v 0 + 10]) ∧
      (carrySeq 4 (permAct 4 (g 1) v) = ![0, -1, 0, -1] ∧
        carryVec 4 (permAct 4 (g 1) v) = ![-1, 10, -1, 10] ∧
        normalize 4 (permAct 4 (g 1) v) =
          ![v 0 - v 3 - 1, v 2 - v 1 + 10, v 1 - v 2 - 1, v 3 - v 0 + 10]) := by
    intro v hv ⟨had, hbc⟩
    have hv0 := (mem_digitVectors_iff.mp hv) 0
    have hv1 := (mem_digitVectors_iff.mp hv) 1
    have hv2 := (mem_digitVectors_iff.mp hv) 2
    have hv3 := (mem_digitVectors_iff.mp hv) 3
    refine ⟨?_, ?_⟩
    · obtain ⟨hseq, hvec, hnorm⟩ := carrySeq_and_carryVec_four_coords (g 0) v
        (v 0 - v 3) (v 1 - v 2) (v 2 - v 1) (v 3 - v 0) 0 (-1) 9 10 0 0 (-1) (-1)
        (hg0_act v) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega)
      refine ⟨hseq, hvec, ?_⟩
      rw [hnorm]
      ext i
      fin_cases i <;> dsimp <;> omega
    · obtain ⟨hseq, hvec, hnorm⟩ := carrySeq_and_carryVec_four_coords (g 1) v
        (v 0 - v 3) (v 2 - v 1) (v 1 - v 2) (v 3 - v 0) (-1) 10 (-1) 10 0 (-1) 0 (-1)
        (hg1_act v) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega)
      refine ⟨hseq, hvec, ?_⟩
      rw [hnorm]
      ext i
      fin_cases i <;> dsimp <;> omega
  have hconst : ∀ v ∈ digitVectors 4, v 3 < v 0 ∧ v 2 < v 1 →
      multiTrickEval Finset.univ 4 f g v = 10989 ∧
      (∀ i : Fin 2, ∃ m ∈ digitNumbers 4, digitEval 4 (permAct 4 (g i) v) = (m : ℤ)) ∧
      (∀ i : Fin 2, carrySeq 4 (permAct 4 (g i) v) 0 = 0) := by
    intro v hv hlt
    obtain ⟨⟨hseq0, hvec0, _⟩, ⟨hseq1, hvec1, _⟩⟩ := hcell_data hv hlt
    let c : Fin 2 → Fin 4 → ℤ := ![![0, -1, 9, 10], ![-1, 10, -1, 10]]
    have hcell : ∀ i ∈ (Finset.univ : Finset (Fin 2)), v ∈ carryCell 4 (g i) (c i) := by
      intro i _
      fin_cases i
      · exact mem_carryCell_iff.mpr ⟨hv, hvec0⟩
      · exact mem_carryCell_iff.mpr ⟨hv, hvec1⟩
    have hmulti := remark_null_const_on_cell Finset.univ 4 f g hsum c hcell
    rw [Fin.sum_univ_two] at hmulti
    simp only [f, c, Matrix.cons_val_zero, Matrix.cons_val_one, permAct_one] at hmulti
    have hc0 : carrySeq 4 (permAct 4 (g 0) v) 0 = 0 := by rw [hseq0]; rfl
    have hc1 : carrySeq 4 (permAct 4 (g 1) v) 0 = 0 := by rw [hseq1]; rfl
    refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hmulti, hf1_act, digitEval_four, digitEval_four]
      norm_num
    · fin_cases i
      · exact (digitEval_mem_digitNumbers_iff_carrySeq_zero (by decide : 1 ≤ 4) _).mpr hc0
      · exact (digitEval_mem_digitNumbers_iff_carrySeq_zero (by decide : 1 ≤ 4) _).mpr hc1
    · fin_cases i
      · exact hc0
      · exact hc1
  refine ⟨hrel, hsum, hconst, ?_⟩
  intro v₀
  have hv₀ : v₀ ∈ digitVectors 4 :=
    mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hlt₀ : v₀ 3 < v₀ 0 ∧ v₀ 2 < v₀ 1 := by decide
  obtain ⟨⟨_, _, hnorm0⟩, ⟨_, _, hnorm1⟩⟩ := hcell_data hv₀ hlt₀
  have hnorm0' : normalize 4 (permAct 4 (g 0) v₀) = ![3, 0, 8, 7] := by
    rw [hnorm0]
    decide
  have hnorm1' : normalize 4 (permAct 4 (g 1) v₀) = ![2, 9, 0, 7] := by
    rw [hnorm1]
    decide
  have hact1 : permAct 4 (f 1) ![2, 9, 0, 7] = ![7, 9, 0, 2] := by
    change permAct 4 (MonoidAlgebra.single d4Tau 1) ![2, 9, 0, 7] = ![7, 9, 0, 2]
    rw [hf1_act]
    decide
  have ht0 : trickEval 4 (f 0) (g 0) v₀ = 3087 := by
    rw [trickEval_def, hnorm0']
    simp only [f, Matrix.cons_val_zero, permAct_one]
    rw [digitEval_four]
    norm_num
  have ht1 : trickEval 4 (f 1) (g 1) v₀ = 7902 := by
    rw [trickEval_def, hnorm1', hact1, digitEval_four]
    norm_num
  have htot : multiTrickEval Finset.univ 4 f g v₀ = 10989 :=
    (hconst v₀ hv₀ hlt₀).1
  exact ⟨hv₀, hlt₀.1, hlt₀.2, hnorm0', hnorm1', hact1, ht0, ht1, htot⟩

end Papers.arxiv_2509_04487
