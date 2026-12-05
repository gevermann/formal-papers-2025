module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albin Jaldevik, Jan Snellman, "Poset
   probability in two-row partition posets", arXiv:2501.11073 (v5),
   https://arxiv.org/abs/2501.11073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SkewAitken
public import PaperLib.Combinatorics.Young.SkewDecomposition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real
public import Papers.arxiv_2501_11073.Defs
public import Papers.arxiv_2501_11073.TwoRowLimits
public import TauCeti.Combinatorics.Young.HookLength.Basic

import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Row Aitken Determinantal Formulas, Skew Counts, and Section 4.3 Formalization Notes

This module formalizes the `2 × 2` Jacobi–Trudi–Aitken determinantal formulas and two-row skew
standard Young tableau counts from Section 4.3 (`eq-fla-tworows` in `lemma-fl-tworows` at
`blocking_ideals.tex:1303-1316`, and `lemma-flm-tworows` at `blocking_ideals.tex:1326-1400`) of
Albin Jaldevik and Jan Snellman, "Poset probability in two-row partition posets"
(`arXiv:2501.11073v5`), together with counterexamples and sharp repairs for three display
discrepancies in `lemma-flm-tworows` (`eq-flamutw-cg`, `eq-probtw-c`, `eq-qtw-ce`):

* `standardCount_twoRow_eq_aitken`: `2 × 2` Aitken determinant formula for `f^{(λ₁, λ₂)}`.
* `skewStandardCount_twoRow_oneRow_eq_aitken`: `2 × 2` Aitken determinant formula for
  `f^{(λ₁, λ₂) / (μ₁)}`.
* `skewStandardCount_twoRow_oneRow_eq_shifted`: column-drop shift invariance
  `f^{(λ₁, λ₂) / (μ₁)} = f^{(λ₁ + k, λ₂ + k) / (μ₁ + k, k)}`.
* `skewStandardCount_twoRow_oneRow_of_ge`, `skewStandardCount_twoRow_oneRow_of_ge_cast`:
  binomial/factorial formula when `λ₂ ≤ μ₁ ≤ λ₁` (`eq-flamutw-ce`).
* `erratum_eq_flamutw_cg_counterexample`, `skewStandardCount_twoRow_oneRow_of_lt`:
  counterexample and sharp repair for `μ₁ < λ₂ ≤ λ₁` (`eq-flamutw-cg`).
* `erratum_eq_probtw_c_counterexample`, `skewStandardCount_div_standardCount_twoRow_eq_aitken`:
  counterexample and sharp repair for `f^{λ / μ} / f^λ` (`eq-probtw-c`).
* `erratum_eq_qtw_ce_counterexample`, `skewStandardCount_div_standardCount_twoRow_of_ge`:
  counterexample and sharp repair for `f^{λ / μ} / f^λ` when `λ₂ ≤ μ₁ ≤ λ₁` (`eq-qtw-ce`).
* `skewStandardCount_div_standardCount_twoRow_of_lt`,
  `tendsto_skewStandardCount_div_standardCount_twoRow`: rational ratio formula (`eq-flq-sym`)
  and bounded-difference asymptotic limit `(μ₁ + 1) / 2 ^ μ₁` (`eq-flq-eqlim`).

All declarations live inside `namespace Papers.arxiv_2501_11073` under standard Lean axioms.
-/

namespace Papers.arxiv_2501_11073

open scoped Nat Topology

public section

private lemma oneRowDiagram_zero_eq_bot : oneRowDiagram 0 = ⊥ := by
  ext ⟨i, j⟩
  simp

private lemma skewStandardCount_twoRow_oneRow_eq_aitken_rat
    {lam₁ lam₂ μ₁ : ℕ} (h : lam₂ ≤ lam₁) (hμ : μ₁ ≤ lam₁) :
    ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : ℚ) =
      ((lam₁ + lam₂ - μ₁)! : ℚ) *
        (YoungDiagram.aitkenEntry ((lam₁ : ℤ) - μ₁) * YoungDiagram.aitkenEntry (lam₂ : ℤ) -
          YoungDiagram.aitkenEntry ((lam₁ : ℤ) + 1) *
            YoungDiagram.aitkenEntry ((lam₂ : ℤ) - μ₁ - 1)) := by
  let lam := twoRowDiagram lam₁ lam₂ h
  let μ := oneRowDiagram μ₁
  have hμ_le : μ ≤ lam := (oneRowDiagram_le_twoRowDiagram_iff h).mpr hμ
  have hn : lam.colLen 0 ≤ 2 := colLen_twoRowDiagram_zero_le lam₁ lam₂ h
  have hait := YoungDiagram.skewStandardCount_eq_aitken hμ_le hn
  rw [card_twoRowDiagram, card_oneRowDiagram, Matrix.det_fin_two] at hait
  simp only [lam, μ, YoungDiagram.aitkenMatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
    rowLen_twoRowDiagram_zero, rowLen_twoRowDiagram_one, rowLen_oneRowDiagram, ↓reduceIte,
    Nat.one_ne_zero] at hait
  rw [hait]
  congr 1
  congr 2 <;> congr 1 <;> ring

/-- The `2 × 2` Jacobi–Trudi–Aitken determinantal formula for two-row skew partitions
`λ = (λ₁, λ₂)` and `μ = (μ₁)` (`eq-flamutw` in `lemma-flm-tworows`, `blocking_ideals.tex:1332`):
`f^{λ/μ} = (λ₁ + λ₂ - μ₁)! * (g(λ₁ - μ₁) * g(λ₂) - g(λ₁ + 1) * g(λ₂ - μ₁ - 1))`. -/
theorem skewStandardCount_twoRow_oneRow_eq_aitken {K : Type*} [Field K] [CharZero K]
    {lam₁ lam₂ μ₁ : ℕ} (h : lam₂ ≤ lam₁) (hμ : μ₁ ≤ lam₁) :
    ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      ((lam₁ + lam₂ - μ₁)! : K) *
        (YoungDiagram.aitkenEntry ((lam₁ : ℤ) - μ₁) * YoungDiagram.aitkenEntry (lam₂ : ℤ) -
          YoungDiagram.aitkenEntry ((lam₁ : ℤ) + 1) *
            YoungDiagram.aitkenEntry ((lam₂ : ℤ) - μ₁ - 1) : ℚ) := by
  have hq := congrArg (Rat.castHom K) (skewStandardCount_twoRow_oneRow_eq_aitken_rat h hμ)
  rw [map_mul, map_natCast, map_natCast] at hq
  exact hq

/-- The `2 × 2` Jacobi–Trudi–Aitken determinantal formula for two-row straight partitions
(`eq-fla-tworows` in `lemma-fl-tworows`, `blocking_ideals.tex:1303-1316`): for `1 ≤ λ₂ ≤ λ₁`,
`f^λ = (λ₁ + λ₂)! * ((λ₁!⁻¹ * λ₂!⁻¹) - ((λ₁ + 1)!⁻¹ * (λ₂ - 1)!⁻¹))`. -/
theorem standardCount_twoRow_eq_aitken {K : Type*} [Field K] [CharZero K]
    (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) (h2 : 1 ≤ lam₂) :
    (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      ((lam₁ + lam₂)! : K) *
        (((lam₁ ! : K)⁻¹ * (lam₂ ! : K)⁻¹) - (((lam₁ + 1)! : K)⁻¹ * ((lam₂ - 1)! : K)⁻¹)) := by
  have hskew := skewStandardCount_twoRow_oneRow_eq_aitken (K := K) h (Nat.zero_le lam₁)
  rw [oneRowDiagram_zero_eq_bot, YoungDiagram.skewStandardCount_bot] at hskew
  have hsub2 : ((lam₂ : ℤ) - ((0 : ℕ) : ℤ) - 1) = ((lam₂ - 1 : ℕ) : ℤ) := by omega
  have hsub1 : ((lam₁ : ℤ) - ((0 : ℕ) : ℤ)) = (lam₁ : ℤ) := by omega
  have hadd1 : ((lam₁ : ℤ) + 1) = ((lam₁ + 1 : ℕ) : ℤ) := by omega
  rw [Nat.sub_zero, hsub1, hadd1, hsub2, YoungDiagram.aitkenEntry_natCast,
    YoungDiagram.aitkenEntry_natCast, YoungDiagram.aitkenEntry_natCast,
    YoungDiagram.aitkenEntry_natCast] at hskew
  push_cast at hskew
  exact hskew

/-- Column-drop shift invariance for two-row skew shapes (`eq-flamutw` in `lemma-flm-tworows`,
`blocking_ideals.tex:1332`): for any `k : ℕ`,
`f^{(λ₁, λ₂) / (μ₁)} = f^{(λ₁ + k, λ₂ + k) / (μ₁ + k, k)}`. -/
theorem skewStandardCount_twoRow_oneRow_eq_shifted {lam₁ lam₂ μ₁ : ℕ}
    (h : lam₂ ≤ lam₁) (k : ℕ) :
    (oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) =
      (twoRowDiagram (μ₁ + k) k (by omega)).skewStandardCount
        (twoRowDiagram (lam₁ + k) (lam₂ + k) (by omega)) := by
  let lam' := twoRowDiagram (lam₁ + k) (lam₂ + k) (by omega)
  let μ' := twoRowDiagram (μ₁ + k) k (by omega)
  have hdrop_lam : lam'.dropCols k = twoRowDiagram lam₁ lam₂ h := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_dropCols, mem_twoRowDiagram, lam']
    omega
  have hdrop_μ : μ'.dropCols k = oneRowDiagram μ₁ := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_dropCols, mem_twoRowDiagram,
      mem_oneRowDiagram, μ']
    omega
  by_cases hμ : μ₁ ≤ lam₁
  · have hle : μ' ≤ lam' := (twoRowDiagram_le_iff _ _).mpr ⟨by omega, by omega⟩
    have hk : ∀ i < lam'.colLen 0, k ≤ μ'.rowLen i := fun i hi ↦ by
      have hi2 : i < 2 := lt_of_lt_of_le hi (colLen_twoRowDiagram_zero_le _ _ _)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp [μ']
      · simp [μ']
    have hdrop := YoungDiagram.skewStandardCount_dropCols hle hk
    rw [hdrop_μ, hdrop_lam] at hdrop
    exact hdrop
  · have hnot1 : ¬ (oneRowDiagram μ₁ ≤ twoRowDiagram lam₁ lam₂ h) := fun hle ↦
      hμ ((oneRowDiagram_le_twoRowDiagram_iff h).mp hle)
    have hnot2 : ¬ (μ' ≤ lam') := fun hle ↦
      hμ (by have := (twoRowDiagram_le_iff _ _).mp hle; omega)
    rw [YoungDiagram.skewStandardCount_of_not_le hnot1,
      YoungDiagram.skewStandardCount_of_not_le hnot2]

/-- Field-cast factorial formula for `f^{(λ₁, λ₂) / (μ₁)}` when `λ₂ ≤ μ₁ ≤ λ₁`
(`eq-flamutw-ce` in `lemma-flm-tworows`, `blocking_ideals.tex:1345`):
`f^{λ/μ} = (λ₁ + λ₂ - μ₁)! / ((λ₁ - μ₁)! * λ₂!)`. -/
theorem skewStandardCount_twoRow_oneRow_of_ge_cast {K : Type*} [Field K] [CharZero K]
    {lam₁ lam₂ μ₁ : ℕ} (h : lam₂ ≤ lam₁) (h1 : lam₂ ≤ μ₁) (h2 : μ₁ ≤ lam₁) :
    ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      ((lam₁ + lam₂ - μ₁)! : K) / (((lam₁ - μ₁)! : K) * (lam₂ ! : K)) := by
  have hait := skewStandardCount_twoRow_oneRow_eq_aitken (K := K) h h2
  have hsub : ((lam₁ : ℤ) - μ₁) = ((lam₁ - μ₁ : ℕ) : ℤ) := by omega
  have hneg : ((lam₂ : ℤ) - μ₁ - 1) < 0 := by omega
  rw [hsub, YoungDiagram.aitkenEntry_natCast, YoungDiagram.aitkenEntry_natCast,
    YoungDiagram.aitkenEntry_of_neg hneg] at hait
  push_cast at hait
  rw [hait]
  ring

/-- Binomial coefficient formula for `f^{(λ₁, λ₂) / (μ₁)}` when `λ₂ ≤ μ₁ ≤ λ₁`
(`eq-flamutw-ce` in `lemma-flm-tworows`, `blocking_ideals.tex:1347`):
`f^{λ/μ} = C(λ₁ + λ₂ - μ₁, λ₂)`. -/
theorem skewStandardCount_twoRow_oneRow_of_ge {lam₁ lam₂ μ₁ : ℕ}
    (h : lam₂ ≤ lam₁) (h1 : lam₂ ≤ μ₁) (h2 : μ₁ ≤ lam₁) :
    (oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) =
      Nat.choose (lam₁ + lam₂ - μ₁) lam₂ := by
  have hcast := skewStandardCount_twoRow_oneRow_of_ge_cast (K := ℚ) h h1 h2
  have hne : (((lam₁ - μ₁)! : ℚ) * (lam₂ ! : ℚ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hmul : ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : ℚ) *
      (((lam₁ - μ₁)! : ℚ) * (lam₂ ! : ℚ)) = ((lam₁ + lam₂ - μ₁)! : ℚ) :=
    (eq_div_iff hne).mp hcast
  have hch := Nat.choose_mul_factorial_mul_factorial (show lam₂ ≤ lam₁ + lam₂ - μ₁ by omega)
  have hsub : lam₁ + lam₂ - μ₁ - lam₂ = lam₁ - μ₁ := by omega
  rw [hsub] at hch
  have hchq : (Nat.choose (lam₁ + lam₂ - μ₁) lam₂ : ℚ) *
      (((lam₁ - μ₁)! : ℚ) * (lam₂ ! : ℚ)) = ((lam₁ + lam₂ - μ₁)! : ℚ) := by
    have hq := congrArg (Nat.cast (R := ℚ)) hch
    push_cast at hq
    linarith
  have heq : ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : ℚ) =
      (Nat.choose (lam₁ + lam₂ - μ₁) lam₂ : ℚ) :=
    mul_right_cancel₀ hne (hmul.trans hchq.symm)
  exact_mod_cast heq

/-- Sharp repair for `eq-flamutw-cg` (`lemma-flm-tworows`, `blocking_ideals.tex:1354`): when
`μ₁ < λ₂ ≤ λ₁`,
`f^{λ/μ} = (λ₁ + λ₂ - μ₁)! * (1 / ((λ₁ - μ₁)! * λ₂!) - 1 / ((λ₁ + 1)! * (λ₂ - μ₁ - 1)!))`. -/
theorem skewStandardCount_twoRow_oneRow_of_lt {K : Type*} [Field K] [CharZero K]
    {lam₁ lam₂ μ₁ : ℕ} (h : lam₂ ≤ lam₁) (hμ : μ₁ < lam₂) :
    ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      ((lam₁ + lam₂ - μ₁)! : K) *
        (1 / (((lam₁ - μ₁)! : K) * (lam₂ ! : K)) -
          1 / (((lam₁ + 1)! : K) * ((lam₂ - μ₁ - 1)! : K))) := by
  have hait := skewStandardCount_twoRow_oneRow_eq_aitken (K := K) (μ₁ := μ₁) h (by omega)
  have h1 : ((lam₁ : ℤ) - μ₁) = ((lam₁ - μ₁ : ℕ) : ℤ) := by omega
  have h2 : ((lam₁ : ℤ) + 1) = ((lam₁ + 1 : ℕ) : ℤ) := by omega
  have h3 : ((lam₂ : ℤ) - μ₁ - 1) = ((lam₂ - μ₁ - 1 : ℕ) : ℤ) := by omega
  rw [h1, h2, h3, YoungDiagram.aitkenEntry_natCast, YoungDiagram.aitkenEntry_natCast,
    YoungDiagram.aitkenEntry_natCast, YoungDiagram.aitkenEntry_natCast] at hait
  push_cast at hait
  rw [hait]
  ring

/-- Counterexample for `eq-flamutw-cg` (`blocking_ideals.tex:1354`, `arXiv:2501.11073v5`): for
`λ = (3, 2)` and `μ = (1)` (`μ₁ < λ₂`), the compiled formula (with `λ₁!` in place of `λ₂!`)
evaluates to `1`, whereas `f^{(3,2)/(1)} = 5`. -/
theorem erratum_eq_flamutw_cg_counterexample :
    ((3 + 2 - 1)! : ℚ) *
        (1 / (((3 - 1)! : ℚ) * (3 ! : ℚ)) -
          1 / (((3 + 1)! : ℚ) * ((2 - 1 - 1)! : ℚ))) = 1 ∧
      ((oneRowDiagram 1).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) = 5 ∧
      ((3 + 2 - 1)! : ℚ) *
        (1 / (((3 - 1)! : ℚ) * (3 ! : ℚ)) -
          1 / (((3 + 1)! : ℚ) * ((2 - 1 - 1)! : ℚ))) ≠
        ((oneRowDiagram 1).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) := by
  have hcomp : ((3 + 2 - 1)! : ℚ) *
      (1 / (((3 - 1)! : ℚ) * (3 ! : ℚ)) -
        1 / (((3 + 1)! : ℚ) * ((2 - 1 - 1)! : ℚ))) = 1 := by
    norm_num [Nat.factorial]
  have htrue : ((oneRowDiagram 1).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) = 5 := by
    rw [skewStandardCount_twoRow_oneRow_of_lt (K := ℚ) (by omega) (by omega)]
    norm_num [Nat.factorial]
  refine ⟨hcomp, htrue, ?_⟩
  rw [hcomp, htrue]
  norm_num

/-- Sharp repair for `eq-probtw-c` (`lemma-flm-tworows`, `blocking_ideals.tex:1362-1379`): Aitken
determinantal ratio `f^{(λ₁, λ₂) / (μ₁)} / f^{(λ₁, λ₂)}` for `1 ≤ λ₂ ≤ λ₁`. -/
theorem skewStandardCount_div_standardCount_twoRow_eq_aitken
    {K : Type*} [Field K] [CharZero K] {lam₁ lam₂ μ₁ : ℕ}
    (h : lam₂ ≤ lam₁) (_h2 : 1 ≤ lam₂) :
    ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : K) /
        (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      (((lam₁ + lam₂ - μ₁)! : K) *
          ((YoungDiagram.aitkenEntry ((lam₁ : ℤ) - μ₁) * YoungDiagram.aitkenEntry (lam₂ : ℤ) -
            YoungDiagram.aitkenEntry ((lam₁ : ℤ) + 1) *
              YoungDiagram.aitkenEntry ((lam₂ : ℤ) - μ₁ - 1) : ℚ) : K)) /
        (((lam₁ + lam₂)! : K) *
          ((YoungDiagram.aitkenEntry (lam₁ : ℤ) * YoungDiagram.aitkenEntry (lam₂ : ℤ) -
            YoungDiagram.aitkenEntry ((lam₁ : ℤ) + 1) *
              YoungDiagram.aitkenEntry ((lam₂ : ℤ) - 1) : ℚ) : K)) := by
  have hden : (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      ((lam₁ + lam₂)! : K) *
        ((YoungDiagram.aitkenEntry (lam₁ : ℤ) * YoungDiagram.aitkenEntry (lam₂ : ℤ) -
          YoungDiagram.aitkenEntry ((lam₁ : ℤ) + 1) *
            YoungDiagram.aitkenEntry ((lam₂ : ℤ) - 1) : ℚ) : K) := by
    have h0 := skewStandardCount_twoRow_oneRow_eq_aitken (K := K) h (Nat.zero_le lam₁)
    rw [oneRowDiagram_zero_eq_bot, YoungDiagram.skewStandardCount_bot] at h0
    have hs1 : ((lam₁ : ℤ) - ((0 : ℕ) : ℤ)) = (lam₁ : ℤ) := by omega
    have hs2 : ((lam₂ : ℤ) - ((0 : ℕ) : ℤ) - 1) = ((lam₂ : ℤ) - 1) := by omega
    rwa [Nat.sub_zero, hs1, hs2] at h0
  rw [hden]
  by_cases hμ : μ₁ ≤ lam₁
  · rw [skewStandardCount_twoRow_oneRow_eq_aitken (K := K) h hμ]
  · have hnot : ¬ (oneRowDiagram μ₁ ≤ twoRowDiagram lam₁ lam₂ h) := fun hle ↦
      hμ ((oneRowDiagram_le_twoRowDiagram_iff h).mp hle)
    have hzero : (oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) = 0 :=
      YoungDiagram.skewStandardCount_of_not_le hnot
    have hn1 : ((lam₁ : ℤ) - μ₁) < 0 := by omega
    have hn2 : ((lam₂ : ℤ) - μ₁ - 1) < 0 := by omega
    rw [hzero, YoungDiagram.aitkenEntry_of_neg hn1, YoungDiagram.aitkenEntry_of_neg hn2]
    simp

/-- Counterexample for `eq-probtw-c` (`blocking_ideals.tex:1364-1377`, `arXiv:2501.11073v5`): for
`λ = (3, 2)` and `μ = (2)`, the compiled inverted ratio `f^λ / f^{λ/μ}` equals `5 / 3`, whereas
the true ratio `f^{λ/μ} / f^λ` is `3 / 5`. -/
theorem erratum_eq_probtw_c_counterexample :
    (TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) : ℚ) /
        ((oneRowDiagram 2).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) = 5 / 3 ∧
      ((oneRowDiagram 2).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) /
        (TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) : ℚ) = 3 / 5 ∧
      (TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) : ℚ) /
        ((oneRowDiagram 2).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) ≠
        ((oneRowDiagram 2).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) /
          (TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) : ℚ) := by
  have hskew : ((oneRowDiagram 2).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) = 3 := by
    rw [skewStandardCount_twoRow_oneRow_of_ge_cast (K := ℚ) (by omega) (by omega) (by omega)]
    norm_num [Nat.factorial]
  have hstd : (TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) : ℚ) = 5 := by
    rw [standardCount_twoRow_cast (K := ℚ) 3 2 (by omega)]
    norm_num [Nat.factorial]
  rw [hskew, hstd]
  norm_num

/-- Sharp repair for `eq-qtw-ce` (`lemma-flm-tworows`, `blocking_ideals.tex:1382-1385`): when
`λ₂ ≤ μ₁ ≤ λ₁`,
`f^{(λ₁, λ₂) / (μ₁)} / f^{(λ₁, λ₂)} = ((λ₁ + λ₂ - μ₁)! * (λ₁ + 1)!) /
  ((λ₁ - μ₁)! * (λ₁ + λ₂)! * (1 + λ₁ - λ₂))`. -/
theorem skewStandardCount_div_standardCount_twoRow_of_ge
    {K : Type*} [Field K] [CharZero K] {lam₁ lam₂ μ₁ : ℕ}
    (h : lam₂ ≤ lam₁) (h1 : lam₂ ≤ μ₁) (h2 : μ₁ ≤ lam₁) :
    ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : K) /
        (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      (((lam₁ + lam₂ - μ₁)! : K) * ((lam₁ + 1)! : K)) /
        (((lam₁ - μ₁)! : K) * ((lam₁ + lam₂)! : K) * (1 + lam₁ - lam₂ : K)) := by
  rw [skewStandardCount_twoRow_oneRow_of_ge_cast (K := K) h h1 h2,
    standardCount_twoRow_cast (K := K) lam₁ lam₂ h]
  have hsub : ((1 + lam₁ - lam₂ : ℕ) : K) = (1 + lam₁ - lam₂ : K) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hdiff_ne : (1 + lam₁ - lam₂ : K) ≠ 0 := by
    rw [← hsub]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hf1 : ((lam₁ - μ₁)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (lam₂ ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((lam₁ + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((lam₁ + lam₂)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Counterexample for `eq-qtw-ce` (`blocking_ideals.tex:1383-1384`, `arXiv:2501.11073v5`): for
`λ = (3, 2)` and `μ = (2)` (`λ₂ ≤ μ₁`), the compiled formula (omitting `(λ₁ + λ₂)!` from the
denominator) gives `72`, whereas the true ratio `f^{λ/μ} / f^λ` is `3 / 5`. -/
theorem erratum_eq_qtw_ce_counterexample :
    (((3 + 2 - 2)! : ℚ) / ((3 - 2)! : ℚ)) * (((3 + 1)! : ℚ) / (1 + 3 - 2 : ℚ)) = 72 ∧
      ((oneRowDiagram 2).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) /
        (TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) : ℚ) = 3 / 5 ∧
      (((3 + 2 - 2)! : ℚ) / ((3 - 2)! : ℚ)) * (((3 + 1)! : ℚ) / (1 + 3 - 2 : ℚ)) ≠
        ((oneRowDiagram 2).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) /
          (TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) : ℚ) := by
  have htrue : ((oneRowDiagram 2).skewStandardCount (twoRowDiagram 3 2 (by omega)) : ℚ) /
      (TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) : ℚ) = 3 / 5 := by
    rw [skewStandardCount_div_standardCount_twoRow_of_ge (K := ℚ) (by omega) (by omega) (by omega)]
    norm_num [Nat.factorial]
  rw [htrue]
  norm_num [Nat.factorial]

/-- Closed-form ratio `f^{(λ₁, λ₂) / (μ₁)} / f^{(λ₁, λ₂)} = twoRowSkewRatioFormula λ₁ λ₂ μ₁`
when `μ₁ < λ₂ ≤ λ₁` (`eq-flq-sym` in `lemma-flm-tworows`, `blocking_ideals.tex:1390`). -/
theorem skewStandardCount_div_standardCount_twoRow_of_lt {lam₁ lam₂ μ₁ : ℕ}
    (h : lam₂ ≤ lam₁) (hμ : μ₁ < lam₂) :
    ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : ℝ) /
        (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : ℝ) =
      twoRowSkewRatioFormula lam₁ lam₂ μ₁ := by
  rw [skewStandardCount_twoRow_oneRow_of_lt (K := ℝ) h hμ,
    standardCount_twoRow_cast (K := ℝ) lam₁ lam₂ h, twoRowSkewRatioFormula_def]
  have hfac1 : ((lam₁ + 1)! : ℝ) = ((lam₁ : ℝ) + 1) * (lam₁ ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac2 : (lam₂ ! : ℝ) = (lam₂ : ℝ) * ((lam₂ - 1)! : ℝ) := by
    have hpos : lam₂ ≠ 0 := by omega
    have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred hpos)
    push_cast at hnat
    exact hnat.symm
  have h12 : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr h
  have hd1 : (1 + (lam₁ : ℝ) - (lam₂ : ℝ)) ≠ 0 := by linarith
  have hd2 : ((lam₁ : ℝ) - (lam₂ : ℝ) + 1) ≠ 0 := by linarith
  have hlam2 : (lam₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf1 : ((lam₁ - μ₁)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (lam₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((lam₁ + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((lam₂ - μ₁ - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf5 : ((lam₁ + lam₂)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac1, hfac2]
  field_simp
  ring

/-- Asymptotic limit of the two-row skew ratio (`eq-flq-eqlim` in `lemma-flm-tworows`,
`blocking_ideals.tex:1397`): as `(λ₁, λ₂) → (∞, ∞)` along `boundedDiffFilter r`
(`λ₂ ≤ λ₁ ≤ λ₂ + r`), `f^{(λ₁, λ₂) / (μ₁)} / f^{(λ₁, λ₂)} → (μ₁ + 1) / 2 ^ μ₁`. -/
theorem tendsto_skewStandardCount_div_standardCount_twoRow (μ₁ r : ℕ) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        if h : p.2 ≤ p.1 ∧ μ₁ ≤ p.1 then
          ((oneRowDiagram μ₁).skewStandardCount (twoRowDiagram p.1 p.2 h.1) : ℝ) /
            (TauCeti.standardCount (twoRowDiagram p.1 p.2 h.1) : ℝ)
        else 0)
      (boundedDiffFilter r)
      (𝓝 (((μ₁ : ℝ) + 1) / (2 : ℝ) ^ μ₁)) := by
  refine (tendsto_twoRowSkewRatioFormula μ₁ r).congr' ?_
  rw [Filter.EventuallyEq, eventually_boundedDiffFilter_iff]
  refine ⟨μ₁ + 1, fun lam₁ lam₂ h2 hle _ ↦ ?_⟩
  have hcond : lam₂ ≤ lam₁ ∧ μ₁ ≤ lam₁ := ⟨hle, by omega⟩
  simp only [hcond]
  exact (skewStandardCount_div_standardCount_twoRow_of_lt hle (by omega)).symm

end

end Papers.arxiv_2501_11073
