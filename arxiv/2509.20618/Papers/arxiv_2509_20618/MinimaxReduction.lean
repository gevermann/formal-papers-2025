module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.OffsetProcesses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transductive and Sequential Square-Loss Minimax Regression Games and Dual Reductions

Multi-round minimax regret games for transductive and sequential online square-loss regression over
`[-2, 2]`, dual lower bounds via expected offset Rademacher processes (`C = 2`), and pair lower
bounds for `arXiv:2509.20618v1`.

## Main declarations

- `minimaxRoundStep`, `iteratedMinimaxValue`, `transductiveRegretValue`, `seqMinimaxRoundStep`,
  `iteratedSeqMinimaxValue`, `onlineRegressionValue`: backward-recursive transductive and sequential
  square-loss minimax regression games over `[-2, 2]`.
- `expectedNonseqOffsetRademacher_le_transductiveRegretValue`,
  `sSup_expectedNonseqOffsetRademacher_le_transductiveRegretValue`,
  `expectedSeqOffsetRademacher_le_onlineRegressionValue`,
  `sSup_expectedSeqOffsetRademacher_le_onlineRegressionValue`: pointwise and supremum dual
  reductions to expected offset Rademacher complexity at scale `C = 2`.
- `transductiveRegretValue_ge_sq_div_four_of_pair`, `transductiveRegretValue_ge_of_pair`,
  `onlineRegressionValue_ge_sq_div_four_of_pair`, `onlineRegressionValue_ge_of_pair`: `(α / 2)^2`
  regret lower bounds for `α`-separated pairs of functions at horizon `n ≥ 1`.

## Source correspondence

- `natarajan.tex` (`arXiv:2509.20618v1`): `\label{eq: transductive}`
  (`L231–235`), `\label{lem:transductive}` (`L238–243`, proof `L681–695`),
  `\label{corr: transductive}` (`L246–250`), Section 3.4 (`L383–392`), and
  `\label{corr: sequential}` (`L944–949`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

/-! ### 1. Transductive and Sequential Square-Loss Minimax Regression Games -/

section MinimaxDefs

/-- One round of the transductive square-loss minimax game over `[-2, 2]`:
`inf_{yHat ∈ [-2, 2]} sup_{y ∈ [-2, 2]} V(snoc yHist y, snoc yHatHist yHat)`. -/
def minimaxRoundStep {k : ℕ} (V : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ)
    (yHist yHatHist : Fin k → ℝ) : ℝ :=
  sInf { u : ℝ | ∃ yHat ∈ Set.Icc (-2 : ℝ) 2,
    u = sSup { w : ℝ | ∃ y ∈ Set.Icc (-2 : ℝ) 2,
      w = V (Fin.snoc yHist y) (Fin.snoc yHatHist yHat) } }

/-- Definitional unfolding of `minimaxRoundStep`. -/
lemma minimaxRoundStep_def {k : ℕ} (V : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ)
    (yHist yHatHist : Fin k → ℝ) :
    minimaxRoundStep V yHist yHatHist =
      sInf { u : ℝ | ∃ yHat ∈ Set.Icc (-2 : ℝ) 2,
        u = sSup { w : ℝ | ∃ y ∈ Set.Icc (-2 : ℝ) 2,
          w = V (Fin.snoc yHist y) (Fin.snoc yHatHist yHat) } } := by rfl

/-- Backward-recursive `n`-round minimax game value
`{inf_{yHat_t ∈ [-2, 2]} sup_{y_t ∈ [-2, 2]}}_{t=1}^n Φ(y, yHat)`. -/
def iteratedMinimaxValue : ∀ {n : ℕ}, ((Fin n → ℝ) → (Fin n → ℝ) → ℝ) → ℝ
  | 0, Φ => Φ Fin.elim0 Fin.elim0
  | _ + 1, Φ =>
    minimaxRoundStep (fun y1 yHat1 ↦ iteratedMinimaxValue
      (fun yTail yHatTail ↦ Φ (Fin.cons (y1 0) yTail) (Fin.cons (yHat1 0) yHatTail)))
      Fin.elim0 Fin.elim0

/-- At horizon `0`, `iteratedMinimaxValue Φ` evaluates `Φ` on empty histories. -/
@[simp, grind =]
lemma iteratedMinimaxValue_zero (Φ : (Fin 0 → ℝ) → (Fin 0 → ℝ) → ℝ) :
    iteratedMinimaxValue Φ = Φ Fin.elim0 Fin.elim0 := by rfl

/-- At horizon `n + 1`, `iteratedMinimaxValue Φ` peels off the first round via
`minimaxRoundStep`. -/
lemma iteratedMinimaxValue_succ {n : ℕ} (Φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ) :
    iteratedMinimaxValue Φ = minimaxRoundStep (fun y1 yHat1 ↦ iteratedMinimaxValue
      (fun yTail yHatTail ↦ Φ (Fin.cons (y1 0) yTail) (Fin.cons (yHat1 0) yHatTail)))
      Fin.elim0 Fin.elim0 := by rfl

/-- One round of the sequential square-loss minimax game:
`sup_{x ∈ X} inf_{yHat ∈ [-2, 2]} sup_{y ∈ [-2, 2]}`. -/
def seqMinimaxRoundStep {X : Type*} {k : ℕ}
    (V : (Fin (k + 1) → X) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ)
    (xHist : Fin k → X) (yHist yHatHist : Fin k → ℝ) : ℝ :=
  sSup { q : ℝ | ∃ x : X, q = sInf { u : ℝ | ∃ yHat ∈ Set.Icc (-2 : ℝ) 2,
    u = sSup { w : ℝ | ∃ y ∈ Set.Icc (-2 : ℝ) 2,
      w = V (Fin.snoc xHist x) (Fin.snoc yHist y) (Fin.snoc yHatHist yHat) } } }

/-- Definitional unfolding of `seqMinimaxRoundStep`. -/
lemma seqMinimaxRoundStep_def {X : Type*} {k : ℕ}
    (V : (Fin (k + 1) → X) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ)
    (xHist : Fin k → X) (yHist yHatHist : Fin k → ℝ) :
    seqMinimaxRoundStep V xHist yHist yHatHist =
      sSup { q : ℝ | ∃ x : X, q = sInf { u : ℝ | ∃ yHat ∈ Set.Icc (-2 : ℝ) 2,
        u = sSup { w : ℝ | ∃ y ∈ Set.Icc (-2 : ℝ) 2,
          w = V (Fin.snoc xHist x) (Fin.snoc yHist y) (Fin.snoc yHatHist yHat) } } } := by rfl

/-- Backward-recursive `n`-round sequential minimax game value
`{sup_{x_t ∈ X} inf_{yHat_t ∈ [-2, 2]} sup_{y_t ∈ [-2, 2]}}_{t=1}^n Φ(x, y, yHat)`. -/
def iteratedSeqMinimaxValue {X : Type*} [Nonempty X] :
    ∀ {n : ℕ}, ((Fin n → X) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) → ℝ
  | 0, Φ => Φ Fin.elim0 Fin.elim0 Fin.elim0
  | _ + 1, Φ =>
    seqMinimaxRoundStep (fun x1 y1 yHat1 ↦ iteratedSeqMinimaxValue (fun xTail yTail yHatTail ↦
      Φ (Fin.cons (x1 0) xTail) (Fin.cons (y1 0) yTail) (Fin.cons (yHat1 0) yHatTail)))
      Fin.elim0 Fin.elim0 Fin.elim0

/-- At horizon `0`, `iteratedSeqMinimaxValue Φ` evaluates `Φ` on empty histories. -/
@[simp, grind =]
lemma iteratedSeqMinimaxValue_zero {X : Type*} [Nonempty X]
    (Φ : (Fin 0 → X) → (Fin 0 → ℝ) → (Fin 0 → ℝ) → ℝ) :
    iteratedSeqMinimaxValue Φ = Φ Fin.elim0 Fin.elim0 Fin.elim0 := by rfl

/-- At horizon `n + 1`, `iteratedSeqMinimaxValue Φ` peels off the first round via
`seqMinimaxRoundStep`. -/
lemma iteratedSeqMinimaxValue_succ {X : Type*} [Nonempty X] {n : ℕ}
    (Φ : (Fin (n + 1) → X) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ) :
    iteratedSeqMinimaxValue Φ = seqMinimaxRoundStep
      (fun x1 y1 yHat1 ↦ iteratedSeqMinimaxValue (fun xTail yTail yHatTail ↦
        Φ (Fin.cons (x1 0) xTail) (Fin.cons (y1 0) yTail) (Fin.cons (yHat1 0) yHatTail)))
      Fin.elim0 Fin.elim0 Fin.elim0 := by rfl

/-- Transductive `n`-round minimax square-loss regret value `𝒱_n(F)` with predictions and
outcomes in `[-2, 2]`. -/
def transductiveRegretValue {X : Type*} (F : Set (X → ℝ)) (n : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ x : Fin n → X, v = iteratedMinimaxValue (fun y yHat ↦
    ∑ t : Fin n, (yHat t - y t) ^ 2 -
      sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f (x t) - y t) ^ 2 }) }

/-- Definitional unfolding of `transductiveRegretValue`. -/
lemma transductiveRegretValue_def {X : Type*} (F : Set (X → ℝ)) (n : ℕ) :
    transductiveRegretValue F n = sSup { v : ℝ | ∃ x : Fin n → X,
      v = iteratedMinimaxValue (fun y yHat ↦
        ∑ t : Fin n, (yHat t - y t) ^ 2 -
          sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f (x t) - y t) ^ 2 }) } := by rfl

/-- Sequential `n`-round minimax square-loss online regression value `𝒱_n^{seq}(F)` with
predictions and outcomes in `[-2, 2]`. -/
def onlineRegressionValue {X : Type*} [Nonempty X] (F : Set (X → ℝ)) (n : ℕ) : ℝ :=
  iteratedSeqMinimaxValue (fun x y yHat ↦
    ∑ t : Fin n, (yHat t - y t) ^ 2 -
      sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f (x t) - y t) ^ 2 })

/-- Definitional unfolding of `onlineRegressionValue`. -/
lemma onlineRegressionValue_def {X : Type*} [Nonempty X] (F : Set (X → ℝ)) (n : ℕ) :
    onlineRegressionValue F n = iteratedSeqMinimaxValue (fun x y yHat ↦
      ∑ t : Fin n, (yHat t - y t) ^ 2 -
        sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f (x t) - y t) ^ 2 }) := by rfl

end MinimaxDefs

/-! ### 2. Dual Reductions to Offset Rademacher Complexity -/

section MinimaxReductions

private lemma zero_mem_Icc_neg_two_two : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := by norm_num

@[simp]
private lemma snoc_elim0_zero {α : Type*} (a : α) :
    (@Fin.snoc 0 (fun _ ↦ α) Fin.elim0 a) 0 = a :=
  Fin.snoc_last (α := fun _ ↦ α) a Fin.elim0

private lemma add_rademacherPM_mem_Icc {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (b : Bool) :
    μ + rademacherPM b ∈ Set.Icc (-2 : ℝ) 2 :=
  ⟨by linarith [hμ.1, (rademacherPM_mem_Icc b).1], by linarith [hμ.2, (rademacherPM_mem_Icc b).2]⟩

private lemma seqMinimaxRoundStep_unit {k : ℕ}
    (W : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ) (xHist : Fin k → Unit)
    (yHist yHatHist : Fin k → ℝ) :
    seqMinimaxRoundStep (fun (_ : Fin (k + 1) → Unit) y yHat ↦ W y yHat) xHist yHist yHatHist =
      minimaxRoundStep W yHist yHatHist := by
  rw [seqMinimaxRoundStep_def, minimaxRoundStep_def]
  set val := sInf { u : ℝ | ∃ yHat ∈ Set.Icc (-2 : ℝ) 2,
    u = sSup { w : ℝ | ∃ y ∈ Set.Icc (-2 : ℝ) 2,
      w = W (Fin.snoc yHist y) (Fin.snoc yHatHist yHat) } }
  have hS : { q : ℝ | ∃ _x : Unit, q = val } = {val} := by
    ext q; exact ⟨fun ⟨_, hq⟩ ↦ hq, fun hq ↦ ⟨(), hq⟩⟩
  rw [hS, csSup_singleton]

private lemma iteratedMinimaxValue_eq_seq_unit :
    ∀ {n : ℕ} (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
      iteratedMinimaxValue Φ = iteratedSeqMinimaxValue (fun (_ : Fin n → Unit) y yHat ↦ Φ y yHat)
  | 0, _ => rfl
  | _ + 1, Φ => by
    rw [iteratedMinimaxValue_succ, iteratedSeqMinimaxValue_succ]
    simp_rw [← iteratedMinimaxValue_eq_seq_unit]
    exact (seqMinimaxRoundStep_unit _ Fin.elim0 Fin.elim0 Fin.elim0).symm

private lemma bddAbove_Icc_image {g : ℝ → ℝ} {M : ℝ} (hg : ∀ y ∈ Set.Icc (-2 : ℝ) 2, |g y| ≤ M) :
    BddAbove { w : ℝ | ∃ y ∈ Set.Icc (-2 : ℝ) 2, w = g y } :=
  ⟨M, by rintro w ⟨y, hy, rfl⟩; exact (abs_le.mp (hg y hy)).2⟩

private lemma abs_sSup_Icc_le {g : ℝ → ℝ} {M : ℝ} (hg : ∀ y ∈ Set.Icc (-2 : ℝ) 2, |g y| ≤ M) :
    |sSup { w : ℝ | ∃ y ∈ Set.Icc (-2 : ℝ) 2, w = g y }| ≤ M :=
  abs_le.mpr ⟨le_csSup_of_le (bddAbove_Icc_image hg) ⟨0, zero_mem_Icc_neg_two_two, rfl⟩
    (abs_le.mp (hg 0 zero_mem_Icc_neg_two_two)).1,
    csSup_le ⟨g 0, 0, zero_mem_Icc_neg_two_two, rfl⟩
      (by rintro w ⟨y, hy, rfl⟩; exact (abs_le.mp (hg y hy)).2)⟩

private lemma abs_sInf_Icc_le {g : ℝ → ℝ} {M : ℝ} (hg : ∀ yHat ∈ Set.Icc (-2 : ℝ) 2, |g yHat| ≤ M) :
    |sInf { u : ℝ | ∃ yHat ∈ Set.Icc (-2 : ℝ) 2, u = g yHat }| ≤ M :=
  abs_le.mpr ⟨le_csInf ⟨g 0, 0, zero_mem_Icc_neg_two_two, rfl⟩
    (by rintro u ⟨yHat, hyHat, rfl⟩; exact (abs_le.mp (hg yHat hyHat)).1),
    csInf_le_of_le ⟨-M, by rintro u ⟨yHat, hyHat, rfl⟩; exact (abs_le.mp (hg yHat hyHat)).1⟩
      ⟨0, zero_mem_Icc_neg_two_two, rfl⟩ (abs_le.mp (hg 0 zero_mem_Icc_neg_two_two)).2⟩

private lemma abs_sSup_type_le {X : Type*} [Nonempty X] {g : X → ℝ} {M : ℝ}
    (hg : ∀ x : X, |g x| ≤ M) : |sSup { q : ℝ | ∃ x : X, q = g x }| ≤ M := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact abs_le.mpr ⟨le_csSup_of_le ⟨M, by rintro q ⟨x, rfl⟩; exact (abs_le.mp (hg x)).2⟩
    ⟨x₀, rfl⟩ (abs_le.mp (hg x₀)).1,
    csSup_le ⟨_, x₀, rfl⟩ (by rintro q ⟨x, rfl⟩; exact (abs_le.mp (hg x)).2)⟩

private lemma abs_iteratedSeqMinimaxValue_le {X : Type*} [Nonempty X] {n : ℕ} {M : ℝ}
    (Φ : (Fin n → X) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hΦ : ∀ x y yHat, (∀ t, y t ∈ Set.Icc (-2 : ℝ) 2) →
      (∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) → |Φ x y yHat| ≤ M) :
    |iteratedSeqMinimaxValue Φ| ≤ M := by
  induction n with
  | zero => exact hΦ Fin.elim0 Fin.elim0 Fin.elim0 (fun t ↦ t.elim0) (fun t ↦ t.elim0)
  | succ n ih =>
    rw [iteratedSeqMinimaxValue_succ, seqMinimaxRoundStep_def]
    exact abs_sSup_type_le fun x ↦ abs_sInf_Icc_le fun yHat hyHat ↦
      abs_sSup_Icc_le fun y hy ↦ ih _ fun _ _ _ hyT hyHatT ↦
        hΦ _ _ _ (Fin.forall_fin_succ.mpr ⟨by simpa using hy, hyT⟩)
          (Fin.forall_fin_succ.mpr ⟨by simpa using hyHat, hyHatT⟩)

private lemma abs_iteratedMinimaxValue_le {n : ℕ} {M : ℝ} (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hΦ : ∀ y yHat, (∀ t, y t ∈ Set.Icc (-2 : ℝ) 2) →
      (∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) → |Φ y yHat| ≤ M) :
    |iteratedMinimaxValue Φ| ≤ M := by
  rw [iteratedMinimaxValue_eq_seq_unit]
  exact abs_iteratedSeqMinimaxValue_le _ fun _ y yHat hy hyHat ↦ hΦ y yHat hy hyHat

private lemma bddAbove_outerSup_seqMinimax {X : Type*} [Nonempty X] {n : ℕ} {M : ℝ}
    (Φ : (Fin (n + 1) → X) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (hΦ : ∀ x y yHat, (∀ t, y t ∈ Set.Icc (-2 : ℝ) 2) →
      (∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) → |Φ x y yHat| ≤ M) :
    BddAbove { q : ℝ | ∃ x : X, q = sInf { u : ℝ | ∃ yHat ∈ Set.Icc (-2 : ℝ) 2,
      u = sSup { w : ℝ | ∃ y ∈ Set.Icc (-2 : ℝ) 2,
        w = iteratedSeqMinimaxValue (fun xTail yTail yHatTail ↦
          Φ (Fin.cons ((@Fin.snoc 0 (fun _ ↦ X) Fin.elim0 x) 0) xTail)
            (Fin.cons ((@Fin.snoc 0 (fun _ ↦ ℝ) Fin.elim0 y) 0) yTail)
            (Fin.cons ((@Fin.snoc 0 (fun _ ↦ ℝ) Fin.elim0 yHat) 0) yHatTail)) } } } :=
  ⟨M, by
    rintro q ⟨x, rfl⟩
    exact (abs_le.mp (abs_sInf_Icc_le fun yHat hyHat ↦ abs_sSup_Icc_le fun y hy ↦
      abs_iteratedSeqMinimaxValue_le _ fun _ _ _ hyT hyHatT ↦
        hΦ _ _ _ (Fin.forall_fin_succ.mpr ⟨by simpa using hy, hyT⟩)
          (Fin.forall_fin_succ.mpr ⟨by simpa using hyHat, hyHatT⟩))).2⟩

private lemma bddAbove_innerSup_seqMinimax {X : Type*} [Nonempty X] {n : ℕ} {M : ℝ}
    (Φ : (Fin (n + 1) → X) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (hΦ : ∀ x y yHat, (∀ t, y t ∈ Set.Icc (-2 : ℝ) 2) →
      (∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) → |Φ x y yHat| ≤ M)
    (x₀ : X) {yHat₀ : ℝ} (hyHat₀ : yHat₀ ∈ Set.Icc (-2 : ℝ) 2) :
    BddAbove { w : ℝ | ∃ y₀ ∈ Set.Icc (-2 : ℝ) 2,
      w = iteratedSeqMinimaxValue (fun xTail yTail yHatTail ↦
        Φ (Fin.cons ((@Fin.snoc 0 (fun _ ↦ X) Fin.elim0 x₀) 0) xTail)
          (Fin.cons ((@Fin.snoc 0 (fun _ ↦ ℝ) Fin.elim0 y₀) 0) yTail)
          (Fin.cons ((@Fin.snoc 0 (fun _ ↦ ℝ) Fin.elim0 yHat₀) 0) yHatTail)) } :=
  bddAbove_Icc_image fun y₀ hy₀ ↦ abs_iteratedSeqMinimaxValue_le _ fun _ _ _ hyT hyHatT ↦
    hΦ _ _ _ (Fin.forall_fin_succ.mpr ⟨by simpa using hy₀, hyT⟩)
      (Fin.forall_fin_succ.mpr ⟨by simpa using hyHat₀, hyHatT⟩)

private lemma avg_finBool_succ_le_of_branches {n : ℕ} (R : (Fin (n + 1) → Bool) → ℝ)
    {cT cF s : ℝ} (hc : 0 ≤ cT + cF)
    (hT : (∑ εTail : Fin n → Bool, (R (Fin.cons true εTail) + cT)) / (2 : ℝ) ^ n ≤ s)
    (hF : (∑ εTail : Fin n → Bool, (R (Fin.cons false εTail) + cF)) / (2 : ℝ) ^ n ≤ s) :
    (∑ ε : Fin (n + 1) → Bool, R ε) / (2 : ℝ) ^ (n + 1) ≤ s := by
  have hadd : ∀ (g : (Fin n → Bool) → ℝ) (c : ℝ),
      (∑ εTail : Fin n → Bool, (g εTail + c)) / (2 : ℝ) ^ n =
        (∑ εTail : Fin n → Bool, g εTail) / (2 : ℝ) ^ n + c := fun g c ↦ by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, add_div]
    rw [mul_div_cancel_left₀ _ (by positivity)]
  rw [hadd _ cT] at hT; rw [hadd _ cF] at hF
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv fun _ ↦ Bool
  have hsplit : (∑ ε : Fin (n + 1) → Bool, R ε) =
      (∑ εTail : Fin n → Bool, R (Fin.cons true εTail)) +
        (∑ εTail : Fin n → Bool, R (Fin.cons false εTail)) := by
    rw [← Fintype.sum_equiv e (fun p ↦ R (e p)) R fun _ ↦ rfl, Fintype.sum_prod_type,
      Fintype.sum_bool]; rfl
  rw [hsplit, show (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 by ring, ← div_div, add_div]
  linarith

private lemma avg_le_iteratedSeqMinimaxValue {X : Type*} [Nonempty X] {n : ℕ} {M : ℝ}
    (Φ : (Fin n → X) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hΦbdd : ∀ x y yHat, (∀ t, y t ∈ Set.Icc (-2 : ℝ) 2) →
      (∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) → |Φ x y yHat| ≤ M)
    (xTree : MistakeTree X n) (μTree : MistakeTree ℝ n)
    (hμ : ∀ ε t, μTree.queryAt ε t ∈ Set.Icc (-1 : ℝ) 1) (R : (Fin n → Bool) → ℝ)
    (hΦ : ∀ (ε : Fin n → Bool) (yHat : Fin n → ℝ), (∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) →
      ∑ t : Fin n, ((yHat t - μTree.queryAt ε t) ^ 2 -
        2 * rademacherPM (ε t) * (yHat t - μTree.queryAt ε t)) + R ε ≤
        Φ (xTree.queryAt ε) (fun t ↦ μTree.queryAt ε t + rademacherPM (ε t)) yHat) :
    (∑ ε : Fin n → Bool, R ε) / (2 : ℝ) ^ n ≤ iteratedSeqMinimaxValue Φ := by
  induction n with
  | zero =>
    cases xTree; cases μTree
    simp only [iteratedSeqMinimaxValue_zero, pow_zero, div_one]
    have h0 := hΦ Fin.elim0 Fin.elim0 (fun t ↦ t.elim0)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h0
    have hsum : (∑ ε : Fin 0 → Bool, R ε) = R Fin.elim0 := by
      rw [Fintype.sum_unique]; exact congrArg R (Subsingleton.elim _ _)
    rw [Subsingleton.elim ((MistakeTree.leaf : MistakeTree X 0).queryAt Fin.elim0) Fin.elim0,
      Subsingleton.elim (fun t : Fin 0 ↦
        (MistakeTree.leaf : MistakeTree ℝ 0).queryAt Fin.elim0 t +
          rademacherPM (Fin.elim0 t)) Fin.elim0] at h0
    linarith
  | succ n ih =>
    cases xTree with | node x₀ xLeft xRight =>
      cases μTree with | node μ₀ μLeft μRight =>
        rw [iteratedSeqMinimaxValue_succ, seqMinimaxRoundStep_def]
        refine le_trans ?_ (le_csSup (bddAbove_outerSup_seqMinimax Φ hΦbdd) ⟨x₀, rfl⟩)
        refine le_csInf ⟨_, 0, zero_mem_Icc_neg_two_two, rfl⟩ ?_
        rintro u ⟨yHat₀, hyHat₀, rfl⟩
        set W : Set ℝ := { w : ℝ | ∃ y ∈ Set.Icc (-2 : ℝ) 2,
          w = iteratedSeqMinimaxValue (fun xTail yTail yHatTail ↦
            Φ (Fin.cons ((@Fin.snoc 0 (fun _ ↦ X) Fin.elim0 x₀) 0) xTail)
              (Fin.cons ((@Fin.snoc 0 (fun _ ↦ ℝ) Fin.elim0 y) 0) yTail)
              (Fin.cons ((@Fin.snoc 0 (fun _ ↦ ℝ) Fin.elim0 yHat₀) 0) yHatTail)) }
        have hbddW : BddAbove W := bddAbove_innerSup_seqMinimax Φ hΦbdd x₀ hyHat₀
        let y₀ : Bool → ℝ := fun b ↦ μ₀ + rademacherPM b
        let Φb : Bool → (Fin n → X) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
          fun b xTail yTail yHatTail ↦
            Φ (Fin.cons x₀ xTail) (Fin.cons (y₀ b) yTail) (Fin.cons yHat₀ yHatTail)
        let xSub : Bool → MistakeTree X n := fun b ↦ if b then xRight else xLeft
        let μSub : Bool → MistakeTree ℝ n := fun b ↦ if b then μRight else μLeft
        let eps : Bool → (Fin n → Bool) → Fin (n + 1) → Bool := fun b εTail ↦ Fin.cons b εTail
        let cB : Bool → ℝ := fun b ↦ (yHat₀ - μ₀) ^ 2 - 2 * rademacherPM b * (yHat₀ - μ₀)
        have hbranch : ∀ b : Bool,
            (∑ εTail : Fin n → Bool, (R (eps b εTail) + cB b)) / (2 : ℝ) ^ n ≤ sSup W := fun b ↦ by
          have hy₀b : y₀ b ∈ Set.Icc (-2 : ℝ) 2 :=
            add_rademacherPM_mem_Icc (by simpa using hμ (fun _ ↦ b) 0) b
          have hih := ih (Φb b) (fun _ _ _ hyT hyHatT ↦
            hΦbdd _ _ _ (Fin.forall_fin_succ.mpr ⟨hy₀b, hyT⟩)
              (Fin.forall_fin_succ.mpr ⟨hyHat₀, hyHatT⟩))
            (xSub b) (μSub b) (fun εTail j ↦ by simpa [μSub, eps] using hμ (eps b εTail) j.succ)
            (fun εTail ↦ R (eps b εTail) + cB b) fun εTail yHatTail hyHatTail ↦ by
              have hstep := hΦ (eps b εTail) (Fin.cons yHat₀ yHatTail)
                (Fin.forall_fin_succ.mpr ⟨hyHat₀, hyHatTail⟩)
              have hxcons : Fin.cons x₀ ((xSub b).queryAt εTail) =
                  (MistakeTree.node x₀ xLeft xRight).queryAt (eps b εTail) := by
                ext t; refine Fin.cases (by simp [eps]) (fun j ↦ ?_) t
                rw [Fin.cons_succ, MistakeTree.queryAt_node_succ]; simp [xSub, eps]
              have hycons : Fin.cons (y₀ b) (fun j ↦ (μSub b).queryAt εTail j +
                  rademacherPM (εTail j)) =
                  fun t ↦ (MistakeTree.node μ₀ μLeft μRight).queryAt (eps b εTail) t +
                    rademacherPM (eps b εTail t) := by
                ext t; refine Fin.cases (by simp [y₀, eps]) (fun j ↦ ?_) t
                rw [Fin.cons_succ, MistakeTree.queryAt_node_succ]; simp [μSub, eps]
              rw [Fin.sum_univ_succ] at hstep
              change _ ≤ Φ (Fin.cons x₀ ((xSub b).queryAt εTail))
                (Fin.cons (y₀ b) (fun j ↦ (μSub b).queryAt εTail j + rademacherPM (εTail j)))
                (Fin.cons yHat₀ yHatTail)
              rw [hxcons, hycons]
              simp only [eps, MistakeTree.queryAt_node_zero, MistakeTree.queryAt_node_succ,
                Fin.cons_zero, Fin.cons_succ] at hstep
              dsimp [cB, μSub]; linarith
          exact hih.trans (le_csSup hbddW ⟨y₀ b, hy₀b, by congr 1⟩)
        exact avg_finBool_succ_le_of_branches R (by
          have hsq := sq_nonneg (yHat₀ - μ₀)
          simp only [cB, rademacherPM_true, rademacherPM_false]; linarith)
          (hbranch true) (hbranch false)

private lemma abs_regressionPayoff_le {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty)
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (x : Fin n → X) (y yHat : Fin n → ℝ)
    (hy : ∀ t, y t ∈ Set.Icc (-2 : ℝ) 2) (hyHat : ∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) :
    |∑ t : Fin n, (yHat t - y t) ^ 2 -
      sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f (x t) - y t) ^ 2 }| ≤ 25 * (n : ℝ) := by
  have h1_nonneg : 0 ≤ ∑ t : Fin n, (yHat t - y t) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  have h1_le : ∑ t : Fin n, (yHat t - y t) ^ 2 ≤ 16 * (n : ℝ) :=
    (Finset.sum_le_sum (g := fun _ ↦ (16 : ℝ)) fun t _ ↦ by
      nlinarith [(hyHat t).1, (hyHat t).2, (hy t).1, (hy t).2]).trans_eq (by simp [mul_comm])
  set S : Set ℝ := { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f (x t) - y t) ^ 2 }
  have hS_nonneg : ∀ s ∈ S, 0 ≤ s := by
    rintro s ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_nonneg : 0 ≤ sInf S := le_csInf ⟨_, hF.some, hF.some_mem, rfl⟩ hS_nonneg
  obtain ⟨f₀, hf₀⟩ := hF
  have h2_le : sInf S ≤ 9 * (n : ℝ) := (csInf_le ⟨0, hS_nonneg⟩ ⟨f₀, hf₀, rfl⟩).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (9 : ℝ)) fun t _ ↦ by
      nlinarith [(hFbdd f₀ hf₀ (x t)).1, (hFbdd f₀ hf₀ (x t)).2, (hy t).1, (hy t).2]).trans_eq
      (by simp [mul_comm]))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The set of `n`-round minimax game values over `x : Fin n → X` defining
`transductiveRegretValue F n` is bounded above by `25 * n` for nonempty `[-1, 1]`-valued `F`. -/
lemma bddAbove_transductiveRegretValue {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty)
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    BddAbove { v : ℝ | ∃ x : Fin n → X, v = iteratedMinimaxValue (fun y yHat ↦
      ∑ t : Fin n, (yHat t - y t) ^ 2 -
        sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f (x t) - y t) ^ 2 }) } :=
  ⟨25 * (n : ℝ), by
    rintro v ⟨x, rfl⟩
    exact (abs_le.mp (abs_iteratedMinimaxValue_le _
      fun y yHat hy hyHat ↦ abs_regressionPayoff_le hF hFbdd x y yHat hy hyHat)).2⟩

/-- Characterization of `transductiveRegretValue F n ≤ a` for nonempty `X` and nonempty
`[-1, 1]`-valued `F`. -/
lemma transductiveRegretValue_le_iff {X : Type*} [Nonempty X] {F : Set (X → ℝ)}
    (hF : F.Nonempty) (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) (a : ℝ) :
    transductiveRegretValue F n ≤ a ↔
      ∀ x : Fin n → X, iteratedMinimaxValue (fun y yHat ↦
        ∑ t : Fin n, (yHat t - y t) ^ 2 -
          sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f (x t) - y t) ^ 2 }) ≤ a := by
  rw [transductiveRegretValue_def]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun h x ↦ (le_csSup (bddAbove_transductiveRegretValue hF hFbdd n) ⟨x, rfl⟩).trans h,
    fun h ↦ csSup_le ⟨_, fun _ ↦ x₀, rfl⟩ ?_⟩
  rintro v ⟨x, rfl⟩; exact h x

private lemma offset_sum_le_payoff_diff {X : Type*} {F : Set (X → ℝ)} {n : ℕ}
    (x : Fin n → X) (μ : Fin n → ℝ) (ε : Fin n → Bool) (yHat : Fin n → ℝ)
    {f : X → ℝ} (hf : f ∈ F) :
    ∑ t : Fin n, (2 * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2) ≤
      (∑ t : Fin n, (yHat t - (μ t + rademacherPM (ε t))) ^ 2 -
        ∑ t : Fin n, ((yHat t - μ t) ^ 2 - 2 * rademacherPM (ε t) * (yHat t - μ t))) -
      sInf { s : ℝ | ∃ g ∈ F, s = ∑ t : Fin n, (g (x t) - (μ t + rademacherPM (ε t))) ^ 2 } := by
  set y : Fin n → ℝ := fun t ↦ μ t + rademacherPM (ε t)
  have hinf : sInf { s : ℝ | ∃ g ∈ F, s = ∑ t : Fin n, (g (x t) - y t) ^ 2 } ≤
      ∑ t : Fin n, (f (x t) - y t) ^ 2 :=
    csInf_le ⟨0, by rintro s ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
      ⟨f, hf, rfl⟩
  have hid : ∑ t : Fin n, (2 * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2) =
      (∑ t : Fin n, (yHat t - y t) ^ 2 -
        ∑ t : Fin n, ((yHat t - μ t) ^ 2 - 2 * rademacherPM (ε t) * (yHat t - μ t))) -
      ∑ t : Fin n, (f (x t) - y t) ^ 2 := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp [y]; nlinarith [rademacherPM_sq (ε t)]
  linarith

/-- **Pointwise dual reduction for sequential square-loss online regression**: for nonempty `X`,
any nonempty class `F` taking values in `[-1, 1]`, and any depth-`n` trees `x` in `X` and `μ` in
`[-1, 1]`, `expectedSeqOffsetRademacher F 2 μ x ≤ onlineRegressionValue F n`. -/
theorem expectedSeqOffsetRademacher_le_onlineRegressionValue {X : Type*} [Nonempty X]
    {F : Set (X → ℝ)} (hF : F.Nonempty) (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ}
    (μ : MistakeTree ℝ n) (hμ : ∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1)
    (x : MistakeTree X n) :
    expectedSeqOffsetRademacher F 2 μ x ≤ onlineRegressionValue F n := by
  rw [expectedSeqOffsetRademacher_def, onlineRegressionValue_def]
  refine avg_le_iteratedSeqMinimaxValue _
    (fun x' y yHat hy hyHat ↦ abs_regressionPayoff_le hF hFbdd x' y yHat hy hyHat)
    x μ hμ (fun ε ↦ seqOffsetRademacher F 2 μ x ε) fun ε yHat _ ↦ ?_
  have hsup := (seqOffsetRademacher_le_iff hF 2 μ x ε _).mpr
    fun f hf ↦ offset_sum_le_payoff_diff (x.queryAt ε) (μ.queryAt ε) ε yHat hf
  linarith

/-- **Pointwise dual reduction for transductive square-loss online regression**: for any nonempty
class `F` taking values in `[-1, 1]`, `μ : Fin n → [-1, 1]`, and `x : Fin n → X`,
`expectedNonseqOffsetRademacher F 2 μ x ≤ transductiveRegretValue F n`. -/
theorem expectedNonseqOffsetRademacher_le_transductiveRegretValue {X : Type*}
    {F : Set (X → ℝ)} (hF : F.Nonempty) (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ}
    (μ : Fin n → ℝ) (hμ : ∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) (x : Fin n → X) :
    expectedNonseqOffsetRademacher F 2 μ x ≤ transductiveRegretValue F n := by
  rw [expectedNonseqOffsetRademacher_def]
  have havg : (∑ ε : Fin n → Bool, nonseqOffsetRademacher F 2 μ x ε) / (2 : ℝ) ^ n ≤
      iteratedMinimaxValue (fun y yHat ↦ ∑ t : Fin n, (yHat t - y t) ^ 2 -
        sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f (x t) - y t) ^ 2 }) := by
    rw [iteratedMinimaxValue_eq_seq_unit]
    refine avg_le_iteratedSeqMinimaxValue _
      (fun _ y yHat hy hyHat ↦ abs_regressionPayoff_le hF hFbdd x y yHat hy hyHat)
      (tupleMistakeTree fun _ ↦ ()) (tupleMistakeTree μ) (fun _ t ↦ by simpa using hμ t)
      (fun ε ↦ nonseqOffsetRademacher F 2 μ x ε) fun ε yHat _ ↦ ?_
    have hsup := (nonseqOffsetRademacher_le_iff hF 2 μ x ε _).mpr
      fun f hf ↦ offset_sum_le_payoff_diff x μ ε yHat hf
    simp only [queryAt_tupleMistakeTree]; linarith
  exact havg.trans (le_csSup (bddAbove_transductiveRegretValue hF hFbdd n) ⟨x, rfl⟩)

/-- The set of values `expectedNonseqOffsetRademacher F C μ x` over `x : Fin n → X` and
`μ : Fin n → [-1, 1]` is bounded above by `n * (C^2 / 4)`. -/
lemma bddAbove_expectedNonseqOffsetRademacher_set {X : Type*} (F : Set (X → ℝ)) (C : ℝ) (n : ℕ) :
    BddAbove { v : ℝ | ∃ (x : Fin n → X) (μ : Fin n → ℝ),
      (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedNonseqOffsetRademacher F C μ x } :=
  ⟨(n : ℝ) * (C ^ 2 / 4), by
    rintro v ⟨x, μ, _, rfl⟩
    exact expectedNonseqOffsetRademacher_le_mul_sq_div_four F C μ x⟩

/-- **Supremum dual reduction for transductive square-loss online regression**: for nonempty `X`
and any nonempty class `F` taking values in `[-1, 1]`, the supremum of
`expectedNonseqOffsetRademacher F 2 μ x` over `x : Fin n → X` and `μ : Fin n → [-1, 1]` is at most
`transductiveRegretValue F n`. -/
theorem sSup_expectedNonseqOffsetRademacher_le_transductiveRegretValue {X : Type*} [Nonempty X]
    {F : Set (X → ℝ)} (hF : F.Nonempty) (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    sSup { v : ℝ | ∃ (x : Fin n → X) (μ : Fin n → ℝ),
      (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedNonseqOffsetRademacher F 2 μ x } ≤
      transductiveRegretValue F n := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine csSup_le ⟨_, fun _ ↦ x₀, fun _ ↦ 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro v ⟨x, μ, hμ, rfl⟩
  exact expectedNonseqOffsetRademacher_le_transductiveRegretValue hF hFbdd μ hμ x

/-- The set of values `expectedSeqOffsetRademacher F C μ x` over depth-`n` trees `x` in `X` and
`μ` in `[-1, 1]` is bounded above by `n * (C^2 / 4)`. -/
lemma bddAbove_expectedSeqOffsetRademacher_set {X : Type*} (F : Set (X → ℝ)) (C : ℝ) (n : ℕ) :
    BddAbove { v : ℝ | ∃ (x : MistakeTree X n) (μ : MistakeTree ℝ n),
      (∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedSeqOffsetRademacher F C μ x } :=
  ⟨(n : ℝ) * (C ^ 2 / 4), by
    rintro v ⟨x, μ, _, rfl⟩
    exact expectedSeqOffsetRademacher_le_mul_sq_div_four F C μ x⟩

/-- **Supremum dual reduction for sequential square-loss online regression**: for nonempty `X` and
any nonempty class `F` taking values in `[-1, 1]`, the supremum of
`expectedSeqOffsetRademacher F 2 μ x` over depth-`n` trees `x` in `X` and `μ` in `[-1, 1]` is at
most `onlineRegressionValue F n`. -/
theorem sSup_expectedSeqOffsetRademacher_le_onlineRegressionValue {X : Type*} [Nonempty X]
    {F : Set (X → ℝ)} (hF : F.Nonempty) (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    sSup { v : ℝ | ∃ (x : MistakeTree X n) (μ : MistakeTree ℝ n),
      (∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedSeqOffsetRademacher F 2 μ x } ≤
      onlineRegressionValue F n := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine csSup_le ⟨_, tupleMistakeTree (fun _ ↦ x₀), tupleMistakeTree (fun _ ↦ 0),
    fun b t ↦ by rw [queryAt_tupleMistakeTree]; norm_num, rfl⟩ ?_
  rintro v ⟨x, μ, hμ, rfl⟩
  exact expectedSeqOffsetRademacher_le_onlineRegressionValue hF hFbdd μ hμ x

private lemma sInf_zero_set_eq_zero {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty) :
    sInf { s : ℝ | ∃ _f ∈ F, s = 0 } = 0 := by
  have hset : { s : ℝ | ∃ _f ∈ F, s = 0 } = {0} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hs⟩ ↦ hs, fun hs ↦ ⟨hF.some, hF.some_mem, hs⟩⟩
  rw [hset, csInf_singleton]

/-- At horizon `0`, `transductiveRegretValue F 0 = 0` for nonempty `F`. -/
@[simp, grind =]
lemma transductiveRegretValue_zero {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty) :
    transductiveRegretValue F 0 = 0 := by
  rw [transductiveRegretValue_def]
  have hS : { v : ℝ | ∃ x : Fin 0 → X, v = iteratedMinimaxValue (fun y yHat ↦
      ∑ t : Fin 0, (yHat t - y t) ^ 2 -
        sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin 0, (f (x t) - y t) ^ 2 }) } = {0} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iteratedMinimaxValue_zero,
      Finset.univ_eq_empty, Finset.sum_empty, zero_sub, sInf_zero_set_eq_zero hF, neg_zero]
    exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨Fin.elim0, hv⟩⟩
  rw [hS, csSup_singleton]

/-- At horizon `0`, `onlineRegressionValue F 0 = 0` for nonempty `F`. -/
@[simp, grind =]
lemma onlineRegressionValue_zero {X : Type*} [Nonempty X] {F : Set (X → ℝ)} (hF : F.Nonempty) :
    onlineRegressionValue F 0 = 0 := by
  rw [onlineRegressionValue_def, iteratedSeqMinimaxValue_zero]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, sInf_zero_set_eq_zero hF, neg_zero]

end MinimaxReductions

/-! ### 3. Two-Function Pair Lower Bounds and Non-Vacuity Witness -/

section PairLowerBounds

private lemma cons_snoc_const_eq {α : Type*} (k : ℕ) (a : α) :
    Fin.cons ((@Fin.snoc 0 (fun _ ↦ α) Fin.elim0 a) 0) (fun _ : Fin k ↦ a) =
      fun _ : Fin (k + 1) ↦ a := by
  ext t; refine Fin.cases ?_ (fun _ ↦ ?_) t <;> simp

private lemma const_le_iteratedSeqMinimaxValue {X : Type*} [Nonempty X] {k : ℕ} {M : ℝ}
    (Ψ : (Fin k → X) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ)
    (hΨbdd : ∀ x y yHat, (∀ t, y t ∈ Set.Icc (-2 : ℝ) 2) →
      (∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) → |Ψ x y yHat| ≤ M)
    (x₀ : X) {yConst : ℝ} (hyConst : yConst ∈ Set.Icc (-2 : ℝ) 2) {c : ℝ}
    (hc : ∀ yHat : Fin k → ℝ, (∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) →
      c ≤ Ψ (fun _ ↦ x₀) (fun _ ↦ yConst) yHat) :
    c ≤ iteratedSeqMinimaxValue Ψ := by
  induction k with
  | zero =>
    rw [iteratedSeqMinimaxValue_zero]; convert hc (fun _ ↦ yConst) (fun t ↦ t.elim0)
  | succ k ih =>
    rw [iteratedSeqMinimaxValue_succ, seqMinimaxRoundStep_def]
    refine le_trans ?_ (le_csSup (bddAbove_outerSup_seqMinimax Ψ hΨbdd) ⟨x₀, rfl⟩)
    refine le_csInf ⟨_, 0, zero_mem_Icc_neg_two_two, rfl⟩ ?_
    rintro u ⟨yHat₀, hyHat₀, rfl⟩
    refine le_trans ?_
      (le_csSup (bddAbove_innerSup_seqMinimax Ψ hΨbdd x₀ hyHat₀) ⟨yConst, hyConst, rfl⟩)
    refine ih _ (fun _ _ _ hyT hyHatT ↦
      hΨbdd _ _ _ (Fin.forall_fin_succ.mpr ⟨by simpa using hyConst, hyT⟩)
        (Fin.forall_fin_succ.mpr ⟨by simpa using hyHat₀, hyHatT⟩)) fun yHatTail hyHatTail ↦ ?_
    have hstep := hc (Fin.cons yHat₀ yHatTail) (Fin.forall_fin_succ.mpr ⟨hyHat₀, hyHatTail⟩)
    rwa [← cons_snoc_const_eq k x₀, ← cons_snoc_const_eq k yConst] at hstep

private lemma sInf_const_sq_eq_zero {X : Type*} {F : Set (X → ℝ)} {fi : X → ℝ}
    (hfi : fi ∈ F) (x₀ : X) (k : ℕ) :
    sInf { s : ℝ | ∃ f ∈ F, s = ∑ _t : Fin k, (f x₀ - fi x₀) ^ 2 } = 0 := by
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨fi, hfi, by simp⟩) (le_csInf ⟨_, fi, hfi, rfl⟩ ?_) <;>
    (rintro s ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma pair_sq_div_four_le_max (a b u : ℝ) :
    (a - b) ^ 2 / 4 ≤ max ((u - a) ^ 2) ((u - b) ^ 2) := by
  nlinarith [le_max_left ((u - a) ^ 2) ((u - b) ^ 2),
    le_max_right ((u - a) ^ 2) ((u - b) ^ 2), sq_nonneg ((u - a) + (u - b))]

private lemma mem_Icc_neg_two_two_of_mem_Icc_neg_one_one {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    z ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hz.1], by linarith [hz.2]⟩

private lemma half_sq_le_sub_sq_div_four {a b α : ℝ} (hα : 0 ≤ α) (hgap : α ≤ |a - b|) :
    (α / 2) ^ 2 ≤ (a - b) ^ 2 / 4 := by
  have hsq : α ^ 2 ≤ (a - b) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hα hgap 2
  linarith

/-- **Exact pair lower bound for sequential square-loss online regression**: if `n ≥ 1`,
`f₁, f₂ ∈ F` (with `F` taking values in `[-1, 1]`), and `x₀ : X`, then
`(f₁ x₀ - f₂ x₀)^2 / 4 ≤ onlineRegressionValue F n`. -/
theorem onlineRegressionValue_ge_sq_div_four_of_pair {X : Type*} [Nonempty X] {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    {f₁ f₂ : X → ℝ} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) (x₀ : X) :
    (f₁ x₀ - f₂ x₀) ^ 2 / 4 ≤ onlineRegressionValue F n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hF : F.Nonempty := ⟨f₁, hf₁⟩
  let Φ : (Fin (m + 1) → X) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → ℝ := fun x y yHat ↦
    ∑ t : Fin (m + 1), (yHat t - y t) ^ 2 -
      sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin (m + 1), (f (x t) - y t) ^ 2 }
  have hΦbdd : ∀ x y yHat, (∀ t, y t ∈ Set.Icc (-2 : ℝ) 2) →
      (∀ t, yHat t ∈ Set.Icc (-2 : ℝ) 2) → |Φ x y yHat| ≤ 25 * ((m + 1 : ℕ) : ℝ) :=
    fun x y yHat hy hyHat ↦ abs_regressionPayoff_le hF hFbdd x y yHat hy hyHat
  have hbranch : ∀ {fi : X → ℝ} (hfi : fi ∈ F) (yHat₀ : ℝ) (hyHat₀ : yHat₀ ∈ Set.Icc (-2 : ℝ) 2),
      (yHat₀ - fi x₀) ^ 2 ≤ iteratedSeqMinimaxValue (fun xTail yTail yHatTail ↦
        Φ (Fin.cons ((@Fin.snoc 0 (fun _ ↦ X) Fin.elim0 x₀) 0) xTail)
          (Fin.cons ((@Fin.snoc 0 (fun _ ↦ ℝ) Fin.elim0 (fi x₀)) 0) yTail)
          (Fin.cons ((@Fin.snoc 0 (fun _ ↦ ℝ) Fin.elim0 yHat₀) 0) yHatTail)) := by
    intro fi hfi yHat₀ hyHat₀
    have hyi := mem_Icc_neg_two_two_of_mem_Icc_neg_one_one (hFbdd fi hfi x₀)
    refine const_le_iteratedSeqMinimaxValue _
      (fun _ _ _ hyT hyHatT ↦ hΦbdd _ _ _ (Fin.forall_fin_succ.mpr ⟨by simpa using hyi, hyT⟩)
        (Fin.forall_fin_succ.mpr ⟨by simpa using hyHat₀, hyHatT⟩)) x₀ hyi fun _ _ ↦ ?_
    dsimp [Φ]; rw [cons_snoc_const_eq, cons_snoc_const_eq, sInf_const_sq_eq_zero hfi x₀ (m + 1),
      sub_zero, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, snoc_elim0_zero, Fin.cons_succ]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [onlineRegressionValue_def]
  change (f₁ x₀ - f₂ x₀) ^ 2 / 4 ≤ iteratedSeqMinimaxValue Φ
  rw [iteratedSeqMinimaxValue_succ, seqMinimaxRoundStep_def]
  refine le_trans ?_ (le_csSup (bddAbove_outerSup_seqMinimax Φ hΦbdd) ⟨x₀, rfl⟩)
  refine le_csInf ⟨_, 0, zero_mem_Icc_neg_two_two, rfl⟩ ?_
  rintro u ⟨yHat₀, hyHat₀, rfl⟩
  have hbddW := bddAbove_innerSup_seqMinimax Φ hΦbdd x₀ hyHat₀
  exact (pair_sq_div_four_le_max (f₁ x₀) (f₂ x₀) yHat₀).trans
    (max_le ((hbranch hf₁ yHat₀ hyHat₀).trans (le_csSup hbddW
      ⟨f₁ x₀, mem_Icc_neg_two_two_of_mem_Icc_neg_one_one (hFbdd f₁ hf₁ x₀), rfl⟩))
      ((hbranch hf₂ yHat₀ hyHat₀).trans (le_csSup hbddW
        ⟨f₂ x₀, mem_Icc_neg_two_two_of_mem_Icc_neg_one_one (hFbdd f₂ hf₂ x₀), rfl⟩)))

/-- **Exact pair lower bound for transductive square-loss minimax regret**: if `n ≥ 1`,
`f₁, f₂ ∈ F` (with `F` taking values in `[-1, 1]`), and `x₀ : X`, then
`(f₁ x₀ - f₂ x₀)^2 / 4 ≤ transductiveRegretValue F n`. -/
theorem transductiveRegretValue_ge_sq_div_four_of_pair {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    {f₁ f₂ : X → ℝ} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) (x₀ : X) :
    (f₁ x₀ - f₂ x₀) ^ 2 / 4 ≤ transductiveRegretValue F n := by
  have hF : F.Nonempty := ⟨f₁, hf₁⟩
  let F' : Set (Unit → ℝ) := { g | ∃ f ∈ F, g = fun _ ↦ f x₀ }
  have hF'bdd : ∀ g ∈ F', ∀ u, g u ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro g ⟨f, hf, rfl⟩ _; exact hFbdd f hf x₀
  have hpair := onlineRegressionValue_ge_sq_div_four_of_pair hF'bdd hn
    (f₁ := fun _ ↦ f₁ x₀) (f₂ := fun _ ↦ f₂ x₀) ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩ ()
  have heq : onlineRegressionValue F' n = iteratedMinimaxValue (fun y yHat ↦
      ∑ t : Fin n, (yHat t - y t) ^ 2 -
        sInf { s : ℝ | ∃ f ∈ F, s = ∑ t : Fin n, (f x₀ - y t) ^ 2 }) := by
    rw [onlineRegressionValue_def, iteratedMinimaxValue_eq_seq_unit]
    congr 1; ext _ y yHat; congr 2; ext s
    simp only [Set.mem_ofPred_eq, F']
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hs⟩ ↦ ⟨f, hf, hs⟩, fun ⟨f, hf, hs⟩ ↦ ⟨_, ⟨f, hf, rfl⟩, hs⟩⟩
  rw [heq] at hpair
  exact hpair.trans (le_csSup (bddAbove_transductiveRegretValue hF hFbdd n) ⟨fun _ ↦ x₀, rfl⟩)

/-- **Gapped pair lower bound for transductive square-loss minimax regret**: if `n ≥ 1` and
`f₁, f₂ ∈ F` (with `F` taking values in `[-1, 1]`) satisfy `α ≤ |f₁ x₀ - f₂ x₀|` (`0 ≤ α`), then
`(α / 2)^2 ≤ transductiveRegretValue F n`. -/
theorem transductiveRegretValue_ge_of_pair {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    {f₁ f₂ : X → ℝ} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) {x₀ : X} {α : ℝ} (hα : 0 ≤ α)
    (hgap : α ≤ |f₁ x₀ - f₂ x₀|) :
    (α / 2) ^ 2 ≤ transductiveRegretValue F n :=
  (half_sq_le_sub_sq_div_four hα hgap).trans
    (transductiveRegretValue_ge_sq_div_four_of_pair hFbdd hn hf₁ hf₂ x₀)

/-- **Gapped pair lower bound for sequential square-loss online regression**: if `n ≥ 1` and
`f₁, f₂ ∈ F` (with `F` taking values in `[-1, 1]`) satisfy `α ≤ |f₁ x₀ - f₂ x₀|` (`0 ≤ α`), then
`(α / 2)^2 ≤ onlineRegressionValue F n`. -/
theorem onlineRegressionValue_ge_of_pair {X : Type*} [Nonempty X] {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    {f₁ f₂ : X → ℝ} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) {x₀ : X} {α : ℝ} (hα : 0 ≤ α)
    (hgap : α ≤ |f₁ x₀ - f₂ x₀|) :
    (α / 2) ^ 2 ≤ onlineRegressionValue F n :=
  (half_sq_le_sub_sq_div_four hα hgap).trans
    (onlineRegressionValue_ge_sq_div_four_of_pair hFbdd hn hf₁ hf₂ x₀)

/-- Nontrivial positive witness on `Bool` for the offset Rademacher dual reductions: the
two-function class `{b ↦ ±rademacherPM b}` has strictly positive expected offset Rademacher
complexity and minimax regret at horizon `1`. -/
lemma exists_nontrivial_pos_minimax_dual_witness :
    ∃ (X : Type) (_ : Nontrivial X) (F : Set (X → ℝ))
      (μ : Fin 1 → ℝ) (x : Fin 1 → X) (μT : MistakeTree ℝ 1) (xT : MistakeTree X 1),
      F.Nonempty ∧ (∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) ∧
      0 < expectedNonseqOffsetRademacher F 2 μ x ∧
      expectedNonseqOffsetRademacher F 2 μ x ≤ transductiveRegretValue F 1 ∧
      0 < expectedSeqOffsetRademacher F 2 μT xT ∧
      expectedSeqOffsetRademacher F 2 μT xT ≤ onlineRegressionValue F 1 := by
  let f₁ : Bool → ℝ := fun b ↦ rademacherPM b
  let f₂ : Bool → ℝ := fun b ↦ -rademacherPM b
  let F : Set (Bool → ℝ) := {f₁, f₂}
  have hF_ne : F.Nonempty := ⟨f₁, Set.mem_insert _ _⟩
  have hF_bdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro f (rfl | rfl) z
    · exact rademacherPM_mem_Icc z
    · have h := rademacherPM_mem_Icc z; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  let μ : Fin 1 → ℝ := fun _ ↦ 0
  let x : Fin 1 → Bool := fun _ ↦ true
  have hnonseq_pos : 0 < expectedNonseqOffsetRademacher F 2 μ x := by
    rw [expectedNonseqOffsetRademacher_def]
    have hterm : ∀ ε : Fin 1 → Bool, 1 ≤ nonseqOffsetRademacher F 2 μ x ε := fun ε ↦ by
      cases hε0 : ε 0
      · have hle := le_nonseqOffsetRademacher 2 μ x ε
          (Set.mem_insert_of_mem f₁ (Set.mem_singleton f₂))
        simp only [Fin.sum_univ_one, hε0, rademacherPM_false, f₂, rademacherPM_true, μ, x,
          sub_zero] at hle; linarith
      · have hle := le_nonseqOffsetRademacher 2 μ x ε (Set.mem_insert f₁ {f₂})
        simp only [Fin.sum_univ_one, hε0, rademacherPM_true, f₁, μ, x, sub_zero] at hle; linarith
    have hsum : (2 : ℝ) ≤ ∑ ε : Fin 1 → Bool, nonseqOffsetRademacher F 2 μ x ε := by
      simpa using Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) ↦ hterm ε
    linarith
  refine ⟨Bool, inferInstance, F, μ, x, tupleMistakeTree μ, tupleMistakeTree x, hF_ne, hF_bdd,
    hnonseq_pos, expectedNonseqOffsetRademacher_le_transductiveRegretValue hF_ne hF_bdd μ
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) x, by simpa using hnonseq_pos,
    expectedSeqOffsetRademacher_le_onlineRegressionValue hF_ne hF_bdd (tupleMistakeTree μ)
      (fun _ _ ↦ by simp [μ]) (tupleMistakeTree x)⟩

end PairLowerBounds

end Papers.arxiv_2509_20618
