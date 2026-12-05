module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Numerical Considerations
   in Weighted Model Counting", arXiv:2508.06264 (v1), https://arxiv.org/abs/2508.06264v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06264.ApproximationAndIntervals
public import Papers.arxiv_2508_06264.WeightedModelCounting

import Mathlib.Data.List.FinRange
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Weight Catastrophic Cancellation and Linear Precision Lower Bounds (`arXiv:2508.06264v1`)

Formalizes the mixed-sign floating-point cancellation analysis (`\label{sect:neg}`, lines
1099–1131) of Randal E. Bryant, *Numerical Considerations in
Weighted Model Counting* (`arXiv:2508.06264v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06264.rnBinade_cancellation_assoc`.
- `Papers.arxiv_2508_06264.tauPosConj`, `Papers.arxiv_2508_06264.tauNegConj`,
  `Papers.arxiv_2508_06264.tauFormula`, `Papers.arxiv_2508_06264.isSmooth_tauFormula`,
  `Papers.arxiv_2508_06264.isDDNNF_tauFormula`,
  `Papers.arxiv_2508_06264.isDecisionDNNF_tauFormula`.
- `Papers.arxiv_2508_06264.tauWeights`, `Papers.arxiv_2508_06264.tauWeightsReal`,
  `Papers.arxiv_2508_06264.wmc_tauFormula_rat`, `Papers.arxiv_2508_06264.wmc_tauFormula_real`.
- `Papers.arxiv_2508_06264.flArithEval_tauFormula_eq_zero`,
  `Papers.arxiv_2508_06264.lt_precision_of_tauFormula_pos_decimalPrecision`,
  `Papers.arxiv_2508_06264.exists_decisionDNNF_zero_precision_of_linear_le`,
  `Papers.arxiv_2508_06264.no_sublinear_precision_for_decisionDNNF`.

## Source correspondence

- `wmc-arxiv.tex` (`arXiv:2508.06264v1`), `\label{sect:neg}` and
  `\label{eqn:max:precision}` (lines 1106–1131).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2508_06264
open BooleanCircuit FloatingPoint NumericalAnalysis

/-! ### Non-associativity and catastrophic cancellation in `rnBinade` -/

/-- **Floating-point non-associativity and catastrophic cancellation**: for radix-2 precision-`p`
floats `s > 0` and `T ∈ [2 ^ k, 2 ^ (k + 1))` (`1 ≤ p`) with `s < 2 ^ (k - p)`, evaluating
`s + (T - T)` under `rnBinade p` returns `s` (`decimalPrecision = ⊤`), whereas `(s + T) - T`
absorbs `s` into `T` and returns `0` (`approxError = 1`, `decimalPrecision = 0`). -/
theorem rnBinade_cancellation_assoc {p : ℕ} (hp : 1 ≤ p) {k : ℤ} {s T : ℝ}
    (hs_fl : IsBinaryFloat p s) (hT_fl : IsBinaryFloat p T) (hs_pos : 0 < s)
    (hT_lo : (2 : ℝ) ^ k ≤ T) (hT_hi : T < (2 : ℝ) ^ (k + 1))
    (hs_lt : s < (2 : ℝ) ^ (k - (p : ℤ))) :
    rnBinade p (s + rnBinade p (T - T)) = s ∧
    decimalPrecision (rnBinade p (s + rnBinade p (T - T))) s = ⊤ ∧
    rnBinade p (rnBinade p (s + T) - T) = 0 ∧
    approxError (rnBinade p (rnBinade p (s + T) - T)) s = 1 ∧
    decimalPrecision (rnBinade p (rnBinade p (s + T) - T)) s = 0 := by
  have h₁ : rnBinade p (s + rnBinade p (T - T)) = s := by
    rw [sub_self, rnBinade_zero, add_zero, rnBinade_eq_self_of_isBinaryFloat hp hs_fl]
  have habs : rnBinade p (s + T) = T := add_comm s T ▸
    rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp hp k hT_fl hT_lo hT_hi hs_pos.le hs_lt
  have h₂ : rnBinade p (rnBinade p (s + T) - T) = 0 := by rw [habs, sub_self, rnBinade_zero]
  exact ⟨h₁, by rw [h₁, decimalPrecision_self], h₂,
    by rw [h₂, approxError_zero_left hs_pos.ne'], by rw [h₂, decimalPrecision_zero_left hs_pos.ne']⟩

/-! ### Challenging smooth decision-DNNF family $\tau_n$ -/

private lemma map_finRange_ne_nil {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → Literal (Option (Fin n))) : (List.finRange n).map f ≠ [] := by
  intro h; have hlen := congrArg List.length h; simp at hlen; omega

/-- Positive conjunction $\bigwedge_{i=1}^n x_i$ over variables `some i : Option (Fin n)`. -/
def tauPosConj (n : ℕ) (hn : 1 ≤ n) : NNFFormula (Option (Fin n)) :=
  conjLiterals ((List.finRange n).map (fun i ↦ Literal.pos (some i))) (map_finRange_ne_nil hn _)
theorem tauPosConj_def (n : ℕ) (hn : 1 ≤ n)
    (h : (List.finRange n).map (fun i ↦ Literal.pos (some i)) ≠ []) :
    tauPosConj n hn = conjLiterals ((List.finRange n).map (fun i ↦ Literal.pos (some i))) h := by
  rfl

/-- Negative conjunction $\bigwedge_{i=1}^n \overline{x}_i$ over `some i : Option (Fin n)`. -/
def tauNegConj (n : ℕ) (hn : 1 ≤ n) : NNFFormula (Option (Fin n)) :=
  conjLiterals ((List.finRange n).map (fun i ↦ Literal.neg (some i))) (map_finRange_ne_nil hn _)
theorem tauNegConj_def (n : ℕ) (hn : 1 ≤ n)
    (h : (List.finRange n).map (fun i ↦ Literal.neg (some i)) ≠ []) :
    tauNegConj n hn = conjLiterals ((List.finRange n).map (fun i ↦ Literal.neg (some i))) h := by
  rfl

/-- Challenging smooth formula $\tau_n = (z \wedge (\bigwedge_i \overline{x}_i \vee \bigwedge_i
x_i)) \vee (\overline{z} \wedge \bigwedge_i x_i)$ over `Option (Fin n)` (`none` $= z$, `some i`
$= x_i$). -/
def tauFormula (n : ℕ) (hn : 1 ≤ n) : NNFFormula (Option (Fin n)) :=
  .sup (.inf (.posVar none) (.sup (tauNegConj n hn) (tauPosConj n hn)))
    (.inf (.negVar none) (tauPosConj n hn))
theorem tauFormula_def (n : ℕ) (hn : 1 ≤ n) : tauFormula n hn =
    .sup (.inf (.posVar none) (.sup (tauNegConj n hn) (tauPosConj n hn)))
      (.inf (.negVar none) (tauPosConj n hn)) := by rfl

private lemma map_var_pos_some {n : ℕ} (xs : List (Fin n)) :
    (xs.map (fun i ↦ Literal.pos (some i))).map Literal.var = xs.map Option.some := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]
private lemma map_var_neg_some {n : ℕ} (xs : List (Fin n)) :
    (xs.map (fun i ↦ Literal.neg (some i))).map Literal.var = xs.map Option.some := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]
private lemma toFinset_map_some_finRange (n : ℕ) :
    ((List.finRange n).map (Option.some : Fin n → Option (Fin n))).toFinset =
      (Finset.univ : Finset (Option (Fin n))).erase none := by
  ext o; cases o <;> simp [List.mem_finRange]

@[simp, grind =] theorem nnfVars_tauPosConj (n : ℕ) (hn : 1 ≤ n) :
    nnfVars (tauPosConj n hn) = (Finset.univ : Finset (Option (Fin n))).erase none := by
  rw [tauPosConj_def n hn (map_finRange_ne_nil hn _), nnfVars_conjLiterals, map_var_pos_some]
  exact toFinset_map_some_finRange n
@[simp, grind =] theorem nnfVars_tauNegConj (n : ℕ) (hn : 1 ≤ n) :
    nnfVars (tauNegConj n hn) = (Finset.univ : Finset (Option (Fin n))).erase none := by
  rw [tauNegConj_def n hn (map_finRange_ne_nil hn _), nnfVars_conjLiterals, map_var_neg_some]
  exact toFinset_map_some_finRange n

/-- `tauFormula n hn` depends on every variable in `Option (Fin n)`. -/
@[simp, grind =] theorem nnfVars_tauFormula (n : ℕ) (hn : 1 ≤ n) :
    nnfVars (tauFormula n hn) = Finset.univ := by
  ext o; rw [tauFormula_def]; cases o <;> simp

/-- `tauFormula n hn` has exactly `n + 1` variables. -/
theorem card_nnfVars_tauFormula (n : ℕ) (hn : 1 ≤ n) :
    (nnfVars (tauFormula n hn)).card = n + 1 := by
  rw [nnfVars_tauFormula, Finset.card_univ, Fintype.card_option, Fintype.card_fin]

private lemma isSmooth_conjLiterals {X : Type*} [DecidableEq X] (ℓs : List (Literal X))
    (h : ℓs ≠ []) : IsSmooth (conjLiterals ℓs h) := by
  induction ℓs with
  | nil => contradiction
  | cons ℓ rest ih =>
    cases rest with
    | nil => simp
    | cons ℓ' rest' =>
      rw [conjLiterals_cons_cons, isSmooth_inf]
      exact ⟨isSmooth_litToNNF ℓ, ih (List.cons_ne_nil ℓ' rest')⟩

/-- `tauFormula n hn` is smooth for every `1 ≤ n`. -/
theorem isSmooth_tauFormula (n : ℕ) (hn : 1 ≤ n) : IsSmooth (tauFormula n hn) := by
  have hpos : IsSmooth (tauPosConj n hn) := isSmooth_conjLiterals _ _
  have hneg : IsSmooth (tauNegConj n hn) := isSmooth_conjLiterals _ _
  rw [tauFormula_def, isSmooth_sup, isSmooth_inf, isSmooth_inf, isSmooth_sup]
  exact ⟨by ext o; cases o <;> simp, ⟨isSmooth_posVar _, by simp, hneg, hpos⟩,
    isSmooth_negVar _, hpos⟩

private lemma nodup_map_some_finRange (n : ℕ) :
    ((List.finRange n).map (Option.some : Fin n → Option (Fin n))).Nodup :=
  (List.nodup_finRange n).map (Option.some_injective _)
private lemma isDecisionDNNF_tauPosConj (n : ℕ) (hn : 1 ≤ n) :
    IsDecisionDNNF (tauPosConj n hn) := by
  rw [tauPosConj_def n hn (map_finRange_ne_nil hn _)]
  exact isDecisionDNNF_conjLiterals _ (by rw [map_var_pos_some]; exact nodup_map_some_finRange n)
private lemma isDecisionDNNF_tauNegConj (n : ℕ) (hn : 1 ≤ n) :
    IsDecisionDNNF (tauNegConj n hn) := by
  rw [tauNegConj_def n hn (map_finRange_ne_nil hn _)]
  exact isDecisionDNNF_conjLiterals _ (by rw [map_var_neg_some]; exact nodup_map_some_finRange n)

/-- `tauFormula n hn` belongs to the class d-DNNF for every `1 ≤ n`. -/
theorem isDDNNF_tauFormula (n : ℕ) (hn : 1 ≤ n) : IsDDNNF (tauFormula n hn) := by
  have hpos := (isDecisionDNNF_tauPosConj n hn).isDDNNF
  have hneg := (isDecisionDNNF_tauNegConj n hn).isDDNNF
  rw [isDDNNF_iff] at hpos hneg ⊢
  refine ⟨by simp [tauFormula_def, tauPosConj_def n hn (map_finRange_ne_nil hn _),
      tauNegConj_def n hn (map_finRange_ne_nil hn _)], ?_, ?_⟩
  · rw [tauFormula_def]
    simp only [isDecomposable_sup, isDecomposable_inf, isDecomposable_posVar,
      isDecomposable_negVar, nnfVars_posVar, nnfVars_negVar, nnfVars_sup, nnfVars_tauNegConj,
      nnfVars_tauPosConj, Finset.union_idempotent]
    exact ⟨⟨by simp, trivial, hneg.2.1, hpos.2.1⟩, by simp, trivial, hpos.2.1⟩
  · rw [tauFormula_def]
    simp only [isDeterministic_sup, isDeterministic_inf, isDeterministic_posVar,
      isDeterministic_negVar]
    refine ⟨fun α ⟨h1, h2⟩ ↦ by cases hα : α none <;> simp [hα] at h1 h2,
      ⟨trivial, fun α ⟨h1, h2⟩ ↦ ?_, hneg.2.2, hpos.2.2⟩, trivial, hpos.2.2⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    rw [tauNegConj_def n hn (map_finRange_ne_nil hn _), eval_conjLiterals, List.all_map,
      List.all_eq_true] at h1
    rw [tauPosConj_def n hn (map_finRange_ne_nil hn _), eval_conjLiterals, List.all_map,
      List.all_eq_true] at h2
    have hn₀ := h1 i₀ (List.mem_finRange i₀); have hp₀ := h2 i₀ (List.mem_finRange i₀)
    cases hα : α (some i₀) <;> simp [hα] at hn₀ hp₀

/-- For `2 ≤ n`, `tauFormula n` is a constant-free `IsDecisionDNNF` formula. -/
theorem isDecisionDNNF_tauFormula {n : ℕ} (hn : 2 ≤ n) :
    IsDecisionDNNF (tauFormula n (by omega)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hn1 : 1 ≤ m + 2 := by omega
  set rest : List (Fin (m + 2)) :=
    (0 : Fin (m + 1)).succ :: ((List.finRange m).map Fin.succ).map Fin.succ
  have hfin : List.finRange (m + 2) = 0 :: rest := by
    rw [List.finRange_succ, List.finRange_succ, List.map_cons]
  have hrest_ne : ∀ f : Fin (m + 2) → Literal (Option (Fin (m + 2))), rest.map f ≠ [] := by simp
  have hnd_all := nodup_map_some_finRange (m + 2)
  rw [hfin, List.map_cons, List.nodup_cons] at hnd_all
  have h0_not : (some (0 : Fin (m + 2))) ∉
      (rest.map (Option.some : Fin (m + 2) → Option (Fin (m + 2)))).toFinset := by
    simpa using hnd_all.1
  set tailNeg := conjLiterals (rest.map (fun i ↦ Literal.neg (some i))) (hrest_ne _)
  set tailPos := conjLiterals (rest.map (fun i ↦ Literal.pos (some i))) (hrest_ne _)
  have hNeg_eq : tauNegConj (m + 2) hn1 = .inf (.negVar (some 0)) tailNeg := by
    simp only [tauNegConj_def (m + 2) hn1 (map_finRange_ne_nil hn1 _), hfin, rest, List.map_cons,
      conjLiterals_cons_cons, litToNNF_neg, tailNeg]
  have hPos_eq : tauPosConj (m + 2) hn1 = .inf (.posVar (some 0)) tailPos := by
    simp only [tauPosConj_def (m + 2) hn1 (map_finRange_ne_nil hn1 _), hfin, rest, List.map_cons,
      conjLiterals_cons_cons, litToNNF_pos, tailPos]
  have hInner : IsDecisionDNNF (.sup (tauNegConj (m + 2) hn1) (tauPosConj (m + 2) hn1)) := by
    rw [hNeg_eq, hPos_eq]
    exact IsDecisionDNNF.decision_symm (some 0)
      (by simpa [tailNeg, map_var_neg_some] using h0_not)
      (by simpa [tailPos, map_var_pos_some] using h0_not)
      (isDecisionDNNF_conjLiterals _ (by rw [map_var_neg_some]; exact hnd_all.2))
      (isDecisionDNNF_conjLiterals _ (by rw [map_var_pos_some]; exact hnd_all.2))
  rw [tauFormula_def]
  exact IsDecisionDNNF.decision none (by simp) (by simp) hInner
    (isDecisionDNNF_tauPosConj (m + 2) hn1)

/-- Rational weight assignment for $\tau_n$: $w(z) = 1$, $w(\overline{z}) = -1$,
$w(x_i) = 10^9$, and $w(\overline{x}_i) = 10^{-9}$. -/
def tauWeights (n : ℕ) : WeightAssignment (Option (Fin n)) ℚ where
  posWeight | none => 1 | some _ => 10 ^ 9
  negWeight | none => -1 | some _ => (10 ^ 9)⁻¹
theorem tauWeights_def (n : ℕ) : tauWeights n =
    ⟨fun | none => 1 | some _ => 10 ^ 9, fun | none => -1 | some _ => (10 ^ 9)⁻¹⟩ := by rfl
@[simp, grind =] lemma posWeight_tauWeights_none (n : ℕ) : (tauWeights n).posWeight none = 1 := by
  rfl
@[simp, grind =] lemma posWeight_tauWeights_some (n : ℕ) (i : Fin n) :
    (tauWeights n).posWeight (some i) = 10 ^ 9 := by rfl
@[simp, grind =] lemma negWeight_tauWeights_none (n : ℕ) : (tauWeights n).negWeight none = -1 := by
  rfl
@[simp, grind =] lemma negWeight_tauWeights_some (n : ℕ) (i : Fin n) :
    (tauWeights n).negWeight (some i) = (10 ^ 9)⁻¹ := by rfl

/-- Real-valued weight assignment for $\tau_n$, obtained by casting `tauWeights n` to `ℝ`. -/
noncomputable def tauWeightsReal (n : ℕ) : WeightAssignment (Option (Fin n)) ℝ where
  posWeight x := ((tauWeights n).posWeight x : ℝ)
  negWeight x := ((tauWeights n).negWeight x : ℝ)
theorem tauWeightsReal_def (n : ℕ) : tauWeightsReal n =
    ⟨fun x ↦ ((tauWeights n).posWeight x : ℝ), fun x ↦ ((tauWeights n).negWeight x : ℝ)⟩ := by rfl
@[simp, grind =] lemma posWeight_tauWeightsReal_none (n : ℕ) :
    (tauWeightsReal n).posWeight none = 1 := by simp [tauWeightsReal_def]
@[simp, grind =] lemma posWeight_tauWeightsReal_some (n : ℕ) (i : Fin n) :
    (tauWeightsReal n).posWeight (some i) = (10 : ℝ) ^ 9 := by simp [tauWeightsReal_def]
@[simp, grind =] lemma negWeight_tauWeightsReal_none (n : ℕ) :
    (tauWeightsReal n).negWeight none = -1 := by simp [tauWeightsReal_def]
@[simp, grind =] lemma negWeight_tauWeightsReal_some (n : ℕ) (i : Fin n) :
    (tauWeightsReal n).negWeight (some i) = ((10 : ℝ) ^ 9)⁻¹ := by simp [tauWeightsReal_def]

/-- Under `tauWeights n`, `Literal.neg none` ($\overline{z}$) is the unique negative-weight
literal. -/
theorem litWeight_tauWeights_lt_zero_iff (n : ℕ) (ℓ : Literal (Option (Fin n))) :
    (tauWeights n).litWeight ℓ < 0 ↔ ℓ = .neg none := by
  cases ℓ with | pos x => cases x <;> simp | neg x => cases x <;> simp

/-- Under `tauWeightsReal n`, `Literal.neg none` ($\overline{z}$) is the unique negative-weight
literal. -/
theorem litWeight_tauWeightsReal_lt_zero_iff (n : ℕ) (ℓ : Literal (Option (Fin n))) :
    (tauWeightsReal n).litWeight ℓ < 0 ↔ ℓ = .neg none := by
  cases ℓ with | pos x => cases x <;> simp | neg x => cases x <;> simp

private lemma wmc_map_ratCast {X : Type*} [Fintype X] [DecidableEq X]
    (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    wmc ⟨fun x ↦ (w.posWeight x : ℝ), fun x ↦ (w.negWeight x : ℝ)⟩ φ = Rat.cast (wmc w φ) := by
  simp only [wmc_def, WeightAssignment.assignWeight_def, WeightAssignment.assignLitWeight_def]
  push_cast
  exact Finset.sum_congr rfl fun α _ ↦ Finset.prod_congr rfl fun x _ ↦ by cases α x <;> simp

/-- Exact rational weighted model count of $\tau_n$: $w(\tau_n) = 10^{-9n}$. -/
theorem wmc_tauFormula_rat (n : ℕ) (hn : 1 ≤ n) :
    wmc (tauWeights n) (tauFormula n hn) = (10 : ℚ) ^ (-(9 * (n : ℤ))) := by
  have hdd := (isDDNNF_iff.mp (isDDNNF_tauFormula n hn))
  rw [wmc_eq_arithEval_of_smooth (tauWeights n) hdd.2.1 hdd.2.2 (isSmooth_tauFormula n hn)
    (nnfVars_tauFormula n hn), tauFormula_def]
  simp only [arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar,
    WeightAssignment.litWeight_pos, WeightAssignment.litWeight_neg, posWeight_tauWeights_none,
    negWeight_tauWeights_none, tauPosConj_def n hn (map_finRange_ne_nil hn _),
    tauNegConj_def n hn (map_finRange_ne_nil hn _), arithEval_conjLiterals, List.map_map]
  have hpos : ((List.finRange n).map
      ((tauWeights n).litWeight ∘ fun i ↦ Literal.pos (some i))).prod =
      ((10 : ℚ) ^ 9) ^ n := by simp [Function.comp_def]
  have hneg : ((List.finRange n).map
      ((tauWeights n).litWeight ∘ fun i ↦ Literal.neg (some i))).prod =
      (((10 : ℚ) ^ 9)⁻¹) ^ n := by simp [Function.comp_def]
  have hpow : (((10 : ℚ) ^ 9)⁻¹) ^ n = (10 : ℚ) ^ (-(9 * (n : ℤ))) := by
    rw [inv_pow, ← pow_mul, zpow_neg,
      show (9 : ℤ) * (n : ℤ) = ((9 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hpos, hneg, hpow]; ring

/-- Exact real weighted model count of $\tau_n$: $w(\tau_n) = 10^{-9n}$. -/
theorem wmc_tauFormula_real (n : ℕ) (hn : 1 ≤ n) :
    wmc (tauWeightsReal n) (tauFormula n hn) = (10 : ℝ) ^ (-(9 * (n : ℤ))) := by
  rw [tauWeightsReal_def, wmc_map_ratCast, wmc_tauFormula_rat]; push_cast; rfl

/-! ### Catastrophic cancellation on $\tau_n$ and impossibility of sublinear precision -/

private lemma isBinaryFloat_flArithEval {X : Type*} {p : ℕ} (hp : 1 ≤ p)
    (W : Literal X → ℝ) (φ : NNFFormula X) : IsBinaryFloat p (flArithEval (rnBinade p) W φ) := by
  induction φ with
  | const b => cases b <;> simp [isBinaryFloat_one hp]
  | posVar _ => rw [flArithEval_posVar]; exact isBinaryFloat_rnBinade hp _
  | negVar _ => rw [flArithEval_negVar]; exact isBinaryFloat_rnBinade hp _
  | inf _ _ _ _ => rw [flArithEval_inf]; exact isBinaryFloat_rnBinade hp _
  | sup _ _ _ _ => rw [flArithEval_sup]; exact isBinaryFloat_rnBinade hp _

private def flRepeatMul (rnd : ℝ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => a
  | k + 1 => rnd (a * flRepeatMul rnd a k)

private lemma flArithEval_conjLiterals_eq_flRepeatMul {X : Type*} (rnd : ℝ → ℝ)
    {W : Literal X → ℝ} {c : ℝ} {ℓs : List (Literal X)} (hne : ℓs ≠ [])
    (hW : ∀ ℓ ∈ ℓs, W ℓ = c) :
    flArithEval rnd W (conjLiterals ℓs hne) = flRepeatMul rnd (rnd c) (ℓs.length - 1) := by
  induction ℓs with
  | nil => contradiction
  | cons ℓ rest ih =>
    have hℓ : W ℓ = c := hW ℓ List.mem_cons_self
    cases rest with
    | nil => simp [flRepeatMul, hℓ]
    | cons ℓ' rest' =>
      have hsub : (ℓ' :: rest').length.succ - 1 = ((ℓ' :: rest').length - 1) + 1 := by simp
      rw [conjLiterals_cons_cons, flArithEval_inf, flArithEval_litToNNF, hℓ, List.length_cons,
        hsub, flRepeatMul,
        ih (List.cons_ne_nil ℓ' rest') fun y hy ↦ hW y (List.mem_cons_of_mem ℓ hy)]

private lemma flRepeatMul_pos {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < flRepeatMul (rnBinade p) (rnBinade p c) k := by
  have hrnd := fun {v : ℝ} (hv : 0 < v) ↦
    (isValidRounding_rnBinade p).rnd_pos (unitRoundoff_lt_one hp) hv
  induction k with
  | zero => exact hrnd hc
  | succ k ih => exact hrnd (mul_pos (hrnd hc) ih)

private lemma zpow_le_flRepeatMul {p : ℕ} (hp : 1 ≤ p) {c : ℝ} {r : ℤ}
    (hrc : (2 : ℝ) ^ r ≤ c) (k : ℕ) :
    (2 : ℝ) ^ (r * ((k + 1 : ℕ) : ℤ)) ≤ flRepeatMul (rnBinade p) (rnBinade p c) k := by
  have h1 : (2 : ℝ) ^ r ≤ rnBinade p c :=
    (rnBinade_zpow_two hp r).symm.trans_le (rnBinade_mono hp hrc)
  induction k with
  | zero => simpa [flRepeatMul] using h1
  | succ k ih =>
    rw [show r * ((k + 1 + 1 : ℕ) : ℤ) = r + r * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      ← rnBinade_zpow_two hp _, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), flRepeatMul]
    exact rnBinade_mono hp (mul_le_mul h1 ih (by positivity) (le_trans (by positivity) h1))

private lemma flRepeatMul_le_zpow {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) {r : ℤ}
    (hcr : c ≤ (2 : ℝ) ^ r) (k : ℕ) :
    flRepeatMul (rnBinade p) (rnBinade p c) k ≤ (2 : ℝ) ^ (r * ((k + 1 : ℕ) : ℤ)) := by
  have h1 : rnBinade p c ≤ (2 : ℝ) ^ r := (rnBinade_mono hp hcr).trans_eq (rnBinade_zpow_two hp r)
  induction k with
  | zero => simpa [flRepeatMul] using h1
  | succ k ih =>
    rw [show r * ((k + 1 + 1 : ℕ) : ℤ) = r + r * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      ← rnBinade_zpow_two hp _, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), flRepeatMul]
    exact rnBinade_mono hp (mul_le_mul h1 ih (flRepeatMul_pos hp hc k).le (by positivity))

private lemma flRepeatMul_round_bounds {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (1 - unitRoundoff p) ^ (2 * k + 1) * c ^ (k + 1) ≤ flRepeatMul (rnBinade p) (rnBinade p c) k ∧
      flRepeatMul (rnBinade p) (rnBinade p c) k ≤
        (1 + unitRoundoff p) ^ (2 * k + 1) * c ^ (k + 1) := by
  set u := unitRoundoff p
  have hu1 : u < 1 := unitRoundoff_lt_one hp
  have hbnd := fun {v : ℝ} (hv : 0 ≤ v) ↦ (isValidRounding_rnBinade p).bounds_of_nonneg hu1 hv
  obtain ⟨hc_lo, hc_hi⟩ := hbnd hc.le
  have hrc_nn : 0 ≤ rnBinade p c := le_trans (mul_nonneg (by linarith) hc.le) hc_lo
  induction k with
  | zero => simpa [flRepeatMul] using And.intro hc_lo hc_hi
  | succ k ih =>
    set t := flRepeatMul (rnBinade p) (rnBinade p c) k
    have ht_nn : 0 ≤ t := (flRepeatMul_pos hp hc k).le
    obtain ⟨hm_lo, hm_hi⟩ := hbnd (mul_nonneg hrc_nn ht_nn)
    rw [flRepeatMul, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_succ' c (k + 1)]
    refine ⟨?_, ?_⟩
    · calc (1 - u) ^ ((2 * k + 1) + 2) * (c * c ^ (k + 1))
          = (1 - u) * (((1 - u) * c) * ((1 - u) ^ (2 * k + 1) * c ^ (k + 1))) := by ring
        _ ≤ (1 - u) * (rnBinade p c * t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hc_lo ih.1 (by positivity) hrc_nn) (by linarith)
        _ ≤ rnBinade p (rnBinade p c * t) := hm_lo
    · calc rnBinade p (rnBinade p c * t) ≤ (1 + u) * (rnBinade p c * t) := hm_hi
        _ ≤ (1 + u) * (((1 + u) * c) * ((1 + u) ^ (2 * k + 1) * c ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hc_hi ih.2 ht_nn
              (mul_nonneg (by linarith [unitRoundoff_pos p]) hc.le))
              (by linarith [unitRoundoff_pos p])
        _ = (1 + u) ^ ((2 * k + 1) + 2) * (c * c ^ (k + 1)) := by ring

private lemma one_sub_mul_le_pow_sub {u : ℝ} (hu1 : u ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    calc 1 - ((m : ℝ) + 1) * u
        ≤ 1 - ((m : ℝ) + 1) * u + (m : ℝ) * u ^ 2 := by
          linarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg u)]
      _ = (1 - (m : ℝ) * u) * (1 - u) := by ring
      _ ≤ (1 - u) ^ m * (1 - u) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - u) ^ (m + 1) := (pow_succ (1 - u) m).symm

private lemma pow_one_add_le_two_of_mul_le_half {u : ℝ} (hu0 : 0 ≤ u) {m : ℕ}
    (hmu : (m : ℝ) * u ≤ 1 / 2) : (1 + u) ^ m ≤ 2 := by
  rcases m.eq_zero_or_pos with rfl | hm_pos
  · norm_num
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hsub : 1 / 2 ≤ (1 - u) ^ m :=
      le_trans (by linarith) (one_sub_mul_le_pow_sub (by nlinarith) m)
    have hprod : (1 + u) ^ m * (1 - u) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact le_trans (pow_le_pow_left₀ (mul_nonneg (by linarith) (by nlinarith))
        (by nlinarith [sq_nonneg u] : (1 + u) * (1 - u) ≤ 1) m) (by simp)
    nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + u) m]

private lemma two_mul_nat_mul_unitRoundoff_le_quarter {n p : ℕ} (hn : 1 ≤ n) (hp : 58 * n ≤ p) :
    (2 * (n : ℝ)) * unitRoundoff p ≤ 1 / 4 := by
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [unitRoundoff_def]
  calc 2 * (n : ℝ) * (2 : ℝ) ^ (-(p : ℤ))
      ≤ 2 * (2 : ℝ) ^ (n : ℤ) * (2 : ℝ) ^ (-(58 * (n : ℤ))) :=
        mul_le_mul (by linarith) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((1 : ℤ) + (n : ℤ) + -(58 * (n : ℤ))) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    _ ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    _ = 1 / 4 := by norm_num

private lemma rnBinade_zero_one : rnBinade 0 1 = 0 := by
  have h12 : (1 : ℝ) / (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) = ((0 : ℤ) : ℝ) + 1 / 2 := by
    push_cast; norm_num
  rw [rnBinade_of_ne_zero 0 one_ne_zero, binadeUlp_one, machineEps_def, h12,
    roundEven_add_half_of_even (⟨0, rfl⟩ : Even (0 : ℤ))]
  norm_num

/-- **Catastrophic cancellation on $\tau_n$**: for every `1 ≤ n` and every precision `p : ℕ`
satisfying `(p : ℝ) ≤ 18 * (n : ℝ) * Real.logb 2 10 - 3`, IEEE-754 `rnBinade p` arithmetic
evaluates `tauFormula n hn` under `tauWeightsReal n` to `0`, incurring relative error `1` and `0`
decimal digits of precision. -/
theorem flArithEval_tauFormula_eq_zero {n : ℕ} (hn : 1 ≤ n) {p : ℕ}
    (hp_le : (p : ℝ) ≤ 18 * (n : ℝ) * Real.logb 2 10 - 3) :
    flArithEval (rnBinade p) (tauWeightsReal n).litWeight (tauFormula n hn) = 0 ∧
    approxError (flArithEval (rnBinade p) (tauWeightsReal n).litWeight (tauFormula n hn))
      (wmc (tauWeightsReal n) (tauFormula n hn)) = 1 ∧
    decimalPrecision (flArithEval (rnBinade p) (tauWeightsReal n).litWeight (tauFormula n hn))
      (wmc (tauWeightsReal n) (tauFormula n hn)) = 0 := by
  have hwmc_pos : 0 < wmc (tauWeightsReal n) (tauFormula n hn) := by
    rw [wmc_tauFormula_real]; positivity
  suffices hzero :
      flArithEval (rnBinade p) (tauWeightsReal n).litWeight (tauFormula n hn) = 0 from
    ⟨hzero, hzero ▸ approxError_zero_left hwmc_pos.ne',
      hzero ▸ decimalPrecision_zero_left hwmc_pos.ne'⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [tauFormula_def]; simp [rnBinade_zero_one]
  · set W := (tauWeightsReal n).litWeight
    set sHat := flArithEval (rnBinade p) W (tauNegConj n hn)
    set THat := flArithEval (rnBinade p) W (tauPosConj n hn)
    have hs_eq : sHat = flRepeatMul (rnBinade p) (rnBinade p (((10 : ℝ) ^ 9)⁻¹)) (n - 1) := by
      dsimp only [sHat]; rw [tauNegConj_def n hn (map_finRange_ne_nil hn _),
        flArithEval_conjLiterals_eq_flRepeatMul (c := ((10 : ℝ) ^ 9)⁻¹) _ _ fun ℓ hℓ ↦ by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hℓ; simp [W]]
      simp
    have hT_eq : THat = flRepeatMul (rnBinade p) (rnBinade p ((10 : ℝ) ^ 9)) (n - 1) := by
      dsimp only [THat]; rw [tauPosConj_def n hn (map_finRange_ne_nil hn _),
        flArithEval_conjLiterals_eq_flRepeatMul (c := (10 : ℝ) ^ 9) _ _ fun ℓ hℓ ↦ by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hℓ; simp [W]]
      simp
    have hsHat_pos : 0 < sHat := hs_eq ▸ flRepeatMul_pos hp (by positivity) (n - 1)
    have hTHat_pos : 0 < THat := hT_eq ▸ flRepeatMul_pos hp (by positivity) (n - 1)
    have hTHat_fl : IsBinaryFloat p THat := isBinaryFloat_flArithEval hp W (tauPosConj n hn)
    set k := binadeExponent THat
    have hTHat_lo : (2 : ℝ) ^ k ≤ THat := by
      simpa [abs_of_pos hTHat_pos] using zpow_binadeExponent_le_abs hTHat_pos.ne'
    have hTHat_hi : THat < (2 : ℝ) ^ (k + 1) := by
      simpa [abs_of_pos hTHat_pos] using abs_lt_zpow_binadeExponent_add_one hTHat_pos.ne'
    have hn_pred : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hsHat_lt : sHat < (2 : ℝ) ^ (k - (p : ℤ)) := by
      by_cases hp58 : p < 58 * n
      · have hT29 : (2 : ℝ) ^ ((29 : ℤ) * (n : ℤ)) ≤ THat := by
          simpa [hT_eq, hn_pred] using zpow_le_flRepeatMul hp
            (r := 29) (by norm_num : (2 : ℝ) ^ (29 : ℤ) ≤ (10 : ℝ) ^ 9) (n - 1)
        have hs29 : sHat ≤ (2 : ℝ) ^ ((-29 : ℤ) * (n : ℤ)) := by
          simpa [hs_eq, hn_pred] using flRepeatMul_le_zpow hp (by positivity)
            (r := -29) (by norm_num : ((10 : ℝ) ^ 9)⁻¹ ≤ (2 : ℝ) ^ (-29 : ℤ)) (n - 1)
        have hk_ge : (29 : ℤ) * (n : ℤ) < k + 1 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hT29 hTHat_hi)
        exact lt_of_le_of_lt hs29 (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega))
      · push Not at hp58
        set m := 2 * (n - 1) + 1
        have hmu : (m : ℝ) * unitRoundoff p ≤ 1 / 2 := by
          have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * n)
          exact le_trans (mul_le_mul_of_nonneg_right hm_le (unitRoundoff_pos p).le)
            (le_trans (two_mul_nat_mul_unitRoundoff_le_quarter hn hp58) (by norm_num))
        have hpow_hi : (1 + unitRoundoff p) ^ m ≤ 2 :=
          pow_one_add_le_two_of_mul_le_half (unitRoundoff_pos p).le hmu
        have hpow_lo : 1 / 2 ≤ (1 - unitRoundoff p) ^ m :=
          le_trans (by linarith) (one_sub_mul_le_pow_sub (unitRoundoff_lt_one hp).le m)
        set A : ℝ := ((10 : ℝ) ^ 9) ^ n
        have hA_pos : 0 < A := by positivity
        have hs_le : sHat ≤ 2 * A⁻¹ := by
          have hs_rb :=
            (flRepeatMul_round_bounds (c := ((10 : ℝ) ^ 9)⁻¹) hp (by positivity) (n - 1)).2
          rw [hs_eq]; rw [hn_pred, inv_pow] at hs_rb
          exact hs_rb.trans (mul_le_mul_of_nonneg_right hpow_hi (inv_nonneg.mpr hA_pos.le))
        have hT_ge : 1 / 2 * A ≤ THat := by
          have hT_rb :=
            (flRepeatMul_round_bounds (c := (10 : ℝ) ^ 9) hp (by positivity) (n - 1)).1
          rw [hT_eq]; rw [hn_pred] at hT_rb
          exact (mul_le_mul_of_nonneg_right hpow_lo hA_pos.le).trans hT_rb
        have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
        have hA_lt : A < 4 * (2 : ℝ) ^ k := by linarith [hTHat_hi, h2k1]
        have hlog_le : (p : ℝ) + 3 ≤ Real.logb 2 (A ^ 2) := by
          have hA2 : A ^ 2 = (10 : ℝ) ^ (18 * n) := by simp only [A, ← pow_mul]; congr 1; omega
          rw [hA2, Real.logb_pow, Nat.cast_mul, Nat.cast_ofNat]; linarith
        have hrpow : (2 : ℝ) ^ ((p : ℝ) + 3) ≤ A ^ 2 :=
          (Real.le_logb_iff_rpow_le (by norm_num) (pow_pos hA_pos 2)).mp hlog_le
        have h8p : 8 * (2 : ℝ) ^ (p : ℤ) ≤ A ^ 2 := by
          have heq : (2 : ℝ) ^ ((p : ℝ) + 3) = 8 * (2 : ℝ) ^ (p : ℤ) := by
            rw [show ((p : ℝ) + 3) = (((p : ℤ) + 3 : ℤ) : ℝ) by push_cast; ring,
              Real.rpow_intCast, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num; ring
          linarith
        have hA2_lt : A ^ 2 < 4 * A * (2 : ℝ) ^ k := by
          have := mul_lt_mul_of_pos_left hA_lt hA_pos; linarith [sq A]
        have hsA : sHat * A ≤ 2 := by
          calc sHat * A ≤ (2 * A⁻¹) * A := mul_le_mul_of_nonneg_right hs_le hA_pos.le
            _ = 2 := by rw [mul_assoc, inv_mul_cancel₀ hA_pos.ne', mul_one]
        have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (p : ℤ) := by positivity
        have hmul_lt : (sHat * (2 : ℝ) ^ (p : ℤ)) * A < (2 : ℝ) ^ k * A := by
          calc (sHat * (2 : ℝ) ^ (p : ℤ)) * A = (sHat * A) * (2 : ℝ) ^ (p : ℤ) := by ring
            _ ≤ 2 * (2 : ℝ) ^ (p : ℤ) := mul_le_mul_of_nonneg_right hsA h2p_pos.le
            _ < A * (2 : ℝ) ^ k := by linarith
            _ = (2 : ℝ) ^ k * A := mul_comm _ _
        have hs2p : sHat * (2 : ℝ) ^ (p : ℤ) < (2 : ℝ) ^ k :=
          lt_of_mul_lt_mul_right hmul_lt hA_pos.le
        have hk_split : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - (p : ℤ)) * (2 : ℝ) ^ (p : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
        exact lt_of_mul_lt_mul_right (hk_split ▸ hs2p) h2p_pos.le
    have habsorb : rnBinade p (sHat + THat) = THat := add_comm sHat THat ▸
      rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp hp k hTHat_fl hTHat_lo hTHat_hi
        hsHat_pos.le hsHat_lt
    rw [tauFormula_def, flArithEval_sup, flArithEval_inf, flArithEval_inf, flArithEval_sup,
      flArithEval_posVar, flArithEval_negVar]
    change rnBinade p (rnBinade p (rnBinade p (W (.pos none)) * rnBinade p (sHat + THat)) +
      rnBinade p (rnBinade p (W (.neg none)) * THat)) = 0
    have hWp : W (.pos none) = 1 := by simp [W]
    have hWn : W (.neg none) = -1 := by simp [W]
    rw [hWp, hWn, rnBinade_one hp, rnBinade_neg, rnBinade_one hp, one_mul, habsorb,
      rnBinade_eq_self_of_isBinaryFloat hp hTHat_fl, neg_one_mul,
      rnBinade_eq_self_of_isBinaryFloat hp hTHat_fl.neg, add_neg_cancel, rnBinade_zero]

/-- **Linear bit-precision requirement on $\tau_n$**: achieving strictly positive decimal precision
on `tauFormula n hn` under `rnBinade p` requires `(p : ℝ) > 18 * n * log₂ 10 - 3`. -/
theorem lt_precision_of_tauFormula_pos_decimalPrecision {n : ℕ} (hn : 1 ≤ n) {p : ℕ}
    (hpos : 0 < decimalPrecision
      (flArithEval (rnBinade p) (tauWeightsReal n).litWeight (tauFormula n hn))
      (wmc (tauWeightsReal n) (tauFormula n hn))) :
    18 * (n : ℝ) * Real.logb 2 10 - 3 < (p : ℝ) := by
  by_contra hle; push Not at hle
  exact lt_irrefl 0 ((flArithEval_tauFormula_eq_zero hn hle).2.2 ▸ hpos)

private lemma logb_two_ten_gt : (93 : ℝ) / 28 < Real.logb 2 10 := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 28), mul_comm,
    show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, ← Real.logb_pow,
    Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
  norm_num

/-- **Linear precision barrier for smooth decision-DNNF**: for any precision schedule `p : ℕ → ℕ`
eventually bounded by `59 * m` in the variable count `m`, there exists `N ≥ 2` such that for all
`n ≥ N`, the smooth decision-DNNF formula `tauFormula n` on `n + 1` variables evaluates to `0`
with `0` decimal digits of precision at precision `p (n + 1)`. -/
theorem exists_decisionDNNF_zero_precision_of_linear_le {p : ℕ → ℕ}
    (hp : ∃ N₀ : ℕ, ∀ m ≥ N₀, (p m : ℝ) ≤ 59 * (m : ℝ)) :
    ∃ (N : ℕ) (hN : 2 ≤ N), ∀ (n : ℕ) (hn_ge : N ≤ n),
      let hn : 1 ≤ n := by omega
      IsSmooth (tauFormula n hn) ∧ IsDecisionDNNF (tauFormula n hn) ∧
      (nnfVars (tauFormula n hn)).card = n + 1 ∧
      flArithEval (rnBinade (p (n + 1))) (tauWeightsReal n).litWeight (tauFormula n hn) = 0 ∧
      decimalPrecision
        (flArithEval (rnBinade (p (n + 1))) (tauWeightsReal n).litWeight (tauFormula n hn))
        (wmc (tauWeightsReal n) (tauFormula n hn)) = 0 := by
  obtain ⟨N₀, hN₀⟩ := hp
  refine ⟨max 79 N₀, by omega, fun n hn_ge ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hp_bound : (p (n + 1) : ℝ) ≤ 18 * (n : ℝ) * Real.logb 2 10 - 3 := by
    have hpm := hN₀ (n + 1) (by omega)
    have hlog := logb_two_ten_gt
    have hn79 : (79 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left 79 N₀) hn_ge
    push_cast at hpm; nlinarith
  obtain ⟨hf0, _, hdp0⟩ := flArithEval_tauFormula_eq_zero hn1 hp_bound
  exact ⟨isSmooth_tauFormula n hn1, isDecisionDNNF_tauFormula (by omega),
    card_nnfVars_tauFormula n hn1, hf0, hdp0⟩

/-- **Impossibility of sublinear floating-point precision for smooth decision-DNNF**: if `p(m) / m`
tends to `0` as `m → ∞`, then for all sufficiently large `n ≥ 2`, `tauFormula n` is a smooth
decision-DNNF formula over `n + 1` variables on which `rnBinade (p (n + 1))` achieves `0` decimal
digits of precision. -/
theorem no_sublinear_precision_for_decisionDNNF {p : ℕ → ℕ}
    (hsub : Filter.Tendsto (fun m : ℕ ↦ (p m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0)) :
    ∃ (N : ℕ) (hN : 2 ≤ N), ∀ (n : ℕ) (hn_ge : N ≤ n),
      let hn : 1 ≤ n := by omega
      IsSmooth (tauFormula n hn) ∧ IsDecisionDNNF (tauFormula n hn) ∧
      (nnfVars (tauFormula n hn)).card = n + 1 ∧
      flArithEval (rnBinade (p (n + 1))) (tauWeightsReal n).litWeight (tauFormula n hn) = 0 ∧
      decimalPrecision
        (flArithEval (rnBinade (p (n + 1))) (tauWeightsReal n).litWeight (tauFormula n hn))
        (wmc (tauWeightsReal n) (tauFormula n hn)) = 0 := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hsub.eventually (gt_mem_nhds zero_lt_one))
  refine exists_decisionDNNF_zero_precision_of_linear_le ⟨max 1 N₀, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 N₀) hm)
  linarith [(div_lt_iff₀ hm_pos).mp (hN₀ m (le_trans (le_max_right 1 N₀) hm))]

end Papers.arxiv_2508_06264
