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

public import Papers.arxiv_2508_06264.NonnegativeErrorBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Model Counting Precision Bounds and Table 1 Guarantees (`arXiv:2508.06264v1`)

Formalizes rescaled floating-point and `ERD` weighted model counting evaluators, logarithmic
decimal-precision guarantees (Theorem 1, Equation (6), precision selection, `toSmoothFull`),
Table 1 numerical bounds, and the tightened literal-conjunction bound from Randal E. Bryant,
*Numerical Considerations in Weighted Model Counting* (`arXiv:2508.06264v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2508_06264.flScaleProd`,
  `Papers.arxiv_2508_06264.lemma_approx_product_univ`,
  `Papers.arxiv_2508_06264.flRescaledWMC`,
  `Papers.arxiv_2508_06264.flScaleProdOfTree`,
  `Papers.arxiv_2508_06264.flRescaledWMCOfTree`,
  `Papers.arxiv_2508_06264.erdArithEval`,
  `Papers.arxiv_2508_06264.erdScaleProd`,
  `Papers.arxiv_2508_06264.erdRescaledWMC`.
- `Papers.arxiv_2508_06264.logb_two_le_half_sub_one_iff`,
  `Papers.arxiv_2508_06264.thm_approx_pos_unrescaled`,
  `Papers.arxiv_2508_06264.thm_approx_pos_rescaled_univ`,
  `Papers.arxiv_2508_06264.thm_approx_pos_rescaled_of_tree`,
  `Papers.arxiv_2508_06264.thm_approx_pos_rescaled`,
  `Papers.arxiv_2508_06264.thm_approx_pos_toSmoothFull`,
  `Papers.arxiv_2508_06264.exists_rescaled_wmc_precision_lt_of_nnfVars_lt_univ`,
  `Papers.arxiv_2508_06264.decimalPrecision_erdRescaledWMC_ge`,
  `Papers.arxiv_2508_06264.precision_selection_rescaled_wmc`,
  `Papers.arxiv_2508_06264.mpf128_guarantees_30_digits`,
  `Papers.arxiv_2508_06264.table1_wmc_precision`,
  `Papers.arxiv_2508_06264.table1_wmc_precision_sharp`,
  `Papers.arxiv_2508_06264.wmc_precision_p49_le_ten_pow_seven`,
  `Papers.arxiv_2508_06264.decimalPrecision_conjLiterals_ge`,
  `Papers.arxiv_2508_06264.conjLiterals_mpf128_precision`.

## Source correspondence

From `wmc-arxiv.tex` (`arXiv:2508.06264v1`):
- `\label{sect:error:formula}` (`\label{lemma:approx:product}`, lines 554–571, 740–818, 965–969):
  `lemma_approx_product_univ`, `thm_approx_pos_unrescaled`, `thm_approx_pos_rescaled_univ`,
  `thm_approx_pos_rescaled_of_tree`, `thm_approx_pos_rescaled`, `thm_approx_pos_toSmoothFull`,
  `precision_selection_rescaled_wmc`, `mpf128_guarantees_30_digits`, `table1_wmc_precision`,
  `table1_wmc_precision_sharp`, `wmc_precision_p49_le_ten_pow_seven`,
  `decimalPrecision_conjLiterals_ge`, `conjLiterals_mpf128_precision`.

## Formalization notes

1. Line 772 (`arXiv:2508.06264v1`): rescaling via `\label{eqn:rescale}` multiplies $|X|$ factors
   (`thm_approx_pos_rescaled_univ`, `thm_approx_pos_rescaled` when $\mathcal{V}(\varphi) = X$;
   exceeded when $\mathcal{V}(\varphi) \subsetneq X$ in
   `exists_rescaled_wmc_precision_lt_of_nnfVars_lt_univ`).
2. Table 1 (`\label{tab:precision}`, lines 564–567 of `arXiv:2508.06264v1`): column 5 prints
   2-decimal rounded entries $8.11$, $30.69$, and $69.22$ that lie slightly above the exact
   Theorem 1 lower bounds $p \log_{10} 2 - \log_{10}(10^7) - \log_{10} 7$ at $p \in \{53, 128,
   256\}$ (`table1_wmc_precision_sharp`); conservative lower bounds (`8.10`, `11.42`, `30.68`,
   `69.21`) are proved in `table1_wmc_precision`.
-/

public section

namespace Papers.arxiv_2508_06264

open BooleanCircuit FloatingPoint NumericalAnalysis

private lemma univ_toList_ne_nil {X : Type*} [Fintype X] [Nonempty X] :
    (Finset.univ : Finset X).toList ≠ [] := by
  intro h; obtain ⟨x⟩ := ‹Nonempty X›
  have hx : x ∈ (Finset.univ : Finset X).toList := Finset.mem_toList.mpr (Finset.mem_univ x)
  simp [h] at hx

private lemma four_mul_sq_eps_le_one {n : ℕ} {ε : ℝ} (hn1 : 1 ≤ n) (hε : 0 < ε)
    (hn : (n : ℝ) ≤ 1 / (2 * Real.sqrt ε)) :
    4 * (n : ℝ) ^ 2 * ε ≤ 1 ∧ ε ≤ 1 / 4 := by
  have hm : (n : ℝ) * (2 * Real.sqrt ε) ≤ 1 := (le_div_iff₀ (by positivity)).mp hn
  have hsq := pow_le_pow_left₀ (by positivity) hm 2
  rw [show ((n : ℝ) * (2 * Real.sqrt ε)) ^ 2 = 4 * (n : ℝ) ^ 2 * (Real.sqrt ε) ^ 2 by ring,
    Real.sq_sqrt hε.le, one_pow] at hsq
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  exact ⟨hsq, by nlinarith [sq_nonneg ((n : ℝ) - 1)]⟩

private lemma one_sub_mul_le_pow_sub {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * ε ≤ (1 - ε) ^ m
  | 0 => by simp
  | m + 1 => by
    have hm := mul_le_mul_of_nonneg_right (one_sub_mul_le_pow_sub hε0 hε1 m) (sub_nonneg.mpr hε1)
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg ε)]

/-- Canonical floating-point scaling product `∏_{x ∈ X} s(x)` over a finite variable type `X`. -/
noncomputable def flScaleProd (rnd : ℝ → ℝ) {X : Type*} [Fintype X] (s : X → ℝ) : ℝ :=
  if h : (Finset.univ : Finset X).toList = [] then 1
  else (ProdTree.ofNonemptyList (Finset.univ : Finset X).toList h).flProd rnd s
lemma flScaleProd_def (rnd : ℝ → ℝ) {X : Type*} [Fintype X] (s : X → ℝ) :
    flScaleProd rnd s = if h : (Finset.univ : Finset X).toList = [] then 1
      else (ProdTree.ofNonemptyList (Finset.univ : Finset X).toList h).flProd rnd s := by rfl

/-- Over a nonempty finite type `X`, `flScaleProd rnd s` approximates `∏ x : X, s x` with
`approxError` at most `(3 * Fintype.card X - 2) * ε` when `Fintype.card X ≤ 1 / (2 * √ε)`. -/
theorem lemma_approx_product_univ {X : Type*} [Fintype X] [Nonempty X]
    {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε : 0 < ε)
    (hN : (Fintype.card X : ℝ) ≤ 1 / (2 * Real.sqrt ε))
    {s : X → ℝ} (hs : ∀ x, 0 ≤ s x) :
    approxError (flScaleProd rnd s) (∏ x : X, s x) ≤ (3 * (Fintype.card X : ℝ) - 2) * ε := by
  have hne : (Finset.univ : Finset X).toList ≠ [] := univ_toList_ne_nil
  set t := ProdTree.ofNonemptyList (Finset.univ : Finset X).toList hne
  have hlen : t.leaves.length = Fintype.card X := by
    rw [ProdTree.leaves_ofNonemptyList, Finset.length_toList, Finset.card_univ]
  have hexact : t.exactProd s = ∏ x : X, s x := by
    rw [ProdTree.exactProd_eq_list_prod, ProdTree.leaves_ofNonemptyList, Finset.prod_map_toList]
  rw [flScaleProd_def, dite_eq_right hne, ← hexact, ← hlen, ProdTree.flProd_def]
  exact lemma_approx_product t hrnd hε (hlen.symm ▸ hN) hs
    (fun x ↦ (isValidRounding_iff ε rnd).mp hrnd (s x))

/-- Rescaled floating-point weighted model count `rnd (flArithEval rnd w.rescaled.litWeight φ *
flScaleProd rnd w.varSum)`. -/
noncomputable def flRescaledWMC (rnd : ℝ → ℝ) {X : Type*} [Fintype X]
    (w : WeightAssignment X ℝ) (φ : NNFFormula X) : ℝ :=
  rnd (flArithEval rnd w.rescaled.litWeight φ * flScaleProd rnd w.varSum)
lemma flRescaledWMC_def (rnd : ℝ → ℝ) {X : Type*} [Fintype X]
    (w : WeightAssignment X ℝ) (φ : NNFFormula X) :
    flRescaledWMC rnd w φ =
      rnd (flArithEval rnd w.rescaled.litWeight φ * flScaleProd rnd w.varSum) := by rfl

/-- Bottom-up `ERD` arithmetic evaluation of an NNF formula `φ`. -/
noncomputable def erdArithEval {X : Type*} (W : Literal X → ℝ) : NNFFormula X → ERD
  | .const false => ERD.zero | .const true => ERD.one
  | .posVar x => ERD.ofReal (W (.pos x)) | .negVar x => ERD.ofReal (W (.neg x))
  | .inf φ₁ φ₂ => ERD.mul (erdArithEval W φ₁) (erdArithEval W φ₂)
  | .sup φ₁ φ₂ => ERD.add (erdArithEval W φ₁) (erdArithEval W φ₂)
/-- `erdArithEval W φ` decodes to IEEE-754 double evaluation `flArithEval (rnBinade 53) W φ`. -/
@[simp, grind =] theorem toReal_erdArithEval {X : Type*} (W : Literal X → ℝ) (φ : NNFFormula X) :
    (erdArithEval W φ).toReal = flArithEval (rnBinade 53) W φ := by
  induction φ with
  | const b => cases b <;> simp [erdArithEval]
  | posVar _ | negVar _ => simp [erdArithEval]
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [erdArithEval, ih₁, ih₂]

/-- Canonical `ERD` scaling product over `X`. -/
noncomputable def erdScaleProd {X : Type*} [Fintype X] (s : X → ℝ) : ERD :=
  if h : (Finset.univ : Finset X).toList = [] then ERD.one
  else (ProdTree.ofNonemptyList (Finset.univ : Finset X).toList h).erdProd s
@[simp, grind =] theorem toReal_erdScaleProd {X : Type*} [Fintype X] (s : X → ℝ) :
    (erdScaleProd s).toReal = flScaleProd (rnBinade 53) s := by
  rw [erdScaleProd, flScaleProd_def]; split_ifs with h <;> simp

/-- Rescaled `ERD` weighted model count evaluator. -/
noncomputable def erdRescaledWMC {X : Type*} [Fintype X]
    (w : WeightAssignment X ℝ) (φ : NNFFormula X) : ERD :=
  ERD.mul (erdArithEval w.rescaled.litWeight φ) (erdScaleProd w.varSum)
/-- `erdRescaledWMC w φ` decodes identically to `flRescaledWMC (rnBinade 53) w φ`. -/
@[simp, grind =] theorem toReal_erdRescaledWMC {X : Type*} [Fintype X]
    (w : WeightAssignment X ℝ) (φ : NNFFormula X) :
    (erdRescaledWMC w φ).toReal = flRescaledWMC (rnBinade 53) w φ := by
  simp [erdRescaledWMC, flRescaledWMC_def]

/-! ### Logarithmic WMC digit-precision theorems, precision selection, and Table 1 bounds -/

/-- Equivalence between `log₂ n ≤ p / 2 - 1` and `n ≤ 1 / (2 * √(unitRoundoff p))` for `1 ≤ n`. -/
theorem logb_two_le_half_sub_one_iff {n p : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (p : ℝ) / 2 - 1 ↔ (n : ℝ) ≤ 1 / (2 * Real.sqrt (unitRoundoff p)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrhs : (2 : ℝ) ^ ((p : ℝ) / 2 - 1) = 1 / (2 * Real.sqrt (unitRoundoff p)) := by
    have hsqrt : Real.sqrt (unitRoundoff p) = (2 : ℝ) ^ (-(p : ℝ) / 2) := by
      rw [unitRoundoff_def, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast,
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hmul : (2 : ℝ) * (2 : ℝ) ^ (-(p : ℝ) / 2) = (2 : ℝ) ^ (1 - (p : ℝ) / 2) := by
      have hadd := Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (-(p : ℝ) / 2)
      rw [Real.rpow_one] at hadd; rw [← hadd]; congr 1; ring
    rw [hsqrt, one_div, hmul, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  rw [Real.logb_le_iff_le_rpow (by norm_num) hn_pos, hrhs]

private lemma neg_logb_ten_const_mul_unitRoundoff {c n : ℝ} (hc : 0 < c) (hn : 0 < n) (p : ℕ) :
    -Real.logb 10 (c * n * unitRoundoff p) =
      (p : ℝ) * Real.logb 10 2 - Real.logb 10 n - Real.logb 10 c := by
  have hu : 0 < unitRoundoff p := unitRoundoff_pos p
  rw [Real.logb_mul (mul_pos hc hn).ne' hu.ne', Real.logb_mul hc.ne' hn.ne',
    unitRoundoff_def, zpow_neg, zpow_natCast, Real.logb_inv, Real.logb_pow]; ring

/-- Unrescaled nonnegative Decision-DNNF WMC precision guarantee (`c = log₁₀ 4`): under unit
variable sums or full-dependency smoothness, `rnBinade p` achieves decimal digit precision at least
`p * log₁₀ 2 - log₁₀ n - log₁₀ 4` when `log₂ n ≤ p / 2 - 1` (`n = (nnfVars φ).card`). -/
theorem thm_approx_pos_unrescaled {X : Type*} [Fintype X] [DecidableEq X] {φ : NNFFormula X}
    (hφ : IsDecisionDNNF φ) {p : ℕ} (hn : Real.logb 2 ((nnfVars φ).card : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ)
    (hred : (∀ x, w.varSum x = 1) ∨ (IsSmooth φ ∧ nnfVars φ = Finset.univ)) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 ((nnfVars φ).card : ℝ) -
      Real.logb 10 4 : ℝ) : EReal) ≤
        decimalPrecision (flArithEval (rnBinade p) w.litWeight φ) (wmc w φ) := by
  have hn1 : 1 ≤ (nnfVars φ).card := hφ.one_le_card_nnfVars
  have hn_pos : (0 : ℝ) < ((nnfVars φ).card : ℝ) := by exact_mod_cast hn1
  have hwmc : wmc w φ = arithEval w.litWeight φ := by
    rcases hred with hsum | ⟨hsmooth, hvars⟩
    · exact wmc_eq_arithEval_of_varSum_eq_one w hφ.isDecomposable hφ.isDeterministic hsum
    · exact wmc_eq_arithEval_of_smooth w hφ.isDecomposable hφ.isDeterministic hsmooth hvars
  have herr : approxError (flArithEval (rnBinade p) w.litWeight φ) (wmc w φ) ≤
      4 * ((nnfVars φ).card : ℝ) * unitRoundoff p := by
    rw [hwmc]; exact le_trans (lemma_approx_pos_flArithEval hφ (isValidRounding_rnBinade p)
      (unitRoundoff_pos p) ((logb_two_le_half_sub_one_iff hn1).mp hn) hw)
      (mul_le_mul_of_nonneg_right (by linarith) (unitRoundoff_pos p).le)
  rw [← neg_logb_ten_const_mul_unitRoundoff (by norm_num : (0 : ℝ) < 4) hn_pos p]
  exact le_decimalPrecision_of_approxError_le
    (mul_pos (mul_pos (by norm_num) hn_pos) (unitRoundoff_pos p)) herr

private lemma approxError_le_seven_mul_of_roundDepth {N : ℕ} {ε vHat v : ℝ} (hN1 : 1 ≤ N)
    (hε : 0 < ε) (h4N2 : 4 * (N : ℝ) ^ 2 * ε ≤ 1) (hd : HasRoundDepth ε (5 * N - 2) vHat v) :
    approxError vHat v ≤ 7 * (N : ℝ) * ε := by
  have hNR1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hε4 : ε ≤ 1 / 4 := by nlinarith [sq_nonneg ((N : ℝ) - 1)]
  by_cases hN3 : 3 ≤ N
  · have hm_cast : ((5 * N - 2 : ℕ) : ℝ) = 5 * (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 5 * N), Nat.cast_mul]; norm_num
    have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hm_lt1 : ((5 * N - 2 : ℕ) : ℝ) * ε < 1 := by
      rw [hm_cast]; nlinarith [sq_nonneg ((N : ℝ) - 3)]
    refine le_trans (hd.approxError_le_div hε.le hm_lt1) ?_
    rw [hm_cast, div_le_iff₀ (sub_pos.mpr (by rwa [hm_cast] at hm_lt1))]
    set k : ℝ := (N : ℝ) - 3; have hk : 0 ≤ k := by dsimp [k]; linarith
    have hpoly : 7 * (N : ℝ) * (5 * (N : ℝ) - 2) ≤ 4 * (N : ℝ) ^ 2 * (2 * (N : ℝ) + 2) := by
      nlinarith [sq_nonneg k,
        show 4 * (N : ℝ) ^ 2 * (2 * (N : ℝ) + 2) - 7 * (N : ℝ) * (5 * (N : ℝ) - 2) =
          (N : ℝ) * (8 * k ^ 2 + 21 * k + 5) by dsimp [k]; ring]
    have hmul : 7 * (N : ℝ) * (5 * (N : ℝ) - 2) * ε ≤ 2 * (N : ℝ) + 2 := by
      calc 7 * (N : ℝ) * (5 * (N : ℝ) - 2) * ε
          ≤ 4 * (N : ℝ) ^ 2 * (2 * (N : ℝ) + 2) * ε := mul_le_mul_of_nonneg_right hpoly hε.le
        _ = (2 * (N : ℝ) + 2) * (4 * (N : ℝ) ^ 2 * ε) := by ring
        _ ≤ (2 * (N : ℝ) + 2) * 1 := mul_le_mul_of_nonneg_left h4N2 (by linarith)
        _ = 2 * (N : ℝ) + 2 := mul_one _
    nlinarith
  · have hN_cases : N = 1 ∨ N = 2 := by omega
    obtain ⟨hd0, hdz, hdlo, hdhi⟩ := (hasRoundDepth_iff _ _ _ _).mp hd
    rw [approxError_le_iff_of_nonneg hd0 (by positivity) hdz]
    have hm_le : ((5 * N - 2 : ℕ) : ℝ) ≤ 7 * (N : ℝ) := by
      rcases hN_cases with rfl | rfl <;> norm_num
    refine ⟨le_trans (mul_le_mul_of_nonneg_right
        (le_trans (by nlinarith) (one_sub_mul_le_pow_sub hε.le (by linarith) _)) hd0) hdlo, ?_⟩
    rcases hN_cases with rfl | rfl
    · norm_num at hdhi ⊢
      exact le_trans hdhi (mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg ε, mul_nonneg hε.le (sq_nonneg ε)]) hd0)
    · norm_num at h4N2 hdhi ⊢; have hε16 : ε ≤ 1 / 16 := by linarith
      set P : ℝ → ℝ := fun x ↦ 8 + 28 * x + 56 * x ^ 2 + 70 * x ^ 3 +
        56 * x ^ 4 + 28 * x ^ 5 + 8 * x ^ 6 + x ^ 7
      have hP_le : P ε ≤ P (1 / 16) := by dsimp [P]; gcongr
      have hP16 : P (1 / 16) ≤ 14 := by dsimp [P]; norm_num
      have hc : (1 + ε) ^ 8 ≤ 1 + 14 * ε := by
        rw [show (1 + ε) ^ 8 = 1 + ε * P ε by dsimp [P]; ring]; nlinarith
      exact le_trans hdhi (mul_le_mul_of_nonneg_right hc hd0)

/-- Ambient rescaled nonnegative Decision-DNNF WMC precision guarantee (`c = log₁₀ 7`): for any
nonempty finite variable set `X` with `N = Fintype.card X` and `log₂ N ≤ p / 2 - 1`, rescaled
floating-point evaluation `flRescaledWMC (rnBinade p) w φ` achieves decimal digit precision at
least `p * log₁₀ 2 - log₁₀ N - log₁₀ 7` for all nonnegative weight assignments `w`. -/
theorem thm_approx_pos_rescaled_univ {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {φ : NNFFormula X} (hφ : IsDecisionDNNF φ) {p : ℕ}
    (hN : Real.logb 2 (Fintype.card X : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
      Real.logb 10 7 : ℝ) : EReal) ≤
        decimalPrecision (flRescaledWMC (rnBinade p) w φ) (wmc w φ) := by
  set N := Fintype.card X; have hN1 : 1 ≤ N := Fintype.card_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  obtain ⟨h4N2, hε4⟩ :=
    four_mul_sq_eps_le_one hN1 (unitRoundoff_pos p) ((logb_two_le_half_sub_one_iff hN1).mp hN)
  have hne : (Finset.univ : Finset X).toList ≠ [] := univ_toList_ne_nil
  set t := ProdTree.ofNonemptyList (Finset.univ : Finset X).toList hne
  have hpos_nn : ∀ x : X, 0 ≤ w.posWeight x := fun x ↦ by simpa using hw (.pos x)
  have hneg_nn : ∀ x : X, 0 ≤ w.negWeight x := fun x ↦ by simpa using hw (.neg x)
  have hvar_nn : ∀ x : X, 0 ≤ w.varSum x := fun x ↦ by
    rw [WeightAssignment.varSum_def]; exact add_nonneg (hpos_nn x) (hneg_nn x)
  by_cases hsum : ∀ x : X, w.varSum x ≠ 0
  · have hwmc := wmc_eq_arithEval_rescaled_mul_prod w hφ.isDecomposable hφ.isDeterministic hsum
    have hw_resc : ∀ ℓ, 0 ≤ w.rescaled.litWeight ℓ := fun ℓ ↦ by
      cases ℓ with
      | pos x => simpa using div_nonneg (hpos_nn x) (hvar_nn x)
      | neg x => simpa using div_nonneg (hneg_nn x) (hvar_nn x)
    have hrnd := isValidRounding_rnBinade p; have hu1 : unitRoundoff p < 1 := by linarith
    have hd_φ := hasRoundDepth_flArithEvalFrom hφ hrnd hu1 hw_resc
      (fun ℓ ↦ approxError_rnBinade_le_unitRoundoff p _)
    have hd_s := hasRoundDepth_flProdFrom t hrnd hu1 hvar_nn
      (fun x ↦ approxError_rnBinade_le_unitRoundoff p _)
    have hlen : t.leaves.length = N := by
      rw [ProdTree.leaves_ofNonemptyList, Finset.length_toList, Finset.card_univ]
    have hexact : t.exactProd w.varSum = ∏ x : X, w.varSum x := by
      rw [ProdTree.exactProd_eq_list_prod, ProdTree.leaves_ofNonemptyList, Finset.prod_map_toList]
    have := Finset.card_le_univ (nnfVars φ); have := hφ.one_le_card_nnfVars
    have hd_tot : HasRoundDepth (unitRoundoff p) (5 * N - 2)
        (flRescaledWMC (rnBinade p) w φ) (wmc w φ) := by
      rw [flRescaledWMC_def, flArithEval_def, flScaleProd_def, dite_eq_right hne,
        ProdTree.flProd_def, hwmc, ← hexact]
      exact (hd_φ.rnd_mul hrnd hu1 hd_s).mono (unitRoundoff_pos p).le hu1.le (by omega)
    have herr := approxError_le_seven_mul_of_roundDepth hN1 (unitRoundoff_pos p) h4N2 hd_tot
    rw [← neg_logb_ten_const_mul_unitRoundoff (by norm_num : (0 : ℝ) < 7) hN_pos p]
    exact le_decimalPrecision_of_approxError_le
      (mul_pos (mul_pos (by norm_num) hN_pos) (unitRoundoff_pos p)) herr
  · push Not at hsum; obtain ⟨x₀, hx₀⟩ := hsum
    have hx₀' := hx₀; rw [WeightAssignment.varSum_def] at hx₀'
    have hpos0 : w.posWeight x₀ = 0 := by linarith [hpos_nn x₀, hneg_nn x₀]
    have hneg0 : w.negWeight x₀ = 0 := by linarith [hpos_nn x₀, hneg_nn x₀]
    have hwmc0 : wmc w φ = 0 := by
      rw [wmc_def]; refine Finset.sum_eq_zero fun α _ ↦ ?_; rw [WeightAssignment.assignWeight_def]
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by
        cases α x₀ <;> simp [WeightAssignment.assignLitWeight_def, hpos0, hneg0])
    have hfl0 : flRescaledWMC (rnBinade p) w φ = 0 := by
      have hx_mem : x₀ ∈ t.leaves := by
        rw [ProdTree.leaves_ofNonemptyList, Finset.mem_toList]; exact Finset.mem_univ x₀
      have hscale0 : flScaleProd (rnBinade p) w.varSum = 0 := by
        rw [flScaleProd_def, dite_eq_right hne, ProdTree.flProd_def]
        exact t.flProdFrom_eq_zero_of_mem (rnBinade_zero p) hx_mem (by simp [hx₀])
      rw [flRescaledWMC_def, hscale0, mul_zero, rnBinade_zero]
    rw [hwmc0, hfl0, decimalPrecision_self]; exact le_top

/-- Floating-point scaling product `∏_{x ∈ X} s(x)` evaluated along an arbitrary binary
association tree `t`. -/
def flScaleProdOfTree (rnd : ℝ → ℝ) {X : Type*} (t : ProdTree X) (s : X → ℝ) : ℝ :=
  t.flProd rnd s

/-- Definitional expansion of `flScaleProdOfTree`. -/
lemma flScaleProdOfTree_def (rnd : ℝ → ℝ) {X : Type*} (t : ProdTree X) (s : X → ℝ) :
    flScaleProdOfTree rnd t s = t.flProd rnd s := by rfl

/-- Rescaled floating-point weighted model count evaluated using an arbitrary binary association
tree `t` for the scaling product `∏_{x ∈ X} s(x)`. -/
noncomputable def flRescaledWMCOfTree (rnd : ℝ → ℝ) {X : Type*} (t : ProdTree X)
    (w : WeightAssignment X ℝ) (φ : NNFFormula X) : ℝ :=
  rnd (flArithEval rnd w.rescaled.litWeight φ * flScaleProdOfTree rnd t w.varSum)

/-- Definitional expansion of `flRescaledWMCOfTree`. -/
lemma flRescaledWMCOfTree_def (rnd : ℝ → ℝ) {X : Type*} (t : ProdTree X)
    (w : WeightAssignment X ℝ) (φ : NNFFormula X) :
    flRescaledWMCOfTree rnd t w φ =
      rnd (flArithEval rnd w.rescaled.litWeight φ * flScaleProdOfTree rnd t w.varSum) := by rfl

private lemma decimalPrecision_rescaled_of_depth {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {φ ψ : NNFFormula X} {w : WeightAssignment X ℝ} (hwmc_eq : wmc w ψ = wmc w φ)
    (hdec : IsDecomposable ψ) (hdet : IsDeterministic ψ) (t : ProdTree X)
    (ht : t.leaves.Perm (Finset.univ : Finset X).toList) {p : ℕ}
    (hN : Real.logb 2 (Fintype.card X : ℝ) ≤ (p : ℝ) / 2 - 1)
    (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ)
    {dψ d_tot : ℕ} (hd_le : dψ + (2 * Fintype.card X - 1) + 1 ≤ d_tot)
    (hd_ψ : (∀ ℓ, 0 ≤ w.rescaled.litWeight ℓ) →
      HasRoundDepth (unitRoundoff p) dψ
        (flArithEval (rnBinade p) w.rescaled.litWeight ψ)
        (arithEval w.rescaled.litWeight ψ))
    (hbound : 4 * (Fintype.card X : ℝ) ^ 2 * unitRoundoff p ≤ 1 →
      ∀ vHat v, HasRoundDepth (unitRoundoff p) d_tot vHat v →
        approxError vHat v ≤ 7 * (Fintype.card X : ℝ) * unitRoundoff p) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
      Real.logb 10 7 : ℝ) : EReal) ≤
        decimalPrecision
          (rnBinade p
            (flArithEval (rnBinade p) w.rescaled.litWeight ψ * t.flProd (rnBinade p) w.varSum))
          (wmc w φ) := by
  set N := Fintype.card X; have hN1 : 1 ≤ N := Fintype.card_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  obtain ⟨h4N2, hε4⟩ :=
    four_mul_sq_eps_le_one hN1 (unitRoundoff_pos p) ((logb_two_le_half_sub_one_iff hN1).mp hN)
  have hpos_nn : ∀ x : X, 0 ≤ w.posWeight x := fun x ↦ by simpa using hw (.pos x)
  have hneg_nn : ∀ x : X, 0 ≤ w.negWeight x := fun x ↦ by simpa using hw (.neg x)
  have hvar_nn : ∀ x : X, 0 ≤ w.varSum x := fun x ↦ by
    rw [WeightAssignment.varSum_def]; exact add_nonneg (hpos_nn x) (hneg_nn x)
  by_cases hsum : ∀ x : X, w.varSum x ≠ 0
  · have hwmc : wmc w φ = arithEval w.rescaled.litWeight ψ * ∏ x : X, w.varSum x :=
      hwmc_eq.symm.trans (wmc_eq_arithEval_rescaled_mul_prod w hdec hdet hsum)
    have hw_resc : ∀ ℓ, 0 ≤ w.rescaled.litWeight ℓ := fun ℓ ↦ by
      cases ℓ with
      | pos x => simpa using div_nonneg (hpos_nn x) (hvar_nn x)
      | neg x => simpa using div_nonneg (hneg_nn x) (hvar_nn x)
    have hrnd := isValidRounding_rnBinade p; have hu1 : unitRoundoff p < 1 := by linarith
    have hd_s := hasRoundDepth_flProdFrom t hrnd hu1 hvar_nn
      (fun x ↦ approxError_rnBinade_le_unitRoundoff p _)
    have hlen : t.leaves.length = N := by
      rw [ht.length_eq, Finset.length_toList, Finset.card_univ]
    have hexact : t.exactProd w.varSum = ∏ x : X, w.varSum x :=
      (t.exactProd_eq_of_perm w.varSum ht).trans (Finset.prod_map_toList Finset.univ w.varSum)
    have hd_tot : HasRoundDepth (unitRoundoff p) d_tot
        (rnBinade p
          (flArithEval (rnBinade p) w.rescaled.litWeight ψ * t.flProd (rnBinade p) w.varSum))
        (wmc w φ) := by
      rw [ProdTree.flProd_def, hwmc, ← hexact]
      exact ((hd_ψ hw_resc).rnd_mul hrnd hu1 hd_s).mono (unitRoundoff_pos p).le hu1.le
        (by rw [hlen]; exact hd_le)
    have herr := hbound h4N2 _ _ hd_tot
    rw [← neg_logb_ten_const_mul_unitRoundoff (by norm_num : (0 : ℝ) < 7) hN_pos p]
    exact le_decimalPrecision_of_approxError_le
      (mul_pos (mul_pos (by norm_num) hN_pos) (unitRoundoff_pos p)) herr
  · push Not at hsum; obtain ⟨x₀, hx₀⟩ := hsum
    have hx₀' := hx₀; rw [WeightAssignment.varSum_def] at hx₀'
    have hpos0 : w.posWeight x₀ = 0 := by linarith [hpos_nn x₀, hneg_nn x₀]
    have hneg0 : w.negWeight x₀ = 0 := by linarith [hpos_nn x₀, hneg_nn x₀]
    have hwmc0 : wmc w φ = 0 := by
      rw [wmc_def]; refine Finset.sum_eq_zero fun α _ ↦ ?_; rw [WeightAssignment.assignWeight_def]
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by
        cases α x₀ <;> simp [WeightAssignment.assignLitWeight_def, hpos0, hneg0])
    have hfl0 : rnBinade p
        (flArithEval (rnBinade p) w.rescaled.litWeight ψ * t.flProd (rnBinade p) w.varSum) = 0 := by
      have hx_mem : x₀ ∈ t.leaves := ht.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x₀))
      have hscale0 : t.flProd (rnBinade p) w.varSum = 0 := by
        rw [ProdTree.flProd_def]
        exact t.flProdFrom_eq_zero_of_mem (rnBinade_zero p) hx_mem (by simp [hx₀])
      rw [hscale0, mul_zero, rnBinade_zero]
    rw [hwmc0, hfl0, decimalPrecision_self]; exact le_top

/-- Arbitrary-association-tree rescaled nonnegative Decision-DNNF WMC precision guarantee
(`c = log₁₀ 7`): for any nonempty finite variable set `X` with `N = Fintype.card X` and
`log₂ N ≤ p / 2 - 1`, rescaled floating-point evaluation using any binary product tree `t`
whose leaves permute `(Finset.univ : Finset X).toList` achieves decimal digit precision at least
`p * log₁₀ 2 - log₁₀ N - log₁₀ 7` for all nonnegative weight assignments `w`. -/
theorem thm_approx_pos_rescaled_of_tree {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {φ : NNFFormula X} (hφ : IsDecisionDNNF φ) (t : ProdTree X)
    (ht : t.leaves.Perm (Finset.univ : Finset X).toList) {p : ℕ}
    (hN : Real.logb 2 (Fintype.card X : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
      Real.logb 10 7 : ℝ) : EReal) ≤
        decimalPrecision
          (rnBinade p
            (flArithEval (rnBinade p) w.rescaled.litWeight φ * t.flProd (rnBinade p) w.varSum))
          (wmc w φ) := by
  have hN1 : 1 ≤ Fintype.card X := Fintype.card_pos
  refine decimalPrecision_rescaled_of_depth (dψ := 3 * Fintype.card X - 2)
    (d_tot := 5 * Fintype.card X - 2) rfl hφ.isDecomposable hφ.isDeterministic t ht hN hw
    (by omega) (fun hw_resc ↦ ?_)
    (fun h4N2 _ _ hd ↦ approxError_le_seven_mul_of_roundDepth hN1 (unitRoundoff_pos p) h4N2 hd)
  have := Finset.card_le_univ (nnfVars φ); have := hφ.one_le_card_nnfVars
  have hu1 : unitRoundoff p < 1 :=
    (four_mul_sq_eps_le_one hN1 (unitRoundoff_pos p)
      ((logb_two_le_half_sub_one_iff hN1).mp hN)).2.trans_lt (by norm_num)
  rw [flArithEval_def]
  exact (hasRoundDepth_flArithEvalFrom hφ (isValidRounding_rnBinade p) hu1 hw_resc
    (fun ℓ ↦ approxError_rnBinade_le_unitRoundoff p _)).mono (unitRoundoff_pos p).le hu1.le
    (by omega)

/-- Full-dependency rescaled nonnegative Decision-DNNF WMC precision guarantee (`c = log₁₀ 7`)
when `nnfVars φ = Finset.univ`. -/
theorem thm_approx_pos_rescaled {X : Type*} [Fintype X] [DecidableEq X] {φ : NNFFormula X}
    (hφ : IsDecisionDNNF φ) (hvars : nnfVars φ = Finset.univ) {p : ℕ}
    (hn : Real.logb 2 ((nnfVars φ).card : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 ((nnfVars φ).card : ℝ) -
      Real.logb 10 7 : ℝ) : EReal) ≤
        decimalPrecision (flRescaledWMC (rnBinade p) w φ) (wmc w φ) := by
  have hcard : (nnfVars φ).card = Fintype.card X := by rw [hvars, Finset.card_univ]
  have : Nonempty X := Fintype.card_pos_iff.mp (hcard ▸ hφ.one_le_card_nnfVars)
  rw [hcard] at hn ⊢; exact thm_approx_pos_rescaled_univ hφ hn hw

private lemma approxError_le_four_mul_of_toSmoothDepth {N : ℕ} {ε vHat v : ℝ} (hN1 : 1 ≤ N)
    (hε : 0 < ε) (hN : (N : ℝ) ≤ 1 / (2 * Real.sqrt ε))
    (hd : HasRoundDepth ε (if N ≤ 1 then 1 else 3 * N - 1) vHat v) :
    approxError vHat v ≤ (4 * (N : ℝ) - 2) * ε := by
  obtain ⟨h4N2, _⟩ := four_mul_sq_eps_le_one hN1 hε hN
  by_cases hN4 : 4 ≤ N
  · have hN_not_le : ¬ N ≤ 1 := by omega
    rw [ite_eq_right hN_not_le] at hd
    have hm_cast : ((3 * N - 1 : ℕ) : ℝ) = 3 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * N), Nat.cast_mul]; norm_num
    have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have hm_lt1 : ((3 * N - 1 : ℕ) : ℝ) * ε < 1 := by
      rw [hm_cast]; nlinarith [sq_nonneg ((N : ℝ) - 4)]
    refine le_trans (hd.approxError_le_div hε.le hm_lt1) ?_
    rw [hm_cast, div_le_iff₀ (sub_pos.mpr (by rwa [hm_cast] at hm_lt1))]
    set k : ℝ := (N : ℝ) - 4; have hk : 0 ≤ k := by dsimp [k]; linarith
    have hpoly : (4 * (N : ℝ) - 2) * (3 * (N : ℝ) - 1) ≤ 4 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) := by
      nlinarith [pow_nonneg hk 3, sq_nonneg k,
        show 4 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) - (4 * (N : ℝ) - 2) * (3 * (N : ℝ) - 1) =
          4 * k ^ 3 + 32 * k ^ 2 + 74 * k + 38 by dsimp [k]; ring]
    have hmul : (4 * (N : ℝ) - 2) * (3 * (N : ℝ) - 1) * ε ≤ (N : ℝ) - 1 := by
      calc (4 * (N : ℝ) - 2) * (3 * (N : ℝ) - 1) * ε
          ≤ 4 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) * ε := mul_le_mul_of_nonneg_right hpoly hε.le
        _ = ((N : ℝ) - 1) * (4 * (N : ℝ) ^ 2 * ε) := by ring
        _ ≤ ((N : ℝ) - 1) * 1 := mul_le_mul_of_nonneg_left h4N2 (by linarith)
        _ = (N : ℝ) - 1 := mul_one _
    nlinarith
  · have hN_cases : N = 1 ∨ N = 2 ∨ N = 3 := by omega
    obtain ⟨hd0, hdz, hdlo, hdhi⟩ := (hasRoundDepth_iff _ _ _ _).mp hd
    have hNR1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [approxError_le_iff_of_nonneg hd0 (mul_nonneg (by linarith) hε.le) hdz]
    rcases hN_cases with rfl | rfl | rfl
    · norm_num at hdlo hdhi ⊢
      exact ⟨by nlinarith [hd0, hdlo], by nlinarith [hd0, hdhi]⟩
    · norm_num at h4N2 hdlo hdhi ⊢; have hε16 : ε ≤ 1 / 16 := by linarith
      have hlo : 1 - 6 * ε ≤ (1 - ε) ^ 5 :=
        le_trans (by norm_num; linarith) (one_sub_mul_le_pow_sub hε.le (by linarith) 5)
      set P : ℝ → ℝ := fun x ↦ 5 + 10 * x + 10 * x ^ 2 + 5 * x ^ 3 + x ^ 4
      have hP_le : P ε ≤ P (1 / 16) := by dsimp [P]; gcongr
      have hP16 : P (1 / 16) ≤ 6 := by dsimp [P]; norm_num
      have hhi : (1 + ε) ^ 5 ≤ 1 + 6 * ε := by
        rw [show (1 + ε) ^ 5 = 1 + ε * P ε by dsimp [P]; ring]; nlinarith
      exact ⟨le_trans (mul_le_mul_of_nonneg_right hlo hd0) hdlo,
        le_trans hdhi (mul_le_mul_of_nonneg_right hhi hd0)⟩
    · norm_num at h4N2 hdlo hdhi ⊢; have hε36 : ε ≤ 1 / 36 := by linarith
      have hlo : 1 - 10 * ε ≤ (1 - ε) ^ 8 :=
        le_trans (by norm_num; linarith) (one_sub_mul_le_pow_sub hε.le (by linarith) 8)
      set P : ℝ → ℝ := fun x ↦ 8 + 28 * x + 56 * x ^ 2 + 70 * x ^ 3 +
        56 * x ^ 4 + 28 * x ^ 5 + 8 * x ^ 6 + x ^ 7
      have hP_le : P ε ≤ P (1 / 36) := by dsimp [P]; gcongr
      have hP36 : P (1 / 36) ≤ 10 := by dsimp [P]; norm_num
      have hhi : (1 + ε) ^ 8 ≤ 1 + 10 * ε := by
        rw [show (1 + ε) ^ 8 = 1 + ε * P ε by dsimp [P]; ring]; nlinarith
      exact ⟨le_trans (mul_le_mul_of_nonneg_right hlo hd0) hdlo,
        le_trans hdhi (mul_le_mul_of_nonneg_right hhi hd0)⟩

private lemma approxError_le_seven_mul_of_toSmoothDepth {N : ℕ} {ε vHat v : ℝ} (hN1 : 1 ≤ N)
    (hε : 0 < ε) (h4N2 : 4 * (N : ℝ) ^ 2 * ε ≤ 1)
    (hd : HasRoundDepth ε (if N ≤ 1 then 3 else 5 * N - 1) vHat v) :
    approxError vHat v ≤ 7 * (N : ℝ) * ε := by
  by_cases hN4 : 4 ≤ N
  · have hN_not_le : ¬ N ≤ 1 := by omega
    rw [ite_eq_right hN_not_le] at hd
    have hm_cast : ((5 * N - 1 : ℕ) : ℝ) = 5 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 5 * N), Nat.cast_mul]; norm_num
    have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have hm_lt1 : ((5 * N - 1 : ℕ) : ℝ) * ε < 1 := by
      rw [hm_cast]; nlinarith [sq_nonneg ((N : ℝ) - 4)]
    refine le_trans (hd.approxError_le_div hε.le hm_lt1) ?_
    rw [hm_cast, div_le_iff₀ (sub_pos.mpr (by rwa [hm_cast] at hm_lt1))]
    set k : ℝ := (N : ℝ) - 4; have hk : 0 ≤ k := by dsimp [k]; linarith
    have hpoly : 7 * (N : ℝ) * (5 * (N : ℝ) - 1) ≤ 4 * (N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) := by
      nlinarith [pow_nonneg hk 3, sq_nonneg k,
        show 4 * (N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) - 7 * (N : ℝ) * (5 * (N : ℝ) - 1) =
          8 * k ^ 3 + 65 * k ^ 2 + 143 * k + 44 by dsimp [k]; ring]
    have hmul : 7 * (N : ℝ) * (5 * (N : ℝ) - 1) * ε ≤ 2 * (N : ℝ) + 1 := by
      calc 7 * (N : ℝ) * (5 * (N : ℝ) - 1) * ε
          ≤ 4 * (N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right hpoly hε.le
        _ = (2 * (N : ℝ) + 1) * (4 * (N : ℝ) ^ 2 * ε) := by ring
        _ ≤ (2 * (N : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left h4N2 (by linarith)
        _ = 2 * (N : ℝ) + 1 := mul_one _
    nlinarith
  · have hN_cases : N = 1 ∨ N = 2 ∨ N = 3 := by omega
    obtain ⟨hd0, hdz, hdlo, hdhi⟩ := (hasRoundDepth_iff _ _ _ _).mp hd
    rw [approxError_le_iff_of_nonneg hd0 (by positivity) hdz]
    rcases hN_cases with rfl | rfl | rfl
    · norm_num at h4N2 hdlo hdhi ⊢
      have hlo : 1 - 7 * ε ≤ (1 - ε) ^ 3 :=
        le_trans (by norm_num; linarith) (one_sub_mul_le_pow_sub hε.le (by linarith) 3)
      have hhi : (1 + ε) ^ 3 ≤ 1 + 7 * ε := by
        nlinarith [sq_nonneg ε, mul_nonneg hε.le (sq_nonneg ε)]
      exact ⟨le_trans (mul_le_mul_of_nonneg_right hlo hd0) hdlo,
        le_trans hdhi (mul_le_mul_of_nonneg_right hhi hd0)⟩
    · norm_num at h4N2 hdlo hdhi ⊢; have hε16 : ε ≤ 1 / 16 := by linarith
      have hlo : 1 - 14 * ε ≤ (1 - ε) ^ 9 :=
        le_trans (by norm_num; linarith) (one_sub_mul_le_pow_sub hε.le (by linarith) 9)
      set P : ℝ → ℝ := fun x ↦ 9 + 36 * x + 84 * x ^ 2 + 126 * x ^ 3 +
        126 * x ^ 4 + 84 * x ^ 5 + 36 * x ^ 6 + 9 * x ^ 7 + x ^ 8
      have hP_le : P ε ≤ P (1 / 16) := by dsimp [P]; gcongr
      have hP16 : P (1 / 16) ≤ 14 := by dsimp [P]; norm_num
      have hhi : (1 + ε) ^ 9 ≤ 1 + 14 * ε := by
        rw [show (1 + ε) ^ 9 = 1 + ε * P ε by dsimp [P]; ring]; nlinarith
      exact ⟨le_trans (mul_le_mul_of_nonneg_right hlo hd0) hdlo,
        le_trans hdhi (mul_le_mul_of_nonneg_right hhi hd0)⟩
    · norm_num at h4N2 hdlo hdhi ⊢; have hε36 : ε ≤ 1 / 36 := by linarith
      have hlo : 1 - 21 * ε ≤ (1 - ε) ^ 14 :=
        le_trans (by norm_num; linarith) (one_sub_mul_le_pow_sub hε.le (by linarith) 14)
      set P₇ : ℝ → ℝ := fun x ↦ 7 + 21 * x + 35 * x ^ 2 + 35 * x ^ 3 +
        21 * x ^ 4 + 7 * x ^ 5 + x ^ 6
      have hP7_le : P₇ ε ≤ P₇ (1 / 36) := by dsimp [P₇]; gcongr
      have hP7_36 : P₇ (1 / 36) ≤ 8 := by dsimp [P₇]; norm_num
      have h7 : (1 + ε) ^ 7 ≤ 1 + 8 * ε := by
        rw [show (1 + ε) ^ 7 = 1 + ε * P₇ ε by dsimp [P₇]; ring]; nlinarith
      have h14 : (1 + ε) ^ 14 ≤ (1 + 8 * ε) ^ 2 := by
        rw [show (1 + ε) ^ 14 = ((1 + ε) ^ 7) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) h7 2
      have hhi : (1 + ε) ^ 14 ≤ 1 + 21 * ε := by
        nlinarith [sq_nonneg ε, show (1 + 8 * ε) ^ 2 = 1 + 16 * ε + 64 * ε ^ 2 by ring]
      exact ⟨le_trans (mul_le_mul_of_nonneg_right hlo hd0) hdlo,
        le_trans hdhi (mul_le_mul_of_nonneg_right hhi hd0)⟩

/-- Full-smoothing Equation (6) precision guarantee on `toSmoothFull φ`: for any Decision-DNNF
formula `φ` over nonempty `X` with `N = Fintype.card X` and `log₂ N ≤ p / 2 - 1`, unrescaled
evaluation under unit variable sums achieves `c = log₁₀ 4` and rescaled evaluation achieves
`c = log₁₀ 7`. -/
theorem thm_approx_pos_toSmoothFull {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {φ : NNFFormula X} (hφ : IsDecisionDNNF φ) {p : ℕ}
    (hN : Real.logb 2 (Fintype.card X : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    ((∀ x, w.varSum x = 1) →
      (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
        Real.logb 10 4 : ℝ) : EReal) ≤
          decimalPrecision (flArithEval (rnBinade p) w.litWeight (toSmoothFull φ)) (wmc w φ)) ∧
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
      Real.logb 10 7 : ℝ) : EReal) ≤
        decimalPrecision (flRescaledWMC (rnBinade p) w (toSmoothFull φ)) (wmc w φ) := by
  set N := Fintype.card X; have hN1 : 1 ≤ N := Fintype.card_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_le := (logb_two_le_half_sub_one_iff hN1).mp hN
  have hu1 : unitRoundoff p < 1 :=
    (four_mul_sq_eps_le_one hN1 (unitRoundoff_pos p) hN_le).2.trans_lt (by norm_num)
  have hne : (Finset.univ : Finset X).toList ≠ [] := univ_toList_ne_nil
  refine ⟨fun hsum ↦ ?_, ?_⟩
  · have hwmc : wmc w φ = arithEval w.litWeight (toSmoothFull φ) := by
      rw [← wmc_padVars_toSmooth w Finset.univ φ, ← toSmoothFull_def]
      exact wmc_eq_arithEval_of_smooth w (isDecomposable_toSmoothFull hφ.isDecomposable)
        (isDeterministic_toSmoothFull hφ.isDeterministic) (isSmooth_toSmoothFull φ)
        (nnfVars_toSmoothFull φ)
    have herr : approxError (flArithEval (rnBinade p) w.litWeight (toSmoothFull φ)) (wmc w φ) ≤
        4 * (N : ℝ) * unitRoundoff p := by
      rw [hwmc, flArithEval_def]
      exact le_trans (approxError_le_four_mul_of_toSmoothDepth hN1 (unitRoundoff_pos p) hN_le
        (hasRoundDepth_toSmoothFull hφ (isValidRounding_rnBinade p) hu1 hw
          (fun ℓ ↦ approxError_rnBinade_le_unitRoundoff p _)))
        (mul_le_mul_of_nonneg_right (by linarith) (unitRoundoff_pos p).le)
    rw [← neg_logb_ten_const_mul_unitRoundoff (by norm_num : (0 : ℝ) < 4) hN_pos p]
    exact le_decimalPrecision_of_approxError_le
      (mul_pos (mul_pos (by norm_num) hN_pos) (unitRoundoff_pos p)) herr
  · rw [flRescaledWMC_def, flScaleProd_def, dite_eq_right hne]
    refine decimalPrecision_rescaled_of_depth
      (dψ := if Fintype.card X ≤ 1 then 1 else 3 * Fintype.card X - 1)
      (d_tot := if Fintype.card X ≤ 1 then 3 else 5 * Fintype.card X - 1)
      (wmc_padVars_toSmooth w Finset.univ φ)
      (isDecomposable_toSmoothFull hφ.isDecomposable)
      (isDeterministic_toSmoothFull hφ.isDeterministic)
      (ProdTree.ofNonemptyList (Finset.univ : Finset X).toList hne)
      (by rw [ProdTree.leaves_ofNonemptyList]) hN hw
      (by have hN1' : 1 ≤ Fintype.card X := Fintype.card_pos; split_ifs <;> omega)
      (fun hw_resc ↦ ?_)
      (fun h4N2 _ _ hd ↦ approxError_le_seven_mul_of_toSmoothDepth hN1 (unitRoundoff_pos p) h4N2 hd)
    rw [flArithEval_def]
    exact hasRoundDepth_toSmoothFull hφ (isValidRounding_rnBinade p) hu1 hw_resc
      (fun ℓ ↦ approxError_rnBinade_le_unitRoundoff p _)

private lemma flProdFrom_eq_one_of_all_one {α : Type*} {rnd : ℝ → ℝ} (hr1 : rnd 1 = 1)
    {sHat : α → ℝ} (hs1 : ∀ a, sHat a = 1) : ∀ t : ProdTree α, t.flProdFrom rnd sHat = 1
  | .leaf a => by rw [ProdTree.flProdFrom_leaf]; exact hs1 a
  | .node l r => by
    rw [ProdTree.flProdFrom_node, flProdFrom_eq_one_of_all_one hr1 hs1 l,
      flProdFrom_eq_one_of_all_one hr1 hs1 r, mul_one, hr1]

/-- Sharpness witness when $\mathcal{V}(\varphi) \subsetneq X$: on $X = \mathrm{Fin}\,12$, the
strict Decision-DNNF literal $\varphi = x_0$ has $|\mathcal{V}(\varphi)| = 1$ (so
$\log_2 |\mathcal{V}(\varphi)| = 0 \le 4 / 2 - 1$), yet under positive rational weights
$w(x) = w(\overline{x}) = 17 / 32$ at precision $p = 4$, multiplying $|X| = 12$ rounded scale
factors in `flRescaledWMC (rnBinade 4)` yields decimal precision strictly below
$4 \log_{10} 2 - \log_{10} |\mathcal{V}(\varphi)| - \log_{10} 7$. -/
theorem exists_rescaled_wmc_precision_lt_of_nnfVars_lt_univ :
    ∃ (φ : NNFFormula (Fin 12)) (w : WeightAssignment (Fin 12) ℚ),
      let wR : WeightAssignment (Fin 12) ℝ :=
        ⟨fun x ↦ (w.posWeight x : ℝ), fun x ↦ (w.negWeight x : ℝ)⟩
      IsStrictDecisionDNNF φ ∧ IsDecisionDNNF φ ∧
      (∀ ℓ, 0 < w.litWeight ℓ) ∧
      Real.logb 2 ((nnfVars φ).card : ℝ) ≤ (4 : ℝ) / 2 - 1 ∧
      decimalPrecision (flRescaledWMC (rnBinade 4) wR φ) (wmc wR φ) <
        (((4 : ℝ) * Real.logb 10 2 - Real.logb 10 ((nnfVars φ).card : ℝ) -
          Real.logb 10 7 : ℝ) : EReal) := by
  let φ : NNFFormula (Fin 12) := .posVar 0
  let w : WeightAssignment (Fin 12) ℚ := ⟨fun _ ↦ 17 / 32, fun _ ↦ 17 / 32⟩
  refine ⟨φ, w, ?_⟩
  intro wR
  have hp4 : 1 ≤ 4 := by omega
  have hcard : (nnfVars φ).card = 1 := by simp [φ]
  have hlog2 : Real.logb 2 ((nnfVars φ).card : ℝ) ≤ (4 : ℝ) / 2 - 1 := by
    rw [hcard, Nat.cast_one, Real.logb_one]; norm_num
  have hsum : ∀ x : Fin 12, wR.varSum x = 1 + unitRoundoff 4 := fun x ↦ by
    rw [WeightAssignment.varSum_def, unitRoundoff_def]; simp [wR, w]; norm_num
  have hrn_sum : ∀ x : Fin 12, rnBinade 4 (wR.varSum x) = 1 := fun x ↦ by
    rw [hsum x]; exact rnBinade_one_add_eq_one_of_le (by omega) (unitRoundoff_pos 4).le le_rfl
  have hscale : flScaleProd (rnBinade 4) wR.varSum = 1 := by
    have hne : (Finset.univ : Finset (Fin 12)).toList ≠ [] := univ_toList_ne_nil
    rw [flScaleProd_def, dite_eq_right hne, ProdTree.flProd_def]
    exact flProdFrom_eq_one_of_all_one (rnBinade_one hp4) hrn_sum _
  have hresc0 : wR.rescaled.litWeight (.pos 0) = (2 : ℝ) ^ (-1 : ℤ) := by
    rw [WeightAssignment.litWeight_pos, WeightAssignment.posWeight_rescaled,
      WeightAssignment.varSum_def]
    simp [wR, w]; norm_num
  have hfl : flRescaledWMC (rnBinade 4) wR φ = 1 / 2 := by
    rw [flRescaledWMC_def, hscale, mul_one, flArithEval_posVar, hresc0, rnBinade_zpow_two hp4 (-1),
      rnBinade_zpow_two hp4 (-1)]
    norm_num
  have hwmc : wmc wR φ = (1 / 2 : ℝ) * (17 / 16 : ℝ) ^ (12 : ℕ) := by
    have hsum_ne : ∀ x : Fin 12, wR.varSum x ≠ 0 := fun x ↦ by
      rw [WeightAssignment.varSum_def]; simp [wR, w]
    rw [wmc_eq_arithEval_rescaled_mul_prod wR (isDecomposable_posVar 0) (isDeterministic_posVar 0)
      hsum_ne]
    have hp_val : ∏ x : Fin 12, wR.varSum x = (17 / 16 : ℝ) ^ (12 : ℕ) := by
      have h17 : ∀ x : Fin 12, wR.varSum x = 17 / 16 := fun x ↦ by
        rw [WeightAssignment.varSum_def]; simp [wR, w]; norm_num
      simp [h17]; norm_num
    rw [hp_val, arithEval_posVar, hresc0]
    norm_num
  have hwmc_gt1 : 1 < wmc wR φ := by rw [hwmc]; norm_num
  have herr_gt : (1 / 2 : ℝ) < approxError (1 / 2) (wmc wR φ) := by
    have hwmc_pos : 0 < wmc wR φ := lt_trans zero_lt_one hwmc_gt1
    rw [approxError_of_ne_zero hwmc_pos.ne', abs_of_pos hwmc_pos, lt_div_iff₀ hwmc_pos,
      abs_of_neg (by linarith)]
    linarith
  have hne_val : (1 / 2 : ℝ) ≠ wmc wR φ := by linarith
  have hdp_lt : decimalPrecision (1 / 2) (wmc wR φ) < (Real.logb 10 2 : EReal) := by
    rw [decimalPrecision_of_ne hne_val, EReal.coe_lt_coe_iff]
    have hlog_lt : -Real.logb 10 (approxError (1 / 2) (wmc wR φ)) < Real.logb 10 2 := by
      have hlog_gt : Real.logb 10 (1 / 2) < Real.logb 10 (approxError (1 / 2) (wmc wR φ)) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) herr_gt
      have hlog_half : Real.logb 10 (1 / 2) = -Real.logb 10 2 := by
        rw [one_div, Real.logb_inv]
      linarith
    exact max_lt (lt_trans (by norm_num) logb_ten_two_gt) hlog_lt
  have hrhs_gt : (Real.logb 10 2 : EReal) <
      (((4 : ℝ) * Real.logb 10 2 - Real.logb 10 ((nnfVars φ).card : ℝ) -
        Real.logb 10 7 : ℝ) : EReal) := by
    rw [hcard, Nat.cast_one, Real.logb_one, EReal.coe_lt_coe_iff]
    linarith [logb_ten_two_gt, logb_ten_two_lt, logb_ten_seven_lt]
  exact ⟨.posVar 0, .posVar 0, fun ℓ ↦ by cases ℓ <;> simp [w], hlog2,
    by rw [hfl]; exact lt_trans hdp_lt hrhs_gt⟩

/-- `ERD` specialization of `thm_approx_pos_rescaled_univ` at `p = 53`. -/
theorem decimalPrecision_erdRescaledWMC_ge {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {φ : NNFFormula X} (hφ : IsDecisionDNNF φ)
    (hN : Real.logb 2 (Fintype.card X : ℝ) ≤ (53 : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    (((53 : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
      Real.logb 10 7 : ℝ) : EReal) ≤
        decimalPrecision (erdRescaledWMC w φ).toReal (wmc w φ) := by
  rw [toReal_erdRescaledWMC]; exact thm_approx_pos_rescaled_univ hφ hN hw

private lemma logb_two_mul_logb_ten_two (x : ℝ) :
    Real.logb 2 x * Real.logb 10 2 = Real.logb 10 x := by
  rw [Real.logb, Real.logb, Real.logb, div_mul_div_cancel₀ (Real.log_pos (by norm_num)).ne']

/-- Precision selection for rescaled nonnegative Decision-DNNF WMC: if
`2 * (1 + log₂ N) ≤ p` and `D * log₂ 10 + log₂ N + 2.9 ≤ p` (`N = Fintype.card X`), then
`flRescaledWMC (rnBinade p) w φ` achieves at least `D` decimal digits of precision. -/
theorem precision_selection_rescaled_wmc {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {φ : NNFFormula X} (hφ : IsDecisionDNNF φ) {w : WeightAssignment X ℝ}
    (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) {p : ℕ} {D : ℝ}
    (hp_lin : 2 * (1 + Real.logb 2 (Fintype.card X : ℝ)) ≤ (p : ℝ))
    (hp_rnd : D * Real.logb 2 10 + Real.logb 2 (Fintype.card X : ℝ) + 2.9 ≤ (p : ℝ)) :
    (D : EReal) ≤ decimalPrecision (flRescaledWMC (rnBinade p) w φ) (wmc w φ) := by
  refine le_trans (EReal.coe_le_coe ?_) (thm_approx_pos_rescaled_univ hφ (by linarith) hw)
  have h10_pos : (0 : ℝ) < Real.logb 10 2 := lt_trans (by norm_num) logb_ten_two_gt
  have hm := mul_le_mul_of_nonneg_right hp_rnd h10_pos.le
  have h10 : Real.logb 2 10 * Real.logb 10 2 = 1 := by
    rw [logb_two_mul_logb_ten_two, Real.logb_self_eq_one (by norm_num)]
  have h7 : Real.logb 10 7 < 2.9 * Real.logb 10 2 := by
    rw [← logb_two_mul_logb_ten_two 7]; exact mul_lt_mul_of_pos_right logb_two_seven_lt h10_pos
  rw [add_mul, add_mul, mul_assoc, h10, mul_one,
    logb_two_mul_logb_ten_two (Fintype.card X : ℝ)] at hm
  linarith

private lemma rescaled_wmc_precision_of_card_le_ten_pow_seven
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (hN : Fintype.card X ≤ 10 ^ 7)
    {φ : NNFFormula X} (hφ : IsDecisionDNNF φ) {w : WeightAssignment X ℝ}
    (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) {p : ℕ} (hp53 : 53 ≤ p)
    {d : ℝ} (hd : d ≤ (p : ℝ) * (59 / 196) - 7 - 71 / 84) :
    (d : EReal) ≤ decimalPrecision (flRescaledWMC (rnBinade p) w φ) (wmc w φ) := by
  set N := Fintype.card X
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Fintype.card_pos (α := X))
  have hN_le : (N : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) := by exact_mod_cast hN
  have hlog2 : Real.logb 2 (N : ℝ) ≤ (p : ℝ) / 2 - 1 := by
    have h24 : Real.logb 2 (N : ℝ) ≤ 24 := (Real.logb_le_iff_le_rpow (by norm_num) hN_pos).mpr
      (le_trans hN_le (by norm_num : (10 : ℝ) ^ (7 : ℕ) ≤ (2 : ℝ) ^ (24 : ℝ)))
    have hpR : (53 : ℝ) ≤ p := by exact_mod_cast hp53
    linarith
  have hlog10 : Real.logb 10 (N : ℝ) ≤ 7 :=
    (Real.logb_le_iff_le_rpow (by norm_num) hN_pos).mpr (by simpa using hN_le)
  refine le_trans (EReal.coe_le_coe ?_) (thm_approx_pos_rescaled_univ hφ hlog2 hw)
  have := logb_ten_two_gt; have := logb_ten_seven_lt; nlinarith

/-- Rescaled WMC at precision `p = 128` (`MPF-128`) guarantees at least `30` (and `30.68`) decimal
digits of precision for all nonnegative Decision-DNNF instances with `Fintype.card X ≤ 10 ^ 7`. -/
theorem mpf128_guarantees_30_digits {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (hN : Fintype.card X ≤ 10 ^ 7) {φ : NNFFormula X} (hφ : IsDecisionDNNF φ)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    ((30 : ℝ) : EReal) ≤ decimalPrecision (flRescaledWMC (rnBinade 128) w φ) (wmc w φ) ∧
      ((30.68 : ℝ) : EReal) ≤ decimalPrecision (flRescaledWMC (rnBinade 128) w φ) (wmc w φ) :=
  ⟨rescaled_wmc_precision_of_card_le_ten_pow_seven hN hφ hw (by omega) (by norm_num),
    rescaled_wmc_precision_of_card_le_ten_pow_seven hN hφ hw (by omega) (by norm_num)⟩

/-- Decimal digit-precision lower bounds for rescaled nonnegative Decision-DNNF WMC over up to
`10 ^ 7` variables across precisions `p ∈ {53, 64, 128, 256}` (plus `ERD`). -/
theorem table1_wmc_precision {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (hN : Fintype.card X ≤ 10 ^ 7) {φ : NNFFormula X} (hφ : IsDecisionDNNF φ)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    ((8.10 : ℝ) : EReal) ≤ decimalPrecision (flRescaledWMC (rnBinade 53) w φ) (wmc w φ) ∧
    ((8.10 : ℝ) : EReal) ≤ decimalPrecision (erdRescaledWMC w φ).toReal (wmc w φ) ∧
    ((11.42 : ℝ) : EReal) ≤ decimalPrecision (flRescaledWMC (rnBinade 64) w φ) (wmc w φ) ∧
    ((30.68 : ℝ) : EReal) ≤ decimalPrecision (flRescaledWMC (rnBinade 128) w φ) (wmc w φ) ∧
    ((69.21 : ℝ) : EReal) ≤ decimalPrecision (flRescaledWMC (rnBinade 256) w φ) (wmc w φ) := by
  have h53 := rescaled_wmc_precision_of_card_le_ten_pow_seven (d := 8.10)
    hN hφ hw le_rfl (by norm_num)
  exact ⟨h53, by rwa [toReal_erdRescaledWMC],
    rescaled_wmc_precision_of_card_le_ten_pow_seven hN hφ hw (by omega) (by norm_num),
    rescaled_wmc_precision_of_card_le_ten_pow_seven hN hφ hw (by omega) (by norm_num),
    rescaled_wmc_precision_of_card_le_ten_pow_seven hN hφ hw (by omega) (by norm_num)⟩

private lemma logb_ten_two_gt_sharp : (205 : ℝ) / 681 < Real.logb 10 2 := by
  have hpow : (10 : ℝ) ^ (205 : ℝ) < (2 : ℝ) ^ (681 : ℕ) := by
    rw [show (2 : ℝ) ^ (681 : ℕ) = ((2 : ℝ) ^ (227 : ℕ)) ^ (3 : ℕ) by rw [← pow_mul]]
    norm_num
  rw [div_lt_iff₀ (by norm_num), mul_comm,
    show (681 : ℝ) * Real.logb 10 2 = Real.logb 10 ((2 : ℝ) ^ (681 : ℕ)) by
      rw [Real.logb_pow]; norm_num,
    Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
  exact hpow

private lemma logb_ten_two_lt_485 : Real.logb 10 2 < (146 : ℝ) / 485 := by
  have hpow : (2 : ℝ) ^ (485 : ℕ) < (10 : ℝ) ^ (146 : ℝ) := by
    rw [show (2 : ℝ) ^ (485 : ℕ) = ((2 : ℝ) ^ (242 : ℕ)) ^ (2 : ℕ) * 2 by
      rw [← pow_mul, ← pow_succ]]
    norm_num
  rw [lt_div_iff₀ (by norm_num), mul_comm,
    show (485 : ℝ) * Real.logb 10 2 = Real.logb 10 ((2 : ℝ) ^ (485 : ℕ)) by
      rw [Real.logb_pow]; norm_num,
    Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
  exact hpow

/-- Tight two-sided enclosures for the Theorem 1 WMC decimal precision lower bound
`p * log₁₀ 2 - log₁₀ (10 ^ 7) - log₁₀ 7` at `p ∈ {53, 64, 128, 256}`. -/
theorem table1_wmc_precision_sharp :
    ((8.10 : ℝ) < 53 * Real.logb 10 2 - Real.logb 10 ((10 ^ 7 : ℕ) : ℝ) - Real.logb 10 7 ∧
      53 * Real.logb 10 2 - Real.logb 10 ((10 ^ 7 : ℕ) : ℝ) - Real.logb 10 7 < 8.11) ∧
    ((11.42 : ℝ) < 64 * Real.logb 10 2 - Real.logb 10 ((10 ^ 7 : ℕ) : ℝ) - Real.logb 10 7 ∧
      64 * Real.logb 10 2 - Real.logb 10 ((10 ^ 7 : ℕ) : ℝ) - Real.logb 10 7 < 11.43) ∧
    ((30.68 : ℝ) < 128 * Real.logb 10 2 - Real.logb 10 ((10 ^ 7 : ℕ) : ℝ) - Real.logb 10 7 ∧
      128 * Real.logb 10 2 - Real.logb 10 ((10 ^ 7 : ℕ) : ℝ) - Real.logb 10 7 < 30.69) ∧
    ((69.21 : ℝ) < 256 * Real.logb 10 2 - Real.logb 10 ((10 ^ 7 : ℕ) : ℝ) - Real.logb 10 7 ∧
      256 * Real.logb 10 2 - Real.logb 10 ((10 ^ 7 : ℕ) : ℝ) - Real.logb 10 7 < 69.22) := by
  have h1e7 : Real.logb 10 ((10 ^ 7 : ℕ) : ℝ) = 7 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  have h2lo := logb_ten_two_gt_sharp; have h2hi := logb_ten_two_lt_485
  have h7lo := logb_ten_seven_gt; have h7hi := logb_ten_seven_lt
  rw [h1e7]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Rescaled WMC at precision `p = 49` guarantees at least `6.90` decimal digits of precision
for all nonnegative Decision-DNNF instances with `Fintype.card X ≤ 10 ^ 7`. -/
theorem wmc_precision_p49_le_ten_pow_seven {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (hN : Fintype.card X ≤ 10 ^ 7) {φ : NNFFormula X} (hφ : IsDecisionDNNF φ)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    ((6.90 : ℝ) : EReal) ≤ decimalPrecision (flRescaledWMC (rnBinade 49) w φ) (wmc w φ) := by
  set N := Fintype.card X
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Fintype.card_pos (α := X))
  have hN_le : (N : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) := by exact_mod_cast hN
  have hlog2 : Real.logb 2 (N : ℝ) ≤ (49 : ℝ) / 2 - 1 := by
    have h47 : Real.logb 2 (N : ℝ) ≤ (47 : ℝ) / 2 := by
      have h2 : (2 : ℝ) * Real.logb 2 (N : ℝ) = Real.logb 2 ((N : ℝ) ^ (2 : ℕ)) := by
        rw [Real.logb_pow]; norm_num
      rw [le_div_iff₀ (by norm_num), mul_comm, h2,
        Real.logb_le_iff_le_rpow (by norm_num) (pow_pos hN_pos 2)]
      calc (N : ℝ) ^ 2 ≤ ((10 : ℝ) ^ (7 : ℕ)) ^ 2 := pow_le_pow_left₀ hN_pos.le hN_le 2
        _ ≤ (2 : ℝ) ^ (47 : ℝ) := by norm_num
    linarith
  have hlog10 : Real.logb 10 (N : ℝ) ≤ 7 :=
    (Real.logb_le_iff_le_rpow (by norm_num) hN_pos).mpr (by simpa using hN_le)
  refine le_trans (EReal.coe_le_coe ?_) (thm_approx_pos_rescaled_univ hφ hlog2 hw)
  have := logb_ten_two_gt; have := logb_ten_seven_lt; nlinarith

private lemma isSmooth_conjLiterals {X : Type*} [DecidableEq X] :
    ∀ (ℓs : List (Literal X)) (hne : ℓs ≠ []), IsSmooth (conjLiterals ℓs hne)
  | [_], _ => by simp
  | _ :: ℓ' :: rest, _ => by simp [isSmooth_conjLiterals (ℓ' :: rest) (List.cons_ne_nil _ _)]
private lemma flArithEval_conjLiterals {X : Type*} (rnd : ℝ → ℝ) (W : Literal X → ℝ) :
    ∀ (ℓs : List (Literal X)) (hne : ℓs ≠ []),
      flArithEval rnd W (conjLiterals ℓs hne) = (ProdTree.ofNonemptyList ℓs hne).flProd rnd W
  | [ℓ], _ => by
    rw [conjLiterals_singleton, flArithEval_litToNNF, ProdTree.ofNonemptyList_singleton,
      ProdTree.flProd_def, ProdTree.flProdFrom_leaf]
  | ℓ :: ℓ' :: rest, _ => by
    rw [conjLiterals_cons_cons, flArithEval_inf, flArithEval_litToNNF,
      flArithEval_conjLiterals rnd W (ℓ' :: rest) (List.cons_ne_nil _ _),
      ProdTree.ofNonemptyList_cons_cons]
    simp only [ProdTree.flProd_def, ProdTree.flProdFrom_node, ProdTree.flProdFrom_leaf]

/-- Tightened literal-conjunction WMC precision bound (`c = log₁₀ 3`): for a conjunction of `n`
literals on pairwise distinct variables with `log₂ n ≤ p / 2 - 1` (under unit variable sums or
full variable coverage), `flArithEval (rnBinade p)` achieves decimal digit precision at least
`p * log₁₀ 2 - log₁₀ n - log₁₀ 3`. -/
theorem decimalPrecision_conjLiterals_ge {X : Type*} [Fintype X] [DecidableEq X]
    {ℓs : List (Literal X)} (hne : ℓs ≠ []) (hnd : (ℓs.map Literal.var).Nodup) {p : ℕ}
    (hn : Real.logb 2 (ℓs.length : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ)
    (hred : (∀ x, w.varSum x = 1) ∨ (ℓs.map Literal.var).toFinset = Finset.univ) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (ℓs.length : ℝ) -
      Real.logb 10 3 : ℝ) : EReal) ≤
        decimalPrecision (flArithEval (rnBinade p) w.litWeight (conjLiterals ℓs hne))
          (wmc w (conjLiterals ℓs hne)) := by
  have hn1 : 1 ≤ ℓs.length := List.length_pos_of_ne_nil hne
  have hn_pos : (0 : ℝ) < (ℓs.length : ℝ) := by exact_mod_cast hn1
  have hφ := isDecisionDNNF_conjLiterals hne hnd
  have hwmc : wmc w (conjLiterals ℓs hne) = (ℓs.map w.litWeight).prod := by
    rw [← arithEval_conjLiterals w.litWeight ℓs hne]
    rcases hred with hsum | hvars
    · exact wmc_eq_arithEval_of_varSum_eq_one w hφ.isDecomposable hφ.isDeterministic hsum
    · exact wmc_eq_arithEval_of_smooth w hφ.isDecomposable hφ.isDeterministic
        (isSmooth_conjLiterals ℓs hne) (by rw [nnfVars_conjLiterals, hvars])
  set t := ProdTree.ofNonemptyList ℓs hne
  have hlen : t.leaves.length = ℓs.length := ProdTree.leaves_ofNonemptyList ℓs hne ▸ rfl
  have hex : t.exactProd w.litWeight = (ℓs.map w.litWeight).prod := by
    rw [ProdTree.exactProd_eq_list_prod, ProdTree.leaves_ofNonemptyList]
  have herr : approxError (flArithEval (rnBinade p) w.litWeight (conjLiterals ℓs hne))
      (wmc w (conjLiterals ℓs hne)) ≤ 3 * (ℓs.length : ℝ) * unitRoundoff p := by
    rw [flArithEval_conjLiterals, hwmc, ← hex, ProdTree.flProd_def]
    exact le_trans (lemma_approx_product t (isValidRounding_rnBinade p) (unitRoundoff_pos p)
      (hlen ▸ (logb_two_le_half_sub_one_iff hn1).mp hn) hw
      (fun ℓ ↦ approxError_rnBinade_le_unitRoundoff p _))
      (by rw [hlen]; exact mul_le_mul_of_nonneg_right (by linarith) (unitRoundoff_pos p).le)
  rw [← neg_logb_ten_const_mul_unitRoundoff (by norm_num : (0 : ℝ) < 3) hn_pos p]
  exact le_decimalPrecision_of_approxError_le
    (mul_pos (mul_pos (by norm_num) hn_pos) (unitRoundoff_pos p)) herr

private lemma logb_ten_three_gt_sharp : (52 : ℝ) / 109 < Real.logb 10 3 := by
  rw [div_lt_iff₀ (by norm_num), mul_comm, show (109 : ℝ) = ((109 : ℕ) : ℝ) by norm_num,
    ← Real.logb_pow, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
  norm_num

private lemma logb_ten_three_lt_sharp : Real.logb 10 3 < (21 : ℝ) / 44 := by
  rw [lt_div_iff₀ (by norm_num), mul_comm, show (44 : ℝ) = ((44 : ℕ) : ℝ) by norm_num,
    ← Real.logb_pow, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
  norm_num

/-- Literal-conjunction WMC precision at `p = 128` (`MPF-128`) over up to `10 ^ 6` literals:
guarantees at least `32.054` decimal digits of precision, with the exact Equation (6) bound at
`n = 10 ^ 6` and `c = log₁₀ 3` strictly below `32.055`. -/
theorem conjLiterals_mpf128_precision {X : Type*} [Fintype X] [DecidableEq X]
    {ℓs : List (Literal X)} (hne : ℓs ≠ []) (hnd : (ℓs.map Literal.var).Nodup)
    (hlen : ℓs.length ≤ 10 ^ 6) {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ)
    (hred : (∀ x, w.varSum x = 1) ∨ (ℓs.map Literal.var).toFinset = Finset.univ) :
    ((32.054 : ℝ) : EReal) ≤
      decimalPrecision (flArithEval (rnBinade 128) w.litWeight (conjLiterals ℓs hne))
        (wmc w (conjLiterals ℓs hne)) ∧
    (128 : ℝ) * Real.logb 10 2 - Real.logb 10 ((10 ^ 6 : ℕ) : ℝ) - Real.logb 10 3 < 32.055 := by
  have hn1 : 1 ≤ ℓs.length := List.length_pos_of_ne_nil hne
  have hn_pos : (0 : ℝ) < (ℓs.length : ℝ) := by exact_mod_cast hn1
  have hn_le : (ℓs.length : ℝ) ≤ (10 : ℝ) ^ (6 : ℕ) := by exact_mod_cast hlen
  have hlog2 : Real.logb 2 (ℓs.length : ℝ) ≤ (128 : ℝ) / 2 - 1 := by
    have h20 : Real.logb 2 (ℓs.length : ℝ) ≤ 20 :=
      (Real.logb_le_iff_le_rpow (by norm_num) hn_pos).mpr
        (le_trans hn_le (by norm_num : (10 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ (20 : ℝ)))
    linarith
  have hlog10_n : Real.logb 10 (ℓs.length : ℝ) ≤ 6 :=
    (Real.logb_le_iff_le_rpow (by norm_num) hn_pos).mpr (by simpa using hn_le)
  have hlog10_1e6 : Real.logb 10 ((10 ^ 6 : ℕ) : ℝ) = 6 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  refine ⟨le_trans (EReal.coe_le_coe ?_) (decimalPrecision_conjLiterals_ge hne hnd hlog2 hw hred),
    ?_⟩
  · have := logb_ten_two_gt_sharp; have := logb_ten_three_lt_sharp; linarith
  · rw [hlog10_1e6]; have := logb_ten_two_lt_485; have := logb_ten_three_gt_sharp; linarith

end Papers.arxiv_2508_06264
