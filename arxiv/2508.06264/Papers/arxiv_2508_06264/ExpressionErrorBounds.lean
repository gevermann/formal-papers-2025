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

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Error Bounds for Nonnegative Arithmetic Expressions (`arXiv:2508.06264v1`)

Formalizes the multi-argument nonnegative arithmetic expression error analysis
(`\label{sect:ddnnf}`, lines 806–854) of Randal E. Bryant, *Numerical Considerations in Weighted
Model Counting* (`arXiv:2508.06264v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06264.PosArithExpr`, `Papers.arxiv_2508_06264.PosArithExpr.IsWellFormed`,
  `Papers.arxiv_2508_06264.PosArithExpr.eval`, `Papers.arxiv_2508_06264.PosArithExpr.flEval`.
- `Papers.arxiv_2508_06264.PosArithExpr.paperErrorUnits`,
  `Papers.arxiv_2508_06264.PosArithExpr.roundDepth`,
  `Papers.arxiv_2508_06264.PosArithExpr.repairedErrorUnits`.
- `Papers.arxiv_2508_06264.exists_sum_two_approxError_gt_paperErrorUnits`,
  `Papers.arxiv_2508_06264.hasRoundDepth_flEval`,
  `Papers.arxiv_2508_06264.approxError_flEval_le_repairedErrorUnits`,
  `Papers.arxiv_2508_06264.decimalPrecision_flEval_ge`.

## Source correspondence

- `wmc-arxiv.tex` (`arXiv:2508.06264v1`), `\label{sect:ddnnf}`
  (lines 830–854): `PosArithExpr`, `paperErrorUnits`, `roundDepth`, `repairedErrorUnits`,
  `approxError_flEval_le_repairedErrorUnits`, `decimalPrecision_flEval_ge`.

## Formalization notes

In `\label{sect:ddnnf}` (lines 845–846 of `arXiv:2508.06264v1`), the sum recurrence writes
$e(\psi') = \lceil \log_2(k - 1)\rceil + \max_{1 \le i \le k} e(\psi_i)$, which evaluates to
$0 + 1 = 1$ on a binary sum ($k = 2$) of constants and is exceeded under IEEE-754 double rounding
(`exists_sum_two_approxError_gt_paperErrorUnits`); replacing the sum term by
$2\lceil \log_2 k\rceil$ (`repairedErrorUnits`) accounts for both balanced-tree height
$\lceil \log_2 k\rceil$ and quadratic rounding cross-terms under $p \ge 2 \log_2 e(\psi)$
(`approxError_flEval_le_repairedErrorUnits`).
-/

public section

namespace Papers.arxiv_2508_06264

open BooleanCircuit FloatingPoint NumericalAnalysis

private lemma rnBinade53_one_add_eq_one_add_machineEps {δ : ℝ}
    (hlo : unitRoundoff 53 < δ) (hhi : δ ≤ machineEps 53) :
    rnBinade 53 (1 + δ) = 1 + (2 : ℝ) ^ (-52 : ℤ) := by
  have hp : 1 ≤ 53 := by omega
  have hle : rnBinade 53 (1 + δ) ≤ 1 + machineEps 53 := (rnBinade_mono hp (by linarith)).trans
    (rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_one_add_machineEps hp)).le
  rw [le_antisymm hle (one_add_machineEps_le_rnBinade_one_add_of_gt hp hlo), machineEps_def]
  norm_num

private lemma neg_logb_ten_const_mul_unitRoundoff {c n : ℝ} (hc : 0 < c) (hn : 0 < n) (p : ℕ) :
    -Real.logb 10 (c * n * unitRoundoff p) =
      (p : ℝ) * Real.logb 10 2 - Real.logb 10 n - Real.logb 10 c := by
  have hu : 0 < unitRoundoff p := unitRoundoff_pos p
  rw [Real.logb_mul (mul_pos hc hn).ne' hu.ne', Real.logb_mul hc.ne' hn.ne',
    unitRoundoff_def, zpow_neg, zpow_natCast, Real.logb_inv, Real.logb_pow]; ring

private lemma logb_two_mul_logb_ten_two (x : ℝ) :
    Real.logb 2 x * Real.logb 10 2 = Real.logb 10 x := by
  rw [Real.logb, Real.logb, Real.logb, div_mul_div_cancel₀ (Real.log_pos (by norm_num)).ne']

/-! ### Multi-argument nonnegative arithmetic expressions (`PosArithExpr`) -/

private lemma map_attach_val {α β : Type*} (xs : List α) (f : α → β) :
    (xs.attach.map fun x ↦ f x.1) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]

/-- Multi-argument nonnegative arithmetic expression built from real constants, `prod`, and
`sum`. -/
inductive PosArithExpr : Type where
  /-- Nonnegative constant leaf `v`. -/
  | const (v : ℝ) : PosArithExpr
  /-- Multi-argument product node `∏ᵢ ψᵢ`. -/
  | prod (args : List PosArithExpr) : PosArithExpr
  /-- Multi-argument sum node `∑ᵢ ψᵢ`. -/
  | sum (args : List PosArithExpr) : PosArithExpr

namespace PosArithExpr
/-- Right-associated rounded product of a list of reals (`1` on `[]`, identity on `[x]`). -/
def flListProd (rnd : ℝ → ℝ) : List ℝ → ℝ
  | [] => 1 | [x] => x | x :: y :: rest => rnd (x * flListProd rnd (y :: rest))
@[simp, grind =] lemma flListProd_nil (rnd : ℝ → ℝ) : flListProd rnd [] = 1 := by rfl
@[simp, grind =] lemma flListProd_singleton (rnd : ℝ → ℝ) (x : ℝ) : flListProd rnd [x] = x := by rfl
@[simp, grind =] lemma flListProd_cons_cons (rnd : ℝ → ℝ) (x y : ℝ) (rest : List ℝ) :
    flListProd rnd (x :: y :: rest) = rnd (x * flListProd rnd (y :: rest)) := by rfl

/-- Balanced binary-tree rounded sum splitting at `xs.length / 2` (`0` on `[]`, identity on
`[x]`). -/
def flBalancedSum (rnd : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0 | [x] => x
  | x :: y :: rest =>
      let xs := x :: y :: rest
      rnd (flBalancedSum rnd (xs.take (xs.length / 2)) +
        flBalancedSum rnd (xs.drop (xs.length / 2)))
termination_by xs => xs.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega
@[simp, grind =] lemma flBalancedSum_nil (rnd : ℝ → ℝ) : flBalancedSum rnd [] = 0 := by
  rw [flBalancedSum]
@[simp, grind =] lemma flBalancedSum_singleton (rnd : ℝ → ℝ) (x : ℝ) :
    flBalancedSum rnd [x] = x := by rw [flBalancedSum]
@[simp, grind =] lemma flBalancedSum_cons_cons (rnd : ℝ → ℝ) (x y : ℝ) (rest : List ℝ) :
    flBalancedSum rnd (x :: y :: rest) =
      let xs := x :: y :: rest
      rnd (flBalancedSum rnd (xs.take (xs.length / 2)) +
        flBalancedSum rnd (xs.drop (xs.length / 2))) := by rw [flBalancedSum]

/-- Well-formedness: all constants are nonnegative and every `prod`/`sum` argument list is
nonempty. -/
def IsWellFormed : PosArithExpr → Prop
  | .const v => 0 ≤ v
  | .prod args | .sum args => args ≠ [] ∧ ∀ x : {ψ // ψ ∈ args}, x.1.IsWellFormed
termination_by ψ => sizeOf ψ
decreasing_by all_goals have := List.sizeOf_lt_of_mem x.2; simp; omega
@[simp, grind =] lemma isWellFormed_const (v : ℝ) : (const v).IsWellFormed ↔ 0 ≤ v := by
  rw [IsWellFormed]
@[simp, grind =] lemma isWellFormed_prod (args : List PosArithExpr) :
    (prod args).IsWellFormed ↔ args ≠ [] ∧ ∀ ψ ∈ args, ψ.IsWellFormed := by rw [IsWellFormed]; simp
@[simp, grind =] lemma isWellFormed_sum (args : List PosArithExpr) :
    (sum args).IsWellFormed ↔ args ≠ [] ∧ ∀ ψ ∈ args, ψ.IsWellFormed := by rw [IsWellFormed]; simp

/-- Exact real evaluation of a `PosArithExpr`. -/
def eval : PosArithExpr → ℝ
  | .const v => v
  | .prod args => (args.attach.map fun x ↦ x.1.eval).prod
  | .sum args => (args.attach.map fun x ↦ x.1.eval).sum
termination_by ψ => sizeOf ψ
decreasing_by all_goals have := List.sizeOf_lt_of_mem x.2; simp; omega
@[simp, grind =] lemma eval_const (v : ℝ) : (const v).eval = v := by rw [eval]
@[simp, grind =] lemma eval_prod (args : List PosArithExpr) :
    (prod args).eval = (args.map eval).prod := by rw [eval, map_attach_val]
@[simp, grind =] lemma eval_sum (args : List PosArithExpr) :
    (sum args).eval = (args.map eval).sum := by rw [eval, map_attach_val]

/-- Floating-point evaluation rounding constants, right-associated products, and balanced binary
tree sums via `rnd`. -/
def flEval (rnd : ℝ → ℝ) : PosArithExpr → ℝ
  | .const v => rnd v
  | .prod args => flListProd rnd (args.attach.map fun x ↦ x.1.flEval rnd)
  | .sum args => flBalancedSum rnd (args.attach.map fun x ↦ x.1.flEval rnd)
termination_by ψ => sizeOf ψ
decreasing_by all_goals have := List.sizeOf_lt_of_mem x.2; simp; omega
@[simp, grind =] lemma flEval_const (rnd : ℝ → ℝ) (v : ℝ) : (const v).flEval rnd = rnd v := by
  rw [flEval]
@[simp, grind =] lemma flEval_prod (rnd : ℝ → ℝ) (args : List PosArithExpr) :
    (prod args).flEval rnd = flListProd rnd (args.map (flEval rnd)) := by
  rw [flEval, map_attach_val]
@[simp, grind =] lemma flEval_sum (rnd : ℝ → ℝ) (args : List PosArithExpr) :
    (sum args).flEval rnd = flBalancedSum rnd (args.map (flEval rnd)) := by
  rw [flEval, map_attach_val]

/-- Unrepaired structural error-unit recurrence writing `⌈log₂(k - 1)⌉` on `k`-argument sums. -/
def paperErrorUnits : PosArithExpr → ℕ
  | .const _ => 1
  | .prod args => 2 * (args.length - 1) + (args.attach.map fun x ↦ x.1.paperErrorUnits).sum
  | .sum args =>
      Nat.clog 2 (args.length - 1) + (args.attach.map fun x ↦ x.1.paperErrorUnits).foldr max 0
termination_by ψ => sizeOf ψ
decreasing_by all_goals have := List.sizeOf_lt_of_mem x.2; simp; omega
@[simp, grind =] lemma paperErrorUnits_const (v : ℝ) : (const v).paperErrorUnits = 1 := by
  rw [paperErrorUnits]
@[simp, grind =] lemma paperErrorUnits_prod (args : List PosArithExpr) :
    (prod args).paperErrorUnits = 2 * (args.length - 1) + (args.map paperErrorUnits).sum := by
  rw [paperErrorUnits, map_attach_val]
@[simp, grind =] lemma paperErrorUnits_sum (args : List PosArithExpr) : (sum args).paperErrorUnits =
    Nat.clog 2 (args.length - 1) + (args.map paperErrorUnits).foldr max 0 := by
  rw [paperErrorUnits, map_attach_val]

/-- Exact multiplicative rounding-depth recurrence (`k - 1` on `prod`, `⌈log₂ k⌉` on `sum`). -/
def roundDepth : PosArithExpr → ℕ
  | .const _ => 1
  | .prod args => (args.length - 1) + (args.attach.map fun x ↦ x.1.roundDepth).sum
  | .sum args => Nat.clog 2 args.length + (args.attach.map fun x ↦ x.1.roundDepth).foldr max 0
termination_by ψ => sizeOf ψ
decreasing_by all_goals have := List.sizeOf_lt_of_mem x.2; simp; omega
@[simp, grind =] lemma roundDepth_const (v : ℝ) : (const v).roundDepth = 1 := by rw [roundDepth]
@[simp, grind =] lemma roundDepth_prod (args : List PosArithExpr) :
    (prod args).roundDepth = (args.length - 1) + (args.map roundDepth).sum := by
  rw [roundDepth, map_attach_val]
@[simp, grind =] lemma roundDepth_sum (args : List PosArithExpr) :
    (sum args).roundDepth = Nat.clog 2 args.length + (args.map roundDepth).foldr max 0 := by
  rw [roundDepth, map_attach_val]

/-- Repaired structural error-unit bound (`2 * (k - 1)` on `prod`, `2 * ⌈log₂ k⌉` on `sum`). -/
def repairedErrorUnits : PosArithExpr → ℕ
  | .const _ => 1
  | .prod args => 2 * (args.length - 1) + (args.attach.map fun x ↦ x.1.repairedErrorUnits).sum
  | .sum args =>
      2 * Nat.clog 2 args.length + (args.attach.map fun x ↦ x.1.repairedErrorUnits).foldr max 0
termination_by ψ => sizeOf ψ
decreasing_by all_goals have := List.sizeOf_lt_of_mem x.2; simp; omega
@[simp, grind =] lemma repairedErrorUnits_const (v : ℝ) : (const v).repairedErrorUnits = 1 := by
  rw [repairedErrorUnits]
@[simp, grind =] lemma repairedErrorUnits_prod (args : List PosArithExpr) :
    (prod args).repairedErrorUnits = 2 * (args.length - 1) + (args.map repairedErrorUnits).sum := by
  rw [repairedErrorUnits, map_attach_val]
@[simp, grind =] lemma repairedErrorUnits_sum (args : List PosArithExpr) :
    (sum args).repairedErrorUnits =
      2 * Nat.clog 2 args.length + (args.map repairedErrorUnits).foldr max 0 := by
  rw [repairedErrorUnits, map_attach_val]
end PosArithExpr

/-- Counterexample at `k = 2` (`p = 53`) to `PosArithExpr.paperErrorUnits`: for positive rationals
`q₁ = 1 - 2 ^ (-54)` and `q₂ = 2 ^ (-53) + 2 ^ (-60)`, `ψ = .sum [.const q₁, .const q₂]` has
`paperErrorUnits ψ = 1`, whereas
`approxError (ψ.flEval (rnBinade 53)) ψ.eval > 1 * unitRoundoff 53`. -/
theorem exists_sum_two_approxError_gt_paperErrorUnits :
    ∃ q₁ q₂ : ℚ,
      0 < q₁ ∧ 0 < q₂ ∧
      let ψ : PosArithExpr := .sum [.const (q₁ : ℝ), .const (q₂ : ℝ)]
      ψ.IsWellFormed ∧ ψ.paperErrorUnits = 1 ∧
        (ψ.paperErrorUnits : ℝ) * unitRoundoff 53 <
          approxError (ψ.flEval (rnBinade 53)) ψ.eval := by
  let q₁ : ℚ := 1 - (2 : ℚ) ^ (-54 : ℤ); let q₂ : ℚ := (2 : ℚ) ^ (-53 : ℤ) + (2 : ℚ) ^ (-60 : ℤ)
  let ψ : PosArithExpr := .sum [.const (q₁ : ℝ), .const (q₂ : ℝ)]
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; norm_num
  have hq₂_pos : 0 < q₂ := by dsimp [q₂]; norm_num
  have hwf : ψ.IsWellFormed := by
    simp [ψ, show (0 : ℝ) ≤ q₁ by exact_mod_cast hq₁_pos.le,
      show (0 : ℝ) ≤ q₂ by exact_mod_cast hq₂_pos.le]
  have hpe : ψ.paperErrorUnits = 1 := by simp [ψ]
  have hrn₁ : rnBinade 53 (q₁ : ℝ) = 1 := by
    have hq₁R_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
    have hexp : binadeExponent (q₁ : ℝ) = -1 := by
      rw [binadeExponent_eq_iff hq₁R_pos.ne', abs_of_pos hq₁R_pos]; dsimp [q₁]; push_cast; norm_num
    have hulp : binadeUlp 53 (q₁ : ℝ) = (2 : ℝ) ^ (-53 : ℤ) := by
      rw [binadeUlp_of_ne_zero 53 hq₁R_pos.ne', hexp]; norm_num
    have htie : |(q₁ : ℝ) / (2 : ℝ) ^ (-53 : ℤ) - ((2 ^ 53 : ℤ) : ℝ)| ≤ 1 / 2 := by
      dsimp [q₁]; push_cast; norm_num
    have heven : Even (2 ^ 53 : ℤ) := ⟨2 ^ 52, by norm_num⟩
    rw [rnBinade_of_ne_zero 53 hq₁R_pos.ne', hulp,
      roundEven_eq_of_even_of_abs_sub_le_half heven htie]; norm_num
  have hrn₂ : rnBinade 53 (q₂ : ℝ) = (q₂ : ℝ) := by
    refine rnBinade_eq_self_of_isBinaryFloat (by omega) ((isBinaryFloat_iff 53 _).mpr ?_)
    exact Or.inr ⟨-53, (2 ^ 7 + 1) * 2 ^ 45, by norm_num, by norm_num,
      by dsimp [q₂]; push_cast; norm_num⟩
  have hfl : ψ.flEval (rnBinade 53) = 1 + (2 : ℝ) ^ (-52 : ℤ) := by
    simp only [ψ, PosArithExpr.flEval_sum, List.map_cons, List.map_nil, PosArithExpr.flEval_const,
      hrn₁, hrn₂, PosArithExpr.flBalancedSum_cons_cons, List.length_cons, List.length_nil,
      show (2 : ℕ) / 2 = 1 from rfl, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, PosArithExpr.flBalancedSum_singleton]
    exact rnBinade53_one_add_eq_one_add_machineEps
      (by rw [unitRoundoff_def]; dsimp [q₂]; push_cast; norm_num)
      (by rw [machineEps_def]; dsimp [q₂]; push_cast; norm_num)
  have hev : ψ.eval = (q₁ : ℝ) + (q₂ : ℝ) := by simp [ψ]
  have hev_pos : 0 < ψ.eval := by rw [hev]; dsimp [q₁, q₂]; push_cast; norm_num
  have hstrict : (ψ.paperErrorUnits : ℝ) * unitRoundoff 53 <
      approxError (ψ.flEval (rnBinade 53)) ψ.eval := by
    rw [hpe, Nat.cast_one, one_mul, hfl, approxError_of_ne_zero hev_pos.ne',
      abs_of_pos hev_pos, lt_div_iff₀ hev_pos]
    have hlt : unitRoundoff 53 * ψ.eval < 1 + (2 : ℝ) ^ (-52 : ℤ) - ψ.eval := by
      rw [unitRoundoff_def, hev]; dsimp [q₁, q₂]; push_cast; norm_num
    exact lt_of_lt_of_le hlt (le_abs_self _)
  exact ⟨q₁, q₂, hq₁_pos, hq₂_pos, hwf, hpe, hstrict⟩

private lemma hasRoundDepth_flListProd {α : Type*} {ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1) (d : α → ℕ) (fHat f : α → ℝ) :
    ∀ {xs : List α}, xs ≠ [] → (∀ a ∈ xs, HasRoundDepth ε (d a) (fHat a) (f a)) →
      HasRoundDepth ε ((xs.length - 1) + (xs.map d).sum)
        (PosArithExpr.flListProd rnd (xs.map fHat)) (xs.map f).prod
  | [], hne, _ => absurd rfl hne
  | [a], _, h => by simpa using h a List.mem_cons_self
  | a :: b :: rest, _, h => by
    have h₁ := h a List.mem_cons_self
    have htl := hasRoundDepth_flListProd hrnd hε1 d fHat f (List.cons_ne_nil b rest)
      (fun c hc ↦ h c (List.mem_cons_of_mem a hc))
    exact (h₁.rnd_mul hrnd hε1 htl).mono hrnd.eps_nonneg hε1.le (by simp; omega)

private lemma hasRoundDepth_flBalancedSum {α : Type*} {ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1) (M : ℕ) (fHat f : α → ℝ) :
    ∀ (n : ℕ) {xs : List α}, xs.length = n → 1 ≤ n →
      (∀ a ∈ xs, HasRoundDepth ε M (fHat a) (f a)) →
      HasRoundDepth ε (Nat.clog 2 n + M)
        (PosArithExpr.flBalancedSum rnd (xs.map fHat)) (xs.map f).sum := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen hn1 h
    match xs with
    | [] => simp at hlen; omega
    | [a] => subst hlen; simpa using h a List.mem_cons_self
    | a :: b :: rest =>
      set as := a :: b :: rest
      have hn2 : 2 ≤ n := by subst hlen; simp [as]
      have hl := ih (n / 2) (by omega) (xs := as.take (n / 2))
        (by simp [hlen]; omega) (by omega) (fun c hc ↦ h c (List.mem_of_mem_take hc))
      have hr := ih (n - n / 2) (by omega) (xs := as.drop (n / 2))
        (by simp [hlen]) (by omega) (fun c hc ↦ h c (List.mem_of_mem_drop hc))
      have hclog : max (Nat.clog 2 (n / 2) + M) (Nat.clog 2 (n - n / 2) + M) + 1 ≤
          Nat.clog 2 n + M := by
        have hstep : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 :=
          Nat.clog_of_two_le (by norm_num) hn2
        have h1 : Nat.clog 2 (n / 2) ≤ Nat.clog 2 ((n + 1) / 2) := Nat.clog_mono_right 2 (by omega)
        rw [show n - n / 2 = (n + 1) / 2 by omega, hstep]; omega
      rw [List.map_cons, List.map_cons, PosArithExpr.flBalancedSum_cons_cons]
      have hmlen : (fHat a :: fHat b :: rest.map fHat).length = n := by simpa [as] using hlen
      have htake : (fHat a :: fHat b :: rest.map fHat).take (n / 2) =
          (as.take (n / 2)).map fHat := (List.map_take (l := as)).symm
      have hdrop : (fHat a :: fHat b :: rest.map fHat).drop (n / 2) =
          (as.drop (n / 2)).map fHat := (List.map_drop (l := as)).symm
      have hsum : (as.map f).sum =
          ((as.take (n / 2)).map f).sum + ((as.drop (n / 2)).map f).sum := by
        rw [List.map_take, List.map_drop, List.sum_take_add_sum_drop]
      dsimp only; rw [hmlen, htake, hdrop, hsum]
      exact (hl.rnd_add hrnd hε1 hr).mono hrnd.eps_nonneg hε1.le hclog

private lemma le_foldr_max_of_mem {α : Type*} (f : α → ℕ) :
    ∀ {xs : List α} {a : α}, a ∈ xs → f a ≤ (xs.map f).foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | _ :: tl, _, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max_of_mem f htl) (le_max_right _ _)

private lemma exists_mem_foldr_max_eq {α : Type*} (f : α → ℕ) :
    ∀ {xs : List α}, xs ≠ [] → ∃ a ∈ xs, (xs.map f).foldr max 0 = f a
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, List.mem_cons_self, Nat.max_zero (f a)⟩
  | a :: b :: tl, _ => by
    obtain ⟨c, hc, heq⟩ := exists_mem_foldr_max_eq f (List.cons_ne_nil b tl)
    rw [List.map_cons, List.foldr_cons, heq]
    rcases max_choice (f a) (f c) with hm | hm
    · exact ⟨a, List.mem_cons_self, hm⟩
    · exact ⟨c, List.mem_cons_of_mem a hc, hm⟩

/-- Every well-formed `PosArithExpr` evaluated via `flEval rnd` (`IsValidRounding ε rnd`, `ε < 1`)
satisfies `HasRoundDepth ε ψ.roundDepth (ψ.flEval rnd) ψ.eval`. -/
theorem hasRoundDepth_flEval {ψ : PosArithExpr} (hwf : ψ.IsWellFormed)
    {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1) :
    HasRoundDepth ε ψ.roundDepth (ψ.flEval rnd) ψ.eval := by
  match ψ with
  | .const v =>
    rw [PosArithExpr.isWellFormed_const] at hwf; simpa using hrnd.hasRoundDepth_one hε1 hwf
  | .prod args =>
    rw [PosArithExpr.isWellFormed_prod] at hwf; obtain ⟨hne, hall⟩ := hwf
    have ih : ∀ χ ∈ args, HasRoundDepth ε χ.roundDepth (χ.flEval rnd) χ.eval :=
      fun χ hχ ↦ hasRoundDepth_flEval (hall χ hχ) hrnd hε1
    simpa using hasRoundDepth_flListProd hrnd hε1 PosArithExpr.roundDepth
      (PosArithExpr.flEval rnd) PosArithExpr.eval hne ih
  | .sum args =>
    rw [PosArithExpr.isWellFormed_sum] at hwf; obtain ⟨hne, hall⟩ := hwf
    set M := (args.map PosArithExpr.roundDepth).foldr max 0
    have ih : ∀ χ ∈ args, HasRoundDepth ε M (χ.flEval rnd) χ.eval :=
      fun χ hχ ↦ (hasRoundDepth_flEval (hall χ hχ) hrnd hε1).mono
        hrnd.eps_nonneg hε1.le (le_foldr_max_of_mem PosArithExpr.roundDepth hχ)
    simpa using hasRoundDepth_flBalancedSum hrnd hε1 M
      (PosArithExpr.flEval rnd) PosArithExpr.eval args.length rfl
      (List.length_pos_of_ne_nil hne) ih
termination_by sizeOf ψ
decreasing_by all_goals have := List.sizeOf_lt_of_mem hχ; simp; omega

private lemma three_mul_sum_le {α : Type*} (d e : α → ℕ) :
    ∀ {xs : List α}, (∀ a ∈ xs, 3 * d a - 1 ≤ 2 * e a) →
      3 * (xs.map d).sum ≤ 2 * (xs.map e).sum + xs.length
  | [], _ => by simp
  | a :: tl, h => by
    have ha := h a List.mem_cons_self
    have htl := three_mul_sum_le d e (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private lemma roundDepth_repaired_bound {ψ : PosArithExpr} (hwf : ψ.IsWellFormed) :
    1 ≤ ψ.roundDepth ∧ 1 ≤ ψ.repairedErrorUnits ∧
      3 * ψ.roundDepth - 1 ≤ 2 * ψ.repairedErrorUnits := by
  match ψ with
  | .const _ => simp
  | .prod args =>
    rw [PosArithExpr.isWellFormed_prod] at hwf; obtain ⟨hne, hall⟩ := hwf
    have ih : ∀ χ ∈ args, 1 ≤ χ.roundDepth ∧ 1 ≤ χ.repairedErrorUnits ∧
        3 * χ.roundDepth - 1 ≤ 2 * χ.repairedErrorUnits :=
      fun χ hχ ↦ roundDepth_repaired_bound (hall χ hχ)
    match args, hne with
    | a :: tl, _ =>
      obtain ⟨hda1, hea1, _⟩ := ih a List.mem_cons_self
      have hsum := three_mul_sum_le PosArithExpr.roundDepth PosArithExpr.repairedErrorUnits
        (fun χ hχ ↦ (ih χ hχ).2.2)
      simp only [PosArithExpr.roundDepth_prod, PosArithExpr.repairedErrorUnits_prod,
        List.map_cons, List.sum_cons, List.length_cons] at hsum ⊢
      exact ⟨by omega, by omega, by omega⟩
  | .sum args =>
    rw [PosArithExpr.isWellFormed_sum] at hwf; obtain ⟨hne, hall⟩ := hwf
    have ih : ∀ χ ∈ args, 1 ≤ χ.roundDepth ∧ 1 ≤ χ.repairedErrorUnits ∧
        3 * χ.roundDepth - 1 ≤ 2 * χ.repairedErrorUnits :=
      fun χ hχ ↦ roundDepth_repaired_bound (hall χ hχ)
    obtain ⟨a, ha, hmax⟩ := exists_mem_foldr_max_eq PosArithExpr.roundDepth hne
    have hea := le_foldr_max_of_mem PosArithExpr.repairedErrorUnits ha
    obtain ⟨hda1, hea1, hrel⟩ := ih a ha
    simp only [PosArithExpr.roundDepth_sum, PosArithExpr.repairedErrorUnits_sum, hmax]
    exact ⟨by omega, by omega, by omega⟩
termination_by sizeOf ψ
decreasing_by all_goals have := List.sizeOf_lt_of_mem hχ; simp; omega

/-- Repaired structural error bound for `PosArithExpr`: if `1 ≤ p` and
`2 * log₂ ψ.repairedErrorUnits ≤ p`, then
`approxError (ψ.flEval (rnBinade p)) ψ.eval ≤ ψ.repairedErrorUnits * unitRoundoff p`. -/
theorem approxError_flEval_le_repairedErrorUnits {ψ : PosArithExpr} (hwf : ψ.IsWellFormed)
    {p : ℕ} (hp : 1 ≤ p) (he_log : 2 * Real.logb 2 (ψ.repairedErrorUnits : ℝ) ≤ (p : ℝ)) :
    approxError (ψ.flEval (rnBinade p)) ψ.eval ≤ (ψ.repairedErrorUnits : ℝ) * unitRoundoff p := by
  obtain ⟨hm1, he1, hrel⟩ := roundDepth_repaired_bound hwf
  set m := ψ.roundDepth; set e := ψ.repairedErrorUnits; set u := unitRoundoff p
  have hu_pos : 0 < u := unitRoundoff_pos p; have hu1 : u < 1 := unitRoundoff_lt_one hp
  have hd : HasRoundDepth u m (ψ.flEval (rnBinade p)) ψ.eval :=
    hasRoundDepth_flEval hwf (isValidRounding_rnBinade p) hu1
  rcases hm1.eq_or_lt with hm_eq1 | hm_gt1
  · rw [← hm_eq1] at hd
    obtain ⟨hd0, hdz, hdlo, hdhi⟩ := (hasRoundDepth_iff _ _ _ _).mp hd
    rw [approxError_le_iff_of_nonneg hd0 (by positivity) hdz]
    have heR : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have hlo : (1 - (e : ℝ) * u) * ψ.eval ≤ (1 - u) * ψ.eval :=
      mul_le_mul_of_nonneg_right (by nlinarith) hd0
    have hhi : (1 + u) * ψ.eval ≤ (1 + (e : ℝ) * u) * ψ.eval :=
      mul_le_mul_of_nonneg_right (by nlinarith) hd0
    exact ⟨le_trans hlo (by simpa using hdlo), le_trans (by simpa using hdhi) hhi⟩
  · have hm2 : 2 ≤ m := hm_gt1; have he3 : 3 ≤ e := by omega
    have he_pos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have he_sq_u : (e : ℝ) ^ 2 * u ≤ 1 := by
      have hlog : Real.logb 2 ((e : ℝ) ^ 2) ≤ (p : ℝ) := by rw [Real.logb_pow]; push_cast; linarith
      have hrpow := (Real.logb_le_iff_le_rpow (by norm_num) (pow_pos he_pos 2)).mp hlog
      rw [Real.rpow_natCast] at hrpow
      have hmul := mul_le_mul_of_nonneg_right hrpow hu_pos.le
      have h2u : (2 : ℝ) ^ p * u = 1 := by
        dsimp [u]; rw [unitRoundoff_def, ← zpow_natCast, ← zpow_add₀ (by norm_num),
          add_neg_cancel, zpow_zero]
      rwa [h2u] at hmul
    have hme_le : (m : ℝ) * ((e : ℝ) + 1) ≤ (e : ℝ) ^ 2 := by
      have hnat : m * (e + 1) ≤ e ^ 2 := by
        by_cases he4 : 4 ≤ e
        · have h3m : 3 * m ≤ 2 * e + 1 := by omega
          have h3 : 3 * (m * (e + 1)) ≤ (2 * e + 1) * (e + 1) := by nlinarith
          have hsq : (2 * e + 1) * (e + 1) ≤ 3 * e ^ 2 := by
            have := Nat.mul_le_mul_right e he4; nlinarith
          omega
        · rw [show e = 3 by omega, show m = 2 by omega]; norm_num
      exact_mod_cast hnat
    have hm_lt_e : (m : ℝ) < (e : ℝ) := by exact_mod_cast (show m < e by omega)
    have heR : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have hmu_lt1 : (m : ℝ) * u < 1 := by nlinarith [sq_nonneg ((e : ℝ) - 1)]
    refine le_trans (hd.approxError_le_div hu_pos.le hmu_lt1) ?_
    rw [div_le_iff₀ (sub_pos.mpr hmu_lt1)]
    have hmeu : (m : ℝ) * (e : ℝ) * u ≤ (e : ℝ) - (m : ℝ) := by
      have h1 : (m : ℝ) * (e : ℝ) ≤ (e : ℝ) ^ 2 * ((e : ℝ) - (m : ℝ)) := by nlinarith
      calc (m : ℝ) * (e : ℝ) * u
          ≤ (e : ℝ) ^ 2 * ((e : ℝ) - (m : ℝ)) * u := mul_le_mul_of_nonneg_right h1 hu_pos.le
        _ = ((e : ℝ) - (m : ℝ)) * ((e : ℝ) ^ 2 * u) := by ring
        _ ≤ ((e : ℝ) - (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left he_sq_u (by linarith)
        _ = (e : ℝ) - (m : ℝ) := mul_one _
    nlinarith

/-- Decimal digit-precision selection for `PosArithExpr`: if `1 ≤ p`,
`2 * log₂ ψ.repairedErrorUnits ≤ p`, and `D * log₂ 10 + log₂ ψ.repairedErrorUnits ≤ p`, then
`ψ.flEval (rnBinade p)` achieves at least `D` decimal digits of precision. -/
theorem decimalPrecision_flEval_ge {ψ : PosArithExpr} (hwf : ψ.IsWellFormed)
    {p : ℕ} (hp : 1 ≤ p) {D : ℝ}
    (he_lin : 2 * Real.logb 2 (ψ.repairedErrorUnits : ℝ) ≤ (p : ℝ))
    (he_rnd : D * Real.logb 2 10 + Real.logb 2 (ψ.repairedErrorUnits : ℝ) ≤ (p : ℝ)) :
    (D : EReal) ≤ decimalPrecision (ψ.flEval (rnBinade p)) ψ.eval := by
  obtain ⟨_, he1, _⟩ := roundDepth_repaired_bound hwf
  have he_pos : (0 : ℝ) < ψ.repairedErrorUnits := by exact_mod_cast he1
  have herr := approxError_flEval_le_repairedErrorUnits hwf hp he_lin
  have hlog : -Real.logb 10 ((ψ.repairedErrorUnits : ℝ) * unitRoundoff p) =
      (p : ℝ) * Real.logb 10 2 - Real.logb 10 (ψ.repairedErrorUnits : ℝ) := by
    simpa using neg_logb_ten_const_mul_unitRoundoff zero_lt_one he_pos p
  refine le_trans (EReal.coe_le_coe ?_)
    (hlog ▸ le_decimalPrecision_of_approxError_le (mul_pos he_pos (unitRoundoff_pos p)) herr)
  have h10_pos : (0 : ℝ) < Real.logb 10 2 := lt_trans (by norm_num) logb_ten_two_gt
  have hm := mul_le_mul_of_nonneg_right he_rnd h10_pos.le
  rw [add_mul, mul_assoc, logb_two_mul_logb_ten_two, Real.logb_self_eq_one (by norm_num),
    mul_one, logb_two_mul_logb_ten_two] at hm
  linarith

end Papers.arxiv_2508_06264
