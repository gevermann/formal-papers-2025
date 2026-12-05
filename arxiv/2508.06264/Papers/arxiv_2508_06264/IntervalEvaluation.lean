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

public import PaperLib.NumericalAnalysis.FloatingPoint.DirectedRoundingExt
public import Papers.arxiv_2508_06264.CancellationBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Floating-Point Rounding and Outward-Rounded Interval WMC (`arXiv:2508.06264v1`)

Formalizes outward-rounded binary floating-point interval arithmetic and interval weighted model
counting (lines 304–316 and `\label{sect:interval}`, lines 1216–1308) of Randal E. Bryant,
*Numerical Considerations in Weighted Model Counting* (`arXiv:2508.06264v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2508_06264.roundDownBinade_le_rnBinade`,
  `Papers.arxiv_2508_06264.rnBinade_le_roundUpBinade`,
  `Papers.arxiv_2508_06264.isGreatest_roundDownBinade`,
  `Papers.arxiv_2508_06264.isLeast_roundUpBinade`.
- `Papers.arxiv_2508_06264.IsBinaryFloatInterval`, `Papers.arxiv_2508_06264.flIntervalOfReal`,
  `Papers.arxiv_2508_06264.flIntervalAdd`, `Papers.arxiv_2508_06264.flIntervalMul`,
  `Papers.arxiv_2508_06264.intervalArithEval`, `Papers.arxiv_2508_06264.flIntervalFinsetProd`.
- `Papers.arxiv_2508_06264.intervalDirectWMC`, `Papers.arxiv_2508_06264.intervalCombinedWMC`,
  `Papers.arxiv_2508_06264.mem_intervalCombinedWMC`,
  `Papers.arxiv_2508_06264.intervalDecimalPrecision_intervalCombinedWMC_le_decimalPrecision`,
  `Papers.arxiv_2508_06264.intervalDecimalPrecision_tauFormula_eq_zero`,
  `Papers.arxiv_2508_06264.mem_zero_intervalDirectWMC_tauFormula_five`,
  `Papers.arxiv_2508_06264.exists_pessimistic_interval_wmc`.

## Source correspondence

- `wmc-arxiv.tex` (`arXiv:2508.06264v1`), lines 304–316 and
  `\label{sect:interval}` (`\label{fig:mpfi}`, lines 1216–1308).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_06264

open BooleanCircuit FloatingPoint NumericalAnalysis

private lemma logb_two_ten_gt : (93 : ℝ) / 28 < Real.logb 2 10 := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 28), mul_comm,
    show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, ← Real.logb_pow,
    Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
  norm_num

/-! ### Directed binary floating-point rounding bridges (`roundDownBinade`, `roundUpBinade`) -/

private lemma floor_le_roundEven (t : ℝ) : ⌊t⌋ ≤ roundEven t := by
  rw [roundEven_def]; split_ifs <;> omega

/-- Round-down never exceeds round-to-nearest-even: `roundDownBinade p x ≤ rnBinade p x`. -/
theorem roundDownBinade_le_rnBinade (p : ℕ) (x : ℝ) : roundDownBinade p x ≤ rnBinade p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [roundDownBinade_of_ne_zero p hx, rnBinade_of_ne_zero p hx]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast floor_le_roundEven _)
      (binadeUlp_pos p hx).le

/-- Round-to-nearest-even never exceeds round-up: `rnBinade p x ≤ roundUpBinade p x`. -/
theorem rnBinade_le_roundUpBinade (p : ℕ) (x : ℝ) : rnBinade p x ≤ roundUpBinade p x := by
  have h := roundDownBinade_le_rnBinade p (-x)
  rw [roundDownBinade_neg, rnBinade_neg] at h
  linarith

/-- Extremal characterization: `roundDownBinade p x` (`1 ≤ p`) is the greatest precision-`p`
binary float at most `x`. -/
theorem isGreatest_roundDownBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsGreatest {y : ℝ | IsBinaryFloat p y ∧ y ≤ x} (roundDownBinade p x) :=
  ⟨⟨isBinaryFloat_roundDownBinade hp x, roundDownBinade_le p x⟩,
    fun _ ⟨hy, hyx⟩ ↦
      roundDownBinade_eq_self_of_isBinaryFloat hp hy ▸ roundDownBinade_mono hp hyx⟩

/-- Extremal characterization: `roundUpBinade p x` (`1 ≤ p`) is the least precision-`p`
binary float at least `x`. -/
theorem isLeast_roundUpBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsLeast {y : ℝ | IsBinaryFloat p y ∧ x ≤ y} (roundUpBinade p x) :=
  ⟨⟨isBinaryFloat_roundUpBinade hp x, le_roundUpBinade p x⟩,
    fun _ ⟨hy, hxy⟩ ↦
      roundUpBinade_eq_self_of_isBinaryFloat hp hy ▸ roundUpBinade_mono hp hxy⟩

/-! ### Outward-rounded floating-point interval arithmetic and interval WMC -/

/-- Predicate asserting that both endpoints of `I` belong to the radix-2 precision-`p` grid. -/
def IsBinaryFloatInterval (p : ℕ) (I : RealInterval) : Prop :=
  IsBinaryFloat p I.lo ∧ IsBinaryFloat p I.hi
theorem isBinaryFloatInterval_def (p : ℕ) (I : RealInterval) :
    IsBinaryFloatInterval p I = (IsBinaryFloat p I.lo ∧ IsBinaryFloat p I.hi) := by rfl
@[simp, grind =] theorem isBinaryFloatInterval_iff (p : ℕ) (I : RealInterval) :
    IsBinaryFloatInterval p I ↔ IsBinaryFloat p I.lo ∧ IsBinaryFloat p I.hi := by rfl

/-- Outward-rounded precision-`p` interval `[roundDownBinade p v, roundUpBinade p v]` enclosing
`v : ℝ`. -/
noncomputable def flIntervalOfReal (p : ℕ) (v : ℝ) : RealInterval :=
  ⟨roundDownBinade p v, roundUpBinade p v, roundDownBinade_le_roundUpBinade p v⟩
theorem flIntervalOfReal_def (p : ℕ) (v : ℝ) : flIntervalOfReal p v =
    ⟨roundDownBinade p v, roundUpBinade p v, roundDownBinade_le_roundUpBinade p v⟩ := by rfl
@[simp, grind =] lemma flIntervalOfReal_lo (p : ℕ) (v : ℝ) :
    (flIntervalOfReal p v).lo = roundDownBinade p v := by rfl
@[simp, grind =] lemma flIntervalOfReal_hi (p : ℕ) (v : ℝ) :
    (flIntervalOfReal p v).hi = roundUpBinade p v := by rfl

/-- `flIntervalOfReal p v` has precision-`p` binary float endpoints whenever `1 ≤ p`. -/
theorem isBinaryFloatInterval_flIntervalOfReal {p : ℕ} (hp : 1 ≤ p) (v : ℝ) :
    IsBinaryFloatInterval p (flIntervalOfReal p v) :=
  ⟨isBinaryFloat_roundDownBinade hp v, isBinaryFloat_roundUpBinade hp v⟩

/-- `flIntervalOfReal p v` encloses `v`. -/
theorem mem_flIntervalOfReal (p : ℕ) (v : ℝ) : (flIntervalOfReal p v).mem v :=
  ⟨roundDownBinade_le p v, le_roundUpBinade p v⟩

/-- Outward-rounded precision-`p` floating-point interval addition. -/
noncomputable def flIntervalAdd (p : ℕ) (I J : RealInterval) : RealInterval :=
  ⟨roundDownBinade p (I.add J).lo, roundUpBinade p (I.add J).hi,
    le_trans (roundDownBinade_le p _) (le_trans (I.add J).le (le_roundUpBinade p _))⟩
theorem flIntervalAdd_def (p : ℕ) (I J : RealInterval) : flIntervalAdd p I J =
    ⟨roundDownBinade p (I.add J).lo, roundUpBinade p (I.add J).hi,
      le_trans (roundDownBinade_le p _) (le_trans (I.add J).le (le_roundUpBinade p _))⟩ := by rfl
@[simp, grind =] lemma flIntervalAdd_lo (p : ℕ) (I J : RealInterval) :
    (flIntervalAdd p I J).lo = roundDownBinade p (I.add J).lo := by rfl
@[simp, grind =] lemma flIntervalAdd_hi (p : ℕ) (I J : RealInterval) :
    (flIntervalAdd p I J).hi = roundUpBinade p (I.add J).hi := by rfl

/-- `flIntervalAdd p I J` has precision-`p` binary float endpoints whenever `1 ≤ p`. -/
theorem isBinaryFloatInterval_flIntervalAdd {p : ℕ} (hp : 1 ≤ p) (I J : RealInterval) :
    IsBinaryFloatInterval p (flIntervalAdd p I J) :=
  ⟨isBinaryFloat_roundDownBinade hp _, isBinaryFloat_roundUpBinade hp _⟩

/-- Enclosure soundness of outward-rounded interval addition. -/
theorem mem_flIntervalAdd (p : ℕ) {I J : RealInterval} {x y : ℝ}
    (hx : I.mem x) (hy : J.mem y) : (flIntervalAdd p I J).mem (x + y) := by
  have h := (RealInterval.mem_def _ _).mp (RealInterval.mem_add hx hy)
  exact ⟨le_trans (roundDownBinade_le p _) h.1, le_trans h.2 (le_roundUpBinade p _)⟩

/-- Outward-rounded precision-`p` floating-point interval multiplication. -/
noncomputable def flIntervalMul (p : ℕ) (I J : RealInterval) : RealInterval :=
  ⟨roundDownBinade p (I.mul J).lo, roundUpBinade p (I.mul J).hi,
    le_trans (roundDownBinade_le p _) (le_trans (I.mul J).le (le_roundUpBinade p _))⟩
theorem flIntervalMul_def (p : ℕ) (I J : RealInterval) : flIntervalMul p I J =
    ⟨roundDownBinade p (I.mul J).lo, roundUpBinade p (I.mul J).hi,
      le_trans (roundDownBinade_le p _) (le_trans (I.mul J).le (le_roundUpBinade p _))⟩ := by rfl
@[simp, grind =] lemma flIntervalMul_lo (p : ℕ) (I J : RealInterval) :
    (flIntervalMul p I J).lo = roundDownBinade p (I.mul J).lo := by rfl
@[simp, grind =] lemma flIntervalMul_hi (p : ℕ) (I J : RealInterval) :
    (flIntervalMul p I J).hi = roundUpBinade p (I.mul J).hi := by rfl

/-- `flIntervalMul p I J` has precision-`p` binary float endpoints whenever `1 ≤ p`. -/
theorem isBinaryFloatInterval_flIntervalMul {p : ℕ} (hp : 1 ≤ p) (I J : RealInterval) :
    IsBinaryFloatInterval p (flIntervalMul p I J) :=
  ⟨isBinaryFloat_roundDownBinade hp _, isBinaryFloat_roundUpBinade hp _⟩

/-- Enclosure soundness of outward-rounded interval multiplication. -/
theorem mem_flIntervalMul (p : ℕ) {I J : RealInterval} {x y : ℝ}
    (hx : I.mem x) (hy : J.mem y) : (flIntervalMul p I J).mem (x * y) := by
  have h := (RealInterval.mem_def _ _).mp (RealInterval.mem_mul hx hy)
  exact ⟨le_trans (roundDownBinade_le p _) h.1, le_trans h.2 (le_roundUpBinade p _)⟩

/-- Bottom-up outward-rounded precision-`p` interval evaluation of an `NNFFormula`. -/
noncomputable def intervalArithEval {X : Type*} (p : ℕ) (W : Literal X → ℝ) :
    NNFFormula X → RealInterval
  | .const false => flIntervalOfReal p 0
  | .const true => flIntervalOfReal p 1
  | .posVar x => flIntervalOfReal p (W (.pos x))
  | .negVar x => flIntervalOfReal p (W (.neg x))
  | .inf φ₁ φ₂ => flIntervalMul p (intervalArithEval p W φ₁) (intervalArithEval p W φ₂)
  | .sup φ₁ φ₂ => flIntervalAdd p (intervalArithEval p W φ₁) (intervalArithEval p W φ₂)
theorem intervalArithEval_def {X : Type*} (p : ℕ) (W : Literal X → ℝ) (φ : NNFFormula X) :
    intervalArithEval p W φ = match φ with
      | .const false => flIntervalOfReal p 0 | .const true => flIntervalOfReal p 1
      | .posVar x => flIntervalOfReal p (W (.pos x)) | .negVar x => flIntervalOfReal p (W (.neg x))
      | .inf φ₁ φ₂ => flIntervalMul p (intervalArithEval p W φ₁) (intervalArithEval p W φ₂)
      | .sup φ₁ φ₂ => flIntervalAdd p (intervalArithEval p W φ₁) (intervalArithEval p W φ₂) := by
  cases φ with | const b => cases b <;> rfl | _ => rfl
@[simp, grind =] lemma intervalArithEval_const_false {X : Type*} (p : ℕ) (W : Literal X → ℝ) :
    intervalArithEval p W (.const false) = flIntervalOfReal p 0 := by rfl
@[simp, grind =] lemma intervalArithEval_const_true {X : Type*} (p : ℕ) (W : Literal X → ℝ) :
    intervalArithEval p W (.const true) = flIntervalOfReal p 1 := by rfl
@[simp, grind =] lemma intervalArithEval_posVar {X : Type*} (p : ℕ) (W : Literal X → ℝ) (x : X) :
    intervalArithEval p W (.posVar x) = flIntervalOfReal p (W (.pos x)) := by rfl
@[simp, grind =] lemma intervalArithEval_negVar {X : Type*} (p : ℕ) (W : Literal X → ℝ) (x : X) :
    intervalArithEval p W (.negVar x) = flIntervalOfReal p (W (.neg x)) := by rfl
@[simp, grind =] lemma intervalArithEval_inf {X : Type*} (p : ℕ) (W : Literal X → ℝ)
    (φ₁ φ₂ : NNFFormula X) : intervalArithEval p W (.inf φ₁ φ₂) =
      flIntervalMul p (intervalArithEval p W φ₁) (intervalArithEval p W φ₂) := by rfl
@[simp, grind =] lemma intervalArithEval_sup {X : Type*} (p : ℕ) (W : Literal X → ℝ)
    (φ₁ φ₂ : NNFFormula X) : intervalArithEval p W (.sup φ₁ φ₂) =
      flIntervalAdd p (intervalArithEval p W φ₁) (intervalArithEval p W φ₂) := by rfl

/-- `intervalArithEval p W φ` produces precision-`p` floating-point endpoints whenever `1 ≤ p`. -/
theorem isBinaryFloatInterval_intervalArithEval {X : Type*} {p : ℕ} (hp : 1 ≤ p)
    (W : Literal X → ℝ) (φ : NNFFormula X) :
    IsBinaryFloatInterval p (intervalArithEval p W φ) := by
  induction φ with
  | const b => cases b <;> exact isBinaryFloatInterval_flIntervalOfReal hp _
  | posVar _ | negVar _ => exact isBinaryFloatInterval_flIntervalOfReal hp _
  | inf _ _ _ _ => exact isBinaryFloatInterval_flIntervalMul hp _ _
  | sup _ _ _ _ => exact isBinaryFloatInterval_flIntervalAdd hp _ _

/-- `intervalArithEval p W φ` encloses the exact arithmetic evaluation `arithEval W φ`. -/
theorem mem_intervalArithEval {X : Type*} (p : ℕ) (W : Literal X → ℝ) (φ : NNFFormula X) :
    (intervalArithEval p W φ).mem (arithEval W φ) := by
  induction φ with
  | const b =>
    cases b
    · rw [intervalArithEval_const_false, arithEval_const_false]; exact mem_flIntervalOfReal p 0
    · rw [intervalArithEval_const_true, arithEval_const_true]; exact mem_flIntervalOfReal p 1
  | posVar _ => rw [intervalArithEval_posVar, arithEval_posVar]; exact mem_flIntervalOfReal p _
  | negVar _ => rw [intervalArithEval_negVar, arithEval_negVar]; exact mem_flIntervalOfReal p _
  | inf _ _ ih₁ ih₂ => rw [intervalArithEval_inf, arithEval_inf]; exact mem_flIntervalMul p ih₁ ih₂
  | sup _ _ ih₁ ih₂ => rw [intervalArithEval_sup, arithEval_sup]; exact mem_flIntervalAdd p ih₁ ih₂

/-- `intervalArithEval p W φ` (`1 ≤ p`) also encloses the round-to-nearest-even floating-point
evaluation `flArithEval (rnBinade p) W φ` on every NNF formula. -/
theorem mem_intervalArithEval_flArithEval {X : Type*} {p : ℕ} (hp : 1 ≤ p)
    (W : Literal X → ℝ) (φ : NNFFormula X) :
    (intervalArithEval p W φ).mem (flArithEval (rnBinade p) W φ) := by
  induction φ with
  | const b =>
    cases b
    · rw [intervalArithEval_const_false, flArithEval_const_false]; exact mem_flIntervalOfReal p 0
    · rw [intervalArithEval_const_true, flArithEval_const_true]; exact mem_flIntervalOfReal p 1
  | posVar _ =>
    rw [intervalArithEval_posVar, flArithEval_posVar, RealInterval.mem_def]
    exact ⟨roundDownBinade_le_rnBinade p _, rnBinade_le_roundUpBinade p _⟩
  | negVar _ =>
    rw [intervalArithEval_negVar, flArithEval_negVar, RealInterval.mem_def]
    exact ⟨roundDownBinade_le_rnBinade p _, rnBinade_le_roundUpBinade p _⟩
  | inf _ _ ih₁ ih₂ =>
    have hm := (RealInterval.mem_def _ _).mp (RealInterval.mem_mul ih₁ ih₂)
    rw [intervalArithEval_inf, flArithEval_inf, RealInterval.mem_def, flIntervalMul_lo,
      flIntervalMul_hi]
    exact ⟨(roundDownBinade_le_rnBinade p _).trans (rnBinade_mono hp hm.1),
      (rnBinade_mono hp hm.2).trans (rnBinade_le_roundUpBinade p _)⟩
  | sup _ _ ih₁ ih₂ =>
    have ha := (RealInterval.mem_def _ _).mp (RealInterval.mem_add ih₁ ih₂)
    rw [intervalArithEval_sup, flArithEval_sup, RealInterval.mem_def, flIntervalAdd_lo,
      flIntervalAdd_hi]
    exact ⟨(roundDownBinade_le_rnBinade p _).trans (rnBinade_mono hp ha.1),
      (rnBinade_mono hp ha.2).trans (rnBinade_le_roundUpBinade p _)⟩

private noncomputable def flIntervalListProd {X : Type*} (p : ℕ) (f : X → ℝ) :
    List X → RealInterval
  | [] => flIntervalOfReal p 1
  | x :: xs => flIntervalMul p (flIntervalOfReal p (f x)) (flIntervalListProd p f xs)

/-- Outward-rounded precision-`p` floating-point interval product over a finite set `S`. -/
noncomputable def flIntervalFinsetProd {X : Type*} (p : ℕ) (S : Finset X) (f : X → ℝ) :
    RealInterval := flIntervalListProd p f S.toList

/-- `flIntervalFinsetProd p S f` has precision-`p` binary float endpoints whenever `1 ≤ p`. -/
theorem isBinaryFloatInterval_flIntervalFinsetProd {X : Type*} {p : ℕ} (hp : 1 ≤ p)
    (S : Finset X) (f : X → ℝ) : IsBinaryFloatInterval p (flIntervalFinsetProd p S f) := by
  dsimp [flIntervalFinsetProd]
  induction S.toList with
  | nil => exact isBinaryFloatInterval_flIntervalOfReal hp 1
  | cons _ _ _ => exact isBinaryFloatInterval_flIntervalMul hp _ _

/-- `flIntervalFinsetProd p S f` encloses the exact finite product `∏ x ∈ S, f x`. -/
theorem mem_flIntervalFinsetProd {X : Type*} (p : ℕ) (S : Finset X) (f : X → ℝ) :
    (flIntervalFinsetProd p S f).mem (∏ x ∈ S, f x) := by
  have hprod : ∏ x ∈ S, f x = (S.toList.map f).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hprod]; dsimp [flIntervalFinsetProd]
  induction S.toList with
  | nil => dsimp [flIntervalListProd]; exact mem_flIntervalOfReal p 1
  | cons x xs ih =>
    dsimp [flIntervalListProd]; exact mem_flIntervalMul p (mem_flIntervalOfReal p (f x)) ih

/-- Direct outward-rounded interval WMC `intervalArithEval p w.litWeight φ` for smooth
full-dependency or unit-sum formulas. -/
noncomputable def intervalDirectWMC {X : Type*} (p : ℕ) (w : WeightAssignment X ℝ)
    (φ : NNFFormula X) : RealInterval := intervalArithEval p w.litWeight φ
theorem intervalDirectWMC_def {X : Type*} (p : ℕ) (w : WeightAssignment X ℝ) (φ : NNFFormula X) :
    intervalDirectWMC p w φ = intervalArithEval p w.litWeight φ := by rfl

/-- `intervalDirectWMC p w φ` has precision-`p` binary float endpoints whenever `1 ≤ p`. -/
theorem isBinaryFloatInterval_intervalDirectWMC {X : Type*} {p : ℕ} (hp : 1 ≤ p)
    (w : WeightAssignment X ℝ) (φ : NNFFormula X) :
    IsBinaryFloatInterval p (intervalDirectWMC p w φ) :=
  isBinaryFloatInterval_intervalArithEval hp w.litWeight φ

/-- Direct interval WMC encloses `wmc w φ` for smooth decomposable deterministic `φ` with
`nnfVars φ = Finset.univ`. -/
theorem mem_intervalDirectWMC_of_smooth {X : Type*} [Fintype X] [DecidableEq X] (p : ℕ)
    (w : WeightAssignment X ℝ) {φ : NNFFormula X} (hdec : IsDecomposable φ)
    (hdet : IsDeterministic φ) (hsmooth : IsSmooth φ) (hvars : nnfVars φ = Finset.univ) :
    (intervalDirectWMC p w φ).mem (wmc w φ) := by
  rw [wmc_eq_arithEval_of_smooth w hdec hdet hsmooth hvars, intervalDirectWMC_def]
  exact mem_intervalArithEval p w.litWeight φ

/-- Certified midpoint decimal-precision guarantee for `intervalDirectWMC` on smooth
full-dependency d-DNNF formulas (`1 ≤ p`). -/
theorem intervalDecimalPrecision_intervalDirectWMC_le_of_smooth {X : Type*} [Fintype X]
    [DecidableEq X] {p : ℕ} (hp : 1 ≤ p) (w : WeightAssignment X ℝ) {φ : NNFFormula X}
    (hdec : IsDecomposable φ) (hdet : IsDeterministic φ) (hsmooth : IsSmooth φ)
    (hvars : nnfVars φ = Finset.univ) :
    intervalDecimalPrecision (intervalDirectWMC p w φ) ≤
      decimalPrecision (rnBinade p (intervalDirectWMC p w φ).mid) (wmc w φ) := by
  obtain ⟨hlo, hhi⟩ := isBinaryFloatInterval_intervalDirectWMC hp w φ
  exact intervalDecimalPrecision_le_decimalPrecision_rnBinade_mid hp hlo hhi
    (mem_intervalDirectWMC_of_smooth p w hdec hdet hsmooth hvars)

/-- General mixed-weight outward-rounded interval WMC combining partial rescaling on nonzero-sum
variables with smoothing and padding on zero-sum variables. -/
noncomputable def intervalCombinedWMC {X : Type*} [Fintype X] [DecidableEq X] (p : ℕ)
    (w : WeightAssignment X ℝ) (φ : NNFFormula X) : RealInterval := by
  classical
  exact flIntervalMul p
    (intervalArithEval p (partialRescaled w).litWeight
      (padVars (Finset.univ.filter (fun x ↦ w.varSum x = 0)) (toSmooth φ)))
    (flIntervalFinsetProd p (Finset.univ.filter (fun x ↦ w.varSum x ≠ 0)) w.varSum)

/-- `intervalCombinedWMC p w φ` has precision-`p` binary float endpoints whenever `1 ≤ p`. -/
theorem isBinaryFloatInterval_intervalCombinedWMC {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} (hp : 1 ≤ p) (w : WeightAssignment X ℝ) (φ : NNFFormula X) :
    IsBinaryFloatInterval p (intervalCombinedWMC p w φ) := by
  classical dsimp only [intervalCombinedWMC]; exact isBinaryFloatInterval_flIntervalMul hp _ _

/-- **Universal mixed-weight interval WMC enclosure**: for any decomposable deterministic NNF
formula `φ` and any mixed-sign weight assignment `w` (even when `w.varSum x = 0` for some
variables), `intervalCombinedWMC p w φ` encloses `wmc w φ`. -/
theorem mem_intervalCombinedWMC {X : Type*} [Fintype X] [DecidableEq X] (p : ℕ)
    (w : WeightAssignment X ℝ) {φ : NNFFormula X} (hdec : IsDecomposable φ)
    (hdet : IsDeterministic φ) : (intervalCombinedWMC p w φ).mem (wmc w φ) := by
  classical
  rw [wmc_eq_arithEval_partialRescaled_mul_prod w hdec hdet]; dsimp only [intervalCombinedWMC]
  exact mem_flIntervalMul p (mem_intervalArithEval p _ _) (mem_flIntervalFinsetProd p _ _)

/-- **Certified midpoint precision soundness for general mixed-weight interval WMC**: for `1 ≤ p`,
any decomposable deterministic `φ`, and any mixed-sign weight assignment `w`,
`intervalDecimalPrecision (intervalCombinedWMC p w φ)` never overestimates the decimal precision of
the rounded midpoint `rnBinade p (intervalCombinedWMC p w φ).mid`. -/
theorem intervalDecimalPrecision_intervalCombinedWMC_le_decimalPrecision {X : Type*} [Fintype X]
    [DecidableEq X] {p : ℕ} (hp : 1 ≤ p) (w : WeightAssignment X ℝ) {φ : NNFFormula X}
    (hdec : IsDecomposable φ) (hdet : IsDeterministic φ) :
    intervalDecimalPrecision (intervalCombinedWMC p w φ) ≤
      decimalPrecision (rnBinade p (intervalCombinedWMC p w φ).mid) (wmc w φ) := by
  obtain ⟨hlo, hhi⟩ := isBinaryFloatInterval_intervalCombinedWMC hp w φ
  exact intervalDecimalPrecision_le_decimalPrecision_rnBinade_mid hp hlo hhi
    (mem_intervalCombinedWMC p w hdec hdet)

/-- **Zero interval precision on $\tau_n$ below the linear bit-precision threshold**: for `1 ≤ n`
and `1 ≤ p` with `(p : ℝ) ≤ 18 * n * log₂ 10 - 3`, `intervalDirectWMC p (tauWeightsReal n)
(tauFormula n hn)` encloses both `0` and `10 ^ (-9n) > 0`, giving `intervalApproxError = 1` and
`intervalDecimalPrecision = 0`. -/
theorem intervalDecimalPrecision_tauFormula_eq_zero {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : 1 ≤ p)
    (hp_le : (p : ℝ) ≤ 18 * (n : ℝ) * Real.logb 2 10 - 3) :
    let I := intervalDirectWMC p (tauWeightsReal n) (tauFormula n hn)
    I.mem 0 ∧ intervalApproxError I = 1 ∧ intervalDecimalPrecision I = 0 := by
  intro I
  have hdd := isDDNNF_iff.mp (isDDNNF_tauFormula n hn)
  have hmem_fl : I.mem 0 := (flArithEval_tauFormula_eq_zero hn hp_le).1 ▸
    mem_intervalArithEval_flArithEval hp (tauWeightsReal n).litWeight (tauFormula n hn)
  have hmem_wmc := mem_intervalDirectWMC_of_smooth p (tauWeightsReal n) hdd.2.1 hdd.2.2
    (isSmooth_tauFormula n hn) (nnfVars_tauFormula n hn)
  have hwmc_pos : 0 < wmc (tauWeightsReal n) (tauFormula n hn) := by
    rw [wmc_tauFormula_real]; positivity
  have hlt : I.lo < I.hi := by rw [RealInterval.mem_def] at hmem_fl hmem_wmc; linarith
  have herr : intervalApproxError I = 1 := intervalApproxError_of_mem_zero_of_lt hmem_fl hlt
  refine ⟨hmem_fl, herr, ?_⟩
  rw [intervalDecimalPrecision_def, herr, ite_eq_right one_ne_zero]; simp

/-- On $\tau_5$, both `p = 128` and `p = 256` enclose `0` and certify `0` decimal digits of
precision, requiring fallback to exact rational arithmetic. -/
theorem mem_zero_intervalDirectWMC_tauFormula_five :
    let hn : 1 ≤ 5 := by omega
    (intervalDirectWMC 128 (tauWeightsReal 5) (tauFormula 5 hn)).mem 0 ∧
    intervalDecimalPrecision (intervalDirectWMC 128 (tauWeightsReal 5) (tauFormula 5 hn)) = 0 ∧
    (intervalDirectWMC 256 (tauWeightsReal 5) (tauFormula 5 hn)).mem 0 ∧
    intervalDecimalPrecision (intervalDirectWMC 256 (tauWeightsReal 5) (tauFormula 5 hn)) = 0 := by
  have hlog := logb_two_ten_gt
  have h128 := intervalDecimalPrecision_tauFormula_eq_zero (n := 5) (by omega)
    (p := 128) (by omega) (by norm_num; linarith)
  have h256 := intervalDecimalPrecision_tauFormula_eq_zero (n := 5) (by omega)
    (p := 256) (by omega) (by norm_num; linarith)
  exact ⟨h128.1, h128.2.2, h256.1, h256.2.2⟩

private lemma rd_ru_128_half_ulp {k : ℤ} (hk0 : 0 ≤ k) (hk_hi : k < 2 ^ 126) :
    let v : ℝ := 1 + ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-128 : ℤ)
    roundDownBinade 128 v = 1 + (k : ℝ) * (2 : ℝ) ^ (-127 : ℤ) ∧
    roundUpBinade 128 v = 1 + ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-127 : ℤ) := by
  intro v
  have hk_r0 : (0 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ 2 * k + 1)
  have hk_rhi : ((2 * k + 1 : ℤ) : ℝ) < (2 : ℝ) ^ 128 := by
    exact_mod_cast (show 2 * k + 1 < (2 ^ 128 : ℤ) by omega)
  have hv_lo : 1 ≤ v := by
    dsimp only [v]; linarith [mul_nonneg hk_r0 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-128 : ℤ))]
  have hv_hi : v < 2 := by
    dsimp only [v]
    have : ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-128 : ℤ) < 1 :=
      (mul_lt_mul_of_pos_right hk_rhi (by positivity)).trans_eq (by norm_num)
    linarith
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv_lo
  have hulp : binadeUlp 128 v = (2 : ℝ) ^ (-127 : ℤ) := by
    have hexp : binadeExponent v = 0 := by
      rw [binadeExponent_eq_iff hv_pos.ne', abs_of_pos hv_pos]; norm_num; exact ⟨hv_lo, hv_hi⟩
    rw [binadeUlp_of_ne_zero 128 hv_pos.ne', hexp]; norm_num
  have hquot : v / binadeUlp 128 v = (((2 ^ 127 + k : ℤ) : ℝ) + 1 / 2) := by
    rw [hulp]; dsimp only [v]; push_cast; ring_nf
  have hfl : ⌊(((2 ^ 127 + k : ℤ) : ℝ) + 1 / 2)⌋ = 2 ^ 127 + k :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hcl : ⌈(((2 ^ 127 + k : ℤ) : ℝ) + 1 / 2)⌉ = 2 ^ 127 + k + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [roundDownBinade_of_ne_zero 128 hv_pos.ne', roundUpBinade_of_ne_zero 128 hv_pos.ne', hquot,
    hfl, hcl, hulp]
  constructor <;> · push_cast; ring_nf

/-- **Pessimistic MPFI-128 precision witness**: there exists a smooth full-dependency
`IsDecisionDNNF` formula `φ` over `Fin 2` and a mixed-sign rational weight assignment `w` (with
nonzero variable weight sums) such that at `p = 128`, `intervalDecimalPrecision I = 0 < 30` even
though `0 ∉ I` and `decimalPrecision (rnBinade 128 I.mid) (wmc wReal φ) = ⊤ ≥ 30`. -/
theorem exists_pessimistic_interval_wmc :
    ∃ (φ : NNFFormula (Fin 2)) (w : WeightAssignment (Fin 2) ℚ),
      let wReal : WeightAssignment (Fin 2) ℝ :=
        ⟨fun x ↦ (w.posWeight x : ℝ), fun x ↦ (w.negWeight x : ℝ)⟩
      let I := intervalDirectWMC 128 wReal φ
      IsSmooth φ ∧ IsDecisionDNNF φ ∧ nnfVars φ = Finset.univ ∧
      (∃ ℓ, w.litWeight ℓ < 0) ∧ (∃ ℓ, 0 < w.litWeight ℓ) ∧ (∀ x, w.varSum x ≠ 0) ∧
      ¬ I.mem 0 ∧ intervalDecimalPrecision I < ((30 : ℝ) : EReal) ∧
      ((30 : ℝ) : EReal) ≤ decimalPrecision (rnBinade 128 I.mid) (wmc wReal φ) := by
  let φ : NNFFormula (Fin 2) :=
    .sup (.inf (.posVar 0) (.posVar 1)) (.inf (.negVar 0) (.negVar 1))
  let w : WeightAssignment (Fin 2) ℚ :=
    ⟨fun i ↦ if i = 0 then (2 : ℚ) ^ 130 else 1 + 5 / (2 : ℚ) ^ 128,
     fun i ↦ if i = 0 then -((2 : ℚ) ^ 129) else 2 * (1 + 1 / (2 : ℚ) ^ 128)⟩
  refine ⟨φ, w, ?_⟩
  intro wReal I
  have hsmooth : IsSmooth φ := by
    dsimp [φ]; rw [isSmooth_sup, isSmooth_inf, isSmooth_inf]
    exact ⟨by ext i; fin_cases i <;> simp, ⟨isSmooth_posVar 0, isSmooth_posVar 1⟩,
      isSmooth_negVar 0, isSmooth_negVar 1⟩
  have hdecDNNF : IsDecisionDNNF φ :=
    IsDecisionDNNF.decision 0 (by simp) (by simp) (.posVar 1) (.negVar 1)
  have hvars : nnfVars φ = Finset.univ := by ext i; dsimp [φ]; fin_cases i <;> simp
  have hp128 : (1 : ℕ) ≤ 128 := by omega
  obtain ⟨hrd₁, hru₁⟩ := rd_ru_128_half_ulp (k := 2) (by omega) (by norm_num)
  obtain ⟨hrd₀, hru₀⟩ := rd_ru_128_half_ulp (k := 0) (by omega) (by norm_num)
  have hscale_rd : roundDownBinade 128 (2 + (2 : ℝ) ^ (-127 : ℤ)) = 2 := by
    have h2 : (2 : ℝ) + (2 : ℝ) ^ (-127 : ℤ) =
        (1 + ((2 * 0 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-128 : ℤ)) * (2 : ℝ) ^ (1 : ℤ) := by
      push_cast; norm_num
    rw [h2, roundDownBinade_mul_zpow_two, hrd₀]; norm_num
  have hscale_ru : roundUpBinade 128 (2 + (2 : ℝ) ^ (-127 : ℤ)) = 2 + (2 : ℝ) ^ (-126 : ℤ) := by
    have h2 : (2 : ℝ) + (2 : ℝ) ^ (-127 : ℤ) =
        (1 + ((2 * 0 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-128 : ℤ)) * (2 : ℝ) ^ (1 : ℤ) := by
      push_cast; norm_num
    rw [h2, roundUpBinade_mul_zpow_two, hru₀]; push_cast; norm_num
  have hfl (e m : ℤ) (hm1 : 2 ^ 127 ≤ m.natAbs) (hm2 : m.natAbs < 2 ^ 128) :
      IsBinaryFloat 128 ((m : ℝ) * (2 : ℝ) ^ (e + 1 - 128)) :=
    (isBinaryFloat_iff 128 _).mpr (Or.inr ⟨e, m, hm1, hm2, rfl⟩)
  have hfl_2_130 : IsBinaryFloat 128 ((2 : ℝ) ^ 130) := by
    simpa using isBinaryFloat_zpow_two hp128 130
  have hfl_neg2_129 : IsBinaryFloat 128 (-((2 : ℝ) ^ 129)) := by
    simpa using (isBinaryFloat_zpow_two hp128 129).neg
  have hfl_Llo : IsBinaryFloat 128 ((2 : ℝ) ^ 130 + 16) := by
    rw [show (2 : ℝ) ^ 130 + 16 = ((2 ^ 127 + 2 : ℤ) : ℝ) * (2 : ℝ) ^ (130 + 1 - 128 : ℤ) by
      push_cast; norm_num]
    exact hfl 130 (2 ^ 127 + 2) (by norm_num) (by norm_num)
  have hfl_Lhi : IsBinaryFloat 128 ((2 : ℝ) ^ 130 + 24) := by
    rw [show (2 : ℝ) ^ 130 + 24 = ((2 ^ 127 + 3 : ℤ) : ℝ) * (2 : ℝ) ^ (130 + 1 - 128 : ℤ) by
      push_cast; norm_num]
    exact hfl 130 (2 ^ 127 + 3) (by norm_num) (by norm_num)
  have hfl_Rlo : IsBinaryFloat 128 (-((2 : ℝ) ^ 130) - 8) := by
    rw [show -((2 : ℝ) ^ 130) - 8 = ((-(2 ^ 127 + 1) : ℤ) : ℝ) * (2 : ℝ) ^ (130 + 1 - 128 : ℤ) by
      push_cast; norm_num]
    exact hfl 130 (-(2 ^ 127 + 1)) (by norm_num) (by norm_num)
  have hfl_8 : IsBinaryFloat 128 8 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num]; exact isBinaryFloat_zpow_two hp128 3
  have hfl_24 : IsBinaryFloat 128 24 := by
    rw [show (24 : ℝ) = ((3 * 2 ^ 126 : ℤ) : ℝ) * (2 : ℝ) ^ (4 + 1 - 128 : ℤ) by
      push_cast; norm_num]
    exact hfl 4 (3 * 2 ^ 126) (by norm_num) (by norm_num)
  have hI_lo_hi : I.lo = 8 ∧ I.hi = 24 := by
    have hw0p : wReal.litWeight (.pos 0) = (2 : ℝ) ^ 130 := by simp [wReal, w]
    have hw0n : wReal.litWeight (.neg 0) = -((2 : ℝ) ^ 129) := by simp [wReal, w]
    have hw1p : wReal.litWeight (.pos 1) = 1 + ((2 * 2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-128 : ℤ) := by
      simp [wReal, w]; norm_num
    have hw1n : wReal.litWeight (.neg 1) = 2 + (2 : ℝ) ^ (-127 : ℤ) := by simp [wReal, w]; norm_num
    dsimp only [I, φ]; rw [intervalDirectWMC_def]
    simp only [intervalArithEval_sup, intervalArithEval_inf, intervalArithEval_posVar,
      intervalArithEval_negVar, hw0p, hw0n, hw1p, hw1n]
    have hmul₁ : ((flIntervalOfReal 128 ((2 : ℝ) ^ 130)).mul
        (flIntervalOfReal 128 (1 + ((2 * 2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-128 : ℤ)))).lo =
          (2 : ℝ) ^ 130 + 16 ∧
        ((flIntervalOfReal 128 ((2 : ℝ) ^ 130)).mul
        (flIntervalOfReal 128 (1 + ((2 * 2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-128 : ℤ)))).hi =
          (2 : ℝ) ^ 130 + 24 := by
      rw [RealInterval.mul_lo, RealInterval.mul_hi]
      simp only [flIntervalOfReal_lo, flIntervalOfReal_hi,
        roundDownBinade_eq_self_of_isBinaryFloat hp128 hfl_2_130,
        roundUpBinade_eq_self_of_isBinaryFloat hp128 hfl_2_130, hrd₁, hru₁]
      push_cast; norm_num
    have hmul₂ : ((flIntervalOfReal 128 (-((2 : ℝ) ^ 129))).mul
        (flIntervalOfReal 128 (2 + (2 : ℝ) ^ (-127 : ℤ)))).lo = -((2 : ℝ) ^ 130) - 8 ∧
        ((flIntervalOfReal 128 (-((2 : ℝ) ^ 129))).mul
        (flIntervalOfReal 128 (2 + (2 : ℝ) ^ (-127 : ℤ)))).hi = -((2 : ℝ) ^ 130) := by
      rw [RealInterval.mul_lo, RealInterval.mul_hi]
      simp only [flIntervalOfReal_lo, flIntervalOfReal_hi,
        roundDownBinade_eq_self_of_isBinaryFloat hp128 hfl_neg2_129,
        roundUpBinade_eq_self_of_isBinaryFloat hp128 hfl_neg2_129, hscale_rd, hscale_ru]
      norm_num
    exact ⟨by rw [flIntervalAdd_lo, RealInterval.add_lo, flIntervalMul_lo, flIntervalMul_lo,
        hmul₁.1, hmul₂.1, roundDownBinade_eq_self_of_isBinaryFloat hp128 hfl_Llo,
        roundDownBinade_eq_self_of_isBinaryFloat hp128 hfl_Rlo,
        show (2 : ℝ) ^ 130 + 16 + (-((2 : ℝ) ^ 130) - 8) = 8 by ring,
        roundDownBinade_eq_self_of_isBinaryFloat hp128 hfl_8],
      by rw [flIntervalAdd_hi, RealInterval.add_hi, flIntervalMul_hi, flIntervalMul_hi,
        hmul₁.2, hmul₂.2, roundUpBinade_eq_self_of_isBinaryFloat hp128 hfl_Lhi,
        roundUpBinade_eq_self_of_isBinaryFloat hp128 hfl_2_130.neg,
        show (2 : ℝ) ^ 130 + 24 + -((2 : ℝ) ^ 130) = 24 by ring,
        roundUpBinade_eq_self_of_isBinaryFloat hp128 hfl_24]⟩
  have hnot0 : ¬ I.mem 0 := by rw [RealInterval.mem_def, hI_lo_hi.1, hI_lo_hi.2]; norm_num
  have herrI : intervalApproxError I = 2 := by
    rw [intervalApproxError_of_not_mem_zero hnot0, hI_lo_hi.1, hI_lo_hi.2]; norm_num
  have hdpI : intervalDecimalPrecision I = 0 := by
    have hlog2 : 0 ≤ Real.logb 10 2 := Real.logb_nonneg (by norm_num) (by norm_num)
    rw [intervalDecimalPrecision_def, herrI, ite_eq_right (by norm_num),
      max_eq_left (by linarith), EReal.coe_zero]
  have hwmc : wmc wReal φ = 16 := by
    rw [wmc_eq_arithEval_of_smooth wReal hdecDNNF.isDecomposable hdecDNNF.isDeterministic
      hsmooth hvars]
    simp only [φ, arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar, wReal, w,
      WeightAssignment.litWeight_pos, WeightAssignment.litWeight_neg]
    norm_num
  have hmid : rnBinade 128 I.mid = 16 := by
    have hfl_16 : IsBinaryFloat 128 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num]; exact isBinaryFloat_zpow_two hp128 4
    rw [RealInterval.mid_def, hI_lo_hi.1, hI_lo_hi.2, show ((8 : ℝ) + 24) / 2 = 16 by norm_num,
      rnBinade_eq_self_of_isBinaryFloat hp128 hfl_16]
  refine ⟨hsmooth, hdecDNNF, hvars, ⟨.neg 0, by simp [w]⟩, ⟨.pos 0, by simp [w]⟩,
    fun x ↦ by fin_cases x <;> simp [WeightAssignment.varSum_def, w] <;> norm_num, hnot0, ?_, ?_⟩
  · rw [hdpI]; exact_mod_cast (by norm_num : (0 : ℝ) < 30)
  · rw [hmid, hwmc, decimalPrecision_self]; exact le_top

end Papers.arxiv_2508_06264
