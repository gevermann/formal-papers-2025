module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald,
"Electricity Market Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach",
arXiv:2501.16844 (2025), https://arxiv.org/abs/2501.16844. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_16844.OpportunityCost
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Hydrogen Production Curve and Convex Opportunity-Cost Envelope

Formalization of Section III.C and Appendix A of Andrea Gloppen Johnsen, Lesia Mitridati,
Jalal Kazempour, and Line Roald, *Electricity Market Bidding for Renewable Electrolyzer Plants: An
Opportunity Cost Approach* (`arXiv:2501.16844`).

Starting from a breakpoint-continuous, concave piecewise-linear approximation of the electrolyzer
hydrogen production curve on `[0, \bar{P}^{\mathrm{h}}]` with `I` segments of decreasing slopes
`A_0 > A_1 > \dots > A_{I-1} \ge 0`:

1. **Concatenated concave hydrogen curve (`ConcavePwlCurve`)**: captures the `I` breakpoints
   `0 = P_0 < P_1 < \dots < P_I = \bar{P}^{\mathrm{h}}`, slopes `A_i`, intercepts `B_i`,
   continuity across interior knots `A_i P_{i+1} + B_i = A_{i+1} P_{i+1} + B_{i+1}`, and
   monotone decreasing slopes. Proves that the pointwise minimum of the `I` affine functions
   equals the active piece `A_i x + B_i` on every segment `[P_i, P_{i+1}]` and is globally concave
   and monotone on `[0, \bar{P}^{\mathrm{h}}]`.
2. **Extended revenue curve (`I + 1` pieces)**: appends the constant saturation piece
   `A_I = 0`, `B_I = A_{I-1} P_I + B_{I-1}` on `[P_I, \bar{P}^{\mathrm{RES}}]` (matching
   Section III.C and Appendix A, `A_{I+1} = 0`, `B_{I+1} = A_I \overline{P}_I + B_I` in 1-based
   indexing), and proves exact agreement with `hydrogenRevenue` on `[0, \infty)`.
3. **Closed-form opportunity-cost slopes and intercepts (`oppSlope`, `oppIntercept`)**:
   proves Eqs. (11)–(12) and Appendix A: on each reflected segment
   `[P^{\mathrm{RES}} - \overline{P}_i, P^{\mathrm{RES}} - \underline{P}_i]`, the approximated
   opportunity cost equals `\alpha_i p^{\mathrm{DA}} + \beta_i` with
   `\alpha_i = \lambda^{\mathrm{h}} A_i` and
   `\beta_i = \lambda^{\mathrm{h}} ((A_j - A_i) P^{\mathrm{RES}} + (B_j - B_i))` for any active
   index `j` containing `P^{\mathrm{RES}}`, and equals the convex pointwise maximum
   `\max_{i \in \{0, \dots, I\}} (\alpha_i p^{\mathrm{DA}} + \beta_i)` (exact linear epigraph
   reformulation requiring no binary variables in DC OPF).
4. **Three renewable regimes** (Section III.C, Fig. 3): proves the origin-intercept property for
   `P^{\mathrm{RES}} = \bar{P}^{\mathrm{h}}`, zero-cost excess piece for
   `P^{\mathrm{RES}} > \bar{P}^{\mathrm{h}}`, and negative-bid import region for
   `P^{\mathrm{RES}} < \bar{P}^{\mathrm{h}}`.
5. **Boundary overlap note (Eq. (8))**: documents and demonstrates why the closed-interval
   indicator sum `\sum_i (A_i x + B_i) \mathbf{1}_{x \in [\underline{P}_i, \overline{P}_i]}`
   double-counts interior breakpoints `\overline{P}_i = \underline{P}_{i+1}`, whereas the concave
   min-envelope (and equivalently half-open intervals) matches `A_i x + B_i` everywhere without
   breakpoint double-counting (witnessed by `closedIntervalIndicatorSum_double_counts_knot`; see
   also `README.md#formalization-notes`).

## Main declarations

- **Concave piecewise-linear hydrogen production curve**:
  `Papers.arxiv_2501_16844.ConcavePwlCurve`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.cap`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.evalPiece`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.eval`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.eval_def`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.eval_le_piece`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.le_eval_iff`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.eval_eq_piece_of_mem`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.concaveOn_eval`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.monotone_eval`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.eval_nonneg`.
- **Extended `(I + 1)`-piece revenue curve**:
  `Papers.arxiv_2501_16844.ConcavePwlCurve.extSlope`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.extIntercept`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.extPiece`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.extEval`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.mul_extEval_eq_hydrogenRevenue`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.extEval_eq_piece_of_mem`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.extEval_eq_sat_of_ge`.
- **Closed-form opportunity-cost pieces and convex hull**:
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppSlope`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppIntercept`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppPiece`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppEnvelope`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppEnvelope_eq_opportunityCost`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppEnvelope_eq_piece_of_mem`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppEnvelope_eq_zero_of_excess`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppSlope_antitone`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.convexOn_oppEnvelope`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.hasDerivAt_oppEnvelope_of_mem_Ioo`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.marginalOpportunityCost_eq_oppSlope_of_mem_Ioo`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppIntercept_independent_of_active_index`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppEnvelope_zero`,
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppEnvelope_neg_import_of_lt_cap`.
- **Indicator-sum overlap witness**:
  `Papers.arxiv_2501_16844.closedIntervalIndicatorSum`,
  `Papers.arxiv_2501_16844.closedIntervalIndicatorSum_double_counts_knot`.

## Source correspondence

Corresponds to `2_Methodology.tex` (Section III.C) and
`5_appendix.tex` (Appendix A):

- Eq. (8): `ConcavePwlCurve`, `ConcavePwlCurve.eval`,
  `ConcavePwlCurve.eval_eq_piece_of_mem`, `ConcavePwlCurve.concaveOn_eval`.
- Eq. (A1) & extended `I + 1` piece (`A_{I+1} = 0`, `B_{I+1} = A_I \overline{P}_I + B_I`):
  `ConcavePwlCurve.extSlope`, `ConcavePwlCurve.extIntercept`,
  `ConcavePwlCurve.mul_extEval_eq_hydrogenRevenue`.
- Eqs. (9), (11)–(12), and Appendix A: `ConcavePwlCurve.oppSlope`,
  `ConcavePwlCurve.oppIntercept`, `ConcavePwlCurve.oppEnvelope`,
  `ConcavePwlCurve.oppEnvelope_eq_opportunityCost`,
  `ConcavePwlCurve.oppEnvelope_eq_piece_of_mem`, `ConcavePwlCurve.convexOn_oppEnvelope`.
- Eq. (10): `ConcavePwlCurve.hasDerivAt_oppEnvelope_of_mem_Ioo`,
  `ConcavePwlCurve.marginalOpportunityCost_eq_oppSlope_of_mem_Ioo`.
- Three renewable regimes (Section III.C bullets): `ConcavePwlCurve.oppEnvelope_zero`,
  `ConcavePwlCurve.oppEnvelope_eq_zero_of_excess`,
  `ConcavePwlCurve.oppEnvelope_neg_import_of_lt_cap`.
-/

@[expose] public section

namespace Papers.arxiv_2501_16844

/-! ### Concave piecewise-linear hydrogen production curve -/

/-- A continuous, concave, monotone piecewise-linear hydrogen production curve with `n` pieces
(`0 < n`), indexed by `Fin n`. The knots `knot 0 < knot 1 < \dots < knot n` satisfy `knot 0 = 0`
and `knot n = \bar{P}^{\mathrm{h}}`, with piece `i : Fin n` active on
`[knot i.castSucc, knot i.succ]`, slope `slope i`, and intercept `intercept i`. -/
@[ext]
structure ConcavePwlCurve (n : ℕ) where
  /-- Strictly positive number of linear pieces. -/
  pos_pieces : 0 < n
  /-- Breakpoints `knot 0 = 0 < knot 1 < \dots < knot n = \bar{P}^{\mathrm{h}}`. -/
  knot : Fin (n + 1) → ℝ
  /-- Linear slope `A_i` of piece `i`. -/
  slope : Fin n → ℝ
  /-- Linear intercept `B_i` of piece `i`. -/
  intercept : Fin n → ℝ
  /-- First breakpoint is zero (`\underline{P}_1 = 0`). -/
  knot_zero : knot 0 = 0
  /-- Breakpoints are strictly increasing (`\underline{P}_i < \overline{P}_i`). -/
  knot_strictMono : StrictMono knot
  /-- Slopes are non-increasing (`A_i \ge A_{i+1}`), yielding concavity. -/
  slope_antitone : Antitone slope
  /-- All slopes are nonnegative (`0 \le A_i`), ensuring monotone hydrogen output. -/
  slope_nonneg : ∀ i, 0 ≤ slope i
  /-- Continuity across interior breakpoints: `A_i P_{i+1} + B_i = A_{i+1} P_{i+1} + B_{i+1}`. -/
  knot_cont : ∀ (i : ℕ) (hi : i + 1 < n),
    slope ⟨i, Nat.lt_of_succ_lt hi⟩ * knot ⟨i + 1, by omega⟩ +
      intercept ⟨i, Nat.lt_of_succ_lt hi⟩ =
    slope ⟨i + 1, hi⟩ * knot ⟨i + 1, by omega⟩ + intercept ⟨i + 1, hi⟩
  /-- Nonnegative hydrogen production at `p = 0`. -/
  intercept_zero_nonneg : 0 ≤ intercept ⟨0, pos_pieces⟩

namespace ConcavePwlCurve

section Basic

variable {n : ℕ} (C : ConcavePwlCurve n)

/-- Electrolyzer capacity `\bar{P}^{\mathrm{h}} = \overline{P}_I = knot n`. -/
def cap : ℝ := C.knot (Fin.last n)

/-- Definitional unfolding of `ConcavePwlCurve.cap`. -/
theorem cap_def : C.cap = C.knot (Fin.last n) := rfl

/-- Left endpoint `\underline{P}_i = knot i.castSucc` of piece `i`. -/
def lo (i : Fin n) : ℝ := C.knot i.castSucc

/-- Definitional unfolding of `ConcavePwlCurve.lo`. -/
theorem lo_def (i : Fin n) : C.lo i = C.knot i.castSucc := rfl

/-- Right endpoint `\overline{P}_i = knot i.succ` of piece `i`. -/
def hi (i : Fin n) : ℝ := C.knot i.succ

/-- Definitional unfolding of `ConcavePwlCurve.hi`. -/
theorem hi_def (i : Fin n) : C.hi i = C.knot i.succ := rfl

/-- Each piece has strictly positive width `\underline{P}_i < \overline{P}_i`. -/
theorem lo_lt_hi (i : Fin n) : C.lo i < C.hi i :=
  C.knot_strictMono Fin.castSucc_lt_succ

/-- Every knot is nonnegative. -/
theorem knot_nonneg (k : Fin (n + 1)) : 0 ≤ C.knot k := by
  rw [← C.knot_zero]
  exact C.knot_strictMono.monotone (Fin.zero_le k)

/-- The electrolyzer capacity is strictly positive. -/
theorem cap_pos : 0 < C.cap := by
  rw [cap, ← C.knot_zero]
  exact C.knot_strictMono (Fin.mk_lt_mk.mpr C.pos_pieces)

/-- The electrolyzer capacity is nonnegative. -/
theorem cap_nonneg : 0 ≤ C.cap := le_of_lt C.cap_pos

/-- Evaluation of the `i`-th affine piece `A_i x + B_i`. -/
def evalPiece (i : Fin n) (x : ℝ) : ℝ := C.slope i * x + C.intercept i

/-- Definitional unfolding of `ConcavePwlCurve.evalPiece`. -/
theorem evalPiece_def (i : Fin n) (x : ℝ) : C.evalPiece i x = C.slope i * x + C.intercept i := rfl

/-- Nonemptiness of `Finset.univ : Finset (Fin n)`. -/
theorem univ_nonempty (C : ConcavePwlCurve n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, C.pos_pieces⟩, Finset.mem_univ _⟩

/-- Concave piecewise-linear hydrogen production curve defined as the pointwise minimum of its `n`
affine pieces: `h(x) = \min_{i \in Fin n} (A_i x + B_i)`. -/
noncomputable def eval (x : ℝ) : ℝ :=
  (Finset.univ.image fun i : Fin n ↦ C.evalPiece i x).min' (C.univ_nonempty.image _)

/-- Definitional unfolding of `ConcavePwlCurve.eval`. -/
theorem eval_def (x : ℝ) :
    C.eval x =
      (Finset.univ.image fun i : Fin n ↦ C.evalPiece i x).min' (C.univ_nonempty.image _) :=
  rfl

/-- `C.eval x` is bounded above by every affine piece `A_i x + B_i`. -/
theorem eval_le_piece (i : Fin n) (x : ℝ) : C.eval x ≤ C.evalPiece i x :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Lower-bound characterization of `C.eval x`. -/
theorem le_eval_iff (x y : ℝ) : y ≤ C.eval x ↔ ∀ i : Fin n, y ≤ C.evalPiece i x := by
  rw [eval, Finset.le_min'_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Key supporting-line lemma (upward step): for `i ≤ j` and `x ≤ \overline{P}_i`, piece `i` lies
below or on piece `j`. -/
private theorem evalPiece_le_of_le_index {i j : Fin n} (hij : i ≤ j) {x : ℝ} (hx : x ≤ C.hi i) :
    C.evalPiece i x ≤ C.evalPiece j x := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
  induction d generalizing j with
  | zero =>
    have hEq : i = j := Fin.ext (by omega)
    subst hEq
    exact le_rfl
  | succ k ih =>
    have hk_lt : i.val + k < n := by omega
    let m : Fin n := ⟨i.val + k, hk_lt⟩
    have him : i ≤ m := Fin.mk_le_mk.mpr (Nat.le_add_right _ _)
    have h1 : C.evalPiece i x ≤ C.evalPiece m x := ih him rfl
    have hmj : j = ⟨i.val + k + 1, by omega⟩ := Fin.ext (by omega)
    have hknot_le : C.hi i ≤ C.knot ⟨i.val + k + 1, by omega⟩ :=
      C.knot_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    have hx_le : x ≤ C.knot ⟨i.val + k + 1, by omega⟩ := hx.trans hknot_le
    have hcont := C.knot_cont (i.val + k) (by omega)
    have hslope : C.slope j ≤ C.slope m := C.slope_antitone (Fin.mk_le_mk.mpr (by omega))
    have hstep : C.evalPiece m x ≤ C.evalPiece j x := by
      have hdiff : C.evalPiece j x - C.evalPiece m x =
          (C.slope m - C.slope j) * (C.knot ⟨i.val + k + 1, by omega⟩ - x) := by
        simp only [evalPiece, m, hmj]
        linarith
      have hnn : 0 ≤ (C.slope m - C.slope j) * (C.knot ⟨i.val + k + 1, by omega⟩ - x) :=
        mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hx_le)
      linarith
    exact h1.trans hstep

/-- Key supporting-line lemma (downward step): for `j ≤ i` and `\underline{P}_i ≤ x`, piece `i`
lies below or on piece `j`. -/
private theorem evalPiece_le_of_ge_index {i j : Fin n} (hji : j ≤ i) {x : ℝ} (hx : C.lo i ≤ x) :
    C.evalPiece i x ≤ C.evalPiece j x := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, i.val = j.val + d := ⟨i.val - j.val, by omega⟩
  induction d generalizing j with
  | zero =>
    have hEq : i = j := Fin.ext (by omega)
    subst hEq
    exact le_rfl
  | succ k ih =>
    have hsucc_lt : j.val + 1 < n := by omega
    let m : Fin n := ⟨j.val + 1, hsucc_lt⟩
    have hmi : m ≤ i := Fin.mk_le_mk.mpr (by omega)
    have h1 : C.evalPiece i x ≤ C.evalPiece m x := ih hmi (by change i.val = (j.val + 1) + k; omega)
    have hknot_le : C.knot ⟨j.val + 1, by omega⟩ ≤ C.lo i :=
      C.knot_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    have hle_x : C.knot ⟨j.val + 1, by omega⟩ ≤ x := hknot_le.trans hx
    have hcont := C.knot_cont j.val hsucc_lt
    have hslope : C.slope m ≤ C.slope j := C.slope_antitone (Fin.mk_le_mk.mpr (by omega))
    have hstep : C.evalPiece m x ≤ C.evalPiece j x := by
      have hdiff : C.evalPiece j x - C.evalPiece m x =
          (C.slope j - C.slope m) * (x - C.knot ⟨j.val + 1, by omega⟩) := by
        simp only [evalPiece, m]
        linarith
      have hnn : 0 ≤ (C.slope j - C.slope m) * (x - C.knot ⟨j.val + 1, by omega⟩) :=
        mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hle_x)
      linarith
    exact h1.trans hstep

/-- Exact active-piece theorem: on segment `[\underline{P}_i, \overline{P}_i]`, the concave
envelope `C.eval x` equals the `i`-th linear piece `A_i x + B_i`. -/
theorem eval_eq_piece_of_mem {i : Fin n} {x : ℝ} (hx : x ∈ Set.Icc (C.lo i) (C.hi i)) :
    C.eval x = C.evalPiece i x := by
  refine le_antisymm (C.eval_le_piece i x) ((C.le_eval_iff x _).mpr fun j ↦ ?_)
  rcases le_total i j with hij | hji
  · exact C.evalPiece_le_of_le_index hij hx.2
  · exact C.evalPiece_le_of_ge_index hji hx.1

/-- For every `x ∈ [0, C.cap]`, there exists a segment index `i : Fin n` such that
`x ∈ [\underline{P}_i, \overline{P}_i]`. -/
theorem exists_mem_piece {x : ℝ} (hx : x ∈ Set.Icc 0 C.cap) :
    ∃ i : Fin n, x ∈ Set.Icc (C.lo i) (C.hi i) := by
  have hS : (Finset.univ.filter fun k : Fin (n + 1) ↦ C.knot k ≤ x).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [C.knot_zero]
    exact hx.1
  let kMax := (Finset.univ.filter fun k : Fin (n + 1) ↦ C.knot k ≤ x).max' hS
  have hkMax_mem : C.knot kMax ≤ x := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
  by_cases hlast : kMax = Fin.last n
  · refine ⟨⟨n - 1, Nat.sub_lt C.pos_pieces Nat.one_pos⟩, ?_, ?_⟩
    · have hle : C.knot ⟨n - 1, by omega⟩ ≤ C.knot kMax := by
        rw [hlast]
        exact C.knot_strictMono.monotone (Fin.mk_le_mk.mpr (by simp))
      exact hle.trans hkMax_mem
    · have hhi : C.hi ⟨n - 1, Nat.sub_lt C.pos_pieces Nat.one_pos⟩ = C.cap := by
        simp only [hi, cap]
        congr 1
        ext
        simp only [Fin.val_succ, Fin.val_last]
        have := C.pos_pieces
        omega
      rw [hhi]
      exact hx.2
  · have hk_lt : kMax.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ kMax.isLt)
      (fun h ↦ hlast (Fin.ext h))
    refine ⟨⟨kMax.val, hk_lt⟩, hkMax_mem, ?_⟩
    by_contra hnot
    push Not at hnot
    let kNext : Fin (n + 1) := ⟨kMax.val + 1, by omega⟩
    have hkNext_mem : kNext ∈ Finset.univ.filter fun k : Fin (n + 1) ↦ C.knot k ≤ x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hnot⟩
    have hle := Finset.le_max' _ kNext hkNext_mem
    have hlt : kMax < kNext := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
    exact not_le_of_gt hlt hle

/-- Global concavity of `C.eval` on `ℝ` (hence also on `[0, \bar{P}^{\mathrm{h}}]`). -/
theorem concaveOn_eval : ConcaveOn ℝ Set.univ C.eval := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [C.le_eval_iff]
  intro i
  have hx := C.eval_le_piece i x
  have hy := C.eval_le_piece i y
  have haff : a * C.evalPiece i x + b * C.evalPiece i y = C.evalPiece i (a * x + b * y) := by
    simp only [evalPiece]
    calc a * (C.slope i * x + C.intercept i) + b * (C.slope i * y + C.intercept i)
        = C.slope i * (a * x + b * y) + (a + b) * C.intercept i := by ring
      _ = C.slope i * (a * x + b * y) + C.intercept i := by rw [hab, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  linarith

/-- Global monotonicity of `C.eval` on `ℝ` (every slope `A_i` is nonnegative). -/
theorem monotone_eval : Monotone C.eval := by
  intro x y hxy
  rw [C.le_eval_iff]
  intro i
  have hpiece : C.evalPiece i x ≤ C.evalPiece i y := by
    simp only [evalPiece]
    have h := mul_le_mul_of_nonneg_left hxy (C.slope_nonneg i)
    linarith
  exact (C.eval_le_piece i x).trans hpiece

/-- Nonnegativity of `C.eval` on `[0, \infty)`. -/
theorem eval_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ C.eval x := by
  have h0 : C.eval 0 = C.intercept ⟨0, C.pos_pieces⟩ := by
    have hmem : (0 : ℝ) ∈ Set.Icc (C.lo ⟨0, C.pos_pieces⟩) (C.hi ⟨0, C.pos_pieces⟩) := by
      refine ⟨?_, ?_⟩
      · simp [lo, C.knot_zero]
      · exact C.knot_nonneg _
    rw [C.eval_eq_piece_of_mem hmem]
    simp [evalPiece]
  calc (0 : ℝ) ≤ C.intercept ⟨0, C.pos_pieces⟩ := C.intercept_zero_nonneg
    _ = C.eval 0 := h0.symm
    _ ≤ C.eval x := C.monotone_eval hx

/-- Value at full capacity `C.cap` equals the last piece evaluated at `C.cap`. -/
theorem eval_cap :
    C.eval C.cap = C.evalPiece ⟨n - 1, Nat.sub_lt C.pos_pieces Nat.one_pos⟩ C.cap := by
  refine C.eval_eq_piece_of_mem ⟨?_, ?_⟩
  · exact C.knot_strictMono.monotone (Fin.mk_le_mk.mpr (by simp))
  · have hhi : C.hi ⟨n - 1, Nat.sub_lt C.pos_pieces Nat.one_pos⟩ = C.cap := by
      simp only [hi, cap]
      congr 1
      ext
      simp only [Fin.val_succ, Fin.val_last]
      have := C.pos_pieces
      omega
    exact hhi.ge

end Basic

/-! ### Extended `(I + 1)`-piece revenue curve (Appendix A) -/

section ExtendedRevenue

variable {n : ℕ} (C : ConcavePwlCurve n)

/-- Extended slope vector `A_0, \dots, A_{n-1}, A_n = 0` indexed by `Fin (n + 1)`, appending the
zero-slope saturation piece above electrolyzer capacity. -/
def extSlope (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then C.slope ⟨i.val, h⟩ else 0

/-- Definitional unfolding of `extSlope`. -/
theorem extSlope_def (i : Fin (n + 1)) :
    C.extSlope i = if h : i.val < n then C.slope ⟨i.val, h⟩ else 0 :=
  rfl

/-- On original pieces `i : Fin n`, `extSlope i.castSucc = slope i`. -/
@[simp, grind =]
theorem extSlope_castSucc (i : Fin n) : C.extSlope i.castSucc = C.slope i := by
  simp [extSlope, i.isLt]

/-- On the excess-renewable piece `Fin.last n`, `extSlope (Fin.last n) = 0`. -/
@[simp, grind =]
theorem extSlope_last : C.extSlope (Fin.last n) = 0 := by
  simp [extSlope]

/-- Extended intercept vector `B_0, \dots, B_{n-1}, B_n = A_{n-1} P_n + B_{n-1}` indexed by
`Fin (n + 1)`, appending the constant full-capacity hydrogen output on the saturation piece. -/
def extIntercept (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then C.intercept ⟨i.val, h⟩
  else C.evalPiece ⟨n - 1, Nat.sub_lt C.pos_pieces Nat.one_pos⟩ C.cap

/-- Definitional unfolding of `extIntercept`. -/
theorem extIntercept_def (i : Fin (n + 1)) :
    C.extIntercept i =
      if h : i.val < n then C.intercept ⟨i.val, h⟩
      else C.evalPiece ⟨n - 1, Nat.sub_lt C.pos_pieces Nat.one_pos⟩ C.cap :=
  rfl

/-- On original pieces `i : Fin n`, `extIntercept i.castSucc = intercept i`. -/
@[simp, grind =]
theorem extIntercept_castSucc (i : Fin n) : C.extIntercept i.castSucc = C.intercept i := by
  simp [extIntercept, i.isLt]

/-- On the excess-renewable piece `Fin.last n`, `extIntercept (Fin.last n) = C.eval C.cap`. -/
@[simp, grind =]
theorem extIntercept_last : C.extIntercept (Fin.last n) = C.eval C.cap := by
  simp [extIntercept, C.eval_cap]

/-- The extended slopes `A_0, \dots, A_{n-1}, 0` remain antitone (non-increasing). -/
theorem extSlope_antitone : Antitone C.extSlope := by
  intro i j hij
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simp only [extSlope, hi, hj, ↓reduceDIte]
      exact C.slope_antitone (Fin.mk_le_mk.mpr hij)
    · simp only [extSlope, hi, hj, ↓reduceDIte]
      exact C.slope_nonneg ⟨i.val, hi⟩
  · have hj : ¬ j.val < n := by omega
    simp [extSlope, hi, hj]

/-- Evaluation of the `i`-th extended affine hydrogen piece `A_i x + B_i` for `i : Fin (n + 1)`. -/
def extPiece (i : Fin (n + 1)) (x : ℝ) : ℝ :=
  C.extSlope i * x + C.extIntercept i

/-- Definitional unfolding of `extPiece`. -/
theorem extPiece_def (i : Fin (n + 1)) (x : ℝ) :
    C.extPiece i x = C.extSlope i * x + C.extIntercept i :=
  rfl

/-- On original pieces `i : Fin n`, `extPiece i.castSucc x = evalPiece i x`. -/
@[simp, grind =]
theorem extPiece_castSucc (i : Fin n) (x : ℝ) : C.extPiece i.castSucc x = C.evalPiece i x := by
  simp [extPiece, evalPiece]

/-- On the saturation piece `Fin.last n`, `extPiece (Fin.last n) x = C.eval C.cap`. -/
@[simp, grind =]
theorem extPiece_last (x : ℝ) : C.extPiece (Fin.last n) x = C.eval C.cap := by
  simp [extPiece]

/-- Extended concave piecewise-linear hydrogen production curve
`\min_{i \in Fin (n+1)} (A_i x + B_i)` incorporating the constant cap piece for
`x \ge \bar{P}^{\mathrm{h}}`. -/
noncomputable def extEval (x : ℝ) : ℝ :=
  (Finset.univ.image fun i : Fin (n + 1) ↦ C.extPiece i x).min' (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `extEval`. -/
theorem extEval_def (x : ℝ) :
    C.extEval x =
      (Finset.univ.image fun i : Fin (n + 1) ↦ C.extPiece i x).min'
        (Finset.univ_nonempty.image _) :=
  rfl

/-- `C.extEval x` is bounded above by every extended piece `extPiece i x`. -/
theorem extEval_le_piece (i : Fin (n + 1)) (x : ℝ) : C.extEval x ≤ C.extPiece i x :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Lower-bound characterization of `C.extEval x`. -/
theorem le_extEval_iff (x y : ℝ) : y ≤ C.extEval x ↔ ∀ i : Fin (n + 1), y ≤ C.extPiece i x := by
  rw [extEval, Finset.le_min'_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Exact equivalence: `C.extEval x = min (C.eval x) (C.eval C.cap)`. -/
theorem extEval_eq_min (x : ℝ) : C.extEval x = min (C.eval x) (C.eval C.cap) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · rw [C.le_eval_iff]
      intro i
      simpa using C.extEval_le_piece i.castSucc x
    · simpa using C.extEval_le_piece (Fin.last n) x
  · rw [C.le_extEval_iff]
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simpa using (min_le_left (C.eval x) (C.eval C.cap)).trans (C.eval_le_piece j x)

/-- Exact correspondence between the `(n + 1)`-piece extended revenue curve and `hydrogenRevenue`:
for every `x ∈ ℝ`, `lamH * C.extEval x = hydrogenRevenue C.eval lamH C.cap x`. -/
theorem mul_extEval_eq_hydrogenRevenue {lamH : ℝ} (x : ℝ) :
    lamH * C.extEval x = hydrogenRevenue C.eval lamH C.cap x := by
  rw [C.extEval_eq_min, hydrogenRevenue_eq_min]
  by_cases hx : x ≤ C.cap
  · have hmin1 : min (C.eval x) (C.eval C.cap) = C.eval x := min_eq_left (C.monotone_eval hx)
    have hmin2 : min x C.cap = x := min_eq_left hx
    rw [hmin1, hmin2, mul_comm]
  · have hge : C.cap ≤ x := le_of_not_ge hx
    have hmin1 : min (C.eval x) (C.eval C.cap) = C.eval C.cap := min_eq_right (C.monotone_eval hge)
    have hmin2 : min x C.cap = C.cap := min_eq_right hge
    rw [hmin1, hmin2, mul_comm]

/-- On original segment `[\underline{P}_i, \overline{P}_i]`, `C.extEval x` equals
`C.extPiece i.castSucc x`. -/
theorem extEval_eq_piece_of_mem {i : Fin n} {x : ℝ} (hx : x ∈ Set.Icc (C.lo i) (C.hi i)) :
    C.extEval x = C.extPiece i.castSucc x := by
  rw [C.extEval_eq_min, extPiece_castSucc]
  have hle : x ≤ C.cap := hx.2.trans (C.knot_strictMono.monotone (Fin.le_last _))
  rw [min_eq_left (C.monotone_eval hle), C.eval_eq_piece_of_mem hx]

/-- Above or at electrolyzer capacity (`C.cap ≤ x`), `C.extEval x` equals the saturation piece
`C.extPiece (Fin.last n) x = C.eval C.cap`. -/
theorem extEval_eq_sat_of_ge {x : ℝ} (hx : C.cap ≤ x) :
    C.extEval x = C.extPiece (Fin.last n) x := by
  rw [C.extEval_eq_min, extPiece_last, min_eq_right (C.monotone_eval hx)]

/-- Extended interval membership predicate: `i : Fin (n + 1)` is active at `x` if either `i < n`
and `x ∈ [\underline{P}_i, \overline{P}_i]`, or `i = Fin.last n` and `C.cap ≤ x`. -/
def IsActiveExtPiece (i : Fin (n + 1)) (x : ℝ) : Prop :=
  if h : i.val < n then x ∈ Set.Icc (C.lo ⟨i.val, h⟩) (C.hi ⟨i.val, h⟩)
  else C.cap ≤ x

/-- Definitional unfolding of `IsActiveExtPiece`. -/
theorem isActiveExtPiece_def (i : Fin (n + 1)) (x : ℝ) :
    C.IsActiveExtPiece i x =
      (if h : i.val < n then x ∈ Set.Icc (C.lo ⟨i.val, h⟩) (C.hi ⟨i.val, h⟩)
       else C.cap ≤ x) :=
  rfl

/-- Characterization of `IsActiveExtPiece` for an original piece `i.castSucc`. -/
@[simp, grind =]
theorem isActiveExtPiece_castSucc (i : Fin n) (x : ℝ) :
    C.IsActiveExtPiece i.castSucc x ↔ x ∈ Set.Icc (C.lo i) (C.hi i) := by
  simp [IsActiveExtPiece, i.isLt]

/-- Characterization of `IsActiveExtPiece` for the saturation piece `Fin.last n`. -/
@[simp, grind =]
theorem isActiveExtPiece_last (x : ℝ) :
    C.IsActiveExtPiece (Fin.last n) x ↔ C.cap ≤ x := by
  simp [IsActiveExtPiece]

/-- Whenever `i : Fin (n + 1)` is active at `x`, `C.extEval x = C.extPiece i x`. -/
theorem extEval_eq_piece_of_isActiveExtPiece {i : Fin (n + 1)} {x : ℝ}
    (hact : C.IsActiveExtPiece i x) :
    C.extEval x = C.extPiece i x := by
  unfold IsActiveExtPiece at hact
  split_ifs at hact with h
  · have hi : i = (⟨i.val, h⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hi]
    exact C.extEval_eq_piece_of_mem hact
  · have hi : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hi]
    exact C.extEval_eq_sat_of_ge hact

/-- Every nonnegative power `0 ≤ x` has an active extended piece `j : Fin (n + 1)`. -/
theorem exists_isActiveExtPiece {x : ℝ} (hx : 0 ≤ x) :
    ∃ j : Fin (n + 1), C.IsActiveExtPiece j x := by
  by_cases hcap : x ≤ C.cap
  · obtain ⟨i, hi⟩ := C.exists_mem_piece ⟨hx, hcap⟩
    exact ⟨i.castSucc, (C.isActiveExtPiece_castSucc i x).mpr hi⟩
  · exact ⟨Fin.last n, (C.isActiveExtPiece_last x).mpr (le_of_not_ge hcap)⟩

end ExtendedRevenue

/-! ### Closed-form opportunity-cost slopes, intercepts, and convex hull -/

section OpportunityCostEnvelope

variable {n : ℕ} (C : ConcavePwlCurve n)

/-- Opportunity-cost slope `\alpha_i = \lambda^{\mathrm{h}} A_i` for extended piece
`i : Fin (n + 1)`. -/
def oppSlope (lamH : ℝ) (i : Fin (n + 1)) : ℝ :=
  lamH * C.extSlope i

/-- Definitional unfolding of `oppSlope`. -/
theorem oppSlope_def (lamH : ℝ) (i : Fin (n + 1)) :
    C.oppSlope lamH i = lamH * C.extSlope i :=
  rfl

/-- Opportunity-cost intercept
`\beta_i = \lambda^{\mathrm{h}} ((A_j - A_i) P^{\mathrm{RES}} + (B_j - B_i))`
relative to an active index `j` for `P^{\mathrm{RES}}`. -/
def oppIntercept (lamH pRES : ℝ) (j i : Fin (n + 1)) : ℝ :=
  lamH * ((C.extSlope j - C.extSlope i) * pRES + (C.extIntercept j - C.extIntercept i))

/-- Definitional unfolding of `oppIntercept`. -/
theorem oppIntercept_def (lamH pRES : ℝ) (j i : Fin (n + 1)) :
    C.oppIntercept lamH pRES j i =
      lamH * ((C.extSlope j - C.extSlope i) * pRES + (C.extIntercept j - C.extIntercept i)) :=
  rfl

/-- Well-definedness at breakpoints: if two indices `j₁, j₂` are both active at `pRES`
(i.e. `pRES` is a shared knot), they produce the exact same intercept `\beta_i`. -/
theorem oppIntercept_independent_of_active_index (lamH pRES : ℝ)
    {j₁ j₂ : Fin (n + 1)} (hj₁ : C.IsActiveExtPiece j₁ pRES) (hj₂ : C.IsActiveExtPiece j₂ pRES)
    (i : Fin (n + 1)) :
    C.oppIntercept lamH pRES j₁ i = C.oppIntercept lamH pRES j₂ i := by
  have h1 : C.extPiece j₁ pRES = C.extPiece j₂ pRES := by
    rw [← C.extEval_eq_piece_of_isActiveExtPiece hj₁, ← C.extEval_eq_piece_of_isActiveExtPiece hj₂]
  simp only [oppIntercept, extPiece] at h1 ⊢
  have h2 : (C.extSlope j₁ - C.extSlope i) * pRES + (C.extIntercept j₁ - C.extIntercept i) =
      (C.extSlope j₂ - C.extSlope i) * pRES + (C.extIntercept j₂ - C.extIntercept i) := by
    linarith
  rw [h2]

/-- Evaluation of the `i`-th affine opportunity-cost piece `\alpha_i p^{\mathrm{DA}} + \beta_i`. -/
def oppPiece (lamH pRES : ℝ) (j i : Fin (n + 1)) (pDA : ℝ) : ℝ :=
  C.oppSlope lamH i * pDA + C.oppIntercept lamH pRES j i

/-- Definitional unfolding of `oppPiece`. -/
theorem oppPiece_def (lamH pRES : ℝ) (j i : Fin (n + 1)) (pDA : ℝ) :
    C.oppPiece lamH pRES j i pDA = C.oppSlope lamH i * pDA + C.oppIntercept lamH pRES j i :=
  rfl

/-- Algebraic difference identity: `\alpha_i p^{\mathrm{DA}} + \beta_i` equals
`\lambda^{\mathrm{h}} (A_j P^{\mathrm{RES}} + B_j)` minus
`\lambda^{\mathrm{h}} (A_i (P^{\mathrm{RES}} - p^{\mathrm{DA}}) + B_i)`. -/
theorem oppPiece_eq_sub_extPiece (lamH pRES : ℝ) (j i : Fin (n + 1)) (pDA : ℝ) :
    C.oppPiece lamH pRES j i pDA =
      lamH * C.extPiece j pRES - lamH * C.extPiece i (pRES - pDA) := by
  simp only [oppPiece, oppSlope, oppIntercept, extPiece]
  ring

/-- The opportunity-cost slopes `\alpha_0 \ge \alpha_1 \ge \dots \ge \alpha_n = 0` are antitone
in the hydrogen-piece index `i` (hence non-decreasing in `p^{\mathrm{DA}}`, since increasing
`p^{\mathrm{DA}}` decreases `p^{\mathrm{h}} = P^{\mathrm{RES}} - p^{\mathrm{DA}}`). -/
theorem oppSlope_antitone {lamH : ℝ} (hlam : 0 ≤ lamH) : Antitone (C.oppSlope lamH) :=
  fun _ _ hij ↦ mul_le_mul_of_nonneg_left (C.extSlope_antitone hij) hlam

/-- The excess-renewable opportunity-cost piece `i = Fin.last n` has slope `\alpha_n = 0`. -/
@[simp, grind =]
theorem oppSlope_last (lamH : ℝ) : C.oppSlope lamH (Fin.last n) = 0 := by
  simp [oppSlope]

/-- Convex piecewise-linear opportunity-cost envelope
`c_{\mathrm{el}}(p^{\mathrm{DA}}) = \max_{i \in Fin (n+1)} (\alpha_i p^{\mathrm{DA}} + \beta_i)`.
This pointwise maximum is the exact convex cost envelope minimized via linear epigraph
inequalities in DC OPF. -/
noncomputable def oppEnvelope (lamH pRES : ℝ) (j : Fin (n + 1)) (pDA : ℝ) : ℝ :=
  (Finset.univ.image fun i : Fin (n + 1) ↦ C.oppPiece lamH pRES j i pDA).max'
    (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `oppEnvelope`. -/
theorem oppEnvelope_def (lamH pRES : ℝ) (j : Fin (n + 1)) (pDA : ℝ) :
    C.oppEnvelope lamH pRES j pDA =
      (Finset.univ.image fun i : Fin (n + 1) ↦ C.oppPiece lamH pRES j i pDA).max'
        (Finset.univ_nonempty.image _) :=
  rfl

/-- Every affine piece `\alpha_i p^{\mathrm{DA}} + \beta_i` lower-bounds `oppEnvelope`. -/
theorem oppPiece_le_oppEnvelope (lamH pRES : ℝ) (j i : Fin (n + 1)) (pDA : ℝ) :
    C.oppPiece lamH pRES j i pDA ≤ C.oppEnvelope lamH pRES j pDA := by
  rw [oppEnvelope]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun k : Fin (n + 1) ↦ C.oppPiece lamH pRES j k pDA)
      (Finset.mem_univ i))

/-- Upper-bound / epigraph characterization of `oppEnvelope`:
`c_{\mathrm{el}}(p^{\mathrm{DA}}) \le c` holds iff `\alpha_i p^{\mathrm{DA}} + \beta_i \le c`
for every piece `i`. -/
theorem oppEnvelope_le_iff (lamH pRES : ℝ) (j : Fin (n + 1)) (pDA c : ℝ) :
    C.oppEnvelope lamH pRES j pDA ≤ c ↔
      ∀ i : Fin (n + 1), C.oppPiece lamH pRES j i pDA ≤ c := by
  rw [oppEnvelope, Finset.max'_le_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Exact envelope theorem: for any `0 ≤ lamH` and active index `j` of `pRES`, the convex
piecewise-linear max-envelope `oppEnvelope lamH pRES j pDA` equals the exact opportunity cost
`opportunityCost C.eval lamH C.cap pRES pDA` for every `pDA : ℝ`. -/
theorem oppEnvelope_eq_opportunityCost {lamH pRES : ℝ} (hlam : 0 ≤ lamH)
    {j : Fin (n + 1)} (hj : C.IsActiveExtPiece j pRES) (pDA : ℝ) :
    C.oppEnvelope lamH pRES j pDA = opportunityCost C.eval lamH C.cap pRES pDA := by
  rw [opportunityCost_def, ← C.mul_extEval_eq_hydrogenRevenue pRES,
    ← C.mul_extEval_eq_hydrogenRevenue (pRES - pDA),
    C.extEval_eq_piece_of_isActiveExtPiece hj]
  refine le_antisymm ?_ ?_
  · rw [C.oppEnvelope_le_iff]
    intro i
    rw [C.oppPiece_eq_sub_extPiece]
    have hle := mul_le_mul_of_nonneg_left (C.extEval_le_piece i (pRES - pDA)) hlam
    linarith
  · have hmem := Finset.min'_mem
      (Finset.univ.image fun i : Fin (n + 1) ↦ C.extPiece i (pRES - pDA))
      (Finset.univ_nonempty.image _)
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    have hEq : C.extEval (pRES - pDA) = C.extPiece i (pRES - pDA) := hi.symm
    rw [hEq, ← C.oppPiece_eq_sub_extPiece lamH pRES j i pDA]
    exact C.oppPiece_le_oppEnvelope lamH pRES j i pDA

/-- Active reflected-segment formula: when `0 ≤ lamH`, `j` is active at `pRES`, and
`pDA ∈ [pRES - \overline{P}_i, pRES - \underline{P}_i]` for an original piece `i : Fin n`,
`oppEnvelope` equals `\alpha_i p^{\mathrm{DA}} + \beta_i`. -/
theorem oppEnvelope_eq_piece_of_mem {lamH pRES : ℝ} (hlam : 0 ≤ lamH)
    {j : Fin (n + 1)} (hj : C.IsActiveExtPiece j pRES)
    {i : Fin n} {pDA : ℝ} (hpDA : pDA ∈ Set.Icc (pRES - C.hi i) (pRES - C.lo i)) :
    C.oppEnvelope lamH pRES j pDA = C.oppPiece lamH pRES j i.castSucc pDA := by
  rw [C.oppEnvelope_eq_opportunityCost hlam hj pDA, opportunityCost_def,
    ← C.mul_extEval_eq_hydrogenRevenue pRES, ← C.mul_extEval_eq_hydrogenRevenue (pRES - pDA),
    C.extEval_eq_piece_of_isActiveExtPiece hj, C.oppPiece_eq_sub_extPiece]
  have hsub : pRES - pDA ∈ Set.Icc (C.lo i) (C.hi i) := ⟨by linarith [hpDA.2], by linarith [hpDA.1]⟩
  rw [C.extEval_eq_piece_of_mem hsub]

/-- Origin-intercept property: `oppEnvelope` always vanishes at `pDA = 0` when `0 ≤ lamH` and `j`
is active at `pRES`. -/
@[simp, grind =]
theorem oppEnvelope_zero {lamH pRES : ℝ} (hlam : 0 ≤ lamH)
    {j : Fin (n + 1)} (hj : C.IsActiveExtPiece j pRES) :
    C.oppEnvelope lamH pRES j 0 = 0 := by
  rw [C.oppEnvelope_eq_opportunityCost hlam hj 0, opportunityCost_zero]

/-- Excess-renewable regime (`pRES ≥ C.cap`): on `[0, pRES - C.cap]`, the saturation piece
`Fin.last n` is active with zero slope and zero intercept, so the opportunity cost evaluates
identically to `0`. -/
theorem oppEnvelope_eq_zero_of_excess {lamH pRES pDA : ℝ} (hlam : 0 ≤ lamH)
    (hexcess : C.cap ≤ pRES) (hpDA : pDA ≤ pRES - C.cap) :
    C.oppEnvelope lamH pRES (Fin.last n) pDA = 0 := by
  have hj : C.IsActiveExtPiece (Fin.last n) pRES := (C.isActiveExtPiece_last pRES).mpr hexcess
  rw [C.oppEnvelope_eq_opportunityCost hlam hj pDA]
  exact opportunityCost_eq_zero_of_excess hexcess hpDA

/-- Insufficient-renewable regime: for nonpositive day-ahead net exports `pDA ≤ 0` (representing
electricity imports), the opportunity-cost curve is nonpositive, reflecting positive
willingness-to-pay for imported electricity. -/
theorem oppEnvelope_neg_import_of_lt_cap {lamH pRES pDA : ℝ} (hlam : 0 ≤ lamH)
    (hRES : 0 ≤ pRES) {j : Fin (n + 1)} (hj : C.IsActiveExtPiece j pRES)
    (hpDA : pDA ≤ 0) :
    C.oppEnvelope lamH pRES j pDA ≤ 0 := by
  rw [C.oppEnvelope_eq_opportunityCost hlam hj pDA]
  exact opportunityCost_nonpos_of_nonpos hlam C.cap_nonneg
    (C.monotone_eval.monotoneOn _) hRES hpDA

/-- Global convexity of the piecewise-linear opportunity-cost envelope `oppEnvelope` on `ℝ`
(as the pointwise maximum of finitely many affine functions). -/
theorem convexOn_oppEnvelope (lamH pRES : ℝ) (j : Fin (n + 1)) :
    ConvexOn ℝ Set.univ (C.oppEnvelope lamH pRES j) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [C.oppEnvelope_le_iff]
  intro i
  have hx := C.oppPiece_le_oppEnvelope lamH pRES j i x
  have hy := C.oppPiece_le_oppEnvelope lamH pRES j i y
  have haff :
      C.oppPiece lamH pRES j i (a * x + b * y) =
        a * C.oppPiece lamH pRES j i x + b * C.oppPiece lamH pRES j i y := by
    simp only [oppPiece]
    calc C.oppSlope lamH i * (a * x + b * y) + C.oppIntercept lamH pRES j i
        = C.oppSlope lamH i * (a * x + b * y) + (a + b) * C.oppIntercept lamH pRES j i := by
            rw [hab, one_mul]
      _ = a * (C.oppSlope lamH i * x + C.oppIntercept lamH pRES j i) +
            b * (C.oppSlope lamH i * y + C.oppIntercept lamH pRES j i) := by ring
  rw [haff]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  linarith

/-- Interior segment derivative: on the open reflected segment
`pDA ∈ (pRES - \overline{P}_i, pRES - \underline{P}_i)`, `oppEnvelope` has derivative
`\alpha_i = \lambda^{\mathrm{h}} A_i`. -/
theorem hasDerivAt_oppEnvelope_of_mem_Ioo {lamH pRES : ℝ} (hlam : 0 ≤ lamH)
    {j : Fin (n + 1)} (hj : C.IsActiveExtPiece j pRES)
    {i : Fin n} {pDA : ℝ} (hpDA : pDA ∈ Set.Ioo (pRES - C.hi i) (pRES - C.lo i)) :
    HasDerivAt (C.oppEnvelope lamH pRES j) (C.oppSlope lamH i.castSucc) pDA := by
  have hlin : HasDerivAt (fun x : ℝ ↦ C.oppPiece lamH pRES j i.castSucc x)
      (C.oppSlope lamH i.castSucc) pDA := by
    unfold oppPiece
    simpa using (HasDerivAt.const_mul (C.oppSlope lamH i.castSucc) (hasDerivAt_id pDA)).add_const
      (C.oppIntercept lamH pRES j i.castSucc)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hpDA] with x hx
  exact C.oppEnvelope_eq_piece_of_mem hlam hj ⟨le_of_lt hx.1, le_of_lt hx.2⟩

/-- In the interior of reflected segment `i`, the marginal opportunity cost of the piecewise-linear
hydrogen curve equals `\lambda^{\mathrm{h}} A_i`. -/
theorem marginalOpportunityCost_eq_oppSlope_of_mem_Ioo {lamH pRES : ℝ} (hlam : 0 ≤ lamH)
    {i : Fin n} {pDA : ℝ} (hRES : 0 ≤ pRES)
    (hpDA : pDA ∈ Set.Ioo (pRES - C.hi i) (pRES - C.lo i)) :
    marginalOpportunityCost C.eval lamH C.cap pRES pDA = lamH * C.slope i := by
  obtain ⟨j, hj⟩ := C.exists_isActiveExtPiece hRES
  have hfun : opportunityCost C.eval lamH C.cap pRES = C.oppEnvelope lamH pRES j := by
    funext x
    exact (C.oppEnvelope_eq_opportunityCost hlam hj x).symm
  rw [marginalOpportunityCost_def, hfun]
  simpa [oppSlope] using (C.hasDerivAt_oppEnvelope_of_mem_Ioo hlam hj hpDA).deriv

end OpportunityCostEnvelope

end ConcavePwlCurve

/-! ### Closed-interval indicator sum at interior breakpoints -/

/-- Literal closed-interval indicator sum
`\sum_{i \in Fin n} (A_i x + B_i) \mathbf{1}_{x \in [\underline{P}_i, \overline{P}_i]}` over
contiguous closed segments sharing interior knots. -/
noncomputable def closedIntervalIndicatorSum {n : ℕ} (C : ConcavePwlCurve n) (x : ℝ) : ℝ :=
  ∑ i : Fin n, if x ∈ Set.Icc (C.lo i) (C.hi i) then C.evalPiece i x else 0

/-- Definitional unfolding of `closedIntervalIndicatorSum`. -/
theorem closedIntervalIndicatorSum_def {n : ℕ} (C : ConcavePwlCurve n) (x : ℝ) :
    closedIntervalIndicatorSum C x =
      ∑ i : Fin n, if x ∈ Set.Icc (C.lo i) (C.hi i) then C.evalPiece i x else 0 :=
  rfl

/-- Concrete 2-piece concave curve witnessing that the literal closed-interval indicator sum
double-counts the shared interior breakpoint `x = 1`, returning `2 * h(1) = 4` instead of
`h(1) = 2`, whereas `ConcavePwlCurve.eval` returns `2` cleanly. -/
theorem closedIntervalIndicatorSum_double_counts_knot :
    ∃ (C : ConcavePwlCurve 2),
      C.eval 1 = 2 ∧ closedIntervalIndicatorSum C 1 = 4 := by
  let C : ConcavePwlCurve 2 :=
    { pos_pieces := by omega
      knot := ![0, 1, 2]
      slope := ![2, 1]
      intercept := ![0, 1]
      knot_zero := rfl
      knot_strictMono := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
      slope_antitone := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
      slope_nonneg := by
        intro a
        fin_cases a <;> norm_num
      knot_cont := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        norm_num
      intercept_zero_nonneg := by norm_num }
  refine ⟨C, ?_, ?_⟩
  · have hmem : (1 : ℝ) ∈ Set.Icc (C.lo 0) (C.hi 0) := by
      simp [ConcavePwlCurve.lo, ConcavePwlCurve.hi, C]
    rw [C.eval_eq_piece_of_mem hmem]
    simp [ConcavePwlCurve.evalPiece, C]
  · rw [closedIntervalIndicatorSum, Fin.sum_univ_two]
    have h0 : (1 : ℝ) ∈ Set.Icc (C.lo 0) (C.hi 0) := by
      simp [ConcavePwlCurve.lo, ConcavePwlCurve.hi, C]
    have h1 : (1 : ℝ) ∈ Set.Icc (C.lo 1) (C.hi 1) := by
      simp [ConcavePwlCurve.lo, ConcavePwlCurve.hi, C]
    simp [h0, h1, ConcavePwlCurve.evalPiece, C]
    norm_num

end Papers.arxiv_2501_16844
