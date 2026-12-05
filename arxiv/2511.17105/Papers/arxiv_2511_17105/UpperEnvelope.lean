module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper Envelope of Affine Profit Functions and Lower Convex Hull

This module formalizes Section 7.5 (`subsec:upenv`, Algorithms 4–6: `alg:profit`, `alg:rl`,
`alg:dom`) and the lower-convex-hull duality remark of Section 7.1 (`main.tex:458`, citing
de Berg et al., 2000) of Agnetis–Leus–Perneel–Salvadori (`arXiv:2511.17105`).

## Main definitions

* `Papers.arxiv_2511_17105.AffineLine`: an affine function `y = a x + b` with evaluation
  `AffineLine.eval`, intersection abscissa `AffineLine.intersectX`, and dual point
  `AffineLine.dualPoint = (a, -b)`.
* `Papers.arxiv_2511_17105.envelopeEval`: pointwise maximum of a list of affine lines.
* `Papers.arxiv_2511_17105.IsUpperEnvelope`: invariant of a strictly slope-sorted list of affine
  lines whose consecutive intersections are strictly increasing inside `(lo, hi)`.
* `Papers.arxiv_2511_17105.trimUpperBound`, `Papers.arxiv_2511_17105.trimLowerBound`:
  Section 7.5 bound-tightening routines (`main.tex:702`).
* `Papers.arxiv_2511_17105.insertLine`, `Papers.arxiv_2511_17105.buildUpperEnvelope`:
  repaired Algorithms 4–6 (`alg:profit`, `alg:rl`, `alg:dom`).

## Main results

* `Papers.arxiv_2511_17105.upperEnvelope_iff_lowerSupport_convexHull` and
  `Papers.arxiv_2511_17105.dominated_iff_dualPoint_above_chord`: equivalence between the upper
  envelope of `{y = a_i x + b_i}` and the lower convex hull of `{(a_i, -b_i)}` (`main.tex:458`).
* `Papers.arxiv_2511_17105.trimUpperBound_isUpperEnvelope`,
  `Papers.arxiv_2511_17105.trimUpperBound_envelopeEval`,
  `Papers.arxiv_2511_17105.trimLowerBound_isUpperEnvelope`,
  `Papers.arxiv_2511_17105.trimLowerBound_envelopeEval`: correctness of range trimming.
* `Papers.arxiv_2511_17105.insertLine_isUpperEnvelope`,
  `Papers.arxiv_2511_17105.insertLine_envelopeEval`,
  `Papers.arxiv_2511_17105.buildUpperEnvelope_isUpperEnvelope`,
  `Papers.arxiv_2511_17105.buildUpperEnvelope_envelopeEval`: correctness of Algorithms 4–6.
* `Papers.arxiv_2511_17105.alg5_boundary_counterexample`: Case-1 witness that strict boundary
  tests `a* > a_{|F*|}` / `a* < a_1` in Algorithm 5 (`main.tex:735, 742`) produce empty `min`/`max`
  sets when `a*` matches an extreme slope with `b* > b_i`.
* `Papers.arxiv_2511_17105.strict_envelope_preserves_max_of_lt`: on any non-degenerate interval
  `[lo, hi]` (`lo < hi`), strict dominance pruning over distinct affine lines preserves the exact
  upper envelope.
-/

namespace Papers.arxiv_2511_17105

public section

/-! ## Affine Lines and Intersection Geometry -/

/-- An affine function `x ↦ slope * x + intercept` (Section 7.5, `y = a_i · x + b_i`). -/
@[ext]
structure AffineLine where
  /-- Slope `a_i`. -/
  slope : ℝ
  /-- Intercept `b_i`. -/
  intercept : ℝ

namespace AffineLine

/-- Evaluation of an affine line `L` at `x`: `L.slope * x + L.intercept`. -/
def eval (L : AffineLine) (x : ℝ) : ℝ :=
  L.slope * x + L.intercept

/-- Abscissa `(b₁ - b₂) / (a₂ - a₁)` where two non-parallel affine lines intersect. -/
noncomputable def intersectX (L₁ L₂ : AffineLine) : ℝ :=
  (L₁.intercept - L₂.intercept) / (L₂.slope - L₁.slope)

/-- Dual point `(a, -b) ∈ ℝ × ℝ` associated with `y = a x + b` (`main.tex:458`). -/
def dualPoint (L : AffineLine) : ℝ × ℝ :=
  (L.slope, -L.intercept)

theorem eval_eq (L : AffineLine) (x : ℝ) : L.eval x = L.slope * x + L.intercept := by rfl

theorem intersectX_eq (L₁ L₂ : AffineLine) :
    L₁.intersectX L₂ = (L₁.intercept - L₂.intercept) / (L₂.slope - L₁.slope) := by rfl

theorem dualPoint_eq (L : AffineLine) : L.dualPoint = (L.slope, -L.intercept) := by rfl

theorem intersectX_symm (L₁ L₂ : AffineLine) : L₁.intersectX L₂ = L₂.intersectX L₁ := by
  unfold intersectX
  have h1 : L₁.intercept - L₂.intercept = -(L₂.intercept - L₁.intercept) := by ring
  have h2 : L₂.slope - L₁.slope = -(L₁.slope - L₂.slope) := by ring
  rw [h1, h2, neg_div_neg_eq]

/-- Two lines with `L₁.slope < L₂.slope` satisfy `L₁(x) ≤ L₂(x) ↔ intersectX L₁ L₂ ≤ x`. -/
theorem eval_le_iff_of_slope_lt {L₁ L₂ : AffineLine} (h : L₁.slope < L₂.slope) (x : ℝ) :
    L₁.eval x ≤ L₂.eval x ↔ L₁.intersectX L₂ ≤ x := by
  have hpos : 0 < L₂.slope - L₁.slope := sub_pos.mpr h
  rw [eval, eval, intersectX, div_le_iff₀ hpos]
  constructor <;> intro hx <;> nlinarith

/-- Two lines with `L₁.slope < L₂.slope` satisfy `L₁(x) < L₂(x) ↔ intersectX L₁ L₂ < x`. -/
theorem eval_lt_iff_of_slope_lt {L₁ L₂ : AffineLine} (h : L₁.slope < L₂.slope) (x : ℝ) :
    L₁.eval x < L₂.eval x ↔ L₁.intersectX L₂ < x := by
  have hpos : 0 < L₂.slope - L₁.slope := sub_pos.mpr h
  rw [eval, eval, intersectX, div_lt_iff₀ hpos]
  constructor <;> intro hx <;> nlinarith

/-- Two lines with `L₁.slope < L₂.slope` satisfy `L₂(x) ≤ L₁(x) ↔ x ≤ intersectX L₁ L₂`. -/
theorem eval_ge_iff_of_slope_lt {L₁ L₂ : AffineLine} (h : L₁.slope < L₂.slope) (x : ℝ) :
    L₂.eval x ≤ L₁.eval x ↔ x ≤ L₁.intersectX L₂ := by
  rw [← not_lt, ← not_lt, eval_lt_iff_of_slope_lt h]

/-- Two lines with `L₁.slope < L₂.slope` satisfy `L₂(x) < L₁(x) ↔ x < intersectX L₁ L₂`. -/
theorem eval_gt_iff_of_slope_lt {L₁ L₂ : AffineLine} (h : L₁.slope < L₂.slope) (x : ℝ) :
    L₂.eval x < L₁.eval x ↔ x < L₁.intersectX L₂ := by
  rw [← not_le, ← not_le, eval_le_iff_of_slope_lt h]

/-- Two non-parallel lines take equal values at their intersection abscissa. -/
theorem eval_intersectX_eq {L₁ L₂ : AffineLine} (h : L₁.slope ≠ L₂.slope) :
    L₁.eval (L₁.intersectX L₂) = L₂.eval (L₁.intersectX L₂) := by
  have hne : L₂.slope - L₁.slope ≠ 0 := sub_ne_zero.mpr h.symm
  unfold eval intersectX
  field_simp [hne]
  ring

/-- **Convex-combination identity for pairwise intersections**: for any three lines with distinct
slopes, `(a₃ - a₁) x₁₃ = (a₂ - a₁) x₁₂ + (a₃ - a₂) x₂₃`. -/
theorem intersectX_convex_comb {L₁ L₂ L₃ : AffineLine}
    (h₁₂ : L₁.slope ≠ L₂.slope) (h₂₃ : L₂.slope ≠ L₃.slope) (h₁₃ : L₁.slope ≠ L₃.slope) :
    (L₃.slope - L₁.slope) * L₁.intersectX L₃ =
      (L₂.slope - L₁.slope) * L₁.intersectX L₂ + (L₃.slope - L₂.slope) * L₂.intersectX L₃ := by
  have d₁₂ : L₂.slope - L₁.slope ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have d₂₃ : L₃.slope - L₂.slope ≠ 0 := sub_ne_zero.mpr h₂₃.symm
  have d₁₃ : L₃.slope - L₁.slope ≠ 0 := sub_ne_zero.mpr h₁₃.symm
  unfold intersectX
  rw [mul_div_cancel₀ _ d₁₃, mul_div_cancel₀ _ d₁₂, mul_div_cancel₀ _ d₂₃]
  ring

/-- For `a₁ < a₂ < a₃`, `x₁₂ < x₂₃ ↔ x₁₂ < x₁₃`. -/
theorem intersectX_lt_iff_left {L₁ L₂ L₃ : AffineLine}
    (h₁₂ : L₁.slope < L₂.slope) (h₂₃ : L₂.slope < L₃.slope) :
    L₁.intersectX L₂ < L₂.intersectX L₃ ↔ L₁.intersectX L₂ < L₁.intersectX L₃ := by
  have hc := intersectX_convex_comb h₁₂.ne h₂₃.ne (h₁₂.trans h₂₃).ne
  have d₁₂ : 0 < L₂.slope - L₁.slope := sub_pos.mpr h₁₂
  have d₂₃ : 0 < L₃.slope - L₂.slope := sub_pos.mpr h₂₃
  have hsum : L₃.slope - L₁.slope = (L₂.slope - L₁.slope) + (L₃.slope - L₂.slope) := by ring
  constructor <;> intro h <;> nlinarith

/-- For `a₁ < a₂ < a₃`, `x₁₂ < x₂₃ ↔ x₁₃ < x₂₃`. -/
theorem intersectX_lt_iff_right {L₁ L₂ L₃ : AffineLine}
    (h₁₂ : L₁.slope < L₂.slope) (h₂₃ : L₂.slope < L₃.slope) :
    L₁.intersectX L₂ < L₂.intersectX L₃ ↔ L₁.intersectX L₃ < L₂.intersectX L₃ := by
  have hc := intersectX_convex_comb h₁₂.ne h₂₃.ne (h₁₂.trans h₂₃).ne
  have d₁₂ : 0 < L₂.slope - L₁.slope := sub_pos.mpr h₁₂
  have d₂₃ : 0 < L₃.slope - L₂.slope := sub_pos.mpr h₂₃
  have hsum : L₃.slope - L₁.slope = (L₂.slope - L₁.slope) + (L₃.slope - L₂.slope) := by ring
  constructor <;> intro h <;> nlinarith

/-- For `a₁ < a₂ < a₃`, `x₂₃ ≤ x₁₂ ↔ x₁₃ ≤ x₁₂`. -/
theorem intersectX_le_iff_left {L₁ L₂ L₃ : AffineLine}
    (h₁₂ : L₁.slope < L₂.slope) (h₂₃ : L₂.slope < L₃.slope) :
    L₂.intersectX L₃ ≤ L₁.intersectX L₂ ↔ L₁.intersectX L₃ ≤ L₁.intersectX L₂ := by
  rw [← not_lt, ← not_lt, intersectX_lt_iff_left h₁₂ h₂₃]

/-- For `a₁ < a₂ < a₃`, `x₂₃ ≤ x₁₂ ↔ x₂₃ ≤ x₁₃`. -/
theorem intersectX_le_iff_right {L₁ L₂ L₃ : AffineLine}
    (h₁₂ : L₁.slope < L₂.slope) (h₂₃ : L₂.slope < L₃.slope) :
    L₂.intersectX L₃ ≤ L₁.intersectX L₂ ↔ L₂.intersectX L₃ ≤ L₁.intersectX L₃ := by
  rw [← not_lt, ← not_lt, intersectX_lt_iff_right h₁₂ h₂₃]

end AffineLine

/-! ## Lower Convex Hull Equivalence (`main.tex:458`) -/

/-- **Upper Envelope ↔ Lower Convex Hull Duality (`main.tex:458`, de Berg et al. 2000)**:
a line `L₀ ∈ F` attains the upper envelope of `F` at `x` if and only if its dual point
`L₀.dualPoint = (a₀, -b₀)` minimizes the linear functional `(a, y) ↦ y - x * a` over the entire
convex hull of `AffineLine.dualPoint '' F` (i.e., lies on the lower convex hull supported by slope
`x`). -/
theorem upperEnvelope_iff_lowerSupport_convexHull (F : Finset AffineLine) (L₀ : AffineLine)
    (x : ℝ) :
    (∀ L ∈ F, L.eval x ≤ L₀.eval x) ↔
      ∀ p ∈ convexHull ℝ (AffineLine.dualPoint '' (F : Set AffineLine)),
        L₀.dualPoint.2 - x * L₀.dualPoint.1 ≤ p.2 - x * p.1 := by
  let S : Set (ℝ × ℝ) := AffineLine.dualPoint '' (F : Set AffineLine)
  let H : Set (ℝ × ℝ) := {p | L₀.dualPoint.2 - x * L₀.dualPoint.1 ≤ p.2 - x * p.1}
  have hH_conv : Convex ℝ H := by
    intro p hp q hq a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    have h1 := mul_le_mul_of_nonneg_left hp ha
    have h2 := mul_le_mul_of_nonneg_left hq hb
    have h3 : a * (L₀.dualPoint.2 - x * L₀.dualPoint.1) +
        b * (L₀.dualPoint.2 - x * L₀.dualPoint.1) = L₀.dualPoint.2 - x * L₀.dualPoint.1 := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hmem_iff : ∀ L : AffineLine,
      L.eval x ≤ L₀.eval x ↔ L₀.dualPoint.2 - x * L₀.dualPoint.1 ≤
        L.dualPoint.2 - x * L.dualPoint.1 := by
    intro L; simp only [AffineLine.eval, AffineLine.dualPoint]; constructor <;> intro h <;> linarith
  constructor
  · intro hmax
    exact convexHull_min (by rintro _ ⟨L, hLF, rfl⟩; exact (hmem_iff L).mp (hmax L hLF)) hH_conv
  · intro hsupp L hLF
    exact (hmem_iff L).mpr (hsupp L.dualPoint (subset_convexHull ℝ S ⟨L, hLF, rfl⟩))

/-- **Three-Line Dominance ↔ Dual-Point Above Chord (`main.tex:458`)**: for `a₁ < a₂ < a₃`, the
middle line `L₂` is globally dominated by `max L₁ L₃` if and only if `x₂₃ ≤ x₁₂`, which holds if
and only if the dual point `(a₂, -b₂)` lies on or above the segment joining `(a₁, -b₁)` and
`(a₃, -b₃)`. -/
theorem dominated_iff_dualPoint_above_chord {L₁ L₂ L₃ : AffineLine}
    (h₁₂ : L₁.slope < L₂.slope) (h₂₃ : L₂.slope < L₃.slope) :
    ((∀ x : ℝ, L₂.eval x ≤ max (L₁.eval x) (L₃.eval x)) ↔
        L₂.intersectX L₃ ≤ L₁.intersectX L₂) ∧
    (L₂.intersectX L₃ ≤ L₁.intersectX L₂ ↔
        (L₂.slope - L₁.slope) * (L₃.dualPoint.2 - L₁.dualPoint.2) ≤
          (L₃.slope - L₁.slope) * (L₂.dualPoint.2 - L₁.dualPoint.2)) := by
  have d₁₂ : 0 < L₂.slope - L₁.slope := sub_pos.mpr h₁₂
  have d₂₃ : 0 < L₃.slope - L₂.slope := sub_pos.mpr h₂₃
  constructor
  · constructor
    · intro hdom
      by_contra hlt
      push Not at hlt
      let x := (L₁.intersectX L₂ + L₂.intersectX L₃) / 2
      have h1 : L₁.eval x < L₂.eval x :=
        (AffineLine.eval_lt_iff_of_slope_lt h₁₂ x).mpr (by dsimp [x]; linarith)
      have h3 : L₃.eval x < L₂.eval x :=
        (AffineLine.eval_gt_iff_of_slope_lt h₂₃ x).mpr (by dsimp [x]; linarith)
      exact not_lt.mpr (hdom x) (max_lt h1 h3)
    · intro hle x
      rcases le_or_gt x (L₁.intersectX L₂) with hx | hx
      · exact le_trans ((AffineLine.eval_ge_iff_of_slope_lt h₁₂ x).mpr hx) (le_max_left _ _)
      · exact le_trans ((AffineLine.eval_le_iff_of_slope_lt h₂₃ x).mpr (hle.trans hx.le))
          (le_max_right _ _)
  · simp only [AffineLine.intersectX, AffineLine.dualPoint]
    rw [div_le_div_iff₀ d₂₃ d₁₂]
    constructor <;> intro h <;> nlinarith

/-! ## Upper Envelope Representation and Invariant -/

/-- Pointwise maximum of a list of affine lines at `x` (returning `0` on the empty list). -/
def envelopeEval : List AffineLine → ℝ → ℝ
  | [], _ => 0
  | [L], x => L.eval x
  | L :: L' :: rest, x => max (L.eval x) (envelopeEval (L' :: rest) x)

theorem envelopeEval_singleton (L : AffineLine) (x : ℝ) :
    envelopeEval [L] x = L.eval x := by rfl

theorem envelopeEval_cons_ne_nil (L : AffineLine) {F : List AffineLine} (hF : F ≠ []) (x : ℝ) :
    envelopeEval (L :: F) x = max (L.eval x) (envelopeEval F x) := by
  cases F with
  | nil => exact absurd rfl hF
  | cons L' rest => rfl

/-- Every line in `F` is bounded above by `envelopeEval F x`. -/
theorem eval_le_envelopeEval {F : List AffineLine} {L : AffineLine} (hL : L ∈ F) (x : ℝ) :
    L.eval x ≤ envelopeEval F x := by
  induction F with
  | nil => cases hL
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hL
      rw [hL, envelopeEval_singleton]
    | cons b tail =>
      rw [envelopeEval_cons_ne_nil a (List.cons_ne_nil b tail)]
      rcases List.mem_cons.mp hL with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)

/-- For a nonempty list `F`, `envelopeEval F x` is bounded by `M` if every line in `F` is. -/
theorem envelopeEval_le_iff {F : List AffineLine} (hF : F ≠ []) (x M : ℝ) :
    envelopeEval F x ≤ M ↔ ∀ L ∈ F, L.eval x ≤ M := by
  induction F with
  | nil => exact absurd rfl hF
  | cons a rest ih =>
    cases rest with
    | nil => simp [envelopeEval_singleton]
    | cons b tail =>
      rw [envelopeEval_cons_ne_nil a (List.cons_ne_nil b tail), max_le_iff,
        ih (List.cons_ne_nil b tail)]
      simp

/-- For a nonempty list `F`, `envelopeEval F x` is attained by some `L ∈ F`. -/
theorem exists_mem_envelopeEval_eq {F : List AffineLine} (hF : F ≠ []) (x : ℝ) :
    ∃ L ∈ F, envelopeEval F x = L.eval x := by
  induction F with
  | nil => exact absurd rfl hF
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, List.mem_singleton_self a, rfl⟩
    | cons b tail =>
      rw [envelopeEval_cons_ne_nil a (List.cons_ne_nil b tail)]
      obtain ⟨L, hL, hLeq⟩ := ih (List.cons_ne_nil b tail)
      rcases le_total (a.eval x) (envelopeEval (b :: tail) x) with h | h
      · exact ⟨L, List.mem_cons_of_mem a hL, (max_eq_right h).trans hLeq⟩
      · exact ⟨a, List.mem_cons_self, max_eq_left h⟩

/-- Pointwise maximum over an appended pair of nonempty lists. -/
theorem envelopeEval_append {F₁ F₂ : List AffineLine} (h₁ : F₁ ≠ []) (h₂ : F₂ ≠ []) (x : ℝ) :
    envelopeEval (F₁ ++ F₂) x = max (envelopeEval F₁ x) (envelopeEval F₂ x) := by
  apply le_antisymm
  · rw [envelopeEval_le_iff (List.append_ne_nil_of_left_ne_nil h₁ F₂)]
    intro L hL
    rcases List.mem_append.mp hL with h | h
    · exact (eval_le_envelopeEval h x).trans (le_max_left _ _)
    · exact (eval_le_envelopeEval h x).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [envelopeEval_le_iff h₁]
      intro L hL
      exact eval_le_envelopeEval (List.mem_append_left F₂ hL) x
    · rw [envelopeEval_le_iff h₂]
      intro L hL
      exact eval_le_envelopeEval (List.mem_append_right F₁ hL) x

/-- Pointwise maximum is invariant under reversing the list. -/
theorem envelopeEval_reverse {F : List AffineLine} (hF : F ≠ []) (x : ℝ) :
    envelopeEval F.reverse x = envelopeEval F x := by
  apply le_antisymm
  · rw [envelopeEval_le_iff (List.reverse_ne_nil_iff.mpr hF)]
    intro L hL
    exact eval_le_envelopeEval (List.mem_reverse.mp hL) x
  · rw [envelopeEval_le_iff hF]
    intro L hL
    exact eval_le_envelopeEval (List.mem_reverse.mpr hL) x

/-- Recursive invariant specifying that `F` is a non-empty list of affine lines in strictly
increasing slope order whose consecutive intersection abscissae form a strictly increasing chain
inside the open interval `(lo, hi)`. (When `F = [L]`, this holds for all `lo ≤ hi`, including the
degenerate singleton `lo = hi`.) -/
def IsUpperEnvelope (lo hi : ℝ) : List AffineLine → Prop
  | [] => False
  | [_] => lo ≤ hi
  | L₁ :: L₂ :: rest =>
      L₁.slope < L₂.slope ∧
      lo < L₁.intersectX L₂ ∧
      L₁.intersectX L₂ < hi ∧
      IsUpperEnvelope (L₁.intersectX L₂) hi (L₂ :: rest)

theorem IsUpperEnvelope.ne_nil {lo hi : ℝ} {F : List AffineLine} (h : IsUpperEnvelope lo hi F) :
    F ≠ [] := by cases F with | nil => exact False.elim h | cons _ _ => exact List.cons_ne_nil _ _

theorem IsUpperEnvelope.le_bounds {lo hi : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) : lo ≤ hi := by
  cases F with | nil => exact False.elim h | cons _ rest =>
    cases rest with | nil => exact h | cons _ _ => exact (h.2.1.trans h.2.2.1).le

theorem IsUpperEnvelope.weaken_left {lo lo' hi : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) (hle : lo' ≤ lo) : IsUpperEnvelope lo' hi F := by
  cases F with | nil => exact False.elim h | cons _ rest =>
    cases rest with
    | nil => exact hle.trans h
    | cons _ _ => exact ⟨h.1, hle.trans_lt h.2.1, h.2.2.1, h.2.2.2⟩

theorem IsUpperEnvelope.weaken_right {lo hi hi' : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) (hle : hi ≤ hi') : IsUpperEnvelope lo hi' F := by
  induction F generalizing lo with
  | nil => exact False.elim h
  | cons _ rest ih =>
    cases rest with
    | nil => exact h.trans hle
    | cons _ _ => exact ⟨h.1, h.2.1, h.2.2.1.trans_le hle, ih h.2.2.2⟩

/-- Slopes in an `IsUpperEnvelope` are strictly increasing (`Pairwise (·.slope < ·.slope)`). -/
theorem IsUpperEnvelope.pairwise_slope_lt {lo hi : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) : F.Pairwise (fun L₁ L₂ => L₁.slope < L₂.slope) := by
  induction F generalizing lo with
  | nil => exact False.elim h
  | cons L₁ rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons L₂ tail =>
      have hpw := ih h.2.2.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun L hL => ?_, List.pairwise_cons.mpr hpw⟩
      rcases List.mem_cons.mp hL with rfl | htail
      · exact h.1
      · exact h.1.trans (hpw.1 L htail)

/-- Concatenation of two upper envelopes joined at an interior breakpoint `m ∈ (lo, hi)`. -/
theorem IsUpperEnvelope.append_middle {lo m hi : ℝ} {A B : List AffineLine}
    (hA : IsUpperEnvelope lo m A) (hB : IsUpperEnvelope m hi B)
    (hslope : (A.getLast hA.ne_nil).slope < (B.head hB.ne_nil).slope)
    (hmid : (A.getLast hA.ne_nil).intersectX (B.head hB.ne_nil) = m)
    (hlom : lo < m) (hmhi : m < hi) :
    IsUpperEnvelope lo hi (A ++ B) := by
  induction A generalizing lo with
  | nil => exact False.elim hA
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases B with
      | nil => exact False.elim hB
      | cons b tail =>
        change IsUpperEnvelope lo hi (a :: b :: tail)
        have hmid' : a.intersectX b = m := hmid
        exact ⟨hslope, hmid'.symm ▸ hlom, hmid'.symm ▸ hmhi, hmid'.symm ▸ hB⟩
    | cons a₂ tail =>
      have hne2 : a₂ :: tail ≠ [] := List.cons_ne_nil _ _
      have hrec : IsUpperEnvelope (a.intersectX a₂) hi ((a₂ :: tail) ++ B) :=
        ih hA.2.2.2 hslope hmid hA.2.2.1
      have hcons : (a :: a₂ :: tail) ++ B = a :: ((a₂ :: tail) ++ B) := rfl
      rw [hcons]
      have hhead : (a₂ :: tail) ++ B = a₂ :: (tail ++ B) := rfl
      rw [hhead] at hrec ⊢
      exact ⟨hA.1, hA.2.1, hA.2.2.1.trans hmhi, hrec⟩

/-- Decomposition of `IsUpperEnvelope lo hi (P ++ [L₂, L₁])` from the right end. -/
private theorem isUpperEnvelope_snoc_pair {lo hi : ℝ} {P : List AffineLine} {L₂ L₁ : AffineLine}
    (h : IsUpperEnvelope lo hi (P ++ [L₂, L₁])) :
    L₂.slope < L₁.slope ∧
    lo < L₂.intersectX L₁ ∧
    L₂.intersectX L₁ < hi ∧
    IsUpperEnvelope lo (L₂.intersectX L₁) (P ++ [L₂]) := by
  induction P generalizing lo with
  | nil =>
    simp only [List.nil_append] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.1.le⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h ⊢
      have h2 := h.2.2.2
      exact ⟨h2.1, h.2.1.trans h2.2.1, h2.2.2.1, h.1, h.2.1, h2.2.1, h2.2.1.le⟩
    | cons b tail =>
      have hstep : (a :: b :: tail) ++ [L₂, L₁] = a :: b :: (tail ++ [L₂, L₁]) := rfl
      rw [hstep] at h
      obtain ⟨hsl, hlo, hhi, hpre⟩ := ih h.2.2.2
      have hcons : (a :: b :: tail) ++ [L₂] = a :: b :: (tail ++ [L₂]) := rfl
      rw [hcons]
      exact ⟨hsl, h.2.1.trans hlo, hhi, h.1, h.2.1, hlo, hpre⟩

/-- Every line after the head is strictly beaten by the head for all `x ≤ lo`. -/
theorem IsUpperEnvelope.head_eval_gt_of_le {lo hi : ℝ} {L₁ : AffineLine} {rest : List AffineLine}
    (h : IsUpperEnvelope lo hi (L₁ :: rest)) {x : ℝ} (hx : x ≤ lo) :
    ∀ L ∈ rest, L.eval x < L₁.eval x := by
  induction rest generalizing lo L₁ x with
  | nil => intro _ hmem; cases hmem
  | cons L₂ tail ih =>
    intro L hL
    have hlt1 : L₂.eval x < L₁.eval x :=
      (AffineLine.eval_gt_iff_of_slope_lt h.1 x).mpr (hx.trans_lt h.2.1)
    rcases List.mem_cons.mp hL with rfl | htail
    · exact hlt1
    · have hlt2 : L.eval x < L₂.eval x := ih h.2.2.2 (hx.trans h.2.1.le) L htail
      exact hlt2.trans hlt1

/-- At `x ≤ lo`, the first line of `IsUpperEnvelope lo hi F` attains `envelopeEval`. -/
theorem IsUpperEnvelope.envelopeEval_of_le_lo {lo hi : ℝ} {L₁ : AffineLine} {rest : List AffineLine}
    (h : IsUpperEnvelope lo hi (L₁ :: rest)) {x : ℝ} (hx : x ≤ lo) :
    envelopeEval (L₁ :: rest) x = L₁.eval x := by
  apply le_antisymm
  · rw [envelopeEval_le_iff (List.cons_ne_nil _ _)]
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hrest
    · exact le_rfl
    · exact (h.head_eval_gt_of_le hx L hrest).le
  · exact eval_le_envelopeEval List.mem_cons_self x

/-- Every line before the last is strictly beaten by `F.getLast` for all `x ≥ hi`. -/
theorem IsUpperEnvelope.last_eval_gt_of_ge {lo hi : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) {x : ℝ} (hx : hi ≤ x) :
    ∀ L ∈ F.dropLast, L.eval x < (F.getLast h.ne_nil).eval x := by
  induction F generalizing lo with
  | nil => exact False.elim h
  | cons L₁ rest ih =>
    cases rest with
    | nil => simp
    | cons L₂ tail =>
      intro L hL
      have hne2 : (L₂ :: tail) ≠ [] := List.cons_ne_nil _ _
      have hlast : (L₁ :: L₂ :: tail).getLast (List.cons_ne_nil _ _) =
          (L₂ :: tail).getLast hne2 := rfl
      rw [hlast]
      simp only [List.dropLast_cons_of_ne_nil hne2, List.mem_cons] at hL
      rcases hL with hEq | hmem
      · subst hEq
        have h12 : L.eval x < L₂.eval x :=
          (AffineLine.eval_lt_iff_of_slope_lt h.1 x).mpr (h.2.2.1.trans_le hx)
        cases tail with
        | nil => exact h12
        | cons L₃ tail' =>
          have h2last : L₂.eval x < ((L₂ :: L₃ :: tail').getLast (List.cons_ne_nil _ _)).eval x :=
            ih h.2.2.2 L₂ (by simp [List.dropLast_cons_of_ne_nil])
          exact h12.trans h2last
      · exact ih h.2.2.2 L hmem

/-- At `x ≥ hi`, the last line of `IsUpperEnvelope lo hi F` attains `envelopeEval`. -/
theorem IsUpperEnvelope.envelopeEval_of_hi_le {lo hi : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) {x : ℝ} (hx : hi ≤ x) :
    envelopeEval F x = (F.getLast h.ne_nil).eval x := by
  apply le_antisymm
  · rw [envelopeEval_le_iff h.ne_nil]
    intro L hL
    have hsplit : F = F.dropLast ++ [F.getLast h.ne_nil] :=
      (List.dropLast_append_getLast h.ne_nil).symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hL
    rcases hL with hpre | rfl
    · exact (h.last_eval_gt_of_ge hx L hpre).le
    · exact le_rfl
  · exact eval_le_envelopeEval (List.getLast_mem h.ne_nil) x

/-- Every line in `IsUpperEnvelope lo hi F` (with `lo < hi`) strictly beats all other lines in `F`
on a nonempty open subinterval `(u, v) ⊆ (lo, hi)`. -/
theorem IsUpperEnvelope.exists_open_strict_interval {lo hi : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) (hlt : lo < hi) :
    ∀ L ∈ F, ∃ u v : ℝ, lo ≤ u ∧ u < v ∧ v ≤ hi ∧
      ∀ x ∈ Set.Ioo u v, ∀ L' ∈ F, L' ≠ L → L'.eval x < L.eval x := by
  induction F generalizing lo with
  | nil => exact False.elim h
  | cons L₁ rest ih =>
    cases rest with
    | nil =>
      intro L hL
      rw [List.mem_singleton] at hL
      subst hL
      refine ⟨lo, hi, le_rfl, hlt, le_rfl, fun _ _ L' hL' hne => ?_⟩
      exact absurd (List.mem_singleton.mp hL') hne
    | cons L₂ tail =>
      intro L hL
      rcases List.mem_cons.mp hL with hEq | hrest
      · subst hEq
        refine ⟨lo, L.intersectX L₂, le_rfl, h.2.1, h.2.2.1.le, fun x hx L' hL' hne => ?_⟩
        rcases List.mem_cons.mp hL' with rfl | hL'rest
        · exact absurd rfl hne
        · rcases List.mem_cons.mp hL'rest with rfl | htail
          · exact (AffineLine.eval_gt_iff_of_slope_lt h.1 x).mpr hx.2
          · exact (h.2.2.2.head_eval_gt_of_le hx.2.le L' htail).trans
              ((AffineLine.eval_gt_iff_of_slope_lt h.1 x).mpr hx.2)
      · obtain ⟨u, v, hu, huv, hv, hstrict⟩ := ih h.2.2.2 h.2.2.1 L hrest
        refine ⟨u, v, h.2.1.le.trans hu, huv, hv, fun x hx L' hL' hne => ?_⟩
        rcases List.mem_cons.mp hL' with hEq' | hL'rest
        · subst hEq'
          have h12 : L'.eval x < L₂.eval x :=
            (AffineLine.eval_lt_iff_of_slope_lt h.1 x).mpr (hu.trans_lt hx.1)
          by_cases hL2 : L = L₂
          · subst hL2; exact h12
          · exact h12.trans (hstrict x hx L₂ List.mem_cons_self (Ne.symm hL2))
        · exact hstrict x hx L' hL'rest hne

/-! ## Range Trimming (`main.tex:702`) -/

/-- Helper trimming the right end of an upper envelope (in reverse order) when the upper bound
drops to `hi'`. -/
private noncomputable def trimUpperRev (hi' : ℝ) : List AffineLine → List AffineLine
  | [] => []
  | [L] => [L]
  | L₁ :: L₂ :: rest =>
      if hi' ≤ L₂.intersectX L₁ then trimUpperRev hi' (L₂ :: rest) else L₁ :: L₂ :: rest

/-- Tighten the upper bound of an upper envelope `F` to `hi'` (`main.tex:702`): repeatedly drop
the last line while its intersection with the penultimate line is `≥ hi'`. -/
noncomputable def trimUpperBound (hi' : ℝ) (F : List AffineLine) : List AffineLine :=
  (trimUpperRev hi' F.reverse).reverse

/-- Tighten the lower bound of an upper envelope `F` to `lo'` (`main.tex:702`): repeatedly drop
the first line while its intersection with the second line is `≤ lo'`. -/
noncomputable def trimLowerBound (lo' : ℝ) : List AffineLine → List AffineLine
  | [] => []
  | [L] => [L]
  | L₁ :: L₂ :: rest =>
      if L₁.intersectX L₂ ≤ lo' then trimLowerBound lo' (L₂ :: rest) else L₁ :: L₂ :: rest

private theorem trimUpperRev_spec {lo hi hi' : ℝ} (hle : lo ≤ hi') :
    ∀ R : List AffineLine, IsUpperEnvelope lo hi R.reverse →
      IsUpperEnvelope lo hi' (trimUpperRev hi' R).reverse ∧
      (∀ x ∈ Set.Icc lo hi',
        envelopeEval (trimUpperRev hi' R).reverse x = envelopeEval R.reverse x) ∧
      (∀ L ∈ trimUpperRev hi' R, L ∈ R) := by
  intro R
  induction R generalizing hi with
  | nil => intro h; exact False.elim h
  | cons L₁ rest ih =>
    cases rest with
    | nil =>
      intro _
      refine ⟨hle, fun _ _ => rfl, fun _ hL => hL⟩
    | cons L₂ tail =>
      intro h
      have hrev : (L₁ :: L₂ :: tail).reverse = tail.reverse ++ [L₂, L₁] := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at h
      obtain ⟨hsl, hlo, hhi, hpre⟩ := isUpperEnvelope_snoc_pair h
      have hrev2 : (L₂ :: tail).reverse = tail.reverse ++ [L₂] := by simp
      rw [← hrev2] at hpre
      dsimp only [trimUpperRev]
      split_ifs with hcut
      · obtain ⟨henv', heval', hsub'⟩ := ih hpre
        refine ⟨henv', fun x hx => ?_, fun L hL => List.mem_cons_of_mem L₁ (hsub' L hL)⟩
        rw [heval' x hx, hrev]
        have hne2 : (L₂ :: tail).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
        have hsplit : tail.reverse ++ [L₂, L₁] = (L₂ :: tail).reverse ++ [L₁] := by
          simp [List.append_assoc]
        rw [hsplit, envelopeEval_append hne2 (List.cons_ne_nil _ _), envelopeEval_singleton]
        have hL1_le : L₁.eval x ≤ L₂.eval x :=
          (AffineLine.eval_ge_iff_of_slope_lt hsl x).mpr (hx.2.trans hcut)
        have hL2_le : L₂.eval x ≤ envelopeEval (L₂ :: tail).reverse x :=
          eval_le_envelopeEval (List.mem_reverse.mpr List.mem_cons_self) x
        exact (max_eq_left (hL1_le.trans hL2_le)).symm
      · push Not at hcut
        have hrev_env : IsUpperEnvelope lo hi' (L₁ :: L₂ :: tail).reverse := by
          rw [hrev]
          have hsplit : tail.reverse ++ [L₂, L₁] = (L₂ :: tail).reverse ++ [L₁] := by
            simp [List.append_assoc]
          rw [hsplit]
          have hlast : (L₂ :: tail).reverse.getLast
              (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)) = L₂ := by
            simp
          exact IsUpperEnvelope.append_middle hpre hcut.le
            (by simpa [hlast] using hsl) (by simp) hlo hcut
        exact ⟨hrev_env, fun _ _ => rfl, fun _ hL => hL⟩

/-- **Correctness of upper-bound trimming (`main.tex:702`)**: reducing `hi` to `hi' ∈ [lo, hi]`
preserves `IsUpperEnvelope lo hi'`. -/
theorem trimUpperBound_isUpperEnvelope {lo hi hi' : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) (hle : lo ≤ hi') :
    IsUpperEnvelope lo hi' (trimUpperBound hi' F) := by
  have h' : IsUpperEnvelope lo hi F.reverse.reverse := by simpa using h
  exact (trimUpperRev_spec hle F.reverse h').1

/-- **Value preservation of upper-bound trimming (`main.tex:702`)**: `trimUpperBound hi' F`
preserves `envelopeEval` on `[lo, hi']`. -/
theorem trimUpperBound_envelopeEval {lo hi hi' : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) (hle : lo ≤ hi') {x : ℝ} (hx : x ∈ Set.Icc lo hi') :
    envelopeEval (trimUpperBound hi' F) x = envelopeEval F x := by
  have h' : IsUpperEnvelope lo hi F.reverse.reverse := by simpa using h
  simpa [trimUpperBound] using (trimUpperRev_spec hle F.reverse h').2.1 x hx

/-- Every line kept by `trimUpperBound` belonged to `F`. -/
theorem trimUpperBound_subset {hi' : ℝ} {F : List AffineLine} {L : AffineLine}
    (hL : L ∈ trimUpperBound hi' F) : L ∈ F := by
  have hmem : ∀ (R : List AffineLine) (L : AffineLine), L ∈ trimUpperRev hi' R → L ∈ R := by
    intro R
    induction R with
    | nil => intro _ h; exact h
    | cons a rest ih =>
      cases rest with
      | nil => intro _ h; exact h
      | cons b tail =>
        intro L h
        dsimp only [trimUpperRev] at h
        split_ifs at h with hc
        · exact List.mem_cons_of_mem a (ih L h)
        · exact h
  exact List.mem_reverse.mp (hmem F.reverse L (List.mem_reverse.mp hL))

/-- **Correctness of lower-bound trimming (`main.tex:702`)**: raising `lo` to `lo' ∈ [lo, hi]`
preserves `IsUpperEnvelope lo' hi`. -/
theorem trimLowerBound_isUpperEnvelope {lo lo' hi : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) (hle : lo' ≤ hi) :
    IsUpperEnvelope lo' hi (trimLowerBound lo' F) := by
  induction F generalizing lo with
  | nil => exact False.elim h
  | cons L₁ rest ih =>
    cases rest with
    | nil => exact hle
    | cons L₂ tail =>
      dsimp only [trimLowerBound]
      split_ifs with hcut
      · exact ih h.2.2.2
      · push Not at hcut
        exact ⟨h.1, hcut, h.2.2.1, h.2.2.2⟩

/-- **Value preservation of lower-bound trimming (`main.tex:702`)**: `trimLowerBound lo' F`
preserves `envelopeEval` on `[lo', hi]`. -/
theorem trimLowerBound_envelopeEval {lo lo' hi : ℝ} {F : List AffineLine}
    (h : IsUpperEnvelope lo hi F) {x : ℝ} (hx : x ∈ Set.Icc lo' hi) :
    envelopeEval (trimLowerBound lo' F) x = envelopeEval F x := by
  induction F generalizing lo with
  | nil => exact False.elim h
  | cons L₁ rest ih =>
    cases rest with
    | nil => rfl
    | cons L₂ tail =>
      dsimp only [trimLowerBound]
      split_ifs with hcut
      · rw [ih h.2.2.2, envelopeEval_cons_ne_nil L₁ (List.cons_ne_nil L₂ tail)]
        have h12 : L₁.eval x ≤ L₂.eval x :=
          (AffineLine.eval_le_iff_of_slope_lt h.1 x).mpr (hcut.trans hx.1)
        have h2le : L₂.eval x ≤ envelopeEval (L₂ :: tail) x :=
          eval_le_envelopeEval List.mem_cons_self x
        exact (max_eq_right (h12.trans h2le)).symm
      · rfl

/-- Every line kept by `trimLowerBound` belonged to `F`. -/
theorem trimLowerBound_subset {lo' : ℝ} {F : List AffineLine} {L : AffineLine}
    (hL : L ∈ trimLowerBound lo' F) : L ∈ F := by
  induction F with
  | nil => exact hL
  | cons a rest ih =>
    cases rest with
    | nil => exact hL
    | cons b tail =>
      dsimp only [trimLowerBound] at hL
      split_ifs at hL with hc
      · exact List.mem_cons_of_mem a (ih hL)
      · exact hL

/-! ## Algorithms 4, 5 (Repaired), and 6 (`alg:profit`, `alg:rl`, `alg:dom`) -/

/-- Left-hand dominance loop of Algorithm 6 (`main.tex:756-763`) combined with the left boundary
deletion of Algorithm 4 (`main.tex:721-723`), operating on the reversed prefix of lines with slope
`< L.slope`. -/
private noncomputable def popLeft (lo : ℝ) (L : AffineLine) : List AffineLine → List AffineLine
  | [] => []
  | [L₁] => if L₁.intersectX L ≤ lo then [] else [L₁]
  | L₁ :: L₂ :: rest =>
      if L₁.intersectX L ≤ L₂.intersectX L then popLeft lo L (L₂ :: rest) else L₁ :: L₂ :: rest

/-- Right-hand dominance loop of Algorithm 6 (`main.tex:764-771`) combined with the right boundary
deletion of Algorithm 4 (`main.tex:724-726`, with `|S|` corrected to `|F*|`), operating on the
suffix of lines with slope `> L.slope`. -/
private noncomputable def popRight (hi : ℝ) (L : AffineLine) : List AffineLine → List AffineLine
  | [] => []
  | [L₁] => if hi ≤ L.intersectX L₁ then [] else [L₁]
  | L₁ :: L₂ :: rest =>
      if L.intersectX L₂ ≤ L.intersectX L₁ then popRight hi L (L₂ :: rest) else L₁ :: L₂ :: rest

/-- **Algorithms 4, 5 (repaired), and 6 (`alg:profit`, `alg:rl`, `alg:dom`, `main.tex:707-773`)**:
insert a new affine line `L` into an upper envelope `F` on `[lo, hi]`.

The boundary checks in Algorithm 5 (`main.tex:735, 742`) are repaired from strict (`a* > a_{|F*|}`,
`a* < a_1`) to non-strict (`a* ≥ a_{|F*|}`, `a* ≤ a_1`) via filtering by strict slope inequalities,
and the right-boundary index in Algorithm 4 (`main.tex:724`) is corrected from `|S|` to `|F*|`. -/
noncomputable def insertLine (lo hi : ℝ) (F : List AffineLine) (L : AffineLine) :
    List AffineLine := by
  classical
  exact
    if ∃ L' ∈ F, L'.slope = L.slope ∧ L.intercept ≤ L'.intercept then F
    else
      let left := F.filter (fun L' => decide (L'.slope < L.slope))
      let right := F.filter (fun L' => decide (L.slope < L'.slope))
      let xl : Option ℝ := left.getLast?.map (fun L₁ => L₁.intersectX L)
      let xr : Option ℝ := right.head?.map (fun L₂ => L.intersectX L₂)
      let domLR : Prop := match xl, xr with | some a, some b => b ≤ a | _, _ => False
      let domLo : Prop := match xr with | some b => b ≤ lo | none => False
      let domHi : Prop := match xl with | some a => hi ≤ a | none => False
      if domLR ∨ domLo ∨ domHi then F
      else (popLeft lo L left.reverse).reverse ++ [L] ++ popRight hi L right

/-- Prefix-suffix partition of a slope-sorted list around a pivot slope `a`. -/
private theorem split_by_slope {F : List AffineLine}
    (hpw : F.Pairwise (fun L₁ L₂ => L₁.slope < L₂.slope)) (a : ℝ) :
    F = F.filter (fun L' => decide (L'.slope < a)) ++
        F.filter (fun L' => decide (L'.slope = a)) ++
        F.filter (fun L' => decide (a < L'.slope)) := by
  induction F with
  | nil => simp
  | cons x rest ih =>
    rw [List.pairwise_cons] at hpw
    have hrec := ih hpw.2
    rcases lt_trichotomy x.slope a with hlt | heq | hgt
    · simp only [List.filter_cons, decide_eq_true hlt, decide_eq_false hlt.ne,
        decide_eq_false (not_lt.mpr hlt.le), Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact congrArg (x :: ·) hrec
    · have hlt_empty : rest.filter (fun L' => decide (L'.slope < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq, not_lt]
        exact heq ▸ (hpw.1 y hy).le
      simp only [List.filter_cons, decide_eq_false (not_lt.mpr heq.le), decide_eq_true heq,
        decide_eq_false (not_lt.mpr heq.ge), Bool.false_eq_true, ↓reduceIte, hlt_empty,
        List.nil_append, List.cons_append]
      rw [hlt_empty, List.nil_append] at hrec
      exact congrArg (x :: ·) hrec
    · have hlt_empty : rest.filter (fun L' => decide (L'.slope < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq, not_lt]
        exact (hgt.trans (hpw.1 y hy)).le
      have heq_empty : rest.filter (fun L' => decide (L'.slope = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq]
        exact (hgt.trans (hpw.1 y hy)).ne'
      simp only [List.filter_cons, decide_eq_false (not_lt.mpr hgt.le), decide_eq_false hgt.ne',
        decide_eq_true hgt, Bool.false_eq_true, ↓reduceIte, hlt_empty, heq_empty, List.nil_append]
      rw [hlt_empty, heq_empty, List.nil_append, List.nil_append] at hrec
      exact congrArg (x :: ·) hrec

/-- Every nonempty prefix of an `IsUpperEnvelope lo hi F` is itself an `IsUpperEnvelope lo hi`. -/
private theorem isUpperEnvelope_of_append_left {lo hi : ℝ} {A B : List AffineLine}
    (h : IsUpperEnvelope lo hi (A ++ B)) (hA : A ≠ []) : IsUpperEnvelope lo hi A := by
  induction A generalizing lo with
  | nil => exact absurd rfl hA
  | cons a rest ih =>
    cases rest with
    | nil => exact h.le_bounds
    | cons a₂ tail =>
      have hstep : (a :: a₂ :: tail) ++ B = a :: a₂ :: (tail ++ B) := rfl
      rw [hstep] at h
      exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 (List.cons_ne_nil _ _)⟩

/-- Every nonempty suffix `B` of `IsUpperEnvelope lo hi (A ++ B)` is an `IsUpperEnvelope lo hi B`
(and if `A` is nonempty, `IsUpperEnvelope m hi B` where `m = (A.getLast).intersectX (B.head)`). -/
private theorem isUpperEnvelope_of_append_right {lo hi : ℝ} {A B : List AffineLine}
    (h : IsUpperEnvelope lo hi (A ++ B)) (hB : B ≠ []) :
    IsUpperEnvelope lo hi B ∧
    (∀ hA : A ≠ [],
      (A.getLast hA).slope < (B.head hB).slope ∧
      lo < (A.getLast hA).intersectX (B.head hB) ∧
      (A.getLast hA).intersectX (B.head hB) < hi ∧
      IsUpperEnvelope lo ((A.getLast hA).intersectX (B.head hB)) A ∧
      IsUpperEnvelope ((A.getLast hA).intersectX (B.head hB)) hi B) := by
  induction A generalizing lo with
  | nil =>
    exact ⟨h, fun hA => absurd rfl hA⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases B with
      | nil => exact absurd rfl hB
      | cons b tail =>
        change IsUpperEnvelope lo hi (a :: b :: tail) at h
        refine ⟨h.2.2.2.weaken_left h.2.1.le, fun _ => ?_⟩
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.1.le, h.2.2.2⟩
    | cons a₂ tail =>
      have hstep : (a :: a₂ :: tail) ++ B = a :: a₂ :: (tail ++ B) := rfl
      rw [hstep] at h
      obtain ⟨hBenv, hjoin⟩ := ih h.2.2.2
      obtain ⟨hsl, hlo', hhi', hAenv, hBenv'⟩ := hjoin (List.cons_ne_nil _ _)
      refine ⟨hBenv.weaken_left h.2.1.le, fun _ => ?_⟩
      exact ⟨hsl, h.2.1.trans hlo', hhi', ⟨h.1, h.2.1, hlo', hAenv⟩, hBenv'⟩

/-- Specification of `popLeft`: preserves upper-envelope invariant, stays strictly below any
witness `x₀` where `L` beats all lines in `R`, and preserves the pointwise maximum on `[lo, hi]`. -/
private theorem popLeft_spec {lo hi x₀ : ℝ} {L : AffineLine} :
    ∀ R : List AffineLine,
      (R ≠ [] → IsUpperEnvelope lo hi R.reverse) →
      (∀ L' ∈ R, L'.slope < L.slope) →
      (∀ L' ∈ R, L'.eval x₀ < L.eval x₀) →
      (popLeft lo L R = [] → ∀ x ∈ Set.Icc lo hi, ∀ L' ∈ R, L'.eval x ≤ L.eval x) ∧
      (∀ hne : popLeft lo L R ≠ [],
        let L_l := (popLeft lo L R).head hne
        L_l.slope < L.slope ∧
        lo < L_l.intersectX L ∧
        L_l.intersectX L < x₀ ∧
        IsUpperEnvelope lo (L_l.intersectX L) (popLeft lo L R).reverse ∧
        (∀ x ∈ Set.Icc lo hi, ∀ L' ∈ R,
          L'.eval x ≤ max (envelopeEval (popLeft lo L R).reverse x) (L.eval x))) ∧
      (∀ L' ∈ popLeft lo L R, L' ∈ R) := by
  intro R
  induction R with
  | nil =>
    intro _ _ _
    exact ⟨fun _ _ _ _ h => (by cases h), fun hne => absurd rfl hne, fun _ h => h⟩
  | cons L₁ rest ih =>
    cases rest with
    | nil =>
      intro _ hsl hbeat
      have hsl1 : L₁.slope < L.slope := hsl L₁ List.mem_cons_self
      have hx1 : L₁.intersectX L < x₀ :=
        (AffineLine.eval_lt_iff_of_slope_lt hsl1 x₀).mp (hbeat L₁ List.mem_cons_self)
      dsimp only [popLeft]
      split_ifs with hcut
      · refine ⟨fun _ x hx L' hL' => ?_, fun hne => absurd rfl hne, fun _ h => (by cases h)⟩
        rw [List.mem_singleton] at hL'
        subst hL'
        exact (AffineLine.eval_le_iff_of_slope_lt hsl1 x).mpr (hcut.trans hx.1)
      · push Not at hcut
        refine ⟨fun h => (by cases h), fun _ => ?_, fun _ h => h⟩
        refine ⟨hsl1, hcut, hx1, hcut.le, fun x _ L' hL' => ?_⟩
        rw [List.mem_singleton] at hL'; subst hL'; exact le_max_left _ _
    | cons L₂ tail =>
      intro henv hsl hbeat
      have hrev : (L₁ :: L₂ :: tail).reverse = tail.reverse ++ [L₂, L₁] := by
        simp [List.reverse_cons, List.append_assoc]
      have henv' := henv (List.cons_ne_nil _ _)
      rw [hrev] at henv'
      obtain ⟨hsl21, hlo21, hhi21, hpre⟩ := isUpperEnvelope_snoc_pair henv'
      have hrev2 : (L₂ :: tail).reverse = tail.reverse ++ [L₂] := by simp
      rw [← hrev2] at hpre
      have hsl1 : L₁.slope < L.slope := hsl L₁ List.mem_cons_self
      have hsl2 : L₂.slope < L.slope := hsl L₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hx1 : L₁.intersectX L < x₀ :=
        (AffineLine.eval_lt_iff_of_slope_lt hsl1 x₀).mp (hbeat L₁ List.mem_cons_self)
      dsimp only [popLeft]
      split_ifs with hpop
      · have hdom_x : L₁.intersectX L ≤ L₂.intersectX L₁ :=
          (AffineLine.intersectX_le_iff_right hsl21 hsl1).mpr hpop
        have hdom_all : ∀ x : ℝ, L₁.eval x ≤ max (L₂.eval x) (L.eval x) :=
          (dominated_iff_dualPoint_above_chord hsl21 hsl1).1.mpr hdom_x
        have hrec := ih (fun _ => hpre.weaken_right hhi21.le)
          (fun L' hL' => hsl L' (List.mem_cons_of_mem L₁ hL'))
          (fun L' hL' => hbeat L' (List.mem_cons_of_mem L₁ hL'))
        refine ⟨fun hemp x hx L' hL' => ?_, fun hne => ?_,
          fun L' hL' => List.mem_cons_of_mem L₁ (hrec.2.2 L' hL')⟩
        · rcases List.mem_cons.mp hL' with rfl | hrest'
          · exact (hdom_all x).trans
              (max_le (hrec.1 hemp x hx L₂ List.mem_cons_self) le_rfl)
          · exact hrec.1 hemp x hx L' hrest'
        · obtain ⟨hs, hl, hx', he, hval⟩ := hrec.2.1 hne
          refine ⟨hs, hl, hx', he, fun x hx L' hL' => ?_⟩
          rcases List.mem_cons.mp hL' with rfl | hrest'
          · exact (hdom_all x).trans
              (max_le (hval x hx L₂ List.mem_cons_self) (le_max_right _ _))
          · exact hval x hx L' hrest'
      · push Not at hpop
        have hlt21 : L₂.intersectX L₁ < L₁.intersectX L :=
          (AffineLine.intersectX_lt_iff_right hsl21 hsl1).mpr hpop
        have hlo1 : lo < L₁.intersectX L := hlo21.trans hlt21
        have hfull : IsUpperEnvelope lo (L₁.intersectX L) (L₁ :: L₂ :: tail).reverse := by
          rw [hrev]
          have hsplit : tail.reverse ++ [L₂, L₁] = (L₂ :: tail).reverse ++ [L₁] := by
            simp [List.append_assoc]
          rw [hsplit]
          have hlast : (L₂ :: tail).reverse.getLast
              (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)) = L₂ := by simp
          exact IsUpperEnvelope.append_middle hpre hlt21.le
            (by simpa [hlast] using hsl21) (by simp) hlo21 hlt21
        refine ⟨fun h => (by cases h), fun _ => ?_, fun _ h => h⟩
        exact ⟨hsl1, hlo1, hx1, hfull, fun x _ L' hL' =>
          (eval_le_envelopeEval (List.mem_reverse.mpr hL') x).trans (le_max_left _ _)⟩

/-- Specification of `popRight`: symmetric counterpart to `popLeft_spec`. -/
private theorem popRight_spec {lo hi x₀ : ℝ} {L : AffineLine} :
    ∀ R : List AffineLine,
      (R ≠ [] → IsUpperEnvelope lo hi R) →
      (∀ L' ∈ R, L.slope < L'.slope) →
      (∀ L' ∈ R, L'.eval x₀ < L.eval x₀) →
      (popRight hi L R = [] → ∀ x ∈ Set.Icc lo hi, ∀ L' ∈ R, L'.eval x ≤ L.eval x) ∧
      (∀ hne : popRight hi L R ≠ [],
        let L_r := (popRight hi L R).head hne
        L.slope < L_r.slope ∧
        x₀ < L.intersectX L_r ∧
        L.intersectX L_r < hi ∧
        IsUpperEnvelope (L.intersectX L_r) hi (popRight hi L R) ∧
        (∀ x ∈ Set.Icc lo hi, ∀ L' ∈ R,
          L'.eval x ≤ max (L.eval x) (envelopeEval (popRight hi L R) x))) ∧
      (∀ L' ∈ popRight hi L R, L' ∈ R) := by
  intro R
  induction R with
  | nil =>
    intro _ _ _
    exact ⟨fun _ _ _ _ h => (by cases h), fun hne => absurd rfl hne, fun _ h => h⟩
  | cons L₁ rest ih =>
    cases rest with
    | nil =>
      intro _ hsl hbeat
      have hsl1 : L.slope < L₁.slope := hsl L₁ List.mem_cons_self
      have hx1 : x₀ < L.intersectX L₁ :=
        (AffineLine.eval_gt_iff_of_slope_lt hsl1 x₀).mp (hbeat L₁ List.mem_cons_self)
      dsimp only [popRight]
      split_ifs with hcut
      · refine ⟨fun _ x hx L' hL' => ?_, fun hne => absurd rfl hne, fun _ h => (by cases h)⟩
        rw [List.mem_singleton] at hL'
        subst hL'
        exact (AffineLine.eval_ge_iff_of_slope_lt hsl1 x).mpr (hx.2.trans hcut)
      · push Not at hcut
        refine ⟨fun h => (by cases h), fun _ => ?_, fun _ h => h⟩
        refine ⟨hsl1, hx1, hcut, hcut.le, fun x _ L' hL' => ?_⟩
        rw [List.mem_singleton] at hL'; subst hL'; exact le_max_right _ _
    | cons L₂ tail =>
      intro henv hsl hbeat
      have henv' := henv (List.cons_ne_nil _ _)
      have hsl1 : L.slope < L₁.slope := hsl L₁ List.mem_cons_self
      have hsl12 : L₁.slope < L₂.slope := henv'.1
      have hx1 : x₀ < L.intersectX L₁ :=
        (AffineLine.eval_gt_iff_of_slope_lt hsl1 x₀).mp (hbeat L₁ List.mem_cons_self)
      dsimp only [popRight]
      split_ifs with hpop
      · have hdom_x : L₁.intersectX L₂ ≤ L.intersectX L₁ :=
          (AffineLine.intersectX_le_iff_left hsl1 hsl12).mpr hpop
        have hdom_all : ∀ x : ℝ, L₁.eval x ≤ max (L.eval x) (L₂.eval x) :=
          (dominated_iff_dualPoint_above_chord hsl1 hsl12).1.mpr hdom_x
        have hrec := ih (fun _ => henv'.2.2.2.weaken_left henv'.2.1.le)
          (fun L' hL' => hsl L' (List.mem_cons_of_mem L₁ hL'))
          (fun L' hL' => hbeat L' (List.mem_cons_of_mem L₁ hL'))
        refine ⟨fun hemp x hx L' hL' => ?_, fun hne => ?_,
          fun L' hL' => List.mem_cons_of_mem L₁ (hrec.2.2 L' hL')⟩
        · rcases List.mem_cons.mp hL' with rfl | hrest'
          · exact (hdom_all x).trans
              (max_le le_rfl (hrec.1 hemp x hx L₂ List.mem_cons_self))
          · exact hrec.1 hemp x hx L' hrest'
        · obtain ⟨hs, hx', hh, he, hval⟩ := hrec.2.1 hne
          refine ⟨hs, hx', hh, he, fun x hx L' hL' => ?_⟩
          rcases List.mem_cons.mp hL' with rfl | hrest'
          · exact (hdom_all x).trans
              (max_le (le_max_left _ _) (hval x hx L₂ List.mem_cons_self))
          · exact hval x hx L' hrest'
      · push Not at hpop
        have hlt12 : L.intersectX L₁ < L₁.intersectX L₂ :=
          (AffineLine.intersectX_lt_iff_left hsl1 hsl12).mpr hpop
        have hhi1 : L.intersectX L₁ < hi := hlt12.trans henv'.2.2.1
        have hfull : IsUpperEnvelope (L.intersectX L₁) hi (L₁ :: L₂ :: tail) :=
          ⟨hsl12, hlt12, henv'.2.2.1, henv'.2.2.2⟩
        refine ⟨fun h => (by cases h), fun _ => ?_, fun _ h => h⟩
        exact ⟨hsl1, hx1, hhi1, hfull, fun x _ L' hL' =>
          (eval_le_envelopeEval hL' x).trans (le_max_right _ _)⟩

/-- Core soundness lemma for `insertLine`: returns a valid upper envelope with exact pointwise
maximum on `[lo, hi]` and elements from `L :: F`. -/
private theorem insertLine_spec {lo hi : ℝ} {F : List AffineLine}
    (hF : IsUpperEnvelope lo hi F) (L : AffineLine) :
    IsUpperEnvelope lo hi (insertLine lo hi F L) ∧
    (∀ x ∈ Set.Icc lo hi,
      envelopeEval (insertLine lo hi F L) x = max (envelopeEval F x) (L.eval x)) ∧
    (∀ L' ∈ insertLine lo hi F L, L' = L ∨ L' ∈ F) := by
  have hpw := hF.pairwise_slope_lt
  unfold insertLine
  by_cases hsame : ∃ L' ∈ F, L'.slope = L.slope ∧ L.intercept ≤ L'.intercept
  · simp only [hsame, ↓reduceIte]
    obtain ⟨L', hL'F, hsl, hint⟩ := hsame
    refine ⟨hF, fun x _ => ?_, fun L'' hL'' => Or.inr hL''⟩
    have hLle : L.eval x ≤ L'.eval x := by
      simp only [AffineLine.eval, hsl]; linarith
    exact (max_eq_left (hLle.trans (eval_le_envelopeEval hL'F x))).symm
  · simp only [hsame, ↓reduceIte]
    push Not at hsame
    set left := F.filter (fun L' => decide (L'.slope < L.slope))
    set mid := F.filter (fun L' => decide (L'.slope = L.slope))
    set right := F.filter (fun L' => decide (L.slope < L'.slope))
    have hsplit : F = left ++ mid ++ right := split_by_slope hpw L.slope
    have hmid_len : mid.length ≤ 1 := by
      have hpw_mid : mid.Pairwise (fun L₁ L₂ => L₁.slope < L₂.slope) := hpw.filter _
      cases hm : mid with
      | nil => simp
      | cons a tail =>
        cases tail with
        | nil => simp
        | cons b rest =>
          rw [hm, List.pairwise_cons] at hpw_mid
          have ha : a.slope = L.slope := by
            have : a ∈ mid := hm ▸ List.mem_cons_self
            simpa [mid] using (List.mem_filter.mp this).2
          have hb : b.slope = L.slope := by
            have : b ∈ mid := hm ▸ List.mem_cons_of_mem a List.mem_cons_self
            simpa [mid] using (List.mem_filter.mp this).2
          have hlt := hpw_mid.1 b List.mem_cons_self
          linarith
    have hmid_lt : ∀ L' ∈ mid, L'.intercept < L.intercept := by
      intro L' hL'
      have hmem := List.mem_filter.mp hL'
      have heq : L'.slope = L.slope := by simpa using hmem.2
      exact hsame L' hmem.1 heq
    have hleft_sl : ∀ L' ∈ left, L'.slope < L.slope := fun L' hL' => by
      simpa using (List.mem_filter.mp hL').2
    have hright_sl : ∀ L' ∈ right, L.slope < L'.slope := fun L' hL' => by
      simpa using (List.mem_filter.mp hL').2
    split_ifs with hdom
    · -- Discarded at Alg. 4 line 716: show `L.eval x ≤ envelopeEval F x` on `[lo, hi]`
      refine ⟨hF, fun x hx => ?_, fun L'' hL'' => Or.inr hL''⟩
      have hLle : L.eval x ≤ envelopeEval F x := by
        rcases hdom with hlr | hlo | hhi
        · cases hlg : left.getLast? with
          | none => simp [hlg] at hlr
          | some L₁ =>
            cases hrh : right.head? with
            | none => simp [hlg, hrh] at hlr
            | some L₂ =>
              simp only [hlg, hrh, Option.map_some] at hlr
              have hL₁_mem : L₁ ∈ left := List.mem_of_getLast? hlg
              have hL₂_mem : L₂ ∈ right := List.mem_of_head? hrh
              have hL₁_F : L₁ ∈ F := (List.mem_filter.mp hL₁_mem).1
              have hL₂_F : L₂ ∈ F := (List.mem_filter.mp hL₂_mem).1
              have hsl1 : L₁.slope < L.slope := hleft_sl L₁ hL₁_mem
              have hsl2 : L.slope < L₂.slope := hright_sl L₂ hL₂_mem
              have hdom' := (dominated_iff_dualPoint_above_chord hsl1 hsl2).1.mpr hlr x
              exact hdom'.trans (max_le (eval_le_envelopeEval hL₁_F x)
                (eval_le_envelopeEval hL₂_F x))
        · cases hrh : right.head? with
          | none => simp [hrh] at hlo
          | some L₂ =>
            simp only [hrh, Option.map_some] at hlo
            have hL₂_mem : L₂ ∈ right := List.mem_of_head? hrh
            have hL₂_F : L₂ ∈ F := (List.mem_filter.mp hL₂_mem).1
            have hsl2 : L.slope < L₂.slope := hright_sl L₂ hL₂_mem
            have hle := (AffineLine.eval_le_iff_of_slope_lt hsl2 x).mpr (hlo.trans hx.1)
            exact hle.trans (eval_le_envelopeEval hL₂_F x)
        · cases hlg : left.getLast? with
          | none => simp [hlg] at hhi
          | some L₁ =>
            simp only [hlg, Option.map_some] at hhi
            have hL₁_mem : L₁ ∈ left := List.mem_of_getLast? hlg
            have hL₁_F : L₁ ∈ F := (List.mem_filter.mp hL₁_mem).1
            have hsl1 : L₁.slope < L.slope := hleft_sl L₁ hL₁_mem
            have hle := (AffineLine.eval_ge_iff_of_slope_lt hsl1 x).mpr (hx.2.trans hhi)
            exact hle.trans (eval_le_envelopeEval hL₁_F x)
      exact (max_eq_left hLle).symm
    · -- Accepted: construct a witness `x₀ ∈ [lo, hi]` strictly beating all lines in `F`
      push Not at hdom
      obtain ⟨hnotLR, hnotLo, hnotHi⟩ := hdom
      have hx₀_ex : ∃ x₀ ∈ Set.Icc lo hi, ∀ L' ∈ F, L'.eval x₀ < L.eval x₀ := by
        cases hmid_eq : mid with
        | cons Lm mt =>
          have hmt : mt = [] := by
            have := hmid_len
            rw [hmid_eq] at this
            cases mt with
            | nil => rfl
            | cons _ _ => simp at this
          subst hmt
          have hLm_lt : Lm.intercept < L.intercept := hmid_lt Lm (hmid_eq ▸ List.mem_cons_self)
          have hLm_sl : Lm.slope = L.slope := by
            have : Lm ∈ mid := hmid_eq ▸ List.mem_cons_self
            simpa [mid] using (List.mem_filter.mp this).2
          have hLm_F : Lm ∈ F := (List.mem_filter.mp (hmid_eq ▸ List.mem_cons_self)).1
          rcases eq_or_lt_of_le hF.le_bounds with heq | hlt_bounds
          · -- `lo = hi`: `F` must be `[Lm]`, so `x₀ = lo` works!
            have hF_single : F = [Lm] := by
              cases F with
              | nil => exact False.elim hF
              | cons a rest =>
                cases rest with
                | nil =>
                  simp only [List.mem_singleton] at hLm_F
                  rw [hLm_F]
                | cons b tail =>
                  exact absurd (hF.2.1.trans hF.2.2.1) (by linarith)
            refine ⟨lo, ⟨le_rfl, hF.le_bounds⟩, fun L' hL' => ?_⟩
            rw [hF_single, List.mem_singleton] at hL'
            subst hL'
            simp only [AffineLine.eval, hLm_sl]; linarith
          · obtain ⟨u, v, hu, huv, hv, hstrict⟩ :=
              hF.exists_open_strict_interval hlt_bounds Lm hLm_F
            let x₀ := (u + v) / 2
            have hx₀_oo : x₀ ∈ Set.Ioo u v := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
            refine ⟨x₀, ⟨hu.trans hx₀_oo.1.le, hx₀_oo.2.le.trans hv⟩, fun L' hL' => ?_⟩
            have hLm_L : Lm.eval x₀ < L.eval x₀ := by simp only [AffineLine.eval, hLm_sl]; linarith
            by_cases heq' : L' = Lm
            · exact heq' ▸ hLm_L
            · exact (hstrict x₀ hx₀_oo L' hL' heq').trans hLm_L
        | nil =>
          have hF_lr : F = left ++ right := by
            rw [hsplit, hmid_eq, List.append_nil]
          by_cases hL_empty : left = []
          · have hR_ne : right ≠ [] := by
              intro hr
              have : F = [] := by rw [hF_lr, hL_empty, hr]; rfl
              exact hF.ne_nil this
            cases hR_eq : right with
            | nil => exact absurd hR_eq hR_ne
            | cons L₂ rtail =>
              have hrh : right.head? = some L₂ := by simp [hR_eq]
              simp only [hrh, Option.map_some, not_le] at hnotLo
              have hsl2 : L.slope < L₂.slope := hright_sl L₂ (hR_eq ▸ List.mem_cons_self)
              have hL2_lt : L₂.eval lo < L.eval lo :=
                (AffineLine.eval_gt_iff_of_slope_lt hsl2 lo).mpr hnotLo
              have hF_eq_R : F = L₂ :: rtail := by rw [hF_lr, hL_empty, hR_eq]; rfl
              have hF' : IsUpperEnvelope lo hi (L₂ :: rtail) := hF_eq_R ▸ hF
              refine ⟨lo, ⟨le_rfl, hF.le_bounds⟩, fun L' hL' => ?_⟩
              rw [hF_eq_R] at hL'
              rcases List.mem_cons.mp hL' with rfl | htail
              · exact hL2_lt
              · exact (hF'.head_eval_gt_of_le le_rfl L' htail).trans hL2_lt
          · by_cases hR_empty : right = []
            · have hF_eq_L : F = left := by rw [hF_lr, hR_empty, List.append_nil]
              set L₁ := left.getLast hL_empty
              have hlg : left.getLast? = some L₁ := List.getLast?_eq_some_getLast hL_empty
              simp only [hlg, Option.map_some, not_le] at hnotHi
              have hsl1 : L₁.slope < L.slope := hleft_sl L₁ (List.getLast_mem hL_empty)
              have hL1_lt : L₁.eval hi < L.eval hi :=
                (AffineLine.eval_lt_iff_of_slope_lt hsl1 hi).mpr hnotHi
              refine ⟨hi, ⟨hF.le_bounds, le_rfl⟩, fun L' hL' => ?_⟩
              have hF_split : F = F.dropLast ++ [F.getLast hF.ne_nil] :=
                (List.dropLast_append_getLast hF.ne_nil).symm
              have hlast_eq : F.getLast hF.ne_nil = L₁ := by
                simp only [L₁]
                congr 1
              rw [hF_split, List.mem_append, List.mem_singleton] at hL'
              rcases hL' with hpre | rfl
              · exact (hF.last_eval_gt_of_ge le_rfl L' hpre).trans (hlast_eq.symm ▸ hL1_lt)
              · exact hlast_eq.symm ▸ hL1_lt
            · -- Both `left` and `right` are nonempty: `x₀ = L₁.intersectX L₂ ∈ (lo, hi)`!
              set L₁ := left.getLast hL_empty
              set L₂ := right.head hR_empty
              have hlg : left.getLast? = some L₁ := List.getLast?_eq_some_getLast hL_empty
              have hrh : right.head? = some L₂ := List.head?_eq_some_head hR_empty
              simp only [hlg, hrh, Option.map_some, not_le] at hnotLR
              have hF_app : IsUpperEnvelope lo hi (left ++ right) := hF_lr ▸ hF
              obtain ⟨_, hjoin⟩ := isUpperEnvelope_of_append_right hF_app hR_empty
              obtain ⟨hsl12, hlo_m, hm_hi, hLenv, hRenv⟩ := hjoin hL_empty
              set x₀ := L₁.intersectX L₂
              have hsl1 : L₁.slope < L.slope := hleft_sl L₁ (List.getLast_mem hL_empty)
              have hsl2 : L.slope < L₂.slope := hright_sl L₂ (List.head_mem hR_empty)
              have hx1_lt : L₁.intersectX L < x₀ :=
                (AffineLine.intersectX_lt_iff_left hsl1 hsl2).mp hnotLR
              have hL1_lt : L₁.eval x₀ < L.eval x₀ :=
                (AffineLine.eval_lt_iff_of_slope_lt hsl1 x₀).mpr hx1_lt
              have hL2_eq : L₂.eval x₀ = L₁.eval x₀ :=
                (AffineLine.eval_intersectX_eq hsl12.ne).symm
              refine ⟨x₀, ⟨hlo_m.le, hm_hi.le⟩, fun L' hL' => ?_⟩
              rw [hF_lr, List.mem_append] at hL'
              rcases hL' with hL'L | hL'R
              · have hsplitL : left = left.dropLast ++ [L₁] :=
                  (List.dropLast_append_getLast hL_empty).symm
                rw [hsplitL, List.mem_append, List.mem_singleton] at hL'L
                rcases hL'L with hpre | rfl
                · exact (hLenv.last_eval_gt_of_ge le_rfl L' hpre).trans hL1_lt
                · exact hL1_lt
              · cases hR_eq : right with
                | nil => exact absurd hR_eq hR_empty
                | cons r0 rtail =>
                  have hr0 : r0 = L₂ := by simp [L₂, hR_eq]
                  subst hr0
                  rw [hR_eq] at hL'R hRenv
                  rcases List.mem_cons.mp hL'R with rfl | htail
                  · exact hL2_eq.symm ▸ hL1_lt
                  · exact (hRenv.head_eval_gt_of_le le_rfl L' htail).trans (hL2_eq.symm ▸ hL1_lt)
      obtain ⟨x₀, hx₀, hbeat⟩ := hx₀_ex
      have hleft_env : left ≠ [] → IsUpperEnvelope lo hi left := fun hne => by
        have hF_app : IsUpperEnvelope lo hi (left ++ (mid ++ right)) := by
          rw [← List.append_assoc, ← hsplit]; exact hF
        exact isUpperEnvelope_of_append_left hF_app hne
      have hright_env : right ≠ [] → IsUpperEnvelope lo hi right := fun hne => by
        have hF_app : IsUpperEnvelope lo hi ((left ++ mid) ++ right) := hsplit ▸ hF
        exact (isUpperEnvelope_of_append_right hF_app hne).1
      have hPL := popLeft_spec (x₀ := x₀) left.reverse
        (fun hne => by simpa using hleft_env (List.reverse_ne_nil_iff.mp hne))
        (fun L' hL' => hleft_sl L' (List.mem_reverse.mp hL'))
        (fun L' hL' => hbeat L' (List.mem_filter.mp (List.mem_reverse.mp hL')).1)
      have hPR := popRight_spec (x₀ := x₀) right hright_env hright_sl
        (fun L' hL' => hbeat L' (List.mem_filter.mp hL').1)
      set PL := (popLeft lo L left.reverse).reverse
      set PR := popRight hi L right
      have hres_env : IsUpperEnvelope lo hi (PL ++ [L] ++ PR) := by
        have hL_PR : ∀ lo' : ℝ, lo' ≤ x₀ → IsUpperEnvelope lo' hi (L :: PR) := by
          intro lo' hlo'
          by_cases hPR_ne : PR = []
          · rw [hPR_ne]; exact hlo'.trans hx₀.2
          · obtain ⟨hs, hx', hh, he, _⟩ := hPR.2.1 hPR_ne
            cases hPR_eq : PR with
            | nil => exact absurd hPR_eq hPR_ne
            | cons r0 rtail =>
              have hr0 : PR.head hPR_ne = r0 := by simp [hPR_eq]
              rw [hr0] at hs hx' hh he
              rw [hPR_eq] at he
              exact ⟨hs, hlo'.trans_lt hx', hh, he⟩
        by_cases hPL_ne : popLeft lo L left.reverse = []
        · have hPL_eq : PL = [] := by simp [PL, hPL_ne]
          rw [hPL_eq, List.nil_append, List.singleton_append]
          exact hL_PR lo hx₀.1
        · obtain ⟨hs, hl, hx', he, _⟩ := hPL.2.1 hPL_ne
          have hlast_PL : PL.getLast (List.reverse_ne_nil_iff.mpr hPL_ne) =
              (popLeft lo L left.reverse).head hPL_ne :=
            List.getLast_reverse (List.reverse_ne_nil_iff.mpr hPL_ne)
          have hmid_env : IsUpperEnvelope ((popLeft lo L left.reverse).head hPL_ne |>.intersectX L)
              hi (L :: PR) := hL_PR _ hx'.le
          have hcat : PL ++ [L] ++ PR = PL ++ (L :: PR) := by simp [List.append_assoc]
          rw [hcat]
          exact IsUpperEnvelope.append_middle he hmid_env
            (by simpa [hlast_PL] using hs) (by simp [hlast_PL]) hl (hx'.trans_le hx₀.2)
      have hres_sub : ∀ L' ∈ PL ++ [L] ++ PR, L' = L ∨ L' ∈ F := by
        intro L' hL'
        simp only [List.mem_append, List.mem_singleton] at hL'
        rcases hL' with (h1 | rfl) | h3
        · exact Or.inr
            (List.mem_filter.mp (List.mem_reverse.mp (hPL.2.2 L' (List.mem_reverse.mp h1)))).1
        · exact Or.inl rfl
        · exact Or.inr (List.mem_filter.mp (hPR.2.2 L' h3)).1
      refine ⟨hres_env, fun x hx => ?_, hres_sub⟩
      apply le_antisymm
      · rw [envelopeEval_le_iff hres_env.ne_nil]
        intro L' hL'
        rcases hres_sub L' hL' with rfl | hL'F
        · exact le_max_right _ _
        · exact (eval_le_envelopeEval hL'F x).trans (le_max_left _ _)
      · refine max_le ?_ (eval_le_envelopeEval (by simp) x)
        rw [envelopeEval_le_iff hF.ne_nil]
        intro L' hL'
        have hmem_split : L' ∈ left ∨ L' ∈ mid ∨ L' ∈ right := by
          rw [hsplit, List.mem_append, List.mem_append] at hL'
          tauto
        rcases hmem_split with hL'L | hL'M | hL'R
        · have hL'rev : L' ∈ left.reverse := List.mem_reverse.mpr hL'L
          by_cases hPL_ne : popLeft lo L left.reverse = []
          · exact (hPL.1 hPL_ne x hx L' hL'rev).trans (eval_le_envelopeEval (by simp) x)
          · have hle := (hPL.2.1 hPL_ne).2.2.2.2 x hx L' hL'rev
            refine hle.trans (max_le ?_ (eval_le_envelopeEval (by simp) x))
            rw [envelopeEval_le_iff (List.reverse_ne_nil_iff.mpr hPL_ne)]
            intro a ha
            exact eval_le_envelopeEval (by simp [PL, ha]) x
        · have hLm_sl : L'.slope = L.slope := by simpa [mid] using (List.mem_filter.mp hL'M).2
          have hLm_lt : L'.intercept < L.intercept := hmid_lt L' hL'M
          have hle : L'.eval x ≤ L.eval x := by simp only [AffineLine.eval, hLm_sl]; linarith
          exact hle.trans (eval_le_envelopeEval (by simp) x)
        · by_cases hPR_ne : PR = []
          · exact (hPR.1 hPR_ne x hx L' hL'R).trans (eval_le_envelopeEval (by simp) x)
          · have hle := (hPR.2.1 hPR_ne).2.2.2.2 x hx L' hL'R
            refine hle.trans (max_le (eval_le_envelopeEval (by simp) x) ?_)
            rw [envelopeEval_le_iff hPR_ne]
            intro a ha
            exact eval_le_envelopeEval (by simp [PR, ha]) x

/-- **Invariant preservation of Algorithms 4–6 (`main.tex:707-773`)**: `insertLine lo hi F L`
preserves `IsUpperEnvelope lo hi`. -/
theorem insertLine_isUpperEnvelope {lo hi : ℝ} {F : List AffineLine}
    (hF : IsUpperEnvelope lo hi F) (L : AffineLine) :
    IsUpperEnvelope lo hi (insertLine lo hi F L) :=
  (insertLine_spec hF L).1

/-- **Exact upper-envelope update of Algorithms 4–6 (`main.tex:707-773`)**: for every
`x ∈ [lo, hi]`, `envelopeEval (insertLine lo hi F L) x = max (envelopeEval F x) (L.eval x)`. -/
theorem insertLine_envelopeEval {lo hi : ℝ} {F : List AffineLine}
    (hF : IsUpperEnvelope lo hi F) (L : AffineLine) {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    envelopeEval (insertLine lo hi F L) x = max (envelopeEval F x) (L.eval x) :=
  (insertLine_spec hF L).2.1 x hx

/-- Every line in `insertLine lo hi F L` is either `L` or already in `F`. -/
theorem insertLine_subset {lo hi : ℝ} {F : List AffineLine}
    (hF : IsUpperEnvelope lo hi F) (L : AffineLine) {L' : AffineLine}
    (hL' : L' ∈ insertLine lo hi F L) : L' = L ∨ L' ∈ F :=
  (insertLine_spec hF L).2.2 L' hL'

/-- Build the upper envelope on `[lo, hi]` from an initial line `init` and a list `Ls` of
additional affine lines by iterating `insertLine` (Algorithms 4–6). -/
noncomputable def buildUpperEnvelope (lo hi : ℝ) (init : AffineLine) (Ls : List AffineLine) :
    List AffineLine :=
  Ls.foldl (insertLine lo hi) [init]

/-- `buildUpperEnvelope` always produces a valid `IsUpperEnvelope lo hi`. -/
theorem buildUpperEnvelope_isUpperEnvelope {lo hi : ℝ} (hle : lo ≤ hi) (init : AffineLine)
    (Ls : List AffineLine) :
    IsUpperEnvelope lo hi (buildUpperEnvelope lo hi init Ls) := by
  have hfold : ∀ (acc l : List AffineLine),
      IsUpperEnvelope lo hi acc → IsUpperEnvelope lo hi (l.foldl (insertLine lo hi) acc) := by
    intro acc l; induction l generalizing acc with
    | nil => exact id
    | cons a _ ih => intro h; exact ih _ (insertLine_isUpperEnvelope h a)
  exact hfold [init] Ls hle

/-- Every line in `buildUpperEnvelope lo hi init Ls` belongs to `init :: Ls`. -/
theorem buildUpperEnvelope_subset {lo hi : ℝ} (hle : lo ≤ hi) (init : AffineLine)
    (Ls : List AffineLine) {L : AffineLine} (hL : L ∈ buildUpperEnvelope lo hi init Ls) :
    L ∈ init :: Ls := by
  have hfold : ∀ (acc l : List AffineLine), IsUpperEnvelope lo hi acc →
      ∀ L' ∈ l.foldl (insertLine lo hi) acc, L' ∈ acc ∨ L' ∈ l := by
    intro acc l; induction l generalizing acc with
    | nil => intro _ _ h; exact Or.inl h
    | cons a _ ih =>
      intro hacc L' hL'
      rcases ih _ (insertLine_isUpperEnvelope hacc a) L' hL' with h1 | h2
      · rcases insertLine_subset hacc a h1 with rfl | hacc'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hacc'
      · exact Or.inr (List.mem_cons_of_mem a h2)
  rcases hfold [init] Ls hle L hL with h1 | h2
  · rw [List.mem_singleton] at h1; exact h1 ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem init h2

/-- **Exactness of `buildUpperEnvelope` (`main.tex:707-773`)**: on `[lo, hi]`, the envelope built
by iterating Algorithms 4–6 evaluates to the exact pointwise maximum of `init :: Ls`. -/
theorem buildUpperEnvelope_envelopeEval {lo hi : ℝ} (hle : lo ≤ hi) (init : AffineLine)
    (Ls : List AffineLine) {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    envelopeEval (buildUpperEnvelope lo hi init Ls) x = envelopeEval (init :: Ls) x := by
  have hfold : ∀ (acc l : List AffineLine), IsUpperEnvelope lo hi acc →
      envelopeEval (l.foldl (insertLine lo hi) acc) x =
        max (envelopeEval acc x) (if l = [] then envelopeEval acc x else envelopeEval l x) := by
    intro acc l; induction l generalizing acc with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hacc
      rw [List.foldl_cons, ih _ (insertLine_isUpperEnvelope hacc a),
        insertLine_envelopeEval hacc a hx]
      cases rest with
      | nil => simp [envelopeEval_singleton]
      | cons b tail =>
        simp only [List.cons_ne_nil, ↓reduceIte,
          envelopeEval_cons_ne_nil a (List.cons_ne_nil b tail), max_assoc]
  rw [buildUpperEnvelope, hfold [init] Ls hle]
  cases Ls with
  | nil => simp [envelopeEval_singleton]
  | cons a rest =>
    simp [envelopeEval_cons_ne_nil init (List.cons_ne_nil a rest), envelopeEval_singleton]

/-! ## Case-1 Counterexample for Algorithm 5 (`alg:rl`, `main.tex:735, 742`) -/

/-- **Case-1 Counterexample for Algorithm 5 (`alg:rl`, `main.tex:735, 742`)**:
when `F* = [⟨1, 0⟩]` on `[0, 1]` and we insert `L* = ⟨1, 1⟩`, Algorithm 4 (`main.tex:710-713`) does
not return early because `b_1 = 0 < 1 = b*`. Yet literal Algorithm 5 checks strict inequalities
`a* > a_{|F*|}` (line 735) and `a* < a_1` (line 742), both of which are false (`1 = 1`), leaving
both index sets `{i : a_i > a*}` and `{i : a_i < a*}` empty. The repaired `insertLine` (using
non-strict `≥`/`≤` boundary checks) returns `[L*]`. -/
theorem alg5_boundary_counterexample :
    let F : List AffineLine := [⟨1, 0⟩]
    let Lstar : AffineLine := ⟨1, 1⟩
    IsUpperEnvelope 0 1 F ∧
    (¬ ∃ L' ∈ F, L'.slope = Lstar.slope ∧ Lstar.intercept ≤ L'.intercept) ∧
    (¬ (Lstar.slope > (F.getLast (List.cons_ne_nil _ _)).slope)) ∧
    (F.filter (fun L' => decide (L'.slope > Lstar.slope)) = []) ∧
    (¬ (Lstar.slope < (F.head (List.cons_ne_nil _ _)).slope)) ∧
    (F.filter (fun L' => decide (L'.slope < Lstar.slope)) = []) ∧
    insertLine 0 1 F Lstar = [Lstar] := by
  refine ⟨by norm_num [IsUpperEnvelope], by simp, by norm_num, by simp, by norm_num, by simp, ?_⟩
  unfold insertLine popLeft popRight
  norm_num

/-! ## Strict Dominance Pruning on Non-Degenerate Intervals -/

/-- **Strict dominance pruning preserves the upper envelope on non-degenerate intervals**:
for any nonempty finite set `S` of pairwise distinct affine lines and `lo < hi`, the set `Sstar`
of strictly undominated lines of `S` on `[lo, hi]` is nonempty and attains the exact maximum of
`S` at every point `x ∈ [lo, hi]`. -/
theorem strict_envelope_preserves_max_of_lt {lo hi : ℝ} (hlt : lo < hi)
    (S : Finset AffineLine) (hS : S.Nonempty) :
    ∃ Sstar : Finset AffineLine,
      (∀ L, L ∈ Sstar ↔
        L ∈ S ∧ ∃ x ∈ Set.Icc lo hi, ∀ L' ∈ S, L' ≠ L → L'.eval x < L.eval x) ∧
      Sstar.Nonempty ∧
      ∀ x ∈ Set.Icc lo hi, ∃ L ∈ Sstar, ∀ L' ∈ S, L'.eval x ≤ L.eval x := by
  classical
  let Sstar : Finset AffineLine :=
    S.filter fun L => ∃ x ∈ Set.Icc lo hi, ∀ L' ∈ S, L' ≠ L → L'.eval x < L.eval x
  refine ⟨Sstar, fun L => Finset.mem_filter, ?_⟩
  obtain ⟨L₀, hL₀⟩ := hS
  let rest : List AffineLine := (S.erase L₀).toList
  let F : List AffineLine := buildUpperEnvelope lo hi L₀ rest
  have hF_env : IsUpperEnvelope lo hi F := buildUpperEnvelope_isUpperEnvelope hlt.le L₀ rest
  have hmem_list : ∀ L : AffineLine, L ∈ L₀ :: rest ↔ L ∈ S := by
    intro L
    simp only [rest, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
    exact ⟨by rintro (rfl | ⟨_, hLS⟩); exacts [hL₀, hLS],
      fun hLS => if h : L = L₀ then Or.inl h else Or.inr ⟨h, hLS⟩⟩
  have hF_sub : ∀ L ∈ F, L ∈ Sstar := by
    intro L hLF
    have hLS : L ∈ S := (hmem_list L).mp (buildUpperEnvelope_subset hlt.le L₀ rest hLF)
    refine Finset.mem_filter.mpr ⟨hLS, ?_⟩
    obtain ⟨u, v, hu, huv, hv, hstrictF⟩ := hF_env.exists_open_strict_interval hlt L hLF
    let bad : Finset ℝ := S.image (fun L' : AffineLine => L.intersectX L')
    let step : ℝ := (v - u) / ((S.card + 2 : ℕ) : ℝ)
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr huv) (by positivity)
    let pts : Finset ℝ :=
      (Finset.range (S.card + 1)).image fun k : ℕ => u + ((k + 1 : ℕ) : ℝ) * step
    have hpts_card : pts.card = S.card + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a _ b _ hab
      have hcast : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) :=
        mul_right_cancel₀ hstep_pos.ne' (by linarith)
      exact Nat.succ.inj (Nat.cast_injective hcast)
    have hlt_card : bad.card < pts.card :=
      hpts_card ▸ Nat.lt_succ_of_le (Finset.card_image_le (s := S))
    obtain ⟨x, hx_pts, hx_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    obtain ⟨k, hk_range, rfl⟩ := Finset.mem_image.mp hx_pts
    have hk_lt : k < S.card + 1 := Finset.mem_range.mp hk_range
    have hx_oo : u + ((k + 1 : ℕ) : ℝ) * step ∈ Set.Ioo u v := by
      have hk1_lt : ((k + 1 : ℕ) : ℝ) < ((S.card + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 < S.card + 2)
      have hden : (0 : ℝ) < ((S.card + 2 : ℕ) : ℝ) := by positivity
      have h1 : 0 < ((k + 1 : ℕ) : ℝ) * step := mul_pos (by positivity) hstep_pos
      have h2 : ((k + 1 : ℕ) : ℝ) * step < v - u := by
        dsimp only [step]; rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
      exact ⟨by linarith, by linarith⟩
    let x := u + ((k + 1 : ℕ) : ℝ) * step
    have hx_Icc : x ∈ Set.Icc lo hi := ⟨hu.trans hx_oo.1.le, hx_oo.2.le.trans hv⟩
    refine ⟨x, hx_Icc, fun L' hL'S hne => ?_⟩
    have hF_eval : envelopeEval F x = L.eval x :=
      le_antisymm ((envelopeEval_le_iff hF_env.ne_nil x _).mpr fun a ha =>
        if haL : a = L then haL ▸ le_rfl else (hstrictF x hx_oo a ha haL).le)
        (eval_le_envelopeEval hLF x)
    have hle : L'.eval x ≤ L.eval x := by
      have h1 := eval_le_envelopeEval ((hmem_list L').mpr hL'S) x
      have h2 := buildUpperEnvelope_envelopeEval hlt.le L₀ rest hx_Icc
      linarith
    refine lt_of_le_of_ne hle fun heq => ?_
    by_cases hsl : L.slope = L'.slope
    · have hint : L.intercept = L'.intercept := by simp only [AffineLine.eval, hsl] at heq; linarith
      exact hne (AffineLine.ext hsl.symm hint.symm)
    · have hx_int : x = L.intersectX L' := by
        rw [AffineLine.intersectX, eq_div_iff (sub_ne_zero.mpr (Ne.symm hsl))]
        simp only [AffineLine.eval] at heq; linarith
      exact hx_not_bad (Finset.mem_image.mpr ⟨L', hL'S, hx_int.symm⟩)
  constructor
  · obtain ⟨L, hLF⟩ := List.exists_mem_of_ne_nil F hF_env.ne_nil
    exact ⟨L, hF_sub L hLF⟩
  · intro x hx
    obtain ⟨L, hLF, hLeq⟩ := exists_mem_envelopeEval_eq hF_env.ne_nil x
    refine ⟨L, hF_sub L hLF, fun L' hL'S => ?_⟩
    have h1 := eval_le_envelopeEval ((hmem_list L').mpr hL'S) x
    have h2 := buildUpperEnvelope_envelopeEval hlt.le L₀ rest hx
    linarith

end

end Papers.arxiv_2511_17105
