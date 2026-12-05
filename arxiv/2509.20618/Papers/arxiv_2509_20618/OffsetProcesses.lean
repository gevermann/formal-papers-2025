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

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import Papers.arxiv_2509_20618.Defs
public import Papers.arxiv_2509_20618.SequentialDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offset Rademacher Processes, Khintchine Block Bounds, and Sign-Cube Splits

Non-sequential and sequential offset Rademacher processes, their uniform Rademacher expectations,
sharp `L^1`--`L^2` Khintchine block-average lower bounds on Boolean sign cubes, and two-way /
three-way conditional expectation decompositions for `arXiv:2509.20618v1`.

## Main declarations

- `Papers.arxiv_2509_20618.rademacherPM`: signed Rademacher map `Bool → ℝ` (`true ↦ 1`,
  `false ↦ -1`) and algebraic `@[simp]` lemmas.
- `Papers.arxiv_2509_20618.nonseqOffsetRademacher`,
  `Papers.arxiv_2509_20618.expectedNonseqOffsetRademacher`: non-sequential offset Rademacher
  process and its uniform Rademacher expectation, with boundedness-above, supremum, horizon-zero,
  and monotonicity APIs.
- `Papers.arxiv_2509_20618.seqOffsetRademacher`,
  `Papers.arxiv_2509_20618.expectedSeqOffsetRademacher`,
  `Papers.arxiv_2509_20618.tupleMistakeTree`: sequential offset Rademacher process along
  `ProbabilityTheory.MistakeTree`s, its uniform Rademacher expectation, constant-level tuple trees,
  and boundedness-above, supremum, leaf, and monotonicity APIs.
- `Papers.arxiv_2509_20618.one_div_sqrt_two_mul_le_avg_abs_rademacherSum`,
  `Papers.arxiv_2509_20618.sqrt_one_div_two_mul_le_avg_abs_rademacherMean`,
  `Papers.arxiv_2509_20618.avg_abs_rademacherSum_fin_two`: sharp `(1 / √2) √k` Khintchine
  block-average inequality on `Fin k → Bool` bridged from
  `TauCeti.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one`, its normalized block-mean
  form, and its `k = 2` equality witness.
- `Papers.arxiv_2509_20618.finBoolTwoSplitEquiv`,
  `Papers.arxiv_2509_20618.avg_finBool_eq_prefix_suffix`,
  `Papers.arxiv_2509_20618.finBoolThreeSplitEquiv`,
  `Papers.arxiv_2509_20618.avg_finBool_eq_three_split`,
  `Papers.arxiv_2509_20618.avg_finBool_cond_block`,
  `Papers.arxiv_2509_20618.avg_finBool_block_marginal`: two-way and three-way Boolean sign-cube
  equivalences and conditional / marginal expectation decompositions.

## Source correspondence

Corresponds to `natarajan.tex` (`arXiv:2509.20618v1`):
- Section 2.4, `\label{eq: offset-nonsequential}` (`L213–218`): `rademacherPM`,
  `nonseqOffsetRademacher`, `expectedNonseqOffsetRademacher`.
- Section 3.4 (`L370–373`): `seqOffsetRademacher`, `expectedSeqOffsetRademacher`.
- Appendix A.5 (`L646–670`) and Appendix B.3
  (`L906–933`):
  `one_div_sqrt_two_mul_le_avg_abs_rademacherSum`,
  `sqrt_one_div_two_mul_le_avg_abs_rademacherMean`, `finBoolTwoSplitEquiv`,
  `avg_finBool_eq_prefix_suffix`, `finBoolThreeSplitEquiv`, `avg_finBool_eq_three_split`,
  `avg_finBool_cond_block`, `avg_finBool_block_marginal`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

/-! ### 1. Rademacher Signs and Offset Rademacher Processes -/

section OffsetRademacher

/-- Signed Rademacher variable mapping `true ↦ 1` and `false ↦ -1` in `ℝ`. -/
def rademacherPM (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `rademacherPM`. -/
lemma rademacherPM_def (b : Bool) : rademacherPM b = if b then 1 else -1 := by rfl

/-- `rademacherPM true` equals `1`. -/
@[simp, grind =]
lemma rademacherPM_true : rademacherPM true = 1 := by rfl

/-- `rademacherPM false` equals `-1`. -/
@[simp, grind =]
lemma rademacherPM_false : rademacherPM false = -1 := by rfl

/-- The square of `rademacherPM b` is `1`. -/
@[simp, grind =]
lemma rademacherPM_sq (b : Bool) : rademacherPM b ^ 2 = 1 := by
  cases b <;> simp

/-- The absolute value of `rademacherPM b` is `1`. -/
@[simp, grind =]
lemma rademacherPM_abs (b : Bool) : |rademacherPM b| = 1 := by
  cases b <;> simp

/-- Multiplying `rademacherPM b` by itself yields `1`. -/
@[simp, grind =]
lemma rademacherPM_mul_self (b : Bool) : rademacherPM b * rademacherPM b = 1 := by
  cases b <;> simp

/-- `rademacherPM b` lies in `[-1, 1]`. -/
lemma rademacherPM_mem_Icc (b : Bool) : rademacherPM b ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> simp

/-- `rademacherPM b` is nonzero. -/
lemma rademacherPM_ne_zero (b : Bool) : rademacherPM b ≠ 0 := by
  cases b <;> norm_num

/-- `rademacherPM b = 1` if and only if `b = true`. -/
@[simp, grind =]
lemma rademacherPM_eq_one_iff (b : Bool) : rademacherPM b = 1 ↔ b = true := by
  cases b <;> norm_num

/-- `rademacherPM b = -1` if and only if `b = false`. -/
@[simp, grind =]
lemma rademacherPM_eq_neg_one_iff (b : Bool) : rademacherPM b = -1 ↔ b = false := by
  cases b <;> norm_num

/-- The sum of `rademacherPM b` over `b : Bool` is `0`. -/
lemma sum_bool_rademacherPM : (∑ b : Bool, rademacherPM b) = 0 := by
  simp

private def boolUnitsIntEquiv : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun u := decide (u = 1)
  left_inv b := by cases b <;> rfl
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma coe_boolUnitsIntEquiv (b : Bool) :
    ((boolUnitsIntEquiv b : ℤ) : ℝ) = rademacherPM b := by
  cases b <;> simp [boolUnitsIntEquiv]

/-- Non-sequential offset Rademacher process at scale `C` for a function class `F : Set (X → ℝ)`,
centers `μ : Fin n → ℝ`, contexts `x : Fin n → X`, and Rademacher signs `ε : Fin n → Bool`:
`sup_{f ∈ F} ∑ t, (C * ε_t * (f(x_t) - μ_t) - (f(x_t) - μ_t)^2)`. -/
def nonseqOffsetRademacher {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) (ε : Fin n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ f ∈ F, r =
    ∑ t : Fin n, (C * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2) }

/-- Definitional unfolding of `nonseqOffsetRademacher`. -/
lemma nonseqOffsetRademacher_def {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) (ε : Fin n → Bool) :
    nonseqOffsetRademacher F C μ x ε =
      sSup { r : ℝ | ∃ f ∈ F, r =
        ∑ t : Fin n, (C * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2) } := by
  rfl

/-- Uniform Rademacher expectation of the non-sequential offset Rademacher process over
`ε : Fin n → Bool`. -/
def expectedNonseqOffsetRademacher {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) : ℝ :=
  (∑ ε : Fin n → Bool, nonseqOffsetRademacher F C μ x ε) / (2 : ℝ) ^ n

/-- Definitional unfolding of `expectedNonseqOffsetRademacher`. -/
lemma expectedNonseqOffsetRademacher_def {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) :
    expectedNonseqOffsetRademacher F C μ x =
      (∑ ε : Fin n → Bool, nonseqOffsetRademacher F C μ x ε) / (2 : ℝ) ^ n := by
  rfl

/-- Sequential offset Rademacher process at scale `C` along depth-`n` trees `μ : MistakeTree ℝ n`
and `x : MistakeTree X n` and Rademacher path `ε : Fin n → Bool`:
`sup_{f ∈ F} ∑ t, (C * ε_t * (f(x_t(ε)) - μ_t(ε)) - (f(x_t(ε)) - μ_t(ε))^2)`. -/
def seqOffsetRademacher {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : MistakeTree ℝ n) (x : MistakeTree X n) (ε : Fin n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ f ∈ F, r = ∑ t : Fin n,
    (C * rademacherPM (ε t) * (f (x.queryAt ε t) - μ.queryAt ε t) -
      (f (x.queryAt ε t) - μ.queryAt ε t) ^ 2) }

/-- Definitional unfolding of `seqOffsetRademacher`. -/
lemma seqOffsetRademacher_def {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : MistakeTree ℝ n) (x : MistakeTree X n) (ε : Fin n → Bool) :
    seqOffsetRademacher F C μ x ε =
      sSup { r : ℝ | ∃ f ∈ F, r = ∑ t : Fin n,
        (C * rademacherPM (ε t) * (f (x.queryAt ε t) - μ.queryAt ε t) -
          (f (x.queryAt ε t) - μ.queryAt ε t) ^ 2) } := by
  rfl

/-- Uniform Rademacher expectation of the sequential offset Rademacher process over
`ε : Fin n → Bool`. -/
def expectedSeqOffsetRademacher {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : MistakeTree ℝ n) (x : MistakeTree X n) : ℝ :=
  (∑ ε : Fin n → Bool, seqOffsetRademacher F C μ x ε) / (2 : ℝ) ^ n

/-- Definitional unfolding of `expectedSeqOffsetRademacher`. -/
lemma expectedSeqOffsetRademacher_def {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : MistakeTree ℝ n) (x : MistakeTree X n) :
    expectedSeqOffsetRademacher F C μ x =
      (∑ ε : Fin n → Bool, seqOffsetRademacher F C μ x ε) / (2 : ℝ) ^ n := by
  rfl

/-- Constant-level `MistakeTree` associated to a tuple `v : Fin n → α`, taking value `v t` at
depth `t` along every sign path. -/
def tupleMistakeTree {α : Type*} : ∀ {n : ℕ}, (Fin n → α) → MistakeTree α n
  | 0, _ => .leaf
  | _ + 1, v => .node (v 0) (tupleMistakeTree fun j ↦ v j.succ)
      (tupleMistakeTree fun j ↦ v j.succ)

/-- Querying `tupleMistakeTree v` at depth `t` along any path `b` returns `v t`. -/
@[simp, grind =]
lemma queryAt_tupleMistakeTree {α : Type*} :
    ∀ {n : ℕ} (v : Fin n → α) (b : Fin n → Bool) (t : Fin n),
      (tupleMistakeTree v).queryAt b t = v t
  | 0, _, _, t => t.elim0
  | _ + 1, v, b, t => by
    refine Fin.cases (by simp [tupleMistakeTree]) (fun j ↦ ?_) t
    rw [tupleMistakeTree, MistakeTree.queryAt_node_succ]
    cases b 0 <;> simp [queryAt_tupleMistakeTree]

/-- Along constant-level trees, `seqOffsetRademacher` reduces to `nonseqOffsetRademacher`. -/
@[simp, grind =]
lemma seqOffsetRademacher_tupleMistakeTree {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) (ε : Fin n → Bool) :
    seqOffsetRademacher F C (tupleMistakeTree μ) (tupleMistakeTree x) ε =
      nonseqOffsetRademacher F C μ x ε := by
  simp [seqOffsetRademacher_def, nonseqOffsetRademacher_def]

/-- Along constant-level trees, `expectedSeqOffsetRademacher` reduces to
`expectedNonseqOffsetRademacher`. -/
@[simp, grind =]
lemma expectedSeqOffsetRademacher_tupleMistakeTree {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) :
    expectedSeqOffsetRademacher F C (tupleMistakeTree μ) (tupleMistakeTree x) =
      expectedNonseqOffsetRademacher F C μ x := by
  simp [expectedSeqOffsetRademacher_def, expectedNonseqOffsetRademacher_def]

private lemma offset_term_le_sq_div_four (C d : ℝ) (b : Bool) :
    C * rademacherPM b * d - d ^ 2 ≤ C ^ 2 / 4 := by
  have hsq : 0 ≤ (d - C * rademacherPM b / 2) ^ 2 := sq_nonneg _
  have hpm : rademacherPM b ^ 2 = 1 := rademacherPM_sq b
  nlinarith

private lemma offset_sum_le_mul_sq_div_four {X : Type*} (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) (ε : Fin n → Bool) (f : X → ℝ) :
    ∑ t : Fin n, (C * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2) ≤
      (n : ℝ) * (C ^ 2 / 4) := by
  calc
    ∑ t : Fin n, (C * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2)
      ≤ ∑ _t : Fin n, C ^ 2 / 4 :=
        Finset.sum_le_sum fun t _ ↦ offset_term_le_sq_div_four C (f (x t) - μ t) (ε t)
    _ = (n : ℝ) * (C ^ 2 / 4) := by simp

/-- The set of offset sums defining `nonseqOffsetRademacher F C μ x ε` is bounded above by
`n * (C^2 / 4)`. -/
lemma bddAbove_nonseqOffsetRademacher {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) (ε : Fin n → Bool) :
    BddAbove { r : ℝ | ∃ f ∈ F, r =
      ∑ t : Fin n, (C * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2) } := by
  refine ⟨(n : ℝ) * (C ^ 2 / 4), ?_⟩
  rintro r ⟨f, _, rfl⟩
  exact offset_sum_le_mul_sq_div_four C μ x ε f

/-- The set of offset sums defining `seqOffsetRademacher F C μ x ε` is bounded above by
`n * (C^2 / 4)`. -/
lemma bddAbove_seqOffsetRademacher {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : MistakeTree ℝ n) (x : MistakeTree X n) (ε : Fin n → Bool) :
    BddAbove { r : ℝ | ∃ f ∈ F, r = ∑ t : Fin n,
      (C * rademacherPM (ε t) * (f (x.queryAt ε t) - μ.queryAt ε t) -
        (f (x.queryAt ε t) - μ.queryAt ε t) ^ 2) } :=
  bddAbove_nonseqOffsetRademacher F C (μ.queryAt ε) (x.queryAt ε) ε

/-- Every function `f ∈ F` lower-bounds `nonseqOffsetRademacher F C μ x ε`. -/
lemma le_nonseqOffsetRademacher {X : Type*} {F : Set (X → ℝ)} (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) (ε : Fin n → Bool) {f : X → ℝ} (hf : f ∈ F) :
    ∑ t : Fin n, (C * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2) ≤
      nonseqOffsetRademacher F C μ x ε :=
  le_csSup (bddAbove_nonseqOffsetRademacher F C μ x ε) ⟨f, hf, rfl⟩

/-- Every function `f ∈ F` lower-bounds `seqOffsetRademacher F C μ x ε`. -/
lemma le_seqOffsetRademacher {X : Type*} {F : Set (X → ℝ)} (C : ℝ) {n : ℕ}
    (μ : MistakeTree ℝ n) (x : MistakeTree X n) (ε : Fin n → Bool) {f : X → ℝ} (hf : f ∈ F) :
    ∑ t : Fin n, (C * rademacherPM (ε t) * (f (x.queryAt ε t) - μ.queryAt ε t) -
      (f (x.queryAt ε t) - μ.queryAt ε t) ^ 2) ≤ seqOffsetRademacher F C μ x ε :=
  le_csSup (bddAbove_seqOffsetRademacher F C μ x ε) ⟨f, hf, rfl⟩

/-- Pointwise quadratic upper bound `nonseqOffsetRademacher F C μ x ε ≤ n * (C^2 / 4)`. -/
lemma nonseqOffsetRademacher_le_mul_sq_div_four {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : Fin n → ℝ) (x : Fin n → X) (ε : Fin n → Bool) :
    nonseqOffsetRademacher F C μ x ε ≤ (n : ℝ) * (C ^ 2 / 4) := by
  rw [nonseqOffsetRademacher_def]
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · have hemp : { r : ℝ | ∃ f ∈ (∅ : Set (X → ℝ)), r =
        ∑ t : Fin n, (C * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2) } = ∅ := by
      ext r; simp
    rw [hemp, Real.sSup_empty]
    positivity
  · refine csSup_le ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro r ⟨f, _, rfl⟩
    exact offset_sum_le_mul_sq_div_four C μ x ε f

/-- Quadratic upper bound `expectedNonseqOffsetRademacher F C μ x ≤ n * (C^2 / 4)`. -/
lemma expectedNonseqOffsetRademacher_le_mul_sq_div_four {X : Type*} (F : Set (X → ℝ)) (C : ℝ)
    {n : ℕ} (μ : Fin n → ℝ) (x : Fin n → X) :
    expectedNonseqOffsetRademacher F C μ x ≤ (n : ℝ) * (C ^ 2 / 4) := by
  rw [expectedNonseqOffsetRademacher_def, div_le_iff₀ (by positivity)]
  calc
    ∑ ε : Fin n → Bool, nonseqOffsetRademacher F C μ x ε
      ≤ ∑ _ε : Fin n → Bool, (n : ℝ) * (C ^ 2 / 4) :=
        Finset.sum_le_sum fun ε _ ↦ nonseqOffsetRademacher_le_mul_sq_div_four F C μ x ε
    _ = (n : ℝ) * (C ^ 2 / 4) * (2 : ℝ) ^ n := by
        simp [Finset.sum_const, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Pointwise quadratic upper bound `seqOffsetRademacher F C μ x ε ≤ n * (C^2 / 4)`. -/
lemma seqOffsetRademacher_le_mul_sq_div_four {X : Type*} (F : Set (X → ℝ)) (C : ℝ) {n : ℕ}
    (μ : MistakeTree ℝ n) (x : MistakeTree X n) (ε : Fin n → Bool) :
    seqOffsetRademacher F C μ x ε ≤ (n : ℝ) * (C ^ 2 / 4) :=
  nonseqOffsetRademacher_le_mul_sq_div_four F C (μ.queryAt ε) (x.queryAt ε) ε

/-- Quadratic upper bound `expectedSeqOffsetRademacher F C μ x ≤ n * (C^2 / 4)`. -/
lemma expectedSeqOffsetRademacher_le_mul_sq_div_four {X : Type*} (F : Set (X → ℝ)) (C : ℝ)
    {n : ℕ} (μ : MistakeTree ℝ n) (x : MistakeTree X n) :
    expectedSeqOffsetRademacher F C μ x ≤ (n : ℝ) * (C ^ 2 / 4) := by
  rw [expectedSeqOffsetRademacher_def, div_le_iff₀ (by positivity)]
  calc
    ∑ ε : Fin n → Bool, seqOffsetRademacher F C μ x ε
      ≤ ∑ _ε : Fin n → Bool, (n : ℝ) * (C ^ 2 / 4) :=
        Finset.sum_le_sum fun ε _ ↦ seqOffsetRademacher_le_mul_sq_div_four F C μ x ε
    _ = (n : ℝ) * (C ^ 2 / 4) * (2 : ℝ) ^ n := by
        simp [Finset.sum_const, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Characterization of `nonseqOffsetRademacher F C μ x ε ≤ a` for nonempty `F`. -/
lemma nonseqOffsetRademacher_le_iff {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty) (C : ℝ)
    {n : ℕ} (μ : Fin n → ℝ) (x : Fin n → X) (ε : Fin n → Bool) (a : ℝ) :
    nonseqOffsetRademacher F C μ x ε ≤ a ↔
      ∀ f ∈ F, ∑ t : Fin n,
        (C * rademacherPM (ε t) * (f (x t) - μ t) - (f (x t) - μ t) ^ 2) ≤ a := by
  rw [nonseqOffsetRademacher_def]
  obtain ⟨f₀, hf₀⟩ := hF
  refine ⟨fun h f hf ↦ (le_nonseqOffsetRademacher C μ x ε hf).trans h,
    fun h ↦ csSup_le ⟨_, f₀, hf₀, rfl⟩ ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact h f hf

/-- Characterization of `seqOffsetRademacher F C μ x ε ≤ a` for nonempty `F`. -/
lemma seqOffsetRademacher_le_iff {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty) (C : ℝ)
    {n : ℕ} (μ : MistakeTree ℝ n) (x : MistakeTree X n) (ε : Fin n → Bool) (a : ℝ) :
    seqOffsetRademacher F C μ x ε ≤ a ↔
      ∀ f ∈ F, ∑ t : Fin n,
        (C * rademacherPM (ε t) * (f (x.queryAt ε t) - μ.queryAt ε t) -
          (f (x.queryAt ε t) - μ.queryAt ε t) ^ 2) ≤ a := by
  rw [seqOffsetRademacher_def]
  obtain ⟨f₀, hf₀⟩ := hF
  refine ⟨fun h f hf ↦ (le_seqOffsetRademacher C μ x ε hf).trans h,
    fun h ↦ csSup_le ⟨_, f₀, hf₀, rfl⟩ ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact h f hf

/-- At horizon `0`, `nonseqOffsetRademacher` equals `0` for nonempty `F`. -/
@[simp, grind =]
lemma nonseqOffsetRademacher_zero {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty) (C : ℝ)
    (μ : Fin 0 → ℝ) (x : Fin 0 → X) (ε : Fin 0 → Bool) :
    nonseqOffsetRademacher F C μ x ε = 0 :=
  le_antisymm ((nonseqOffsetRademacher_le_iff hF C μ x ε 0).mpr fun _ _ ↦ by simp)
    (by obtain ⟨f₀, hf₀⟩ := hF; simpa using le_nonseqOffsetRademacher C μ x ε hf₀)

/-- At horizon `0`, `expectedNonseqOffsetRademacher` equals `0` for nonempty `F`. -/
@[simp, grind =]
lemma expectedNonseqOffsetRademacher_zero {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty)
    (C : ℝ) (μ : Fin 0 → ℝ) (x : Fin 0 → X) :
    expectedNonseqOffsetRademacher F C μ x = 0 := by
  simp [expectedNonseqOffsetRademacher_def, nonseqOffsetRademacher_zero hF]

/-- At depth `0`, `seqOffsetRademacher` equals `0` for nonempty `F`. -/
@[simp, grind =]
lemma seqOffsetRademacher_leaf {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty) (C : ℝ)
    (μ : MistakeTree ℝ 0) (x : MistakeTree X 0) (ε : Fin 0 → Bool) :
    seqOffsetRademacher F C μ x ε = 0 :=
  le_antisymm ((seqOffsetRademacher_le_iff hF C μ x ε 0).mpr fun _ _ ↦ by simp)
    (by obtain ⟨f₀, hf₀⟩ := hF; simpa using le_seqOffsetRademacher C μ x ε hf₀)

/-- At depth `0`, `expectedSeqOffsetRademacher` equals `0` for nonempty `F`. -/
@[simp, grind =]
lemma expectedSeqOffsetRademacher_leaf {X : Type*} {F : Set (X → ℝ)} (hF : F.Nonempty)
    (C : ℝ) (μ : MistakeTree ℝ 0) (x : MistakeTree X 0) :
    expectedSeqOffsetRademacher F C μ x = 0 := by
  simp [expectedSeqOffsetRademacher_def, seqOffsetRademacher_leaf hF]

/-- Monotonicity of `nonseqOffsetRademacher` in `F` for nonempty `F₁ ⊆ F₂`. -/
lemma nonseqOffsetRademacher_mono {X : Type*} {F₁ F₂ : Set (X → ℝ)} (hF₁ : F₁.Nonempty)
    (hsub : F₁ ⊆ F₂) (C : ℝ) {n : ℕ} (μ : Fin n → ℝ) (x : Fin n → X) (ε : Fin n → Bool) :
    nonseqOffsetRademacher F₁ C μ x ε ≤ nonseqOffsetRademacher F₂ C μ x ε :=
  (nonseqOffsetRademacher_le_iff hF₁ C μ x ε _).mpr
    fun _ hf ↦ le_nonseqOffsetRademacher C μ x ε (hsub hf)

/-- Monotonicity of `expectedNonseqOffsetRademacher` in `F` for nonempty `F₁ ⊆ F₂`. -/
lemma expectedNonseqOffsetRademacher_mono {X : Type*} {F₁ F₂ : Set (X → ℝ)}
    (hF₁ : F₁.Nonempty) (hsub : F₁ ⊆ F₂) (C : ℝ) {n : ℕ} (μ : Fin n → ℝ) (x : Fin n → X) :
    expectedNonseqOffsetRademacher F₁ C μ x ≤ expectedNonseqOffsetRademacher F₂ C μ x :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun ε _ ↦ nonseqOffsetRademacher_mono hF₁ hsub C μ x ε) (by positivity)

/-- Monotonicity of `seqOffsetRademacher` in `F` for nonempty `F₁ ⊆ F₂`. -/
lemma seqOffsetRademacher_mono {X : Type*} {F₁ F₂ : Set (X → ℝ)} (hF₁ : F₁.Nonempty)
    (hsub : F₁ ⊆ F₂) (C : ℝ) {n : ℕ} (μ : MistakeTree ℝ n) (x : MistakeTree X n)
    (ε : Fin n → Bool) :
    seqOffsetRademacher F₁ C μ x ε ≤ seqOffsetRademacher F₂ C μ x ε :=
  (seqOffsetRademacher_le_iff hF₁ C μ x ε _).mpr
    fun _ hf ↦ le_seqOffsetRademacher C μ x ε (hsub hf)

/-- Monotonicity of `expectedSeqOffsetRademacher` in `F` for nonempty `F₁ ⊆ F₂`. -/
lemma expectedSeqOffsetRademacher_mono {X : Type*} {F₁ F₂ : Set (X → ℝ)}
    (hF₁ : F₁.Nonempty) (hsub : F₁ ⊆ F₂) (C : ℝ) {n : ℕ} (μ : MistakeTree ℝ n)
    (x : MistakeTree X n) :
    expectedSeqOffsetRademacher F₁ C μ x ≤ expectedSeqOffsetRademacher F₂ C μ x :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun ε _ ↦ seqOffsetRademacher_mono hF₁ hsub C μ x ε) (by positivity)

end OffsetRademacher

/-! ### 2. Khintchine Block-Average Inequality and Boolean Sign-Cube Conditional Splits -/

section KhintchineBlocks

/-- **Khintchine block-average `L^1`--`L^2` inequality on Boolean sign cubes**: for every `k : ℕ`,
the uniform average of `|∑ i : Fin k, rademacherPM (ε i)|` over `ε : Fin k → Bool` is at least
`(1 / √2) * √k`. -/
theorem one_div_sqrt_two_mul_le_avg_abs_rademacherSum (k : ℕ) :
    (1 / Real.sqrt 2) * Real.sqrt (k : ℝ) ≤
      (∑ ε : Fin k → Bool, |∑ i : Fin k, rademacherPM (ε i)|) / (2 : ℝ) ^ k := by
  let a : Fin k → ℝ := fun _ ↦ 1
  have hkh :=
    PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one a
  have hsq : ‖WithLp.toLp 2 a‖ ^ 2 = (k : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin k ↦ ℝ) (WithLp.toLp 2 a)]
    simp [a]
  have hnorm : ‖WithLp.toLp 2 a‖ = Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hcardU : Fintype.card ℤˣ = 2 := by
    rw [Fintype.card, TauCeti.univ_units_int]
    decide
  have hcard : (Fintype.card (Fin k → ℤˣ) : ℝ) = (2 : ℝ) ^ k := by
    simp [hcardU]
  let e : (Fin k → Bool) ≃ (Fin k → ℤˣ) := Equiv.piCongrRight fun _ ↦ boolUnitsIntEquiv
  have hsum : (∑ ω : Fin k → ℤˣ, |∑ i : Fin k, ((ω i : ℤ) : ℝ)|) =
      ∑ ε : Fin k → Bool, |∑ i : Fin k, rademacherPM (ε i)| := by
    symm
    refine Fintype.sum_equiv e (fun ε ↦ |∑ i : Fin k, rademacherPM (ε i)|)
      (fun ω ↦ |∑ i : Fin k, ((ω i : ℤ) : ℝ)|) fun ε ↦ ?_
    simp [e, coe_boolUnitsIntEquiv]
  have hmom : TauCeti.rademacherMomentKhintchine 1 a =
      (∑ ε : Fin k → Bool, |∑ i : Fin k, rademacherPM (ε i)|) / (2 : ℝ) ^ k := by
    rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    simp_rw [Real.rpow_one, Real.norm_eq_abs, Units.smul_def, zsmul_eq_mul, a, mul_one]
    rw [Fintype.expect_eq_sum_div_card, hcard, hsum]
  rwa [hnorm, hmom] at hkh

/-- **Normalized Khintchine block-mean lower bound**: for every `k ≥ 1`, the uniform expectation of
`|(∑ i : Fin k, rademacherPM (ε i)) / k|` over `ε : Fin k → Bool` is at least `√(1 / (2 k))`. -/
theorem sqrt_one_div_two_mul_le_avg_abs_rademacherMean {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (1 / (2 * (k : ℝ))) ≤
      (∑ ε : Fin k → Bool, |(∑ i : Fin k, rademacherPM (ε i)) / (k : ℝ)|) / (2 : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkh := one_div_sqrt_two_mul_le_avg_abs_rademacherSum k
  have hlhs : Real.sqrt (1 / (2 * (k : ℝ))) =
      ((1 / Real.sqrt 2) * Real.sqrt (k : ℝ)) / (k : ℝ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul zero_le_two]
    set s := Real.sqrt (k : ℝ)
    have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hk_pos
    have hsq : (k : ℝ) = s * s := (Real.mul_self_sqrt hk_pos.le).symm
    rw [hsq, div_mul_eq_div_div, div_mul_eq_div_div, mul_div_cancel_right₀ _ hs_ne]
  have hrhs : (∑ ε : Fin k → Bool, |(∑ i : Fin k, rademacherPM (ε i)) / (k : ℝ)|) / (2 : ℝ) ^ k =
      ((∑ ε : Fin k → Bool, |∑ i : Fin k, rademacherPM (ε i)|) / (2 : ℝ) ^ k) / (k : ℝ) := by
    simp_rw [abs_div, abs_of_pos hk_pos, ← Finset.sum_div]
    ring
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_right hkh hk_pos.le

/-- Sharpness witness for `one_div_sqrt_two_mul_le_avg_abs_rademacherSum` at `k = 2`, attaining
equality `(1 / √2) * √2 = 1`. -/
lemma avg_abs_rademacherSum_fin_two :
    (∑ ε : Fin 2 → Bool, |∑ i : Fin 2, rademacherPM (ε i)|) / (2 : ℝ) ^ 2 =
      (1 / Real.sqrt 2) * Real.sqrt (2 : ℝ) := by
  have hrhs : (1 / Real.sqrt 2) * Real.sqrt (2 : ℝ) = 1 :=
    one_div_mul_cancel (Real.sqrt_ne_zero'.mpr two_pos)
  rw [hrhs]
  let e : Bool × (Fin 1 → Bool) ≃ (Fin 2 → Bool) := Fin.consEquiv fun _ ↦ Bool
  rw [← Fintype.sum_equiv e (fun p ↦ |∑ i : Fin 2, rademacherPM (e p i)|)
    (fun ε ↦ |∑ i : Fin 2, rademacherPM (ε i)|) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool]
  let e1 : Bool × (Fin 0 → Bool) ≃ (Fin 1 → Bool) := Fin.consEquiv fun _ ↦ Bool
  have h1 : ∀ b : Bool, (∑ q : Fin 1 → Bool, |∑ i : Fin 2, rademacherPM (e (b, q) i)|) =
      ∑ b' : Bool, |rademacherPM b + rademacherPM b'| := fun b ↦ by
    rw [← Fintype.sum_equiv e1 (fun p ↦ |∑ i : Fin 2, rademacherPM (e (b, e1 p) i)|)
      (fun q ↦ |∑ i : Fin 2, rademacherPM (e (b, q) i)|) (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Fintype.sum_unique]
    simp [e, e1, Fin.sum_univ_two]
  rw [h1 true, h1 false, Fintype.sum_bool, Fintype.sum_bool]
  norm_num

/-- Equivalence splitting `Fin n → Bool` into a prefix `Fin m → Bool` and suffix
`Fin (n - m) → Bool` for `m ≤ n`. -/
def finBoolTwoSplitEquiv {n m : ℕ} (hm : m ≤ n) :
    (Fin n → Bool) ≃ (Fin m → Bool) × (Fin (n - m) → Bool) where
  toFun ε := (fun i ↦ ε ⟨i.1, by omega⟩, fun j ↦ ε ⟨m + j.1, by omega⟩)
  invFun p t := if ht : t.1 < m then p.1 ⟨t.1, ht⟩ else p.2 ⟨t.1 - m, by omega⟩
  left_inv ε := by
    ext t
    have ht_lt : t.1 < n := t.2
    dsimp
    split_ifs with ht
    · rfl
    · exact congrArg ε (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext i
    · have hi : (⟨i.1, by omega⟩ : Fin n).1 < m := i.2
      simp [hi]
    · have hi : i.1 < n - m := i.2
      dsimp
      split_ifs <;> first | omega | (congr 1; apply Fin.ext; dsimp; omega)

/-- First projection of `finBoolTwoSplitEquiv`. -/
@[simp, grind =]
lemma finBoolTwoSplitEquiv_apply_fst {n m : ℕ} (hm : m ≤ n) (ε : Fin n → Bool) (i : Fin m) :
    (finBoolTwoSplitEquiv hm ε).1 i = ε ⟨i.1, by omega⟩ := by rfl

/-- Second projection of `finBoolTwoSplitEquiv`. -/
@[simp, grind =]
lemma finBoolTwoSplitEquiv_apply_snd {n m : ℕ} (hm : m ≤ n) (ε : Fin n → Bool)
    (j : Fin (n - m)) :
    (finBoolTwoSplitEquiv hm ε).2 j = ε ⟨m + j.1, by omega⟩ := by rfl

/-- Inverse of `finBoolTwoSplitEquiv` on prefix coordinates `t < m`. -/
@[simp, grind =]
lemma finBoolTwoSplitEquiv_symm_of_lt {n m : ℕ} (hm : m ≤ n)
    (ε₁ : Fin m → Bool) (ε₂ : Fin (n - m) → Bool) {t : Fin n} (ht : t.1 < m) :
    (finBoolTwoSplitEquiv hm).symm (ε₁, ε₂) t = ε₁ ⟨t.1, ht⟩ := by
  change (if h : t.1 < m then ε₁ ⟨t.1, h⟩ else ε₂ ⟨t.1 - m, by omega⟩) = _
  split_ifs
  rfl

/-- Inverse of `finBoolTwoSplitEquiv` on suffix coordinates `m ≤ t`. -/
@[simp, grind =]
lemma finBoolTwoSplitEquiv_symm_of_le {n m : ℕ} (hm : m ≤ n)
    (ε₁ : Fin m → Bool) (ε₂ : Fin (n - m) → Bool) {t : Fin n} (ht : m ≤ t.1) :
    (finBoolTwoSplitEquiv hm).symm (ε₁, ε₂) t = ε₂ ⟨t.1 - m, by omega⟩ := by
  change (if h : t.1 < m then ε₁ ⟨t.1, h⟩ else ε₂ ⟨t.1 - m, by omega⟩) = _
  split_ifs with h
  · omega
  · rfl

/-- Two-way prefix-suffix decomposition of the uniform expectation over `Fin n → Bool`. -/
theorem avg_finBool_eq_prefix_suffix {n m : ℕ} (hm : m ≤ n) (φ : (Fin n → Bool) → ℝ) :
    (∑ ε : Fin n → Bool, φ ε) / (2 : ℝ) ^ n =
      (∑ ε₁ : Fin m → Bool,
        (∑ ε₂ : Fin (n - m) → Bool, φ ((finBoolTwoSplitEquiv hm).symm (ε₁, ε₂))) /
          (2 : ℝ) ^ (n - m)) / (2 : ℝ) ^ m := by
  have hsum : (∑ ε : Fin n → Bool, φ ε) =
      ∑ ε₁ : Fin m → Bool, ∑ ε₂ : Fin (n - m) → Bool,
        φ ((finBoolTwoSplitEquiv hm).symm (ε₁, ε₂)) := by
    rw [Fintype.sum_equiv (finBoolTwoSplitEquiv hm) φ
      (fun p ↦ φ ((finBoolTwoSplitEquiv hm).symm p)) (fun ε ↦ by simp)]
    exact Fintype.sum_prod_type _
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  rw [hsum, hpow]
  simp_rw [← Finset.sum_div]
  rw [div_div, mul_comm ((2 : ℝ) ^ m) ((2 : ℝ) ^ (n - m))]

/-- Equivalence splitting `Fin n → Bool` into a prefix `Fin m → Bool`, a middle block
`Fin k → Bool`, and a suffix `Fin (n - m - k) → Bool` for `m + k ≤ n`. -/
def finBoolThreeSplitEquiv {n m k : ℕ} (hmk : m + k ≤ n) :
    (Fin n → Bool) ≃ (Fin m → Bool) × (Fin k → Bool) × (Fin (n - m - k) → Bool) where
  toFun ε :=
    (fun i ↦ ε ⟨i.1, by omega⟩,
     fun j ↦ ε ⟨m + j.1, by omega⟩,
     fun l ↦ ε ⟨m + k + l.1, by omega⟩)
  invFun p t :=
    if h1 : t.1 < m then p.1 ⟨t.1, h1⟩
    else if h2 : t.1 < m + k then p.2.1 ⟨t.1 - m, by omega⟩
    else p.2.2 ⟨t.1 - m - k, by omega⟩
  left_inv ε := by
    ext t
    have ht_lt : t.1 < n := t.2
    dsimp
    split_ifs with h1 h2
    · rfl
    · exact congrArg ε (Fin.ext (by dsimp; omega))
    · exact congrArg ε (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨p1, p2, p3⟩
    ext i
    · have hi : (⟨i.1, by omega⟩ : Fin n).1 < m := i.2
      simp [hi]
    · have hi : i.1 < k := i.2
      dsimp
      split_ifs <;> first | omega | (congr 1; apply Fin.ext; dsimp; omega)
    · have hi : i.1 < n - m - k := i.2
      dsimp
      split_ifs <;> first | omega | (congr 1; apply Fin.ext; dsimp; omega)

/-- First projection of `finBoolThreeSplitEquiv`. -/
@[simp, grind =]
lemma finBoolThreeSplitEquiv_apply_fst {n m k : ℕ} (hmk : m + k ≤ n) (ε : Fin n → Bool)
    (i : Fin m) :
    (finBoolThreeSplitEquiv hmk ε).1 i = ε ⟨i.1, by omega⟩ := by rfl

/-- Second projection of `finBoolThreeSplitEquiv`. -/
@[simp, grind =]
lemma finBoolThreeSplitEquiv_apply_snd_fst {n m k : ℕ} (hmk : m + k ≤ n) (ε : Fin n → Bool)
    (j : Fin k) :
    (finBoolThreeSplitEquiv hmk ε).2.1 j = ε ⟨m + j.1, by omega⟩ := by rfl

/-- Third projection of `finBoolThreeSplitEquiv`. -/
@[simp, grind =]
lemma finBoolThreeSplitEquiv_apply_snd_snd {n m k : ℕ} (hmk : m + k ≤ n) (ε : Fin n → Bool)
    (l : Fin (n - m - k)) :
    (finBoolThreeSplitEquiv hmk ε).2.2 l = ε ⟨m + k + l.1, by omega⟩ := by rfl

/-- Inverse of `finBoolThreeSplitEquiv` on prefix coordinates `t < m`. -/
@[simp, grind =]
lemma finBoolThreeSplitEquiv_symm_of_lt {n m k : ℕ} (hmk : m + k ≤ n)
    (ε₁ : Fin m → Bool) (ε₂ : Fin k → Bool) (ε₃ : Fin (n - m - k) → Bool)
    {t : Fin n} (ht : t.1 < m) :
    (finBoolThreeSplitEquiv hmk).symm (ε₁, ε₂, ε₃) t = ε₁ ⟨t.1, ht⟩ := by
  change (if h1 : t.1 < m then ε₁ ⟨t.1, h1⟩
    else if h2 : t.1 < m + k then ε₂ ⟨t.1 - m, by omega⟩
    else ε₃ ⟨t.1 - m - k, by omega⟩) = _
  split_ifs
  rfl

/-- Inverse of `finBoolThreeSplitEquiv` on middle-block coordinates `m ≤ t < m + k`. -/
@[simp, grind =]
lemma finBoolThreeSplitEquiv_symm_of_mid {n m k : ℕ} (hmk : m + k ≤ n)
    (ε₁ : Fin m → Bool) (ε₂ : Fin k → Bool) (ε₃ : Fin (n - m - k) → Bool)
    {t : Fin n} (h1 : m ≤ t.1) (h2 : t.1 < m + k) :
    (finBoolThreeSplitEquiv hmk).symm (ε₁, ε₂, ε₃) t = ε₂ ⟨t.1 - m, by omega⟩ := by
  change (if ha : t.1 < m then ε₁ ⟨t.1, ha⟩
    else if hb : t.1 < m + k then ε₂ ⟨t.1 - m, by omega⟩
    else ε₃ ⟨t.1 - m - k, by omega⟩) = _
  split_ifs <;> first | omega | rfl

/-- Inverse of `finBoolThreeSplitEquiv` on suffix coordinates `m + k ≤ t`. -/
@[simp, grind =]
lemma finBoolThreeSplitEquiv_symm_of_ge {n m k : ℕ} (hmk : m + k ≤ n)
    (ε₁ : Fin m → Bool) (ε₂ : Fin k → Bool) (ε₃ : Fin (n - m - k) → Bool)
    {t : Fin n} (ht : m + k ≤ t.1) :
    (finBoolThreeSplitEquiv hmk).symm (ε₁, ε₂, ε₃) t = ε₃ ⟨t.1 - m - k, by omega⟩ := by
  change (if ha : t.1 < m then ε₁ ⟨t.1, ha⟩
    else if hb : t.1 < m + k then ε₂ ⟨t.1 - m, by omega⟩
    else ε₃ ⟨t.1 - m - k, by omega⟩) = _
  split_ifs <;> first | omega | rfl

/-- Three-way prefix-block-suffix decomposition of the uniform expectation over
`Fin n → Bool`. -/
theorem avg_finBool_eq_three_split {n m k : ℕ} (hmk : m + k ≤ n)
    (φ : (Fin n → Bool) → ℝ) :
    (∑ ε : Fin n → Bool, φ ε) / (2 : ℝ) ^ n =
      (∑ ε₁ : Fin m → Bool,
        (∑ ε₂ : Fin k → Bool,
          (∑ ε₃ : Fin (n - m - k) → Bool,
            φ ((finBoolThreeSplitEquiv hmk).symm (ε₁, ε₂, ε₃))) /
              (2 : ℝ) ^ (n - m - k)) / (2 : ℝ) ^ k) / (2 : ℝ) ^ m := by
  have hsum : (∑ ε : Fin n → Bool, φ ε) =
      ∑ ε₁ : Fin m → Bool, ∑ ε₂ : Fin k → Bool, ∑ ε₃ : Fin (n - m - k) → Bool,
        φ ((finBoolThreeSplitEquiv hmk).symm (ε₁, ε₂, ε₃)) := by
    rw [Fintype.sum_equiv (finBoolThreeSplitEquiv hmk) φ
      (fun p ↦ φ ((finBoolThreeSplitEquiv hmk).symm p)) (fun ε ↦ by simp)]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ε₁ _ ↦ Fintype.sum_prod_type _
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ k * (2 : ℝ) ^ (n - m - k) := by
    rw [← pow_add, ← pow_add, show m + k + (n - m - k) = n by omega]
  rw [hsum, hpow]
  simp_rw [← Finset.sum_div]
  ring

/-- Conditional expectation identity for a function depending on a prefix of length `m` and a
contiguous block of length `k` (`m + k ≤ n`) in `Fin n → Bool`. -/
theorem avg_finBool_cond_block {n m k : ℕ} (hmk : m + k ≤ n)
    (ψ : (Fin m → Bool) → (Fin k → Bool) → ℝ) :
    (∑ ε : Fin n → Bool,
      ψ (fun i : Fin m ↦ ε ⟨i.1, by omega⟩) (fun j : Fin k ↦ ε ⟨m + j.1, by omega⟩)) /
        (2 : ℝ) ^ n =
      (∑ ε₁ : Fin m → Bool, (∑ δ : Fin k → Bool, ψ ε₁ δ) / (2 : ℝ) ^ k) / (2 : ℝ) ^ m := by
  rw [avg_finBool_eq_three_split hmk]
  refine congrArg (· / (2 : ℝ) ^ m) (Finset.sum_congr rfl fun ε₁ _ ↦ ?_)
  refine congrArg (· / (2 : ℝ) ^ k) (Finset.sum_congr rfl fun δ _ ↦ ?_)
  have hconst : ∀ ε₃ : Fin (n - m - k) → Bool,
      ψ (fun i : Fin m ↦ (finBoolThreeSplitEquiv hmk).symm (ε₁, δ, ε₃) ⟨i.1, by omega⟩)
        (fun j : Fin k ↦ (finBoolThreeSplitEquiv hmk).symm (ε₁, δ, ε₃) ⟨m + j.1, by omega⟩) =
      ψ ε₁ δ := by
    intro ε₃
    congr 1
    · ext i
      exact finBoolThreeSplitEquiv_symm_of_lt hmk ε₁ δ ε₃ i.2
    · ext j
      have hj : j.1 < k := j.2
      have hmid : (⟨m + j.1, by omega⟩ : Fin n).1 < m + k := Nat.add_lt_add_left hj m
      have hidx : (⟨m + j.1 - m, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      rw [finBoolThreeSplitEquiv_symm_of_mid hmk ε₁ δ ε₃ (Nat.le_add_right m j.1) hmid, hidx]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Marginal expectation identity for a function depending only on a contiguous block of length `k`
starting at index `m` (`m + k ≤ n`) in `Fin n → Bool`. -/
theorem avg_finBool_block_marginal {n m k : ℕ} (hmk : m + k ≤ n)
    (ψ : (Fin k → Bool) → ℝ) :
    (∑ ε : Fin n → Bool, ψ (fun j : Fin k ↦ ε ⟨m + j.1, by omega⟩)) / (2 : ℝ) ^ n =
      (∑ δ : Fin k → Bool, ψ δ) / (2 : ℝ) ^ k := by
  have hcond := avg_finBool_cond_block hmk (fun (_ : Fin m → Bool) (δ : Fin k → Bool) ↦ ψ δ)
  rw [hcond, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

end KhintchineBlocks

end Papers.arxiv_2509_20618
