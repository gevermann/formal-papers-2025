module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Baheri, Marzieh Amiri Shahbazi,
   "Multi-Scale Conformal Prediction: A Theoretical Framework with Coverage Guarantees",
   arXiv:2502.05565, https://arxiv.org/abs/2502.05565. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multi-Scale Conformal Prediction: Core Definitions and Efficiency Improvement

This module formalizes the foundational definitions of single-scale and multi-scale conformal
prediction from Sections 2 and 3 of Baheri and Shahbazi (`arXiv:2502.05565`), together with the
efficiency improvement theorem via set intersection (Theorem 2).

## Main declarations

- `Papers.«arxiv-2502.05565».conformalPValue`: Single-scale conformal $p$-value
  $$p(y) = \frac{1}{n + 1}\left(\sum_{i=1}^n \mathbf{1}\{A(X_i, Y_i) \ge A(x, y)\} + 1\right).$$
- `Papers.«arxiv-2502.05565».conformalPredSet`: Single-scale conformal prediction set
  $C_n(x) = \{y \in \mathcal{Y} : p(y) > \alpha\}$.
- `Papers.«arxiv-2502.05565».multiScalePValue`: Scale-$k$ conformal $p$-value $p^{(k)}(y)$.
- `Papers.«arxiv-2502.05565».scalePredSet`: Scale-$k$ conformal prediction set
  $C_n^{(k)}(x) = \{y \in \mathcal{Y} : p^{(k)}(y) > \alpha_k\}$.
- `Papers.«arxiv-2502.05565».multiScalePredSet`: Multi-scale conformal prediction set
  $C_n(x) = \bigcap_{k \in \iota} C_n^{(k)}(x)$.
- `Papers.«arxiv-2502.05565».IsValidMiscoverageSplit`: Predicate requiring $\alpha_k > 0$ for all
  $k$ and $\sum_{k \in \iota} \alpha_k = \alpha$ with $0 < \alpha < 1$.
- `Papers.«arxiv-2502.05565».multiScalePredSet_subset_scalePredSet`,
  `Papers.«arxiv-2502.05565».ncard_multiScalePredSet_le`,
  `Papers.«arxiv-2502.05565».finsetCard_multiScalePredSet_le`,
  `Papers.«arxiv-2502.05565».measure_multiScalePredSet_le`: Subset inclusion and set-size bounds
  (discrete cardinality and measure) establishing Theorem 2 of `arXiv:2502.05565`.
- `Papers.«arxiv-2502.05565».exists_strict_efficiency_improvement`: Concrete two-scale witness
  where the multi-scale prediction set has strictly smaller cardinality than every scale-specific
  prediction set.

## Source correspondence

From `main.tex` (`arXiv:2502.05565`):
- Section 2 (lines 145–155): `conformalPValue`, `conformalPredSet`.
- Section 3 (lines 171–187): `multiScalePValue`, `scalePredSet`, `multiScalePredSet`,
  `IsValidMiscoverageSplit`.
- Section 4, Theorem 2 (lines 334–361): `multiScalePredSet_subset_scalePredSet`,
  `ncard_multiScalePredSet_le`, `finsetCard_multiScalePredSet_le`,
  `measure_multiScalePredSet_le`, `exists_strict_efficiency_improvement`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2502_05565

section SingleScale

variable {𝒳 𝒴 : Type*}

/-- Single-scale conformal $p$-value comparing a candidate label `y : 𝒴` at test feature `x : 𝒳`
against `n` calibration pairs `(X i, Y i)` under conformity score `A : 𝒳 → 𝒴 → ℝ`:
$$p(y) = \frac{1}{n + 1}\left(\sum_{i=1}^n \mathbf{1}\{A(X_i, Y_i) \ge A(x, y)\} + 1\right).$$ -/
noncomputable def conformalPValue {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (x : 𝒳) (y : 𝒴) : ℝ :=
  ((∑ i : Fin n, @ite _ (A x y ≤ A (X i) (Y i)) (Classical.propDecidable _) (1 : ℝ) 0) + 1) /
    (n + 1 : ℝ)

/-- Definitional unfolding of `conformalPValue`. -/
theorem conformalPValue_def {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (x : 𝒳) (y : 𝒴) :
    conformalPValue A X Y x y =
      ((∑ i : Fin n, @ite _ (A x y ≤ A (X i) (Y i)) (Classical.propDecidable _) (1 : ℝ) 0) + 1) /
        (n + 1 : ℝ) :=
  rfl

/-- Cardinality form of `conformalPValue` in terms of `Finset.filter`. -/
theorem conformalPValue_eq_card_div {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (x : 𝒳) (y : 𝒴) :
    conformalPValue A X Y x y =
      (((@Finset.filter _ (fun i : Fin n ↦ A x y ≤ A (X i) (Y i))
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) + 1) / (n + 1 : ℝ) := by
  classical
  simp only [conformalPValue_def, Finset.sum_boole]

/-- Every conformal $p$-value is at least `(n + 1)⁻¹` and hence strictly positive. -/
theorem inv_nat_succ_le_conformalPValue {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (x : 𝒳) (y : 𝒴) :
    ((n + 1 : ℝ))⁻¹ ≤ conformalPValue A X Y x y := by
  rw [conformalPValue_eq_card_div, inv_eq_one_div]
  gcongr
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- Every conformal $p$-value is strictly positive. -/
theorem conformalPValue_pos {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (x : 𝒳) (y : 𝒴) :
    0 < conformalPValue A X Y x y :=
  lt_of_lt_of_le (by positivity) (inv_nat_succ_le_conformalPValue A X Y x y)

/-- Every conformal $p$-value is at most `1`. -/
theorem conformalPValue_le_one {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (x : 𝒳) (y : 𝒴) :
    conformalPValue A X Y x y ≤ 1 := by
  rw [conformalPValue_eq_card_div, div_le_one (by positivity)]
  have hcard : ((Finset.univ.filter fun i : Fin n ↦ A x y ≤ A (X i) (Y i)).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  linarith

/-- Lower conformity scores yield weakly larger conformal $p$-values. -/
theorem conformalPValue_anti_score {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (x : 𝒳) {y₁ y₂ : 𝒴}
    (h : A x y₁ ≤ A x y₂) :
    conformalPValue A X Y x y₂ ≤ conformalPValue A X Y x y₁ := by
  classical
  simp only [conformalPValue_def]
  gcongr with i _
  split_ifs with h₂ h₁
  · exact le_rfl
  · exact absurd (h.trans h₂) h₁
  · exact zero_le_one
  · exact le_rfl

/-- Measurability of `conformalPValue` as a function of the calibration and test sample
`Z : Fin (n + 1) → 𝒳 × 𝒴` when `(x, y) ↦ A x y` is Borel measurable. -/
theorem measurable_conformalPValue {n : ℕ} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {A : 𝒳 → 𝒴 → ℝ} (hA : Measurable (Function.uncurry A)) (y : 𝒴) :
    Measurable fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      conformalPValue A (fun i : Fin n ↦ (Z i.castSucc).1) (fun i : Fin n ↦ (Z i.castSucc).2)
        (Z (Fin.last n)).1 y := by
  classical
  simp only [conformalPValue_def]
  refine Measurable.div_const (Measurable.add_const ?_ 1) _
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have htest : Measurable fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ A (Z (Fin.last n)).1 y :=
    hA.comp ((measurable_fst.comp (measurable_pi_apply (Fin.last n))).prodMk measurable_const)
  have hcal : Measurable fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ A (Z i.castSucc).1 (Z i.castSucc).2 :=
    hA.comp (measurable_pi_apply i.castSucc)
  exact Measurable.ite (measurableSet_le htest hcal) measurable_const measurable_const

/-- Measurability of the realized conformal $p$-value `conformalPValue A X Y (Z last).1 (Z last).2`
at the true test label `(Z last).2`. -/
theorem measurable_conformalPValue_realized {n : ℕ} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {A : 𝒳 → 𝒴 → ℝ} (hA : Measurable (Function.uncurry A)) :
    Measurable fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      conformalPValue A (fun i : Fin n ↦ (Z i.castSucc).1) (fun i : Fin n ↦ (Z i.castSucc).2)
        (Z (Fin.last n)).1 (Z (Fin.last n)).2 := by
  classical
  simp only [conformalPValue_def]
  refine Measurable.div_const (Measurable.add_const ?_ 1) _
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have htest : Measurable fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ A (Z (Fin.last n)).1 (Z (Fin.last n)).2 :=
    hA.comp (measurable_pi_apply (Fin.last n))
  have hcal : Measurable fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ A (Z i.castSucc).1 (Z i.castSucc).2 :=
    hA.comp (measurable_pi_apply i.castSucc)
  exact Measurable.ite (measurableSet_le htest hcal) measurable_const measurable_const

/-- Single-scale conformal prediction set at miscoverage level `α`:
$$C_n(x) = \{y \in \mathcal{Y} : p(y) > \alpha\}.$$ -/
def conformalPredSet {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (α : ℝ) (x : 𝒳) : Set 𝒴 :=
  {y : 𝒴 | α < conformalPValue A X Y x y}

/-- Membership characterization for `conformalPredSet`. -/
@[simp, grind =]
theorem mem_conformalPredSet_iff {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (α : ℝ) (x : 𝒳) (y : 𝒴) :
    y ∈ conformalPredSet A X Y α x ↔ α < conformalPValue A X Y x y :=
  Iff.rfl

/-- Increasing the miscoverage tolerance `α` shrinks the conformal prediction set. -/
theorem conformalPredSet_anti_alpha {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (x : 𝒳) :
    conformalPredSet A X Y α₂ x ⊆ conformalPredSet A X Y α₁ x :=
  fun _ hy ↦ lt_of_le_of_lt hα hy

/-- For `α ≤ 0`, every candidate label belongs to `conformalPredSet`. -/
theorem conformalPredSet_eq_univ_of_nonpos {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) {α : ℝ} (hα : α ≤ 0) (x : 𝒳) :
    conformalPredSet A X Y α x = Set.univ := by
  ext y
  simp only [mem_conformalPredSet_iff, mem_univ, iff_true]
  exact lt_of_le_of_lt hα (conformalPValue_pos A X Y x y)

/-- For `1 ≤ α`, `conformalPredSet` is empty. -/
theorem conformalPredSet_eq_empty_of_one_le {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) {α : ℝ} (hα : 1 ≤ α) (x : 𝒳) :
    conformalPredSet A X Y α x = ∅ := by
  ext y
  simp only [mem_conformalPredSet_iff, mem_empty_iff_false, iff_false, not_lt]
  exact (conformalPValue_le_one A X Y x y).trans hα

end SingleScale

section MultiScale

variable {ι 𝒳 𝒴 : Type*}

/-- Scale-specific conformal $p$-value $p^{(k)}(y)$ at scale `k : ι`. -/
noncomputable def multiScalePValue {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (k : ι) (x : 𝒳) (y : 𝒴) : ℝ :=
  conformalPValue (A k) X Y x y

/-- Definitional unfolding of `multiScalePValue`. -/
@[simp, grind =]
theorem multiScalePValue_def {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (k : ι) (x : 𝒳) (y : 𝒴) :
    multiScalePValue A X Y k x y = conformalPValue (A k) X Y x y :=
  rfl

/-- Scale-specific conformal prediction set
$C_n^{(k)}(x) = \{y \in \mathcal{Y} : p^{(k)}(y) > \alpha_k\}$. -/
def scalePredSet {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (α : ι → ℝ) (k : ι) (x : 𝒳) : Set 𝒴 :=
  conformalPredSet (A k) X Y (α k) x

/-- Membership characterization for `scalePredSet`. -/
@[simp, grind =]
theorem mem_scalePredSet_iff {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (α : ι → ℝ) (k : ι) (x : 𝒳) (y : 𝒴) :
    y ∈ scalePredSet A X Y α k x ↔ α k < multiScalePValue A X Y k x y :=
  Iff.rfl

/-- Multi-scale conformal prediction set obtained by intersecting all scale-specific prediction
sets: $C_n(x) = \bigcap_{k \in \iota} C_n^{(k)}(x)$. -/
def multiScalePredSet {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (α : ι → ℝ) (x : 𝒳) : Set 𝒴 :=
  ⋂ k : ι, scalePredSet A X Y α k x

/-- Definitional unfolding of `multiScalePredSet`. -/
theorem multiScalePredSet_def {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (α : ι → ℝ) (x : 𝒳) :
    multiScalePredSet A X Y α x = ⋂ k : ι, scalePredSet A X Y α k x :=
  rfl

/-- Membership characterization for `multiScalePredSet`. -/
@[simp, grind =]
theorem mem_multiScalePredSet_iff {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (α : ι → ℝ) (x : 𝒳) (y : 𝒴) :
    y ∈ multiScalePredSet A X Y α x ↔ ∀ k : ι, y ∈ scalePredSet A X Y α k x :=
  Set.mem_iInter

/-- A valid miscoverage allocation across scales `ι` for target miscoverage level `α_tot ∈ (0, 1)`:
each scale receives a strictly positive miscoverage budget `α k > 0` and the budgets sum to
`α_tot`. -/
def IsValidMiscoverageSplit [Fintype ι] (α : ι → ℝ) (α_tot : ℝ) : Prop :=
  0 < α_tot ∧ α_tot < 1 ∧ (∀ k : ι, 0 < α k) ∧ ∑ k : ι, α k = α_tot

/-- Unfolding lemma for `IsValidMiscoverageSplit`. -/
@[simp, grind =]
theorem isValidMiscoverageSplit_iff [Fintype ι] {α : ι → ℝ} {α_tot : ℝ} :
    IsValidMiscoverageSplit α α_tot ↔
      0 < α_tot ∧ α_tot < 1 ∧ (∀ k : ι, 0 < α k) ∧ ∑ k : ι, α k = α_tot :=
  Iff.rfl

/-- Every scale miscoverage level in a valid split is strictly less than `1`. -/
theorem IsValidMiscoverageSplit.lt_one [Fintype ι] {α : ι → ℝ} {α_tot : ℝ}
    (h : IsValidMiscoverageSplit α α_tot) (k : ι) :
    α k < 1 := by
  rcases h with ⟨_, htot_lt, hpos, hsum⟩
  have hle : α k ≤ ∑ j : ι, α j :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hpos j)) (Finset.mem_univ k)
  linarith

/-- Uniform miscoverage split `α_k = α_tot / |ι|` is valid whenever `ι` is nonempty and
`0 < α_tot < 1`. -/
theorem isValidMiscoverageSplit_uniform [Fintype ι] [Nonempty ι] {α_tot : ℝ}
    (hpos : 0 < α_tot) (hlt : α_tot < 1) :
    IsValidMiscoverageSplit (fun _ : ι ↦ α_tot / (Fintype.card ι : ℝ)) α_tot := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨hpos, hlt, fun _ ↦ div_pos hpos hcard, ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hcard)]

/-! ### Theorem 2: Efficiency Improvement via Intersection -/

/-- **Theorem 2(1) (`arXiv:2502.05565`)**: The multi-scale prediction set is a subset of every
scale-specific prediction set: $C_n(x) \subseteq C_n^{(k)}(x)$ for all $k \in \iota$. -/
theorem multiScalePredSet_subset_scalePredSet {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (α : ι → ℝ) (x : 𝒳) (k : ι) :
    multiScalePredSet A X Y α x ⊆ scalePredSet A X Y α k x :=
  Set.iInter_subset (fun j ↦ scalePredSet A X Y α j x) k

/-- **Theorem 2(2), discrete `Set.ncard` form (`arXiv:2502.05565`)**: When a scale-specific
prediction set is finite, the cardinality of the multi-scale prediction set is at most that of
the scale-specific prediction set. -/
theorem ncard_multiScalePredSet_le {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (α : ι → ℝ) (x : 𝒳) (k : ι)
    (hfin : (scalePredSet A X Y α k x).Finite) :
    (multiScalePredSet A X Y α x).ncard ≤ (scalePredSet A X Y α k x).ncard :=
  Set.ncard_le_ncard (multiScalePredSet_subset_scalePredSet A X Y α x k) hfin

/-- **Theorem 2(2), `Finset.card` form (`arXiv:2502.05565`)**: On a finite label space, the
multi-scale prediction set has cardinality at most every scale-specific prediction set. -/
theorem finsetCard_multiScalePredSet_le [Fintype 𝒴]
    {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (α : ι → ℝ) (x : 𝒳) (k : ι) :
    (@Finset.filter _ (· ∈ multiScalePredSet A X Y α x)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤
      (@Finset.filter _ (· ∈ scalePredSet A X Y α k x)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card := by
  refine Finset.card_le_card fun y hy ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact multiScalePredSet_subset_scalePredSet A X Y α x k hy

/-- **Theorem 2(2), continuous measure form (`arXiv:2502.05565`)**: For any measure `ν` on `𝒴`
(such as Lebesgue measure on `ℝ^d`), the volume of the multi-scale prediction set is at most the
volume of every scale-specific prediction set. -/
theorem measure_multiScalePredSet_le [MeasurableSpace 𝒴] (ν : Measure 𝒴)
    {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (α : ι → ℝ) (x : 𝒳) (k : ι) :
    ν (multiScalePredSet A X Y α x) ≤ ν (scalePredSet A X Y α k x) :=
  measure_mono (multiScalePredSet_subset_scalePredSet A X Y α x k)

private lemma card_filter_fin2 (P : Fin 2 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (if P 0 then 1 else 0) + (if P 1 then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [Finset.card_filter, huniv, Finset.sum_pair (by decide)]

/-- **Strict efficiency improvement witness**: There exist two scales on a three-label space
`Fin 3` with two calibration points (`n = 2`) and valid miscoverage split
`α₀ = α₁ = 3/8` (`α_tot = 3/4`) such that each scale-specific prediction set has cardinality `2`
(`{0, 1}` and `{1, 2}`), while their multi-scale intersection is the singleton `{1}` of
cardinality `1 < 2`. -/
theorem exists_strict_efficiency_improvement :
    ∃ (A : Fin 2 → Unit → Fin 3 → ℝ) (X : Fin 2 → Unit) (Y : Fin 2 → Fin 3)
      (α : Fin 2 → ℝ),
      IsValidMiscoverageSplit α (3 / 4) ∧
      (∀ k : Fin 2, (scalePredSet A X Y α k ()).ncard = 2) ∧
      (multiScalePredSet A X Y α ()).ncard = 1 := by
  let A : Fin 2 → Unit → Fin 3 → ℝ := fun k _ y ↦
    if k = 0 then (y.val : ℝ) else (2 - (y.val : ℝ))
  let X : Fin 2 → Unit := fun _ ↦ ()
  let Y : Fin 2 → Fin 3 := fun _ ↦ 1
  let α : Fin 2 → ℝ := fun _ ↦ 3 / 8
  have hp0 : ∀ y : Fin 3,
      y ∈ scalePredSet A X Y α (0 : Fin 2) () ↔ y = 0 ∨ y = 1 := by
    intro y
    change 3 / 8 < conformalPValue (A 0) X Y () y ↔ y = 0 ∨ y = 1
    rw [conformalPValue_eq_card_div, card_filter_fin2]
    fin_cases y <;> simp [A, X, Y] <;> norm_num
  have hp1 : ∀ y : Fin 3,
      y ∈ scalePredSet A X Y α (1 : Fin 2) () ↔ y = 1 ∨ y = 2 := by
    intro y
    change 3 / 8 < conformalPValue (A 1) X Y () y ↔ y = 1 ∨ y = 2
    rw [conformalPValue_eq_card_div, card_filter_fin2]
    fin_cases y <;> simp [A, X, Y] <;> norm_num
  refine ⟨A, X, Y, α, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, ?_⟩
    simp [α]
    norm_num
  · intro k
    fin_cases k
    · have hset : scalePredSet A X Y α (0 : Fin 2) () = {0, 1} := by
        ext y
        exact hp0 y
      change (scalePredSet A X Y α (0 : Fin 2) ()).ncard = 2
      rw [hset, Set.ncard_pair (by decide)]
    · have hset : scalePredSet A X Y α (1 : Fin 2) () = {1, 2} := by
        ext y
        exact hp1 y
      change (scalePredSet A X Y α (1 : Fin 2) ()).ncard = 2
      rw [hset, Set.ncard_pair (by decide)]
  · have hsing : multiScalePredSet A X Y α () = {1} := by
      ext y
      simp only [mem_multiScalePredSet_iff, mem_singleton_iff]
      constructor
      · intro hy
        have h0 := (hp0 y).mp (hy 0)
        have h1 := (hp1 y).mp (hy 1)
        rcases h0 with rfl | rfl <;> rcases h1 with h | h <;> simp at h ⊢
      · rintro rfl k
        fin_cases k
        · exact (hp0 1).mpr (Or.inr rfl)
        · exact (hp1 1).mpr (Or.inl rfl)
    rw [hsing, Set.ncard_singleton]

end MultiScale

end Papers.arxiv_2502_05565
