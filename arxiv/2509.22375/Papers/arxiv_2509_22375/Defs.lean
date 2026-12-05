module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Iñaki Esnaola, "Symmetry
   of concentration and scaling for self-bounding functions", arXiv:2509.22375,
   https://arxiv.org/abs/2509.22375. Original paper copyright (c) 2025 George Crowley,
   Iñaki Esnaola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.Entropy
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Definitions and Basic Properties of $(M, a, b)$ Self-Bounding Functions

This module formalizes the foundational definitions, structural boundedness and integrability
properties, rescaling behavior, monotonicity correction, and non-degenerate product-space
witnesses for $(a, b)$ and $(M, a, b)$ self-bounding functions on finite product spaces from
Crowley and Esnaola (`arXiv:2509.22375`).

## Main declarations

* `Papers.«arxiv-2509.22375».coordInf`, `coordInf_def`, `coordInf_update_self`, `coordInf_le`,
  `coordInf_eq_sInf`: the coordinate-slice infimum
  $f_i(x^{(i)}) = \inf_{y \in \mathcal{X}_i} f(x_1, \dots, x_{i-1}, y, x_{i+1}, \dots, x_n)$.
* `Papers.«arxiv-2509.22375».IsSelfBounding`, `isSelfBounding_iff`: $(a, b)$ self-bounding
  functions with unit coordinate increment upper bound.
* `Papers.«arxiv-2509.22375».IsScaledSelfBounding`, `isScaledSelfBounding_iff`,
  `isSelfBounding_iff_isScaledSelfBounding_one`: $(M, a, b)$ self-bounding functions with positive
  scale parameter $M > 0$.
* `Papers.«arxiv-2509.22375».IsScaledSelfBounding.sub_update_le`,
  `IsScaledSelfBounding.abs_sub_update_le`, `IsScaledSelfBounding.abs_sub_le_card_mul`,
  `IsScaledSelfBounding.exists_abs_le`, `IsScaledSelfBounding.integrable_of_measurable`,
  `IsScaledSelfBounding.integrable_exp_mul_of_measurable`,
  `IsScaledSelfBounding.div_const`: bounded differences, global oscillation, uniform
  boundedness, Bochner and exponential integrability under arbitrary probability measures, and
  unit-scale normalization $f / M$.
* `Papers.«arxiv-2509.22375».IsSelfBounding.isScaledSelfBounding_of_one_le`,
  `Papers.«arxiv-2509.22375».not_isScaledSelfBounding_of_isSelfBounding_lt_one`: monotonicity of
  $(M, a, b)$ self-boundingness for $M \ge 1$ and counterexample for $0 < M < 1$.
* `Papers.«arxiv-2509.22375».twoBoolSum`, `isScaledSelfBounding_twoBoolSum`,
  `isScaledSelfBounding_half_twoBoolSum`, `integral_twoBoolSum_bernoulli_pos`: non-degenerate
  product-space witnesses on `Fin 2 → Bool` under fair Bernoulli product measures.

## Source correspondence

* Section 2.1, coordinate infimum display: `Papers.«arxiv-2509.22375».coordInf`.
* Section 2.1, Definition 1 ($(a, b)$ self-bounding function):
  `Papers.«arxiv-2509.22375».IsSelfBounding`.
* Section 2.1, Definition 2 ($(M, a, b)$ self-bounding function):
  `Papers.«arxiv-2509.22375».IsScaledSelfBounding`.
* Section 2.1, Remark 1: `Papers.«arxiv-2509.22375».IsSelfBounding.isScaledSelfBounding_of_one_le`
  and `Papers.«arxiv-2509.22375».not_isScaledSelfBounding_of_isSelfBounding_lt_one`.
* Section 3, rescaling comparison $g(x) = f(x) / M$:
  `Papers.«arxiv-2509.22375».IsScaledSelfBounding.div_const`.
-/

public section

namespace Papers.arxiv_2509_22375

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Coordinate Slice Infimum -/

section CoordInf

/-- Coordinate-slice infimum $f_i(x^{(i)}) = \inf_{y \in \mathcal{X}_i} f(x[i \mapsto y])$
obtained by varying the $i$-th coordinate of $x$ while holding all other coordinates fixed. -/
@[expose] noncomputable def coordInf {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    (f : (∀ i, α i) → ℝ) (i : ι) (x : ∀ j, α j) : ℝ :=
  ⨅ y : α i, f (Function.update x i y)

/-- Definitional unfolding of `coordInf` as a conditional infimum over the $i$-th fiber. -/
theorem coordInf_def {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    (f : (∀ i, α i) → ℝ) (i : ι) (x : ∀ j, α j) :
    coordInf f i x = ⨅ y : α i, f (Function.update x i y) :=
  rfl

/-- Updating the $i$-th coordinate of $x$ does not change `coordInf f i x`. -/
@[simp, grind =]
theorem coordInf_update_self {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    (f : (∀ i, α i) → ℝ) (i : ι) (x : ∀ j, α j) (y : α i) :
    coordInf f i (Function.update x i y) = coordInf f i x := by
  simp only [coordInf_def, Function.update_idem]

/-- The coordinate-slice infimum `coordInf f i x` is bounded above by the value at any single-site
update `Function.update x i y`, provided the fiber values are bounded below. -/
theorem coordInf_le {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    {f : (∀ i, α i) → ℝ} {i : ι} {x : ∀ j, α j}
    (hbdd : BddBelow (Set.range fun y ↦ f (Function.update x i y))) (y : α i) :
    coordInf f i x ≤ f (Function.update x i y) :=
  ciInf_le hbdd y

/-- In particular, `coordInf f i x ≤ f x` whenever the $i$-th fiber of $f$ at $x$ is bounded
below. -/
theorem coordInf_le_self {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    {f : (∀ i, α i) → ℝ} {i : ι} {x : ∀ j, α j}
    (hbdd : BddBelow (Set.range fun y ↦ f (Function.update x i y))) :
    coordInf f i x ≤ f x := by
  simpa [Function.update_eq_self] using coordInf_le hbdd (x i)

/-- On a nonempty $i$-th fiber bounded below, `coordInf f i x` equals the set infimum of the
$i$-th coordinate slice. -/
theorem coordInf_eq_sInf {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    (f : (∀ i, α i) → ℝ) (i : ι) (x : ∀ j, α j) [Nonempty (α i)]
    (hbdd : BddBelow (Set.range fun y ↦ f (Function.update x i y))) :
    coordInf f i x = sInf (Set.range fun y ↦ f (Function.update x i y)) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact coordInf_le hbdd y
  · refine le_ciInf fun y ↦ ?_
    exact csInf_le hbdd ⟨y, rfl⟩

end CoordInf

/-! ### 2. $(a, b)$ and $(M, a, b)$ Self-Bounding Functions -/

section Definitions

/-- A real-valued function $f$ on a finite product space is $(a, b)$ self-bounding (with
$a, b \ge 0$) if every coordinate drop $f(x) - f_i(x^{(i)})$ lies in $[0, 1]$ and the sum of
coordinate drops satisfies $\sum_{i} (f(x) - f_i(x^{(i)})) \le a f(x) + b$. -/
def IsSelfBounding {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧
    (∀ x i, 0 ≤ f x - coordInf f i x ∧ f x - coordInf f i x ≤ 1) ∧
    ∀ x, ∑ i : ι, (f x - coordInf f i x) ≤ a * f x + b

/-- Characterization of `IsSelfBounding f a b` in terms of parameter nonnegativity, unit-bounded
coordinate drops, and the linear upper bound on their sum. -/
theorem isSelfBounding_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (a b : ℝ) :
    IsSelfBounding f a b ↔
      0 ≤ a ∧ 0 ≤ b ∧
        (∀ x i, 0 ≤ f x - coordInf f i x ∧ f x - coordInf f i x ≤ 1) ∧
        ∀ x, ∑ i : ι, (f x - coordInf f i x) ≤ a * f x + b :=
  Iff.rfl

/-- A real-valued function $f$ on a finite product space is $(M, a, b)$ self-bounding (with
$M > 0$ and $a, b \ge 0$) if every coordinate drop $f(x) - f_i(x^{(i)})$ lies in $[0, M]$ and the
sum of coordinate drops satisfies $\sum_{i} (f(x) - f_i(x^{(i)})) \le a f(x) + b$. -/
def IsScaledSelfBounding {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (M a b : ℝ) : Prop :=
  0 < M ∧ 0 ≤ a ∧ 0 ≤ b ∧
    (∀ x i, 0 ≤ f x - coordInf f i x ∧ f x - coordInf f i x ≤ M) ∧
    ∀ x, ∑ i : ι, (f x - coordInf f i x) ≤ a * f x + b

/-- Characterization of `IsScaledSelfBounding f M a b`. -/
theorem isScaledSelfBounding_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (M a b : ℝ) :
    IsScaledSelfBounding f M a b ↔
      0 < M ∧ 0 ≤ a ∧ 0 ≤ b ∧
        (∀ x i, 0 ≤ f x - coordInf f i x ∧ f x - coordInf f i x ≤ M) ∧
        ∀ x, ∑ i : ι, (f x - coordInf f i x) ≤ a * f x + b :=
  Iff.rfl

/-- $(a, b)$ self-boundingness is equivalent to $(1, a, b)$ self-boundingness. -/
theorem isSelfBounding_iff_isScaledSelfBounding_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} (f : (∀ i, α i) → ℝ) (a b : ℝ) :
    IsSelfBounding f a b ↔ IsScaledSelfBounding f 1 a b := by
  simp [IsSelfBounding, IsScaledSelfBounding]

/-- View an $(a, b)$ self-bounding function as $(1, a, b)$ self-bounding. -/
theorem IsSelfBounding.toScaled {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {a b : ℝ} (hf : IsSelfBounding f a b) :
    IsScaledSelfBounding f 1 a b :=
  (isSelfBounding_iff_isScaledSelfBounding_one f a b).mp hf

/-- View a $(1, a, b)$ self-bounding function as $(a, b)$ self-bounding. -/
theorem IsScaledSelfBounding.toIsSelfBounding {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} {f : (∀ i, α i) → ℝ} {a b : ℝ} (hf : IsScaledSelfBounding f 1 a b) :
    IsSelfBounding f a b :=
  (isSelfBounding_iff_isScaledSelfBounding_one f a b).mpr hf

end Definitions

/-! ### 3. Structural Bounds, Integrability, and Rescaling -/

section Properties

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  {f : (∀ i, α i) → ℝ} {M a b : ℝ}

/-- Parameter sign conditions $0 < M$, $0 \le a$, and $0 \le b$ for an $(M, a, b)$
self-bounding function. -/
theorem IsScaledSelfBounding.nonneg_params (hf : IsScaledSelfBounding f M a b) :
    0 < M ∧ 0 ≤ a ∧ 0 ≤ b :=
  ⟨hf.1, hf.2.1, hf.2.2.1⟩

/-- Every coordinate drop $f(x) - f_i(x^{(i)})$ of an $(M, a, b)$ self-bounding function is
nonnegative. -/
theorem IsScaledSelfBounding.sub_coordInf_nonneg (hf : IsScaledSelfBounding f M a b)
    (x : ∀ j, α j) (i : ι) :
    0 ≤ f x - coordInf f i x :=
  (hf.2.2.2.1 x i).1

/-- Every coordinate drop $f(x) - f_i(x^{(i)})$ of an $(M, a, b)$ self-bounding function is
bounded above by $M$. -/
theorem IsScaledSelfBounding.sub_coordInf_le (hf : IsScaledSelfBounding f M a b)
    (x : ∀ j, α j) (i : ι) :
    f x - coordInf f i x ≤ M :=
  (hf.2.2.2.1 x i).2

/-- The sum of coordinate drops of an $(M, a, b)$ self-bounding function satisfies
$\sum_{i} (f(x) - f_i(x^{(i)})) \le a f(x) + b$. -/
theorem IsScaledSelfBounding.sum_sub_coordInf_le (hf : IsScaledSelfBounding f M a b)
    (x : ∀ j, α j) :
    ∑ i : ι, (f x - coordInf f i x) ≤ a * f x + b :=
  hf.2.2.2.2 x

/-- Every single-coordinate fiber of an $(M, a, b)$ self-bounding function is bounded below by
`coordInf f i x`. -/
theorem IsScaledSelfBounding.bddBelow_range_update (hf : IsScaledSelfBounding f M a b)
    (x : ∀ j, α j) (i : ι) :
    BddBelow (Set.range fun y ↦ f (Function.update x i y)) := by
  refine ⟨coordInf f i x, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hnn := hf.sub_coordInf_nonneg (Function.update x i y) i
  rw [coordInf_update_self] at hnn
  linarith

/-- Varying a single coordinate of an $(M, a, b)$ self-bounding function decreases its value by at
most $M$. -/
theorem IsScaledSelfBounding.sub_update_le (hf : IsScaledSelfBounding f M a b)
    (x : ∀ j, α j) (i : ι) (y : α i) :
    f x - f (Function.update x i y) ≤ M := by
  have hle_inf : coordInf f i x ≤ f (Function.update x i y) :=
    coordInf_le (hf.bddBelow_range_update x i) y
  linarith [hf.sub_coordInf_le x i]

/-- Every $(M, a, b)$ self-bounding function satisfies the bounded-differences condition
$|f(x) - f(x[i \mapsto y])| \le M$ at every coordinate $i$. -/
theorem IsScaledSelfBounding.abs_sub_update_le (hf : IsScaledSelfBounding f M a b)
    (x : ∀ j, α j) (i : ι) (y : α i) :
    |f x - f (Function.update x i y)| ≤ M := by
  rw [abs_sub_le_iff]
  refine ⟨hf.sub_update_le x i y, ?_⟩
  have hback := hf.sub_update_le (Function.update x i y) i (x i)
  simpa [Function.update_idem, Function.update_eq_self] using hback

/-- Global oscillation bound: $|f(x) - f(x')| \le |\iota| \cdot M$ for all $x, x'$ in the product
space, obtained by telescoping single-coordinate updates over `Finset.univ`. -/
theorem IsScaledSelfBounding.abs_sub_le_card_mul (hf : IsScaledSelfBounding f M a b)
    (x x' : ∀ j, α j) :
    |f x - f x'| ≤ (Fintype.card ι : ℝ) * M := by
  let patch : Finset ι → (∀ j, α j) := fun s j ↦ if j ∈ s then x' j else x j
  have hpatch : ∀ s : Finset ι, |f (patch s) - f x| ≤ (s.card : ℝ) * M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hemp : patch ∅ = x := funext fun j ↦ by simp [patch]
      simp [hemp]
    | @insert i s hi ih =>
      have hupd : patch (insert i s) = Function.update (patch s) i (x' i) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [patch]
        · simp [patch, hji]
      rw [hupd, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc |f (Function.update (patch s) i (x' i)) - f x|
          ≤ |f (Function.update (patch s) i (x' i)) - f (patch s)| + |f (patch s) - f x| :=
            abs_sub_le _ _ _
        _ ≤ (s.card : ℝ) * M + M := by
            rw [add_comm ((s.card : ℝ) * M) M]
            have hstep := hf.abs_sub_update_le (patch s) i (x' i)
            rw [abs_sub_comm] at hstep
            exact add_le_add hstep ih
  have huniv : patch Finset.univ = x' := funext fun j ↦ by simp [patch]
  have hmain := hpatch Finset.univ
  rw [huniv, abs_sub_comm] at hmain
  exact hmain

/-- Every $(M, a, b)$ self-bounding function on a finite product space is uniformly bounded. -/
theorem IsScaledSelfBounding.exists_abs_le (hf : IsScaledSelfBounding f M a b) :
    ∃ C : ℝ, ∀ x : ∀ j, α j, |f x| ≤ C := by
  by_cases hne : Nonempty (∀ j, α j)
  · obtain ⟨x₀⟩ := hne
    refine ⟨|f x₀| + (Fintype.card ι : ℝ) * M, fun x ↦ ?_⟩
    have htri : |f x| ≤ |f x - f x₀| + |f x₀| := by
      simpa using abs_sub_le (f x) (f x₀) 0
    linarith [hf.abs_sub_le_card_mul x x₀]
  · exact ⟨0, fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- Any measurable $(M, a, b)$ self-bounding function is Bochner integrable under any probability
measure on the product space. -/
theorem IsScaledSelfBounding.integrable_of_measurable [∀ i, MeasurableSpace (α i)]
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (P : Measure (∀ i, α i)) [IsProbabilityMeasure P] :
    Integrable f P := by
  obtain ⟨C, hC⟩ := hf.exists_abs_le
  exact Integrable.of_bound hf_meas.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- For any measurable $(M, a, b)$ self-bounding function $f$ and any $\lambda \in \mathbb{R}$,
$\exp(\lambda f)$ is Bochner integrable under any probability measure on the product space. -/
theorem IsScaledSelfBounding.integrable_exp_mul_of_measurable [∀ i, MeasurableSpace (α i)]
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (P : Measure (∀ i, α i)) [IsProbabilityMeasure P] (lam : ℝ) :
    Integrable (fun x ↦ Real.exp (lam * f x)) P := by
  obtain ⟨C, hC⟩ := hf.exists_abs_le
  refine Integrable.of_bound ((hf_meas.const_mul lam).exp.aestronglyMeasurable)
    (Real.exp (|lam| * C)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ?_
  calc lam * f x ≤ |lam * f x| := le_abs_self _
    _ = |lam| * |f x| := abs_mul lam (f x)
    _ ≤ |lam| * C := mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam)

private lemma coordInf_div_const (hf : IsScaledSelfBounding f M a b)
    (i : ι) (x : ∀ j, α j) :
    coordInf (fun z ↦ f z / M) i x = coordInf f i x / M := by
  have hM : 0 < M := hf.1
  by_cases hne : Nonempty (α i)
  · refine le_antisymm ?_ ?_
    · have hle : coordInf (fun z ↦ f z / M) i x * M ≤ coordInf f i x := by
        refine le_ciInf fun y ↦ ?_
        have hbdd : BddBelow (Set.range fun y' ↦ f (Function.update x i y') / M) := by
          refine ⟨coordInf f i x / M, ?_⟩
          rintro _ ⟨y', rfl⟩
          exact div_le_div_of_nonneg_right
            (coordInf_le (hf.bddBelow_range_update x i) y') hM.le
        have h1 : coordInf (fun z ↦ f z / M) i x ≤ f (Function.update x i y) / M :=
          coordInf_le hbdd y
        exact (le_div_iff₀ hM).mp h1
      exact (le_div_iff₀ hM).mpr hle
    · refine le_ciInf fun y ↦ ?_
      exact div_le_div_of_nonneg_right (coordInf_le (hf.bddBelow_range_update x i) y) hM.le
  · have hemp : IsEmpty (α i) := not_nonempty_iff.mp hne
    simp [coordInf_def]

/-- Rescaling an $(M, a, b)$ self-bounding function by $1 / M$ yields a $(1, a, b / M)$
self-bounding function. -/
theorem IsScaledSelfBounding.div_const (hf : IsScaledSelfBounding f M a b) :
    IsScaledSelfBounding (fun x ↦ f x / M) 1 a (b / M) := by
  have hM : 0 < M := hf.1
  refine ⟨zero_lt_one, hf.2.1, div_nonneg hf.2.2.1 hM.le, fun x i ↦ ?_, fun x ↦ ?_⟩
  · rw [coordInf_div_const hf i x, ← sub_div]
    refine ⟨div_nonneg (hf.sub_coordInf_nonneg x i) hM.le, ?_⟩
    exact (div_le_one hM).mpr (hf.sub_coordInf_le x i)
  · simp_rw [coordInf_div_const hf, ← sub_div]
    rw [← Finset.sum_div, div_le_iff₀ hM]
    calc ∑ i : ι, (f x - coordInf f i x) ≤ a * f x + b := hf.sum_sub_coordInf_le x
      _ = (a * (f x / M) + b / M) * M := by field_simp [hM.ne']

/-- Rescaling an $(M, a, b)$ self-bounding function by $1 / M$ yields an $(a, b / M)$
self-bounding function. -/
theorem IsScaledSelfBounding.isSelfBounding_div_const (hf : IsScaledSelfBounding f M a b) :
    IsSelfBounding (fun x ↦ f x / M) a (b / M) :=
  hf.div_const.toIsSelfBounding

end Properties

/-! ### 4. Monotonicity in $M$ and Counterexample for $M < 1$ -/

section Monotonicity

/-- Every $(a, b)$ self-bounding function is $(M, a, b)$ self-bounding for all $M \ge 1$. -/
theorem IsSelfBounding.isScaledSelfBounding_of_one_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {a b M : ℝ} (hf : IsSelfBounding f a b) (hM : 1 ≤ M) :
    IsScaledSelfBounding f M a b := by
  refine ⟨zero_lt_one.trans_le hM, hf.1, hf.2.1, fun x i ↦ ?_, hf.2.2.2⟩
  exact ⟨(hf.2.2.1 x i).1, (hf.2.2.1 x i).2.trans hM⟩

/-- Single-bit indicator on `Fin 1 → Bool`, which is $(1, 0)$ self-bounding with unit jump. -/
def boolIndicator₀ (x : Fin 1 → Bool) : ℝ :=
  if x 0 then 1 else 0

private lemma coordInf_boolIndicator₀ (x : Fin 1 → Bool) :
    coordInf boolIndicator₀ 0 x = 0 := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow (Set.range fun y : Bool ↦ boolIndicator₀ (Function.update x 0 y)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only [boolIndicator₀]
      split_ifs <;> norm_num
    exact (coordInf_le hbdd false).trans_eq (by simp [boolIndicator₀])
  · refine le_ciInf fun y ↦ ?_
    dsimp only [boolIndicator₀]
    split_ifs <;> norm_num

/-- `boolIndicator₀` is $(1, 0)$ self-bounding. -/
theorem isSelfBounding_boolIndicator₀ : IsSelfBounding boolIndicator₀ 1 0 := by
  refine ⟨zero_le_one, le_rfl, fun x i ↦ ?_, fun x ↦ ?_⟩
  · fin_cases i
    simp only [Fin.zero_eta, coordInf_boolIndicator₀]
    dsimp only [boolIndicator₀]
    split_ifs <;> norm_num
  · simp [coordInf_boolIndicator₀]

/-- `boolIndicator₀` is $(3 / 2, 1, 0)$ self-bounding since $1 \le 3 / 2$. -/
theorem isScaledSelfBounding_boolIndicator₀_three_halves :
    IsScaledSelfBounding boolIndicator₀ (3 / 2) 1 0 :=
  isSelfBounding_boolIndicator₀.isScaledSelfBounding_of_one_le (by norm_num)

/-- `boolIndicator₀` is not $(1 / 2, 1, 0)$ self-bounding because at $x = (\mathrm{true})$ its
coordinate drop equals $1 > 1 / 2$. -/
theorem not_isScaledSelfBounding_boolIndicator₀_half :
    ¬ IsScaledSelfBounding boolIndicator₀ (1 / 2) 1 0 := by
  intro h
  have hle := h.sub_coordInf_le (fun _ ↦ true) 0
  rw [coordInf_boolIndicator₀] at hle
  norm_num [boolIndicator₀] at hle

/-- For $0 < M < 1$, $(a, b)$ self-boundingness does not imply $(M, a, b)$ self-boundingness. -/
theorem not_isScaledSelfBounding_of_isSelfBounding_lt_one :
    ¬ (∀ (f : (Fin 1 → Bool) → ℝ) (M a b : ℝ),
      0 < M → M < 1 → IsSelfBounding f a b → IsScaledSelfBounding f M a b) := by
  intro h
  exact not_isScaledSelfBounding_boolIndicator₀_half
    (h boolIndicator₀ (1 / 2) 1 0 (by norm_num) (by norm_num) isSelfBounding_boolIndicator₀)

end Monotonicity

/-! ### 5. Non-Degenerate Intended-Domain Witness on `Fin 2 → Bool` -/

section Witness

/-- Sum of two Boolean indicators on `Fin 2 → Bool`. -/
def twoBoolSum (x : Fin 2 → Bool) : ℝ :=
  (if x 0 then 1 else 0) + (if x 1 then 1 else 0)

private lemma coordInf_twoBoolSum_zero (x : Fin 2 → Bool) :
    coordInf twoBoolSum 0 x = if x 1 then 1 else 0 := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow (Set.range fun y : Bool ↦ twoBoolSum (Function.update x 0 y)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only [twoBoolSum]
      split_ifs <;> norm_num
    exact (coordInf_le hbdd false).trans_eq (by simp [twoBoolSum])
  · refine le_ciInf fun y ↦ ?_
    dsimp only [twoBoolSum]
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    cases y <;> cases x 1 <;> norm_num

private lemma coordInf_twoBoolSum_one (x : Fin 2 → Bool) :
    coordInf twoBoolSum 1 x = if x 0 then 1 else 0 := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow (Set.range fun y : Bool ↦ twoBoolSum (Function.update x 1 y)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only [twoBoolSum]
      split_ifs <;> norm_num
    exact (coordInf_le hbdd false).trans_eq (by simp [twoBoolSum])
  · refine le_ciInf fun y ↦ ?_
    dsimp only [twoBoolSum]
    simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
    cases x 0 <;> cases y <;> norm_num

/-- `twoBoolSum` is $(1, 0)$ self-bounding on `Fin 2 → Bool`. -/
theorem isSelfBounding_twoBoolSum : IsSelfBounding twoBoolSum 1 0 := by
  refine ⟨zero_le_one, le_rfl, fun x i ↦ ?_, fun x ↦ ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, coordInf_twoBoolSum_zero]
      dsimp only [twoBoolSum]
      cases x 0 <;> cases x 1 <;> norm_num
    · simp only [Fin.mk_one, coordInf_twoBoolSum_one]
      dsimp only [twoBoolSum]
      cases x 0 <;> cases x 1 <;> norm_num
  · rw [Fin.sum_univ_two, coordInf_twoBoolSum_zero, coordInf_twoBoolSum_one]
    dsimp only [twoBoolSum]
    cases x 0 <;> cases x 1 <;> norm_num

/-- `twoBoolSum` is $(3 / 2, 1, 0)$ self-bounding on `Fin 2 → Bool`. -/
theorem isScaledSelfBounding_twoBoolSum : IsScaledSelfBounding twoBoolSum (3 / 2) 1 0 :=
  isSelfBounding_twoBoolSum.isScaledSelfBounding_of_one_le (by norm_num)

/-- Half-scaled `twoBoolSum` is $(1 / 2, 1, 0)$ self-bounding on `Fin 2 → Bool`, giving a
non-trivial witness with $M < 1$. -/
theorem isScaledSelfBounding_half_twoBoolSum :
    IsScaledSelfBounding (fun x ↦ twoBoolSum x / 2) (1 / 2) 1 0 := by
  have h2 : IsScaledSelfBounding twoBoolSum 2 1 0 :=
    isSelfBounding_twoBoolSum.isScaledSelfBounding_of_one_le (by norm_num)
  refine ⟨by norm_num, zero_le_one, le_rfl, fun x i ↦ ?_, fun x ↦ ?_⟩
  · rw [coordInf_div_const h2 i x, ← sub_div]
    fin_cases i
    · simp only [Fin.zero_eta, coordInf_twoBoolSum_zero]
      dsimp only [twoBoolSum]
      cases x 0 <;> cases x 1 <;> norm_num
    · simp only [Fin.mk_one, coordInf_twoBoolSum_one]
      dsimp only [twoBoolSum]
      cases x 0 <;> cases x 1 <;> norm_num
  · simp_rw [coordInf_div_const h2, ← sub_div]
    rw [Fin.sum_univ_two, coordInf_twoBoolSum_zero, coordInf_twoBoolSum_one]
    dsimp only [twoBoolSum]
    cases x 0 <;> cases x 1 <;> norm_num

private lemma fairCoinBool_singleton (b : Bool) :
    Measure.fairCoinBool {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [Measure.fairCoinBool_apply]
  cases b <;> simp

private lemma fairCoinBool_pi_finTwo_singleton (x : Fin 2 → Bool) :
    (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool) {x} = (4⁻¹ : ℝ≥0∞) := by
  have hset : ({x} : Set (Fin 2 → Bool)) = Set.univ.pi fun i ↦ {x i} := by
    ext y
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  simp_rw [fairCoinBool_singleton]
  rw [Fin.prod_univ_two, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Under the product of two fair Bernoulli measures on `Fin 2 → Bool`, `twoBoolSum` has strictly
positive expectation. -/
theorem integral_twoBoolSum_bernoulli_pos :
    0 < ∫ x, twoBoolSum x ∂(Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool) := by
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool
  have hint : ∫ x, twoBoolSum x ∂P = 1 := by
    rw [integral_fintype Integrable.of_finite]
    have hsum : (∑ x : Fin 2 → Bool, P.real {x} • twoBoolSum x) =
        (1 / 4 : ℝ) * ∑ x : Fin 2 → Bool, twoBoolSum x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [measureReal_def, fairCoinBool_pi_finTwo_singleton, smul_eq_mul]
      norm_num
    rw [hsum]
    have hfin : (∑ x : Fin 2 → Bool, twoBoolSum x) =
        ∑ b₀ : Bool, ∑ b₁ : Bool, twoBoolSum ![b₀, b₁] := by
      rw [← Fintype.sum_equiv (MeasurableEquiv.finTwoArrow.toEquiv.symm)
        (fun p : Bool × Bool ↦ twoBoolSum (MeasurableEquiv.finTwoArrow.symm p))
        twoBoolSum (fun _ ↦ rfl), Fintype.sum_prod_type]
      rfl
    rw [hfin]
    simp only [twoBoolSum, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_bool]
    norm_num
  rw [hint]
  exact zero_lt_one

end Witness

end Papers.arxiv_2509_22375
