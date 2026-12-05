module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demerson N. Gonçalves, Tharso D. Fernandes,
   Andrias M. M. Cordeiro, Pedro H. G. Lugao, João T. Dias, "Certified Lower Bounds and
   Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods", arXiv:2512.20588,
   https://arxiv.org/abs/2512.20588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Generalized Minimum Accuracy and Linear Classifiers

Core definitions and foundational properties from Sections 2–3 of
*Certified Lower Bounds and Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods*
(`arXiv:2512.20588`).

Binary labels `y_k ∈ {-1, +1}` are represented by the canonical Mathlib unit group `ℤˣ`, datasets
`D = {(x_k, y_k)}_{k=1}^N` by `Fin N → X × ℤˣ`, and feature maps `Φ : X → ℝ^d` by maps into
`EuclideanSpace ℝ (Fin d)`. Empirical accuracy `R(f)` is defined directly via
`Cslib.MachineLearning.empiricalRisk`.

## Main definitions

* `Papers.arxiv_2512_20588.thresholdSign`: binary sign convention `+1` on `[0, ∞)` and `-1` on
  `(-∞, 0)`.
* `Papers.arxiv_2512_20588.axisClassifier`: 1D axis-aligned threshold classifier `f_{i,τ}`.
* `Papers.arxiv_2512_20588.linearClassifier`: linear classifier `f_{w,b}` in `ℝ^d`.
* `Papers.arxiv_2512_20588.axisClassifierClass`: hypothesis class `ℱ_axis = {± f_{i,τ}}`.
* `Papers.arxiv_2512_20588.linearClassifierClass`: hypothesis class `ℱ = {f_{w,b}}`.
* `Papers.arxiv_2512_20588.axisThresholdAccuracy`: accuracy `R_i^τ` (`eq:axis-accuracy`).
* `Papers.arxiv_2512_20588.axisOptimalAccuracy`: axis-wise optimal accuracy `r_i` (`eq:axis-opt`).
* `Papers.arxiv_2512_20588.minAccuracy`: generalized minimum accuracy `R_min` (`eq:Rmin-def`).
* `Papers.arxiv_2512_20588.empiricalAccuracy`: empirical accuracy `R(f)` (`empirical_acc`).
* `Papers.arxiv_2512_20588.optimalLinearAccuracy`: optimal linear accuracy `R*` (`eq:R-star-def`).

## Main results

* `Papers.arxiv_2512_20588.axisThresholdAccuracy_eq_max_empiricalAccuracy`:
  `R_i^τ = max (R(-f_{i,τ})) (R(f_{i,τ}))`.
* `Papers.arxiv_2512_20588.exists_threshold_axisOptimalAccuracy`: the supremum
  `r_i = sup_{τ ∈ ℝ} R_i^τ` is attained by a finite threshold (`main.tex:152`).
* `Papers.arxiv_2512_20588.minAccuracy_eq_sSup_axisClassifierClass`:
  `R_min = sup_{f ∈ ℱ_axis} R(f)` (`eq:Rmin-hypothesis-class`).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_20588

section SignAndClassifiers

/-- Binary sign function taking `+1` on `[0, ∞)` and `-1` on `(-∞, 0)`, matching the threshold
convention in `main.tex:109-112` where `a_i(x) ≥ τ` and `a_i(x) < τ` lie on opposite sides. -/
noncomputable def thresholdSign (z : ℝ) : ℤˣ :=
  if 0 ≤ z then 1 else -1

/-- `thresholdSign z = 1` iff `0 ≤ z`. -/
@[simp]
theorem thresholdSign_eq_one_iff (z : ℝ) : thresholdSign z = 1 ↔ 0 ≤ z := by
  unfold thresholdSign
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `thresholdSign z = -1` iff `z < 0`. -/
@[simp]
theorem thresholdSign_eq_neg_one_iff (z : ℝ) : thresholdSign z = -1 ↔ z < 0 := by
  unfold thresholdSign
  split_ifs with h
  · constructor
    · intro h1
      exact absurd h1 (by decide)
    · intro hlt
      exact absurd h (not_le_of_gt hlt)
  · simp [lt_of_not_ge h]

/-- Value of `thresholdSign` on nonnegative reals. -/
theorem thresholdSign_of_nonneg {z : ℝ} (hz : 0 ≤ z) : thresholdSign z = 1 :=
  (thresholdSign_eq_one_iff z).mpr hz

/-- Value of `thresholdSign` on negative reals. -/
theorem thresholdSign_of_neg {z : ℝ} (hz : z < 0) : thresholdSign z = -1 :=
  (thresholdSign_eq_neg_one_iff z).mpr hz

/-- Negation of `thresholdSign z` equals `1` iff `z < 0`. -/
@[simp]
theorem neg_thresholdSign_eq_one_iff (z : ℝ) : -thresholdSign z = 1 ↔ z < 0 := by
  rw [neg_eq_iff_eq_neg, thresholdSign_eq_neg_one_iff]

/-- Negation of `thresholdSign z` equals `-1` iff `0 ≤ z`. -/
theorem neg_thresholdSign_eq_neg_one_iff (z : ℝ) : -thresholdSign z = -1 ↔ 0 ≤ z := by
  rw [neg_inj, thresholdSign_eq_one_iff]

/-- One-dimensional axis-aligned threshold classifier `f_{i,τ}(x) = sign(a_i(x) - τ)`
(`main.tex:109-111`). -/
noncomputable def axisClassifier {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (i : Fin d) (τ : ℝ) (x : X) : ℤˣ :=
  thresholdSign (Φ x i - τ)

/-- `axisClassifier Φ i τ x = 1` iff `τ ≤ Φ x i`. -/
@[simp]
theorem axisClassifier_eq_one_iff {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (i : Fin d) (τ : ℝ) (x : X) :
    axisClassifier Φ i τ x = 1 ↔ τ ≤ Φ x i := by
  simp [axisClassifier, sub_nonneg]

/-- `axisClassifier Φ i τ x = -1` iff `Φ x i < τ`. -/
@[simp]
theorem axisClassifier_eq_neg_one_iff {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (i : Fin d) (τ : ℝ) (x : X) :
    axisClassifier Φ i τ x = -1 ↔ Φ x i < τ := by
  simp [axisClassifier, sub_neg]

/-- Linear classifier `f_{w,b}(x) = sign(⟪w, Φ(x)⟫ + b)` in the feature space `ℝ^d`
(`main.tex:190-192`). -/
noncomputable def linearClassifier {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : X) : ℤˣ :=
  thresholdSign (⟪w, Φ x⟫ + b)

/-- `linearClassifier Φ w b x = 1` iff `0 ≤ ⟪w, Φ x⟫ + b`. -/
@[simp]
theorem linearClassifier_eq_one_iff {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : X) :
    linearClassifier Φ w b x = 1 ↔ 0 ≤ ⟪w, Φ x⟫ + b := by
  simp [linearClassifier]

/-- `linearClassifier Φ w b x = -1` iff `⟪w, Φ x⟫ + b < 0`. -/
@[simp]
theorem linearClassifier_eq_neg_one_iff {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : X) :
    linearClassifier Φ w b x = -1 ↔ ⟪w, Φ x⟫ + b < 0 := by
  simp [linearClassifier]

/-- Hypothesis class `ℱ_axis = {± f_{i,τ} : i ∈ Fin d, τ ∈ ℝ}` of axis-aligned threshold
classifiers up to a global sign flip (`main.tex:166-169`). -/
def axisClassifierClass {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) : Set (X → ℤˣ) :=
  {f | ∃ (s : ℤˣ) (i : Fin d) (τ : ℝ), f = fun x ↦ s * axisClassifier Φ i τ x}

/-- Characterization of membership in `axisClassifierClass`. -/
theorem mem_axisClassifierClass_iff {X : Type*} {d : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin d)} {f : X → ℤˣ} :
    f ∈ axisClassifierClass Φ ↔
      ∃ (i : Fin d) (τ : ℝ),
        f = axisClassifier Φ i τ ∨ f = fun x ↦ -axisClassifier Φ i τ x := by
  constructor
  · rintro ⟨s, i, τ, rfl⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨i, τ, Or.inl (by ext x; simp)⟩
    · exact ⟨i, τ, Or.inr (by ext x; simp)⟩
  · rintro ⟨i, τ, rfl | rfl⟩
    · exact ⟨1, i, τ, by ext x; simp⟩
    · exact ⟨-1, i, τ, by ext x; simp⟩

/-- Every `axisClassifier Φ i τ` belongs to `axisClassifierClass Φ`. -/
theorem axisClassifier_mem_axisClassifierClass {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (i : Fin d) (τ : ℝ) :
    axisClassifier Φ i τ ∈ axisClassifierClass Φ :=
  mem_axisClassifierClass_iff.mpr ⟨i, τ, Or.inl rfl⟩

/-- Every sign-flipped `axisClassifier Φ i τ` belongs to `axisClassifierClass Φ`. -/
theorem neg_axisClassifier_mem_axisClassifierClass {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (i : Fin d) (τ : ℝ) :
    (fun x ↦ -axisClassifier Φ i τ x) ∈ axisClassifierClass Φ :=
  mem_axisClassifierClass_iff.mpr ⟨i, τ, Or.inr rfl⟩

/-- Hypothesis class `ℱ = {f_{w,b} : w ∈ ℝ^d, b ∈ ℝ}` of all linear classifiers in feature
space (`main.tex:190-192`). -/
def linearClassifierClass {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) : Set (X → ℤˣ) :=
  {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), f = linearClassifier Φ w b}

/-- Every `linearClassifier Φ w b` belongs to `linearClassifierClass Φ`. -/
theorem linearClassifier_mem_linearClassifierClass {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    linearClassifier Φ w b ∈ linearClassifierClass Φ :=
  ⟨w, b, rfl⟩

/-- The linear classifier class is always nonempty. -/
theorem linearClassifierClass_nonempty {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) : (linearClassifierClass Φ).Nonempty :=
  ⟨linearClassifier Φ 0 0, linearClassifier_mem_linearClassifierClass Φ 0 0⟩

end SignAndClassifiers

section CountsAndAccuracies

/-- Total number of positive (`+1`) examples in `D`, denoted `N_+^{total}` (`main.tex:116`). -/
def posTotal {X : Type*} {N : ℕ} (D : Fin N → X × ℤˣ) : ℕ :=
  (Finset.univ.filter fun k ↦ (D k).2 = 1).card

/-- Total number of negative (`-1`) examples in `D`, denoted `N_-^{total}` (`main.tex:118`). -/
def negTotal {X : Type*} {N : ℕ} (D : Fin N → X × ℤˣ) : ℕ :=
  (Finset.univ.filter fun k ↦ (D k).2 = -1).card

/-- Cardinality formula for `posTotal`. -/
theorem posTotal_eq_card {X : Type*} {N : ℕ} (D : Fin N → X × ℤˣ) :
    posTotal D = (Finset.univ.filter fun k ↦ (D k).2 = 1).card := by
  rfl

/-- Cardinality formula for `negTotal`. -/
theorem negTotal_eq_card {X : Type*} {N : ℕ} (D : Fin N → X × ℤˣ) :
    negTotal D = (Finset.univ.filter fun k ↦ (D k).2 = -1).card := by
  rfl

/-- Number of positive examples falling strictly below threshold `τ` on axis `i`, denoted
`N_+^τ` (`main.tex:122`). -/
noncomputable def posBelow {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun k ↦ (D k).2 = 1 ∧ Φ (D k).1 i < τ).card

/-- Number of negative examples falling strictly below threshold `τ` on axis `i`, denoted
`N_-^τ` (`main.tex:124`). -/
noncomputable def negBelow {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun k ↦ (D k).2 = -1 ∧ Φ (D k).1 i < τ).card

/-- Every positive example below `τ` is a positive example: `N_+^τ ≤ N_+^{total}`. -/
theorem posBelow_le_posTotal {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) :
    posBelow Φ D i τ ≤ posTotal D := by
  classical
  unfold posBelow posTotal
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1

/-- Every negative example below `τ` is a negative example: `N_-^τ ≤ N_-^{total}`. -/
theorem negBelow_le_negTotal {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) :
    negBelow Φ D i τ ≤ negTotal D := by
  classical
  unfold negBelow negTotal
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1

/-- Positive and negative counts partition the dataset: `N_+^{total} + N_-^{total} = N`. -/
theorem posTotal_add_negTotal {X : Type*} {N : ℕ} (D : Fin N → X × ℤˣ) :
    posTotal D + negTotal D = N := by
  unfold posTotal negTotal
  rw [← Finset.card_union_of_disjoint]
  · convert Finset.card_fin N
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Int.units_eq_one_or (D k).2
  · rw [Finset.disjoint_filter]
    intro k _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- Best empirical accuracy `R_i^τ` attainable on axis `i` at threshold `τ` allowing a global
sign flip (`eq:axis-accuracy`, `main.tex:136-143`). -/
noncomputable def axisThresholdAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) : ℝ :=
  ((max (posBelow Φ D i τ + (negTotal D - negBelow Φ D i τ))
        (negBelow Φ D i τ + (posTotal D - posBelow Φ D i τ)) : ℕ) : ℝ) / N

/-- Axis-wise optimal accuracy `r_i = sup_{τ ∈ ℝ} R_i^τ` (`eq:axis-opt`, `main.tex:148-150`). -/
noncomputable def axisOptimalAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) : ℝ :=
  ⨆ τ : ℝ, axisThresholdAccuracy Φ D i τ

/-- Generalized minimum accuracy `R_min = max_{1 ≤ i ≤ d} r_i` (`eq:Rmin-def`,
`main.tex:157-162`). -/
noncomputable def minAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) : ℝ :=
  ⨆ i : Fin d, axisOptimalAccuracy Φ D i

/-- Empirical accuracy `R(f) = (1 / N) ∑_{k=1}^N 𝟙[f(x_k) = y_k]` (`empirical_acc`,
`main.tex:171-173`), defined via `Cslib.MachineLearning.empiricalRisk`. -/
noncomputable def empiricalAccuracy {X : Type*} {N : ℕ}
    (D : Fin N → X × ℤˣ) (f : X → ℤˣ) : ℝ :=
  Cslib.MachineLearning.empiricalRisk
    (fun g z ↦ if g z.1 = z.2 then (1 : ℝ) else 0) D f

/-- Optimal empirical accuracy `R* = sup_{f ∈ ℱ} R(f)` over all linear classifiers in feature
space (`eq:R-star-def`, `main.tex:195-197`). -/
noncomputable def optimalLinearAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) : ℝ :=
  sSup (empiricalAccuracy D '' linearClassifierClass Φ)

/-- Explicit sum-over-`N` formula for `empiricalAccuracy`. -/
theorem empiricalAccuracy_eq_sum_div {X : Type*} {N : ℕ}
    (D : Fin N → X × ℤˣ) (f : X → ℤˣ) :
    empiricalAccuracy D f =
      (∑ k : Fin N, if f (D k).1 = (D k).2 then (1 : ℝ) else 0) / N :=
  Cslib.MachineLearning.empiricalRisk_eq_sum_div _ D f

/-- Cardinality formula for `empiricalAccuracy`. -/
theorem empiricalAccuracy_eq_card_div {X : Type*} {N : ℕ}
    (D : Fin N → X × ℤˣ) (f : X → ℤˣ) :
    empiricalAccuracy D f =
      ((Finset.univ.filter fun k : Fin N ↦ f (D k).1 = (D k).2).card : ℝ) / N := by
  rw [empiricalAccuracy_eq_sum_div, Finset.sum_boole]

/-- Two classifiers that agree on every sample in `D` have identical empirical accuracy. -/
theorem empiricalAccuracy_congr_on_dataset {X : Type*} {N : ℕ}
    {D : Fin N → X × ℤˣ} {f g : X → ℤˣ}
    (hfg : ∀ k : Fin N, f (D k).1 = g (D k).1) :
    empiricalAccuracy D f = empiricalAccuracy D g := by
  rw [empiricalAccuracy_eq_sum_div, empiricalAccuracy_eq_sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hfg k]

/-- Empirical accuracy always lies in `[0, 1]`. -/
theorem empiricalAccuracy_mem_Icc {X : Type*} {N : ℕ}
    (D : Fin N → X × ℤˣ) (f : X → ℤˣ) :
    empiricalAccuracy D f ∈ Set.Icc (0 : ℝ) 1 := by
  apply Cslib.MachineLearning.empiricalRisk_mem_Icc
  intro z
  split_ifs <;> norm_num

/-- Nonnegativity of `empiricalAccuracy`. -/
theorem empiricalAccuracy_nonneg {X : Type*} {N : ℕ}
    (D : Fin N → X × ℤˣ) (f : X → ℤˣ) :
    0 ≤ empiricalAccuracy D f :=
  (empiricalAccuracy_mem_Icc D f).1

/-- Upper bound `empiricalAccuracy D f ≤ 1`. -/
theorem empiricalAccuracy_le_one {X : Type*} {N : ℕ}
    (D : Fin N → X × ℤˣ) (f : X → ℤˣ) :
    empiricalAccuracy D f ≤ 1 :=
  (empiricalAccuracy_mem_Icc D f).2

/-- Empirical accuracy of the unflipped axis classifier `f_{i,τ}` equals
`(N_-^τ + (N_+^{total} - N_+^τ)) / N` (`main.tex:130-133`). -/
theorem empiricalAccuracy_axisClassifier {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) :
    empiricalAccuracy D (axisClassifier Φ i τ) =
      ((negBelow Φ D i τ + (posTotal D - posBelow Φ D i τ) : ℕ) : ℝ) / N := by
  classical
  rw [empiricalAccuracy_eq_card_div]
  congr 1
  norm_cast
  have hpos_ge :
      (Finset.univ.filter fun k : Fin N ↦ (D k).2 = 1 ∧ τ ≤ Φ (D k).1 i).card =
        posTotal D - posBelow Φ D i τ := by
    unfold posTotal posBelow
    have hsplit :
        (Finset.univ.filter fun k : Fin N ↦ (D k).2 = 1 ∧ Φ (D k).1 i < τ).card +
          (Finset.univ.filter fun k : Fin N ↦ (D k).2 = 1 ∧ τ ≤ Φ (D k).1 i).card =
          (Finset.univ.filter fun k : Fin N ↦ (D k).2 = 1).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro h1
          rcases lt_or_ge (Φ (D k).1 i) τ with hlt | hge
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨h1, hge⟩
      · rw [Finset.disjoint_filter]
        intro k _ h1 h2
        exact not_lt_of_ge h2.2 h1.2
    omega
  rw [← hpos_ge]
  unfold negBelow
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (D k).2 with hy | hy
    · simp [hy]
    · simp [hy]
  · rw [Finset.disjoint_filter]
    intro k _ h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)

/-- Empirical accuracy of the flipped axis classifier `-f_{i,τ}` equals
`(N_+^τ + (N_-^{total} - N_-^τ)) / N` (`main.tex:126-129`). -/
theorem empiricalAccuracy_neg_axisClassifier {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) :
    empiricalAccuracy D (fun x ↦ -axisClassifier Φ i τ x) =
      ((posBelow Φ D i τ + (negTotal D - negBelow Φ D i τ) : ℕ) : ℝ) / N := by
  classical
  rw [empiricalAccuracy_eq_card_div]
  congr 1
  norm_cast
  have hneg_ge :
      (Finset.univ.filter fun k : Fin N ↦ (D k).2 = -1 ∧ τ ≤ Φ (D k).1 i).card =
        negTotal D - negBelow Φ D i τ := by
    unfold negTotal negBelow
    have hsplit :
        (Finset.univ.filter fun k : Fin N ↦ (D k).2 = -1 ∧ Φ (D k).1 i < τ).card +
          (Finset.univ.filter fun k : Fin N ↦ (D k).2 = -1 ∧ τ ≤ Φ (D k).1 i).card =
          (Finset.univ.filter fun k : Fin N ↦ (D k).2 = -1).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro h1
          rcases lt_or_ge (Φ (D k).1 i) τ with hlt | hge
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨h1, hge⟩
      · rw [Finset.disjoint_filter]
        intro k _ h1 h2
        exact not_lt_of_ge h2.2 h1.2
    omega
  rw [← hneg_ge]
  unfold posBelow
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (D k).2 with hy | hy
    · simp [hy, axisClassifier]
    · simp [hy, axisClassifier]
  · rw [Finset.disjoint_filter]
    intro k _ h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)

/-- The threshold accuracy `R_i^τ` equals the maximum of the empirical accuracies of `-f_{i,τ}`
and `+f_{i,τ}` (`main.tex:134-143`). -/
theorem axisThresholdAccuracy_eq_max_empiricalAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) :
    axisThresholdAccuracy Φ D i τ =
      max (empiricalAccuracy D (fun x ↦ -axisClassifier Φ i τ x))
          (empiricalAccuracy D (axisClassifier Φ i τ)) := by
  rw [axisThresholdAccuracy, empiricalAccuracy_neg_axisClassifier, empiricalAccuracy_axisClassifier,
    Nat.cast_max, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    max_mul_of_nonneg _ _ (inv_nonneg.mpr (Nat.cast_nonneg N))]

/-- `axisThresholdAccuracy` lies in `[0, 1]`. -/
theorem axisThresholdAccuracy_mem_Icc {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) :
    axisThresholdAccuracy Φ D i τ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [axisThresholdAccuracy_eq_max_empiricalAccuracy]
  exact ⟨le_max_of_le_right (empiricalAccuracy_nonneg D _),
    max_le (empiricalAccuracy_le_one D _) (empiricalAccuracy_le_one D _)⟩

/-- The set of threshold accuracies along axis `i` is bounded above by `1`. -/
theorem bddAbove_range_axisThresholdAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) :
    BddAbove (Set.range (axisThresholdAccuracy Φ D i)) :=
  ⟨1, by rintro _ ⟨τ, rfl⟩; exact (axisThresholdAccuracy_mem_Icc Φ D i τ).2⟩

/-- Every threshold accuracy `R_i^τ` is bounded above by `r_i`. -/
theorem axisThresholdAccuracy_le_axisOptimalAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) :
    axisThresholdAccuracy Φ D i τ ≤ axisOptimalAccuracy Φ D i :=
  le_ciSup (bddAbove_range_axisThresholdAccuracy Φ D i) τ

/-- Nonnegativity of `axisOptimalAccuracy`. -/
theorem axisOptimalAccuracy_nonneg {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) :
    0 ≤ axisOptimalAccuracy Φ D i :=
  (axisThresholdAccuracy_mem_Icc Φ D i 0).1.trans
    (axisThresholdAccuracy_le_axisOptimalAccuracy Φ D i 0)

/-- Upper bound `r_i ≤ 1`. -/
theorem axisOptimalAccuracy_le_one {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) :
    axisOptimalAccuracy Φ D i ≤ 1 :=
  ciSup_le fun τ ↦ (axisThresholdAccuracy_mem_Icc Φ D i τ).2

/-- On any nonempty dataset, every axis achieves optimal accuracy at least `1 / 2` (by choosing a
threshold below all projected feature values so the majority label wins). -/
theorem half_le_axisOptimalAccuracy {X : Type*} {N d : ℕ} (hN : 0 < N)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) :
    (1 / 2 : ℝ) ≤ axisOptimalAccuracy Φ D i := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  let m : ℝ := Finset.univ.inf' hne (fun k ↦ Φ (D k).1 i)
  have hpos0 : posBelow Φ D i m = 0 := by
    classical
    unfold posBelow
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    exact not_lt_of_ge (Finset.inf'_le (f := fun k ↦ Φ (D k).1 i) (Finset.mem_univ k)) hk.2
  have hneg0 : negBelow Φ D i m = 0 := by
    classical
    unfold negBelow
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    exact not_lt_of_ge (Finset.inf'_le (f := fun k ↦ Φ (D k).1 i) (Finset.mem_univ k)) hk.2
  have hsum := posTotal_add_negTotal D
  have hmaj : (N : ℝ) ≤ 2 * (max (negTotal D) (posTotal D) : ℕ) := by
    norm_cast
    omega
  have hRm : (1 / 2 : ℝ) ≤ axisThresholdAccuracy Φ D i m := by
    rw [axisThresholdAccuracy, hpos0, hneg0]
    simp only [zero_add, Nat.sub_zero]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hNpos]
    linarith
  exact hRm.trans (axisThresholdAccuracy_le_axisOptimalAccuracy Φ D i m)

/-- Two thresholds that induce the same strict-inequality cut on `{Φ(x_k)_i}_{k=1}^N` yield the
same `axisThresholdAccuracy`. -/
private theorem axisThresholdAccuracy_eq_of_cut_eq {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) {τ₁ τ₂ : ℝ}
    (hcut : ∀ k : Fin N, Φ (D k).1 i < τ₁ ↔ Φ (D k).1 i < τ₂) :
    axisThresholdAccuracy Φ D i τ₁ = axisThresholdAccuracy Φ D i τ₂ := by
  classical
  have hpos : posBelow Φ D i τ₁ = posBelow Φ D i τ₂ := by
    unfold posBelow
    congr 1
    ext k
    simp [hcut k]
  have hneg : negBelow Φ D i τ₁ = negBelow Φ D i τ₂ := by
    unfold negBelow
    congr 1
    ext k
    simp [hcut k]
  simp only [axisThresholdAccuracy, hpos, hneg]

/-- The supremum `r_i = sup_{τ ∈ ℝ} R_i^τ` is attained by a finite threshold (`main.tex:152`):
in fact, scanning the finite candidate set `{a_i(x_k)} ∪ {max_k a_i(x_k) + 1}` suffices. -/
theorem exists_threshold_axisOptimalAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) :
    ∃ τ : ℝ, axisThresholdAccuracy Φ D i τ = axisOptimalAccuracy Φ D i := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨0, ?_⟩
    have hzero : ∀ τ : ℝ, axisThresholdAccuracy Φ D i τ = 0 := by
      intro τ
      simp [axisThresholdAccuracy]
    rw [axisOptimalAccuracy]
    simp [hzero]
  · classical
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    let M : ℝ := Finset.univ.sup' hne (fun k ↦ Φ (D k).1 i) + 1
    let C : Finset ℝ := insert M (Finset.univ.image fun k ↦ Φ (D k).1 i)
    have hCne : C.Nonempty := Finset.insert_nonempty _ _
    obtain ⟨τ₀, hτ₀C, hτ₀max⟩ := Finset.exists_max_image C (axisThresholdAccuracy Φ D i) hCne
    refine ⟨τ₀, le_antisymm (axisThresholdAccuracy_le_axisOptimalAccuracy Φ D i τ₀) ?_⟩
    apply ciSup_le
    intro τ
    let S := Finset.univ.filter fun k : Fin N ↦ τ ≤ Φ (D k).1 i
    by_cases hS : S.Nonempty
    · let τ' : ℝ := S.inf' hS (fun k ↦ Φ (D k).1 i)
      obtain ⟨k₀, hk₀S, hk₀eq⟩ := Finset.exists_mem_eq_inf' hS (fun k ↦ Φ (D k).1 i)
      have hτ'C : τ' ∈ C := by
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨k₀, Finset.mem_univ _, hk₀eq.symm⟩
      have hcut : ∀ k : Fin N, Φ (D k).1 i < τ ↔ Φ (D k).1 i < τ' := by
        intro k
        constructor
        · intro hlt
          have hτle : τ ≤ τ' :=
            Finset.le_inf' hS (fun j ↦ Φ (D j).1 i) fun j hj ↦ (Finset.mem_filter.mp hj).2
          exact lt_of_lt_of_le hlt hτle
        · intro hlt
          by_contra hge
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
          exact not_le_of_gt hlt (Finset.inf'_le (f := fun k ↦ Φ (D k).1 i) hkS)
      rw [axisThresholdAccuracy_eq_of_cut_eq Φ D i hcut]
      exact hτ₀max τ' hτ'C
    · have hcut : ∀ k : Fin N, Φ (D k).1 i < τ ↔ Φ (D k).1 i < M := by
        intro k
        have h1 : Φ (D k).1 i < τ := by
          by_contra hge
          exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩⟩
        have h2 : Φ (D k).1 i < M := by
          have hle := Finset.le_sup' (f := fun k ↦ Φ (D k).1 i) (Finset.mem_univ k)
          linarith
        exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      rw [axisThresholdAccuracy_eq_of_cut_eq Φ D i hcut]
      exact hτ₀max M (Finset.mem_insert_self _ _)

/-- Every axis optimal accuracy `r_i` is at most `R_min`. -/
theorem axisOptimalAccuracy_le_minAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) :
    axisOptimalAccuracy Φ D i ≤ minAccuracy Φ D :=
  le_ciSup (Set.finite_range _).bddAbove i

/-- For `d > 0`, `minAccuracy` equals the finite maximum `Finset.univ.sup'` over all axes. -/
theorem minAccuracy_eq_sup' {X : Type*} {N d : ℕ} (hd : 0 < d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    minAccuracy Φ D =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (axisOptimalAccuracy Φ D) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  apply le_antisymm
  · exact ciSup_le fun i ↦ Finset.le_sup' (axisOptimalAccuracy Φ D) (Finset.mem_univ i)
  · exact Finset.sup'_le hne _ fun i _ ↦ axisOptimalAccuracy_le_minAccuracy Φ D i

/-- For `d > 0`, there is an axis attaining `minAccuracy`. -/
theorem exists_axis_minAccuracy {X : Type*} {N d : ℕ} (hd : 0 < d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    ∃ i : Fin d, axisOptimalAccuracy Φ D i = minAccuracy Φ D := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (axisOptimalAccuracy Φ D)
  exact ⟨i, by rw [minAccuracy_eq_sup' hd, hi]⟩

/-- Nonnegativity of `minAccuracy`. -/
theorem minAccuracy_nonneg {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    0 ≤ minAccuracy Φ D := by
  by_cases hd : 0 < d
  · exact (axisOptimalAccuracy_nonneg Φ D ⟨0, hd⟩).trans
      (axisOptimalAccuracy_le_minAccuracy Φ D ⟨0, hd⟩)
  · have hzero : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hzero
    simp [minAccuracy]

/-- Upper bound `R_min ≤ 1`. -/
theorem minAccuracy_le_one {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    minAccuracy Φ D ≤ 1 := by
  by_cases hd : 0 < d
  · rw [minAccuracy_eq_sup' hd]
    exact Finset.sup'_le _ _ fun i _ ↦ axisOptimalAccuracy_le_one Φ D i
  · have hzero : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hzero
    simp [minAccuracy]

/-- The image of any hypothesis class under `empiricalAccuracy D` is bounded above by `1`. -/
theorem bddAbove_empiricalAccuracy_image {X : Type*} {N : ℕ}
    (D : Fin N → X × ℤˣ) (F : Set (X → ℤˣ)) :
    BddAbove (empiricalAccuracy D '' F) :=
  ⟨1, by rintro _ ⟨f, _, rfl⟩; exact empiricalAccuracy_le_one D f⟩

/-- Hypothesis-class characterization of generalized minimum accuracy (`eq:Rmin-hypothesis-class`,
`main.tex:176-180`): `R_min = sup_{f ∈ ℱ_axis} R(f)`. -/
theorem minAccuracy_eq_sSup_axisClassifierClass {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    minAccuracy Φ D = sSup (empiricalAccuracy D '' axisClassifierClass Φ) := by
  by_cases hd : 0 < d
  · have hne : (empiricalAccuracy D '' axisClassifierClass Φ).Nonempty :=
      ⟨empiricalAccuracy D (axisClassifier Φ ⟨0, hd⟩ 0),
        axisClassifier Φ ⟨0, hd⟩ 0,
        axisClassifier_mem_axisClassifierClass Φ ⟨0, hd⟩ 0, rfl⟩
    apply le_antisymm
    · rw [minAccuracy_eq_sup' hd]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      refine ciSup_le fun τ ↦ ?_
      rw [axisThresholdAccuracy_eq_max_empiricalAccuracy]
      refine max_le ?_ ?_
      · exact le_csSup (bddAbove_empiricalAccuracy_image D _)
          ⟨_, neg_axisClassifier_mem_axisClassifierClass Φ i τ, rfl⟩
      · exact le_csSup (bddAbove_empiricalAccuracy_image D _)
          ⟨_, axisClassifier_mem_axisClassifierClass Φ i τ, rfl⟩
    · refine csSup_le hne ?_
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨i, τ, rfl | rfl⟩ := mem_axisClassifierClass_iff.mp hf
      · calc empiricalAccuracy D (axisClassifier Φ i τ)
            ≤ max (empiricalAccuracy D (fun x ↦ -axisClassifier Φ i τ x))
                  (empiricalAccuracy D (axisClassifier Φ i τ)) := le_max_right _ _
          _ = axisThresholdAccuracy Φ D i τ :=
                (axisThresholdAccuracy_eq_max_empiricalAccuracy Φ D i τ).symm
          _ ≤ axisOptimalAccuracy Φ D i := axisThresholdAccuracy_le_axisOptimalAccuracy Φ D i τ
          _ ≤ minAccuracy Φ D := axisOptimalAccuracy_le_minAccuracy Φ D i
      · calc empiricalAccuracy D (fun x ↦ -axisClassifier Φ i τ x)
            ≤ max (empiricalAccuracy D (fun x ↦ -axisClassifier Φ i τ x))
                  (empiricalAccuracy D (axisClassifier Φ i τ)) := le_max_left _ _
          _ = axisThresholdAccuracy Φ D i τ :=
                (axisThresholdAccuracy_eq_max_empiricalAccuracy Φ D i τ).symm
          _ ≤ axisOptimalAccuracy Φ D i := axisThresholdAccuracy_le_axisOptimalAccuracy Φ D i τ
          _ ≤ minAccuracy Φ D := axisOptimalAccuracy_le_minAccuracy Φ D i
  · have hzero : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hzero
    have hempty : axisClassifierClass Φ = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, i, _, _⟩
      exact Fin.elim0 i
    simp [minAccuracy, hempty]

/-- Every linear classifier's empirical accuracy is bounded above by `R*`. -/
theorem empiricalAccuracy_le_optimalLinearAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ)
    {f : X → ℤˣ} (hf : f ∈ linearClassifierClass Φ) :
    empiricalAccuracy D f ≤ optimalLinearAccuracy Φ D :=
  le_csSup (bddAbove_empiricalAccuracy_image D _) ⟨f, hf, rfl⟩

/-- Nonnegativity of `optimalLinearAccuracy`. -/
theorem optimalLinearAccuracy_nonneg {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    0 ≤ optimalLinearAccuracy Φ D :=
  (empiricalAccuracy_nonneg D (linearClassifier Φ 0 0)).trans
    (empiricalAccuracy_le_optimalLinearAccuracy Φ D
      (linearClassifier_mem_linearClassifierClass Φ 0 0))

/-- Upper bound `R* ≤ 1`. -/
theorem optimalLinearAccuracy_le_one {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    optimalLinearAccuracy Φ D ≤ 1 := by
  have hne : (empiricalAccuracy D '' linearClassifierClass Φ).Nonempty :=
    (linearClassifierClass_nonempty Φ).image _
  exact csSup_le hne (by rintro _ ⟨f, _, rfl⟩; exact empiricalAccuracy_le_one D f)

end CountsAndAccuracies

end Papers.arxiv_2512_20588
