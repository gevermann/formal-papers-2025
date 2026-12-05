module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani,
   "On a conjecture with implications for multicriteria decision making" (cataloged on arXiv as
   "Proof of Soland's conjecture on the efficient solutions to a multicriteria optimization
   problem"), arXiv:2502.05180, https://arxiv.org/abs/2502.05180.
   Original paper copyright (c) Anas Mifrani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity

/-!
# Section 1: Efficiency, Proper Efficiency, and Soland's Lemma

This module formalizes Section 1 of Anas Mifrani,
"On a conjecture with implications for multicriteria decision making" (`arXiv:2502.05180`),
for maximizing a vector criterion `f : U → Fin p → ℝ` over a feasible decision set `X : Set U`:

- **Efficient and properly efficient decisions (maximization convention)**: `IsEfficientMax`,
  `efficientSet`, `IsProperlyEfficientMax`, `properlyEfficientSet`, the inclusion
  `properlyEfficientSet_subset_efficientSet` ($X_{PRE} \subseteq X_E$), and equivalences
  `isEfficientMax_iff_multiobjective` and `isProperlyEfficientMax_iff_multiobjective` bridging to
  `Multiobjective.IsEfficient` and `Multiobjective.IsGeoffrionProperlyEfficient` via sign negation.
- **Criterion space, unique maximization, and strict monotonicity**: `criterionSpace` in
  `EuclideanSpace ℝ (Fin p)` and `criterionSpacePi` in `Fin p → ℝ`, `IsUniqueMaxOn`, and
  coordinatewise characterizations `strictMono_euclideanSpace_iff_forall_le_ne` and
  `strictMono_pi_iff_forall_le_ne`.
- **Soland's Lemma 3**: unconditional proofs (`soland_lemma`, `soland_lemma_pi`, and the
  `[NeZero p]` variants `soland_lemma_of_neZero`, `soland_lemma_pi_of_neZero`) that every
  properly efficient decision `x₀` admits a continuous, strictly increasing, strictly concave
  function `v` uniquely maximized over the criterion space at `f x₀`, with no convexity or
  compactness assumptions on `X` or `f`.
- **Inhabitation and separation witnesses**: explicit witnesses on a half-space and the closed unit
  disk in `ℝ²` showing joint non-vacuity of `IsProperlyEfficientMax` and strictness of
  $X_{PRE} \subseteq X_E$.

## Main declarations

- `Multiobjective.IsEfficientMax`, `Multiobjective.efficientSet`,
  `Multiobjective.isEfficientMax_iff_multiobjective`.
- `Multiobjective.IsProperlyEfficientMax`, `Multiobjective.properlyEfficientSet`,
  `Multiobjective.isProperlyEfficientMax_iff_multiobjective`,
  `Multiobjective.properlyEfficientSet_subset_efficientSet`.
- `Multiobjective.criterionSpace`, `Multiobjective.criterionSpacePi`,
  `Multiobjective.toLp_mem_criterionSpace_iff`.
- `Multiobjective.IsUniqueMaxOn`, `Multiobjective.isUniqueMaxOn_iff_isMaxOn_unique`,
  `Multiobjective.strictMono_euclideanSpace_iff_forall_le_ne`,
  `Multiobjective.strictMono_pi_iff_forall_le_ne`.
- `Multiobjective.soland_lemma`, `Multiobjective.soland_lemma_pi`,
  `Multiobjective.soland_lemma_of_neZero`, `Multiobjective.soland_lemma_pi_of_neZero`.

## Source correspondence

Anchored to `main.tex` Section 1:

- Efficient decision and $X_E$: `IsEfficientMax`, `isEfficientMax_def`, `isEfficientMax_iff`,
  `IsEfficientMax.mem`, `IsEfficientMax.eq_of_le`, `isEfficientMax_iff_lt`,
  `IsEfficientMax.not_lt`, `isEfficientMax_iff_multiobjective`, `efficientSet`, `efficientSet_def`,
  `mem_efficientSet_iff`.
- Properly efficient decision and $X_{PRE} \subseteq X_E$: `IsProperlyEfficientMax`,
  `isProperlyEfficientMax_def`, `isProperlyEfficientMax_iff`, `isProperlyEfficientMax_iff_mul`,
  `IsProperlyEfficientMax.isEfficientMax`, `IsProperlyEfficientMax.mem`,
  `IsProperlyEfficientMax.exists_ne_lt`, `isProperlyEfficientMax_iff_multiobjective`,
  `properlyEfficientSet`, `properlyEfficientSet_def`, `mem_properlyEfficientSet_iff`,
  `properlyEfficientSet_subset_efficientSet`.
- Criterion space $Y$, unique maximization, and strictly increasing functions:
  `criterionSpace`, `criterionSpace_def`, `mem_criterionSpace_iff`,
  `criterionSpacePi`, `criterionSpacePi_def`, `mem_criterionSpacePi_iff`,
  `toLp_mem_criterionSpace_iff`, `mem_criterionSpace_iff_ofLp`,
  `IsUniqueMaxOn`, `isUniqueMaxOn_def`, `isUniqueMaxOn_iff`, `IsUniqueMaxOn.mem`,
  `IsUniqueMaxOn.isMaxOn`, `IsUniqueMaxOn.eq_of_isMaxOn`, `isUniqueMaxOn_iff_isMaxOn_unique`,
  `strictMono_euclideanSpace_iff_forall_le_ne`, `strictMono_pi_iff_forall_le_ne`.
- Soland's Lemma 3 (`lemma`): `soland_lemma_pi_of_neZero`, `soland_lemma_pi`,
  `soland_lemma_of_neZero`, `soland_lemma`.
- Sanity and separation witnesses: `isProperlyEfficientMax_halfSpace_witness`,
  `isEfficientMax_unitDisk_witness`, `not_isProperlyEfficientMax_unitDisk_witness`,
  `not_isEfficientMax_halfSpace_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Multiobjective

/-! ### Efficiency and proper efficiency for maximization -/

section EfficiencyMax

variable {U : Type*} {p : ℕ}

/-- A feasible decision `x₀ ∈ X` is Pareto efficient for maximizing `f : U → Fin p → ℝ` if there
exists no `x ∈ X` satisfying `f x₀ ≤ f x` and `f x ≠ f x₀`. -/
def IsEfficientMax (X : Set U) (f : U → Fin p → ℝ) (x₀ : U) : Prop :=
  x₀ ∈ X ∧ ¬ ∃ x ∈ X, f x₀ ≤ f x ∧ f x ≠ f x₀

/-- Definitional equality for `Multiobjective.IsEfficientMax`. -/
theorem isEfficientMax_def (X : Set U) (f : U → Fin p → ℝ) (x₀ : U) :
    IsEfficientMax X f x₀ = (x₀ ∈ X ∧ ¬ ∃ x ∈ X, f x₀ ≤ f x ∧ f x ≠ f x₀) := rfl

/-- Logical characterization of `Multiobjective.IsEfficientMax`. -/
@[simp, grind =]
theorem isEfficientMax_iff {X : Set U} {f : U → Fin p → ℝ} {x₀ : U} :
    IsEfficientMax X f x₀ ↔ x₀ ∈ X ∧ ¬ ∃ x ∈ X, f x₀ ≤ f x ∧ f x ≠ f x₀ := Iff.rfl

/-- Feasibility projection for `IsEfficientMax`. -/
theorem IsEfficientMax.mem {X : Set U} {f : U → Fin p → ℝ} {x₀ : U}
    (h : IsEfficientMax X f x₀) : x₀ ∈ X := h.1

/-- Non-domination equality projection for `IsEfficientMax`: any `x ∈ X` dominating `f x₀`
componentwise satisfies `f x = f x₀`. -/
theorem IsEfficientMax.eq_of_le {X : Set U} {f : U → Fin p → ℝ} {x₀ x : U}
    (h : IsEfficientMax X f x₀) (hx : x ∈ X) (hle : f x₀ ≤ f x) : f x = f x₀ := by
  by_contra hne
  exact h.2 ⟨x, hx, hle, hne⟩

/-- Characterization of `IsEfficientMax` via strict dominance `f x₀ < f x` in the product
partial order. -/
theorem isEfficientMax_iff_lt {X : Set U} {f : U → Fin p → ℝ} {x₀ : U} :
    IsEfficientMax X f x₀ ↔ x₀ ∈ X ∧ ∀ x ∈ X, ¬ f x₀ < f x := by
  simp only [isEfficientMax_iff, lt_iff_le_and_ne, not_exists, not_and, ne_comm]

/-- Strict non-dominance projection for `IsEfficientMax`. -/
theorem IsEfficientMax.not_lt {X : Set U} {f : U → Fin p → ℝ} {x₀ x : U}
    (h : IsEfficientMax X f x₀) (hx : x ∈ X) : ¬ f x₀ < f x :=
  (isEfficientMax_iff_lt.mp h).2 x hx

/-- Equivalence between maximization efficiency for `f` and minimization Pareto efficiency
`Multiobjective.IsEfficient` for `-f`. -/
theorem isEfficientMax_iff_multiobjective {X : Set U} {f : U → Fin p → ℝ} {x₀ : U} :
    IsEfficientMax X f x₀ ↔ Multiobjective.IsEfficient X (fun x i ↦ -f x i) x₀ := by
  rw [isEfficientMax_iff, isEfficient_iff_eq_of_le]
  refine and_congr_right fun _ ↦ ?_
  push Not
  refine forall₂_congr fun x _ ↦ ?_
  have hle : (fun i ↦ -f x i) ≤ (fun i ↦ -f x₀ i) ↔ f x₀ ≤ f x := by
    simp only [Pi.le_def, neg_le_neg_iff]
  have heq : (fun i ↦ -f x i) = (fun i ↦ -f x₀ i) ↔ f x = f x₀ := by
    refine ⟨fun h ↦ funext fun i ↦ neg_inj.mp (congr_fun h i), fun h ↦ ?_⟩
    rw [h]
  rw [hle, heq]

/-- The efficient decision set `X_E = {x₀ | IsEfficientMax X f x₀}`. -/
def efficientSet (X : Set U) (f : U → Fin p → ℝ) : Set U := {x₀ | IsEfficientMax X f x₀}

/-- Definitional equality for `Multiobjective.efficientSet`. -/
theorem efficientSet_def (X : Set U) (f : U → Fin p → ℝ) :
    efficientSet X f = {x₀ | IsEfficientMax X f x₀} := rfl

/-- Membership characterization for `Multiobjective.efficientSet`. -/
@[simp, grind =]
theorem mem_efficientSet_iff {X : Set U} {f : U → Fin p → ℝ} {x₀ : U} :
    x₀ ∈ efficientSet X f ↔ IsEfficientMax X f x₀ := Iff.rfl

/-- An efficient decision `x₀` is properly efficient for maximizing `f : U → Fin p → ℝ` over `X`
when there exists `M > 0` such that for every `i : Fin p` and `x ∈ X` with `f x₀ i < f x i`, there
exists `j : Fin p` with `f x j < f x₀ j` and `(f x i - f x₀ i) / (f x₀ j - f x j) ≤ M`. -/
def IsProperlyEfficientMax (X : Set U) (f : U → Fin p → ℝ) (x₀ : U) : Prop :=
  IsEfficientMax X f x₀ ∧
    ∃ M : ℝ, 0 < M ∧ ∀ i : Fin p, ∀ x ∈ X, f x₀ i < f x i →
      ∃ j : Fin p, f x j < f x₀ j ∧ (f x i - f x₀ i) / (f x₀ j - f x j) ≤ M

/-- Definitional equality for `Multiobjective.IsProperlyEfficientMax`. -/
theorem isProperlyEfficientMax_def (X : Set U) (f : U → Fin p → ℝ) (x₀ : U) :
    IsProperlyEfficientMax X f x₀ =
      (IsEfficientMax X f x₀ ∧
        ∃ M : ℝ, 0 < M ∧ ∀ i : Fin p, ∀ x ∈ X, f x₀ i < f x i →
          ∃ j : Fin p, f x j < f x₀ j ∧ (f x i - f x₀ i) / (f x₀ j - f x j) ≤ M) := rfl

/-- Logical characterization of `Multiobjective.IsProperlyEfficientMax`. -/
@[simp, grind =]
theorem isProperlyEfficientMax_iff {X : Set U} {f : U → Fin p → ℝ} {x₀ : U} :
    IsProperlyEfficientMax X f x₀ ↔
      IsEfficientMax X f x₀ ∧
        ∃ M : ℝ, 0 < M ∧ ∀ i : Fin p, ∀ x ∈ X, f x₀ i < f x i →
          ∃ j : Fin p, f x j < f x₀ j ∧ (f x i - f x₀ i) / (f x₀ j - f x j) ≤ M := Iff.rfl

/-- Multiplication form of `IsProperlyEfficientMax` avoiding division in the trade-off bound. -/
theorem isProperlyEfficientMax_iff_mul {X : Set U} {f : U → Fin p → ℝ} {x₀ : U} :
    IsProperlyEfficientMax X f x₀ ↔
      IsEfficientMax X f x₀ ∧
        ∃ M : ℝ, 0 < M ∧ ∀ i : Fin p, ∀ x ∈ X, f x₀ i < f x i →
          ∃ j : Fin p, f x j < f x₀ j ∧ f x i - f x₀ i ≤ M * (f x₀ j - f x j) := by
  refine and_congr_right fun _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ forall₂_congr fun x _ ↦ forall_congr' fun _ ↦
      exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  rw [div_le_iff₀ (sub_pos.mpr hj)]

/-- Every properly efficient decision is efficient. -/
theorem IsProperlyEfficientMax.isEfficientMax {X : Set U} {f : U → Fin p → ℝ} {x₀ : U}
    (h : IsProperlyEfficientMax X f x₀) : IsEfficientMax X f x₀ := h.1

/-- Feasibility projection for `IsProperlyEfficientMax`. -/
theorem IsProperlyEfficientMax.mem {X : Set U} {f : U → Fin p → ℝ} {x₀ : U}
    (h : IsProperlyEfficientMax X f x₀) : x₀ ∈ X := h.isEfficientMax.mem

/-- In the trade-off witness of `IsProperlyEfficientMax`, the compensating index `j` is
automatically distinct from `i`. -/
theorem IsProperlyEfficientMax.exists_ne_lt {X : Set U} {f : U → Fin p → ℝ} {x₀ : U}
    (h : IsProperlyEfficientMax X f x₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ i : Fin p, ∀ x ∈ X, f x₀ i < f x i →
      ∃ j : Fin p, j ≠ i ∧ f x j < f x₀ j ∧ (f x i - f x₀ i) / (f x₀ j - f x j) ≤ M := by
  obtain ⟨M, hM, hbound⟩ := h.2
  refine ⟨M, hM, fun i x hx hi ↦ ?_⟩
  obtain ⟨j, hj, hratio⟩ := hbound i x hx hi
  exact ⟨j, fun hji ↦ lt_asymm hi (hji ▸ hj), hj, hratio⟩

/-- Equivalence between maximization proper efficiency for `f` and minimization Geoffrion proper
efficiency `Multiobjective.IsGeoffrionProperlyEfficient` for `-f`. -/
theorem isProperlyEfficientMax_iff_multiobjective {X : Set U} {f : U → Fin p → ℝ} {x₀ : U} :
    IsProperlyEfficientMax X f x₀ ↔
      Multiobjective.IsGeoffrionProperlyEfficient X (fun x i ↦ -f x i) x₀ := by
  rw [isProperlyEfficientMax_iff, isGeoffrionProperlyEfficient_iff_div,
    isEfficientMax_iff_multiobjective]
  refine and_congr_right fun _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  rw [forall_comm]
  refine forall_congr' fun x ↦ ?_
  rw [forall_comm]
  refine forall_congr' fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [neg_lt_neg_iff]
  refine forall_congr' fun _ ↦ exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [show (-f x₀ i - -f x i) / (-f x j - -f x₀ j) = (f x i - f x₀ i) / (f x₀ j - f x j) by ring]

/-- The properly efficient decision set `X_PRE = {x₀ | IsProperlyEfficientMax X f x₀}`. -/
def properlyEfficientSet (X : Set U) (f : U → Fin p → ℝ) : Set U :=
  {x₀ | IsProperlyEfficientMax X f x₀}

/-- Definitional equality for `Multiobjective.properlyEfficientSet`. -/
theorem properlyEfficientSet_def (X : Set U) (f : U → Fin p → ℝ) :
    properlyEfficientSet X f = {x₀ | IsProperlyEfficientMax X f x₀} := rfl

/-- Membership characterization for `Multiobjective.properlyEfficientSet`. -/
@[simp, grind =]
theorem mem_properlyEfficientSet_iff {X : Set U} {f : U → Fin p → ℝ} {x₀ : U} :
    x₀ ∈ properlyEfficientSet X f ↔ IsProperlyEfficientMax X f x₀ := Iff.rfl

/-- Every properly efficient decision is efficient (`X_PRE ⊆ X_E`). -/
theorem properlyEfficientSet_subset_efficientSet (X : Set U) (f : U → Fin p → ℝ) :
    properlyEfficientSet X f ⊆ efficientSet X f :=
  fun _ hx₀ ↦ hx₀.isEfficientMax

end EfficiencyMax

/-! ### Criterion space, unique maximization, and strict monotonicity -/

section CriterionSpace

/-- The criterion space `Y = {f x | x ∈ X}` embedded in `EuclideanSpace ℝ (Fin p)`. -/
def criterionSpace {U : Type*} {p : ℕ} (X : Set U) (f : U → Fin p → ℝ) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  (fun x ↦ WithLp.toLp 2 (f x)) '' X

/-- Definitional equality for `Multiobjective.criterionSpace`. -/
theorem criterionSpace_def {U : Type*} {p : ℕ} (X : Set U) (f : U → Fin p → ℝ) :
    criterionSpace X f = (fun x ↦ WithLp.toLp 2 (f x)) '' X := rfl

/-- Membership characterization for `Multiobjective.criterionSpace`. -/
@[simp, grind =]
theorem mem_criterionSpace_iff {U : Type*} {p : ℕ} {X : Set U} {f : U → Fin p → ℝ}
    {y : EuclideanSpace ℝ (Fin p)} :
    y ∈ criterionSpace X f ↔ ∃ x ∈ X, WithLp.toLp 2 (f x) = y := Iff.rfl

/-- The criterion space `Y = {f x | x ∈ X}` in the coordinate function space `Fin p → ℝ`. -/
def criterionSpacePi {U : Type*} {p : ℕ} (X : Set U) (f : U → Fin p → ℝ) : Set (Fin p → ℝ) :=
  f '' X

/-- Definitional equality for `Multiobjective.criterionSpacePi`. -/
theorem criterionSpacePi_def {U : Type*} {p : ℕ} (X : Set U) (f : U → Fin p → ℝ) :
    criterionSpacePi X f = f '' X := rfl

/-- Membership characterization for `Multiobjective.criterionSpacePi`. -/
@[simp, grind =]
theorem mem_criterionSpacePi_iff {U : Type*} {p : ℕ} {X : Set U} {f : U → Fin p → ℝ}
    {z : Fin p → ℝ} :
    z ∈ criterionSpacePi X f ↔ ∃ x ∈ X, f x = z := Iff.rfl

/-- Bridge between membership in `criterionSpace` via `WithLp.toLp 2` and `criterionSpacePi`. -/
theorem toLp_mem_criterionSpace_iff {U : Type*} {p : ℕ} {X : Set U} {f : U → Fin p → ℝ}
    {z : Fin p → ℝ} :
    WithLp.toLp 2 z ∈ criterionSpace X f ↔ z ∈ criterionSpacePi X f := by
  simp only [mem_criterionSpace_iff, mem_criterionSpacePi_iff, (WithLp.toLp_injective 2).eq_iff]

/-- Equivalence between `y ∈ criterionSpace X f` and `y.ofLp ∈ criterionSpacePi X f`. -/
theorem mem_criterionSpace_iff_ofLp {U : Type*} {p : ℕ} {X : Set U} {f : U → Fin p → ℝ}
    {y : EuclideanSpace ℝ (Fin p)} :
    y ∈ criterionSpace X f ↔ y.ofLp ∈ criterionSpacePi X f := by
  rw [← toLp_mem_criterionSpace_iff, WithLp.toLp_ofLp]

/-- `y₀` uniquely maximizes `v : E → ℝ` over `Y : Set E` if `y₀ ∈ Y` and `v y < v y₀` for every
`y ∈ Y` with `y ≠ y₀`. -/
def IsUniqueMaxOn {E : Type*} (v : E → ℝ) (Y : Set E) (y₀ : E) : Prop :=
  y₀ ∈ Y ∧ ∀ y ∈ Y, y ≠ y₀ → v y < v y₀

/-- Definitional equality for `Multiobjective.IsUniqueMaxOn`. -/
theorem isUniqueMaxOn_def {E : Type*} (v : E → ℝ) (Y : Set E) (y₀ : E) :
    IsUniqueMaxOn v Y y₀ = (y₀ ∈ Y ∧ ∀ y ∈ Y, y ≠ y₀ → v y < v y₀) := rfl

/-- Logical characterization of `Multiobjective.IsUniqueMaxOn`. -/
@[simp, grind =]
theorem isUniqueMaxOn_iff {E : Type*} {v : E → ℝ} {Y : Set E} {y₀ : E} :
    IsUniqueMaxOn v Y y₀ ↔ y₀ ∈ Y ∧ ∀ y ∈ Y, y ≠ y₀ → v y < v y₀ := Iff.rfl

/-- Membership projection for `IsUniqueMaxOn`. -/
theorem IsUniqueMaxOn.mem {E : Type*} {v : E → ℝ} {Y : Set E} {y₀ : E}
    (h : IsUniqueMaxOn v Y y₀) : y₀ ∈ Y := h.1

/-- Every unique maximizer on `Y` is a maximizer in the sense of `IsMaxOn`. -/
theorem IsUniqueMaxOn.isMaxOn {E : Type*} {v : E → ℝ} {Y : Set E} {y₀ : E}
    (h : IsUniqueMaxOn v Y y₀) : IsMaxOn v Y y₀ := fun y hy ↦ by
  rcases eq_or_ne y y₀ with rfl | hne
  · exact le_rfl
  · exact (h.2 y hy hne).le

/-- Uniqueness projection for `IsUniqueMaxOn`: any `y ∈ Y` maximizing `v` over `Y` equals `y₀`. -/
theorem IsUniqueMaxOn.eq_of_isMaxOn {E : Type*} {v : E → ℝ} {Y : Set E} {y₀ y : E}
    (h : IsUniqueMaxOn v Y y₀) (hy : y ∈ Y) (hmax : IsMaxOn v Y y) : y = y₀ := by
  by_contra hne
  exact not_lt_of_ge (hmax h.mem) (h.2 y hy hne)

/-- Characterization of `IsUniqueMaxOn` as feasibility plus unique `IsMaxOn`. -/
theorem isUniqueMaxOn_iff_isMaxOn_unique {E : Type*} {v : E → ℝ} {Y : Set E} {y₀ : E} :
    IsUniqueMaxOn v Y y₀ ↔ y₀ ∈ Y ∧ IsMaxOn v Y y₀ ∧ ∀ y ∈ Y, IsMaxOn v Y y → y = y₀ := by
  refine ⟨fun h ↦ ⟨h.mem, h.isMaxOn, fun y hy hmax ↦ h.eq_of_isMaxOn hy hmax⟩,
    fun ⟨hy₀, hmax, huniq⟩ ↦ ⟨hy₀, fun y hy hne ↦ ?_⟩⟩
  refine lt_of_le_of_ne (hmax hy) fun heq ↦ hne (huniq y hy fun z hz ↦ ?_)
  exact (hmax hz).trans_eq heq.symm

/-- Soland's coordinatewise characterization of strict monotonicity on `EuclideanSpace ℝ ι`. -/
theorem strictMono_euclideanSpace_iff_forall_le_ne {ι : Type*} {v : EuclideanSpace ℝ ι → ℝ} :
    StrictMono v ↔
      ∀ y' y : EuclideanSpace ℝ ι, (∀ i, y' i ≤ y i) → y' ≠ y → v y' < v y := by
  refine ⟨fun hv y' y hle hne ↦ hv (lt_iff_le_and_ne.mpr ⟨hle, hne⟩), fun hv y' y hlt ↦ ?_⟩
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hlt
  exact hv y' y hle hne

/-- Soland's coordinatewise characterization of strict monotonicity on `ι → ℝ`. -/
theorem strictMono_pi_iff_forall_le_ne {ι : Type*} {v : (ι → ℝ) → ℝ} :
    StrictMono v ↔ ∀ y' y : ι → ℝ, (∀ i, y' i ≤ y i) → y' ≠ y → v y' < v y := by
  refine ⟨fun hv y' y hle hne ↦ hv (lt_iff_le_and_ne.mpr ⟨hle, hne⟩), fun hv y' y hlt ↦ ?_⟩
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hlt
  exact hv y' y hle hne

end CriterionSpace

/-! ### Soland's Lemma 3 -/

section SolandLemma

private noncomputable def solandTerm (α ε t : ℝ) : ℝ :=
  min t (α * t) + ε * (1 - Real.exp (-t))

@[fun_prop]
private lemma continuous_solandTerm (α ε : ℝ) : Continuous (solandTerm α ε) := by
  unfold solandTerm
  fun_prop

private lemma strictMono_solandTerm {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    StrictMono (solandTerm α ε) := by
  intro t₁ t₂ ht
  have hmin : min t₁ (α * t₁) < min t₂ (α * t₂) :=
    lt_min ((min_le_left _ _).trans_lt ht)
      ((min_le_right _ _).trans_lt (mul_lt_mul_of_pos_left ht hα))
  have hexp : ε * (1 - Real.exp (-t₁)) < ε * (1 - Real.exp (-t₂)) := by
    refine mul_lt_mul_of_pos_left ?_ hε
    linarith [Real.exp_strictMono (neg_lt_neg ht)]
  exact add_lt_add hmin hexp

private lemma strictConvexOn_exp_neg : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (-t)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsc := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) (neg_injective.ne hxy)
    ha hb hab
  simp only [smul_eq_mul] at hsc ⊢
  rwa [show -(a * x + b * y) = a * -x + b * -y by ring]

private lemma strictConcaveOn_solandTerm {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) :
    StrictConcaveOn ℝ Set.univ (solandTerm α ε) := by
  have hlin : ConcaveOn ℝ Set.univ (fun t : ℝ ↦ min t (α * t)) :=
    (concaveOn_id convex_univ).inf ((concaveOn_id convex_univ).smul hα)
  have hexp_sc : StrictConcaveOn ℝ Set.univ (fun t : ℝ ↦ ε * (1 - Real.exp (-t))) := by
    have hbase : StrictConcaveOn ℝ Set.univ (fun t : ℝ ↦ 1 - Real.exp (-t)) :=
      (strictConvexOn_exp_neg.neg.add_const 1).congr fun t _ ↦ by simp [sub_eq_neg_add]
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hlt := mul_lt_mul_of_pos_left
      (hbase.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab) hε
    simp only [smul_eq_mul] at hlt ⊢
    linarith
  exact hlin.add_strictConcaveOn hexp_sc

private lemma solandTerm_zero (α ε : ℝ) : solandTerm α ε 0 = 0 := by
  simp [solandTerm]

private lemma solandTerm_nonpos {α ε t : ℝ} (hε : 0 ≤ ε) (ht : t ≤ 0) :
    solandTerm α ε t ≤ 0 := by
  have hmin : min t (α * t) ≤ 0 := (min_le_left t (α * t)).trans ht
  have hexp : 1 ≤ Real.exp (-t) := Real.one_le_exp (neg_nonneg.mpr ht)
  have hsecond : ε * (1 - Real.exp (-t)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
  exact add_nonpos hmin hsecond

private lemma solandTerm_neg_lt {α ε m : ℝ} (hα : α ≤ 1) (hε : 0 < ε) (hm : 0 < m) :
    solandTerm α ε (-m) < -m := by
  have hmin : min (-m) (α * (-m)) = -m := min_eq_left (by nlinarith)
  have hexp : 1 < Real.exp m := Real.one_lt_exp_iff.mpr hm
  have hsecond : ε * (1 - Real.exp (-(-m))) < 0 := by
    rw [neg_neg]
    exact mul_neg_of_pos_of_neg hε (by linarith)
  dsimp [solandTerm]
  rw [hmin]
  linarith

private lemma solandTerm_le_of_nonneg {α ε t : ℝ} (hε : 0 ≤ ε) :
    solandTerm α ε t ≤ (α + ε) * t := by
  have hmin : min t (α * t) ≤ α * t := min_le_right t (α * t)
  have hexp : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hsecond : ε * (1 - Real.exp (-t)) ≤ ε * t := mul_le_mul_of_nonneg_left hexp hε
  dsimp [solandTerm]
  linarith

/-- **Soland's Lemma 3** on `Fin p → ℝ` (`[NeZero p]`): if `x₀` is properly efficient for
maximizing `f : U → Fin p → ℝ` over `X`, then there exists a continuous, strictly increasing,
strictly concave function `v : (Fin p → ℝ) → ℝ` uniquely maximized over `criterionSpacePi X f` at
`f x₀` (with no convexity or compactness assumptions on `X` or `f`). -/
theorem soland_lemma_pi_of_neZero {U : Type*} {p : ℕ} [NeZero p] {X : Set U}
    {f : U → Fin p → ℝ} {x₀ : U} (hx₀ : IsProperlyEfficientMax X f x₀) :
    ∃ v : (Fin p → ℝ) → ℝ,
      Continuous v ∧ StrictMono v ∧ StrictConcaveOn ℝ Set.univ v ∧
        IsUniqueMaxOn v (criterionSpacePi X f) (f x₀) := by
  obtain ⟨heff, M, hM, hbound⟩ := hx₀
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let denom : ℝ := (p : ℝ) * M + 1
  have hdenom_ge : 1 ≤ denom := by
    dsimp [denom]
    nlinarith
  have hdenom_pos : 0 < denom := by positivity
  let α : ℝ := 1 / (2 * denom)
  let ε : ℝ := 1 / (2 * denom)
  have hα_pos : 0 < α := by positivity
  have hε_pos : 0 < ε := by positivity
  have hα_le_one : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one (by positivity)]
    linarith
  have hsum_ae : α + ε = 1 / denom := by
    dsimp [α, ε]
    rw [← add_div, one_add_one_eq_two, div_mul_eq_div_div, div_self two_ne_zero]
  let y₀ : Fin p → ℝ := f x₀
  let v : (Fin p → ℝ) → ℝ := fun y ↦ ∑ i : Fin p, solandTerm α ε (y i - y₀ i)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · dsimp only [v]
    fun_prop
  · intro y' y hy'y
    obtain ⟨hle, i₀, hlt⟩ := Pi.lt_def.mp hy'y
    exact Finset.sum_lt_sum
      (fun i _ ↦ (strictMono_solandTerm hα_pos hε_pos).monotone (sub_le_sub_right (hle i) (y₀ i)))
      ⟨i₀, Finset.mem_univ i₀,
        strictMono_solandTerm hα_pos hε_pos (sub_lt_sub_right hlt (y₀ i₀))⟩
  · refine ⟨convex_univ, fun y₁ _ y₂ _ hy₁₂ a b ha hb hab ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy₁₂
    have hsc := strictConcaveOn_solandTerm hα_pos.le hε_pos
    have hle : ∀ i : Fin p, a * solandTerm α ε (y₁ i - y₀ i) + b * solandTerm α ε (y₂ i - y₀ i) ≤
        solandTerm α ε ((a • y₁ + b • y₂) i - y₀ i) := fun i ↦ by
      have hconv := hsc.concaveOn.2 (Set.mem_univ (y₁ i - y₀ i))
        (Set.mem_univ (y₂ i - y₀ i)) ha.le hb.le hab
      simp only [smul_eq_mul] at hconv
      have hcoord : (a • y₁ + b • y₂) i - y₀ i = a * (y₁ i - y₀ i) + b * (y₂ i - y₀ i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          a * y₁ i + b * y₂ i - y₀ i = a * y₁ i + b * y₂ i - (a + b) * y₀ i := by
            rw [hab, one_mul]
          _ = a * (y₁ i - y₀ i) + b * (y₂ i - y₀ i) := by ring
      rwa [hcoord]
    have hlt : a * solandTerm α ε (y₁ i₀ - y₀ i₀) + b * solandTerm α ε (y₂ i₀ - y₀ i₀) <
        solandTerm α ε ((a • y₁ + b • y₂) i₀ - y₀ i₀) := by
      have hne : y₁ i₀ - y₀ i₀ ≠ y₂ i₀ - y₀ i₀ := fun heq ↦ hi₀ (by linarith)
      have hterm := hsc.2 (Set.mem_univ (y₁ i₀ - y₀ i₀))
        (Set.mem_univ (y₂ i₀ - y₀ i₀)) hne ha hb hab
      simp only [smul_eq_mul] at hterm
      have hcoord : (a • y₁ + b • y₂) i₀ - y₀ i₀ = a * (y₁ i₀ - y₀ i₀) + b * (y₂ i₀ - y₀ i₀) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          a * y₁ i₀ + b * y₂ i₀ - y₀ i₀ = a * y₁ i₀ + b * y₂ i₀ - (a + b) * y₀ i₀ := by
            rw [hab, one_mul]
          _ = a * (y₁ i₀ - y₀ i₀) + b * (y₂ i₀ - y₀ i₀) := by ring
      rwa [hcoord]
    have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
    simpa only [v, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum] using hsum_lt
  · refine ⟨⟨x₀, heff.mem, rfl⟩, fun y ⟨x, hx, hfx⟩ hy_ne ↦ ?_⟩
    have hv₀ : v y₀ = 0 := by
      simp [v, y₀, solandTerm_zero]
    rw [hv₀]
    have hnot_le : ¬ f x₀ ≤ f x := fun hle ↦ hy_ne (hfx ▸ heff.eq_of_le hx hle)
    have hex_lt : ∃ k : Fin p, y k < y₀ k := by
      by_contra hall
      push Not at hall
      exact hnot_le (fun k ↦ hfx ▸ hall k)
    obtain ⟨k, hk_lt⟩ := hex_lt
    obtain ⟨j₀, _, hj₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun r : Fin p ↦ y₀ r - y r) ⟨k, Finset.mem_univ k⟩
    let m : ℝ := y₀ j₀ - y j₀
    have hm_pos : 0 < m := by
      have hk_le : y₀ k - y k ≤ m := hj₀_max k (Finset.mem_univ k)
      linarith
    have hj₀_term : solandTerm α ε (y j₀ - y₀ j₀) < -m := by
      rw [show y j₀ - y₀ j₀ = -m by dsimp [m]; ring]
      exact solandTerm_neg_lt hα_le_one hε_pos hm_pos
    have hterm_le : ∀ i : Fin p, solandTerm α ε (y i - y₀ i) ≤ (α + ε) * M * m := fun i ↦ by
      rcases le_or_gt (y i) (y₀ i) with hi | hi
      · exact (solandTerm_nonpos hε_pos.le (sub_nonpos.mpr hi)).trans (by positivity)
      · have hi_f : f x₀ i < f x i := by simpa [y₀, hfx] using hi
        obtain ⟨j, hj_lt, hratio⟩ := hbound i x hx hi_f
        have hmul : y i - y₀ i ≤ M * (y₀ j - y j) := by
          have hj_pos : 0 < f x₀ j - f x j := sub_pos.mpr hj_lt
          have := (div_le_iff₀ hj_pos).mp hratio
          simpa [y₀, hfx] using this
        have hj_max : y₀ j - y j ≤ m := hj₀_max j (Finset.mem_univ j)
        have hbound_i : y i - y₀ i ≤ M * m :=
          hmul.trans (mul_le_mul_of_nonneg_left hj_max hM.le)
        calc
          solandTerm α ε (y i - y₀ i) ≤ (α + ε) * (y i - y₀ i) :=
            solandTerm_le_of_nonneg hε_pos.le
          _ ≤ (α + ε) * (M * m) :=
            mul_le_mul_of_nonneg_left hbound_i (by positivity)
          _ = (α + ε) * M * m := by ring
    have hsplit : solandTerm α ε (y j₀ - y₀ j₀) +
        ∑ i ∈ Finset.univ.erase j₀, solandTerm α ε (y i - y₀ i) = v y :=
      Finset.add_sum_erase Finset.univ (fun i ↦ solandTerm α ε (y i - y₀ i)) (Finset.mem_univ j₀)
    have hsum_erase : ∑ i ∈ Finset.univ.erase j₀, solandTerm α ε (y i - y₀ i) ≤
        (p : ℝ) * ((α + ε) * M * m) := by
      calc
        ∑ i ∈ Finset.univ.erase j₀, solandTerm α ε (y i - y₀ i)
            ≤ ∑ _i ∈ Finset.univ.erase j₀, (α + ε) * M * m :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ((Finset.univ.erase j₀).card : ℝ) * ((α + ε) * M * m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (p : ℝ) * ((α + ε) * M * m) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcard : (Finset.univ.erase j₀).card ≤ p := by
                simp
              exact_mod_cast hcard
    have hfrac_le : (p : ℝ) * (α + ε) * M ≤ 1 := by
      rw [hsum_ae, show (p : ℝ) * (1 / denom) * M = ((p : ℝ) * M) / denom by ring,
        div_le_one hdenom_pos]
      dsimp [denom]
      linarith
    have hrest_le : (p : ℝ) * ((α + ε) * M * m) ≤ m := by
      calc
        (p : ℝ) * ((α + ε) * M * m) = ((p : ℝ) * (α + ε) * M) * m := by ring
        _ ≤ 1 * m := mul_le_mul_of_nonneg_right hfrac_le hm_pos.le
        _ = m := one_mul m
    linarith

/-- **Soland's Lemma 3** on `Fin p → ℝ` (`2 ≤ p`): every properly efficient decision `x₀` admits
a continuous, strictly increasing, strictly concave function `v : (Fin p → ℝ) → ℝ` uniquely
maximized over `criterionSpacePi X f` at `f x₀`. -/
theorem soland_lemma_pi {U : Type*} {p : ℕ} (hp : 2 ≤ p) {X : Set U}
    {f : U → Fin p → ℝ} {x₀ : U} (hx₀ : IsProperlyEfficientMax X f x₀) :
    ∃ v : (Fin p → ℝ) → ℝ,
      Continuous v ∧ StrictMono v ∧ StrictConcaveOn ℝ Set.univ v ∧
        IsUniqueMaxOn v (criterionSpacePi X f) (f x₀) := by
  have : NeZero p := ⟨by omega⟩
  exact soland_lemma_pi_of_neZero hx₀

/-- **Soland's Lemma 3** on `EuclideanSpace ℝ (Fin p)` (`[NeZero p]`): every properly efficient
decision `x₀` admits a continuous, strictly increasing, strictly concave function
`v : EuclideanSpace ℝ (Fin p) → ℝ` uniquely maximized over `criterionSpace X f` at
`WithLp.toLp 2 (f x₀)`. -/
theorem soland_lemma_of_neZero {U : Type*} {p : ℕ} [NeZero p] {X : Set U}
    {f : U → Fin p → ℝ} {x₀ : U} (hx₀ : IsProperlyEfficientMax X f x₀) :
    ∃ v : EuclideanSpace ℝ (Fin p) → ℝ,
      Continuous v ∧ StrictMono v ∧ StrictConcaveOn ℝ Set.univ v ∧
        IsUniqueMaxOn v (criterionSpace X f) (WithLp.toLp 2 (f x₀)) := by
  obtain ⟨vPi, hvPi_cont, hvPi_mono, hvPi_conc, hvPi_max⟩ := soland_lemma_pi_of_neZero hx₀
  let v : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ vPi y.ofLp
  refine ⟨v, hvPi_cont.comp (PiLp.continuous_ofLp 2 _), fun x y hxy ↦ hvPi_mono hxy, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hxy' : x.ofLp ≠ y.ofLp := (WithLp.ofLp_injective 2).ne hxy
    simpa only [v, WithLp.ofLp_add, WithLp.ofLp_smul] using
      hvPi_conc.2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) hxy' ha hb hab
  · refine ⟨toLp_mem_criterionSpace_iff.mpr hvPi_max.mem, fun y hy hy_ne ↦ ?_⟩
    have hy' : y.ofLp ∈ criterionSpacePi X f := mem_criterionSpace_iff_ofLp.mp hy
    have hy_ne' : y.ofLp ≠ f x₀ := fun heq ↦
      hy_ne ((WithLp.ofLp_injective 2) (by simpa [WithLp.ofLp_toLp] using heq))
    simpa [v, WithLp.ofLp_toLp] using hvPi_max.2 y.ofLp hy' hy_ne'

/-- **Soland's Lemma 3** (`2 ≤ p`): every properly efficient decision `x₀` for maximizing
`f : U → Fin p → ℝ` over `X` admits a continuous, strictly increasing, strictly concave function
`v : EuclideanSpace ℝ (Fin p) → ℝ` uniquely maximized over `criterionSpace X f` at
`WithLp.toLp 2 (f x₀)`, without assuming convexity or compactness of `X` or `f`. -/
theorem soland_lemma {U : Type*} {p : ℕ} (hp : 2 ≤ p) {X : Set U}
    {f : U → Fin p → ℝ} {x₀ : U} (hx₀ : IsProperlyEfficientMax X f x₀) :
    ∃ v : EuclideanSpace ℝ (Fin p) → ℝ,
      Continuous v ∧ StrictMono v ∧ StrictConcaveOn ℝ Set.univ v ∧
        IsUniqueMaxOn v (criterionSpace X f) (WithLp.toLp 2 (f x₀)) := by
  have : NeZero p := ⟨by omega⟩
  exact soland_lemma_of_neZero hx₀

end SolandLemma

/-! ### Inhabitation and separation witnesses -/

section Witnesses

/-- Non-vacuity witness: `(0, 0)` is properly efficient (for maximization of `id`) on the
half-space `{y : Fin 2 → ℝ | y 0 + y 1 ≤ 0}`, showing `IsProperlyEfficientMax` and `soland_lemma`
hypotheses are jointly inhabited. -/
theorem isProperlyEfficientMax_halfSpace_witness :
    IsProperlyEfficientMax {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} id ![0, 0] := by
  refine ⟨⟨by norm_num, ?_⟩, 1, zero_lt_one, fun i y hy hlt ↦ ?_⟩
  · rintro ⟨y, hy, hle, hne⟩
    have hy_mem : y 0 + y 1 ≤ 0 := hy
    have h0 : (0 : ℝ) ≤ y 0 := hle 0
    have h1 : (0 : ℝ) ≤ y 1 := hle 1
    have hy0 : y 0 = 0 := by linarith
    have hy1 : y 1 = 0 := by linarith
    exact hne (funext fun k ↦ by fin_cases k <;> simp [hy0, hy1])
  · have hy_mem : y 0 + y 1 ≤ 0 := hy
    fin_cases i
    · have h0 : 0 < y 0 := hlt
      exact ⟨1, by simp; linarith, by rw [div_le_one (by simp; linarith)]; simp; linarith⟩
    · have h1 : 0 < y 1 := hlt
      exact ⟨0, by simp; linarith, by rw [div_le_one (by simp; linarith)]; simp; linarith⟩

/-- On the closed unit disk `{y : Fin 2 → ℝ | (y 0) ^ 2 + (y 1) ^ 2 ≤ 1}`, `(1, 0)` is efficient
for maximizing `id`. -/
theorem isEfficientMax_unitDisk_witness :
    IsEfficientMax {y : Fin 2 → ℝ | (y 0) ^ 2 + (y 1) ^ 2 ≤ 1} id ![1, 0] := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨y, hy, hle, hne⟩
  have hsq : (y 0) ^ 2 + (y 1) ^ 2 ≤ 1 := hy
  have h0 : 1 ≤ y 0 := hle 0
  have hy0 : y 0 = 1 := by nlinarith
  have hy1 : y 1 = 0 := by nlinarith
  exact hne (funext fun k ↦ by fin_cases k <;> simp [hy0, hy1])

/-- On the closed unit disk `{y : Fin 2 → ℝ | (y 0) ^ 2 + (y 1) ^ 2 ≤ 1}`, `(1, 0)` is not properly
efficient for maximizing `id`, witnessing strictness of `properlyEfficientSet ⊆ efficientSet`. -/
theorem not_isProperlyEfficientMax_unitDisk_witness :
    ¬ IsProperlyEfficientMax {y : Fin 2 → ℝ | (y 0) ^ 2 + (y 1) ^ 2 ≤ 1} id ![1, 0] := by
  rintro ⟨_, M, hM, hbound⟩
  let k : ℝ := 1 / (M + 1)
  have hk : 0 < k := by positivity
  have hden : 0 < 1 + k ^ 2 := by positivity
  let y : Fin 2 → ℝ := ![(1 - k ^ 2) / (1 + k ^ 2), 2 * k / (1 + k ^ 2)]
  have hy_mem : y ∈ {z : Fin 2 → ℝ | (z 0) ^ 2 + (z 1) ^ 2 ≤ 1} := by
    change (y 0) ^ 2 + (y 1) ^ 2 ≤ 1
    have hsum : (y 0) ^ 2 + (y 1) ^ 2 = 1 := by
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hden_ne : 1 + k ^ 2 ≠ 0 := hden.ne'
      calc
        ((1 - k ^ 2) / (1 + k ^ 2)) ^ 2 + (2 * k / (1 + k ^ 2)) ^ 2
            = ((1 - k ^ 2) ^ 2 + (2 * k) ^ 2) / (1 + k ^ 2) ^ 2 := by
              have hsq_div : ∀ a b c : ℝ, (a / c) ^ 2 + (b / c) ^ 2 = (a ^ 2 + b ^ 2) / c ^ 2 :=
                fun a b c ↦ by rw [div_pow, div_pow, ← add_div]
              exact hsq_div _ _ _
        _ = (1 + k ^ 2) ^ 2 / (1 + k ^ 2) ^ 2 := by ring
        _ = 1 := div_self (pow_ne_zero 2 hden_ne)
    linarith
  have hy1_gt : (![1, 0] : Fin 2 → ℝ) 1 < y 1 := by
    simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_pos (by linarith) hden
  obtain ⟨j, hj_lt, hratio⟩ := hbound 1 y hy_mem hy1_gt
  fin_cases j
  · change (y 1 - (![1, 0] : Fin 2 → ℝ) 1) / ((![1, 0] : Fin 2 → ℝ) 0 - y 0) ≤ M at hratio
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one] at hratio
    have hdiff0 : 1 - (1 - k ^ 2) / (1 + k ^ 2) = 2 * k ^ 2 / (1 + k ^ 2) := by
      calc
        1 - (1 - k ^ 2) / (1 + k ^ 2)
            = (1 + k ^ 2) / (1 + k ^ 2) - (1 - k ^ 2) / (1 + k ^ 2) := by
              rw [div_self hden.ne']
        _ = 2 * k ^ 2 / (1 + k ^ 2) := by ring
    have hdiff1 : 2 * k / (1 + k ^ 2) - 0 = 2 * k / (1 + k ^ 2) := by ring
    rw [hdiff0, hdiff1] at hratio
    have hquot : (2 * k / (1 + k ^ 2)) / (2 * k ^ 2 / (1 + k ^ 2)) = 1 / k := by
      have hden_ne : 1 + k ^ 2 ≠ 0 := hden.ne'
      have hk_ne : k ≠ 0 := hk.ne'
      calc
        (2 * k / (1 + k ^ 2)) / (2 * k ^ 2 / (1 + k ^ 2))
            = (2 * k) / (2 * k * k) := by
              rw [div_div_div_cancel_right₀ hden_ne]; ring
        _ = 1 / k := by
              rw [div_mul_eq_div_div, div_self (mul_ne_zero two_ne_zero hk_ne)]
    rw [hquot] at hratio
    have hle : 1 ≤ M * k := by
      rwa [div_le_iff₀ hk] at hratio
    have hMk : M * k = M / (M + 1) := by
      dsimp [k]
      ring
    rw [hMk, le_div_iff₀ (by linarith : 0 < M + 1)] at hle
    linarith
  · change y 1 < (![1, 0] : Fin 2 → ℝ) 1 at hj_lt
    linarith

/-- Negative witness: `(-1, 0)` is feasible in `{y : Fin 2 → ℝ | y 0 + y 1 ≤ 0}` yet not
efficient for maximizing `id`. -/
theorem not_isEfficientMax_halfSpace_witness :
    (-![1, 0] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} ∧
      ¬ IsEfficientMax {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} id (-![1, 0]) := by
  refine ⟨by norm_num, fun h ↦ h.2 ⟨![0, 0], by norm_num, fun i ↦ ?_, fun heq ↦ ?_⟩⟩
  · fin_cases i <;> norm_num
  · have h0 := congr_fun heq 0
    norm_num at h0

end Witnesses

end Multiobjective
