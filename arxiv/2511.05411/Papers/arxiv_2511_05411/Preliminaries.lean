module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles and Paweł Pasteczka,
"Hölder- and Minkowski-type inequalities for generalized quasi-arithmetic means",
arXiv:2511.05411 (v1), https://arxiv.org/abs/2511.05411.
Original paper copyright (c) 2025 Zsolt Páles and Paweł Pasteczka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2511_05411/README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Convex.Radon
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Multivariable Monotonicity, Separate-to-Joint Continuity, and Infinite Helly Preliminaries

Multivariable coordinatewise monotonicity, coordinatewise continuity and lower semicontinuity,
separate-to-joint continuity on products of open subsets of $\mathbb{R}$, an infinite Helly
intersection theorem for closed convex sets with a compact finite subintersection, and canonical
coordinate sum, product, and midpoint operations formalized in Lean with standard axioms for
Zsolt Páles and Paweł Pasteczka, *"Hölder- and Minkowski-type inequalities for generalized
quasi-arithmetic means"* (`arXiv:2511.05411v1`).

## Main declarations

- `IsSeparatelyMono`, `IsSeparatelyStrictMono`, `IsSeparatelyMonoOn`:
  coordinatewise monotonicity and strict monotonicity on dependent products $\prod_j \alpha_j$
  and product subsets $\prod_j S_j$, with `Function.update` characterizations,
  `IsSeparatelyStrictMono.isSeparatelyMono`, `IsSeparatelyMono.le_of_coord_le`, and
  `IsSeparatelyMonoOn.le_of_coord_le`.
- `IsSeparatelyLowerSemicontinuous`, `IsSeparatelyContinuous`: coordinatewise lower
  semicontinuity and continuity via `Function.update`, with
  `Continuous.isSeparatelyContinuous`,
  `IsSeparatelyContinuous.isSeparatelyLowerSemicontinuous`, and
  `LowerSemicontinuous.isSeparatelyLowerSemicontinuous`.
- `posSumMap`, `posProdMap`, `intervalMidpointMap`: coordinate sum on
  $(0, \infty)^k$, coordinate product on $(0, \infty)^k$, and midpoint on $I^2$ for an
  order-connected set $I \subseteq \mathbb{R}$, together with separate strict monotonicity,
  continuity, and surjectivity.
- `continuous_of_isSeparatelyMono_of_isSeparatelyContinuous`,
  `continuous_subtype_of_isSeparatelyMono_of_isSeparatelyContinuous`: separate monotonicity
  together with separate continuity implies joint continuity on finite products of open subsets
  of $\mathbb{R}$.
- `exists_fin_inter_eq_empty_of_iInter_eq_empty`: infinite Helly theorem in $\mathbb{R}^k$
  under a compact finite subintersection.
- `separateContCounterexample`, `isSeparatelyContinuous_separateContCounterexample`,
  `not_continuous_separateContCounterexample`,
  `exists_isSeparatelyContinuous_not_continuous`: sharpness witness $(x, y) \mapsto
  xy / (x^2 + y^2)$ on $(-1, 1)^2$ showing separate continuity without separate monotonicity
  does not imply joint continuity.

## Source correspondence

- `PalPas25-HolMin.tex` (`arXiv:2511.05411v1`):
  - Section 3, proof of `\Thm{Main}` (lines 321–336): finite-intersection compactness reduction
    and infinite Helly step (`exists_fin_inter_eq_empty_of_iInter_eq_empty`), plus
    coordinatewise comparison (`IsSeparatelyMono.le_of_coord_le`,
    `IsSeparatelyMonoOn.le_of_coord_le`).
  - Section 3, proof of `\Thm{cont}` (lines 487–520): separate-to-joint continuity on products
    of open intervals (`continuous_of_isSeparatelyMono_of_isSeparatelyContinuous`,
    `continuous_subtype_of_isSeparatelyMono_of_isSeparatelyContinuous`).
  - Section 3, proofs of `\Cor{Mink}`, `\Cor{Höld}`, and `\Cor{Jens}` (lines 549–626):
    canonical sum, product, and midpoint operations (`posSumMap`, `posProdMap`,
    `intervalMidpointMap`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_05411

open Real

section CoordinatewiseOrder

variable {ι : Type*} {α : ι → Type*} {β : Type*} [∀ j, Preorder (α j)] [Preorder β]

/-- A multivariable map `Φ : (∀ j, α j) → β` is *separately monotone* if it is monotone in each
coordinate when all other coordinates are held fixed. -/
def IsSeparatelyMono (Φ : (∀ j, α j) → β) : Prop :=
  ∀ (x y : ∀ j, α j) (j : ι), (∀ j' ≠ j, x j' = y j') → x j ≤ y j → Φ x ≤ Φ y

lemma isSeparatelyMono_def (Φ : (∀ j, α j) → β) :
    IsSeparatelyMono Φ =
      ∀ (x y : ∀ j, α j) (j : ι), (∀ j' ≠ j, x j' = y j') → x j ≤ y j → Φ x ≤ Φ y := rfl

lemma isSeparatelyMono_iff {Φ : (∀ j, α j) → β} :
    IsSeparatelyMono Φ ↔
      ∀ (x y : ∀ j, α j) (j : ι), (∀ j' ≠ j, x j' = y j') → x j ≤ y j → Φ x ≤ Φ y := Iff.rfl

@[simp, grind =]
lemma isSeparatelyMono_iff_update [DecidableEq ι] {Φ : (∀ j, α j) → β} :
    IsSeparatelyMono Φ ↔ ∀ (x : ∀ j, α j) (j : ι), Monotone fun t ↦ Φ (Function.update x j t) := by
  constructor
  · intro hΦ x j a b hab
    refine hΦ (Function.update x j a) (Function.update x j b) j (fun j' hj' ↦ ?_) ?_
    · simp [Function.update_of_ne hj']
    · simpa using hab
  · intro hΦ x y j hne hle
    have hx : Function.update x j (x j) = x := Function.update_eq_self j x
    have hy : Function.update x j (y j) = y := by
      ext j'
      rcases eq_or_ne j' j with rfl | hj'
      · simp
      · simp [Function.update_of_ne hj', hne j' hj']
    simpa [hx, hy] using hΦ x j hle

/-- Coordinatewise monotonicity in variable `j` via `Function.update`. -/
theorem IsSeparatelyMono.monotone_update [DecidableEq ι] {Φ : (∀ j, α j) → β}
    (hΦ : IsSeparatelyMono Φ) (x : ∀ j, α j) (j : ι) :
    Monotone fun t ↦ Φ (Function.update x j t) :=
  isSeparatelyMono_iff_update.mp hΦ x j

/-- Post-composition of a separately monotone map with a monotone map is separately monotone. -/
theorem IsSeparatelyMono.comp_monotone {γ : Type*} [Preorder γ] {Φ : (∀ j, α j) → β}
    (hΦ : IsSeparatelyMono Φ) {g : β → γ} (hg : Monotone g) :
    IsSeparatelyMono fun x ↦ g (Φ x) :=
  fun x y j hne hle ↦ hg (hΦ x y j hne hle)

/-- A multivariable map `Φ : (∀ j, α j) → β` is *separately strictly monotone* if it is strictly
monotone in each coordinate when all other coordinates are held fixed. -/
def IsSeparatelyStrictMono (Φ : (∀ j, α j) → β) : Prop :=
  ∀ (x y : ∀ j, α j) (j : ι), (∀ j' ≠ j, x j' = y j') → x j < y j → Φ x < Φ y

lemma isSeparatelyStrictMono_def (Φ : (∀ j, α j) → β) :
    IsSeparatelyStrictMono Φ =
      ∀ (x y : ∀ j, α j) (j : ι), (∀ j' ≠ j, x j' = y j') → x j < y j → Φ x < Φ y := rfl

lemma isSeparatelyStrictMono_iff {Φ : (∀ j, α j) → β} :
    IsSeparatelyStrictMono Φ ↔
      ∀ (x y : ∀ j, α j) (j : ι), (∀ j' ≠ j, x j' = y j') → x j < y j → Φ x < Φ y := Iff.rfl

@[simp, grind =]
lemma isSeparatelyStrictMono_iff_update [DecidableEq ι] {Φ : (∀ j, α j) → β} :
    IsSeparatelyStrictMono Φ ↔
      ∀ (x : ∀ j, α j) (j : ι), StrictMono fun t ↦ Φ (Function.update x j t) := by
  constructor
  · intro hΦ x j a b hab
    refine hΦ (Function.update x j a) (Function.update x j b) j (fun j' hj' ↦ ?_) ?_
    · simp [Function.update_of_ne hj']
    · simpa using hab
  · intro hΦ x y j hne hlt
    have hx : Function.update x j (x j) = x := Function.update_eq_self j x
    have hy : Function.update x j (y j) = y := by
      ext j'
      rcases eq_or_ne j' j with rfl | hj'
      · simp
      · simp [Function.update_of_ne hj', hne j' hj']
    simpa [hx, hy] using hΦ x j hlt

/-- Coordinatewise strict monotonicity in variable `j` via `Function.update`. -/
theorem IsSeparatelyStrictMono.strictMono_update [DecidableEq ι] {Φ : (∀ j, α j) → β}
    (hΦ : IsSeparatelyStrictMono Φ) (x : ∀ j, α j) (j : ι) :
    StrictMono fun t ↦ Φ (Function.update x j t) :=
  isSeparatelyStrictMono_iff_update.mp hΦ x j

/-- Post-composition of a separately strictly monotone map with a strictly monotone map is
separately strictly monotone. -/
theorem IsSeparatelyStrictMono.comp_strictMono {γ : Type*} [Preorder γ] {Φ : (∀ j, α j) → β}
    (hΦ : IsSeparatelyStrictMono Φ) {g : β → γ} (hg : StrictMono g) :
    IsSeparatelyStrictMono fun x ↦ g (Φ x) :=
  fun x y j hne hlt ↦ hg (hΦ x y j hne hlt)

/-- On a finite index type, a separately monotone map is monotone with respect to the
coordinatewise order. -/
theorem IsSeparatelyMono.le_of_coord_le [Finite ι] {Φ : (∀ j, α j) → β}
    (hΦ : IsSeparatelyMono Φ) {x y : ∀ j, α j} (hxy : ∀ j, x j ≤ y j) :
    Φ x ≤ Φ y := by
  classical
  cases nonempty_fintype ι
  let z : Finset ι → ∀ j, α j := fun s j ↦ if j ∈ s then y j else x j
  suffices ∀ s : Finset ι, Φ x ≤ Φ (z s) by
    have hz : z Finset.univ = y := by
      ext j
      simp [z]
    simpa [hz] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hz0 : z ∅ = x := by
      ext j
      simp [z]
    simp [hz0]
  | insert j₀ s hj₀ ih =>
    refine ih.trans (hΦ (z s) (z (insert j₀ s)) j₀ (fun j' hj' ↦ ?_) ?_)
    · simp [z, hj']
    · simp [z, hj₀, hxy j₀]

/-- A multivariable map `Ψ : (∀ j, α j) → β` is *separately monotone on* a subset
`s : Set (∀ j, α j)` if it is monotone in each coordinate across points of `s` that agree in all
other coordinates. -/
def IsSeparatelyMonoOn (Ψ : (∀ j, α j) → β) (s : Set (∀ j, α j)) : Prop :=
  ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → ∀ j : ι, (∀ j' ≠ j, u j' = v j') → u j ≤ v j → Ψ u ≤ Ψ v

lemma isSeparatelyMonoOn_def (Ψ : (∀ j, α j) → β) (s : Set (∀ j, α j)) :
    IsSeparatelyMonoOn Ψ s =
      (∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s →
        ∀ j : ι, (∀ j' ≠ j, u j' = v j') → u j ≤ v j → Ψ u ≤ Ψ v) := rfl

lemma isSeparatelyMonoOn_iff {Ψ : (∀ j, α j) → β} {s : Set (∀ j, α j)} :
    IsSeparatelyMonoOn Ψ s ↔
      ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s →
        ∀ j : ι, (∀ j' ≠ j, u j' = v j') → u j ≤ v j → Ψ u ≤ Ψ v := Iff.rfl

@[simp, grind =]
lemma isSeparatelyMonoOn_univ {Ψ : (∀ j, α j) → β} :
    IsSeparatelyMonoOn Ψ Set.univ ↔ IsSeparatelyMono Ψ := by
  simp [isSeparatelyMonoOn_iff, isSeparatelyMono_iff]

@[simp, grind =]
lemma isSeparatelyMonoOn_pi_iff_update [DecidableEq ι] {Ψ : (∀ j, α j) → β}
    {S : ∀ j, Set (α j)} :
    IsSeparatelyMonoOn Ψ (Set.univ.pi S) ↔
      ∀ u ∈ Set.univ.pi S, ∀ j : ι,
        MonotoneOn (fun t ↦ Ψ (Function.update u j t)) (S j) := by
  constructor
  · intro hΨ u hu j a ha b hb hab
    have hua : Function.update u j a ∈ Set.univ.pi S := by
      intro j' _
      rcases eq_or_ne j' j with rfl | hj'
      · simpa using ha
      · simpa [Function.update_of_ne hj'] using hu j' trivial
    have hub : Function.update u j b ∈ Set.univ.pi S := by
      intro j' _
      rcases eq_or_ne j' j with rfl | hj'
      · simpa using hb
      · simpa [Function.update_of_ne hj'] using hu j' trivial
    refine hΨ hua hub j (fun j' hj' ↦ ?_) ?_
    · simp [Function.update_of_ne hj']
    · simpa using hab
  · intro hΨ u hu v hv j hne hle
    have h1 : Function.update u j (u j) = u := Function.update_eq_self j u
    have h2 : Function.update u j (v j) = v := by
      ext j'
      rcases eq_or_ne j' j with rfl | hj'
      · simp
      · simp [Function.update_of_ne hj', hne j' hj']
    simpa [h1, h2] using hΨ u hu j (hu j trivial) (hv j trivial) hle

/-- On a finite product set `Set.univ.pi S`, a separately monotone map is monotone with respect to
coordinatewise comparison. -/
theorem IsSeparatelyMonoOn.le_of_coord_le [Finite ι] {Ψ : (∀ j, α j) → β}
    {S : ∀ j, Set (α j)} (hΨ : IsSeparatelyMonoOn Ψ (Set.univ.pi S))
    {u v : ∀ j, α j} (hu : u ∈ Set.univ.pi S) (hv : v ∈ Set.univ.pi S)
    (huv : ∀ j, u j ≤ v j) :
    Ψ u ≤ Ψ v := by
  let φ : (∀ j, S j) → β := fun x ↦ Ψ fun j ↦ (x j : α j)
  have hφ : IsSeparatelyMono φ := by
    intro x y j hne hle
    refine hΨ (fun i _ ↦ (x i).2) (fun i _ ↦ (y i).2) j (fun j' hj' ↦ ?_) hle
    exact congrArg Subtype.val (hne j' hj')
  exact hφ.le_of_coord_le (x := fun j ↦ ⟨u j, hu j trivial⟩)
    (y := fun j ↦ ⟨v j, hv j trivial⟩) huv

end CoordinatewiseOrder

section StrictToMono

variable {ι : Type*} {α : ι → Type*} {β : Type*} [∀ j, PartialOrder (α j)] [Preorder β]

/-- Every separately strictly monotone map on a product of partial orders is separately
monotone. -/
theorem IsSeparatelyStrictMono.isSeparatelyMono {Φ : (∀ j, α j) → β}
    (hΦ : IsSeparatelyStrictMono Φ) :
    IsSeparatelyMono Φ := by
  intro x y j hne hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact (hΦ x y j hne hlt).le
  · have hxy : x = y := by
      ext j'
      rcases eq_or_ne j' j with rfl | hj'
      · exact heq
      · exact hne j' hj'
    rw [hxy]

end StrictToMono

section CoordinatewiseTopology

/-- A multivariable map `Φ : (∀ j, α j) → β` is *separately lower semicontinuous* if each
single-coordinate slice `t ↦ Φ (Function.update x j t)` is lower semicontinuous. -/
def IsSeparatelyLowerSemicontinuous {ι : Type*} [DecidableEq ι] {α : ι → Type*} {β : Type*}
    [∀ j, TopologicalSpace (α j)] [Preorder β] (Φ : (∀ j, α j) → β) : Prop :=
  ∀ (x : ∀ j, α j) (j : ι), LowerSemicontinuous fun t ↦ Φ (Function.update x j t)

lemma isSeparatelyLowerSemicontinuous_def {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {β : Type*} [∀ j, TopologicalSpace (α j)] [Preorder β] (Φ : (∀ j, α j) → β) :
    IsSeparatelyLowerSemicontinuous Φ =
      ∀ (x : ∀ j, α j) (j : ι), LowerSemicontinuous fun t ↦ Φ (Function.update x j t) := rfl

@[simp, grind =]
lemma isSeparatelyLowerSemicontinuous_iff {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {β : Type*} [∀ j, TopologicalSpace (α j)] [Preorder β] {Φ : (∀ j, α j) → β} :
    IsSeparatelyLowerSemicontinuous Φ ↔
      ∀ (x : ∀ j, α j) (j : ι), LowerSemicontinuous fun t ↦ Φ (Function.update x j t) := Iff.rfl

private lemma continuous_update_coord {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ j, TopologicalSpace (α j)] (x : ∀ j, α j) (j : ι) :
    Continuous fun t : α j ↦ Function.update x j t := by
  refine continuous_pi fun j' ↦ ?_
  rcases eq_or_ne j' j with rfl | hj'
  · simpa using continuous_id'
  · simpa [Function.update_of_ne hj'] using continuous_const

/-- Every jointly lower semicontinuous map on a product space is separately lower
semicontinuous. -/
theorem LowerSemicontinuous.isSeparatelyLowerSemicontinuous {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} {β : Type*} [∀ j, TopologicalSpace (α j)] [Preorder β]
    {Φ : (∀ j, α j) → β} (hΦ : LowerSemicontinuous Φ) :
    IsSeparatelyLowerSemicontinuous Φ :=
  fun x j ↦ hΦ.comp (continuous_update_coord x j)

/-- A multivariable map `Φ : (∀ j, α j) → β` is *separately continuous* if each single-coordinate
slice `t ↦ Φ (Function.update x j t)` is continuous. -/
def IsSeparatelyContinuous {ι : Type*} [DecidableEq ι] {α : ι → Type*} {β : Type*}
    [∀ j, TopologicalSpace (α j)] [TopologicalSpace β] (Φ : (∀ j, α j) → β) : Prop :=
  ∀ (x : ∀ j, α j) (j : ι), Continuous fun t ↦ Φ (Function.update x j t)

lemma isSeparatelyContinuous_def {ι : Type*} [DecidableEq ι] {α : ι → Type*} {β : Type*}
    [∀ j, TopologicalSpace (α j)] [TopologicalSpace β] (Φ : (∀ j, α j) → β) :
    IsSeparatelyContinuous Φ =
      ∀ (x : ∀ j, α j) (j : ι), Continuous fun t ↦ Φ (Function.update x j t) := rfl

@[simp, grind =]
lemma isSeparatelyContinuous_iff {ι : Type*} [DecidableEq ι] {α : ι → Type*} {β : Type*}
    [∀ j, TopologicalSpace (α j)] [TopologicalSpace β] {Φ : (∀ j, α j) → β} :
    IsSeparatelyContinuous Φ ↔
      ∀ (x : ∀ j, α j) (j : ι), Continuous fun t ↦ Φ (Function.update x j t) := Iff.rfl

/-- Every jointly continuous map on a product space is separately continuous. -/
theorem Continuous.isSeparatelyContinuous {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {β : Type*} [∀ j, TopologicalSpace (α j)] [TopologicalSpace β]
    {Φ : (∀ j, α j) → β} (hΦ : Continuous Φ) :
    IsSeparatelyContinuous Φ :=
  fun x j ↦ hΦ.comp (continuous_update_coord x j)

/-- Every separately continuous map into a linearly ordered space with closed initial intervals is
separately lower semicontinuous. -/
theorem IsSeparatelyContinuous.isSeparatelyLowerSemicontinuous {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} {β : Type*} [∀ j, TopologicalSpace (α j)] [TopologicalSpace β]
    [LinearOrder β] [ClosedIicTopology β] {Φ : (∀ j, α j) → β}
    (hΦ : IsSeparatelyContinuous Φ) :
    IsSeparatelyLowerSemicontinuous Φ :=
  fun x j ↦ lowerSemicontinuous_iff_isOpen_preimage.mpr fun _ ↦ isOpen_Ioi.preimage (hΦ x j)

end CoordinatewiseTopology

section CanonicalOperations

/-- Coordinate sum on `(0, ∞)^k` for `0 < k`, taking values in `(0, ∞)`. -/
def posSumMap (k : ℕ) (hk : 0 < k) (x : ∀ _ : Fin k, Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨∑ j : Fin k, (x j : ℝ),
    Finset.sum_pos (fun j _ ↦ (x j).2) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))⟩

lemma posSumMap_def (k : ℕ) (hk : 0 < k) (x : ∀ _ : Fin k, Set.Ioi (0 : ℝ)) :
    posSumMap k hk x =
      ⟨∑ j : Fin k, (x j : ℝ),
        Finset.sum_pos (fun j _ ↦ (x j).2)
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))⟩ := rfl

@[simp, grind =]
lemma coe_posSumMap (k : ℕ) (hk : 0 < k) (x : ∀ _ : Fin k, Set.Ioi (0 : ℝ)) :
    ((posSumMap k hk x : Set.Ioi (0 : ℝ)) : ℝ) = ∑ j : Fin k, (x j : ℝ) := rfl

/-- The positive coordinate sum map `posSumMap k hk` is separately strictly monotone. -/
theorem isSeparatelyStrictMono_posSumMap {k : ℕ} (hk : 0 < k) :
    IsSeparatelyStrictMono (posSumMap k hk) := by
  intro x y j hne hlt
  change (∑ i : Fin k, (x i : ℝ)) < ∑ i : Fin k, (y i : ℝ)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, hlt⟩
  rcases eq_or_ne i j with rfl | hij
  · exact le_of_lt hlt
  · exact le_of_eq (congrArg Subtype.val (hne i hij))

/-- The positive coordinate sum map `posSumMap k hk` is continuous. -/
theorem continuous_posSumMap {k : ℕ} (hk : 0 < k) : Continuous (posSumMap k hk) :=
  Continuous.subtype_mk
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_subtype_val.comp (continuous_apply j)) _

/-- The positive coordinate sum map `posSumMap k hk` is surjective. -/
theorem surjective_posSumMap {k : ℕ} (hk : 0 < k) : Function.Surjective (posSumMap k hk) := by
  intro y
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨fun _ ↦ ⟨(y : ℝ) / k, div_pos y.2 hkR⟩, Subtype.ext ?_⟩
  change (∑ _ : Fin k, (y : ℝ) / k) = (y : ℝ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ (y : ℝ) hkR.ne'

/-- Coordinate product on `(0, ∞)^k`, taking values in `(0, ∞)`. -/
def posProdMap (k : ℕ) (x : ∀ _ : Fin k, Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨∏ j : Fin k, (x j : ℝ), Finset.prod_pos fun j _ ↦ (x j).2⟩

lemma posProdMap_def (k : ℕ) (x : ∀ _ : Fin k, Set.Ioi (0 : ℝ)) :
    posProdMap k x = ⟨∏ j : Fin k, (x j : ℝ), Finset.prod_pos fun j _ ↦ (x j).2⟩ := rfl

@[simp, grind =]
lemma coe_posProdMap (k : ℕ) (x : ∀ _ : Fin k, Set.Ioi (0 : ℝ)) :
    ((posProdMap k x : Set.Ioi (0 : ℝ)) : ℝ) = ∏ j : Fin k, (x j : ℝ) := rfl

/-- The positive coordinate product map `posProdMap k` is separately strictly monotone. -/
theorem isSeparatelyStrictMono_posProdMap (k : ℕ) : IsSeparatelyStrictMono (posProdMap k) := by
  intro x y j hne hlt
  change (∏ i : Fin k, (x i : ℝ)) < ∏ i : Fin k, (y i : ℝ)
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ (x i : ℝ)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ (y i : ℝ)) (Finset.mem_univ j)]
  have herase :
      (∏ i ∈ Finset.univ.erase j, (x i : ℝ)) = ∏ i ∈ Finset.univ.erase j, (y i : ℝ) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact congrArg Subtype.val (hne i (Finset.ne_of_mem_erase hi))
  rw [herase]
  exact mul_lt_mul_of_pos_right hlt (Finset.prod_pos fun i _ ↦ (y i).2)

/-- The positive coordinate product map `posProdMap k` is continuous. -/
theorem continuous_posProdMap (k : ℕ) : Continuous (posProdMap k) :=
  Continuous.subtype_mk
    (continuous_finsetProd Finset.univ fun j _ ↦ continuous_subtype_val.comp (continuous_apply j))
    _

/-- For `0 < k`, the positive coordinate product map `posProdMap k` is surjective. -/
theorem surjective_posProdMap {k : ℕ} (hk : 0 < k) : Function.Surjective (posProdMap k) := by
  intro y
  let j₀ : Fin k := ⟨0, hk⟩
  let x : ∀ _ : Fin k, Set.Ioi (0 : ℝ) := Function.update (fun _ ↦ ⟨1, zero_lt_one⟩) j₀ y
  refine ⟨x, Subtype.ext ?_⟩
  change (∏ j : Fin k, (x j : ℝ)) = (y : ℝ)
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin k ↦ (x j : ℝ)) (Finset.mem_univ j₀)]
  have hx0 : (x j₀ : ℝ) = (y : ℝ) := by simp [x]
  have hrest : (∏ j ∈ Finset.univ.erase j₀, (x j : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp [x, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hx0, hrest, mul_one]

/-- Arithmetic midpoint map `(x₀ + x₁) / 2` on an order-connected subset `I ⊆ ℝ`. -/
noncomputable def intervalMidpointMap {I : Set ℝ} [I.OrdConnected] (x : Fin 2 → I) : I :=
  ⟨((x 0 : ℝ) + (x 1 : ℝ)) / 2, by
    rcases le_total (x 0 : ℝ) (x 1 : ℝ) with hle | hle
    · exact Set.OrdConnected.out' (x 0).2 (x 1).2 ⟨by linarith, by linarith⟩
    · exact Set.OrdConnected.out' (x 1).2 (x 0).2 ⟨by linarith, by linarith⟩⟩

lemma intervalMidpointMap_def {I : Set ℝ} [I.OrdConnected] (x : Fin 2 → I) :
    ((intervalMidpointMap x : I) : ℝ) = ((x 0 : ℝ) + (x 1 : ℝ)) / 2 := rfl

@[simp, grind =]
lemma coe_intervalMidpointMap {I : Set ℝ} [I.OrdConnected] (x : Fin 2 → I) :
    ((intervalMidpointMap x : I) : ℝ) = ((x 0 : ℝ) + (x 1 : ℝ)) / 2 := rfl

/-- The midpoint map on an order-connected subset `I ⊆ ℝ` is separately strictly monotone. -/
theorem isSeparatelyStrictMono_intervalMidpointMap {I : Set ℝ} [I.OrdConnected] :
    IsSeparatelyStrictMono (intervalMidpointMap (I := I)) := by
  intro x y j hne hlt
  change (((x 0 : ℝ) + (x 1 : ℝ)) / 2) < ((y 0 : ℝ) + (y 1 : ℝ)) / 2
  fin_cases j
  · have h1 : (x 1 : ℝ) = (y 1 : ℝ) := congrArg Subtype.val (hne 1 (by decide))
    have h0 : (x 0 : ℝ) < (y 0 : ℝ) := hlt
    linarith
  · have h0 : (x 0 : ℝ) = (y 0 : ℝ) := congrArg Subtype.val (hne 0 (by decide))
    have h1 : (x 1 : ℝ) < (y 1 : ℝ) := hlt
    linarith

/-- The midpoint map on an order-connected subset `I ⊆ ℝ` is continuous. -/
theorem continuous_intervalMidpointMap {I : Set ℝ} [I.OrdConnected] :
    Continuous (intervalMidpointMap (I := I)) :=
  Continuous.subtype_mk
    (((continuous_subtype_val.comp (continuous_apply 0)).add
      (continuous_subtype_val.comp (continuous_apply 1))).div_const 2) _

/-- The midpoint map on an order-connected subset `I ⊆ ℝ` is surjective. -/
theorem surjective_intervalMidpointMap {I : Set ℝ} [I.OrdConnected] :
    Function.Surjective (intervalMidpointMap (I := I)) := by
  intro y
  refine ⟨fun _ ↦ y, Subtype.ext ?_⟩
  change (((y : ℝ) + (y : ℝ)) / 2) = (y : ℝ)
  ring

end CanonicalOperations

section SeparateToJointContinuity

private lemma exists_shift_of_isSeparatelyContinuous {k : ℕ} {I : Fin k → Set ℝ}
    (hI : ∀ j, IsOpen (I j)) {ψ : (∀ j : Fin k, I j) → ℝ} (hcont : IsSeparatelyContinuous ψ)
    (p : ∀ j : Fin k, I j) {dir : ℝ} (hdir : |dir| = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ {m : ℕ}, m ≤ k →
      ∃ z : ∀ j : Fin k, I j,
        (∀ j : Fin k, j.1 < m → ∃ s > 0, (z j : ℝ) = (p j : ℝ) + dir * s) ∧
        (∀ j : Fin k, m ≤ j.1 → z j = p j) ∧
        ψ z - ψ p ≤ (m : ℝ) * δ
  | 0, _ =>
    ⟨p, fun j hj ↦ absurd hj (Nat.not_lt_zero j.1), fun _ _ ↦ rfl, by simp⟩
  | m + 1, hm => by
    obtain ⟨z, hlt, hge, hval⟩ :=
      exists_shift_of_isSeparatelyContinuous hI hcont p hdir hδ (Nat.le_of_succ_le hm)
    let ℓ : Fin k := ⟨m, hm⟩
    have hzℓ : z ℓ = p ℓ := hge ℓ le_rfl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hI ℓ) (p ℓ).1 (p ℓ).2
    have hg : ContinuousAt (fun t : I ℓ ↦ ψ (Function.update z ℓ t)) (p ℓ) :=
      (hcont z ℓ).continuousAt
    obtain ⟨η, hη, hdist⟩ := Metric.continuousAt_iff.mp hg δ hδ
    let s : ℝ := min r η / 2
    have hs_pos : 0 < s := half_pos (lt_min hr hη)
    have hs_lt_r : s < r := (half_lt_self (lt_min hr hη)).trans_le (min_le_left r η)
    have hs_lt_η : s < η := (half_lt_self (lt_min hr hη)).trans_le (min_le_right r η)
    have hmem : (p ℓ : ℝ) + dir * s ∈ I ℓ := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, hdir, one_mul,
        abs_of_pos hs_pos]
      exact hs_lt_r
    let t' : I ℓ := ⟨(p ℓ : ℝ) + dir * s, hmem⟩
    have ht'_dist : dist t' (p ℓ) < η := by
      change |(p ℓ : ℝ) + dir * s - (p ℓ : ℝ)| < η
      rw [add_sub_cancel_left, abs_mul, hdir, one_mul, abs_of_pos hs_pos]
      exact hs_lt_η
    have hstep : ψ (Function.update z ℓ t') - ψ z < δ := by
      have hd := hdist ht'_dist
      have hupd : Function.update z ℓ (p ℓ) = z := by
        rw [← hzℓ, Function.update_eq_self]
      rw [hupd, Real.dist_eq] at hd
      exact (le_abs_self _).trans_lt hd
    refine ⟨Function.update z ℓ t', ?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjeq
      · have hjℓ : j ≠ ℓ := fun h ↦ hjm.ne (congrArg Fin.val h)
        simpa [Function.update_of_ne hjℓ] using hlt j hjm
      · have hjℓ : j = ℓ := Fin.ext hjeq
        subst hjℓ
        exact ⟨s, hs_pos, by simp [t']⟩
    · intro j hj
      have hjℓ : j ≠ ℓ := fun h ↦ by
        have hval_eq : j.1 = m := congrArg Fin.val h
        omega
      rw [Function.update_of_ne hjℓ]
      exact hge j (Nat.le_of_succ_le hj)
    · push_cast
      linarith

/-- On a finite product of open subsets of `ℝ`, every separately monotone and separately
continuous real-valued function is jointly continuous. -/
theorem continuous_of_isSeparatelyMono_of_isSeparatelyContinuous
    {k : ℕ} {I : Fin k → Set ℝ} (hI : ∀ j, IsOpen (I j))
    {φ : (∀ j : Fin k, I j) → ℝ}
    (hmono : IsSeparatelyMono φ) (hcont : IsSeparatelyContinuous φ) :
    Continuous φ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact continuous_of_discreteTopology
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hδ : 0 < ε / (2 * k) := div_pos hε (mul_pos two_pos hkR)
  obtain ⟨qPos, hqPos_gt, _, hqPos_val⟩ :=
    exists_shift_of_isSeparatelyContinuous hI hcont p (dir := 1) (by norm_num) hδ le_rfl
  have hcont_neg : IsSeparatelyContinuous (fun x ↦ -φ x) := fun x j ↦ (hcont x j).neg
  obtain ⟨qNeg, hqNeg_lt, _, hqNeg_val⟩ :=
    exists_shift_of_isSeparatelyContinuous hI hcont_neg p (dir := -1) (by norm_num) hδ le_rfl
  have hmid : (k : ℝ) * (ε / (2 * k)) = ε / 2 := by
    field_simp [hkR.ne']
  have hPos_bound : φ qPos < φ p + ε := by
    rw [hmid] at hqPos_val
    linarith
  have hNeg_bound : φ p - ε < φ qNeg := by
    rw [hmid] at hqNeg_val
    linarith
  let U : Set (∀ j : Fin k, I j) := Set.univ.pi fun j ↦ Set.Ioo (qNeg j) (qPos j)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun j _ ↦ isOpen_Ioo
  have hpU : p ∈ U := by
    intro j _
    obtain ⟨sPos, hsPos, heqPos⟩ := hqPos_gt j j.2
    obtain ⟨sNeg, hsNeg, heqNeg⟩ := hqNeg_lt j j.2
    refine ⟨?_, ?_⟩
    · change (qNeg j : ℝ) < (p j : ℝ)
      linarith
    · change (p j : ℝ) < (qPos j : ℝ)
      linarith
  refine Filter.mem_of_superset (hU_open.mem_nhds hpU) fun x hx ↦ ?_
  have hle_low : φ qNeg ≤ φ x :=
    hmono.le_of_coord_le fun j ↦ (hx j trivial).1.le
  have hle_high : φ x ≤ φ qPos :=
    hmono.le_of_coord_le fun j ↦ (hx j trivial).2.le
  change dist (φ x) (φ p) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Subtype-codomain corollary of `continuous_of_isSeparatelyMono_of_isSeparatelyContinuous`: on a
finite product of open subsets of `ℝ`, every separately monotone and separately continuous map
into `I₀ : Set ℝ` is jointly continuous. -/
theorem continuous_subtype_of_isSeparatelyMono_of_isSeparatelyContinuous
    {k : ℕ} {I : Fin k → Set ℝ} {I₀ : Set ℝ} (hI : ∀ j, IsOpen (I j))
    {φ : (∀ j : Fin k, I j) → I₀}
    (hmono : IsSeparatelyMono φ) (hcont : IsSeparatelyContinuous φ) :
    Continuous φ := by
  have hval : Continuous (fun x ↦ (φ x : ℝ)) :=
    continuous_of_isSeparatelyMono_of_isSeparatelyContinuous hI
      (hmono.comp_monotone fun _ _ h ↦ h)
      (fun x j ↦ continuous_subtype_val.comp (hcont x j))
  exact Continuous.subtype_mk hval fun x ↦ (φ x).2

end SeparateToJointContinuity

section InfiniteHelly

/-- Infinite Helly theorem in `ℝ^k` under a compact finite subintersection: if `{H x | x : α}` is
a nonempty-indexed family of closed convex subsets of `ℝ^k` such that some finite subintersection
is compact and `⋂ x, H x = ∅`, then already `k + 1` members have empty intersection. -/
theorem exists_fin_inter_eq_empty_of_iInter_eq_empty {α : Type*} [Nonempty α] {k : ℕ}
    {H : α → Set (Fin k → ℝ)} (hclosed : ∀ x, IsClosed (H x))
    (hconv : ∀ x, Convex ℝ (H x)) (hcomp : ∃ s₀ : Finset α, IsCompact (⋂ x ∈ s₀, H x))
    (hempty : (⋂ x : α, H x) = ∅) :
    ∃ x : Fin (k + 1) → α, (⋂ i : Fin (k + 1), H (x i)) = ∅ := by
  classical
  by_contra h
  push Not at h
  have hsmall : ∀ J : Finset α, J.card ≤ k + 1 → (⋂ a ∈ J, H a).Nonempty := by
    intro J hJ
    let a₀ : α := Classical.arbitrary α
    let e : Fin J.card ≃ J := J.equivFin.symm
    let x : Fin (k + 1) → α := fun i ↦ if hi : i.1 < J.card then (e ⟨i.1, hi⟩ : α) else a₀
    obtain ⟨p, hp⟩ := h x
    refine ⟨p, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
    let j : Fin J.card := e.symm ⟨a, ha⟩
    let i : Fin (k + 1) := ⟨j.1, lt_of_lt_of_le j.2 hJ⟩
    have hx_eq : x i = a := by
      have hj : i.1 < J.card := j.2
      simp only [x, hj, ↓reduceDIte]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
    exact hx_eq ▸ Set.mem_iInter.mp hp i
  have hfin : ∀ s : Finset α, (⋂ a ∈ s, H a).Nonempty := by
    intro s
    refine Convex.helly_theorem' (𝕜 := ℝ) (fun a _ ↦ hconv a) fun J _ hJ ↦ ?_
    rw [Module.finrank_fin_fun] at hJ
    exact hsmall J hJ
  obtain ⟨s₀, hs₀⟩ := hcomp
  have hnonempty : ((⋂ a ∈ s₀, H a) ∩ ⋂ a : α, H a).Nonempty := by
    refine hs₀.inter_iInter_nonempty H hclosed fun s ↦ ?_
    obtain ⟨p, hp⟩ := hfin (s₀ ∪ s)
    refine ⟨p, ?_, ?_⟩
    · exact Set.mem_iInter₂.mpr fun a ha ↦
        Set.mem_iInter₂.mp hp a (Finset.mem_union_left s ha)
    · exact Set.mem_iInter₂.mpr fun a ha ↦
        Set.mem_iInter₂.mp hp a (Finset.mem_union_right s₀ ha)
  rw [hempty, Set.inter_empty] at hnonempty
  exact Set.not_nonempty_empty hnonempty

end InfiniteHelly

section NonVacuityCounterexample

/-- Classical benchmark map `(x, y) ↦ x y / (x^2 + y^2)` on `(-1, 1)^2` (taking value `0` at
`(0, 0)`), showing that separate continuity alone does not imply joint continuity without
separate monotonicity. -/
noncomputable def separateContCounterexample (x : ∀ _ : Fin 2, Set.Ioo (-1 : ℝ) 1) : ℝ :=
  ((x 0 : ℝ) * (x 1 : ℝ)) / ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)

lemma separateContCounterexample_def (x : ∀ _ : Fin 2, Set.Ioo (-1 : ℝ) 1) :
    separateContCounterexample x =
      ((x 0 : ℝ) * (x 1 : ℝ)) / ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) := rfl

@[simp, grind =]
lemma separateContCounterexample_apply (x : ∀ _ : Fin 2, Set.Ioo (-1 : ℝ) 1) :
    separateContCounterexample x =
      ((x 0 : ℝ) * (x 1 : ℝ)) / ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) := rfl

/-- The map `(x, y) ↦ x y / (x^2 + y^2)` on `(-1, 1)^2` is separately continuous. -/
theorem isSeparatelyContinuous_separateContCounterexample :
    IsSeparatelyContinuous separateContCounterexample := by
  intro x j
  fin_cases j
  · change Continuous fun t : Set.Ioo (-1 : ℝ) 1 ↦
      separateContCounterexample (Function.update x 0 t)
    rcases eq_or_ne (x 1 : ℝ) 0 with h1 | h1
    · refine continuous_const (y := (0 : ℝ)).congr fun t ↦ ?_
      simp [separateContCounterexample_apply, h1]
    · refine (Continuous.div (continuous_subtype_val.mul (continuous_const (y := (x 1 : ℝ))))
          ((continuous_subtype_val.pow 2).add (continuous_const (y := (x 1 : ℝ) ^ 2))) fun t ↦
            ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))).congr
        fun t ↦ ?_
      simp [separateContCounterexample_apply]
  · change Continuous fun t : Set.Ioo (-1 : ℝ) 1 ↦
      separateContCounterexample (Function.update x 1 t)
    rcases eq_or_ne (x 0 : ℝ) 0 with h0 | h0
    · refine continuous_const (y := (0 : ℝ)).congr fun t ↦ ?_
      simp [separateContCounterexample_apply, h0]
    · refine (Continuous.div ((continuous_const (y := (x 0 : ℝ))).mul continuous_subtype_val)
          ((continuous_const (y := (x 0 : ℝ) ^ 2)).add (continuous_subtype_val.pow 2)) fun t ↦
            ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))).congr
        fun t ↦ ?_
      simp [separateContCounterexample_apply]

/-- The map `(x, y) ↦ x y / (x^2 + y^2)` on `(-1, 1)^2` is not jointly continuous. -/
theorem not_continuous_separateContCounterexample :
    ¬ Continuous separateContCounterexample := by
  intro hc
  let t₀ : Set.Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hdiag : ContinuousAt (fun t : Set.Ioo (-1 : ℝ) 1 ↦
      separateContCounterexample fun _ ↦ t) t₀ :=
    (hc.comp (continuous_pi fun _ ↦ continuous_id')).continuousAt
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hdiag (1 / 2) (by norm_num)
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr_lt_one : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let t₁ : Set.Ioo (-1 : ℝ) 1 := ⟨r, by linarith, hr_lt_one⟩
  have ht₁_dist : dist t₁ t₀ < δ := by
    change |r - 0| < δ
    rw [sub_zero, abs_of_pos hr_pos]
    exact hr_lt_δ
  have hval := hdist ht₁_dist
  have hg1 : separateContCounterexample (fun _ ↦ t₁) = 1 / 2 := by
    simp only [separateContCounterexample_apply, t₁]
    field_simp [hr_pos.ne']
    ring
  have hg0 : separateContCounterexample (fun _ ↦ t₀) = 0 := by
    simp [t₀]
  rw [hg1, hg0, Real.dist_eq, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hval
  exact lt_irrefl (1 / 2 : ℝ) hval

/-- The map `(x, y) ↦ x y / (x^2 + y^2)` on `(-1, 1)^2` is not separately monotone. -/
theorem not_isSeparatelyMono_separateContCounterexample :
    ¬ IsSeparatelyMono separateContCounterexample := by
  intro hmono
  exact not_continuous_separateContCounterexample
    (continuous_of_isSeparatelyMono_of_isSeparatelyContinuous (fun _ ↦ isOpen_Ioo) hmono
      isSeparatelyContinuous_separateContCounterexample)

/-- Sharpness of `continuous_of_isSeparatelyMono_of_isSeparatelyContinuous`: there exists a
real-valued function on `(-1, 1)^2` that is separately continuous yet not jointly continuous. -/
theorem exists_isSeparatelyContinuous_not_continuous :
    ∃ φ : (∀ _ : Fin 2, Set.Ioo (-1 : ℝ) 1) → ℝ,
      IsSeparatelyContinuous φ ∧ ¬ Continuous φ :=
  ⟨separateContCounterexample, isSeparatelyContinuous_separateContCounterexample,
    not_continuous_separateContCounterexample⟩

end NonVacuityCounterexample

end Papers.arxiv_2511_05411
