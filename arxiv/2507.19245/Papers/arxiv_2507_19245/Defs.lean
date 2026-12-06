module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, Taylan Alpay,
   "Transfinite Fixed Points in Alpay Algebra as Ordinal Game Equilibria in Dependent Type
   Theory", arXiv:2507.19245, https://arxiv.org/abs/2507.19245. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Family
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Core Definitions for Transfinite Fixed Points and Ordinal Game Equilibria

This module defines the core mathematical notions from Sections 2–4 of
*Transfinite Fixed Points in Alpay Algebra as Ordinal Game Equilibria in Dependent Type Theory*
(`arXiv:2507.19245`, `main.tex`), built directly on canonical `Mathlib` carriers (`Ordinal`,
`WellFounded`, `Function.IsFixedPt`, `ChainCompletePartialOrder`, `CompleteLattice`,
`TopologicalSpace`, and `Filter.Tendsto`).

## Main definitions

* `Papers.arxiv_2507_19245.IsProgressive`: well-founded progressivity of `phi : State → State`
  with respect to a measure `μ : State → M` and relation `r` (`main.tex:223, 237`).
* `Papers.arxiv_2507_19245.IsPairwiseContractive`: strict pairwise discrepancy reduction
  `r (d (phi x) (phi y)) (d x y)` for `x ≠ y` (`main.tex:105, 136, 139, 227`).
* `Papers.arxiv_2507_19245.IsOrdinalIter`, `Papers.arxiv_2507_19245.IsEventualLimitAt`,
  `Papers.arxiv_2507_19245.IsStableIter`: ordinal-indexed iteration laws and the accumulation
  predicate `Stable(x)` (`main.tex:103, 214-221`).
* `Papers.arxiv_2507_19245.discreteTransfiniteIter`,
  `Papers.arxiv_2507_19245.latticeTransfiniteIter`,
  `Papers.arxiv_2507_19245.cpoTransfiniteIter`,
  `Papers.arxiv_2507_19245.topologicalTransfiniteIter`: transfinite ordinal iterations in
  discrete, complete-lattice, chain-complete, and topological settings (`main.tex:103, 214-219`).
* `Papers.arxiv_2507_19245.TreeOrd`: Church/Brouwer inductive tree ordinals (`main.tex:212`)
  with structural order `TreeOrd.LT` and ordinal interpretation `TreeOrd.toOrdinal`.
* `Papers.arxiv_2507_19245.IsSemanticEquilibrium`,
  `Papers.arxiv_2507_19245.IsTwoPlayerEquilibrium`,
  `Papers.arxiv_2507_19245.IsCompleteSemanticEquilibrium`,
  `Papers.arxiv_2507_19245.subgameEquilibrium`,
  `Papers.arxiv_2507_19245.reducedGlobalOp`: single-agent, two-player best-response, and nested
  multi-layer semantic game equilibrium notions (`main.tex:131, 135-137, 229`).
-/

public section

namespace Papers.arxiv_2507_19245

universe u v w

section ProgressivityAndContraction

variable {State : Type u} {M : Type v}

/-- A transformation `phi : State → State` is *progressive* with respect to a relation
`r : M → M → Prop` and measure `μ : State → M` if every non-fixed step strictly improves the
measure: `phi x ≠ x → r (μ (phi x)) (μ x)`. When `WellFounded r`, this formalizes the condition
of having no infinite strictly descending sequence under `μ` (`main.tex:223, 237`). -/
@[nolint defsWithUnderscore]
def IsProgressive (phi : State → State) (r : M → M → Prop) (μ : State → M) : Prop :=
  ∀ x : State, phi x ≠ x → r (μ (phi x)) (μ x)

/-- Characterization of `IsProgressive` by its defining implication. -/
theorem isProgressive_iff {phi : State → State} {r : M → M → Prop} {μ : State → M} :
    IsProgressive phi r μ ↔ ∀ x : State, phi x ≠ x → r (μ (phi x)) (μ x) :=
  Iff.rfl

/-- Application lemma for `IsProgressive`. -/
theorem IsProgressive.step {phi : State → State} {r : M → M → Prop} {μ : State → M}
    (h : IsProgressive phi r μ) {x : State} (hx : phi x ≠ x) : r (μ (phi x)) (μ x) :=
  h x hx

/-- A transformation `phi : State → State` is *pairwise contractive* with respect to a binary
discrepancy `d : State → State → M` and relation `r : M → M → Prop` if `r (d (phi x) (phi y))
(d x y)` whenever `x ≠ y` (`main.tex:105, 136, 139, 227`). -/
@[nolint defsWithUnderscore]
def IsPairwiseContractive (phi : State → State) (r : M → M → Prop)
    (d : State → State → M) : Prop :=
  ∀ x y : State, x ≠ y → r (d (phi x) (phi y)) (d x y)

/-- Characterization of `IsPairwiseContractive` by its defining implication. -/
theorem isPairwiseContractive_iff {phi : State → State} {r : M → M → Prop}
    {d : State → State → M} :
    IsPairwiseContractive phi r d ↔ ∀ x y : State, x ≠ y → r (d (phi x) (phi y)) (d x y) :=
  Iff.rfl

/-- Application lemma for `IsPairwiseContractive`. -/
theorem IsPairwiseContractive.step {phi : State → State} {r : M → M → Prop}
    {d : State → State → M} (h : IsPairwiseContractive phi r d) {x y : State} (hxy : x ≠ y) :
    r (d (phi x) (phi y)) (d x y) :=
  h x y hxy

/-- Every pairwise contractive transformation is progressive under the induced one-step
discrepancy `fun x ↦ d x (phi x)`. -/
theorem IsPairwiseContractive.isProgressive {phi : State → State} {r : M → M → Prop}
    {d : State → State → M} (h : IsPairwiseContractive phi r d) :
    IsProgressive phi r (fun x ↦ d x (phi x)) := by
  intro x hx
  exact h x (phi x) hx.symm

/-- A pairwise contractive transformation with respect to an irreflexive relation has at most one
fixed point. -/
theorem IsPairwiseContractive.fixedPoint_unique {phi : State → State} {r : M → M → Prop}
    {d : State → State → M} (hirr : Std.Irrefl r) (h : IsPairwiseContractive phi r d)
    {x y : State} (hx : Function.IsFixedPt phi x) (hy : Function.IsFixedPt phi y) :
    x = y := by
  by_contra hxy
  have hlt := h x y hxy
  rw [hx.eq, hy.eq] at hlt
  exact hirr.irrefl (d x y) hlt

end ProgressivityAndContraction

section OrdinalIteration

/-- An ordinal-indexed family `X : Ordinal.{u} → State` is an *ordinal iteration* of `phi` from
initial state `x₀` if `X 0 = x₀` and `X (α + 1) = phi (X α)` for every ordinal `α`
(`main.tex:103, 214-219`). -/
@[nolint defsWithUnderscore]
def IsOrdinalIter {State : Type*} (phi : State → State) (x₀ : State)
    (X : Ordinal.{u} → State) : Prop :=
  X 0 = x₀ ∧ ∀ α : Ordinal.{u}, X (α + 1) = phi (X α)

/-- Characterization of `IsOrdinalIter`. -/
theorem isOrdinalIter_iff {State : Type*} {phi : State → State} {x₀ : State}
    {X : Ordinal.{u} → State} :
    IsOrdinalIter phi x₀ X ↔ X 0 = x₀ ∧ ∀ α : Ordinal.{u}, X (α + 1) = phi (X α) :=
  Iff.rfl

/-- Base-case projection for `IsOrdinalIter`. -/
theorem IsOrdinalIter.zero {State : Type*} {phi : State → State} {x₀ : State}
    {X : Ordinal.{u} → State} (h : IsOrdinalIter phi x₀ X) : X 0 = x₀ :=
  h.1

/-- Successor-step projection for `IsOrdinalIter`. -/
theorem IsOrdinalIter.add_one {State : Type*} {phi : State → State} {x₀ : State}
    {X : Ordinal.{u} → State} (h : IsOrdinalIter phi x₀ X) (α : Ordinal.{u}) :
    X (α + 1) = phi (X α) :=
  h.2 α

/-- On finite ordinals `n : ℕ`, any ordinal iteration agrees with the standard `n`-fold iterate
`phi^[n] x₀`. -/
theorem IsOrdinalIter.natCast {State : Type*} {phi : State → State} {x₀ : State}
    {X : Ordinal.{u} → State} (h : IsOrdinalIter phi x₀ X) (n : ℕ) :
    X (n : Ordinal.{u}) = phi^[n] x₀ := by
  induction n with
  | zero =>
    simpa using h.zero
  | succ n ih =>
    rw [Nat.cast_succ, h.add_one, ih, Function.iterate_succ_apply']

/-- Eventual-constancy limit compatibility of `X` at a limit ordinal `o`: if `X` is eventually
constant equal to `x` below `o`, then `X o = x`. -/
@[nolint defsWithUnderscore]
def IsEventualLimitAt {State : Type*} (X : Ordinal.{u} → State) (o : Ordinal.{u}) : Prop :=
  ∀ x : State, (∃ β < o, ∀ γ, β ≤ γ → γ < o → X γ = x) → X o = x

/-- Application lemma for `IsEventualLimitAt`. -/
theorem IsEventualLimitAt.eq {State : Type*} {X : Ordinal.{u} → State} {o : Ordinal.{u}}
    (h : IsEventualLimitAt X o) {x : State} (hx : ∃ β < o, ∀ γ, β ≤ γ → γ < o → X γ = x) :
    X o = x :=
  h x hx

/-- Accumulation / stabilization predicate `Stable(x)` from Section 4 (`main.tex:221`):
`∃ Ω, ∀ β ≥ Ω, X β = x`. -/
@[nolint defsWithUnderscore]
def IsStableIter {State : Type*} (X : Ordinal.{u} → State) (x : State) : Prop :=
  ∃ Ω : Ordinal.{u}, ∀ β : Ordinal.{u}, Ω ≤ β → X β = x

/-- Characterization of `IsStableIter`. -/
theorem isStableIter_iff {State : Type*} {X : Ordinal.{u} → State} {x : State} :
    IsStableIter X x ↔ ∃ Ω : Ordinal.{u}, ∀ β : Ordinal.{u}, Ω ≤ β → X β = x :=
  Iff.rfl

/-- Uniqueness of the eventual-constant limit value below a limit ordinal `o`. -/
private theorem eventual_limit_unique {State : Type*} {o : Ordinal.{u}}
    {f : ∀ β < o, State} {x y : State}
    (hx : ∃ β < o, ∀ γ (hγ : γ < o), β ≤ γ → f γ hγ = x)
    (hy : ∃ β' < o, ∀ γ (hγ : γ < o), β' ≤ γ → f γ hγ = y) : x = y := by
  obtain ⟨β, hβ, hfx⟩ := hx
  obtain ⟨β', hβ', hfy⟩ := hy
  have hmax : max β β' < o := max_lt hβ hβ'
  rw [← hfx (max β β') hmax (le_max_left β β'), hfy (max β β') hmax (le_max_right β β')]

/-- Discrete transfinite iteration of `phi : State → State` from `x₀ : State` indexed by
`Ordinal.{u}`: applies `phi` at successors and takes the unique eventual-constant limit at limit
ordinals whenever one exists (`main.tex:103, 214-219`). -/
@[nolint defsWithUnderscore]
noncomputable def discreteTransfiniteIter {State : Type*} (phi : State → State) (x₀ : State)
    (o : Ordinal.{u}) : State := by
  classical
  exact Ordinal.limitRecOn o x₀ (fun _ prev ↦ phi prev) (fun o _ prev ↦
    if h : ∃ x : State, ∃ β < o, ∀ γ (hγ : γ < o), β ≤ γ → prev γ hγ = x then
      Classical.choose h
    else x₀)

/-- Base equation for `discreteTransfiniteIter`. -/
@[simp]
theorem discreteTransfiniteIter_zero {State : Type*} (phi : State → State) (x₀ : State) :
    discreteTransfiniteIter phi x₀ (0 : Ordinal.{u}) = x₀ := by
  classical
  simp [discreteTransfiniteIter]

/-- Successor equation for `discreteTransfiniteIter`. -/
@[simp]
theorem discreteTransfiniteIter_add_one {State : Type*} (phi : State → State) (x₀ : State)
    (α : Ordinal.{u}) :
    discreteTransfiniteIter phi x₀ (α + 1) = phi (discreteTransfiniteIter phi x₀ α) := by
  classical
  simp [discreteTransfiniteIter]

/-- `discreteTransfiniteIter` satisfies the ordinal iteration equations. -/
theorem discreteTransfiniteIter_isOrdinalIter {State : Type*} (phi : State → State) (x₀ : State) :
    IsOrdinalIter phi x₀ (discreteTransfiniteIter.{u} phi x₀) :=
  ⟨discreteTransfiniteIter_zero phi x₀, discreteTransfiniteIter_add_one phi x₀⟩

/-- On finite ordinals, `discreteTransfiniteIter` matches `phi^[n] x₀`. -/
@[simp]
theorem discreteTransfiniteIter_natCast {State : Type*} (phi : State → State) (x₀ : State)
    (n : ℕ) :
    discreteTransfiniteIter phi x₀ (n : Ordinal.{u}) = phi^[n] x₀ :=
  (discreteTransfiniteIter_isOrdinalIter phi x₀).natCast n

/-- At every limit ordinal `o`, if `discreteTransfiniteIter` is eventually constant below `o`,
its value at `o` equals that eventual limit. -/
theorem discreteTransfiniteIter_isEventualLimitAt {State : Type*} (phi : State → State)
    (x₀ : State) {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    IsEventualLimitAt (discreteTransfiniteIter.{u} phi x₀) o := by
  classical
  intro x ⟨β, hβ, hx⟩
  have hex : ∃ y : State, ∃ β' < o, ∀ γ (hγ : γ < o), β' ≤ γ →
      discreteTransfiniteIter phi x₀ γ = y :=
    ⟨x, β, hβ, fun γ hγ hle ↦ hx γ hle hγ⟩
  have hlim : discreteTransfiniteIter phi x₀ o = Classical.choose hex := by
    conv_lhs => unfold discreteTransfiniteIter
    rw [Ordinal.limitRecOn_limit _ _ _ _ ho]
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hlim]
  exact eventual_limit_unique (Classical.choose_spec hex)
    ⟨β, hβ, fun γ hγ hle ↦ hx γ hle hγ⟩

/-- Order-theoretic transfinite iteration on a `CompleteLattice`, taking `⨆ β : Set.Iio o, X β`
at limit ordinals (`main.tex:103, 105`). -/
@[nolint defsWithUnderscore]
noncomputable def latticeTransfiniteIter {State : Type*} [CompleteLattice State]
    (phi : State → State) (x₀ : State) (o : Ordinal.{u}) : State :=
  Ordinal.limitRecOn o x₀ (fun _ prev ↦ phi prev)
    (fun o _ prev ↦ ⨆ β : Set.Iio o, prev β.1 β.2)

/-- Base equation for `latticeTransfiniteIter`. -/
@[simp]
theorem latticeTransfiniteIter_zero {State : Type*} [CompleteLattice State]
    (phi : State → State) (x₀ : State) :
    latticeTransfiniteIter phi x₀ (0 : Ordinal.{u}) = x₀ := by
  simp [latticeTransfiniteIter]

/-- Successor equation for `latticeTransfiniteIter`. -/
@[simp]
theorem latticeTransfiniteIter_add_one {State : Type*} [CompleteLattice State]
    (phi : State → State) (x₀ : State) (α : Ordinal.{u}) :
    latticeTransfiniteIter phi x₀ (α + 1) = phi (latticeTransfiniteIter phi x₀ α) := by
  simp [latticeTransfiniteIter]

/-- Limit equation for `latticeTransfiniteIter`. -/
theorem latticeTransfiniteIter_limit {State : Type*} [CompleteLattice State]
    (phi : State → State) (x₀ : State) {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    latticeTransfiniteIter phi x₀ o =
      ⨆ β : Set.Iio o, latticeTransfiniteIter phi x₀ β.1 := by
  unfold latticeTransfiniteIter
  rw [Ordinal.limitRecOn_limit _ _ _ _ ho]

/-- `latticeTransfiniteIter` satisfies the ordinal iteration equations. -/
theorem latticeTransfiniteIter_isOrdinalIter {State : Type*} [CompleteLattice State]
    (phi : State → State) (x₀ : State) :
    IsOrdinalIter phi x₀ (latticeTransfiniteIter.{u} phi x₀) :=
  ⟨latticeTransfiniteIter_zero phi x₀, latticeTransfiniteIter_add_one phi x₀⟩

/-- Chain-complete transfinite iteration on a `ChainCompletePartialOrder`, taking `cSup` of the
preceding chain at limit ordinals whenever `{ X β | β < o }` is a nonempty chain
(`main.tex:103, 105`). -/
@[nolint defsWithUnderscore]
noncomputable def cpoTransfiniteIter {State : Type*} [ChainCompletePartialOrder State]
    (phi : State → State) (x₀ : State) (o : Ordinal.{u}) : State := by
  classical
  exact Ordinal.limitRecOn o x₀ (fun _ prev ↦ phi prev) (fun o _ prev ↦
    let s : Set State := Set.range (fun β : Set.Iio o ↦ prev β.1 β.2)
    if h : s.Nonempty ∧ IsChain (· ≤ ·) s then
      ChainCompletePartialOrder.cSup ⟨s, h.1, h.2⟩
    else x₀)

/-- Base equation for `cpoTransfiniteIter`. -/
@[simp]
theorem cpoTransfiniteIter_zero {State : Type*} [ChainCompletePartialOrder State]
    (phi : State → State) (x₀ : State) :
    cpoTransfiniteIter phi x₀ (0 : Ordinal.{u}) = x₀ := by
  classical
  simp [cpoTransfiniteIter]

/-- Successor equation for `cpoTransfiniteIter`. -/
@[simp]
theorem cpoTransfiniteIter_add_one {State : Type*} [ChainCompletePartialOrder State]
    (phi : State → State) (x₀ : State) (α : Ordinal.{u}) :
    cpoTransfiniteIter phi x₀ (α + 1) = phi (cpoTransfiniteIter phi x₀ α) := by
  classical
  simp [cpoTransfiniteIter]

/-- Limit equation for `cpoTransfiniteIter` whenever the preceding segment forms a nonempty
chain. -/
theorem cpoTransfiniteIter_limit {State : Type*} [ChainCompletePartialOrder State]
    (phi : State → State) (x₀ : State) {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    (hne : (Set.range (fun β : Set.Iio o ↦ cpoTransfiniteIter phi x₀ β.1)).Nonempty)
    (hch : IsChain (· ≤ ·) (Set.range (fun β : Set.Iio o ↦ cpoTransfiniteIter phi x₀ β.1))) :
    cpoTransfiniteIter phi x₀ o =
      ChainCompletePartialOrder.cSup
        ⟨Set.range (fun β : Set.Iio o ↦ cpoTransfiniteIter phi x₀ β.1), hne, hch⟩ := by
  classical
  conv_lhs => unfold cpoTransfiniteIter
  rw [Ordinal.limitRecOn_limit _ _ _ _ ho]
  exact dite_eq_left_of_eq_true (eq_true ⟨hne, hch⟩)

/-- `cpoTransfiniteIter` satisfies the ordinal iteration equations. -/
theorem cpoTransfiniteIter_isOrdinalIter {State : Type*} [ChainCompletePartialOrder State]
    (phi : State → State) (x₀ : State) :
    IsOrdinalIter phi x₀ (cpoTransfiniteIter.{u} phi x₀) :=
  ⟨cpoTransfiniteIter_zero phi x₀, cpoTransfiniteIter_add_one phi x₀⟩

/-- Topological transfinite iteration on a `TopologicalSpace`, taking the limit along the
order-directed net `β : Set.Iio o` at every limit ordinal `o` whenever a limit exists
(`main.tex:103, 218`). -/
@[nolint defsWithUnderscore]
noncomputable def topologicalTransfiniteIter {State : Type*} [TopologicalSpace State]
    (phi : State → State) (x₀ : State) (o : Ordinal.{u}) : State := by
  classical
  exact Ordinal.limitRecOn o x₀ (fun _ prev ↦ phi prev) (fun o _ prev ↦
    if h : ∃ l : State, Filter.Tendsto (fun β : Set.Iio o ↦ prev β.1 β.2) Filter.atTop (nhds l)
    then Classical.choose h
    else x₀)

/-- Base equation for `topologicalTransfiniteIter`. -/
@[simp]
theorem topologicalTransfiniteIter_zero {State : Type*} [TopologicalSpace State]
    (phi : State → State) (x₀ : State) :
    topologicalTransfiniteIter phi x₀ (0 : Ordinal.{u}) = x₀ := by
  classical
  simp [topologicalTransfiniteIter]

/-- Successor equation for `topologicalTransfiniteIter`. -/
@[simp]
theorem topologicalTransfiniteIter_add_one {State : Type*} [TopologicalSpace State]
    (phi : State → State) (x₀ : State) (α : Ordinal.{u}) :
    topologicalTransfiniteIter phi x₀ (α + 1) = phi (topologicalTransfiniteIter phi x₀ α) := by
  classical
  simp [topologicalTransfiniteIter]

/-- `topologicalTransfiniteIter` satisfies the ordinal iteration equations. -/
theorem topologicalTransfiniteIter_isOrdinalIter {State : Type*} [TopologicalSpace State]
    (phi : State → State) (x₀ : State) :
    IsOrdinalIter phi x₀ (topologicalTransfiniteIter.{u} phi x₀) :=
  ⟨topologicalTransfiniteIter_zero phi x₀, topologicalTransfiniteIter_add_one phi x₀⟩

/-- On finite ordinals, `topologicalTransfiniteIter` matches `phi^[n] x₀`. -/
@[simp]
theorem topologicalTransfiniteIter_natCast {State : Type*} [TopologicalSpace State]
    (phi : State → State) (x₀ : State) (n : ℕ) :
    topologicalTransfiniteIter phi x₀ (n : Ordinal.{u}) = phi^[n] x₀ :=
  (topologicalTransfiniteIter_isOrdinalIter phi x₀).natCast n

/-- In a Hausdorff (`T2Space`) space, if the preceding net `β ↦ topologicalTransfiniteIter phi x₀ β`
below a limit ordinal `o` converges to `l`, then `topologicalTransfiniteIter phi x₀ o = l`. -/
theorem topologicalTransfiniteIter_limit_eq {State : Type*} [TopologicalSpace State]
    [T2Space State] (phi : State → State) (x₀ : State) {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) {l : State}
    (hl : Filter.Tendsto (fun β : Set.Iio o ↦ topologicalTransfiniteIter phi x₀ β.1)
      Filter.atTop (nhds l)) :
    topologicalTransfiniteIter phi x₀ o = l := by
  classical
  have hex : ∃ y : State,
      Filter.Tendsto (fun β : Set.Iio o ↦ topologicalTransfiniteIter phi x₀ β.1)
        Filter.atTop (nhds y) := ⟨l, hl⟩
  have hlim : topologicalTransfiniteIter phi x₀ o = Classical.choose hex := by
    conv_lhs => unfold topologicalTransfiniteIter
    rw [Ordinal.limitRecOn_limit _ _ _ _ ho]
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hlim]
  have : Nonempty (Set.Iio o) := ⟨⟨0, ho.bot_lt⟩⟩
  exact tendsto_nhds_unique (Classical.choose_spec hex) hl

end OrdinalIteration

section TreeOrdinals

/-- Brouwer / Church inductive tree ordinals from Section 4 (`main.tex:212`):
`data Ord : Type where zero : Ord | suc : Ord -> Ord | lim : (Nat -> Ord) -> Ord`. -/
inductive TreeOrd : Type
  /-- The zero tree ordinal. -/
  | zero : TreeOrd
  /-- The successor of a tree ordinal. -/
  | succ : TreeOrd → TreeOrd
  /-- The supremum of a countable sequence of tree ordinals. -/
  | lim : (ℕ → TreeOrd) → TreeOrd

namespace TreeOrd

/-- Direct subterm relation on `TreeOrd`. -/
inductive Step : TreeOrd → TreeOrd → Prop
  /-- Every ordinal immediately precedes its successor. -/
  | succ (a : TreeOrd) : Step a (succ a)
  /-- Every term `f n` immediately precedes `lim f`. -/
  | lim (f : ℕ → TreeOrd) (n : ℕ) : Step (f n) (lim f)

/-- Strict well-founded order on `TreeOrd`, defined as the transitive closure of `Step`. -/
@[nolint defsWithUnderscore]
def LT : TreeOrd → TreeOrd → Prop :=
  Relation.TransGen Step

/-- Characterization of `TreeOrd.LT` as the transitive closure of `TreeOrd.Step`. -/
theorem lt_eq : LT = Relation.TransGen Step := by
  rfl

/-- Characterization of `TreeOrd.LT a b`. -/
theorem lt_iff {a b : TreeOrd} : LT a b ↔ Relation.TransGen Step a b :=
  Iff.rfl

/-- Embeds a natural number `n : ℕ` into `TreeOrd`. -/
def ofNat : ℕ → TreeOrd
  | 0 => zero
  | n + 1 => succ (ofNat n)

/-- The canonical representation of the first infinite ordinal `ω` in `TreeOrd`. -/
@[nolint defsWithUnderscore]
def omega : TreeOrd :=
  lim ofNat

/-- Denotation of a Brouwer tree ordinal into Mathlib's `Ordinal.{0}`. Using `⨆ n, (f n).toOrdinal
+ 1` at limit nodes guarantees strict monotonicity even on non-strictly-increasing sequences while
preserving `omega.toOrdinal = Ordinal.omega0`. -/
@[nolint defsWithUnderscore]
noncomputable def toOrdinal : TreeOrd → Ordinal.{0}
  | zero => 0
  | succ a => a.toOrdinal + 1
  | lim f => ⨆ n : ℕ, (f n).toOrdinal + 1

/-- Base equation for `TreeOrd.toOrdinal`. -/
@[simp]
theorem toOrdinal_zero : toOrdinal zero = 0 := by
  rfl

/-- Successor equation for `TreeOrd.toOrdinal`. -/
@[simp]
theorem toOrdinal_succ (a : TreeOrd) : toOrdinal (succ a) = a.toOrdinal + 1 := by
  rfl

/-- Limit equation for `TreeOrd.toOrdinal`. -/
@[simp]
theorem toOrdinal_lim (f : ℕ → TreeOrd) :
    toOrdinal (lim f) = ⨆ n : ℕ, (f n).toOrdinal + 1 := by
  rfl

/-- Natural-number tree ordinals denote the corresponding finite ordinals. -/
@[simp]
theorem toOrdinal_ofNat (n : ℕ) : toOrdinal (ofNat n) = (n : Ordinal.{0}) := by
  induction n with
  | zero => exact toOrdinal_zero
  | succ n ih => simp [ofNat, ih]

/-- Evaluation of `TreeOrd.toOrdinal` at `TreeOrd.omega`. -/
theorem toOrdinal_omega_eq_iSup :
    toOrdinal omega = ⨆ n : ℕ, (toOrdinal (ofNat n)) + 1 := by
  rfl

end TreeOrd

end TreeOrdinals

section GameEquilibria

/-- Single-agent semantic game equilibrium from Section 4 (`main.tex:229`):
`Equilibrium(x)` holds iff `phi x = x`, i.e., `Function.IsFixedPt phi x`. -/
@[nolint defsWithUnderscore]
def IsSemanticEquilibrium {State : Type*} (phi : State → State) (x : State) : Prop :=
  Function.IsFixedPt phi x

/-- Characterization of `IsSemanticEquilibrium` as a fixed point. -/
theorem isSemanticEquilibrium_iff {State : Type*} {phi : State → State} {x : State} :
    IsSemanticEquilibrium phi x ↔ Function.IsFixedPt phi x :=
  Iff.rfl

/-- Two-player best-response equilibrium from Section 4 (`main.tex:229`): a pair `(xA, xB)` with
`xA = pA xB` and `xB = pB xA`. -/
@[nolint defsWithUnderscore]
def IsTwoPlayerEquilibrium {A B : Type*} (pA : B → A) (pB : A → B) (p : A × B) : Prop :=
  p.1 = pA p.2 ∧ p.2 = pB p.1

/-- Characterization of `IsTwoPlayerEquilibrium`. -/
theorem isTwoPlayerEquilibrium_iff {A B : Type*} {pA : B → A} {pB : A → B} {p : A × B} :
    IsTwoPlayerEquilibrium pA pB p ↔ p.1 = pA p.2 ∧ p.2 = pB p.1 :=
  Iff.rfl

/-- Joint best-response update operator on `A × B` associated with two player response maps `pA`
and `pB` (`main.tex:229`). -/
@[nolint defsWithUnderscore]
def twoPlayerJointStep {A B : Type*} (pA : B → A) (pB : A → B) (p : A × B) : A × B :=
  (pA p.2, pB p.1)

/-- Evaluation lemma for `twoPlayerJointStep`. -/
@[simp]
theorem twoPlayerJointStep_mk {A B : Type*} (pA : B → A) (pB : A → B) (xA : A) (xB : B) :
    twoPlayerJointStep pA pB (xA, xB) = (pA xB, pB xA) := by
  rfl

/-- Complete semantic equilibrium of a two-layer nested semantic game (`main.tex:131, 135-137`):
a pair `(x, y)` solving both the outer equation `phiExt x y = x` and the inner sub-game
equilibrium equation `inner x y = y`. -/
@[nolint defsWithUnderscore]
def IsCompleteSemanticEquilibrium {S T : Type*} (phiExt : S → T → S) (inner : S → T → T)
    (p : S × T) : Prop :=
  phiExt p.1 p.2 = p.1 ∧ inner p.1 p.2 = p.2

/-- Characterization of `IsCompleteSemanticEquilibrium`. -/
theorem isCompleteSemanticEquilibrium_iff {S T : Type*} {phiExt : S → T → S} {inner : S → T → T}
    {p : S × T} :
    IsCompleteSemanticEquilibrium phiExt inner p ↔ phiExt p.1 p.2 = p.1 ∧ inner p.1 p.2 = p.2 :=
  Iff.rfl

/-- The unique inner sub-game equilibrium `y*(x)` for context `x : S`, given Condition (1) of
Theorem 3.1 (`main.tex:131, 136`). -/
@[nolint defsWithUnderscore]
noncomputable def subgameEquilibrium {S T : Type*} (inner : S → T → T)
    (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y) (x : S) : T :=
  Classical.choose (hSub x).exists

/-- `subgameEquilibrium` is a fixed point of the inner sub-game `inner x`. -/
theorem subgameEquilibrium_isFixedPt {S T : Type*} (inner : S → T → T)
    (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y) (x : S) :
    Function.IsFixedPt (inner x) (subgameEquilibrium inner hSub x) :=
  Classical.choose_spec (hSub x).exists

/-- Uniqueness characterization of `subgameEquilibrium`. -/
theorem subgameEquilibrium_eq {S T : Type*} (inner : S → T → T)
    (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y) {x : S} {y : T}
    (hy : Function.IsFixedPt (inner x) y) :
    y = subgameEquilibrium inner hSub x :=
  (hSub x).unique hy (subgameEquilibrium_isFixedPt inner hSub x)

/-- The reduced global transformation `Φ(x) = φ_ext(x, y*(x))` obtained by integrating each unique
inner sub-game equilibrium into the outer update rule (`main.tex:131, 135-137`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedGlobalOp {S T : Type*} (phiExt : S → T → S) (inner : S → T → T)
    (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y) (x : S) : S :=
  phiExt x (subgameEquilibrium inner hSub x)

/-- Evaluation lemma for `reducedGlobalOp`. -/
theorem reducedGlobalOp_apply {S T : Type*} (phiExt : S → T → S) (inner : S → T → T)
    (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y) (x : S) :
    reducedGlobalOp phiExt inner hSub x = phiExt x (subgameEquilibrium inner hSub x) := by
  rfl

end GameEquilibria

end Papers.arxiv_2507_19245
