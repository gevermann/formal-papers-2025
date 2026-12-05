module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import Mathlib.Topology.GDelta.Basic

/-!
# Definitions for One-Dimensional Non-Uniform Cellular Automata

This module defines the foundational objects and dynamical properties for one-dimensional
non-uniform cellular automata (NUCA) over `ℤ`, corresponding to Sections 2–6 of
`samplepaper.tex` (`arXiv:2507.06896`).

## Main declarations

* `Papers.arxiv_2507_06896.LocalRule`, `Papers.arxiv_2507_06896.GradedLocalRule`,
  `Papers.arxiv_2507_06896.RuleSet`: radius-`r` local rules `(Fin (2 * r + 1) → S) → S`,
  graded local rules bundling a radius with its transition map, and finite rule sets.
* `Papers.arxiv_2507_06896.globalTransition`: global transition function `H_θ : (ℤ → S) → (ℤ → S)`
  of a rule distribution `θ : ℤ → GradedLocalRule S`.
* `Papers.arxiv_2507_06896.cellNeighborhood`, `Papers.arxiv_2507_06896.domainNeighborhood`:
  cell neighborhoods `N_θ(x) = [x - r, x + r]` and domain neighborhoods `N_θ(D)`.
* `Papers.arxiv_2507_06896.leftShift`, `Papers.arxiv_2507_06896.rightShift`,
  `Papers.arxiv_2507_06896.IsTranslatedCopy`, `Papers.arxiv_2507_06896.IsSpatiallyRecurrent`,
  `Papers.arxiv_2507_06896.IsUniformlyRecurrent`: shift maps, translated copies, spatial
  recurrence, and uniform recurrence on configurations and rule distributions.
* `Papers.arxiv_2507_06896.IsReversible`, `Papers.arxiv_2507_06896.orbit`,
  `Papers.arxiv_2507_06896.orbitClosure`, `Papers.arxiv_2507_06896.IsStablyInjective`,
  `Papers.arxiv_2507_06896.AreIdenticalRules`: reversibility, orbit closure, stable injectivity,
  and functional equivalence of local rules.
* `Papers.arxiv_2507_06896.localTransition`, `Papers.arxiv_2507_06896.IsBalanced`: finite-domain
  restrictions `H_{θ|D}` and the balance property.
* `Papers.arxiv_2507_06896.cylinder`, `Papers.arxiv_2507_06896.IsEquicontinuityPoint`,
  `Papers.arxiv_2507_06896.equicontinuityPoints`, `Papers.arxiv_2507_06896.IsEquicontinuous`,
  `Papers.arxiv_2507_06896.IsAlmostEquicontinuous`, `Papers.arxiv_2507_06896.IsSensitive`:
  cylinder sets, equicontinuity points, almost equicontinuity, and sensitivity.
* `Papers.arxiv_2507_06896.IsPositivelyExpansive`, `Papers.arxiv_2507_06896.IsExpansive`,
  `Papers.arxiv_2507_06896.IsTemporallyRecurrent`: positive and two-sided expansivity and
  temporal recurrence.

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Sections 2–6).
-/

public section

namespace Papers.arxiv_2507_06896

open Topology

/-! ### Section 2: Configurations, local rules, NUCA, shifts, and recurrence -/

/-- A radius-`r` local rule over state set `S`, mapping centered blocks of length `2 * r + 1`
to `S`. -/
abbrev LocalRule (S : Type*) (r : ℕ) := (Fin (2 * r + 1) → S) → S

/-- A local rule bundled with its neighborhood radius `r : ℕ`. -/
@[ext]
structure GradedLocalRule (S : Type*) where
  /-- Neighborhood radius `r` of the local rule. -/
  radius : ℕ
  /-- Local transition function on blocks of width `2 * radius + 1`. -/
  rule : LocalRule S radius

/-- Canonical discrete topology on graded local rules `GradedLocalRule S`. -/
scoped instance instTopologicalSpaceGradedLocalRule (S : Type*) :
    TopologicalSpace (GradedLocalRule S) := ⊥

/-- `GradedLocalRule S` carries the discrete topology. -/
scoped instance instDiscreteTopologyGradedLocalRule (S : Type*) :
    DiscreteTopology (GradedLocalRule S) := ⟨rfl⟩

/-- A finite set of local rules over state set `S`. -/
abbrev RuleSet (S : Type*) := Finset (GradedLocalRule S)

/-- The maximum radius among all local rules in a finite rule set `ℛ` (or `0` if empty). -/
@[expose] def maxRadius {S : Type*} (ℛ : RuleSet S) : ℕ :=
  ℛ.sup GradedLocalRule.radius

/-- Definitional expansion of `maxRadius`. -/
theorem maxRadius_def {S : Type*} (ℛ : RuleSet S) :
    maxRadius ℛ = ℛ.sup GradedLocalRule.radius := rfl

/-- Every rule in `ℛ` has radius at most `maxRadius ℛ`. -/
theorem radius_le_maxRadius {S : Type*} {ℛ : RuleSet S} {f : GradedLocalRule S} (hf : f ∈ ℛ) :
    f.radius ≤ maxRadius ℛ :=
  Finset.le_sup hf

/-- Global transition function `H_θ : (ℤ → S) → (ℤ → S)` of a 1D non-uniform cellular automaton
with local rule distribution `θ : ℤ → GradedLocalRule S`. -/
@[expose] def globalTransition {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) (x : ℤ) : S :=
  (θ x).rule (Dynamics.twoSidedWindow (θ x).radius c x)

/-- Definitional expansion of `globalTransition`. -/
theorem globalTransition_def {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) :
    globalTransition θ c = fun x ↦ (θ x).rule (Dynamics.twoSidedWindow (θ x).radius c x) := rfl

/-- Pointwise evaluation of `globalTransition`. -/
@[simp, grind =]
theorem globalTransition_apply {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) (x : ℤ) :
    globalTransition θ c x = (θ x).rule (Dynamics.twoSidedWindow (θ x).radius c x) := rfl

/-- Cell neighborhood `N_θ(x) = [x - r, x + r]` where `r = (θ x).radius`. -/
@[expose] def cellNeighborhood {S : Type*} (θ : ℤ → GradedLocalRule S) (x : ℤ) : Finset ℤ :=
  Finset.Icc (x - ((θ x).radius : ℤ)) (x + ((θ x).radius : ℤ))

/-- Definitional expansion of `cellNeighborhood`. -/
theorem cellNeighborhood_def {S : Type*} (θ : ℤ → GradedLocalRule S) (x : ℤ) :
    cellNeighborhood θ x = Finset.Icc (x - ((θ x).radius : ℤ)) (x + ((θ x).radius : ℤ)) := rfl

/-- Membership characterization for `cellNeighborhood`. -/
@[simp, grind =]
theorem mem_cellNeighborhood_iff {S : Type*} (θ : ℤ → GradedLocalRule S) (x y : ℤ) :
    y ∈ cellNeighborhood θ x ↔ x - ((θ x).radius : ℤ) ≤ y ∧ y ≤ x + ((θ x).radius : ℤ) :=
  Finset.mem_Icc

/-- Every cell belongs to its own neighborhood `N_θ(x)`. -/
theorem self_mem_cellNeighborhood {S : Type*} (θ : ℤ → GradedLocalRule S) (x : ℤ) :
    x ∈ cellNeighborhood θ x := by
  simp only [mem_cellNeighborhood_iff]
  omega

/-- Domain neighborhood `N_θ(D) = ⋃_{x ∈ D} N_θ(x)` for a finite domain `D : Finset ℤ`. -/
@[expose] def domainNeighborhood {S : Type*} (θ : ℤ → GradedLocalRule S)
    (D : Finset ℤ) : Finset ℤ :=
  D.biUnion (cellNeighborhood θ)

/-- Definitional expansion of `domainNeighborhood`. -/
theorem domainNeighborhood_def {S : Type*} (θ : ℤ → GradedLocalRule S) (D : Finset ℤ) :
    domainNeighborhood θ D = D.biUnion (cellNeighborhood θ) := rfl

/-- Membership characterization for `domainNeighborhood`. -/
@[simp, grind =]
theorem mem_domainNeighborhood_iff {S : Type*} (θ : ℤ → GradedLocalRule S) (D : Finset ℤ)
    (y : ℤ) :
    y ∈ domainNeighborhood θ D ↔ ∃ x ∈ D, y ∈ cellNeighborhood θ x :=
  Finset.mem_biUnion

/-- Every finite domain `D` is contained in its neighborhood `N_θ(D)`. -/
theorem subset_domainNeighborhood {S : Type*} (θ : ℤ → GradedLocalRule S) (D : Finset ℤ) :
    D ⊆ domainNeighborhood θ D := fun x hx ↦
  (mem_domainNeighborhood_iff θ D x).2 ⟨x, hx, self_mem_cellNeighborhood θ x⟩

/-- Pointwise agreement of `globalTransition θ c` depends only on `c` restricted to
`cellNeighborhood θ x`. -/
theorem globalTransition_apply_congr {S : Type*} (θ : ℤ → GradedLocalRule S)
    {c₁ c₂ : ℤ → S} {x : ℤ} (h : ∀ y ∈ cellNeighborhood θ x, c₁ y = c₂ y) :
    globalTransition θ c₁ x = globalTransition θ c₂ x := by
  simp only [globalTransition_apply]
  congr 1
  funext k
  apply h
  simp only [mem_cellNeighborhood_iff]
  omega

/-- Global transition functions are continuous on `ℤ → S` equipped with the product topology
when `S` carries the discrete topology. -/
@[fun_prop]
theorem continuous_globalTransition {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    (θ : ℤ → GradedLocalRule S) :
    Continuous (globalTransition θ) := by
  refine continuous_pi fun x ↦ ?_
  have hcomp : (fun c : ℤ → S ↦ globalTransition θ c x) =
      (θ x).rule ∘ (fun c : ℤ → S ↦ Dynamics.twoSidedWindow (θ x).radius c x) := rfl
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (Dynamics.continuous_twoSidedWindow (θ x).radius x)

/-- Left-shift `σ : (ℤ → α) → (ℤ → α)` defined by `σ(c)(x) = c(x + 1)`. -/
@[expose] def leftShift {α : Type*} (c : ℤ → α) (x : ℤ) : α :=
  c (x + 1)

/-- Definitional expansion of `leftShift`. -/
theorem leftShift_def {α : Type*} (c : ℤ → α) :
    leftShift c = fun x ↦ c (x + 1) := rfl

/-- Pointwise evaluation of `leftShift`. -/
@[simp, grind =]
theorem leftShift_apply {α : Type*} (c : ℤ → α) (x : ℤ) :
    leftShift c x = c (x + 1) := rfl

/-- Right-shift `σ⁻¹ : (ℤ → α) → (ℤ → α)` defined by `σ⁻¹(c)(x) = c(x - 1)`. -/
@[expose] def rightShift {α : Type*} (c : ℤ → α) (x : ℤ) : α :=
  c (x - 1)

/-- Definitional expansion of `rightShift`. -/
theorem rightShift_def {α : Type*} (c : ℤ → α) :
    rightShift c = fun x ↦ c (x - 1) := rfl

/-- Pointwise evaluation of `rightShift`. -/
@[simp, grind =]
theorem rightShift_apply {α : Type*} (c : ℤ → α) (x : ℤ) :
    rightShift c x = c (x - 1) := rfl

/-- `leftShift` coincides with `Dynamics.twoSidedShift`. -/
theorem leftShift_eq_twoSidedShift {α : Type*} [TopologicalSpace α] (c : ℤ → α) :
    leftShift c = Dynamics.twoSidedShift α c := rfl

/-- `rightShift` coincides with `(Dynamics.twoSidedShift α).symm`. -/
theorem rightShift_eq_twoSidedShift_symm {α : Type*} [TopologicalSpace α] (c : ℤ → α) :
    rightShift c = (Dynamics.twoSidedShift α).symm c := rfl

/-- Iterating `leftShift` `n` times shifts coordinates by `+n`. -/
@[simp]
theorem leftShift_iterate_apply {α : Type*} (n : ℕ) (c : ℤ → α) (x : ℤ) :
    (leftShift (α := α))^[n] c x = c (x + (n : ℤ)) := by
  induction n generalizing c x with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', leftShift_apply, ih]
    exact congrArg c (by omega)

/-- Iterating `rightShift` `n` times shifts coordinates by `-n`. -/
@[simp]
theorem rightShift_iterate_apply {α : Type*} (n : ℕ) (c : ℤ → α) (x : ℤ) :
    (rightShift (α := α))^[n] c x = c (x - (n : ℤ)) := by
  induction n generalizing c x with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', rightShift_apply, ih]
    exact congrArg c (by omega)

/-- Shift commutation for NUCA: `σ ∘ H_θ = H_{σ(θ)} ∘ σ`. -/
theorem leftShift_globalTransition {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) :
    leftShift (globalTransition θ c) = globalTransition (leftShift θ) (leftShift c) := by
  funext x
  simp only [leftShift_apply, globalTransition_apply]
  congr 1
  funext k
  simp only [Dynamics.twoSidedWindow_apply, leftShift_apply]
  exact congrArg c (by omega)

/-- Right-shift commutation for NUCA: `σ⁻¹ ∘ H_θ = H_{σ⁻¹(θ)} ∘ σ⁻¹`. -/
theorem rightShift_globalTransition {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) :
    rightShift (globalTransition θ c) = globalTransition (rightShift θ) (rightShift c) := by
  funext x
  simp only [rightShift_apply, globalTransition_apply]
  congr 1
  funext k
  simp only [Dynamics.twoSidedWindow_apply, rightShift_apply]
  exact congrArg c (by omega)

/-- Integer-shift action `(k, c) ↦ (fun x ↦ c (x + k))` on `ℤ → α`. -/
@[expose] def intShift {α : Type*} (k : ℤ) (c : ℤ → α) (x : ℤ) : α :=
  c (x + k)

/-- Pointwise evaluation of `intShift`. -/
@[simp, grind =]
theorem intShift_apply {α : Type*} (k : ℤ) (c : ℤ → α) (x : ℤ) :
    intShift k c x = c (x + k) := rfl

/-- Integer-shift commutation for NUCA: `intShift k (H_θ c) = H_{intShift k θ} (intShift k c)`. -/
theorem intShift_globalTransition {S : Type*} (k : ℤ) (θ : ℤ → GradedLocalRule S) (c : ℤ → S) :
    intShift k (globalTransition θ c) = globalTransition (intShift k θ) (intShift k c) := by
  funext x
  simp only [intShift_apply, globalTransition_apply]
  congr 1
  funext j
  simp only [Dynamics.twoSidedWindow_apply, intShift_apply]
  exact congrArg c (by omega)

/-- `C` is a translated copy of `D` in `c : ℤ → α` if `C = D + k` for some `k : ℤ` and
`c x = c (x + k)` for all `x ∈ D`. -/
@[expose] def IsTranslatedCopy {α : Type*} (c : ℤ → α) (D C : Finset ℤ) : Prop :=
  ∃ k : ℤ, C = D.map (addRightEmbedding k) ∧ ∀ x ∈ D, c x = c (x + k)

/-- Definitional expansion of `IsTranslatedCopy`. -/
theorem isTranslatedCopy_def {α : Type*} (c : ℤ → α) (D C : Finset ℤ) :
    IsTranslatedCopy c D C =
      ∃ k : ℤ, C = D.map (addRightEmbedding k) ∧ ∀ x ∈ D, c x = c (x + k) := rfl

/-- A bi-infinite sequence `c : ℤ → α` is spatially recurrent if every finite domain `D` has a
distinct translated copy `C ≠ D` in `c` (phrased via `k ≠ 0` so `D = ∅` is handled uniformly). -/
@[expose] def IsSpatiallyRecurrent {α : Type*} (c : ℤ → α) : Prop :=
  ∀ D : Finset ℤ, ∃ k : ℤ, k ≠ 0 ∧ ∀ x ∈ D, c x = c (x + k)

/-- Definitional expansion of `IsSpatiallyRecurrent`. -/
theorem isSpatiallyRecurrent_def {α : Type*} (c : ℤ → α) :
    IsSpatiallyRecurrent c = ∀ D : Finset ℤ, ∃ k : ℤ, k ≠ 0 ∧ ∀ x ∈ D, c x = c (x + k) := rfl

/-- On every nonempty finite domain `D`, `IsSpatiallyRecurrent c` yields `C ≠ D` with
`IsTranslatedCopy c D C`. -/
theorem IsSpatiallyRecurrent.exists_ne_copy {α : Type*} {c : ℤ → α}
    (hc : IsSpatiallyRecurrent c) {D : Finset ℤ} (hD : D.Nonempty) :
    ∃ C : Finset ℤ, D ≠ C ∧ IsTranslatedCopy c D C := by
  obtain ⟨k, hk, hcopy⟩ := hc D
  refine ⟨D.map (addRightEmbedding k), ?_, ⟨k, rfl, hcopy⟩⟩
  intro heq
  have hmemMin : D.min' hD + k ∈ D :=
    (Finset.ext_iff.1 heq _).2 (Finset.mem_map.2 ⟨D.min' hD, Finset.min'_mem D hD, rfl⟩)
  have hmemMax : D.max' hD + k ∈ D :=
    (Finset.ext_iff.1 heq _).2 (Finset.mem_map.2 ⟨D.max' hD, Finset.max'_mem D hD, rfl⟩)
  have hleMin := Finset.min'_le D (D.min' hD + k) hmemMin
  have hleMax := Finset.le_max' D (D.max' hD + k) hmemMax
  omega

/-- A bi-infinite sequence `c : ℤ → α` is spatially uniformly recurrent if for every finite domain
`D : Finset ℤ` there exists `n > 0` such that every interval `[x, x + n]` contains a translated
copy of `c_{|D}`. -/
@[expose] def IsUniformlyRecurrent {α : Type*} (c : ℤ → α) : Prop :=
  ∀ D : Finset ℤ, ∃ n : ℕ, 0 < n ∧
    ∀ x : ℤ, ∃ k : ℤ, D.map (addRightEmbedding k) ⊆ Finset.Icc x (x + (n : ℤ)) ∧
      ∀ y ∈ D, c y = c (y + k)

/-- Definitional expansion of `IsUniformlyRecurrent`. -/
theorem isUniformlyRecurrent_def {α : Type*} (c : ℤ → α) :
    IsUniformlyRecurrent c =
      ∀ D : Finset ℤ, ∃ n : ℕ, 0 < n ∧
        ∀ x : ℤ, ∃ k : ℤ, D.map (addRightEmbedding k) ⊆ Finset.Icc x (x + (n : ℤ)) ∧
          ∀ y ∈ D, c y = c (y + k) := rfl

/-- Every uniformly recurrent sequence is spatially recurrent. -/
theorem IsUniformlyRecurrent.isSpatiallyRecurrent {α : Type*} {c : ℤ → α}
    (hc : IsUniformlyRecurrent c) : IsSpatiallyRecurrent c := by
  intro D
  obtain ⟨n, hn, hunif⟩ := hc D
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact ⟨1, one_ne_zero, by simp⟩
  · let M := D.max' hD
    obtain ⟨k, hsub, hcopy⟩ := hunif (M + 1)
    refine ⟨k, ?_, hcopy⟩
    intro hk0
    have hmem : M + k ∈ Finset.Icc (M + 1) (M + 1 + (n : ℤ)) :=
      hsub (Finset.mem_map.2 ⟨M, Finset.max'_mem D hD, rfl⟩)
    rw [Finset.mem_Icc] at hmem
    omega

/-! ### Section 3: Reversibility, orbit closure, stable injectivity, and identical rules -/

/-- A NUCA `H_θ` is reversible if there exists a finite rule set `ℛ₂` and a rule distribution
`φ : ℤ → GradedLocalRule S` taking values in `ℛ₂` such that `H_φ` is the two-sided inverse
of `H_θ`. -/
@[expose] def IsReversible {S : Type*} (θ : ℤ → GradedLocalRule S) : Prop :=
  ∃ (ℛ₂ : RuleSet S) (φ : ℤ → GradedLocalRule S),
    (∀ x : ℤ, φ x ∈ ℛ₂) ∧
    Function.LeftInverse (globalTransition φ) (globalTransition θ) ∧
    Function.RightInverse (globalTransition φ) (globalTransition θ)

/-- Definitional expansion of `IsReversible`. -/
theorem isReversible_def {S : Type*} (θ : ℤ → GradedLocalRule S) :
    IsReversible θ =
      ∃ (ℛ₂ : RuleSet S) (φ : ℤ → GradedLocalRule S),
        (∀ x : ℤ, φ x ∈ ℛ₂) ∧
        Function.LeftInverse (globalTransition φ) (globalTransition θ) ∧
        Function.RightInverse (globalTransition φ) (globalTransition θ) := rfl

/-- The shift orbit `𝒪(θ) = { x ↦ θ (x + k) | k ∈ ℤ }` of a rule distribution `θ`. -/
@[expose] def orbit {S : Type*} (θ : ℤ → GradedLocalRule S) : Set (ℤ → GradedLocalRule S) :=
  Set.range fun k : ℤ ↦ intShift k θ

/-- Definitional expansion of `orbit`. -/
theorem orbit_def {S : Type*} (θ : ℤ → GradedLocalRule S) :
    orbit θ = Set.range fun k : ℤ ↦ intShift k θ := rfl

/-- The topological orbit closure `closure (orbit θ)` in the product topology on
`ℤ → GradedLocalRule S` (where `GradedLocalRule S` carries the discrete topology). -/
@[expose] def orbitClosure {S : Type*} (θ : ℤ → GradedLocalRule S) : Set (ℤ → GradedLocalRule S) :=
  closure (orbit θ)

/-- Definitional expansion of `orbitClosure`. -/
theorem orbitClosure_def {S : Type*} (θ : ℤ → GradedLocalRule S) :
    orbitClosure θ = closure (orbit θ) := rfl

/-- A NUCA `H_θ` is stably injective if `H_φ` is injective for every `φ` in the orbit closure
of `θ`. -/
@[expose] def IsStablyInjective {S : Type*} (θ : ℤ → GradedLocalRule S) : Prop :=
  ∀ φ ∈ orbitClosure θ, Function.Injective (globalTransition φ)

/-- Definitional expansion of `IsStablyInjective`. -/
theorem isStablyInjective_def {S : Type*} (θ : ℤ → GradedLocalRule S) :
    IsStablyInjective θ =
      ∀ φ ∈ orbitClosure θ, Function.Injective (globalTransition φ) := rfl

/-- Two local rules `f` and `g` over `S` are functionally identical if they produce the same
output on every configuration at the origin. -/
@[expose] def AreIdenticalRules {S : Type*} (f g : GradedLocalRule S) : Prop :=
  ∀ c : ℤ → S,
    f.rule (Dynamics.twoSidedWindow f.radius c 0) =
      g.rule (Dynamics.twoSidedWindow g.radius c 0)

/-- Definitional expansion of `AreIdenticalRules`. -/
theorem areIdenticalRules_def {S : Type*} (f g : GradedLocalRule S) :
    AreIdenticalRules f g =
      ∀ c : ℤ → S,
        f.rule (Dynamics.twoSidedWindow f.radius c 0) =
          g.rule (Dynamics.twoSidedWindow g.radius c 0) := rfl

/-! ### Section 4: Finite-domain transitions and balance -/

/-- The finite-domain local transition map `H_{θ|D} : (domainNeighborhood θ D → S) → (D → S)`,
defined by extending any pattern `q` on `domainNeighborhood θ D` arbitrarily to `ℤ → S` and
applying `globalTransition θ` on `D`. -/
noncomputable def localTransition {S : Type*} (θ : ℤ → GradedLocalRule S) (D : Finset ℤ)
    (q : domainNeighborhood θ D → S) (x : D) : S := by
  classical
  exact globalTransition θ (fun y ↦ if hy : y ∈ domainNeighborhood θ D then q ⟨y, hy⟩ else
    (q ⟨x.1, subset_domainNeighborhood θ D x.2⟩)) x.1

/-- Pointwise agreement of `localTransition θ D q x` with any extension `c` of `q` to `ℤ → S`. -/
theorem localTransition_apply_eq {S : Type*} (θ : ℤ → GradedLocalRule S) (D : Finset ℤ)
    (q : domainNeighborhood θ D → S) (c : ℤ → S)
    (hc : ∀ y : domainNeighborhood θ D, c y.1 = q y) (x : D) :
    localTransition θ D q x = globalTransition θ c x.1 := by
  classical
  simp only [localTransition]
  apply globalTransition_apply_congr
  intro y hy
  have hyD : y ∈ domainNeighborhood θ D :=
    (mem_domainNeighborhood_iff θ D y).2 ⟨x.1, x.2, hy⟩
  rw [dite_eq_left hyD, hc ⟨y, hyD⟩]

/-- On any configuration `c : ℤ → S`, `localTransition θ D` applied to `c|_{N_θ(D)}` agrees
with `H_θ(c)|_D`. -/
theorem localTransition_restrict {S : Type*} (θ : ℤ → GradedLocalRule S) (D : Finset ℤ)
    (c : ℤ → S) :
    localTransition θ D (fun y ↦ c y.1) = fun x ↦ globalTransition θ c x.1 :=
  funext fun x ↦ localTransition_apply_eq θ D (fun y ↦ c y.1) c (fun _ ↦ rfl) x

/-- A NUCA `H_θ` over finite state set `S` is balanced if for every finite domain `D : Finset ℤ`
and every pattern `p : D → S`, the number of preimages `q : domainNeighborhood θ D → S` with
`localTransition θ D q = p` equals `|S|^(|N_θ(D)| - |D|)`. -/
@[expose] def IsBalanced {S : Type*} [Fintype S] (θ : ℤ → GradedLocalRule S) : Prop :=
  ∀ (D : Finset ℤ) (p : D → S),
    Nat.card {q : domainNeighborhood θ D → S // localTransition θ D q = p} =
      Fintype.card S ^ ((domainNeighborhood θ D).card - D.card)

/-- Definitional expansion of `IsBalanced`. -/
theorem isBalanced_def {S : Type*} [Fintype S] (θ : ℤ → GradedLocalRule S) :
    IsBalanced θ =
      ∀ (D : Finset ℤ) (p : D → S),
        Nat.card {q : domainNeighborhood θ D → S // localTransition θ D q = p} =
          Fintype.card S ^ ((domainNeighborhood θ D).card - D.card) := rfl

/-! ### Section 5: Cylinders, equicontinuity, and sensitivity -/

/-- Cylinder set `Cyl(c, D) = { e : ℤ → S | ∀ x ∈ D, e x = c x }` for finite `D : Finset ℤ`. -/
@[expose] def cylinder {S : Type*} (c : ℤ → S) (D : Finset ℤ) : Set (ℤ → S) :=
  SymbolicDynamics.FullShift.cylinder D c

/-- Definitional expansion of `cylinder`. -/
theorem cylinder_def {S : Type*} (c : ℤ → S) (D : Finset ℤ) :
    cylinder c D = SymbolicDynamics.FullShift.cylinder D c := rfl

/-- Membership characterization for `cylinder`. -/
@[simp, grind =]
theorem mem_cylinder_iff {S : Type*} (c e : ℤ → S) (D : Finset ℤ) :
    e ∈ cylinder c D ↔ ∀ x ∈ D, e x = c x :=
  Iff.rfl

/-- Every configuration belongs to its own cylinder `cylinder c D`. -/
theorem self_mem_cylinder {S : Type*} (c : ℤ → S) (D : Finset ℤ) :
    c ∈ cylinder c D := fun _ _ ↦ rfl

/-- Cylinder sets are open in the product topology when `S` carries the discrete topology. -/
theorem isOpen_cylinder {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    (c : ℤ → S) (D : Finset ℤ) :
    IsOpen (cylinder c D) :=
  SymbolicDynamics.FullShift.isOpen_cylinder D c

/-- `cylinder c D` is a neighborhood of `c` in the product topology when `S` is discrete. -/
theorem cylinder_mem_nhds {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    (c : ℤ → S) (D : Finset ℤ) :
    cylinder c D ∈ 𝓝 c :=
  (isOpen_cylinder c D).mem_nhds (self_mem_cylinder c D)

/-- A configuration `c : ℤ → S` is an equicontinuity point of `H_θ` if for every finite `E` there
exists finite `D` such that `H_θ^[n](e) ∈ Cyl(H_θ^[n](c), E)` for all `e ∈ Cyl(c, D)` and
`n > 0`. -/
@[expose] def IsEquicontinuityPoint {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) : Prop :=
  ∀ E : Finset ℤ, ∃ D : Finset ℤ,
    ∀ e ∈ cylinder c D, ∀ n : ℕ, 0 < n →
      (globalTransition θ)^[n] e ∈ cylinder ((globalTransition θ)^[n] c) E

/-- Definitional expansion of `IsEquicontinuityPoint`. -/
theorem isEquicontinuityPoint_def {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) :
    IsEquicontinuityPoint θ c =
      ∀ E : Finset ℤ, ∃ D : Finset ℤ,
        ∀ e ∈ cylinder c D, ∀ n : ℕ, 0 < n →
          (globalTransition θ)^[n] e ∈ cylinder ((globalTransition θ)^[n] c) E := rfl

/-- The set `ℰ` of equicontinuity points of `H_θ`. -/
@[expose] def equicontinuityPoints {S : Type*} (θ : ℤ → GradedLocalRule S) : Set (ℤ → S) :=
  {c : ℤ → S | IsEquicontinuityPoint θ c}

/-- Membership characterization for `equicontinuityPoints`. -/
@[simp, grind =]
theorem mem_equicontinuityPoints_iff {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) :
    c ∈ equicontinuityPoints θ ↔ IsEquicontinuityPoint θ c := Iff.rfl

/-- `H_θ` is equicontinuous if every configuration in `ℤ → S` is an equicontinuity point. -/
@[expose] def IsEquicontinuous {S : Type*} (θ : ℤ → GradedLocalRule S) : Prop :=
  equicontinuityPoints θ = Set.univ

/-- Definitional expansion of `IsEquicontinuous`. -/
theorem isEquicontinuous_def {S : Type*} (θ : ℤ → GradedLocalRule S) :
    IsEquicontinuous θ = (equicontinuityPoints θ = Set.univ) := rfl

/-- `H_θ` is almost equicontinuous if `equicontinuityPoints θ` is residual in `ℤ → S`. -/
@[expose] def IsAlmostEquicontinuous {S : Type*} [TopologicalSpace S]
    (θ : ℤ → GradedLocalRule S) : Prop :=
  equicontinuityPoints θ ∈ residual (ℤ → S)

/-- Definitional expansion of `IsAlmostEquicontinuous`. -/
theorem isAlmostEquicontinuous_def {S : Type*} [TopologicalSpace S]
    (θ : ℤ → GradedLocalRule S) :
    IsAlmostEquicontinuous θ = (equicontinuityPoints θ ∈ residual (ℤ → S)) := rfl

/-- `H_θ` is sensitive if there exists a finite observation window `E : Finset ℤ` such that
every cylinder `Cyl(c, D)` contains a configuration `e` whose orbit leaves `Cyl(H_θ^[n](c), E)`
at some positive time `n > 0`. -/
@[expose] def IsSensitive {S : Type*} (θ : ℤ → GradedLocalRule S) : Prop :=
  ∃ E : Finset ℤ, ∀ (c : ℤ → S) (D : Finset ℤ),
    ∃ e ∈ cylinder c D, ∃ n : ℕ, 0 < n ∧
      (globalTransition θ)^[n] e ∉ cylinder ((globalTransition θ)^[n] c) E

/-- Definitional expansion of `IsSensitive`. -/
theorem isSensitive_def {S : Type*} (θ : ℤ → GradedLocalRule S) :
    IsSensitive θ =
      ∃ E : Finset ℤ, ∀ (c : ℤ → S) (D : Finset ℤ),
        ∃ e ∈ cylinder c D, ∃ n : ℕ, 0 < n ∧
          (globalTransition θ)^[n] e ∉ cylinder ((globalTransition θ)^[n] c) E := rfl

/-! ### Section 6: Expansivity and temporal recurrence -/

/-- `H_θ` is positively expansive if there exists a finite window `E : Finset ℤ` separating all
distinct configurations at some non-negative time `n : ℕ`. -/
@[expose] def IsPositivelyExpansive {S : Type*} (θ : ℤ → GradedLocalRule S) : Prop :=
  ∃ E : Finset ℤ, ∀ c e : ℤ → S, c ≠ e →
    ∃ n : ℕ, (globalTransition θ)^[n] e ∉ cylinder ((globalTransition θ)^[n] c) E

/-- Definitional expansion of `IsPositivelyExpansive`. -/
theorem isPositivelyExpansive_def {S : Type*} (θ : ℤ → GradedLocalRule S) :
    IsPositivelyExpansive θ =
      ∃ E : Finset ℤ, ∀ c e : ℤ → S, c ≠ e →
        ∃ n : ℕ, (globalTransition θ)^[n] e ∉ cylinder ((globalTransition θ)^[n] c) E :=
  rfl

/-- `H_θ` is expansive if it is bijective and there exists a finite window `E : Finset ℤ`
separating all distinct configurations at some integer time `n : ℤ`. -/
@[expose] def IsExpansive {S : Type*} (θ : ℤ → GradedLocalRule S) : Prop :=
  ∃ (hbij : Function.Bijective (globalTransition θ)) (E : Finset ℤ),
    ∀ c e : ℤ → S, c ≠ e →
      ∃ n : ℤ,
        (Equiv.ofBijective (globalTransition θ) hbij ^ n) e ∉
          cylinder ((Equiv.ofBijective (globalTransition θ) hbij ^ n) c) E

/-- Definitional expansion of `IsExpansive`. -/
theorem isExpansive_def {S : Type*} (θ : ℤ → GradedLocalRule S) :
    IsExpansive θ =
      ∃ (hbij : Function.Bijective (globalTransition θ)) (E : Finset ℤ),
        ∀ c e : ℤ → S, c ≠ e →
          ∃ n : ℤ,
            (Equiv.ofBijective (globalTransition θ) hbij ^ n) e ∉
              cylinder ((Equiv.ofBijective (globalTransition θ) hbij ^ n) c) E := rfl

/-- A configuration `c : ℤ → S` is temporally recurrent under `H_θ` if for every finite domain
`D : Finset ℤ` there exists `n > 0` such that `H_θ^[n](c) ∈ Cyl(c, D)`. -/
@[expose] def IsTemporallyRecurrent {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) : Prop :=
  ∀ D : Finset ℤ, ∃ n : ℕ, 0 < n ∧ (globalTransition θ)^[n] c ∈ cylinder c D

/-- Definitional expansion of `IsTemporallyRecurrent`. -/
theorem isTemporallyRecurrent_def {S : Type*} (θ : ℤ → GradedLocalRule S) (c : ℤ → S) :
    IsTemporallyRecurrent θ c =
      ∀ D : Finset ℤ, ∃ n : ℕ, 0 < n ∧ (globalTransition θ)^[n] c ∈ cylinder c D := rfl

end Papers.arxiv_2507_06896
