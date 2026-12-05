module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On Laplace transform on
   semitattices", arXiv:2512.06857, https://arxiv.org/abs/2512.06857v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SemicharacterLaplace
public import PaperLib.Topology.Algebra.LawsonSemilattice
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Semicharacters and Laplace Transforms on Discrete Union Semilattices

This module formalizes Section 1 and Section 2.1 of A. R. Mirotin, *"On Laplace transform on
semilattices"* (`arXiv:2512.06857v1`), under standard Lean axioms:

- **Section 1 (Semicharacters and Bourbaki/Borel Laplace transforms)**:
  - Characterization of bounded complex semicharacters on a monoid (`semicharacter_spec_iff`,
    `semicharacter_mul`, `semicharacter_one`, `semicharacter_bounded`).
  - The Bourbaki Laplace transform (`bourbakiLaplaceTransform`) of a measure against a
    semicharacter on a commutative monoid, with unfolding/integral lemmas and Bochner
    integrability for continuous semicharacters against finite Borel measures
    (`bourbakiLaplaceTransform_integrable_of_isFiniteMeasure`).
  - Uniqueness of the trivial continuous semicharacter `1` on the compact topological min-interval
    semilattice `UnitIntervalMin` (`unitIntervalMin_continuous_semicharacter_unique`,
    `unitIntervalMin_continuous_semicharacter_eq_one`).
  - The Borel Laplace transform (`borelLaplaceTransform`) and its domain `BorelLaplaceDomain` of
    measurable integrable semicharacters (`mem_borelLaplaceDomain_iff`,
    `mem_borelLaplaceDomain_of_isFiniteMeasure`).
- **Section 2.1 (Semicharacters of discrete union semilattices)**:
  - Value dichotomy `{0, 1}` for semicharacters on any union semilattice `SetSemilattice S` and
    vanishing witness for nontrivial semicharacters (`setSemilattice_semicharacter_zero_or_one`).
  - Complete support-set classification of semicharacters on union semilattices of finite sets
    (`discreteSemilattice_semicharacter_eq_supportIndicator`,
    `discreteSemilattice_semicharacter_iff`), complementing
    `SetSemilattice.supportSet_supportIndicatorSemichar_subset`.
  - Concrete counterexample on `Bool` (`discreteSemilattice_empty_support_counterexample`) showing
    that restricting support sets to nonempty subsets omits the trivial semicharacter `ψ_∅`, and
    concrete non-vacuity witness on finite subsets of `ℕ`
    (`discreteSemilattice_nonvacuity_witness`).

## Main declarations

- `semicharacter_mul`, `semicharacter_one`, `semicharacter_bounded`, `semicharacter_spec_iff`.
- `bourbakiLaplaceTransform`, `bourbakiLaplaceTransform_def`, `bourbakiLaplaceTransform_apply`,
  `bourbakiLaplaceTransform_eq_integral`, `bourbakiLaplaceTransform_integrable_of_isFiniteMeasure`.
- `unitIntervalMin_continuous_semicharacter_eq_one`,
  `unitIntervalMin_continuous_semicharacter_unique`.
- `BorelLaplaceDomain`, `borelLaplaceDomain_def`, `mem_borelLaplaceDomain_iff`,
  `borelLaplaceTransform`, `borelLaplaceTransform_def`, `borelLaplaceTransform_apply`,
  `borelLaplaceTransform_eq_integral`, `mem_borelLaplaceDomain_of_isFiniteMeasure`,
  `mem_borelLaplaceDomain_of_continuous`.
- `setSemilattice_semicharacter_zero_or_one`,
  `setSemilattice_semicharacter_exists_zero_of_ne_one`.
- `discreteSemilattice_semicharacter_eq_supportIndicator`, `discreteSemilattice_semicharacter_iff`,
  `discreteSemilattice_semicharacter_iff_exists_supportIndicator`.
- `instIsUnionSemilatticeUniv`, `discreteSemilattice_empty_support_counterexample`,
  `finiteSubsets`, `finiteSubsets_def`, `mem_finiteSubsets_iff`,
  `instIsUnionSemilatticeFiniteSubsets`, `discreteSemilattice_nonvacuity_witness`.

## Source correspondence

- `LaplaceTr.tex` (`arXiv:2512.06857v1`):
  - Section 1, Eq. `(1.1)` (`\ref{semichar}`): `semicharacter_spec_iff`, `semicharacter_mul`,
    `semicharacter_one`, `semicharacter_bounded`.
  - Section 1, Eq. `(1.2)` (`\ref{generalLaplace}`): `bourbakiLaplaceTransform`,
    `bourbakiLaplaceTransform_def`, `bourbakiLaplaceTransform_apply`,
    `bourbakiLaplaceTransform_eq_integral`,
    `bourbakiLaplaceTransform_integrable_of_isFiniteMeasure`.
  - Section 1, continuous semicharacters on $\mathbb{I}_{\min}$ (`LaplaceTr.tex:95`):
    `unitIntervalMin_continuous_semicharacter_unique`,
    `unitIntervalMin_continuous_semicharacter_eq_one`.
  - Section 1, Definition `\ref{df:LaplaseTrans}` (`LaplaceTr.tex:101-103`):
    `BorelLaplaceDomain`, `borelLaplaceDomain_def`, `mem_borelLaplaceDomain_iff`,
    `borelLaplaceTransform`, `borelLaplaceTransform_def`, `borelLaplaceTransform_apply`,
    `borelLaplaceTransform_eq_integral`, `mem_borelLaplaceDomain_of_isFiniteMeasure`.
  - Section 2.1, `{0, 1}`-valuedness (`LaplaceTr.tex:122`):
    `setSemilattice_semicharacter_zero_or_one`.
  - Section 2.1, Proposition `\ref{pr:semichar}` (`LaplaceTr.tex:128-138`):
    `discreteSemilattice_semicharacter_eq_supportIndicator`,
    `discreteSemilattice_semicharacter_iff`, together with
    `SetSemilattice.supportSet_supportIndicatorSemichar_subset` for $M_{\psi_X} \subseteq X$.
  - Section 2.1, support representation remark (`LaplaceTr.tex:157-166`):
    `discreteSemilattice_empty_support_counterexample`, `discreteSemilattice_nonvacuity_witness`.

## Formalization notes

- **Section 2.1, support-set representation (`LaplaceTr.tex:166`, `arXiv:2512.06857v1`)**:
  Following Proposition `\ref{pr:semichar}`, the text states that the general form of semicharacters
  of $\mathcal{S}$ is $\psi_X$ where $X$ is any *nonempty* subset of $M$. However, since
  $\varnothing \in \mathcal{S}$, setting $X = \varnothing$ defines a valid semicharacter
  $\psi_\varnothing$ with $\psi_\varnothing(\varnothing) = 1$ and $\psi_\varnothing(A) = 0$ for all
  nonempty $A \in \mathcal{S}$. Whenever $\mathcal{S}$ contains at least one nonempty set (e.g.,
  $\mathcal{S} = \mathcal{P}(\mathrm{Bool})$), $\psi_\varnothing \neq \psi_X$ for every nonempty
  $X \subseteq M$, as formalized in `discreteSemilattice_empty_support_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2512_06857

/-! ### Section 1: Semicharacters and Bourbaki / Borel Laplace Transforms -/

section Semicharacters

variable {S : Type*} [Monoid S]

/-- Multiplicativity of a complex semicharacter on a monoid. -/
theorem semicharacter_mul (ψ : Semicharacter S) (x y : S) :
    ψ (x * y) = ψ x * ψ y :=
  ψ.map_mul x y

/-- Identity preservation of a complex semicharacter on a monoid. -/
theorem semicharacter_one (ψ : Semicharacter S) :
    ψ 1 = 1 :=
  ψ.map_one

/-- Uniform norm boundedness of a complex semicharacter on a monoid. -/
theorem semicharacter_bounded (ψ : Semicharacter S) :
    ∃ C : ℝ, ∀ x : S, ‖ψ x‖ ≤ C :=
  ψ.bounded

/-- Characterization of complex semicharacters on a monoid `S`: a function `ψ : S → ℂ` is the
coercion of a `Semicharacter S` if and only if it is uniformly norm-bounded, multiplicative, and
maps `1` to `1`. -/
theorem semicharacter_spec_iff (ψ : S → ℂ) :
    (∃ χ : Semicharacter S, (χ : S → ℂ) = ψ) ↔
      (∃ C : ℝ, ∀ x : S, ‖ψ x‖ ≤ C) ∧ (∀ x y : S, ψ (x * y) = ψ x * ψ y) ∧ ψ 1 = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨χ, rfl⟩
    exact ⟨χ.bounded, χ.map_mul, χ.map_one⟩
  · rintro ⟨hC, hmul, hone⟩
    exact ⟨{ toFun := ψ, map_one' := hone, map_mul' := hmul, bounded' := hC }, rfl⟩

end Semicharacters

section BourbakiLaplace

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [CommMonoid S]

omit [TopologicalSpace S] in
/-- The Bourbaki Laplace transform of a measure `μ` evaluated at a semicharacter `ψ` on a
topological commutative monoid `S`, given by `measureLaplaceTransform μ ψ`. -/
noncomputable def bourbakiLaplaceTransform (μ : Measure S) (ψ : Semicharacter S) : ℂ :=
  measureLaplaceTransform μ ψ

omit [TopologicalSpace S] in
/-- Definitional unfolding of `bourbakiLaplaceTransform`. -/
theorem bourbakiLaplaceTransform_def (μ : Measure S) (ψ : Semicharacter S) :
    bourbakiLaplaceTransform μ ψ = measureLaplaceTransform μ ψ := rfl

omit [TopologicalSpace S] in
/-- Pointwise evaluation of `bourbakiLaplaceTransform`. -/
@[simp, grind =]
theorem bourbakiLaplaceTransform_apply (μ : Measure S) (ψ : Semicharacter S) :
    bourbakiLaplaceTransform μ ψ = measureLaplaceTransform μ ψ := rfl

omit [TopologicalSpace S] in
/-- Integral representation of `bourbakiLaplaceTransform`. -/
theorem bourbakiLaplaceTransform_eq_integral (μ : Measure S) (ψ : Semicharacter S) :
    bourbakiLaplaceTransform μ ψ = ∫ g : S, ψ g ∂μ :=
  measureLaplaceTransform_apply μ ψ

/-- Every continuous semicharacter `ψ` on a topological commutative monoid `S` equipped with an
open-measurable σ-algebra is Bochner integrable with respect to any finite measure `μ`. -/
theorem bourbakiLaplaceTransform_integrable_of_isFiniteMeasure
    [OpensMeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    {ψ : Semicharacter S} (hψ : Continuous (ψ : S → ℂ)) :
    Integrable (ψ : S → ℂ) μ :=
  integrable_semicharacter_of_isFiniteMeasure μ hψ.measurable

end BourbakiLaplace

section UnitIntervalMin

/-- Every continuous complex semicharacter on `UnitIntervalMin` evaluates to `1` everywhere. -/
theorem unitIntervalMin_continuous_semicharacter_eq_one
    (ψ : Semicharacter UnitIntervalMin) (hψ : Continuous (ψ : UnitIntervalMin → ℂ))
    (x : UnitIntervalMin) :
    ψ x = 1 :=
  UnitIntervalMin.eq_one_of_continuous ψ hψ x

/-- The trivial semicharacter `1` is the unique continuous complex semicharacter on
`UnitIntervalMin`. -/
theorem unitIntervalMin_continuous_semicharacter_unique
    (ψ : Semicharacter UnitIntervalMin) (hψ : Continuous (ψ : UnitIntervalMin → ℂ)) :
    ψ = 1 := by
  ext x
  simp [unitIntervalMin_continuous_semicharacter_eq_one ψ hψ x]

end UnitIntervalMin

section BorelLaplace

variable {S : Type*} [MeasurableSpace S] [CommMonoid S]

/-- The domain of the Borel Laplace transform of a measure `μ` on a measurable commutative
monoid `S`, consisting of all measurable `μ`-integrable semicharacters on `S`. -/
def BorelLaplaceDomain (μ : Measure S) : Set (Semicharacter S) :=
  {ψ : Semicharacter S | IntegrableSemicharacter μ ψ}

/-- Definitional unfolding of `BorelLaplaceDomain`. -/
theorem borelLaplaceDomain_def (μ : Measure S) :
    BorelLaplaceDomain μ = {ψ : Semicharacter S | IntegrableSemicharacter μ ψ} := rfl

/-- Membership characterization for `BorelLaplaceDomain`. -/
@[simp, grind =]
theorem mem_borelLaplaceDomain_iff (μ : Measure S) (ψ : Semicharacter S) :
    ψ ∈ BorelLaplaceDomain μ ↔ IntegrableSemicharacter μ ψ := Iff.rfl

/-- The Borel Laplace transform of a Borel measure `μ` on a measurable commutative monoid `S`
evaluated at a semicharacter `ψ : Semicharacter S`. -/
noncomputable def borelLaplaceTransform (μ : Measure S) (ψ : Semicharacter S) : ℂ :=
  measureLaplaceTransform μ ψ

/-- Definitional unfolding of `borelLaplaceTransform`. -/
theorem borelLaplaceTransform_def (μ : Measure S) (ψ : Semicharacter S) :
    borelLaplaceTransform μ ψ = measureLaplaceTransform μ ψ := rfl

/-- Pointwise evaluation of `borelLaplaceTransform`. -/
@[simp, grind =]
theorem borelLaplaceTransform_apply (μ : Measure S) (ψ : Semicharacter S) :
    borelLaplaceTransform μ ψ = measureLaplaceTransform μ ψ := rfl

/-- Integral representation of `borelLaplaceTransform`. -/
theorem borelLaplaceTransform_eq_integral (μ : Measure S) (ψ : Semicharacter S) :
    borelLaplaceTransform μ ψ = ∫ g : S, ψ g ∂μ :=
  measureLaplaceTransform_apply μ ψ

/-- Every measurable semicharacter belongs to `BorelLaplaceDomain μ` whenever `μ` is finite. -/
theorem mem_borelLaplaceDomain_of_isFiniteMeasure (μ : Measure S) [IsFiniteMeasure μ]
    {ψ : Semicharacter S} (hψ : Measurable (ψ : S → ℂ)) :
    ψ ∈ BorelLaplaceDomain μ :=
  ⟨hψ, integrable_semicharacter_of_isFiniteMeasure μ hψ⟩

/-- Every continuous semicharacter on a topological commutative monoid with open-measurable
sets belongs to `BorelLaplaceDomain μ` whenever `μ` is finite. -/
theorem mem_borelLaplaceDomain_of_continuous [TopologicalSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] {ψ : Semicharacter S}
    (hψ : Continuous (ψ : S → ℂ)) :
    ψ ∈ BorelLaplaceDomain μ :=
  mem_borelLaplaceDomain_of_isFiniteMeasure μ hψ.measurable

end BorelLaplace

/-! ### Section 2.1: Semicharacters of Discrete Union Semilattices -/

section DiscreteSemilattice

/-- Every semicharacter `ψ` on a union semilattice `SetSemilattice S` takes values only in
`{0, 1}`, and every semicharacter distinct from `1` vanishes at some member of
`SetSemilattice S`. -/
theorem setSemilattice_semicharacter_zero_or_one {M : Type*} {S : Set (Set M)}
    [IsUnionSemilattice S] (ψ : Semicharacter (SetSemilattice S)) :
    (∀ A : SetSemilattice S, ψ A = 0 ∨ ψ A = 1) ∧
      (ψ ≠ 1 → ∃ A : SetSemilattice S, ψ A = 0) := by
  have hzo : ∀ A : SetSemilattice S, ψ A = 0 ∨ ψ A = 1 := fun A ↦
    ψ.eq_zero_or_one_of_isIdempotentElem (SetSemilattice.isIdempotentElem A)
  refine ⟨hzo, fun hne ↦ ?_⟩
  by_contra hno
  push Not at hno
  apply hne
  ext A
  simp [(hzo A).resolve_left (hno A)]

/-- Any semicharacter on a union semilattice `SetSemilattice S` distinct from `1` vanishes at some
element of `SetSemilattice S`. -/
theorem setSemilattice_semicharacter_exists_zero_of_ne_one {M : Type*} {S : Set (Set M)}
    [IsUnionSemilattice S] {ψ : Semicharacter (SetSemilattice S)} (hne : ψ ≠ 1) :
    ∃ A : SetSemilattice S, ψ A = 0 :=
  (setSemilattice_semicharacter_zero_or_one ψ).2 hne

/-- Every semicharacter `ψ` on a union semilattice `SetSemilattice S` of finite sets coincides
with the support indicator semicharacter of its support set `SetSemilattice.supportSet ψ`. -/
theorem discreteSemilattice_semicharacter_eq_supportIndicator {M : Type*} {S : Set (Set M)}
    [IsUnionSemilattice S] (hfin : ∀ A ∈ S, A.Finite)
    (ψ : Semicharacter (SetSemilattice S)) :
    ψ = SetSemilattice.supportIndicatorSemichar S (SetSemilattice.supportSet ψ) :=
  SetSemilattice.eq_supportIndicatorSemichar_of_finite hfin ψ

/-- Full characterization of semicharacters on a union semilattice `SetSemilattice S` of finite
sets: a function `φ : SetSemilattice S → ℂ` preserves binary joins and sends `⊥` to `1` if and
only if there exists a support subset `M_φ : Set M` such that `φ A = 1` when `(A : Set M) ⊆ M_φ`
and `φ A = 0` otherwise. -/
theorem discreteSemilattice_semicharacter_iff {M : Type*} {S : Set (Set M)}
    [IsUnionSemilattice S] (hfin : ∀ A ∈ S, A.Finite)
    (φ : SetSemilattice S → ℂ) :
    ((∀ A B : SetSemilattice S, φ (A ⊔ B) = φ A * φ B) ∧ φ ⊥ = 1) ↔
      ∃ M_φ : Set M, ∀ A : SetSemilattice S,
        φ A = @ite ℂ ((A : Set M) ⊆ M_φ) (Classical.propDecidable _) 1 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hsup, hbot⟩
    let ψ : Semicharacter (SetSemilattice S) :=
      Semicharacter.ofIdempotentMonoidHom
        { toFun := φ
          map_one' := hbot
          map_mul' := hsup }
        SetSemilattice.isIdempotentElem
    refine ⟨SetSemilattice.supportSet ψ, fun A ↦ ?_⟩
    have heq := discreteSemilattice_semicharacter_eq_supportIndicator hfin ψ
    have hA := DFunLike.congr_fun heq A
    rw [SetSemilattice.supportIndicatorSemichar_def] at hA
    exact hA
  · rintro ⟨M_φ, hM⟩
    let χ := SetSemilattice.supportIndicatorSemichar S M_φ
    have hφ : ∀ A : SetSemilattice S, φ A = χ A := fun A ↦ by
      rw [SetSemilattice.supportIndicatorSemichar_def]
      exact hM A
    refine ⟨fun A B ↦ ?_, ?_⟩
    · rw [hφ (A ⊔ B), hφ A, hφ B]
      exact χ.map_mul A B
    · rw [hφ ⊥]
      exact χ.map_one

/-- Support-indicator form of `discreteSemilattice_semicharacter_iff`: a function
`φ : SetSemilattice S → ℂ` preserves binary joins and sends `⊥` to `1` if and only if it is the
coercion of `SetSemilattice.supportIndicatorSemichar S M_φ` for some `M_φ : Set M`. -/
theorem discreteSemilattice_semicharacter_iff_exists_supportIndicator {M : Type*}
    {S : Set (Set M)} [IsUnionSemilattice S] (hfin : ∀ A ∈ S, A.Finite)
    (φ : SetSemilattice S → ℂ) :
    ((∀ A B : SetSemilattice S, φ (A ⊔ B) = φ A * φ B) ∧ φ ⊥ = 1) ↔
      ∃ M_φ : Set M,
        (SetSemilattice.supportIndicatorSemichar S M_φ : SetSemilattice S → ℂ) = φ := by
  rw [discreteSemilattice_semicharacter_iff hfin φ]
  constructor
  · rintro ⟨M_φ, hM⟩
    refine ⟨M_φ, funext fun A ↦ ?_⟩
    rw [SetSemilattice.supportIndicatorSemichar_def]
    exact (hM A).symm
  · rintro ⟨M_φ, rfl⟩
    refine ⟨M_φ, fun A ↦ ?_⟩
    rw [SetSemilattice.supportIndicatorSemichar_def]

end DiscreteSemilattice

section ExamplesAndCounterexamples

/-- The full powerset `Set.univ : Set (Set M)` is a union semilattice on any type `M`. -/
scoped instance instIsUnionSemilatticeUniv {M : Type*} :
    IsUnionSemilattice (Set.univ : Set (Set M)) where
  empty_mem := Set.mem_univ ∅
  union_mem _ _ _ _ := Set.mem_univ _

/-- Counterexample showing that restricting support sets `X` to nonempty subsets of `M` omits the
trivial semicharacter `ψ_∅`: on `S = (Set.univ : Set (Set Bool))`, `S` is a union semilattice of
finite sets and `SetSemilattice.supportIndicatorSemichar S (∅ : Set Bool)` is a genuine
`Semicharacter (SetSemilattice S)` not equal to `SetSemilattice.supportIndicatorSemichar S X` for
any nonempty `X : Set Bool`. -/
theorem discreteSemilattice_empty_support_counterexample :
    IsUnionSemilattice (Set.univ : Set (Set Bool)) ∧
      (∀ A ∈ (Set.univ : Set (Set Bool)), A.Finite) ∧
      ∀ X : Set Bool, X.Nonempty →
        SetSemilattice.supportIndicatorSemichar (Set.univ : Set (Set Bool)) (∅ : Set Bool) ≠
          SetSemilattice.supportIndicatorSemichar (Set.univ : Set (Set Bool)) X := by
  refine ⟨inferInstance, fun A _ ↦ Set.toFinite A, ?_⟩
  rintro X ⟨b, hb⟩ hEq
  let A : SetSemilattice (Set.univ : Set (Set Bool)) := ⟨{b}, Set.mem_univ _⟩
  have hval := DFunLike.congr_fun hEq A
  classical
  rw [SetSemilattice.supportIndicatorSemichar_apply,
    SetSemilattice.supportIndicatorSemichar_apply] at hval
  have hnot : ¬ (({b} : Set Bool) ⊆ ∅) := by simp
  have hsub : ({b} : Set Bool) ⊆ X := Set.singleton_subset_iff.mpr hb
  simp [A, hnot, hsub] at hval

/-- The union semilattice of all finite subsets of a type `M`. -/
def finiteSubsets (M : Type*) : Set (Set M) :=
  {A : Set M | A.Finite}

/-- Definitional unfolding of `finiteSubsets`. -/
theorem finiteSubsets_def (M : Type*) :
    finiteSubsets M = {A : Set M | A.Finite} := rfl

/-- Membership characterization for `finiteSubsets`. -/
@[simp, grind =]
theorem mem_finiteSubsets_iff (M : Type*) (A : Set M) :
    A ∈ finiteSubsets M ↔ A.Finite := Iff.rfl

/-- `finiteSubsets M` forms a union semilattice on any type `M`. -/
instance instIsUnionSemilatticeFiniteSubsets {M : Type*} :
    IsUnionSemilattice (finiteSubsets M) where
  empty_mem := Set.finite_empty
  union_mem _ _ hA hB := hA.union hB

/-- Concrete non-vacuity witness on the infinite ambient type `ℕ`: the family `finiteSubsets ℕ`
is a union semilattice of finite sets, and the support indicator semicharacter associated with the
infinite set `{n : ℕ | Even n}` has support set `{n : ℕ | Even n}` and satisfies
`discreteSemilattice_semicharacter_eq_supportIndicator`. -/
theorem discreteSemilattice_nonvacuity_witness :
    IsUnionSemilattice (finiteSubsets ℕ) ∧
      (∀ A ∈ finiteSubsets ℕ, A.Finite) ∧
      SetSemilattice.supportSet
          (SetSemilattice.supportIndicatorSemichar (finiteSubsets ℕ) {n : ℕ | Even n}) =
        {n : ℕ | Even n} ∧
      SetSemilattice.supportIndicatorSemichar (finiteSubsets ℕ) {n : ℕ | Even n} =
        SetSemilattice.supportIndicatorSemichar (finiteSubsets ℕ)
          (SetSemilattice.supportSet
            (SetSemilattice.supportIndicatorSemichar (finiteSubsets ℕ) {n : ℕ | Even n})) := by
  let S := finiteSubsets ℕ
  let X : Set ℕ := {n : ℕ | Even n}
  let ψ : Semicharacter (SetSemilattice S) := SetSemilattice.supportIndicatorSemichar S X
  have hfin : ∀ A ∈ S, A.Finite := fun _ hA ↦ hA
  have hsupp : SetSemilattice.supportSet ψ = X := by
    refine Set.Subset.antisymm (SetSemilattice.supportSet_supportIndicatorSemichar_subset X) ?_
    intro n hn
    rw [SetSemilattice.mem_supportSet_iff]
    refine ⟨⟨{n}, Set.finite_singleton n⟩, Set.mem_singleton n, ?_⟩
    classical
    rw [SetSemilattice.supportIndicatorSemichar_apply]
    have hsub : ({n} : Set ℕ) ⊆ X := Set.singleton_subset_iff.mpr hn
    simp [hsub]
  exact ⟨inferInstance, hfin, hsupp, discreteSemilattice_semicharacter_eq_supportIndicator hfin ψ⟩

end ExamplesAndCounterexamples

end Papers.arxiv_2512_06857
