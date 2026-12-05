module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Battilotti, Rosapia Lauro Grotto,
   "Establishing a pre-logical setting in a quantum model of psycho-analytic theory",
   arXiv:2511.04708 (v1), https://arxiv.org/abs/2511.04708. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_04708/README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Infinite Singletons, Basic Logic Quantifier Reflection, and Closed-Term Characterization

This module formalizes Section 2 (`\section{Coherence conditions}`) of Battilotti and Lauro Grotto
(`arXiv:2511.04708v1`):

1. **Intensional vs. extensional singletons (`\subsection{Coherence by infinite singletons}`)**:
   - `IsInfiniteSingletonOn ℱ V` and `IsInfiniteSingleton V` model Equation (1), requiring the
     equivalence
     $(\forall x \in V) A(x) \equiv (\exists x \in V) A(x)$ for every formula $A$
     (either relative to an intensional formula class $\mathcal{F}$ or over all
     predicates on the carrier $U$).
   - `IsExtensionalSingletonBy C D` and `IsExtensionalSingleton D` model Equation (2), requiring
     $z \in D \vdash z = u$ for some closed term $u \in C$.
   - The displacement property (`displacement_of_isInfiniteSingletonOn`,
     `displacement_of_isInfiniteSingleton`): if $z \in U$ and $A(z)$, then $(\exists x \in U) A(x)$
     and hence $(\forall x \in U) A(x)$.
   - Equality collapse under arbitrary predicates (`exists_eq_iff_forall_eq_of_isInfiniteSingleton`,
     `eq_of_mem_of_isInfiniteSingleton`, `isInfiniteSingleton_iff_nonempty_and_subsingleton`) versus
     intensional separation (`isInfiniteSingletonOn_indistinguishable`,
     `exists_isInfiniteSingletonOn_not_isExtensionalSingletonBy`,
     `exists_infinite_isInfiniteSingletonOn_not_isExtensionalSingletonBy`) when formulas do not
     separate indistinguishable elements or closed terms do not exhaust the domain.
   - Condensation in the symmetric mode (`condensation_of_no_exclusion`): when membership exclusion
     $z \notin V$ is impossible for elements of $U$ and conversely, any two domains condense into a
     single domain $U = V$.
2. **Basic Logic quantifier reflection and closed-term completeness
   (`\subsection{Looking for the right amount of coherence in logic}`)**:
   - `forallDom D A`, `existsDom D A`, `forallOmega C A`, and `existsOmega C A` together with their
     Basic Logic reflection equations (Equations (3)–(6)) both in predicate semantics and in an
     abstract Basic Logic sequent consequence calculus `QuantifierReflectionCalculus`.
   - Finite-domain and singleton-domain specializations of $\forall_\omega$ and $\exists_\omega$ to
     finite additive conjunctions and disjunctions (`forallOmega_finset_iff`,
     `existsOmega_finset_iff`, `forallOmega_singleton_iff`, `existsOmega_singleton_iff`).
   - Equivalence of $(\forall x \in D) A(x)$ and $(\forall_\omega x \in D) A(x)$ if and only if
     $z \in D \vdash (\exists_\omega x \in D) (x = z)$ (`\label{propequiv}`,
     `forallDom_iff_forallOmega_forall_iff`,
     `QuantifierReflectionCalculus.forall_equiv_forallOmega_iff`), together with concrete positive
     and separating `QuantifierReflectionCalculus` instantiations.

## Main declarations

- `Papers.arxiv_2511_04708.IsInfiniteSingletonOn`, `IsInfiniteSingleton`
- `Papers.arxiv_2511_04708.IsExtensionalSingletonBy`, `IsExtensionalSingleton`
- `Papers.arxiv_2511_04708.displacement_of_isInfiniteSingleton`,
  `eq_of_mem_of_isInfiniteSingleton`, `condensation_of_no_exclusion`
- `Papers.arxiv_2511_04708.exists_isInfiniteSingletonOn_not_isExtensionalSingletonBy`,
  `exists_infinite_isInfiniteSingletonOn_not_isExtensionalSingletonBy`
- `Papers.arxiv_2511_04708.forallDom`, `existsDom`, `forallOmega`, `existsOmega`
- `Papers.arxiv_2511_04708.forallDom_iff_forallOmega_forall_iff`
- `Papers.arxiv_2511_04708.QuantifierReflectionCalculus`,
  `QuantifierReflectionCalculus.forall_equiv_forallOmega_iff`
- `Papers.arxiv_2511_04708.exists_quantifierReflectionCalculus_not_forall_equiv_forallOmega`,
  `exists_quantifierReflectionCalculus_forall_equiv_forallOmega`

## Source correspondence

- `giuliarosa.tex` (`arXiv:2511.04708v1`):
  - Equation (1), `\label{infsingl}` (lines 101–103): `IsInfiniteSingletonOn`,
    `IsInfiniteSingleton`, `isInfiniteSingleton_iff`.
  - Equation (2), `\label{extsingl}` (lines 106–108): `IsExtensionalSingletonBy`,
    `IsExtensionalSingleton`, `exists_isInfiniteSingletonOn_not_isExtensionalSingletonBy`,
    `exists_infinite_isInfiniteSingletonOn_not_isExtensionalSingletonBy`.
  - Displacement and condensation (lines 143–147): `displacement_of_isInfiniteSingletonOn`,
    `displacement_of_isInfiniteSingleton`, `condensation_of_no_exclusion`.
  - Equation (3), `\label{defforall}` (lines 166–168): `defforall_iff`,
    `QuantifierReflectionCalculus.entails_qForall_iff`.
  - Equation (4), `\label{defexists}` (lines 171–173): `defexists_iff`,
    `QuantifierReflectionCalculus.qExists_entails_iff`.
  - Equation (5), `\label{defforallomega}` (lines 176–178): `defforallomega_iff`,
    `forallOmega_finset_iff`, `forallOmega_singleton_iff`,
    `QuantifierReflectionCalculus.entails_qForallOmega_iff`.
  - Equation (6), `\label{defexistsomega}` (lines 182–184): `defexistsomega_iff`,
    `existsOmega_finset_iff`, `existsOmega_singleton_iff`,
    `QuantifierReflectionCalculus.qExistsOmega_entails_iff`.
  - Proposition 1, `\label{propequiv}` (lines 189–204): `forallDom_imp_forallOmega`,
    `existsOmega_eq_imp_existsDom_eq`, `existsDom_eq_iff_mem`,
    `forallDom_iff_forallOmega_forall_iff`,
    `QuantifierReflectionCalculus.forall_equiv_forallOmega_iff`,
    `exists_quantifierReflectionCalculus_not_forall_equiv_forallOmega`,
    `exists_quantifierReflectionCalculus_forall_equiv_forallOmega`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2511_04708

section InfiniteSingletons

variable {U : Type*}

/-- Intensional characterization of an infinite singleton `V` relative to a family `ℱ` of formulas
on `U`: for every formula `A ∈ ℱ`, universal quantification over `V` is equivalent to existential
quantification over `V`, $(\forall x \in V) A(x) \leftrightarrow (\exists x \in V) A(x)$. -/
def IsInfiniteSingletonOn (ℱ : Set (U → Prop)) (V : Set U) : Prop :=
  ∀ A ∈ ℱ, (∀ x ∈ V, A x) ↔ (∃ x ∈ V, A x)

theorem isInfiniteSingletonOn_def (ℱ : Set (U → Prop)) (V : Set U) :
    IsInfiniteSingletonOn ℱ V = ∀ A ∈ ℱ, (∀ x ∈ V, A x) ↔ (∃ x ∈ V, A x) := by
  rfl

@[simp]
theorem isInfiniteSingletonOn_iff {ℱ : Set (U → Prop)} {V : Set U} :
    IsInfiniteSingletonOn ℱ V ↔ ∀ A ∈ ℱ, (∀ x ∈ V, A x) ↔ (∃ x ∈ V, A x) :=
  Iff.rfl

/-- Unconditional intensional characterization of an infinite singleton `V`: for every predicate
`A : U → Prop`, $(\forall x \in V) A(x) \leftrightarrow (\exists x \in V) A(x)$. -/
def IsInfiniteSingleton (V : Set U) : Prop :=
  ∀ A : U → Prop, (∀ x ∈ V, A x) ↔ (∃ x ∈ V, A x)

theorem isInfiniteSingleton_def (V : Set U) :
    IsInfiniteSingleton V = ∀ A : U → Prop, (∀ x ∈ V, A x) ↔ (∃ x ∈ V, A x) := by
  rfl

@[simp]
theorem isInfiniteSingleton_iff {V : Set U} :
    IsInfiniteSingleton V ↔ ∀ A : U → Prop, (∀ x ∈ V, A x) ↔ (∃ x ∈ V, A x) :=
  Iff.rfl

/-- Unconditional infinite singletons coincide with `IsInfiniteSingletonOn` for the universal
family of all formulas `Set.univ`. -/
theorem isInfiniteSingletonOn_univ_iff (V : Set U) :
    IsInfiniteSingletonOn Set.univ V ↔ IsInfiniteSingleton V := by
  simp [IsInfiniteSingletonOn, IsInfiniteSingleton]

/-- Every unconditional infinite singleton is an intensional infinite singleton on any formula
family `ℱ`. -/
theorem IsInfiniteSingleton.isInfiniteSingletonOn {V : Set U} (hV : IsInfiniteSingleton V)
    (ℱ : Set (U → Prop)) : IsInfiniteSingletonOn ℱ V :=
  fun A _ ↦ hV A

/-- Extensional singleton characterization of a domain `D` by a closed term `u` belonging to a set
`C` of closed terms: there exists `u ∈ C` such that every `z ∈ D` satisfies `z = u`. -/
def IsExtensionalSingletonBy (C : Set U) (D : Set U) : Prop :=
  ∃ u ∈ C, ∀ z ∈ D, z = u

theorem isExtensionalSingletonBy_def (C D : Set U) :
    IsExtensionalSingletonBy C D = ∃ u ∈ C, ∀ z ∈ D, z = u := by
  rfl

@[simp]
theorem isExtensionalSingletonBy_iff {C D : Set U} :
    IsExtensionalSingletonBy C D ↔ ∃ u ∈ C, ∀ z ∈ D, z = u :=
  Iff.rfl

/-- Extensional singleton characterization of a domain `D`: there exists a term `u : U` such that
every `z ∈ D` satisfies `z = u`. -/
def IsExtensionalSingleton (D : Set U) : Prop :=
  ∃ u : U, ∀ z ∈ D, z = u

theorem isExtensionalSingleton_def (D : Set U) :
    IsExtensionalSingleton D = ∃ u : U, ∀ z ∈ D, z = u := by
  rfl

@[simp]
theorem isExtensionalSingleton_iff {D : Set U} :
    IsExtensionalSingleton D ↔ ∃ u : U, ∀ z ∈ D, z = u :=
  Iff.rfl

/-- Extensional singletons over `Set.univ` coincide with `IsExtensionalSingleton`. -/
theorem isExtensionalSingletonBy_univ_iff (D : Set U) :
    IsExtensionalSingletonBy Set.univ D ↔ IsExtensionalSingleton D := by
  simp [IsExtensionalSingletonBy, IsExtensionalSingleton]

/-- Every unconditional infinite singleton is nonempty. -/
theorem IsInfiniteSingleton.nonempty {V : Set U} (hV : IsInfiniteSingleton V) : V.Nonempty := by
  have htrue : (∀ x ∈ V, True) ↔ (∃ x ∈ V, True) := hV (fun _ ↦ True)
  obtain ⟨x, hx, _⟩ := htrue.mp (fun _ _ ↦ trivial)
  exact ⟨x, hx⟩

/-- Every intensional infinite singleton on a formula family containing the constant true predicate
is nonempty. -/
theorem IsInfiniteSingletonOn.nonempty {ℱ : Set (U → Prop)} {V : Set U}
    (hV : IsInfiniteSingletonOn ℱ V) (htop : (fun _ : U ↦ True) ∈ ℱ) : V.Nonempty := by
  obtain ⟨x, hx, _⟩ := (hV (fun _ ↦ True) htop).mp (fun _ _ ↦ trivial)
  exact ⟨x, hx⟩

/-- Displacement principle on an intensional infinite singleton: if `z ∈ V` and `A z` holds for a
formula `A ∈ ℱ`, then `∃ x ∈ V, A x` and therefore `∀ x ∈ V, A x`. -/
theorem displacement_of_isInfiniteSingletonOn {ℱ : Set (U → Prop)} {V : Set U}
    (hV : IsInfiniteSingletonOn ℱ V) {A : U → Prop} (hA : A ∈ ℱ) {z : U} (hz : z ∈ V)
    (hAz : A z) : ∀ x ∈ V, A x :=
  (hV A hA).mpr ⟨z, hz, hAz⟩

/-- Displacement principle on an unconditional infinite singleton: if `z ∈ V` and `A z` holds,
then `∃ x ∈ V, A x` and therefore `∀ x ∈ V, A x`. -/
theorem displacement_of_isInfiniteSingleton {V : Set U} (hV : IsInfiniteSingleton V)
    {A : U → Prop} {z : U} (hz : z ∈ V) (hAz : A z) : ∀ x ∈ V, A x :=
  (hV A).mpr ⟨z, hz, hAz⟩

/-- On an unconditional infinite singleton `T`, existential equality $(\exists x \in T) (x = z)$ is
equivalent to universal equality $(\forall x \in T) (x = z)$. -/
theorem exists_eq_iff_forall_eq_of_isInfiniteSingleton {T : Set U} (hT : IsInfiniteSingleton T)
    (z : U) : (∃ x ∈ T, x = z) ↔ (∀ x ∈ T, x = z) :=
  (hT (fun x ↦ x = z)).symm

/-- Any two elements of an unconditional infinite singleton are equal, as follows from applying the
defining equivalence to the identity formula `x = z`. -/
theorem eq_of_mem_of_isInfiniteSingleton {T : Set U} (hT : IsInfiniteSingleton T)
    {y z : U} (hy : y ∈ T) (hz : z ∈ T) : y = z :=
  (exists_eq_iff_forall_eq_of_isInfiniteSingleton hT z).mp ⟨z, hz, rfl⟩ y hy

/-- Any singleton set `{u}` is an unconditional infinite singleton. -/
theorem isInfiniteSingleton_singleton (u : U) : IsInfiniteSingleton ({u} : Set U) := by
  intro A
  simp

/-- A domain `V : Set U` is an unconditional infinite singleton over all predicates `U → Prop` if
and only if `V` is nonempty and subsingleton. -/
theorem isInfiniteSingleton_iff_nonempty_and_subsingleton {V : Set U} :
    IsInfiniteSingleton V ↔ V.Nonempty ∧ V.Subsingleton := by
  refine ⟨fun hV ↦ ⟨hV.nonempty, fun y hy z hz ↦ eq_of_mem_of_isInfiniteSingleton hV hy hz⟩,
    fun ⟨⟨u, hu⟩, hsub⟩ A ↦ ⟨fun h ↦ ⟨u, hu, h u hu⟩, fun ⟨z, hz, hAz⟩ x hx ↦ ?_⟩⟩
  have hxz : x = z := hsub hx hz
  exact hxz ▸ hAz

/-- The family of formulas on `U` that are invariant on a domain `V` (i.e., do not separate elements
of `V`, modeling symmetric-mode indistinguishability on `V`). -/
def indistinguishableFormulas (V : Set U) : Set (U → Prop) :=
  {A : U → Prop | ∀ x ∈ V, ∀ y ∈ V, A x ↔ A y}

theorem indistinguishableFormulas_def (V : Set U) :
    indistinguishableFormulas V = {A : U → Prop | ∀ x ∈ V, ∀ y ∈ V, A x ↔ A y} := by
  rfl

@[simp]
theorem mem_indistinguishableFormulas_iff {V : Set U} {A : U → Prop} :
    A ∈ indistinguishableFormulas V ↔ ∀ x ∈ V, ∀ y ∈ V, A x ↔ A y :=
  Iff.rfl

/-- Every nonempty domain `V` (regardless of its cardinality) is an intensional infinite singleton
relative to the family of `V`-indistinguishable formulas `indistinguishableFormulas V`. -/
theorem isInfiniteSingletonOn_indistinguishable {V : Set U} (hV : V.Nonempty) :
    IsInfiniteSingletonOn (indistinguishableFormulas V) V := by
  intro A hA
  obtain ⟨u, hu⟩ := hV
  refine ⟨fun h ↦ ⟨u, hu, h u hu⟩, fun ⟨z, hz, hAz⟩ x hx ↦ ?_⟩
  exact (hA x hx z hz).mpr hAz

/-- Intensional versus extensional separation: whenever a domain `V` contains at least two distinct
elements (for instance, an infinite domain in the symmetric mode), `V` is an intensional infinite
singleton on `indistinguishableFormulas V` yet fails the extensional singleton condition
`z ∈ V ⊢ z = u` for every closed-term set `C`. -/
theorem not_isExtensionalSingletonBy_of_nontrivial {V : Set U} (hV : V.Nontrivial) (C : Set U) :
    ¬IsExtensionalSingletonBy C V := by
  rintro ⟨u, -, hu⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hV
  exact hxy ((hu x hx).trans (hu y hy).symm)

/-- On any carrier `U` with at least two distinct elements, `Set.univ` is an intensional infinite
singleton on `indistinguishableFormulas Set.univ` that is not an extensional singleton with respect
to any set `C` of closed terms. -/
theorem exists_isInfiniteSingletonOn_not_isExtensionalSingletonBy [Nontrivial U] (C : Set U) :
    ∃ (ℱ : Set (U → Prop)) (V : Set U),
      V.Nontrivial ∧ IsInfiniteSingletonOn ℱ V ∧ ¬IsExtensionalSingletonBy C V := by
  refine ⟨indistinguishableFormulas Set.univ, Set.univ, Set.nontrivial_univ, ?_, ?_⟩
  · exact isInfiniteSingletonOn_indistinguishable Set.univ_nonempty
  · exact not_isExtensionalSingletonBy_of_nontrivial Set.nontrivial_univ C

/-- On any infinite carrier `U`, `Set.univ` is an explicitly infinite (`Set.Infinite`) intensional
infinite singleton on `indistinguishableFormulas Set.univ` that is not an extensional singleton
with respect to any set `C` of closed terms. -/
theorem exists_infinite_isInfiniteSingletonOn_not_isExtensionalSingletonBy [Infinite U]
    (C : Set U) :
    ∃ (ℱ : Set (U → Prop)) (V : Set U),
      V.Infinite ∧ IsInfiniteSingletonOn ℱ V ∧ ¬IsExtensionalSingletonBy C V :=
  ⟨indistinguishableFormulas Set.univ, Set.univ, Set.infinite_univ,
    isInfiniteSingletonOn_indistinguishable Set.univ_nonempty,
    not_isExtensionalSingletonBy_of_nontrivial Set.nontrivial_univ C⟩

/-- Even for an unconditional infinite singleton `V = {v}`, if the closed terms `C` of the object
language do not include `v`, then `V` is not extensionally characterized by any closed term
`u ∈ C`. -/
theorem not_isExtensionalSingletonBy_singleton_of_not_mem {C : Set U} {v : U} (hv : v ∉ C) :
    ¬IsExtensionalSingletonBy C ({v} : Set U) := by
  rintro ⟨u, huC, hu⟩
  have hvu : v = u := hu v (Set.mem_singleton v)
  exact hv (hvu.symm ▸ huC)

/-- Condensation in the symmetric mode: if two domains `U₁, U₂ : Set U` cannot exclude each other's
membership (so `z ∈ U₁ ∧ z ∉ U₂` and `z ∈ U₂ ∧ z ∉ U₁` are both impossible), then `U₁` and `U₂`
condense into a single domain `U₁ = U₂`. -/
theorem condensation_of_no_exclusion {U₁ U₂ : Set U}
    (h₁₂ : ∀ z, ¬(z ∈ U₁ ∧ z ∉ U₂)) (h₂₁ : ∀ z, ¬(z ∈ U₂ ∧ z ∉ U₁)) :
    U₁ = U₂ := by
  ext z
  refine ⟨fun hz₁ ↦ Classical.byContradiction fun hz₂ ↦ h₁₂ z ⟨hz₁, hz₂⟩,
    fun hz₂ ↦ Classical.byContradiction fun hz₁ ↦ h₂₁ z ⟨hz₂, hz₁⟩⟩

end InfiniteSingletons

section BasicLogicQuantifiers

variable {U : Type*}

/-- Universal quantification $(\forall x \in D) A(x)$ over an object-language variable ranging over
a domain `D : Set U`. -/
def forallDom (D : Set U) (A : U → Prop) : Prop :=
  ∀ x ∈ D, A x

theorem forallDom_def (D : Set U) (A : U → Prop) :
    forallDom D A = ∀ x ∈ D, A x := by
  rfl

@[simp]
theorem forallDom_iff {D : Set U} {A : U → Prop} :
    forallDom D A ↔ ∀ x ∈ D, A x :=
  Iff.rfl

/-- Existential quantification $(\exists x \in D) A(x)$ over an object-language variable ranging
over a domain `D : Set U`. -/
def existsDom (D : Set U) (A : U → Prop) : Prop :=
  ∃ x ∈ D, A x

theorem existsDom_def (D : Set U) (A : U → Prop) :
    existsDom D A = ∃ x ∈ D, A x := by
  rfl

@[simp]
theorem existsDom_iff {D : Set U} {A : U → Prop} :
    existsDom D A ↔ ∃ x ∈ D, A x :=
  Iff.rfl

/-- The omega-universal quantifier $(\forall_\omega x \in D) A(x)$, defined over the set `C` of
closed terms denoting parameters in the domain. -/
def forallOmega (C : Set U) (A : U → Prop) : Prop :=
  ∀ t ∈ C, A t

theorem forallOmega_def (C : Set U) (A : U → Prop) :
    forallOmega C A = ∀ t ∈ C, A t := by
  rfl

@[simp]
theorem forallOmega_iff {C : Set U} {A : U → Prop} :
    forallOmega C A ↔ ∀ t ∈ C, A t :=
  Iff.rfl

/-- The dual omega-existential quantifier $(\exists_\omega x \in D) A(x)$, defined over the set `C`
of closed terms denoting parameters in the domain. -/
def existsOmega (C : Set U) (A : U → Prop) : Prop :=
  ∃ t ∈ C, A t

theorem existsOmega_def (C : Set U) (A : U → Prop) :
    existsOmega C A = ∃ t ∈ C, A t := by
  rfl

@[simp]
theorem existsOmega_iff {C : Set U} {A : U → Prop} :
    existsOmega C A ↔ ∃ t ∈ C, A t :=
  Iff.rfl

/-- Basic Logic reflection equation for the universal quantifier on a domain `D`:
$\Gamma \vdash (\forall x \in D) A(x) \iff \forall z,\; (\Gamma \wedge z \in D \to A(z))$, where
$\Gamma$ is closed with respect to the free variable $z$. -/
theorem defforall_iff (Γ : Prop) (D : Set U) (A : U → Prop) :
    (Γ → forallDom D A) ↔ ∀ z : U, Γ ∧ z ∈ D → A z := by
  simp only [forallDom_iff]
  exact ⟨fun h z ⟨hΓ, hz⟩ ↦ h hΓ z hz, fun h hΓ z hz ↦ h z ⟨hΓ, hz⟩⟩

/-- Basic Logic reflection equation for the existential quantifier on a domain `D`:
$(\exists x \in D) A(x) \vdash \Delta \iff \forall z,\; (A(z) \wedge z \in D \to \Delta)$, where
$\Delta$ is closed with respect to the free variable $z$. -/
theorem defexists_iff (D : Set U) (A : U → Prop) (Δ : Prop) :
    (existsDom D A → Δ) ↔ ∀ z : U, A z ∧ z ∈ D → Δ := by
  simp only [existsDom_iff]
  exact ⟨fun h z ⟨hAz, hz⟩ ↦ h ⟨z, hz, hAz⟩, fun h ⟨z, hz, hAz⟩ ↦ h z ⟨hAz, hz⟩⟩

/-- Basic Logic reflection equation for the omega-universal quantifier $\forall_\omega$:
$\Gamma \vdash (\forall_\omega x \in D) A(x) \iff \forall t \in C,\; (\Gamma \to A(t))$. -/
theorem defforallomega_iff (Γ : Prop) (C : Set U) (A : U → Prop) :
    (Γ → forallOmega C A) ↔ ∀ t ∈ C, Γ → A t := by
  simp only [forallOmega_iff]
  exact ⟨fun h t ht hΓ ↦ h hΓ t ht, fun h hΓ t ht ↦ h t ht hΓ⟩

/-- Basic Logic reflection equation for the omega-existential quantifier $\exists_\omega$:
$(\exists_\omega x \in D) A(x) \vdash \Delta \iff \forall t \in C,\; (A(t) \to \Delta)$. -/
theorem defexistsomega_iff (C : Set U) (A : U → Prop) (Δ : Prop) :
    (existsOmega C A → Δ) ↔ ∀ t ∈ C, A t → Δ := by
  simp only [existsOmega_iff]
  exact ⟨fun h t ht hAt ↦ h ⟨t, ht, hAt⟩, fun h ⟨t, ht, hAt⟩ ↦ h t ht hAt⟩

/-- When the domain of closed terms is a finite set `s : Finset U`, $(\forall_\omega x \in s) A(x)$
is equivalent to the finite infimum (additive conjunction) $\bigwedge_{t \in s} A(t)$. -/
theorem forallOmega_finset_iff (s : Finset U) (A : U → Prop) :
    forallOmega (s : Set U) A ↔ (⨅ t ∈ s, A t) := by
  simp [forallOmega]

/-- When the domain of closed terms is a singleton `{u}`, $(\forall_\omega x \in \{u\}) A(x)$ is
equivalent to $A(u)$. -/
theorem forallOmega_singleton_iff (u : U) (A : U → Prop) :
    forallOmega ({u} : Set U) A ↔ A u := by
  simp [forallOmega]

/-- When the domain of closed terms is a finite set `s : Finset U`, $(\exists_\omega x \in s) A(x)$
is equivalent to the finite supremum (additive disjunction) $\bigvee_{t \in s} A(t)$. -/
theorem existsOmega_finset_iff (s : Finset U) (A : U → Prop) :
    existsOmega (s : Set U) A ↔ (⨆ t ∈ s, A t) := by
  simp [existsOmega]

/-- When the domain of closed terms is a singleton `{u}`, $(\exists_\omega x \in \{u\}) A(x)$ is
equivalent to $A(u)$. -/
theorem existsOmega_singleton_iff (u : U) (A : U → Prop) :
    existsOmega ({u} : Set U) A ↔ A u := by
  simp [existsOmega]

/-- Unconditional measurement sequent: whenever every closed term in `C` denotes an element of `D`
(`C ⊆ D`), $(\forall x \in D) A(x)$ entails $(\forall_\omega x \in D) A(x)$ for every formula `A`.
-/
theorem forallDom_imp_forallOmega {C D : Set U} (hCD : C ⊆ D) (A : U → Prop) :
    forallDom D A → forallOmega C A :=
  fun h t ht ↦ h t (hCD ht)

/-- Dual unconditional specialization sequent: whenever `C ⊆ D`, $(\exists_\omega x \in D) (x = z)$
entails $(\exists x \in D) (x = z)$ for every `z : U`. -/
theorem existsOmega_eq_imp_existsDom_eq {C D : Set U} (hCD : C ⊆ D) (z : U) :
    existsOmega C (fun x ↦ x = z) → existsDom D (fun x ↦ x = z) := by
  rintro ⟨t, ht, htz⟩
  exact ⟨t, hCD ht, htz⟩

/-- Equivalence of $(\exists x \in D) (x = y)$ and membership $y \in D$. -/
theorem existsDom_eq_iff_mem (D : Set U) (y : U) :
    existsDom D (fun x ↦ x = y) ↔ y ∈ D := by
  simp [existsDom]

/-- Equivalence of $(\forall x \in D) A(x)$ and $(\forall_\omega x \in D) A(x)$ across all formulas
`A` when `C ⊆ D`: the two quantifiers are equivalent for every formula `A` if and only if the
membership relation $z \in D$ is fully described by closed terms in `C`, i.e.,
$\forall z,\; z \in D \to (\exists_\omega x \in C) (x = z)$. -/
theorem forallDom_iff_forallOmega_forall_iff {C D : Set U} (hCD : C ⊆ D) :
    (∀ A : U → Prop, forallDom D A ↔ forallOmega C A) ↔
      (∀ z : U, z ∈ D → existsOmega C (fun x ↦ x = z)) := by
  refine ⟨fun h z hz ↦ ?_, fun h A ↦ ⟨forallDom_imp_forallOmega hCD A, fun hω z hz ↦ ?_⟩⟩
  · -- Contrapositive proof step using A(x) := (x ≠ z) as in the source proof:
    by_contra hnot
    have hω : forallOmega C (fun x ↦ x ≠ z) := fun t ht htz ↦ hnot ⟨t, ht, htz⟩
    exact (h (fun x ↦ x ≠ z)).mpr hω z hz rfl
  · obtain ⟨t, ht, rfl⟩ := h z hz
    exact hω t ht

/-- If `D` is not exhausted by closed terms `C` (`¬D ⊆ C`), then there exists an explicit formula
`A` such that $(\forall_\omega x \in C) A(x)$ holds while $(\forall x \in D) A(x)$ fails (showing
irreversibility of the measurement sequent $(\forall x \in D) A(x) \vdash
(\forall_\omega x \in D) A(x)$). -/
theorem exists_forallOmega_and_not_forallDom_of_not_subset {C D : Set U} (hnot : ¬D ⊆ C) :
    ∃ A : U → Prop, forallOmega C A ∧ ¬forallDom D A := by
  rw [Set.not_subset] at hnot
  obtain ⟨z, hzD, hzC⟩ := hnot
  refine ⟨fun x ↦ x ≠ z, fun t ht htz ↦ hzC (htz ▸ ht), fun hall ↦ hall z hzD rfl⟩

/-- Abstract Basic Logic sequent consequence calculus over a formula poset `F` equipped with a term
carrier `U`, domain membership predicates `memDom : U → F`, equality predicates
`eqTerm : U → U → F`, internal quantifiers `qForall` and `qExists` over `D`, and parametric
omega-quantifiers `qForallOmega` and `qExistsOmega` over a set `C : Set U` of closed terms in `D`.
-/
structure QuantifierReflectionCalculus (U F : Type*) [SemilatticeInf F] [OrderTop F] where
  /-- Object-language membership formula `z ∈ D`. -/
  memDom : U → F
  /-- Object-language equality formula `x = y`. -/
  eqTerm : U → U → F
  /-- Set of closed terms denoting parameters in `D`. -/
  closedTerms : Set U
  /-- Internal universal quantifier $(\forall x \in D) A(x)$. -/
  qForall : (U → F) → F
  /-- Internal existential quantifier $(\exists x \in D) A(x)$. -/
  qExists : (U → F) → F
  /-- Parametric omega-universal quantifier $(\forall_\omega x \in D) A(x)$. -/
  qForallOmega : (U → F) → F
  /-- Parametric omega-existential quantifier $(\exists_\omega x \in D) A(x)$. -/
  qExistsOmega : (U → F) → F
  /-- Every closed term `t ∈ closedTerms` satisfies `⊢ t ∈ D`. -/
  top_le_memDom : ∀ t ∈ closedTerms, ⊤ ≤ memDom t
  /-- Reflexivity of object-language equality `⊢ u = u`. -/
  top_le_eqTerm_self : ∀ u : U, ⊤ ≤ eqTerm u u
  /-- Substitution of equals in formulas: `Γ ⊓ (t = z) ≤ A t → Γ ⊓ (t = z) ≤ A z`. -/
  subst_eqTerm : ∀ (A : U → F) (Γ : F) (t z : U), Γ ≤ A t → Γ ⊓ eqTerm t z ≤ A z
  /-- Basic Logic reflection equation for $\forall$:
  $\Gamma \vdash (\forall x \in D) A(x) \iff \forall z,\; \Gamma, z \in D \vdash A(z)$. -/
  entails_qForall_iff : ∀ (Γ : F) (A : U → F),
    Γ ≤ qForall A ↔ ∀ z : U, Γ ⊓ memDom z ≤ A z
  /-- Basic Logic reflection equation for $\exists$:
  $(\exists x \in D) A(x) \vdash \Delta \iff \forall z,\; A(z), z \in D \vdash \Delta$. -/
  qExists_entails_iff : ∀ (A : U → F) (Δ : F),
    qExists A ≤ Δ ↔ ∀ z : U, A z ⊓ memDom z ≤ Δ
  /-- Basic Logic reflection equation for $\forall_\omega$:
  $\Gamma \vdash (\forall_\omega x \in D) A(x) \iff \forall t \in C,\; \Gamma \vdash A(t)$. -/
  entails_qForallOmega_iff : ∀ (Γ : F) (A : U → F),
    Γ ≤ qForallOmega A ↔ ∀ t ∈ closedTerms, Γ ≤ A t
  /-- Dual reflection equation for $\exists_\omega$ with side context $\Gamma$:
  $\Gamma, (\exists_\omega x \in D) A(x) \vdash \Delta \iff
  \forall t \in C,\; \Gamma, A(t) \vdash \Delta$. -/
  qExistsOmega_entails_iff : ∀ (Γ : F) (A : U → F) (Δ : F),
    Γ ⊓ qExistsOmega A ≤ Δ ↔ ∀ t ∈ closedTerms, Γ ⊓ A t ≤ Δ

namespace QuantifierReflectionCalculus

variable {U F : Type*} [SemilatticeInf F] [OrderTop F]
  (K : QuantifierReflectionCalculus U F)

/-- Unconditional reflection equation for $\exists_\omega$ without side context:
$(\exists_\omega x \in D) A(x) \vdash \Delta \iff \forall t \in C,\; A(t) \vdash \Delta$. -/
theorem qExistsOmega_le_iff (A : U → F) (Δ : F) :
    K.qExistsOmega A ≤ Δ ↔ ∀ t ∈ K.closedTerms, A t ≤ Δ := by
  have h := K.qExistsOmega_entails_iff ⊤ A Δ
  simpa only [top_inf_eq] using h

/-- Elimination rule $(\forall x \in D) A(x), z \in D \vdash A(z)$. -/
theorem qForall_inf_memDom_le (A : U → F) (z : U) :
    K.qForall A ⊓ K.memDom z ≤ A z :=
  (K.entails_qForall_iff (K.qForall A) A).mp le_rfl z

/-- Unconditional derivability of $(\forall x \in D) A(x) \vdash A(t)$ for every closed term
`t ∈ closedTerms`. -/
theorem qForall_le_of_mem_closedTerms (A : U → F) {t : U} (ht : t ∈ K.closedTerms) :
    K.qForall A ≤ A t := by
  have h1 : K.qForall A ≤ K.qForall A ⊓ K.memDom t :=
    le_inf le_rfl (le_top.trans (K.top_le_memDom t ht))
  exact h1.trans (K.qForall_inf_memDom_le A t)

/-- Unconditional derivability of the sequent
$(\forall x \in D) A(x) \vdash (\forall_\omega x \in D) A(x)$. -/
theorem qForall_le_qForallOmega (A : U → F) :
    K.qForall A ≤ K.qForallOmega A :=
  (K.entails_qForallOmega_iff (K.qForall A) A).mpr fun _ ht ↦
    K.qForall_le_of_mem_closedTerms A ht

/-- Introduction rule $A(z), z \in D \vdash (\exists x \in D) A(x)$. -/
theorem inf_memDom_le_qExists (A : U → F) (z : U) :
    A z ⊓ K.memDom z ≤ K.qExists A :=
  (K.qExists_entails_iff A (K.qExists A)).mp le_rfl z

/-- Unconditional derivability of $(\exists_\omega x \in D) (x = z) \vdash
(\exists x \in D) (x = z)$. -/
theorem qExistsOmega_eqTerm_le_qExists_eqTerm (z : U) :
    K.qExistsOmega (fun x ↦ K.eqTerm x z) ≤ K.qExists (fun x ↦ K.eqTerm x z) := by
  rw [K.qExistsOmega_le_iff]
  intro t ht
  have h1 : K.eqTerm t z ≤ K.eqTerm t z ⊓ K.memDom t :=
    le_inf le_rfl (le_top.trans (K.top_le_memDom t ht))
  exact h1.trans (K.inf_memDom_le_qExists (fun x ↦ K.eqTerm x z) t)

/-- Equivalence of $(\exists x \in D) (x = y)$ and $y \in D$ in the sequent calculus:
$(\exists x \in D) (x = y) \vdash y \in D$ and $y \in D \vdash (\exists x \in D) (x = y)$. -/
theorem qExists_eqTerm_equiv_memDom (y : U) :
    K.qExists (fun x ↦ K.eqTerm x y) ≤ K.memDom y ∧
      K.memDom y ≤ K.qExists (fun x ↦ K.eqTerm x y) := by
  refine ⟨(K.qExists_entails_iff (fun x ↦ K.eqTerm x y) (K.memDom y)).mpr fun z ↦ ?_, ?_⟩
  · have hsub : K.memDom z ⊓ K.eqTerm z y ≤ K.memDom y :=
      K.subst_eqTerm K.memDom (K.memDom z) z y le_rfl
    exact inf_comm (K.eqTerm z y) (K.memDom z) ▸ hsub
  · have h1 : K.memDom y ≤ K.eqTerm y y ⊓ K.memDom y :=
      le_inf (le_top.trans (K.top_le_eqTerm_self y)) le_rfl
    exact h1.trans (K.inf_memDom_le_qExists (fun x ↦ K.eqTerm x y) y)

/-- In `QuantifierReflectionCalculus`, $(\forall x \in D) A(x)$ and
$(\forall_\omega x \in D) A(x)$ are mutually derivable for every formula `A` if and only if
$z \in D \vdash (\exists_\omega x \in D) (x = z)$ holds for every `z : U`. -/
theorem forall_equiv_forallOmega_iff :
    (∀ A : U → F, K.qForall A ≤ K.qForallOmega A ∧ K.qForallOmega A ≤ K.qForall A) ↔
      (∀ z : U, K.memDom z ≤ K.qExistsOmega (fun x ↦ K.eqTerm x z)) := by
  refine ⟨fun h z ↦ ?_, fun h A ↦ ⟨K.qForall_le_qForallOmega A, ?_⟩⟩
  · let A : U → F := fun y ↦ K.qExistsOmega (fun x ↦ K.eqTerm x y)
    have htop : ⊤ ≤ K.qForallOmega A := by
      rw [K.entails_qForallOmega_iff]
      intro t ht
      have h1 : ⊤ ⊓ K.eqTerm t t ≤ A t :=
        (K.qExistsOmega_entails_iff ⊤ (fun x ↦ K.eqTerm x t) (A t)).mp inf_le_right t ht
      exact (le_inf le_rfl (K.top_le_eqTerm_self t)).trans h1
    have hforall : ⊤ ≤ K.qForall A := htop.trans (h A).2
    have hz : ⊤ ⊓ K.memDom z ≤ A z := (K.entails_qForall_iff ⊤ A).mp hforall z
    simpa only [top_inf_eq] using hz
  · rw [K.entails_qForall_iff]
    intro z
    have h1 : ∀ t ∈ K.closedTerms, K.qForallOmega A ≤ A t :=
      (K.entails_qForallOmega_iff (K.qForallOmega A) A).mp le_rfl
    have h2 : ∀ t ∈ K.closedTerms, K.qForallOmega A ⊓ K.eqTerm t z ≤ A z :=
      fun t ht ↦ K.subst_eqTerm A (K.qForallOmega A) t z (h1 t ht)
    have h3 : K.qForallOmega A ⊓ K.qExistsOmega (fun x ↦ K.eqTerm x z) ≤ A z :=
      (K.qExistsOmega_entails_iff (K.qForallOmega A) (fun x ↦ K.eqTerm x z) (A z)).mpr h2
    have h4 : K.qForallOmega A ⊓ K.memDom z ≤
        K.qForallOmega A ⊓ K.qExistsOmega (fun x ↦ K.eqTerm x z) :=
      inf_le_inf_left (K.qForallOmega A) (h z)
    exact h4.trans h3

/-- Canonical instantiation of `QuantifierReflectionCalculus U Prop` for a domain `D : Set U` and
closed-term subset `C ⊆ D`, connecting the abstract sequent reflection calculus directly to
`forallDom D`, `existsDom D`, `forallOmega C`, and `existsOmega C`. -/
def ofDomain {C D : Set U} (hCD : C ⊆ D) : QuantifierReflectionCalculus U Prop where
  memDom z := z ∈ D
  eqTerm x y := x = y
  closedTerms := C
  qForall A := forallDom D A
  qExists A := existsDom D A
  qForallOmega A := forallOmega C A
  qExistsOmega A := existsOmega C A
  top_le_memDom _ ht _ := hCD ht
  top_le_eqTerm_self _ _ := rfl
  subst_eqTerm _ _ _ _ h hp := hp.2 ▸ h hp.1
  entails_qForall_iff Γ A := defforall_iff Γ D A
  qExists_entails_iff A Δ := defexists_iff D A Δ
  entails_qForallOmega_iff Γ A := defforallomega_iff Γ C A
  qExistsOmega_entails_iff _ _ _ :=
    ⟨fun h t ht hp ↦ h ⟨hp.1, t, ht, hp.2⟩,
      fun h ⟨hΓ, t, ht, hAt⟩ ↦ h t ht ⟨hΓ, hAt⟩⟩

@[simp]
theorem ofDomain_memDom {C D : Set U} (hCD : C ⊆ D) (z : U) :
    (ofDomain hCD).memDom z = (z ∈ D) := by rfl

@[simp]
theorem ofDomain_eqTerm {C D : Set U} (hCD : C ⊆ D) (x y : U) :
    (ofDomain hCD).eqTerm x y = (x = y) := by rfl

@[simp]
theorem ofDomain_closedTerms {C D : Set U} (hCD : C ⊆ D) :
    (ofDomain hCD).closedTerms = C := by rfl

@[simp]
theorem ofDomain_qForall {C D : Set U} (hCD : C ⊆ D) (A : U → Prop) :
    (ofDomain hCD).qForall A = forallDom D A := by rfl

@[simp]
theorem ofDomain_qExists {C D : Set U} (hCD : C ⊆ D) (A : U → Prop) :
    (ofDomain hCD).qExists A = existsDom D A := by rfl

@[simp]
theorem ofDomain_qForallOmega {C D : Set U} (hCD : C ⊆ D) (A : U → Prop) :
    (ofDomain hCD).qForallOmega A = forallOmega C A := by rfl

@[simp]
theorem ofDomain_qExistsOmega {C D : Set U} (hCD : C ⊆ D) (A : U → Prop) :
    (ofDomain hCD).qExistsOmega A = existsOmega C A := by rfl

end QuantifierReflectionCalculus

/-- Non-vacuity and strict separation for `QuantifierReflectionCalculus`: on `Bool` with
`C = {false} ⊆ Set.univ = D`, all calculus axioms hold while both quantifier equivalence
and closed-term completeness fail. -/
theorem exists_quantifierReflectionCalculus_not_forall_equiv_forallOmega :
    ∃ K : QuantifierReflectionCalculus Bool Prop,
      ¬(∀ A : Bool → Prop,
          K.qForall A ≤ K.qForallOmega A ∧ K.qForallOmega A ≤ K.qForall A) ∧
      ¬(∀ z : Bool, K.memDom z ≤ K.qExistsOmega (fun x ↦ K.eqTerm x z)) := by
  let K := QuantifierReflectionCalculus.ofDomain
    (show ({false} : Set Bool) ⊆ Set.univ from Set.subset_univ _)
  have hnot : ¬(∀ z : Bool, K.memDom z ≤ K.qExistsOmega (fun x ↦ K.eqTerm x z)) := by
    intro h
    have htrue := h true
    simp [K] at htrue
  exact ⟨K, fun hall ↦ hnot (K.forall_equiv_forallOmega_iff.mp hall), hnot⟩

/-- Positive non-vacuity instantiation of `QuantifierReflectionCalculus`: on `Bool` with
`C = D = Set.univ`, closed terms exhaust the domain and both sides of
`QuantifierReflectionCalculus.forall_equiv_forallOmega_iff` hold. -/
theorem exists_quantifierReflectionCalculus_forall_equiv_forallOmega :
    ∃ K : QuantifierReflectionCalculus Bool Prop,
      (∀ A : Bool → Prop,
          K.qForall A ≤ K.qForallOmega A ∧ K.qForallOmega A ≤ K.qForall A) ∧
      (∀ z : Bool, K.memDom z ≤ K.qExistsOmega (fun x ↦ K.eqTerm x z)) := by
  let K := QuantifierReflectionCalculus.ofDomain
    (show (Set.univ : Set Bool) ⊆ Set.univ from le_rfl)
  have hcomp : ∀ z : Bool, K.memDom z ≤ K.qExistsOmega (fun x ↦ K.eqTerm x z) := by
    intro z
    simp [K]
  exact ⟨K, K.forall_equiv_forallOmega_iff.mpr hcomp, hcomp⟩

end BasicLogicQuantifiers

end Papers.arxiv_2511_04708
