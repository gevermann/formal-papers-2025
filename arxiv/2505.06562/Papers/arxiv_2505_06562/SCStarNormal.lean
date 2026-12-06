module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr, M. C.
   Sharma, "SC*-Normal spaces and some functions", arXiv:2505.06562v1,
   https://arxiv.org/abs/2505.06562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06562.Preliminaries
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Data.List.TFAE

/-!
# $SC^*$-Normal Spaces

This module formalizes Section 2 ("$SC^*$-normal spaces") of Tomar, Zulfeqarr, and Sharma
("SC*-Normal spaces and some functions", arXiv:2505.06562v1), under standard Lean axioms:

1. **$g$-Normal and $SC^*$-normal spaces**: `IsGNormalSpace` and `IsSCStarNormalSpace`,
   alongside the bridge lemma `normalSpace_iff_exists_disjoint_isOpen` connecting Mathlib's
   `NormalSpace` to separation by disjoint open sets, the universal theorem
   `isSCStarNormalSpace_all` (every topological space is $SC^*$-normal because every subset is
   $SC^*$-open), and concrete instances on $\mathbb{R}$ and finite topologies.
2. **Comparison hierarchy and counterexample**: `NormalSpace.isGNormalSpace`,
   `IsGNormalSpace.isSCStarNormalSpace`, the equivalence
   `isGNormalSpace_iff_normalSpace` (proving that $g$-normality coincides with classical
   normality), and the three-point non-normal topological space `exNonNormal3Topology`
   witnessing `exists_isSCStarNormalSpace_not_isGNormalSpace`.
3. **Four-point normal space**: `ex23Topology` on `Fin 4` (with `0 = q`, `1 = r`, `2 = s`,
   `3 = t`), verifying normality (`normalSpace_ex23`), $g$-normality, $SC^*$-normality, and the
   explicit separation of `{0}` and `∅` by `{0, 2, 3}` and `{1}`.
4. **Fundamental characterizations**: `isSCStarNormalSpace_tfae` proving the equivalence of
   $SC^*$-normality, $SC^*$-closed shrinking of binary open covers, and $SC^*$-open
   interpolation via `scStarClosure`, together with the exported equivalences
   `isSCStarNormalSpace_iff_open_cover_shrinking` and
   `isSCStarNormalSpace_iff_exists_scStarOpen_scStarClosure_subset`.

## Main declarations

- `Papers.arxiv_2505_06562.normalSpace_iff_exists_disjoint_isOpen`: characterization of
  `NormalSpace X` via disjoint open separating neighborhoods of disjoint closed sets.
- `Papers.arxiv_2505_06562.IsGNormalSpace`,
  `Papers.arxiv_2505_06562.IsSCStarNormalSpace`: typeclasses for $g$-normal and
  $SC^*$-normal topological spaces.
- `Papers.arxiv_2505_06562.isSCStarNormalSpace_all`: every topological space is
  $SC^*$-normal.
- `Papers.arxiv_2505_06562.NormalSpace.isGNormalSpace`,
  `Papers.arxiv_2505_06562.IsGNormalSpace.isSCStarNormalSpace`,
  `Papers.arxiv_2505_06562.isGNormalSpace_iff_normalSpace`: implications among normality,
  $g$-normality, and $SC^*$-normality.
- `Papers.arxiv_2505_06562.exNonNormal3Topology`,
  `Papers.arxiv_2505_06562.exists_isSCStarNormalSpace_not_isGNormalSpace`: three-point
  non-normal space separating $SC^*$-normality from $g$-normality.
- `Papers.arxiv_2505_06562.ex23Topology`, `Papers.arxiv_2505_06562.normalSpace_ex23`,
  `Papers.arxiv_2505_06562.example_separation_ex23`: four-point normal space and explicit
  separation check.
- `Papers.arxiv_2505_06562.isSCStarNormalSpace_tfae`,
  `Papers.arxiv_2505_06562.isSCStarNormalSpace_iff_open_cover_shrinking`,
  `Papers.arxiv_2505_06562.isSCStarNormalSpace_iff_exists_scStarOpen_scStarClosure_subset`:
  equivalent characterizations of $SC^*$-normality.

## Source correspondence

- Definition 2.1: `normalSpace_iff_exists_disjoint_isOpen`, `IsGNormalSpace`,
  `isGNormalSpace_def`, `isGNormalSpace_iff`, `IsSCStarNormalSpace`,
  `isSCStarNormalSpace_def`, `isSCStarNormalSpace_iff`,
  `exNonNormal3_not_normal_yet_univ_separated`.
- Remark 2.2: `NormalSpace.isGNormalSpace`, `IsGNormalSpace.isSCStarNormalSpace`,
  `isGNormalSpace_iff_normalSpace`, `not_exists_isGNormalSpace_not_normalSpace`,
  `exNonNormal3Topology`, `not_normalSpace_exNonNormal3`,
  `not_isGNormalSpace_exNonNormal3`, `isSCStarNormalSpace_exNonNormal3`,
  `exists_isSCStarNormalSpace_not_isGNormalSpace`.
- Example 2.3: `ex23Topology`, `isOpen_withTopology_ex23_iff`,
  `isClosed_ex23Topology_iff`, `normalSpace_ex23`, `isGNormalSpace_ex23`,
  `isSCStarNormalSpace_ex23`, `example_separation_ex23`.
- Theorem 2.4: `isSCStarNormalSpace_tfae`,
  `isSCStarNormalSpace_iff_open_cover_shrinking`,
  `isSCStarNormalSpace_iff_exists_scStarOpen_scStarClosure_subset`.

## Formalization Notes

1. Definition 2.1 omits the disjointness condition on the separating open (respectively,
   $g$-open, $SC^*$-open) sets $U$ and $V$ in its verbal statement, although the proof of
   Theorem 2.4 explicitly uses disjoint separating sets $U$ and $V$. Without disjointness,
   every topological space—including the non-normal space `exNonNormal3Topology`
   (`exNonNormal3_not_normal_yet_univ_separated`)—satisfies separation via $U = V = X$.
2. Remark 2.2 states that the implications $\text{normal} \Rightarrow g\text{-normal}
   \Rightarrow SC^*\text{-normal}$ are not reversible in general and promises counterexamples
   in the following section. In fact, the first implication is reversible in every
   topological space (`isGNormalSpace_iff_normalSpace`,
   `not_exists_isGNormalSpace_not_normalSpace`), since any closed subset of a
   $g$-open set is contained in its interior (`isGOpen_iff_subset_interior`); and no
   normality counterexamples appear in Section 3. The second implication genuinely fails in
   general (`exists_isSCStarNormalSpace_not_isGNormalSpace`).
-/

public section

namespace Papers.arxiv_2505_06562

open Set

section Definitions

/-- Characterization of Mathlib's `NormalSpace X` via separation of disjoint closed sets by
disjoint open sets. -/
theorem normalSpace_iff_exists_disjoint_isOpen {X : Type*} [TopologicalSpace X] :
    NormalSpace X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h _ _ hA hB hAB ↦ h.normal _ _ hA hB hAB, fun h ↦ ⟨fun _ _ hA hB hAB ↦ h hA hB hAB⟩⟩

/-- A topological space $X$ is **$g$-normal** if any two disjoint closed subsets $A$ and $B$
of $X$ can be separated by disjoint $g$-open subsets $U$ and $V$ with $A \subseteq U$ and
$B \subseteq V$. -/
class IsGNormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two disjoint closed subsets admit disjoint $g$-open separating neighborhoods. -/
  g_normal : ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
    ∃ U V : Set X, IsGOpen U ∧ IsGOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- Unfolding characterization of `IsGNormalSpace`. -/
@[simp, grind =]
lemma isGNormalSpace_iff {X : Type*} [TopologicalSpace X] :
    IsGNormalSpace X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
        ∃ U V : Set X, IsGOpen U ∧ IsGOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Explicit equational unfolding of `IsGNormalSpace`. -/
lemma isGNormalSpace_def (X : Type*) [TopologicalSpace X] :
    IsGNormalSpace X =
      (∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
        ∃ U V : Set X, IsGOpen U ∧ IsGOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V) :=
  propext isGNormalSpace_iff

/-- A topological space $X$ is **$SC^*$-normal** if any two disjoint closed subsets $A$ and $B$
of $X$ can be separated by disjoint $SC^*$-open subsets $U$ and $V$ with $A \subseteq U$ and
$B \subseteq V$. -/
class IsSCStarNormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two disjoint closed subsets admit disjoint $SC^*$-open separating neighborhoods. -/
  scStar_normal : ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
    ∃ U V : Set X, IsSCStarOpen U ∧ IsSCStarOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- Unfolding characterization of `IsSCStarNormalSpace`. -/
@[simp, grind =]
lemma isSCStarNormalSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSCStarNormalSpace X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
        ∃ U V : Set X, IsSCStarOpen U ∧ IsSCStarOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Explicit equational unfolding of `IsSCStarNormalSpace`. -/
lemma isSCStarNormalSpace_def (X : Type*) [TopologicalSpace X] :
    IsSCStarNormalSpace X =
      (∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
        ∃ U V : Set X, IsSCStarOpen U ∧ IsSCStarOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V) :=
  propext isSCStarNormalSpace_iff

/-- Every topological space is $SC^*$-normal, since every subset of every topological space is
$SC^*$-open. -/
theorem isSCStarNormalSpace_all (X : Type*) [TopologicalSpace X] : IsSCStarNormalSpace X where
  scStar_normal A B _ _ hAB :=
    ⟨A, B, isSCStarOpen_all A, isSCStarOpen_all B, Subset.rfl, Subset.rfl, hAB⟩

end Definitions

section Hierarchy

/-- Every normal topological space is $g$-normal, since every open set is $g$-open. -/
theorem NormalSpace.isGNormalSpace {X : Type*} [TopologicalSpace X] [NormalSpace X] :
    IsGNormalSpace X where
  g_normal A B hA hB hAB := by
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
      normalSpace_iff_exists_disjoint_isOpen.mp ‹NormalSpace X› hA hB hAB
    exact ⟨U, V, IsOpen.isGOpen hU, IsOpen.isGOpen hV, hAU, hBV, hUV⟩

/-- Every $g$-normal topological space is $SC^*$-normal. -/
theorem IsGNormalSpace.isSCStarNormalSpace {X : Type*} [TopologicalSpace X] [IsGNormalSpace X] :
    IsSCStarNormalSpace X where
  scStar_normal A B hA hB hAB := by
    obtain ⟨U, V, _, _, hAU, hBV, hUV⟩ := IsGNormalSpace.g_normal hA hB hAB
    exact ⟨U, V, isSCStarOpen_all U, isSCStarOpen_all V, hAU, hBV, hUV⟩

/-- Every normal space is $g$-normal (typeclass instance). -/
instance (priority := 100) instIsGNormalSpaceOfNormalSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] : IsGNormalSpace X :=
  NormalSpace.isGNormalSpace

/-- Every $g$-normal space is $SC^*$-normal (typeclass instance). -/
instance (priority := 100) instIsSCStarNormalSpaceOfIsGNormalSpace {X : Type*} [TopologicalSpace X]
    [IsGNormalSpace X] : IsSCStarNormalSpace X :=
  IsGNormalSpace.isSCStarNormalSpace

/-- A topological space is $g$-normal if and only if it is normal: if disjoint closed sets $A$
and $B$ are separated by disjoint $g$-open sets $U$ and $V$, then $A \subseteq \mathrm{int}(U)$
and $B \subseteq \mathrm{int}(V)$ yield disjoint open separating sets. -/
theorem isGNormalSpace_iff_normalSpace (X : Type*) [TopologicalSpace X] :
    IsGNormalSpace X ↔ NormalSpace X := by
  refine ⟨fun h ↦ normalSpace_iff_exists_disjoint_isOpen.mpr fun A B hA hB hAB ↦ ?_,
    fun h ↦ @NormalSpace.isGNormalSpace X _ h⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := h.g_normal hA hB hAB
  exact ⟨interior U, interior V, isOpen_interior, isOpen_interior,
    isGOpen_iff_subset_interior.mp hU A hA hAU,
    isGOpen_iff_subset_interior.mp hV B hB hBV,
    hUV.mono interior_subset interior_subset⟩

/-- No topological space is $g$-normal without also being normal. -/
theorem not_exists_isGNormalSpace_not_normalSpace :
    ¬ ∃ (X : Type*) (_ : TopologicalSpace X), IsGNormalSpace X ∧ ¬ NormalSpace X := by
  rintro ⟨X, _, hG, hN⟩
  exact hN ((isGNormalSpace_iff_normalSpace X).mp hG)

/-- Euclidean $\mathbb{R}$ is $g$-normal. -/
theorem isGNormalSpace_real : IsGNormalSpace ℝ :=
  inferInstance

/-- Euclidean $\mathbb{R}$ is $SC^*$-normal. -/
theorem isSCStarNormalSpace_real : IsSCStarNormalSpace ℝ :=
  inferInstance

end Hierarchy

section Examples

private lemma set_compl_eq_iff {α : Type*} {A B : Set α} : Aᶜ = B ↔ A = Bᶜ := by
  rw [← compl_inj_iff, compl_compl]

private lemma fin3_preimage_eq_iff {t : TopologicalSpace (Fin 3)}
    {U V : Set (WithTopology (Fin 3) t)} :
    U = V ↔ WithTopology.toTopology t ⁻¹' U = WithTopology.toTopology t ⁻¹' V :=
  (WithTopology.toTopology_surjective t).preimage_injective.eq_iff.symm

private lemma preimage_fin3_singleton {t : TopologicalSpace (Fin 3)} (a : Fin 3) :
    WithTopology.toTopology t ⁻¹' ({WithTopology.toTopology t a} : Set _) = {a} := by
  ext i; simp

private lemma preimage_fin3_pair {t : TopologicalSpace (Fin 3)} (a b : Fin 3) :
    WithTopology.toTopology t ⁻¹'
      ({WithTopology.toTopology t a, WithTopology.toTopology t b} : Set _) = {a, b} := by
  ext i; simp

private lemma fin4_preimage_eq_iff {t : TopologicalSpace (Fin 4)}
    {U V : Set (WithTopology (Fin 4) t)} :
    U = V ↔ WithTopology.toTopology t ⁻¹' U = WithTopology.toTopology t ⁻¹' V :=
  (WithTopology.toTopology_surjective t).preimage_injective.eq_iff.symm

private lemma preimage_fin4_singleton {t : TopologicalSpace (Fin 4)} (a : Fin 4) :
    WithTopology.toTopology t ⁻¹' ({WithTopology.toTopology t a} : Set _) = {a} := by
  ext i; simp

private lemma preimage_fin4_pair {t : TopologicalSpace (Fin 4)} (a b : Fin 4) :
    WithTopology.toTopology t ⁻¹'
      ({WithTopology.toTopology t a, WithTopology.toTopology t b} : Set _) = {a, b} := by
  ext i; simp

private lemma preimage_fin4_triple {t : TopologicalSpace (Fin 4)} (a b c : Fin 4) :
    WithTopology.toTopology t ⁻¹'
      ({WithTopology.toTopology t a, WithTopology.toTopology t b,
        WithTopology.toTopology t c} : Set _) = {a, b, c} := by
  ext i; simp

private lemma exNonNormal3_mem_iff {U : Set (Fin 3)} :
    (U = ∅ ∨ U = {2} ∨ U = {0, 2} ∨ U = {1, 2} ∨ U = Set.univ) ↔
      U = ∅ ∨ (2 : Fin 3) ∈ U := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | h2)
    · exact Or.inl rfl
    · by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp [h0, h1, h2]))))
      · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2]))))
      · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2]))

/-- Three-point finite topological space on `Fin 3` whose open subsets are `∅`, `{2}`, `{0, 2}`,
`{1, 2}`, and `Set.univ` (the particular-point topology at `2`). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def exNonNormal3Topology : TopologicalSpace (Fin 3) where
  IsOpen U := U = ∅ ∨ U = {2} ∨ U = {0, 2} ∨ U = {1, 2} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  isOpen_inter U V hU hV := by
    rw [exNonNormal3_mem_iff] at hU hV ⊢
    rcases hU with rfl | hU2
    · exact Or.inl (empty_inter V)
    · rcases hV with rfl | hV2
      · exact Or.inl (inter_empty U)
      · exact Or.inr ⟨hU2, hV2⟩
  isOpen_sUnion S hS := by
    rw [exNonNormal3_mem_iff]
    by_cases hne : (⋃₀ S).Nonempty
    · obtain ⟨x, U, hUS, hxU⟩ := hne
      rcases exNonNormal3_mem_iff.mp (hS U hUS) with rfl | h2
      · exact False.elim hxU
      · exact Or.inr ⟨U, hUS, h2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact Or.inl hne

/-- Explicit equational unfolding of `IsOpen` for `exNonNormal3Topology`. -/
lemma exNonNormal3Topology_def (U : Set (Fin 3)) :
    exNonNormal3Topology.IsOpen U =
      (U = ∅ ∨ U = {2} ∨ U = {0, 2} ∨ U = {1, 2} ∨ U = Set.univ) :=
  rfl

/-- Characterization of open subsets in `exNonNormal3Topology`. -/
@[grind =]
lemma isOpen_exNonNormal3Topology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) exNonNormal3Topology U ↔
      U = ∅ ∨ U = {2} ∨ U = {0, 2} ∨ U = {1, 2} ∨ U = Set.univ :=
  Iff.rfl

private lemma exNonNormal3_isClosed_fin3_iff {F : Set (Fin 3)} :
    @IsClosed (Fin 3) exNonNormal3Topology F ↔
      F = ∅ ∨ F = {0} ∨ F = {1} ∨ F = {0, 1} ∨ F = Set.univ := by
  let _ : TopologicalSpace (Fin 3) := exNonNormal3Topology
  rw [← isOpen_compl_iff, isOpen_exNonNormal3Topology_iff]
  have h2 : ({2} : Set (Fin 3))ᶜ = {0, 1} := by ext i; fin_cases i <;> simp
  have h02 : ({0, 2} : Set (Fin 3))ᶜ = {1} := by ext i; fin_cases i <;> simp
  have h12 : ({1, 2} : Set (Fin 3))ᶜ = {0} := by ext i; fin_cases i <;> simp
  simp only [set_compl_eq_iff, compl_empty, compl_univ, h2, h02, h12]
  tauto

/-- Characterization of open subsets of `WithTopology (Fin 3) exNonNormal3Topology`. -/
theorem isOpen_withTopology_exNonNormal3_iff
    {U : Set (WithTopology (Fin 3) exNonNormal3Topology)} :
    IsOpen U ↔
      U = ∅ ∨
      U = {WithTopology.toTopology exNonNormal3Topology 2} ∨
      U = {WithTopology.toTopology exNonNormal3Topology 0,
        WithTopology.toTopology exNonNormal3Topology 2} ∨
      U = {WithTopology.toTopology exNonNormal3Topology 1,
        WithTopology.toTopology exNonNormal3Topology 2} ∨
      U = Set.univ := by
  rw [WithTopology.isOpen_iff, isOpen_exNonNormal3Topology_iff]
  simp only [fin3_preimage_eq_iff, preimage_empty, preimage_univ,
    preimage_fin3_singleton, preimage_fin3_pair]

/-- Characterization of closed subsets of `WithTopology (Fin 3) exNonNormal3Topology`:
the five closed sets are `∅`, `{0}`, `{1}`, `{0, 1}`, and `Set.univ`. -/
theorem isClosed_exNonNormal3Topology_iff
    {F : Set (WithTopology (Fin 3) exNonNormal3Topology)} :
    IsClosed F ↔
      F = ∅ ∨
      F = {WithTopology.toTopology exNonNormal3Topology 0} ∨
      F = {WithTopology.toTopology exNonNormal3Topology 1} ∨
      F = {WithTopology.toTopology exNonNormal3Topology 0,
        WithTopology.toTopology exNonNormal3Topology 1} ∨
      F = Set.univ := by
  rw [WithTopology.isClosed_iff, exNonNormal3_isClosed_fin3_iff]
  simp only [fin3_preimage_eq_iff, preimage_empty, preimage_univ,
    preimage_fin3_singleton, preimage_fin3_pair]

/-- The three-point space `WithTopology (Fin 3) exNonNormal3Topology` is not normal: `{0}` and
`{1}` are disjoint closed sets whose nonempty open supersets both contain `2`. -/
theorem not_normalSpace_exNonNormal3 :
    ¬ NormalSpace (WithTopology (Fin 3) exNonNormal3Topology) := by
  let e := WithTopology.toTopology exNonNormal3Topology
  rw [normalSpace_iff_exists_disjoint_isOpen]
  intro h
  have h0 : IsClosed ({e 0} : Set (WithTopology (Fin 3) exNonNormal3Topology)) :=
    isClosed_exNonNormal3Topology_iff.mpr (Or.inr (Or.inl rfl))
  have h1 : IsClosed ({e 1} : Set (WithTopology (Fin 3) exNonNormal3Topology)) :=
    isClosed_exNonNormal3Topology_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h01 : Disjoint ({e 0} : Set (WithTopology (Fin 3) exNonNormal3Topology)) {e 1} := by
    simp [e]
  obtain ⟨U, V, hU, hV, h0U, h1V, hUV⟩ := h h0 h1 h01
  have h2U : e 2 ∈ U := by
    rcases isOpen_withTopology_exNonNormal3_iff.mp hU with h' | h' | h' | h' | h'
    · have : e 0 ∈ (∅ : Set _) := h' ▸ h0U rfl; exact False.elim this
    · have : e 0 ∈ ({e 2} : Set _) := h' ▸ h0U rfl; simp [e] at this
    · rw [h']; exact Or.inr rfl
    · have : e 0 ∈ ({e 1, e 2} : Set _) := h' ▸ h0U rfl; simp [e] at this
    · rw [h']; exact mem_univ _
  have h2V : e 2 ∈ V := by
    rcases isOpen_withTopology_exNonNormal3_iff.mp hV with h' | h' | h' | h' | h'
    · have : e 1 ∈ (∅ : Set _) := h' ▸ h1V rfl; exact False.elim this
    · have : e 1 ∈ ({e 2} : Set _) := h' ▸ h1V rfl; simp [e] at this
    · have : e 1 ∈ ({e 0, e 2} : Set _) := h' ▸ h1V rfl; simp [e] at this
    · rw [h']; exact Or.inr rfl
    · rw [h']; exact mem_univ _
  exact disjoint_left.mp hUV h2U h2V

/-- Any space trivially satisfies neighborhood separation when disjointness is omitted (via
`U = V = Set.univ`), witnessed on the non-normal space
`WithTopology (Fin 3) exNonNormal3Topology`. -/
theorem exNonNormal3_not_normal_yet_univ_separated :
    ¬ NormalSpace (WithTopology (Fin 3) exNonNormal3Topology) ∧
      ∀ ⦃A B : Set (WithTopology (Fin 3) exNonNormal3Topology)⦄,
        IsClosed A → IsClosed B → Disjoint A B →
          ∃ U V : Set (WithTopology (Fin 3) exNonNormal3Topology),
            IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V :=
  ⟨not_normalSpace_exNonNormal3, fun _ _ _ _ _ ↦
    ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _⟩⟩

/-- The three-point space `WithTopology (Fin 3) exNonNormal3Topology` is not $g$-normal. -/
theorem not_isGNormalSpace_exNonNormal3 :
    ¬ IsGNormalSpace (WithTopology (Fin 3) exNonNormal3Topology) := by
  rw [isGNormalSpace_iff_normalSpace]
  exact not_normalSpace_exNonNormal3

/-- The three-point space `WithTopology (Fin 3) exNonNormal3Topology` is $SC^*$-normal. -/
theorem isSCStarNormalSpace_exNonNormal3 :
    IsSCStarNormalSpace (WithTopology (Fin 3) exNonNormal3Topology) :=
  isSCStarNormalSpace_all _

/-- Concrete `IsSCStarNormalSpace` instance on `WithTopology (Fin 3) exNonNormal3Topology`. -/
instance instIsSCStarNormalSpaceExNonNormal3 :
    IsSCStarNormalSpace (WithTopology (Fin 3) exNonNormal3Topology) :=
  isSCStarNormalSpace_exNonNormal3

/-- There exists a topological space that is $SC^*$-normal but not $g$-normal. -/
theorem exists_isSCStarNormalSpace_not_isGNormalSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), IsSCStarNormalSpace X ∧ ¬ IsGNormalSpace X :=
  ⟨WithTopology (Fin 3) exNonNormal3Topology, inferInstance,
    isSCStarNormalSpace_exNonNormal3, not_isGNormalSpace_exNonNormal3⟩

private lemma ex23_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {2, 3} ∨
      U = {0, 2, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ) ↔
      ((2 : Fin 4) ∈ U ↔ (3 : Fin 4) ∈ U) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · intro h23
    by_cases h0 : (0 : Fin 4) ∈ U <;> by_cases h1 : (1 : Fin 4) ∈ U <;>
      by_cases h2 : (2 : Fin 4) ∈ U
    · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])))))))
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2, h3]))))
    · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by ext x; fin_cases x <;> simp [h0, h1, h2, h3]))))))
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2, h3]))
    · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])))))))
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])))
    · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])))))
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])

/-- Four-point finite topological space on `Fin 4` (with `0 = q`, `1 = r`, `2 = s`, `3 = t`),
whose open subsets are `∅`, `{0}`, `{1}`, `{0, 1}`, `{2, 3}`, `{0, 2, 3}`, `{1, 2, 3}`, and
`Set.univ`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def ex23Topology : TopologicalSpace (Fin 4) where
  IsOpen U :=
    U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {2, 3} ∨
      U = {0, 2, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  isOpen_inter U V hU hV := by
    rw [ex23_mem_iff] at hU hV ⊢
    exact and_congr hU hV
  isOpen_sUnion S hS := by
    rw [ex23_mem_iff]
    constructor
    · rintro ⟨U, hUS, h2⟩
      exact ⟨U, hUS, (ex23_mem_iff.mp (hS U hUS)).mp h2⟩
    · rintro ⟨U, hUS, h3⟩
      exact ⟨U, hUS, (ex23_mem_iff.mp (hS U hUS)).mpr h3⟩

/-- Explicit equational unfolding of `IsOpen` for `ex23Topology`. -/
lemma ex23Topology_def (U : Set (Fin 4)) :
    ex23Topology.IsOpen U =
      (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {2, 3} ∨
        U = {0, 2, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ) :=
  rfl

/-- Characterization of open subsets in `ex23Topology`. -/
@[grind =]
lemma isOpen_ex23Topology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) ex23Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {2, 3} ∨
        U = {0, 2, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ :=
  Iff.rfl

private lemma ex23_isClosed_fin4_iff {F : Set (Fin 4)} :
    @IsClosed (Fin 4) ex23Topology F ↔
      F = ∅ ∨ F = {0} ∨ F = {1} ∨ F = {0, 1} ∨ F = {2, 3} ∨
        F = {0, 2, 3} ∨ F = {1, 2, 3} ∨ F = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := ex23Topology
  rw [← isOpen_compl_iff, isOpen_ex23Topology_iff, ex23_mem_iff]
  simpa only [mem_compl_iff, not_iff_not] using ex23_mem_iff.symm

/-- Characterization of open subsets of `WithTopology (Fin 4) ex23Topology`. -/
theorem isOpen_withTopology_ex23_iff {U : Set (WithTopology (Fin 4) ex23Topology)} :
    IsOpen U ↔
      U = ∅ ∨
      U = {WithTopology.toTopology ex23Topology 0} ∨
      U = {WithTopology.toTopology ex23Topology 1} ∨
      U = {WithTopology.toTopology ex23Topology 0, WithTopology.toTopology ex23Topology 1} ∨
      U = {WithTopology.toTopology ex23Topology 2, WithTopology.toTopology ex23Topology 3} ∨
      U = {WithTopology.toTopology ex23Topology 0, WithTopology.toTopology ex23Topology 2,
        WithTopology.toTopology ex23Topology 3} ∨
      U = {WithTopology.toTopology ex23Topology 1, WithTopology.toTopology ex23Topology 2,
        WithTopology.toTopology ex23Topology 3} ∨
      U = Set.univ := by
  rw [WithTopology.isOpen_iff, isOpen_ex23Topology_iff]
  simp only [fin4_preimage_eq_iff, preimage_empty, preimage_univ,
    preimage_fin4_singleton, preimage_fin4_pair, preimage_fin4_triple]

/-- Characterization of closed subsets of `WithTopology (Fin 4) ex23Topology`: every closed set
coincides with an open set (`∅`, `{0}`, `{1}`, `{0, 1}`, `{2, 3}`, `{0, 2, 3}`, `{1, 2, 3}`,
or `Set.univ`). -/
theorem isClosed_ex23Topology_iff {F : Set (WithTopology (Fin 4) ex23Topology)} :
    IsClosed F ↔
      F = ∅ ∨
      F = {WithTopology.toTopology ex23Topology 0} ∨
      F = {WithTopology.toTopology ex23Topology 1} ∨
      F = {WithTopology.toTopology ex23Topology 0, WithTopology.toTopology ex23Topology 1} ∨
      F = {WithTopology.toTopology ex23Topology 2, WithTopology.toTopology ex23Topology 3} ∨
      F = {WithTopology.toTopology ex23Topology 0, WithTopology.toTopology ex23Topology 2,
        WithTopology.toTopology ex23Topology 3} ∨
      F = {WithTopology.toTopology ex23Topology 1, WithTopology.toTopology ex23Topology 2,
        WithTopology.toTopology ex23Topology 3} ∨
      F = Set.univ := by
  rw [WithTopology.isClosed_iff, ex23_isClosed_fin4_iff]
  simp only [fin4_preimage_eq_iff, preimage_empty, preimage_univ,
    preimage_fin4_singleton, preimage_fin4_pair, preimage_fin4_triple]

/-- The four-point space `WithTopology (Fin 4) ex23Topology` is normal, because every closed
subset is open. -/
theorem normalSpace_ex23 : NormalSpace (WithTopology (Fin 4) ex23Topology) := by
  rw [normalSpace_iff_exists_disjoint_isOpen]
  intro A B hA hB hAB
  have hAo : IsOpen A := isOpen_withTopology_ex23_iff.mpr (isClosed_ex23Topology_iff.mp hA)
  have hBo : IsOpen B := isOpen_withTopology_ex23_iff.mpr (isClosed_ex23Topology_iff.mp hB)
  exact ⟨A, B, hAo, hBo, Subset.rfl, Subset.rfl, hAB⟩

/-- Concrete `NormalSpace` instance on `WithTopology (Fin 4) ex23Topology`. -/
instance instNormalSpaceEx23 : NormalSpace (WithTopology (Fin 4) ex23Topology) :=
  normalSpace_ex23

/-- The four-point space `WithTopology (Fin 4) ex23Topology` is $g$-normal. -/
theorem isGNormalSpace_ex23 : IsGNormalSpace (WithTopology (Fin 4) ex23Topology) :=
  NormalSpace.isGNormalSpace

/-- The four-point space `WithTopology (Fin 4) ex23Topology` is $SC^*$-normal. -/
theorem isSCStarNormalSpace_ex23 : IsSCStarNormalSpace (WithTopology (Fin 4) ex23Topology) :=
  IsGNormalSpace.isSCStarNormalSpace

/-- In `WithTopology (Fin 4) ex23Topology`, the disjoint closed sets `{0}` and `∅` are
separated by the disjoint open sets `{0, 2, 3}` and `{1}`. -/
theorem example_separation_ex23 :
    IsClosed ({WithTopology.toTopology ex23Topology 0} :
      Set (WithTopology (Fin 4) ex23Topology)) ∧
    IsClosed (∅ : Set (WithTopology (Fin 4) ex23Topology)) ∧
    Disjoint ({WithTopology.toTopology ex23Topology 0} :
      Set (WithTopology (Fin 4) ex23Topology)) ∅ ∧
    IsOpen ({WithTopology.toTopology ex23Topology 0, WithTopology.toTopology ex23Topology 2,
      WithTopology.toTopology ex23Topology 3} :
      Set (WithTopology (Fin 4) ex23Topology)) ∧
    IsOpen ({WithTopology.toTopology ex23Topology 1} :
      Set (WithTopology (Fin 4) ex23Topology)) ∧
    ({WithTopology.toTopology ex23Topology 0} :
      Set (WithTopology (Fin 4) ex23Topology)) ⊆
      {WithTopology.toTopology ex23Topology 0, WithTopology.toTopology ex23Topology 2,
        WithTopology.toTopology ex23Topology 3} ∧
    (∅ : Set (WithTopology (Fin 4) ex23Topology)) ⊆
      {WithTopology.toTopology ex23Topology 1} ∧
    Disjoint ({WithTopology.toTopology ex23Topology 0, WithTopology.toTopology ex23Topology 2,
      WithTopology.toTopology ex23Topology 3} :
      Set (WithTopology (Fin 4) ex23Topology))
      {WithTopology.toTopology ex23Topology 1} := by
  refine ⟨?_, isClosed_empty, disjoint_empty _, ?_, ?_, ?_, empty_subset _, ?_⟩
  · exact isClosed_ex23Topology_iff.mpr (Or.inr (Or.inl rfl))
  · exact isOpen_withTopology_ex23_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact isOpen_withTopology_ex23_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  · exact singleton_subset_iff.mpr (Or.inl rfl)
  · simp

end Examples

section Characterizations

/-- Fundamental characterization of $SC^*$-normal spaces: a topological space $X$ is
$SC^*$-normal if and only if every binary open cover $U \cup V = X$ admits $SC^*$-closed
shrinking sets $A \subseteq U$ and $B \subseteq V$ with $A \cup B = X$, and if and only if
every containment $H \subseteq K$ of a closed set in an open set admits an $SC^*$-open
intermediate set $U$ with $H \subseteq U \subseteq SC^*\text{-}\mathrm{cl}(U) \subseteq K$. -/
theorem isSCStarNormalSpace_tfae (X : Type*) [TopologicalSpace X] :
    List.TFAE
      [IsSCStarNormalSpace X,
       ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → U ∪ V = Set.univ →
         ∃ A B : Set X, IsSCStarClosed A ∧ IsSCStarClosed B ∧ A ⊆ U ∧ B ⊆ V ∧ A ∪ B = Set.univ,
       ∀ ⦃H K : Set X⦄, IsClosed H → IsOpen K → H ⊆ K →
         ∃ U : Set X, IsSCStarOpen U ∧ H ⊆ U ∧ scStarClosure U ⊆ K] := by
  tfae_have 1 → 2 := by
    intro hX U V hU hV hUV
    have hdisj : Disjoint Uᶜ Vᶜ := by
      rw [disjoint_iff_inter_eq_empty, ← compl_union, hUV, compl_univ]
    obtain ⟨U₁, V₁, hU₁, hV₁, hUU₁, hVV₁, hU₁V₁⟩ :=
      hX.scStar_normal hU.isClosed_compl hV.isClosed_compl hdisj
    refine ⟨U₁ᶜ, V₁ᶜ, isSCStarClosed_compl_iff.mpr hU₁, isSCStarClosed_compl_iff.mpr hV₁,
      compl_subset_comm.mp hUU₁, compl_subset_comm.mp hVV₁, ?_⟩
    rw [← compl_inter, hU₁V₁.inter_eq, compl_empty]
  tfae_have 2 → 3 := by
    intro h H K hH hK hHK
    have hcov : Hᶜ ∪ K = Set.univ := by
      ext x
      simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      exact or_iff_not_imp_left.mpr fun hx ↦ hHK (not_not.mp hx)
    obtain ⟨M₁, M₂, hM₁, hM₂, hM₁H, hM₂K, hM₁₂⟩ := h hH.isOpen_compl hK hcov
    have hUM₂ : M₁ᶜ ⊆ M₂ := fun x hx ↦ (hM₁₂.symm.subset (mem_univ x)).resolve_left hx
    exact ⟨M₁ᶜ, isSCStarOpen_compl_iff.mpr hM₁, subset_compl_comm.mp hM₁H,
      (scStarClosure_minimal hUM₂ hM₂).trans hM₂K⟩
  tfae_have 3 → 1 := by
    intro h
    refine ⟨fun H₁ H₂ hH₁ hH₂ hdisj ↦ ?_⟩
    obtain ⟨U, hU, hH₁U, hclU⟩ := h hH₁ hH₂.isOpen_compl hdisj.subset_compl_right
    refine ⟨U, (scStarClosure U)ᶜ, hU, isSCStarOpen_compl_iff.mpr isSCStarClosed_scStarClosure,
      hH₁U, subset_compl_comm.mp hclU, disjoint_compl_right.mono_left subset_scStarClosure⟩
  tfae_finish

/-- A topological space is $SC^*$-normal if and only if every binary open cover admits a
shrinking by $SC^*$-closed sets. -/
theorem isSCStarNormalSpace_iff_open_cover_shrinking {X : Type*} [TopologicalSpace X] :
    IsSCStarNormalSpace X ↔
      ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → U ∪ V = Set.univ →
        ∃ A B : Set X, IsSCStarClosed A ∧ IsSCStarClosed B ∧ A ⊆ U ∧ B ⊆ V ∧ A ∪ B = Set.univ :=
  (isSCStarNormalSpace_tfae X).out 1 2

/-- A topological space is $SC^*$-normal if and only if every closed subset $H$ of an open
subset $K$ admits an $SC^*$-open intermediate set $U$ with
$H \subseteq U \subseteq SC^*\text{-}\mathrm{cl}(U) \subseteq K$. -/
theorem isSCStarNormalSpace_iff_exists_scStarOpen_scStarClosure_subset
    {X : Type*} [TopologicalSpace X] :
    IsSCStarNormalSpace X ↔
      ∀ ⦃H K : Set X⦄, IsClosed H → IsOpen K → H ⊆ K →
        ∃ U : Set X, IsSCStarOpen U ∧ H ⊆ U ∧ scStarClosure U ⊆ K :=
  (isSCStarNormalSpace_tfae X).out 1 3

end Characterizations

end Papers.arxiv_2505_06562
