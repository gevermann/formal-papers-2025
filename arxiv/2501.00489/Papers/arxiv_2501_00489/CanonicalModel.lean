module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Karniel, Michael Kaminski,
   "Many-Valued Modal Logic", arXiv:2501.00489, https://arxiv.org/abs/2501.00489, DOI:
   https://doi.org/10.4204/EPTCS.415.13. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00489.ProofSystem
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Many-Valued Modal Logic: Canonical Model and Completeness

Infinite-antecedent sequent derivability, maximal unprovable and maximal consistent sets,
construction of the canonical Kripke model $M_{Ax, Th}$, the truth lemma via Tychonoff
compactness, strong completeness of `mv-K`, and frame-property and strong-completeness theorems
for its extensions (`mv-D`, `mv-T`, `mv-K4`, `mv-S4`, `mv-B`, `mv-S5`), formalized in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2501_00489.InfDerivable`, `Papers.arxiv_2501_00489.IsConsistentSet`,
  `Papers.arxiv_2501_00489.IsConsistentTheory`,
  `Papers.arxiv_2501_00489.isConsistentTheory_iff_exists_isConsistentSet`,
  `Papers.arxiv_2501_00489.IsMaximalUnprovable`,
  `Papers.arxiv_2501_00489.IsMaximalConsistent`,
  `Papers.arxiv_2501_00489.exists_isMaximalUnprovable`,
  `Papers.arxiv_2501_00489.existsUnique_mem_of_isMaximalUnprovable`,
  `Papers.arxiv_2501_00489.isMaximalUnprovable_imp_isMaximalConsistent`: infinite-antecedent
  derivability, consistency, and Lindenbaum-style maximal extensions.
- `Papers.arxiv_2501_00489.CanonicalWorld`, `Papers.arxiv_2501_00489.CanonicalWorld.valOf`,
  `Papers.arxiv_2501_00489.CanonicalWorld.exists_mem_succedent_of_derivable`,
  `Papers.arxiv_2501_00489.canonicalModel`,
  `Papers.arxiv_2501_00489.canonicalRel_iff_disjoint_crossSet`: canonical Kripke model
  $M_{Ax, Th}$ and its cross-set accessibility characterization.
- `Papers.arxiv_2501_00489.le_of_box_mem_of_dia_mem`,
  `Papers.arxiv_2501_00489.le_of_box_mem_of_dia_mem_of_dia`,
  `Papers.arxiv_2501_00489.canonicalModel_eval`,
  `Papers.arxiv_2501_00489.canonicalModel_truth`,
  `Papers.arxiv_2501_00489.canonicalModel_modelsTheory`,
  `Papers.arxiv_2501_00489.canonicalModel_modelsAxioms`,
  `Papers.arxiv_2501_00489.canonicalModel_not_modelsSequent_of_not_derivable`,
  `Papers.arxiv_2501_00489.derivable_iff_semanticallyEntails_of_modelsTheory`,
  `Papers.arxiv_2501_00489.mvkDerivable_iff_semanticallyEntails`,
  `Papers.arxiv_2501_00489.mvkDerivable_iff_semanticallyEntails_ulift`: truth lemma and strong
  completeness of `mv-K`.
- `Papers.arxiv_2501_00489.canonicalModel_isSerial_of_extTotalAxioms`,
  `Papers.arxiv_2501_00489.canonicalModel_isReflexive_of_extReflAxioms`,
  `Papers.arxiv_2501_00489.canonicalModel_isTransitive_of_extTransAxioms`,
  `Papers.arxiv_2501_00489.canonicalModel_isSymmetric_of_extSymmAxioms`,
  `Papers.arxiv_2501_00489.canonicalModel_isEuclidean_of_extEuclidAxioms`,
  `Papers.arxiv_2501_00489.canonicalModel_inClass`,
  `Papers.arxiv_2501_00489.logicDerivable_iff_semanticallyEntailsIn`,
  `Papers.arxiv_2501_00489.logicDerivable_iff_semanticallyEntailsIn_ulift`: canonical frame
  properties and soundness/completeness for modal logic extensions.

## Source correspondence

- Section 2: Theorem 6 (`\label{t: main}`, completeness direction).
- Section 3: infinite-antecedent derivability, consistency, Footnote 7, Lemmas 7–8,
  canonical model $M_\Sigma$ and Footnote 8, Theorem 9, Lemma 10, Corollary 11, and proof of
  strong completeness.
- Section 4: Definitions 12–13, Lemmas 14–15, canonical model $M_{L, \Sigma}$, Corollary 16,
  Theorem 19, and
  Theorem 21.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uV uC uP uW

section InfiniteDerivability

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Infinite-antecedent sequent derivability `Ax; Th ⊢ Γ → Δ`, meaning some finite subset
`Γ' ⊆ Γ` satisfies `Derivable Ax Th ⟨Γ', hΓ', Δ, hΔ⟩`. -/
def InfDerivable (Ax Th : Set (Sequent S P)) (Γ Δ : Set (LabelledFormula S P))
    (hΔ : Δ.Finite) : Prop :=
  ∃ (Γ' : Set (LabelledFormula S P)) (hΓ' : Γ'.Finite),
    Γ' ⊆ Γ ∧ Derivable Ax Th ⟨Γ', hΓ', Δ, hΔ⟩

lemma infDerivable_def (Ax Th : Set (Sequent S P)) (Γ Δ : Set (LabelledFormula S P))
    (hΔ : Δ.Finite) :
    InfDerivable Ax Th Γ Δ hΔ =
      ∃ (Γ' : Set (LabelledFormula S P)) (hΓ' : Γ'.Finite),
        Γ' ⊆ Γ ∧ Derivable Ax Th ⟨Γ', hΓ', Δ, hΔ⟩ := rfl

@[simp, grind =]
theorem infDerivable_iff {Ax Th : Set (Sequent S P)} {Γ Δ : Set (LabelledFormula S P)}
    {hΔ : Δ.Finite} :
    InfDerivable Ax Th Γ Δ hΔ ↔
      ∃ (Γ' : Set (LabelledFormula S P)) (hΓ' : Γ'.Finite),
        Γ' ⊆ Γ ∧ Derivable Ax Th ⟨Γ', hΓ', Δ, hΔ⟩ := Iff.rfl

theorem infDerivable_mono_left {Ax Th : Set (Sequent S P)}
    {Γ₁ Γ₂ Δ : Set (LabelledFormula S P)} {hΔ : Δ.Finite}
    (hsub : Γ₁ ⊆ Γ₂) (h : InfDerivable Ax Th Γ₁ Δ hΔ) :
    InfDerivable Ax Th Γ₂ Δ hΔ :=
  let ⟨Γ', hΓ', hΓ'₁, hd⟩ := h
  ⟨Γ', hΓ', hΓ'₁.trans hsub, hd⟩

theorem infDerivable_mono_right {Ax Th : Set (Sequent S P)}
    {Γ Δ₁ Δ₂ : Set (LabelledFormula S P)} {hΔ₁ : Δ₁.Finite} {hΔ₂ : Δ₂.Finite}
    (hsub : Δ₁ ⊆ Δ₂) (h : InfDerivable Ax Th Γ Δ₁ hΔ₁) :
    InfDerivable Ax Th Γ Δ₂ hΔ₂ :=
  let ⟨Γ', hΓ', hsub', hd⟩ := h
  ⟨Γ', hΓ', hsub',
    Derivable.weakening (s₁ := ⟨Γ', hΓ', Δ₁, hΔ₁⟩) (s₂ := ⟨Γ', hΓ', Δ₂, hΔ₂⟩)
      Set.Subset.rfl hsub hd⟩

theorem infDerivable_of_derivable {Ax Th : Set (Sequent S P)}
    {Γ Δ : Set (LabelledFormula S P)} {hΓ : Γ.Finite} {hΔ : Δ.Finite}
    (hd : Derivable Ax Th ⟨Γ, hΓ, Δ, hΔ⟩) :
    InfDerivable Ax Th Γ Δ hΔ :=
  ⟨Γ, hΓ, Set.Subset.rfl, hd⟩

theorem infDerivable_finite_iff {Ax Th : Set (Sequent S P)} (s : Sequent S P) :
    InfDerivable Ax Th s.antecedent s.succedent s.succedent_finite ↔ Derivable Ax Th s := by
  constructor
  · rintro ⟨Γ', hΓ', hsub, hd⟩
    exact Derivable.weakening (s₁ := ⟨Γ', hΓ', s.succedent, s.succedent_finite⟩) (s₂ := s)
      hsub Set.Subset.rfl hd
  · intro hd
    exact ⟨s.antecedent, s.antecedent_finite, Set.Subset.rfl, hd.cast rfl rfl⟩

/-- A set of labelled formulas `Γ` is consistent relative to `(Ax, Th)` if
`¬ InfDerivable Ax Th Γ ∅ Set.finite_empty`. -/
def IsConsistentSet (Ax Th : Set (Sequent S P)) (Γ : Set (LabelledFormula S P)) : Prop :=
  ¬ InfDerivable Ax Th Γ ∅ Set.finite_empty

lemma isConsistentSet_def (Ax Th : Set (Sequent S P)) (Γ : Set (LabelledFormula S P)) :
    IsConsistentSet Ax Th Γ = ¬ InfDerivable Ax Th Γ ∅ Set.finite_empty := rfl

@[simp, grind =]
theorem isConsistentSet_iff {Ax Th : Set (Sequent S P)} {Γ : Set (LabelledFormula S P)} :
    IsConsistentSet Ax Th Γ ↔ ¬ InfDerivable Ax Th Γ ∅ Set.finite_empty := Iff.rfl

theorem isConsistentSet_subset {Ax Th : Set (Sequent S P)} {Γ₁ Γ₂ : Set (LabelledFormula S P)}
    (hsub : Γ₁ ⊆ Γ₂) (h : IsConsistentSet Ax Th Γ₂) : IsConsistentSet Ax Th Γ₁ :=
  fun hinf ↦ h (infDerivable_mono_left hsub hinf)

/-- A theory `Th` is consistent relative to `Ax` if the empty sequent `→` is not derivable. -/
def IsConsistentTheory (Ax Th : Set (Sequent S P)) : Prop :=
  ¬ Derivable Ax Th Sequent.empty

lemma isConsistentTheory_def (Ax Th : Set (Sequent S P)) :
    IsConsistentTheory Ax Th = ¬ Derivable Ax Th Sequent.empty := rfl

@[simp, grind =]
theorem isConsistentTheory_iff {Ax Th : Set (Sequent S P)} :
    IsConsistentTheory Ax Th ↔ ¬ Derivable Ax Th Sequent.empty := Iff.rfl

/-- A theory is consistent if and only if there exists a consistent set of labelled formulas. -/
theorem isConsistentTheory_iff_exists_isConsistentSet {Ax Th : Set (Sequent S P)} :
    IsConsistentTheory Ax Th ↔ ∃ Γ : Set (LabelledFormula S P), IsConsistentSet Ax Th Γ := by
  constructor
  · intro hcons
    refine ⟨∅, ?_⟩
    rintro ⟨Γ', _, hsub, hd⟩
    exact hcons (hd.cast (Set.subset_empty_iff.mp hsub) rfl)
  · rintro ⟨Γ, hΓ⟩ hd
    exact hΓ ⟨∅, Set.finite_empty, Set.empty_subset _, hd.cast rfl rfl⟩

/-- A set of labelled formulas `Γ` is maximal `(Ax, Th)`-unprovable for a finite succedent `Δ`
if `¬ InfDerivable Ax Th Γ Δ hΔ` and no proper superset satisfies the same condition. -/
def IsMaximalUnprovable (Ax Th : Set (Sequent S P)) (Γ Δ : Set (LabelledFormula S P))
    (hΔ : Δ.Finite) : Prop :=
  ¬ InfDerivable Ax Th Γ Δ hΔ ∧ ∀ Γ', Γ ⊆ Γ' → ¬ InfDerivable Ax Th Γ' Δ hΔ → Γ' = Γ

lemma isMaximalUnprovable_def (Ax Th : Set (Sequent S P)) (Γ Δ : Set (LabelledFormula S P))
    (hΔ : Δ.Finite) :
    IsMaximalUnprovable Ax Th Γ Δ hΔ =
      (¬ InfDerivable Ax Th Γ Δ hΔ ∧
        ∀ Γ', Γ ⊆ Γ' → ¬ InfDerivable Ax Th Γ' Δ hΔ → Γ' = Γ) := rfl

@[simp, grind =]
theorem isMaximalUnprovable_iff {Ax Th : Set (Sequent S P)} {Γ Δ : Set (LabelledFormula S P)}
    {hΔ : Δ.Finite} :
    IsMaximalUnprovable Ax Th Γ Δ hΔ ↔
      (¬ InfDerivable Ax Th Γ Δ hΔ ∧
        ∀ Γ', Γ ⊆ Γ' → ¬ InfDerivable Ax Th Γ' Δ hΔ → Γ' = Γ) := Iff.rfl

/-- A set of labelled formulas `Γ` is maximal `(Ax, Th)`-consistent if it is maximal unprovable
for the empty succedent `∅`. -/
abbrev IsMaximalConsistent (Ax Th : Set (Sequent S P)) (Γ : Set (LabelledFormula S P)) : Prop :=
  IsMaximalUnprovable Ax Th Γ ∅ Set.finite_empty

/-- Every set of labelled formulas from which `Δ` is not derivable extends to a maximal unprovable
superset `Γ'`. -/
theorem exists_isMaximalUnprovable {Ax Th : Set (Sequent S P)}
    {Γ Δ : Set (LabelledFormula S P)} {hΔ : Δ.Finite}
    (h : ¬ InfDerivable Ax Th Γ Δ hΔ) :
    ∃ Γ' : Set (LabelledFormula S P), Γ ⊆ Γ' ∧ IsMaximalUnprovable Ax Th Γ' Δ hΔ := by
  classical
  let S_unp : Set (Set (LabelledFormula S P)) :=
    {X | Γ ⊆ X ∧ ¬ InfDerivable Ax Th X Δ hΔ}
  have hΓS : Γ ∈ S_unp := ⟨Set.Subset.rfl, h⟩
  have hzorn := zorn_subset_nonempty S_unp ?_ Γ hΓS
  · obtain ⟨M, hΓM, hmax⟩ := hzorn
    refine ⟨M, hΓM, hmax.prop.2, fun Γ' hMΓ' hnd' ↦ ?_⟩
    exact (hmax.eq_of_subset ⟨hΓM.trans hMΓ', hnd'⟩ hMΓ').symm
  · intro C hCS hC ⟨X₀, hX₀⟩
    refine ⟨⋃₀ C, ⟨(hCS hX₀).1.trans (Set.subset_sUnion_of_mem hX₀), ?_⟩,
      fun _ hX ↦ Set.subset_sUnion_of_mem hX⟩
    rintro ⟨Γ', hΓ', hsub, hd⟩
    have hfin : ∀ F : Finset (LabelledFormula S P),
        (F : Set (LabelledFormula S P)) ⊆ ⋃₀ C →
        ∃ X ∈ C, (F : Set (LabelledFormula S P)) ⊆ X := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨X₀, hX₀, by simp⟩
      | @insert a F _ ih =>
        intro hF
        rw [Finset.coe_insert, Set.insert_subset_iff] at hF
        obtain ⟨X₁, hX₁, ha⟩ := Set.mem_sUnion.mp hF.1
        obtain ⟨X₂, hX₂, hF₂⟩ := ih hF.2
        rcases hC.total hX₁ hX₂ with h12 | h21
        · exact ⟨X₂, hX₂, Finset.coe_insert a F ▸ Set.insert_subset_iff.mpr ⟨h12 ha, hF₂⟩⟩
        · exact ⟨X₁, hX₁, Finset.coe_insert a F ▸ Set.insert_subset_iff.mpr ⟨ha, hF₂.trans h21⟩⟩
    obtain ⟨X, hX, hFX⟩ := hfin hΓ'.toFinset (by simpa using hsub)
    exact (hCS hX).2 ⟨Γ', hΓ', by simpa using hFX, hd⟩

/-- Every consistent set of labelled formulas extends to a maximal consistent set. -/
theorem exists_isMaximalConsistent {Ax Th : Set (Sequent S P)} {Γ : Set (LabelledFormula S P)}
    (h : IsConsistentSet Ax Th Γ) :
    ∃ Γ' : Set (LabelledFormula S P), Γ ⊆ Γ' ∧ IsMaximalConsistent Ax Th Γ' :=
  exists_isMaximalUnprovable h

/-- Any maximal unprovable set assigns a unique truth value `k : V` to every formula `φ`. -/
theorem existsUnique_mem_of_isMaximalUnprovable {Ax Th : Set (Sequent S P)}
    {Γ Δ : Set (LabelledFormula S P)} {hΔ : Δ.Finite}
    (hmax : IsMaximalUnprovable Ax Th Γ Δ hΔ) (φ : Formula S P) :
    ∃! k : V, (φ, k) ∈ Γ := by
  classical
  have hex : ∃ k : V, (φ, k) ∈ Γ := by
    by_contra hnone
    simp only [not_exists] at hnone
    have hinf : ∀ k : V, InfDerivable Ax Th (insert (φ, k) Γ) Δ hΔ := by
      intro k
      by_contra hnd
      have heq := hmax.2 (insert (φ, k) Γ) (Set.subset_insert _ _) hnd
      have hmem : (φ, k) ∈ Γ := heq ▸ Set.mem_insert _ _
      exact hnone k hmem
    choose Γk' hΓk'_fin hΓk'_sub hΓk'_der using hinf
    let Γk : V → Set (LabelledFormula S P) := fun k ↦ Γk' k \ {(φ, k)}
    have hΓk_fin : ∀ k : V, (Γk k).Finite := fun k ↦ (hΓk'_fin k).sdiff
    have hΓk_sub : ∀ k : V, Γk k ⊆ Γ := by
      intro k x hx
      rcases Set.mem_insert_iff.mp (hΓk'_sub k hx.1) with rfl | hmem
      · exact False.elim (hx.2 rfl)
      · exact hmem
    have hΓk_der : ∀ k ∈ (Set.univ : Set V), (hk : k ∈ (Set.univ : Set V)) →
        Derivable Ax Th ⟨insert (φ, k) (Γk k), (hΓk_fin k).insert _, Δ, hΔ⟩ := by
      intro k _ _
      refine Derivable.leftWeakening_subset
        (s₁ := ⟨Γk' k, hΓk'_fin k, Δ, hΔ⟩)
        (s₂ := ⟨insert (φ, k) (Γk k), (hΓk_fin k).insert _, Δ, hΔ⟩)
        ?_ rfl (hΓk'_der k)
      intro x hx
      by_cases heq : x = (φ, k)
      · exact heq ▸ Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨hx, heq⟩
    have hms := Derivable.multiShift φ (Set.univ : Set V) Γk (fun _ ↦ Δ)
      (fun k _ ↦ hΓk_fin k) (fun _ _ ↦ hΔ) hΓk_der
    have hder : Derivable Ax Th
        ⟨⋃ k ∈ (Set.univ : Set V), Γk k,
          (Set.toFinite _).biUnion fun k _ ↦ hΓk_fin k, Δ, hΔ⟩ := by
      refine Derivable.rightWeakening_subset
        (s₁ := ⟨⋃ k ∈ (Set.univ : Set V), Γk k,
          (Set.toFinite _).biUnion fun k _ ↦ hΓk_fin k,
          (⋃ k ∈ (Set.univ : Set V), Δ) ∪ labelSlice φ (Set.univ : Set V)ᶜ,
          ((Set.toFinite _).biUnion fun _ _ ↦ hΔ).union (labelSlice_finite φ _)⟩)
        (s₂ := ⟨⋃ k ∈ (Set.univ : Set V), Γk k,
          (Set.toFinite _).biUnion fun k _ ↦ hΓk_fin k, Δ, hΔ⟩)
        rfl ?_ hms
      rintro x (hx | hx)
      · simp only [Set.mem_iUnion, exists_prop] at hx
        exact hx.choose_spec.2
      · simp only [Set.compl_univ, labelSlice_empty, Set.mem_empty_iff_false] at hx
    refine hmax.1 ⟨⋃ k ∈ (Set.univ : Set V), Γk k,
      (Set.toFinite _).biUnion fun k _ ↦ hΓk_fin k, ?_, hder⟩
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨k, _, hk⟩ := hx
    exact hΓk_sub k hk
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  by_contra hne
  have hres : Derivable Ax Th
      ⟨{(φ, k'), (φ, k)}, (Set.finite_singleton _).insert _, Δ, hΔ⟩ :=
    Derivable.resolution' φ hne
      (Set.union_subset
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)))
      (by simp)
      (Derivable.ordinary φ k') (Derivable.ordinary φ k)
  exact hmax.1 ⟨{(φ, k'), (φ, k)}, (Set.finite_singleton _).insert _,
    Set.insert_subset_iff.mpr ⟨hk', Set.singleton_subset_iff.mpr hk⟩, hres⟩

/-- Every maximal unprovable set for a finite succedent `Δ` is also maximal consistent. -/
theorem isMaximalUnprovable_imp_isMaximalConsistent {Ax Th : Set (Sequent S P)}
    {Γ Δ : Set (LabelledFormula S P)} {hΔ : Δ.Finite}
    (hmax : IsMaximalUnprovable Ax Th Γ Δ hΔ) :
    IsMaximalConsistent Ax Th Γ := by
  refine ⟨fun hinf ↦ hmax.1 (infDerivable_mono_right (Set.empty_subset Δ) hinf), ?_⟩
  intro Γ' hsub hcons'
  refine Set.Subset.antisymm (fun lf hlf ↦ ?_) hsub
  rcases lf with ⟨φ, k⟩
  obtain ⟨k₀, hk₀, _⟩ := existsUnique_mem_of_isMaximalUnprovable hmax φ
  by_cases heq : k = k₀
  · exact heq ▸ hk₀
  · exfalso
    have hres : Derivable Ax Th
        ⟨{(φ, k), (φ, k₀)}, (Set.finite_singleton _).insert _, ∅, Set.finite_empty⟩ :=
      Derivable.resolution' φ heq
        (Set.union_subset
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
          (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)))
        (by simp)
        (Derivable.ordinary φ k) (Derivable.ordinary φ k₀)
    exact hcons' ⟨{(φ, k), (φ, k₀)}, (Set.finite_singleton _).insert _,
      Set.insert_subset_iff.mpr ⟨hlf, Set.singleton_subset_iff.mpr (hsub hk₀)⟩, hres⟩

end InfiniteDerivability

section CanonicalModelConstruction

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- The carrier type of worlds of the canonical Kripke model: maximal `(Ax, Th)`-consistent sets
of labelled formulas. -/
abbrev CanonicalWorld (Ax Th : Set (Sequent S P)) : Type (max uV uC uP) :=
  {Γ : Set (LabelledFormula S P) // IsMaximalConsistent Ax Th Γ}

/-- The unique truth value `k : V` assigned to a formula `φ` by a canonical world `u`. -/
noncomputable def CanonicalWorld.valOf {Ax Th : Set (Sequent S P)}
    (u : CanonicalWorld Ax Th) (φ : Formula S P) : V :=
  Classical.choose (existsUnique_mem_of_isMaximalUnprovable u.2 φ).exists

@[simp]
theorem CanonicalWorld.valOf_spec {Ax Th : Set (Sequent S P)}
    (u : CanonicalWorld Ax Th) (φ : Formula S P) : (φ, u.valOf φ) ∈ u.1 :=
  Classical.choose_spec (existsUnique_mem_of_isMaximalUnprovable u.2 φ).exists

theorem CanonicalWorld.mem_iff_valOf_eq {Ax Th : Set (Sequent S P)}
    {u : CanonicalWorld Ax Th} {φ : Formula S P} {k : V} :
    (φ, k) ∈ u.1 ↔ u.valOf φ = k := by
  constructor
  · intro hk
    exact (existsUnique_mem_of_isMaximalUnprovable u.2 φ).unique (u.valOf_spec φ) hk
  · rintro rfl
    exact u.valOf_spec φ

private theorem infDerivable_empty_of_derivable_finset {Ax Th : Set (Sequent S P)}
    (u : CanonicalWorld Ax Th) (B : Finset (LabelledFormula S P)) :
    (∀ lf ∈ B, lf ∉ u.1) →
    ∀ {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite), Γ ⊆ u.1 →
      Derivable Ax Th ⟨Γ, hΓ, (B : Set (LabelledFormula S P)), B.finite_toSet⟩ →
      InfDerivable Ax Th u.1 ∅ Set.finite_empty := by
  classical
  intro hB
  induction B using Finset.induction_on with
  | empty =>
    intro Γ hΓ hsub hd
    exact ⟨Γ, hΓ, hsub, hd.cast rfl (by simp)⟩
  | @insert lf B _ ih =>
    intro Γ hΓ hsub hd
    rcases lf with ⟨ψ, k⟩
    have hmem_not : (ψ, k) ∉ u.1 := hB (ψ, k) (Finset.mem_insert_self _ _)
    have hne : u.valOf ψ ≠ k := fun heq ↦ hmem_not (u.mem_iff_valOf_eq.mpr heq)
    have hd' := Derivable.rightShift hΓ B.finite_toSet ψ hne.symm (hd.cast rfl (by simp))
    refine ih (fun x hx ↦ hB x (Finset.mem_insert_of_mem hx)) (hΓ.insert _) ?_ hd'
    exact Set.insert_subset_iff.mpr ⟨u.valOf_spec ψ, hsub⟩

/-- If `s` is derivable and its entire antecedent belongs to a canonical world `u`, then at least
one formula in its succedent belongs to `u`. -/
theorem CanonicalWorld.exists_mem_succedent_of_derivable {Ax Th : Set (Sequent S P)}
    (u : CanonicalWorld Ax Th) {s : Sequent S P} (hd : Derivable Ax Th s)
    (hsub : s.antecedent ⊆ u.1) : ∃ lf ∈ s.succedent, lf ∈ u.1 := by
  classical
  by_contra hnone
  simp only [not_exists, not_and] at hnone
  have hB : ∀ lf ∈ s.succedent_finite.toFinset, lf ∉ u.1 := fun lf hlf ↦
    hnone lf (s.succedent_finite.mem_toFinset.mp hlf)
  have hinf := infDerivable_empty_of_derivable_finset u s.succedent_finite.toFinset hB
    s.antecedent_finite hsub (hd.cast rfl (by simp))
  exact u.2.1 hinf

/-- The canonical Kripke model $M_{Ax, Th}$ built from maximal `(Ax, Th)`-consistent sets. -/
noncomputable def canonicalModel (Ax Th : Set (Sequent S P))
    (hcons : IsConsistentTheory Ax Th) :
    KripkeModel.{max uV uC uP, uV, uC, uP} S P where
  World := CanonicalWorld Ax Th
  world_nonempty := by
    have hinf : ¬ InfDerivable Ax Th (∅ : Set (LabelledFormula S P)) ∅ Set.finite_empty := by
      rintro ⟨Γ', _, hsub, hd⟩
      exact hcons (hd.cast (Set.subset_empty_iff.mp hsub) rfl)
    obtain ⟨Γ', _, hmax⟩ := exists_isMaximalUnprovable hinf
    exact ⟨⟨Γ', hmax⟩⟩
  rel := {p : CanonicalWorld Ax Th × CanonicalWorld Ax Th |
    ∀ ψ : Formula S P, p.1.valOf (.box ψ) ≤ p.2.valOf ψ ∧ p.2.valOf ψ ≤ p.1.valOf (.dia ψ)}
  val u p := u.valOf (.var p)

@[simp, grind =]
theorem mem_canonicalModel_rel_iff {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) {u v : CanonicalWorld Ax Th} :
    (u, v) ∈ (canonicalModel Ax Th hcons).rel ↔
      ∀ ψ : Formula S P, u.valOf (.box ψ) ≤ v.valOf ψ ∧ v.valOf ψ ≤ u.valOf (.dia ψ) :=
  Iff.rfl

@[simp]
theorem canonicalModel_val {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) (u : CanonicalWorld Ax Th) (p : P) :
    (canonicalModel Ax Th hcons).val u p = u.valOf (.var p) := rfl

/-- Accessibility in the canonical model is equivalent to disjointness `crossSet u.1 ∩ v.1 = ∅`.
-/
theorem canonicalRel_iff_disjoint_crossSet {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) {u v : CanonicalWorld Ax Th} :
    (u, v) ∈ (canonicalModel Ax Th hcons).rel ↔ crossSet u.1 ∩ v.1 = ∅ := by
  rw [mem_canonicalModel_rel_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h ⟨ψ, k⟩ ⟨hcross, hv⟩
    rcases hcross with ⟨i, j, hi, hj, hk⟩
    have hi' : u.valOf (.box ψ) = i := CanonicalWorld.mem_iff_valOf_eq.mp hi
    have hj' : u.valOf (.dia ψ) = j := CanonicalWorld.mem_iff_valOf_eq.mp hj
    have hk' : v.valOf ψ = k := CanonicalWorld.mem_iff_valOf_eq.mp hv
    simp only [mem_complInterval_iff] at hk
    have hψ := h ψ
    rw [hi', hj', hk'] at hψ
    rcases hk with hlt | hlt
    · exact absurd hψ.1 (not_le_of_gt hlt)
    · exact absurd hψ.2 (not_le_of_gt hlt)
  · intro hdisj ψ
    by_contra hnot
    have hmem : (ψ, v.valOf ψ) ∈ crossSet u.1 := by
      refine ⟨u.valOf (.box ψ), u.valOf (.dia ψ), u.valOf_spec _, u.valOf_spec _, ?_⟩
      rw [mem_complInterval_iff]
      by_cases h1 : u.valOf (.box ψ) ≤ v.valOf ψ
      · exact Or.inr (lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩)
      · exact Or.inl (lt_of_not_ge h1)
    exact hdisj (ψ, v.valOf ψ) ⟨hmem, v.valOf_spec ψ⟩

end CanonicalModelConstruction

section TruthLemmaAndMVKCompleteness

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

private theorem le_of_box_mem_of_dia_mem_of_ne {Ax Th : Set (Sequent S P)}
    {Γ : Set (LabelledFormula S P)} (hcons : IsConsistentSet Ax Th Γ)
    {ψ : Formula S P} {i j : V} (hi : (.box ψ, i) ∈ Γ) (hj : (.dia ψ, j) ∈ Γ)
    (hne : i ≠ ⊤ ∨ j ≠ ⊥) : i ≤ j := by
  by_contra hlt
  have hji : j < i := lt_of_not_ge hlt
  rcases hne with hiTop | hjBot
  · have h₁ : Derivable Ax Th
        ⟨{(.box ψ, i)}, Set.finite_singleton _,
         ∅ ∪ labelSlice (.dia ψ) (Set.Ici i),
         Set.finite_empty.union (labelSlice_finite _ _)⟩ :=
      ((example1_box_le_dia (S := S) (P := P) ψ hiTop).mono
        (Set.empty_subset Ax) (Set.empty_subset Th)).cast rfl (by ext lf; simp)
    have h₂ := Derivable.rightShift_slice (Set.finite_singleton _) Set.finite_empty
      (.dia ψ) (not_le.mpr hji) h₁
    exact hcons ⟨insert (.dia ψ, j) {(.box ψ, i)}, (Set.finite_singleton _).insert _,
      Set.insert_subset_iff.mpr ⟨hj, Set.singleton_subset_iff.mpr hi⟩, h₂⟩
  · have h₁ : Derivable Ax Th
        ⟨{(.dia ψ, j)}, Set.finite_singleton _,
         ∅ ∪ labelSlice (.box ψ) (Set.Iic j),
         Set.finite_empty.union (labelSlice_finite _ _)⟩ :=
      ((example1_dia_ge_box (S := S) (P := P) ψ hjBot).mono
        (Set.empty_subset Ax) (Set.empty_subset Th)).cast rfl (by ext lf; simp)
    have h₂ := Derivable.rightShift_slice (Set.finite_singleton _) Set.finite_empty
      (.box ψ) (not_le.mpr hji) h₁
    exact hcons ⟨insert (.box ψ, i) {(.dia ψ, j)}, (Set.finite_singleton _).insert _,
      Set.insert_subset_iff.mpr ⟨hi, Set.singleton_subset_iff.mpr hj⟩, h₂⟩

/-- If `Γ` is consistent and contains `(\Box φ', k)` with `k ≠ ⊤`, as well as `(\Box ψ, i)` and
`(\Diamond ψ, j)`, then `i ≤ j`. -/
theorem le_of_box_mem_of_dia_mem {Ax Th : Set (Sequent S P)} {Γ : Set (LabelledFormula S P)}
    (hcons : IsConsistentSet Ax Th Γ) {φ' ψ : Formula S P} {k i j : V}
    (hφ' : (.box φ', k) ∈ Γ) (hk : k ≠ ⊤)
    (hi : (.box ψ, i) ∈ Γ) (hj : (.dia ψ, j) ∈ Γ) : i ≤ j := by
  by_cases hiTop : i = ⊤
  · by_cases hjBot : j = ⊥
    · subst hiTop; subst hjBot
      have hde : Derivable Ax Th
          ⟨{(.box ψ, ⊤), (.dia ψ, ⊥)}, (Set.finite_singleton _).insert _,
           {(.box φ', ⊤)}, Set.finite_singleton _⟩ :=
        (example3_dead_end_box (S := S) (P := P) ψ φ').mono
          (Set.empty_subset Ax) (Set.empty_subset Th)
      have hres : Derivable Ax Th
          ⟨{(.box ψ, ⊤), (.dia ψ, ⊥), (.box φ', k)},
            ((Set.finite_singleton _).insert _).insert _, ∅, Set.finite_empty⟩ :=
        Derivable.resolution' (.box φ') hk.symm
          (by intro lf hlf; simp only [Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hlf ⊢; tauto)
          (by simp)
          hde (Derivable.ordinary (.box φ') k)
      exact False.elim (hcons ⟨{(.box ψ, ⊤), (.dia ψ, ⊥), (.box φ', k)},
        ((Set.finite_singleton _).insert _).insert _,
        Set.insert_subset_iff.mpr ⟨hi, Set.insert_subset_iff.mpr
          ⟨hj, Set.singleton_subset_iff.mpr hφ'⟩⟩,
        hres⟩)
    · exact le_of_box_mem_of_dia_mem_of_ne hcons hi hj (Or.inr hjBot)
  · exact le_of_box_mem_of_dia_mem_of_ne hcons hi hj (Or.inl hiTop)

/-- Dual interval-consistency lemma: if `Γ` is consistent and contains `(\Diamond φ', k)` with
`k ≠ ⊥`, as well as `(\Box ψ, i)` and `(\Diamond ψ, j)`, then `i ≤ j`. -/
theorem le_of_box_mem_of_dia_mem_of_dia {Ax Th : Set (Sequent S P)}
    {Γ : Set (LabelledFormula S P)} (hcons : IsConsistentSet Ax Th Γ)
    {φ' ψ : Formula S P} {k i j : V}
    (hφ' : (.dia φ', k) ∈ Γ) (hk : k ≠ ⊥)
    (hi : (.box ψ, i) ∈ Γ) (hj : (.dia ψ, j) ∈ Γ) : i ≤ j := by
  by_cases hiTop : i = ⊤
  · by_cases hjBot : j = ⊥
    · subst hiTop; subst hjBot
      have hde : Derivable Ax Th
          ⟨{(.box ψ, ⊤), (.dia ψ, ⊥)}, (Set.finite_singleton _).insert _,
           {(.dia φ', ⊥)}, Set.finite_singleton _⟩ :=
        (example3_dead_end_dia (S := S) (P := P) ψ φ').mono
          (Set.empty_subset Ax) (Set.empty_subset Th)
      have hres : Derivable Ax Th
          ⟨{(.box ψ, ⊤), (.dia ψ, ⊥), (.dia φ', k)},
            ((Set.finite_singleton _).insert _).insert _, ∅, Set.finite_empty⟩ :=
        Derivable.resolution' (.dia φ') hk.symm
          (by intro lf hlf; simp only [Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hlf ⊢; tauto)
          (by simp)
          hde (Derivable.ordinary (.dia φ') k)
      exact False.elim (hcons ⟨{(.box ψ, ⊤), (.dia ψ, ⊥), (.dia φ', k)},
        ((Set.finite_singleton _).insert _).insert _,
        Set.insert_subset_iff.mpr ⟨hi, Set.insert_subset_iff.mpr
          ⟨hj, Set.singleton_subset_iff.mpr hφ'⟩⟩,
        hres⟩)
    · exact le_of_box_mem_of_dia_mem_of_ne hcons hi hj (Or.inr hjBot)
  · exact le_of_box_mem_of_dia_mem_of_ne hcons hi hj (Or.inl hiTop)

private noncomputable def canonicalSub {Ax Th : Set (Sequent S P)} (u : CanonicalWorld Ax Th)
    (F : Finset (Formula S P)) : Set (LabelledFormula S P) :=
  ⋃ ψ ∈ F, {(.box ψ, u.valOf (.box ψ)), (.dia ψ, u.valOf (.dia ψ))}

private theorem canonicalSub_finite {Ax Th : Set (Sequent S P)} (u : CanonicalWorld Ax Th)
    (F : Finset (Formula S P)) : (canonicalSub u F).Finite :=
  F.finite_toSet.biUnion fun _ _ ↦ (Set.finite_singleton _).insert _

private theorem canonicalSub_subset {Ax Th : Set (Sequent S P)} (u : CanonicalWorld Ax Th)
    (F : Finset (Formula S P)) : canonicalSub u F ⊆ u.1 := by
  intro lf hlf
  simp only [canonicalSub, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_prop] at hlf
  rcases hlf with ⟨ψ, _, rfl | rfl⟩ <;> exact u.valOf_spec _

private theorem exists_succ_of_not_derivable_cross {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) (u : CanonicalWorld Ax Th)
    (hle : ∀ ψ : Formula S P, u.valOf (.box ψ) ≤ u.valOf (.dia ψ))
    {φ' : Formula S P} {k : V}
    (hnd : ∀ F : Finset (Formula S P),
      ¬ Derivable Ax Th
        ⟨{(φ', k)}, Set.finite_singleton _,
         crossSet (canonicalSub u F), crossSet_finite (canonicalSub_finite u F)⟩) :
    ∃ v : CanonicalWorld Ax Th, (u, v) ∈ (canonicalModel Ax Th hcons).rel ∧ v.valOf φ' = k := by
  classical
  let I : Formula S P → Set V := fun ψ ↦ labelInterval (u.valOf (.box ψ)) (u.valOf (.dia ψ))
  let Y : Formula S P → Type uV := fun ψ ↦ {x : V // x ∈ I ψ}
  let X : Type (max uC uP uV) := ∀ ψ : Formula S P, Y ψ
  have hcons_exists : ∃ c : X,
      IsConsistentSet Ax Th (insert (φ', k) (Set.range fun ψ ↦ (ψ, (c ψ).1))) := by
    by_contra hall
    simp only [not_exists, isConsistentSet_iff, not_not] at hall
    choose Γc hΓc_fin hΓc_sub hΓc_der using hall
    let Fc : X → Finset (Formula S P) := fun c ↦ (hΓc_fin c).toFinset.image Prod.fst
    have hFc_der : ∀ c : X,
        Derivable Ax Th
          ⟨insert (φ', k) (Set.range fun ψ : Fc c ↦ (ψ.1, (c ψ.1).1)),
           (Set.finite_range _).insert _, ∅, Set.finite_empty⟩ := by
      intro c
      refine Derivable.leftWeakening_subset
        (s₁ := ⟨Γc c, hΓc_fin c, ∅, Set.finite_empty⟩)
        (s₂ := ⟨insert (φ', k) (Set.range fun ψ : Fc c ↦ (ψ.1, (c ψ.1).1)),
          (Set.finite_range _).insert _, ∅, Set.finite_empty⟩)
        ?_ rfl (hΓc_der c)
      intro x hx
      rcases Set.mem_insert_iff.mp (hΓc_sub c hx) with rfl | ⟨ψ, rfl⟩
      · exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ ⟨⟨ψ, ?_⟩, rfl⟩
        exact Finset.mem_image.mpr ⟨(ψ, (c ψ).1), (hΓc_fin c).mem_toFinset.mpr hx, rfl⟩
    let _ : ∀ ψ, TopologicalSpace (Y ψ) := fun _ ↦ ⊥
    have _ : ∀ ψ, DiscreteTopology (Y ψ) := fun _ ↦ ⟨rfl⟩
    have _ : ∀ ψ, Finite (Y ψ) := fun ψ ↦ (Subtype.finite : Finite {x : V // x ∈ I ψ})
    have _ : ∀ ψ, CompactSpace (Y ψ) := fun _ ↦ Finite.compactSpace
    have _ : CompactSpace X := Pi.compactSpace
    let U : X → Set X := fun c ↦ ⋂ ψ ∈ Fc c, (fun c' : X ↦ c' ψ) ⁻¹' {c ψ}
    have hU_open : ∀ c : X, IsOpen (U c) := fun c ↦
      isOpen_biInter_finset fun ψ _ ↦ (isOpen_discrete {c ψ}).preimage (continuous_apply ψ)
    have hU_cover : (Set.univ : Set X) ⊆ ⋃ c : X, U c := by
      intro c _
      refine Set.mem_iUnion.mpr ⟨c, Set.mem_iInter₂.mpr fun ψ _ ↦ rfl⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
    let F : Finset (Formula S P) := t.biUnion Fc
    have hb_der : ∀ b : F → V, (∀ ψ : F, b ψ ∈ I ψ.1) →
        Derivable Ax Th
          ⟨{(φ', k)} ∪ Set.range (fun ψ : F ↦ (ψ.1, b ψ)),
           (Set.finite_singleton _).union (Set.finite_range _), ∅, Set.finite_empty⟩ := by
      intro b hb
      let c' : X := fun ψ ↦
        if h : ψ ∈ F then ⟨b ⟨ψ, h⟩, hb ⟨ψ, h⟩⟩ else ⟨u.valOf (.box ψ), le_rfl, hle ψ⟩
      have hc'mem : c' ∈ ⋃ c ∈ t, U c := ht (Set.mem_univ c')
      simp only [Set.mem_iUnion, exists_prop] at hc'mem
      obtain ⟨c, hct, hc'U⟩ := hc'mem
      refine Derivable.leftWeakening_subset
        (s₁ := ⟨insert (φ', k) (Set.range fun ψ : Fc c ↦ (ψ.1, (c ψ.1).1)),
          (Set.finite_range _).insert _, ∅, Set.finite_empty⟩)
        (s₂ := ⟨{(φ', k)} ∪ Set.range (fun ψ : F ↦ (ψ.1, b ψ)),
          (Set.finite_singleton _).union (Set.finite_range _), ∅, Set.finite_empty⟩)
        ?_ rfl (hFc_der c)
      rintro x (rfl | ⟨⟨ψ, hψFc⟩, rfl⟩)
      · exact Set.mem_union_left _ rfl
      · have hψF : ψ ∈ F := Finset.mem_biUnion.mpr ⟨c, hct, hψFc⟩
        have hc_eq : c ψ = c' ψ := (Set.mem_iInter₂.mp hc'U ψ hψFc).symm
        have hval_eq : (c ψ).1 = b ⟨ψ, hψF⟩ := by
          rw [hc_eq]
          simp [c', hψF]
        exact Set.mem_union_right _ ⟨⟨ψ, hψF⟩, Prod.ext rfl hval_eq.symm⟩
    have hsms := Derivable.superMultiShift_finset_const F I (Γ₀ := {(φ', k)}) (Δ₀ := ∅)
      (Set.finite_singleton _) Set.finite_empty hb_der
    have hcross : Derivable Ax Th
        ⟨{(φ', k)}, Set.finite_singleton _,
         crossSet (canonicalSub u F), crossSet_finite (canonicalSub_finite u F)⟩ := by
      refine Derivable.rightWeakening_subset
        (s₁ := ⟨{(φ', k)}, Set.finite_singleton _,
          ∅ ∪ ⋃ ψ ∈ F, labelSlice ψ (I ψ)ᶜ,
          Set.finite_empty.union (F.finite_toSet.biUnion fun _ _ ↦ labelSlice_finite _ _)⟩)
        (s₂ := ⟨{(φ', k)}, Set.finite_singleton _,
          crossSet (canonicalSub u F), crossSet_finite (canonicalSub_finite u F)⟩)
        rfl ?_ hsms
      rintro ⟨ψ, m⟩ (h | h)
      · exact False.elim h
      · simp only [Set.mem_iUnion, exists_prop, mem_labelSlice_iff] at h
        rcases h with ⟨χ, hχF, hψχ, hm⟩
        cases hψχ
        exact ⟨u.valOf (.box ψ), u.valOf (.dia ψ),
          Set.mem_biUnion hχF (Set.mem_insert _ _),
          Set.mem_biUnion hχF (Set.mem_insert_of_mem _ rfl), hm⟩
    exact hnd F hcross
  obtain ⟨c, hc⟩ := hcons_exists
  obtain ⟨Γ', hsub, hmax⟩ := exists_isMaximalConsistent hc
  let v : CanonicalWorld Ax Th := ⟨Γ', hmax⟩
  refine ⟨v, ?_, v.mem_iff_valOf_eq.mp (hsub (Set.mem_insert _ _))⟩
  intro ψ
  have hmem : v.valOf ψ = (c ψ).1 :=
    v.mem_iff_valOf_eq.mp (hsub (Set.mem_insert_of_mem _ ⟨ψ, rfl⟩))
  rw [hmem]
  exact (c ψ).2

private theorem exists_succ_of_box {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) (u : CanonicalWorld Ax Th)
    {φ' : Formula S P} (hk : u.valOf (.box φ') ≠ ⊤) :
    ∃ v : CanonicalWorld Ax Th,
      (u, v) ∈ (canonicalModel Ax Th hcons).rel ∧ v.valOf φ' = u.valOf (.box φ') := by
  refine exists_succ_of_not_derivable_cross hcons u
    (fun ψ ↦ le_of_box_mem_of_dia_mem u.2.1 (u.valOf_spec (.box φ')) hk
      (u.valOf_spec _) (u.valOf_spec _)) fun F hd ↦ ?_
  have hmvk := Derivable.mvk1 (canonicalSub_finite u F) hk hd
  refine u.2.1 ⟨insert (.box φ', u.valOf (.box φ')) (canonicalSub u F),
    (canonicalSub_finite u F).insert _, ?_, hmvk⟩
  exact Set.insert_subset_iff.mpr ⟨u.valOf_spec (.box φ'), canonicalSub_subset u F⟩

private theorem exists_succ_of_dia {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) (u : CanonicalWorld Ax Th)
    {φ' : Formula S P} (hk : u.valOf (.dia φ') ≠ ⊥) :
    ∃ v : CanonicalWorld Ax Th,
      (u, v) ∈ (canonicalModel Ax Th hcons).rel ∧ v.valOf φ' = u.valOf (.dia φ') := by
  refine exists_succ_of_not_derivable_cross hcons u
    (fun ψ ↦ le_of_box_mem_of_dia_mem_of_dia u.2.1 (u.valOf_spec (.dia φ')) hk
      (u.valOf_spec _) (u.valOf_spec _)) fun F hd ↦ ?_
  have hmvk := Derivable.mvk2 (canonicalSub_finite u F) hk hd
  refine u.2.1 ⟨insert (.dia φ', u.valOf (.dia φ')) (canonicalSub u F),
    (canonicalSub_finite u F).insert _, ?_, hmvk⟩
  exact Set.insert_subset_iff.mpr ⟨u.valOf_spec (.dia φ'), canonicalSub_subset u F⟩

/-- Truth lemma for the canonical model: every formula `φ` evaluates at canonical world `u` to
`u.valOf φ`. -/
theorem canonicalModel_eval {Ax Th : Set (Sequent S P)} (hcons : IsConsistentTheory Ax Th)
    (φ : Formula S P) (u : CanonicalWorld Ax Th) :
    (canonicalModel Ax Th hcons).eval φ u = u.valOf φ := by
  induction φ generalizing u with
  | var p => rfl
  | conn c args ih =>
    change S.table c (fun i ↦ (canonicalModel Ax Th hcons).eval (args i) u) =
      u.valOf (.conn c args)
    have htbl : Derivable Ax Th
        ⟨Set.range (fun i ↦ (args i, u.valOf (args i))), Set.finite_range _,
         {(Formula.conn c args, S.table c fun i ↦ u.valOf (args i))},
         Set.finite_singleton _⟩ :=
      Derivable.table c args (fun i ↦ u.valOf (args i))
    have hsub : Set.range (fun i ↦ (args i, u.valOf (args i))) ⊆ u.1 := by
      rintro _ ⟨i, rfl⟩
      exact u.valOf_spec (args i)
    obtain ⟨lf, hlf, hmem⟩ := u.exists_mem_succedent_of_derivable htbl hsub
    rw [Set.mem_singleton_iff] at hlf
    subst hlf
    have heq : u.valOf (.conn c args) = S.table c (fun i ↦ u.valOf (args i)) :=
      u.mem_iff_valOf_eq.mp hmem
    rw [heq]
    exact congrArg (S.table c) (funext fun i ↦ ih i u)
  | box φ' ih =>
    change finInf ((fun v : CanonicalWorld Ax Th ↦
      (canonicalModel Ax Th hcons).eval φ' v) '' (canonicalModel Ax Th hcons).succ u) = _
    rw [finInf_eq_iff]
    refine ⟨?_, fun hk ↦ ?_⟩
    · rintro x ⟨v, hv, rfl⟩
      exact (hv φ').1.trans (le_of_eq (ih v).symm)
    · obtain ⟨v, hv, hval⟩ := exists_succ_of_box hcons u hk
      exact ⟨v, hv, (ih v).trans hval⟩
  | dia φ' ih =>
    change finSup ((fun v : CanonicalWorld Ax Th ↦
      (canonicalModel Ax Th hcons).eval φ' v) '' (canonicalModel Ax Th hcons).succ u) = _
    rw [finSup_eq_iff]
    refine ⟨?_, fun hk ↦ ?_⟩
    · rintro x ⟨v, hv, rfl⟩
      exact (le_of_eq (ih v)).trans (hv φ').2
    · obtain ⟨v, hv, hval⟩ := exists_succ_of_dia hcons u hk
      exact ⟨v, hv, (ih v).trans hval⟩

/-- Truth lemma (labelled form): `(φ, k) ∈ u.1` if and only if the canonical model satisfies
`(φ, k)` at `u`. -/
theorem canonicalModel_truth {Ax Th : Set (Sequent S P)} (hcons : IsConsistentTheory Ax Th)
    (φ : Formula S P) (k : V) (u : CanonicalWorld Ax Th) :
    (φ, k) ∈ u.1 ↔ (canonicalModel Ax Th hcons).SatisfiesLabelled u (φ, k) := by
  change (φ, k) ∈ u.1 ↔ (canonicalModel Ax Th hcons).eval φ u = k
  rw [CanonicalWorld.mem_iff_valOf_eq, canonicalModel_eval hcons φ u]

/-- Every sequent derivable from `Ax` and `Th` holds in the canonical model `canonicalModel Ax Th`.
-/
theorem canonicalModel_modelsSequent_of_derivable {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) {s : Sequent S P} (hd : Derivable Ax Th s) :
    (canonicalModel Ax Th hcons).ModelsSequent s := by
  intro u hu
  have hsub : s.antecedent ⊆ u.1 := fun lf hlf ↦
    (canonicalModel_truth hcons lf.1 lf.2 u).mpr (hu lf hlf)
  obtain ⟨lf, hlf, hmem⟩ := u.exists_mem_succedent_of_derivable hd hsub
  exact ⟨lf, hlf, (canonicalModel_truth hcons lf.1 lf.2 u).mp hmem⟩

/-- The canonical model `canonicalModel Ax Th hcons` models the theory `Th`. -/
theorem canonicalModel_modelsTheory {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) :
    (canonicalModel Ax Th hcons).ModelsTheory Th :=
  fun _ hs ↦ canonicalModel_modelsSequent_of_derivable hcons (.mem_th hs)

/-- The canonical model `canonicalModel Ax Th hcons` models the axiom set `Ax`. -/
theorem canonicalModel_modelsAxioms {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) :
    (canonicalModel Ax Th hcons).ModelsTheory Ax :=
  fun _ hs ↦ canonicalModel_modelsSequent_of_derivable hcons (.mem_ax hs)

/-- If any sequent `s` is underivable from `Ax` and `Th`, then `(Ax, Th)` is consistent. -/
theorem isConsistentTheory_of_not_derivable {Ax Th : Set (Sequent S P)} {s : Sequent S P}
    (hnd : ¬ Derivable Ax Th s) : IsConsistentTheory Ax Th :=
  fun hd ↦ hnd (hd.weakening (Set.empty_subset _) (Set.empty_subset _))

/-- If `s` is underivable from `Ax` and `Th`, then the canonical model falsifies `s` for any
consistency proof `hcons`. -/
theorem canonicalModel_not_modelsSequent_of_not_derivable' {Ax Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory Ax Th) {s : Sequent S P} (hnd : ¬ Derivable Ax Th s) :
    ¬ (canonicalModel Ax Th hcons).ModelsSequent s := by
  have hinf : ¬ InfDerivable Ax Th s.antecedent s.succedent s.succedent_finite :=
    fun h ↦ hnd ((infDerivable_finite_iff s).mp h)
  obtain ⟨Γ', hsub, hmax⟩ := exists_isMaximalUnprovable hinf
  let u : CanonicalWorld Ax Th := ⟨Γ', isMaximalUnprovable_imp_isMaximalConsistent hmax⟩
  intro hmod
  obtain ⟨lf, hlf, hsat⟩ := hmod u fun lf' hlf' ↦
    (canonicalModel_truth hcons lf'.1 lf'.2 u).mp (hsub hlf')
  have hmem : lf ∈ Γ' := (canonicalModel_truth hcons lf.1 lf.2 u).mpr hsat
  exact hmax.1 ⟨{lf}, Set.finite_singleton lf, Set.singleton_subset_iff.mpr hmem,
    Derivable.ordinary_mem rfl hlf⟩

/-- If `s` is underivable from `Ax` and `Th`, then `(Ax, Th)` is consistent and the canonical model
falsifies `s`. -/
theorem canonicalModel_not_modelsSequent_of_not_derivable {Ax Th : Set (Sequent S P)}
    {s : Sequent S P} (hnd : ¬ Derivable Ax Th s) :
    ∃ hcons : IsConsistentTheory Ax Th,
      ¬ (canonicalModel Ax Th hcons).ModelsSequent s :=
  ⟨isConsistentTheory_of_not_derivable hnd,
    canonicalModel_not_modelsSequent_of_not_derivable' _ hnd⟩

/-- General soundness and strong completeness of `Derivable Ax Th s` over Kripke models in
`Type (max uV uC uP)`. -/
theorem derivable_iff_semanticallyEntails_of_modelsTheory {Ax Th : Set (Sequent S P)}
    {s : Sequent S P} :
    Derivable Ax Th s ↔
      ∀ M : KripkeModel.{max uV uC uP, uV, uC, uP} S P,
        M.ModelsTheory Ax → M.ModelsTheory Th → M.ModelsSequent s := by
  constructor
  · intro hd M hAx hTh
    exact Derivable.sound M hAx hTh hd
  · intro hsem
    by_contra hnd
    obtain ⟨hcons, hnot⟩ := canonicalModel_not_modelsSequent_of_not_derivable hnd
    exact hnot (hsem (canonicalModel Ax Th hcons)
      (canonicalModel_modelsAxioms hcons) (canonicalModel_modelsTheory hcons))

/-- General soundness and strong completeness of `Derivable Ax Th s` over Kripke models in any
lifted world universe `Type (max uV uC uP uW)`. -/
theorem derivable_iff_semanticallyEntails_of_modelsTheory_ulift {Ax Th : Set (Sequent S P)}
    {s : Sequent S P} :
    Derivable Ax Th s ↔
      ∀ M : KripkeModel.{max uV uC uP uW, uV, uC, uP} S P,
        M.ModelsTheory Ax → M.ModelsTheory Th → M.ModelsSequent s := by
  constructor
  · intro hd M hAx hTh
    exact Derivable.sound M hAx hTh hd
  · intro hsem
    refine derivable_iff_semanticallyEntails_of_modelsTheory.mpr fun M hAx hTh ↦ ?_
    have hulift := hsem (KripkeModel.ulift.{max uV uC uP, uW} M)
      ((M.modelsTheory_ulift_iff Ax).mpr hAx)
      ((M.modelsTheory_ulift_iff Th).mpr hTh)
    exact (M.modelsSequent_ulift_iff s).mp hulift

/-- Soundness and strong completeness of `mv-K` over Kripke models in `Type (max uV uC uP)`. -/
theorem mvkDerivable_iff_semanticallyEntails {Th : Set (Sequent S P)} {s : Sequent S P} :
    MVKDerivable Th s ↔ SemanticallyEntails.{max uV uC uP, uV, uC, uP} Th s := by
  change Derivable ∅ Th s ↔ SemanticallyEntails.{max uV uC uP, uV, uC, uP} Th s
  rw [derivable_iff_semanticallyEntails_of_modelsTheory, semanticallyEntails_iff]
  constructor
  · intro h M hTh
    exact h M (fun _ hx ↦ False.elim (Set.notMem_empty _ hx)) hTh
  · intro h M _ hTh
    exact h M hTh

/-- Soundness and strong completeness of `mv-K` over Kripke models in any lifted world universe
`Type (max uV uC uP uW)`. -/
theorem mvkDerivable_iff_semanticallyEntails_ulift {Th : Set (Sequent S P)} {s : Sequent S P} :
    MVKDerivable Th s ↔ SemanticallyEntails.{max uV uC uP uW, uV, uC, uP} Th s := by
  constructor
  · exact MVKDerivable.semanticallyEntails
  · intro hsem
    exact mvkDerivable_iff_semanticallyEntails.mpr (semanticallyEntails_of_ulift hsem)

end TruthLemmaAndMVKCompleteness

section ModalExtensions

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

private theorem canonicalWorld_le_of_labelAtLeast {Ax Th : Set (Sequent S P)}
    (u : CanonicalWorld Ax Th) {φ₁ φ₂ : Formula S P}
    (hmem : ⟨{(φ₁, u.valOf φ₁)}, Set.finite_singleton _,
      labelAtLeast φ₂ (u.valOf φ₁), labelAtLeast_finite _ _⟩ ∈ Ax) :
    u.valOf φ₁ ≤ u.valOf φ₂ := by
  obtain ⟨lf, hlf, hmem_u⟩ := u.exists_mem_succedent_of_derivable (.mem_ax hmem)
    (Set.singleton_subset_iff.mpr (u.valOf_spec φ₁))
  rw [mem_labelAtLeast_iff] at hlf
  rcases lf with ⟨χ, m⟩
  rcases hlf with ⟨rfl, hle⟩
  exact (u.mem_iff_valOf_eq.mp hmem_u) ▸ hle

/-- If `extTotalAxioms ⊆ Ax`, then the canonical model `canonicalModel Ax Th hcons` is serial. -/
theorem canonicalModel_isSerial_of_extTotalAxioms {Ax Th : Set (Sequent S P)}
    (hAx : extTotalAxioms ⊆ Ax) (hcons : IsConsistentTheory Ax Th) :
    (canonicalModel Ax Th hcons).IsSerial := by
  intro u
  by_cases hbot : (⊥ : V) < ⊤
  · by_cases hne : Nonempty (Formula S P)
    · obtain ⟨φ₀⟩ := hne
      by_cases htop : u.valOf (.box φ₀) = ⊤
      · have hax : extTotal φ₀ ∈ Ax := hAx ⟨φ₀, rfl⟩
        obtain ⟨lf, hlf, hmem⟩ := u.exists_mem_succedent_of_derivable (.mem_ax hax)
          (Set.singleton_subset_iff.mpr (u.mem_iff_valOf_eq.mpr htop))
        have hlf' : lf = (.dia φ₀, ⊤) := by
          change lf ∈ ({(.dia φ₀, ⊤)} : Set (LabelledFormula S P)) at hlf
          exact Set.mem_singleton_iff.mp hlf
        subst hlf'
        have hdia_top : u.valOf (.dia φ₀) = ⊤ := u.mem_iff_valOf_eq.mp hmem
        obtain ⟨v, hv, _⟩ := exists_succ_of_dia hcons u (hdia_top ▸ hbot.ne')
        exact ⟨v, hv⟩
      · obtain ⟨v, hv, _⟩ := exists_succ_of_box hcons u htop
        exact ⟨v, hv⟩
    · exact ⟨u, fun ψ ↦ False.elim (hne ⟨ψ⟩)⟩
  · have hle : (⊤ : V) ≤ ⊥ := not_lt.mp hbot
    exact ⟨u, fun _ ↦ ⟨le_top.trans (hle.trans bot_le), le_top.trans (hle.trans bot_le)⟩⟩

/-- If `extReflAxioms ⊆ Ax`, then the canonical model `canonicalModel Ax Th hcons` is reflexive. -/
theorem canonicalModel_isReflexive_of_extReflAxioms {Ax Th : Set (Sequent S P)}
    (hAx : extReflAxioms ⊆ Ax) (hcons : IsConsistentTheory Ax Th) :
    (canonicalModel Ax Th hcons).IsReflexive := by
  refine ⟨fun u ψ ↦ ⟨?_, ?_⟩⟩
  · exact canonicalWorld_le_of_labelAtLeast u
      (hAx ⟨ψ, u.valOf (.box ψ), Or.inl rfl⟩)
  · exact canonicalWorld_le_of_labelAtLeast u
      (hAx ⟨ψ, u.valOf ψ, Or.inr rfl⟩)

/-- If `extTransAxioms ⊆ Ax`, then the canonical model `canonicalModel Ax Th hcons` is transitive.
-/
theorem canonicalModel_isTransitive_of_extTransAxioms {Ax Th : Set (Sequent S P)}
    (hAx : extTransAxioms ⊆ Ax) (hcons : IsConsistentTheory Ax Th) :
    (canonicalModel Ax Th hcons).IsTransitive := by
  refine ⟨fun u v w huv hvw ψ ↦ ⟨?_, ?_⟩⟩
  · have h1 : u.valOf (.box ψ) ≤ u.valOf (.box (.box ψ)) :=
      canonicalWorld_le_of_labelAtLeast u (hAx ⟨ψ, u.valOf (.box ψ), Or.inl rfl⟩)
    exact h1.trans ((huv (.box ψ)).1.trans (hvw ψ).1)
  · have h2 : u.valOf (.dia (.dia ψ)) ≤ u.valOf (.dia ψ) :=
      canonicalWorld_le_of_labelAtLeast u (hAx ⟨ψ, u.valOf (.dia (.dia ψ)), Or.inr rfl⟩)
    exact (hvw ψ).2.trans ((huv (.dia ψ)).2.trans h2)

/-- If `extSymmAxioms ⊆ Ax`, then the canonical model `canonicalModel Ax Th hcons` is symmetric. -/
theorem canonicalModel_isSymmetric_of_extSymmAxioms {Ax Th : Set (Sequent S P)}
    (hAx : extSymmAxioms ⊆ Ax) (hcons : IsConsistentTheory Ax Th) :
    (canonicalModel Ax Th hcons).IsSymmetric := by
  refine ⟨fun u v huv ψ ↦ ⟨?_, ?_⟩⟩
  · have h2 : u.valOf (.dia (.box ψ)) ≤ u.valOf ψ :=
      canonicalWorld_le_of_labelAtLeast u (hAx ⟨ψ, u.valOf (.dia (.box ψ)), Or.inr rfl⟩)
    exact (huv (.box ψ)).2.trans h2
  · have h1 : u.valOf ψ ≤ u.valOf (.box (.dia ψ)) :=
      canonicalWorld_le_of_labelAtLeast u (hAx ⟨ψ, u.valOf ψ, Or.inl rfl⟩)
    exact h1.trans (huv (.dia ψ)).1

/-- If `extEuclidAxioms ⊆ Ax`, then the canonical model `canonicalModel Ax Th hcons` is Euclidean.
-/
theorem canonicalModel_isEuclidean_of_extEuclidAxioms {Ax Th : Set (Sequent S P)}
    (hAx : extEuclidAxioms ⊆ Ax) (hcons : IsConsistentTheory Ax Th) :
    (canonicalModel Ax Th hcons).IsEuclidean := by
  intro u v w huv huw ψ
  refine ⟨?_, ?_⟩
  · have h2 : u.valOf (.dia (.box ψ)) ≤ u.valOf (.box ψ) :=
      canonicalWorld_le_of_labelAtLeast u (hAx ⟨ψ, u.valOf (.dia (.box ψ)), Or.inr rfl⟩)
    exact (huv (.box ψ)).2.trans (h2.trans (huw ψ).1)
  · have h1 : u.valOf (.dia ψ) ≤ u.valOf (.box (.dia ψ)) :=
      canonicalWorld_le_of_labelAtLeast u (hAx ⟨ψ, u.valOf (.dia ψ), Or.inl rfl⟩)
    exact (huw ψ).2.trans (h1.trans (huv (.dia ψ)).1)

/-- For every logic `L : LogicKind`, the canonical model `canonicalModel (extAxioms L) Th hcons`
belongs to the characteristic model class `M.InClass L`. -/
theorem canonicalModel_inClass (L : LogicKind) {Th : Set (Sequent S P)}
    (hcons : IsConsistentTheory (extAxioms L) Th) :
    (canonicalModel (extAxioms L) Th hcons).InClass L := by
  cases L with
  | mvk => trivial
  | mvd => exact canonicalModel_isSerial_of_extTotalAxioms (by simp) hcons
  | mvt => exact canonicalModel_isReflexive_of_extReflAxioms (by simp) hcons
  | mvk4 => exact canonicalModel_isTransitive_of_extTransAxioms (by simp) hcons
  | mvs4 =>
    exact ⟨canonicalModel_isReflexive_of_extReflAxioms Set.subset_union_left hcons,
      canonicalModel_isTransitive_of_extTransAxioms Set.subset_union_right hcons⟩
  | mvb => exact canonicalModel_isSymmetric_of_extSymmAxioms (by simp) hcons
  | mvs5 =>
    exact ⟨canonicalModel_isReflexive_of_extReflAxioms Set.subset_union_left hcons,
      canonicalModel_isEuclidean_of_extEuclidAxioms Set.subset_union_right hcons⟩

/-- Soundness and strong completeness of `LogicDerivable L` with respect to `M.InClass L` over
Kripke models in `Type (max uV uC uP)`. -/
theorem logicDerivable_iff_semanticallyEntailsIn {L : LogicKind}
    {Th : Set (Sequent S P)} {s : Sequent S P} :
    LogicDerivable L Th s ↔ SemanticallyEntailsIn.{max uV uC uP, uV, uC, uP} L Th s := by
  constructor
  · exact LogicDerivable.semanticallyEntailsIn
  · intro hsem
    by_contra hnd
    obtain ⟨hcons, hnot⟩ := canonicalModel_not_modelsSequent_of_not_derivable hnd
    exact hnot (hsem (canonicalModel (extAxioms L) Th hcons)
      (canonicalModel_inClass L hcons) (canonicalModel_modelsTheory hcons))

/-- Soundness and strong completeness of `LogicDerivable L` with respect to `M.InClass L` over
Kripke models in any lifted world universe `Type (max uV uC uP uW)`. -/
theorem logicDerivable_iff_semanticallyEntailsIn_ulift {L : LogicKind}
    {Th : Set (Sequent S P)} {s : Sequent S P} :
    LogicDerivable L Th s ↔ SemanticallyEntailsIn.{max uV uC uP uW, uV, uC, uP} L Th s := by
  constructor
  · exact LogicDerivable.semanticallyEntailsIn
  · intro hsem
    exact logicDerivable_iff_semanticallyEntailsIn.mpr (semanticallyEntailsIn_of_ulift hsem)

end ModalExtensions

section CanonicalModelBenchmarks

/-- Consistency witness from a semantic model: if a Kripke model satisfies `Ax` and `Th`, then
`(Ax, Th)` is consistent. -/
theorem isConsistentTheory_of_exists_model {V : Type uV} [LinearOrder V] [Fintype V]
    [BoundedOrder V] {S : PropSignature.{uC, uV} V} {P : Type uP}
    {Ax Th : Set (Sequent S P)}
    (hex : ∃ M : KripkeModel.{uW} S P, M.ModelsTheory Ax ∧ M.ModelsTheory Th) :
    IsConsistentTheory Ax Th := by
  obtain ⟨M, hAx, hTh⟩ := hex
  intro hd
  obtain ⟨lf, hlf, _⟩ := Derivable.sound M hAx hTh hd M.world_nonempty.some fun _ h ↦ False.elim h
  exact Set.notMem_empty lf hlf

/-- Non-vacuity benchmark: for every `L : LogicKind`, the empty theory over `lukasiewicz3Signature`
and `Bool` is `L`-consistent and its canonical model belongs to `M.InClass L`. -/
theorem canonicalModel_lukasiewicz3_benchmark (L : LogicKind) :
    ∃ hcons : IsConsistentTheory (extAxioms (S := lukasiewicz3Signature) (P := Bool) L) ∅,
      (canonicalModel (extAxioms (S := lukasiewicz3Signature) (P := Bool) L) ∅
        hcons).InClass L := by
  obtain ⟨M, _, _, hL, _⟩ := exists_nontrivial_kripkeModel_inClass L
  have hcons : IsConsistentTheory (extAxioms (S := lukasiewicz3Signature) (P := Bool) L) ∅ :=
    isConsistentTheory_of_exists_model
      ⟨M, modelsTheory_extAxioms_of_inClass hL, fun _ h ↦ False.elim (Set.notMem_empty _ h)⟩
  exact ⟨hcons, canonicalModel_inClass L hcons⟩

end CanonicalModelBenchmarks

end Papers.arxiv_2501_00489
