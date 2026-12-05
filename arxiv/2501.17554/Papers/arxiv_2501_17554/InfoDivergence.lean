module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Information Theory for
   Expectation Measures", arXiv:2501.17554 (v1), https://arxiv.org/abs/2501.17554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17554.PointKL
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# General Information Divergence over Finite Sub-σ-Algebras

Formalizes Definition 2, Gibbs' inequality, partition characterizations, data processing,
restriction additivity, and equality with `discreteInfoDiv` from Section 2 of Peter Harremoës,
*Information Theory for Expectation Measures* (`arXiv:2501.17554v1`).

## Main declarations

* `finSigmaDiv`, `infoDiv`: information divergence on finite sub-`σ`-algebras and its supremum
  over all finite sub-`σ`-algebras `m ≤ mα` (Definition 2).
* `finSigmaDiv_le_of_le`, `finite_measurableSet_sup`: monotonicity under refinement and finiteness
  of joins of finite sub-`σ`-algebras.
* `infoDiv_eq_iSup_partition`: equivalence with the supremum over finite measurable partitions.
* `infoDiv_eq_zero_iff`: Gibbs' inequality `infoDiv μ ν = 0 ↔ μ = ν` for arbitrary measures.
* `infoDiv_map_le`, `infoDiv_eq_add_restrict_compl`, `infoDiv_eq_discreteInfoDiv`: data
  processing, restriction decomposition, and equality with Definition 1 on discrete spaces.
-/

public section

open MeasureTheory InformationTheory Real Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17554

/-! ### 1. Atoms and finiteness of finite sub-σ-algebras -/

section SubSigmaAtoms

variable {α : Type*}

/-- The canonical partition atom of a sub-`σ`-algebra `m` containing `x`. -/
noncomputable def subSigmaAtom (m : MeasurableSpace α) (x : α) : Set α := by
  classical
  exact ⋂ s : {s : Set α // @MeasurableSet α m s}, if x ∈ s.1 then s.1 else Set.univ

theorem mem_subSigmaAtom_self (m : MeasurableSpace α) (x : α) :
    x ∈ subSigmaAtom m x := by
  classical
  simp only [subSigmaAtom, Set.mem_iInter]
  intro s
  split_ifs with hx
  · exact hx
  · exact Set.mem_univ x

theorem mem_subSigmaAtom_iff (m : MeasurableSpace α) (x z : α) :
    z ∈ subSigmaAtom m x ↔ ∀ s : {s : Set α // @MeasurableSet α m s}, x ∈ s.1 → z ∈ s.1 := by
  classical
  simp only [subSigmaAtom, Set.mem_iInter]
  constructor
  · intro h s hxs
    simpa [hxs] using h s
  · intro h s
    split_ifs with hxs
    · exact h s hxs
    · exact Set.mem_univ z

theorem subSigmaAtom_eq_or_disjoint (m : MeasurableSpace α) (x y : α) :
    subSigmaAtom m x = subSigmaAtom m y ∨ Disjoint (subSigmaAtom m x) (subSigmaAtom m y) := by
  by_cases h : ∀ s : {s : Set α // @MeasurableSet α m s}, x ∈ s.1 ↔ y ∈ s.1
  · left
    ext z
    simp only [mem_subSigmaAtom_iff]
    exact forall_congr' fun s ↦ by rw [h s]
  · right
    push Not at h
    obtain ⟨s, hs⟩ := h
    rw [Set.disjoint_left]
    intro z hzx hzy
    rw [mem_subSigmaAtom_iff] at hzx hzy
    rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hzy ⟨s.1ᶜ, @MeasurableSet.compl _ _ m s.2⟩ hy (hzx s hx)
    · exact hzx ⟨s.1ᶜ, @MeasurableSet.compl _ _ m s.2⟩ hx (hzy s hy)

theorem measurableSet_subSigmaAtom (m : MeasurableSpace α)
    [Finite {s : Set α // @MeasurableSet α m s}] (x : α) :
    @MeasurableSet α m (subSigmaAtom m x) := by
  classical
  change @MeasurableSet α m
    (⋂ s : {s : Set α // @MeasurableSet α m s}, if x ∈ s.1 then s.1 else Set.univ)
  refine @MeasurableSet.iInter α {s : Set α // @MeasurableSet α m s} m _ _ fun s ↦ ?_
  split_ifs
  · exact s.2
  · exact @MeasurableSet.univ _ m

theorem finite_range_subSigmaAtom (m : MeasurableSpace α)
    [Finite {s : Set α // @MeasurableSet α m s}] :
    (Set.range (subSigmaAtom m)).Finite := by
  let φ : {s : Set α // @MeasurableSet α m s} → Set α := fun s ↦ s.1
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨subSigmaAtom m x, measurableSet_subSigmaAtom m x⟩, rfl⟩

private lemma measurableSet_generateFrom_finset_mem_iff {ι : Type*}
    (E : ι → Set α) {s : Set α}
    (hs : @MeasurableSet α (MeasurableSpace.generateFrom (Set.range E)) s) :
    ∀ x y : α, (∀ i, x ∈ E i ↔ y ∈ E i) → (x ∈ s ↔ y ∈ s) := by
  intro x y hxy
  induction hs with
  | basic u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact hxy i
  | empty => simp
  | compl u _ ih => simp [ih]
  | iUnion f _ ih => simp [ih]

theorem finite_measurableSet_generateFrom_finset {ι : Type*} [Finite ι]
    (E : ι → Set α) :
    Finite {s : Set α // @MeasurableSet α (MeasurableSpace.generateFrom (Set.range E)) s} := by
  classical
  let m := MeasurableSpace.generateFrom (Set.range E)
  let enc : {s : Set α // @MeasurableSet α m s} → Set (ι → Bool) :=
    fun s ↦ {b : ι → Bool | ∃ x ∈ s.1, b = fun i ↦ decide (x ∈ E i)}
  refine Finite.of_injective enc fun s₁ s₂ heq ↦ Subtype.ext ?_
  ext x
  constructor <;> intro hx
  · have hmem : (fun i ↦ decide (x ∈ E i)) ∈ enc s₂ := by
      rw [← heq]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy₂, hxy⟩ := hmem
    have hiff : ∀ i, x ∈ E i ↔ y ∈ E i := fun i ↦ by
      have := congrFun hxy i
      simpa [decide_eq_decide] using this
    exact (measurableSet_generateFrom_finset_mem_iff E s₂.2 x y hiff).mpr hy₂
  · have hmem : (fun i ↦ decide (x ∈ E i)) ∈ enc s₁ := by
      rw [heq]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy₁, hxy⟩ := hmem
    have hiff : ∀ i, x ∈ E i ↔ y ∈ E i := fun i ↦ by
      have := congrFun hxy i
      simpa [decide_eq_decide] using this
    exact (measurableSet_generateFrom_finset_mem_iff E s₁.2 x y hiff).mpr hy₁

private lemma measurableSet_eq_biUnion_atoms (m : MeasurableSpace α)
    [Finite {s : Set α // @MeasurableSet α m s}] {s : Set α} (hs : @MeasurableSet α m s) :
    s = ⋃ A ∈ (finite_range_subSigmaAtom m).toFinset, ⋃ (_ : A ⊆ s), A := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hxs
    refine ⟨subSigmaAtom m x, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩, ?_,
      mem_subSigmaAtom_self m x⟩
    intro z hz
    exact (mem_subSigmaAtom_iff m x z).mp hz ⟨s, hs⟩ hxs
  · rintro ⟨_, _, hsub, hxz⟩
    exact hsub hxz

theorem finite_measurableSet_sup {m₁ m₂ : MeasurableSpace α}
    [Finite {s : Set α // @MeasurableSet α m₁ s}]
    [Finite {s : Set α // @MeasurableSet α m₂ s}] :
    Finite {s : Set α // @MeasurableSet α (m₁ ⊔ m₂) s} := by
  classical
  let F₁ := (finite_range_subSigmaAtom m₁).toFinset
  let F₂ := (finite_range_subSigmaAtom m₂).toFinset
  let E : F₁ × F₂ → Set α := fun p ↦ p.1.1 ∩ p.2.1
  let G := MeasurableSpace.generateFrom (Set.range E)
  have hcov₂ : (⋃ A₂ ∈ F₂, A₂) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
    exact ⟨subSigmaAtom m₂ x, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩,
      mem_subSigmaAtom_self m₂ x⟩
  have hcov₁ : (⋃ A₁ ∈ F₁, A₁) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
    exact ⟨subSigmaAtom m₁ x, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩,
      mem_subSigmaAtom_self m₁ x⟩
  have hm₁G : m₁ ≤ G := by
    intro s hs
    rw [measurableSet_eq_biUnion_atoms m₁ hs]
    refine @Finset.measurableSet_biUnion _ _ G _ _ fun A₁ hA₁ ↦ ?_
    refine @MeasurableSet.iUnion α (A₁ ⊆ s) G inferInstance (fun _ ↦ A₁) fun _ ↦ ?_
    have hEq : A₁ = ⋃ A₂ ∈ F₂, A₁ ∩ A₂ := by
      rw [← Set.inter_iUnion₂, hcov₂, Set.inter_univ]
    rw [hEq]
    refine @Finset.measurableSet_biUnion _ _ G _ _ fun A₂ hA₂ ↦ ?_
    exact @MeasurableSpace.measurableSet_generateFrom _ _ _ ⟨(⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩), rfl⟩
  have hm₂G : m₂ ≤ G := by
    intro s hs
    rw [measurableSet_eq_biUnion_atoms m₂ hs]
    refine @Finset.measurableSet_biUnion _ _ G _ _ fun A₂ hA₂ ↦ ?_
    refine @MeasurableSet.iUnion α (A₂ ⊆ s) G inferInstance (fun _ ↦ A₂) fun _ ↦ ?_
    have hEq : A₂ = ⋃ A₁ ∈ F₁, A₁ ∩ A₂ := by
      rw [← Set.iUnion₂_inter, hcov₁, Set.univ_inter]
    rw [hEq]
    refine @Finset.measurableSet_biUnion _ _ G _ _ fun A₁ hA₁ ↦ ?_
    exact @MeasurableSpace.measurableSet_generateFrom _ _ _ ⟨(⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩), rfl⟩
  have hsupG : m₁ ⊔ m₂ ≤ G := sup_le hm₁G hm₂G
  have := finite_measurableSet_generateFrom_finset E
  exact Finite.of_injective (fun s : {s : Set α // @MeasurableSet α (m₁ ⊔ m₂) s} ↦
    (⟨s.1, hsupG _ s.2⟩ : {s : Set α // @MeasurableSet α G s}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

end SubSigmaAtoms

/-! ### 2. General information divergence (Definition 2) -/

section GeneralInfoDiv

variable {α : Type*} {mα : MeasurableSpace α}

/-- Information divergence of `μ` relative to `ν` restricted to a finite sub-`σ`-algebra `m`. -/
noncomputable def finSigmaDiv (m : MeasurableSpace α)
    [Finite {s : Set α // @MeasurableSet α m s}] (μ ν : @Measure α mα) : ℝ≥0∞ :=
  ∑ A ∈ (finite_range_subSigmaAtom m).toFinset, pointKL (μ A) (ν A)

theorem finSigmaDiv_def (m : MeasurableSpace α)
    [Finite {s : Set α // @MeasurableSet α m s}] (μ ν : @Measure α mα) :
    finSigmaDiv m μ ν =
      ∑ A ∈ (finite_range_subSigmaAtom m).toFinset, pointKL (μ A) (ν A) := by
  rw [finSigmaDiv]

/-- General information divergence (Definition 2): supremum over all finite sub-`σ`-algebras
`m ≤ mα` of `finSigmaDiv m μ ν`. -/
noncomputable def infoDiv (μ ν : @Measure α mα) : ℝ≥0∞ :=
  ⨆ (m : MeasurableSpace α) (_ : m ≤ mα) (_ : Finite {s : Set α // @MeasurableSet α m s}),
    @finSigmaDiv α mα m ‹_› μ ν

theorem infoDiv_def (μ ν : @Measure α mα) :
    infoDiv μ ν =
      ⨆ (m : MeasurableSpace α) (_ : m ≤ mα) (_ : Finite {s : Set α // @MeasurableSet α m s}),
        @finSigmaDiv α mα m ‹_› μ ν := by
  rw [infoDiv]

theorem finSigmaDiv_le_infoDiv {m : MeasurableSpace α} (hm : m ≤ mα)
    [Finite {s : Set α // @MeasurableSet α m s}] (μ ν : @Measure α mα) :
    finSigmaDiv m μ ν ≤ infoDiv μ ν := by
  rw [infoDiv_def]
  exact le_iSup₂_of_le m hm (le_iSup (fun _ ↦ finSigmaDiv m μ ν) ‹_›)

theorem finSigmaDiv_le_of_le {m₁ m₂ : MeasurableSpace α}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mα)
    [Finite {s : Set α // @MeasurableSet α m₁ s}]
    [Finite {s : Set α // @MeasurableSet α m₂ s}]
    (μ ν : @Measure α mα) :
    @finSigmaDiv α mα m₁ ‹_› μ ν ≤ @finSigmaDiv α mα m₂ ‹_› μ ν := by
  classical
  let F₁ := (finite_range_subSigmaAtom m₁).toFinset
  let F₂ := (finite_range_subSigmaAtom m₂).toFinset
  have hpart : ∀ A ∈ F₁, ∀ B ∈ F₂, B ⊆ A ∨ Disjoint B A := by
    intro A hA B hB
    rw [Set.Finite.mem_toFinset] at hA hB
    obtain ⟨x, rfl⟩ := hA
    obtain ⟨y, rfl⟩ := hB
    by_cases hxy : y ∈ subSigmaAtom m₁ x
    · left
      intro z hz
      rw [mem_subSigmaAtom_iff] at hxy hz ⊢
      intro s hxs
      exact hz ⟨s.1, hm₁₂ _ s.2⟩ (hxy s hxs)
    · right
      rw [Set.disjoint_left]
      intro z hzy hzx
      rw [mem_subSigmaAtom_iff] at hxy hzy hzx
      refine hxy fun s hxs ↦ by
        by_contra hys
        exact hzy ⟨s.1ᶜ, hm₁₂ _ (@MeasurableSet.compl _ _ m₁ s.2)⟩ hys (hzx s hxs)
  have hcover : (⋃ B ∈ F₂, B) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
    exact ⟨subSigmaAtom m₂ x, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩,
      mem_subSigmaAtom_self m₂ x⟩
  have hF₂_disj : (F₂ : Set (Set α)).PairwiseDisjoint id := by
    intro A hA B hB hne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hA hB
    obtain ⟨x, rfl⟩ := hA
    obtain ⟨y, rfl⟩ := hB
    exact (subSigmaAtom_eq_or_disjoint m₂ x y).resolve_left hne
  have hF₂_meas : ∀ B ∈ F₂, @MeasurableSet α mα B := fun B hB ↦ by
    rw [Set.Finite.mem_toFinset] at hB
    obtain ⟨y, rfl⟩ := hB
    exact hm₂ _ (measurableSet_subSigmaAtom m₂ y)
  have hA_eq : ∀ A ∈ F₁, A = ⋃ B ∈ F₂.filter (· ⊆ A), B := fun A hA ↦ by
    ext z
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro hz
      have hz_cov : z ∈ ⋃ B ∈ F₂, B := hcover ▸ Set.mem_univ z
      simp only [Set.mem_iUnion, exists_prop] at hz_cov
      obtain ⟨B, hB, hzB⟩ := hz_cov
      rcases hpart A hA B hB with hsub | hdisj
      · exact ⟨B, ⟨hB, hsub⟩, hzB⟩
      · exact False.elim (Set.disjoint_left.mp hdisj hzB hz)
    · rintro ⟨B, ⟨_, hsub⟩, hzB⟩
      exact hsub hzB
  have hmeas_union : ∀ (ρ : @Measure α mα), ∀ A ∈ F₁,
      ρ A = ∑ B ∈ F₂.filter (· ⊆ A), ρ B := fun ρ A hA ↦ by
    conv_lhs => rw [hA_eq A hA]
    exact measure_biUnion_finset (hF₂_disj.subset (Finset.filter_subset _ _))
      (fun B hB ↦ hF₂_meas B (Finset.mem_filter.mp hB).1)
  calc @finSigmaDiv α mα m₁ ‹_› μ ν
      = ∑ A ∈ F₁, pointKL (μ A) (ν A) := rfl
    _ = ∑ A ∈ F₁, pointKL (∑ B ∈ F₂.filter (· ⊆ A), μ B) (∑ B ∈ F₂.filter (· ⊆ A), ν B) :=
        Finset.sum_congr rfl fun A hA ↦ by rw [hmeas_union μ A hA, hmeas_union ν A hA]
    _ ≤ ∑ A ∈ F₁, ∑ B ∈ F₂.filter (· ⊆ A), pointKL (μ B) (ν B) :=
        Finset.sum_le_sum fun A _ ↦ pointKL_sum_le _ _ _
    _ ≤ ∑ B ∈ F₂, pointKL (μ B) (ν B) := by
        rw [← Finset.sum_biUnion]
        · exact Finset.sum_le_sum_of_subset fun B hB ↦ by
            simp only [Finset.mem_biUnion, Finset.mem_filter] at hB
            obtain ⟨A, _, hB', _⟩ := hB
            exact hB'
        · intro A₁ hA₁ A₂ hA₂ hne
          refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
          simp only [Finset.mem_filter] at hB₁ hB₂
          have hA₁' := (Set.Finite.mem_toFinset _).mp hA₁
          have hA₂' := (Set.Finite.mem_toFinset _).mp hA₂
          have hB₁' := (Set.Finite.mem_toFinset _).mp hB₁.1
          obtain ⟨x₁, rfl⟩ := hA₁'
          obtain ⟨x₂, rfl⟩ := hA₂'
          obtain ⟨y, rfl⟩ := hB₁'
          have hdisj := (subSigmaAtom_eq_or_disjoint m₁ x₁ x₂).resolve_left hne
          exact Set.disjoint_left.mp hdisj (hB₁.2 (mem_subSigmaAtom_self m₂ y))
            (hB₂.2 (mem_subSigmaAtom_self m₂ y))

theorem finSigmaDiv_generateFrom_partition {ι : Type*} [Fintype ι] {E : ι → Set α}
    (hE_disj : Pairwise (Disjoint on E))
    (hE_cov : ⋃ i, E i = Set.univ) (μ ν : @Measure α mα) :
    @finSigmaDiv α mα (MeasurableSpace.generateFrom (Set.range E))
      (finite_measurableSet_generateFrom_finset E) μ ν =
      ∑ i : ι, pointKL (μ (E i)) (ν (E i)) := by
  classical
  let m := MeasurableSpace.generateFrom (Set.range E)
  let _ : Finite {s : Set α // @MeasurableSet α m s} :=
    finite_measurableSet_generateFrom_finset E
  have hatom : ∀ i x, x ∈ E i → subSigmaAtom m x = E i := fun i x hxi ↦ by
    ext z
    rw [mem_subSigmaAtom_iff]
    constructor
    · intro hz
      exact hz ⟨E i, @MeasurableSpace.measurableSet_generateFrom _ _ _ ⟨i, rfl⟩⟩ hxi
    · intro hzi s hxs
      have hiff : ∀ j, x ∈ E j ↔ z ∈ E j := fun j ↦ by
        constructor <;> intro h
        · obtain rfl : j = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hE_disj hne) h hxi
          exact hzi
        · obtain rfl : j = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hE_disj hne) h hzi
          exact hxi
      exact (measurableSet_generateFrom_finset_mem_iff E s.2 x z hiff).mp hxs
  have hrange : (finite_range_subSigmaAtom m).toFinset =
      (Finset.univ.filter fun i : ι ↦ (E i).Nonempty).image E := by
    ext A
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Set.Finite.mem_toFinset, Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x ∈ ⋃ i, E i := hE_cov ▸ Set.mem_univ x
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, ⟨x, hxi⟩, (hatom i x hxi).symm⟩
    · rintro ⟨i, ⟨x, hxi⟩, rfl⟩
      exact ⟨x, hatom i x hxi⟩
  rw [@finSigmaDiv_def _ mα m _ μ ν, hrange, Finset.sum_image]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ (E i).Nonempty)
      (fun i ↦ pointKL (μ (E i)) (ν (E i)))]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬(E i).Nonempty),
        pointKL (μ (E i)) (ν (E i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_filter] at hi
        simp [Set.not_nonempty_iff_eq_empty.mp hi.2]
    rw [hzero, add_zero]
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    by_contra hne
    obtain ⟨x, hxi⟩ := hi.2
    have hxj : x ∈ E j := hij ▸ hxi
    exact Set.disjoint_left.mp (hE_disj hne) hxi hxj

theorem sum_partition_le_infoDiv {ι : Type*} [Fintype ι] {E : ι → Set α}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_disj : Pairwise (Disjoint on E))
    (hE_cov : ⋃ i, E i = Set.univ) (μ ν : @Measure α mα) :
    ∑ i : ι, pointKL (μ (E i)) (ν (E i)) ≤ infoDiv μ ν := by
  let m := MeasurableSpace.generateFrom (Set.range E)
  have hm : m ≤ mα := MeasurableSpace.generateFrom_le fun s ⟨i, hi⟩ ↦ hi ▸ hE_meas i
  let _ : Finite {s : Set α // @MeasurableSet α m s} :=
    finite_measurableSet_generateFrom_finset E
  rw [← finSigmaDiv_generateFrom_partition hE_disj hE_cov]
  exact finSigmaDiv_le_infoDiv hm μ ν

theorem sum_pointKL_le_infoDiv {ι : Type*} (s : Finset ι) {E : ι → Set α}
    (hE_meas : ∀ i ∈ s, MeasurableSet (E i)) (hE_disj : (s : Set ι).PairwiseDisjoint E)
    (μ ν : @Measure α mα) :
    ∑ i ∈ s, pointKL (μ (E i)) (ν (E i)) ≤ infoDiv μ ν := by
  classical
  let E' : Option s → Set α
    | some i => E i.1
    | none => (⋃ i ∈ s, E i)ᶜ
  have hE'_meas : ∀ o : Option s, MeasurableSet (E' o)
    | some i => hE_meas i.1 i.2
    | none => (s.measurableSet_biUnion hE_meas).compl
  have hE'_disj : Pairwise (Disjoint on E') := by
    rintro (none | ⟨i⟩) (none | ⟨j⟩) hij
    · exact absurd rfl hij
    · exact disjoint_compl_left.mono_right (Set.subset_biUnion_of_mem (u := E) j.2)
    · exact disjoint_compl_right.mono_left (Set.subset_biUnion_of_mem (u := E) i.2)
    · exact hE_disj i.2 j.2 (fun heq ↦ hij (congrArg some (Subtype.ext heq)))
  have hE'_cov : ⋃ o : Option s, E' o = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ i ∈ s, E i
    · obtain ⟨i, hi, hxi⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hx
      exact ⟨some ⟨i, hi⟩, hxi⟩
    · exact ⟨none, hx⟩
  have hsum := sum_partition_le_infoDiv hE'_meas hE'_disj hE'_cov μ ν
  have hsum_eq : ∑ o : Option s, pointKL (μ (E' o)) (ν (E' o)) =
      pointKL (μ (E' none)) (ν (E' none)) + ∑ i ∈ s, pointKL (μ (E i)) (ν (E i)) := by
    rw [Fintype.sum_option]
    congr 1
    exact Finset.sum_coe_sort s fun i ↦ pointKL (μ (E i)) (ν (E i))
  rw [hsum_eq] at hsum
  exact le_add_self.trans hsum

theorem infoDiv_eq_iSup_partition (μ ν : @Measure α mα) :
    infoDiv μ ν =
      ⨆ (n : ℕ) (E : Fin n → Set α) (_ : ∀ i, MeasurableSet (E i))
        (_ : Pairwise (Disjoint on E)) (_ : ⋃ i, E i = Set.univ),
        ∑ i : Fin n, pointKL (μ (E i)) (ν (E i)) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [infoDiv_def]
    refine iSup₂_le fun m hm ↦ iSup_le fun _ ↦ ?_
    let F := (finite_range_subSigmaAtom m).toFinset
    let e : F ≃ Fin F.card := F.equivFin
    let E : Fin F.card → Set α := fun i ↦ (e.symm i).1
    have hE_meas : ∀ i, @MeasurableSet α mα (E i) := fun i ↦ by
      have hmem := (Set.Finite.mem_toFinset _).mp (e.symm i).2
      obtain ⟨x, hx⟩ := hmem
      dsimp [E]
      rw [← hx]
      exact hm _ (measurableSet_subSigmaAtom m x)
    have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦ by
      have hne : (e.symm i).1 ≠ (e.symm j).1 :=
        fun h ↦ hij (e.symm.injective (Subtype.ext h))
      have hi := (Set.Finite.mem_toFinset _).mp (e.symm i).2
      have hj := (Set.Finite.mem_toFinset _).mp (e.symm j).2
      obtain ⟨x, hx⟩ := hi
      obtain ⟨y, hy⟩ := hj
      dsimp [Function.onFun, E]
      rw [← hx, ← hy]
      exact (subSigmaAtom_eq_or_disjoint m x y).resolve_left (by rwa [hx, hy])
    have hE_cov : ⋃ i, E i = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E]
      let A : F := ⟨subSigmaAtom m x, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩⟩
      refine ⟨e A, ?_⟩
      simpa [A] using mem_subSigmaAtom_self m x
    have hsum : finSigmaDiv m μ ν = ∑ i : Fin F.card, pointKL (μ (E i)) (ν (E i)) := by
      rw [finSigmaDiv_def]
      calc ∑ A ∈ F, pointKL (μ A) (ν A)
          = ∑ A : F, pointKL (μ A.1) (ν A.1) := (Finset.sum_coe_sort F _).symm
        _ = ∑ i : Fin F.card, pointKL (μ (E i)) (ν (E i)) :=
            (Equiv.sum_comp e.symm (fun A : F ↦ pointKL (μ A.1) (ν A.1))).symm
    rw [hsum]
    exact le_iSup_of_le F.card <| le_iSup_of_le E <| le_iSup_of_le hE_meas <|
      le_iSup_of_le hE_disj <| le_iSup_of_le hE_cov le_rfl
  · exact iSup₂_le fun n E ↦ iSup₂_le fun hmeas hdisj ↦ iSup_le fun hcov ↦
      sum_partition_le_infoDiv hmeas hdisj hcov μ ν

@[simp]
theorem infoDiv_self (μ : @Measure α mα) : infoDiv μ μ = 0 := by
  rw [infoDiv_eq_iSup_partition]
  simp

/-- Gibbs' inequality for general measures (Section 2 prose): `infoDiv μ ν = 0 ↔ μ = ν`. -/
theorem infoDiv_eq_zero_iff {μ ν : @Measure α mα} : infoDiv μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ infoDiv_self ν⟩
  ext s hs
  have hle : pointKL (μ s) (ν s) ≤ infoDiv μ ν := by
    have h1 := sum_pointKL_le_infoDiv {true} (E := fun _ ↦ s)
      (fun _ _ ↦ hs) (by simp) μ ν
    simpa using h1
  rw [h, le_zero_iff, pointKL_eq_zero_iff] at hle
  exact hle

theorem infoDiv_absolutelyContinuous_of_ne_top {μ ν : @Measure α mα}
    (h : infoDiv μ ν ≠ ⊤) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hν ↦ ?_
  by_contra hμ
  have hle : pointKL (μ s) (ν s) ≤ infoDiv μ ν := by
    have h1 := sum_pointKL_le_infoDiv {true} (E := fun _ ↦ s)
      (fun _ _ ↦ hs) (by simp) μ ν
    simpa using h1
  rw [hν, pointKL_zero_right hμ] at hle
  exact h (top_le_iff.mp hle)

/-! ### 3. Data processing, restriction additivity, and discrete equality -/

theorem infoDiv_map_le {β : Type*} [MeasurableSpace β] (μ ν : @Measure α mα)
    {g : α → β} (hg : Measurable g) :
    infoDiv (μ.map g) (ν.map g) ≤ infoDiv μ ν := by
  rw [infoDiv_eq_iSup_partition]
  refine iSup₂_le fun n E ↦ iSup₂_le fun hmeas hdisj ↦ iSup_le fun hcov ↦ ?_
  have hpre_meas : ∀ i, MeasurableSet (g ⁻¹' E i) := fun i ↦ hg (hmeas i)
  have hpre_disj : Pairwise (Disjoint on fun i ↦ g ⁻¹' E i) :=
    fun i j hij ↦ (hdisj hij).preimage g
  have hpre_cov : ⋃ i, g ⁻¹' E i = Set.univ := by
    rw [← Set.preimage_iUnion, hcov, Set.preimage_univ]
  calc ∑ i : Fin n, pointKL ((μ.map g) (E i)) ((ν.map g) (E i))
      = ∑ i : Fin n, pointKL (μ (g ⁻¹' E i)) (ν (g ⁻¹' E i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Measure.map_apply hg (hmeas i), Measure.map_apply hg (hmeas i)]
    _ ≤ infoDiv μ ν := sum_partition_le_infoDiv hpre_meas hpre_disj hpre_cov μ ν

theorem infoDiv_restrict_le (μ ν : @Measure α mα) {s : Set α} (hs : MeasurableSet s) :
    infoDiv (μ.restrict s) (ν.restrict s) ≤ infoDiv μ ν := by
  rw [infoDiv_eq_iSup_partition (μ.restrict s) (ν.restrict s)]
  refine iSup₂_le fun n E ↦ iSup₂_le fun hmeas hdisj ↦ iSup_le fun _ ↦ ?_
  calc ∑ i : Fin n, pointKL ((μ.restrict s) (E i)) ((ν.restrict s) (E i))
      = ∑ i : Fin n, pointKL (μ (E i ∩ s)) (ν (E i ∩ s)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Measure.restrict_apply (hmeas i), Measure.restrict_apply (hmeas i)]
    _ ≤ infoDiv μ ν :=
        sum_pointKL_le_infoDiv Finset.univ (fun i _ ↦ (hmeas i).inter hs)
          (fun i _ j _ hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left) μ ν

private lemma iSup_prop_add_le {P : Prop} {f : P → ℝ≥0∞} {b c : ℝ≥0∞}
    (hb : b ≤ c) (hfb : ∀ h : P, f h + b ≤ c) : (⨆ h : P, f h) + b ≤ c := by
  by_cases h : P
  · simp [h, hfb h]
  · simp [h, hb]

private lemma add_iSup_prop_le {P : Prop} {a : ℝ≥0∞} {f : P → ℝ≥0∞} {c : ℝ≥0∞}
    (ha : a ≤ c) (hfa : ∀ h : P, a + f h ≤ c) : a + (⨆ h : P, f h) ≤ c := by
  by_cases h : P
  · simp [h, hfa h]
  · simp [h, ha]

theorem infoDiv_eq_add_restrict_compl (μ ν : @Measure α mα) {s : Set α}
    (hs : MeasurableSet s) :
    infoDiv μ ν = infoDiv (μ.restrict s) (ν.restrict s) +
      infoDiv (μ.restrict sᶜ) (ν.restrict sᶜ) := by
  refine le_antisymm ?_ ?_
  · rw [infoDiv_eq_iSup_partition]
    refine iSup₂_le fun n E ↦ iSup₂_le fun hmeas hdisj ↦ iSup_le fun _ ↦ ?_
    have hsplit (ρ : @Measure α mα) (i : Fin n) :
        ρ (E i) = ρ.restrict s (E i) + ρ.restrict sᶜ (E i) := by
      rw [Measure.restrict_apply (hmeas i), Measure.restrict_apply (hmeas i),
        ← Set.sdiff_eq, measure_inter_add_sdiff (E i) hs]
    calc ∑ i : Fin n, pointKL (μ (E i)) (ν (E i))
        ≤ ∑ i : Fin n, (pointKL (μ.restrict s (E i)) (ν.restrict s (E i)) +
            pointKL (μ.restrict sᶜ (E i)) (ν.restrict sᶜ (E i))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hsplit μ i, hsplit ν i]
          exact pointKL_add_le _ _ _ _
      _ = ∑ i : Fin n, pointKL (μ.restrict s (E i)) (ν.restrict s (E i)) +
            ∑ i : Fin n, pointKL (μ.restrict sᶜ (E i)) (ν.restrict sᶜ (E i)) :=
          Finset.sum_add_distrib
      _ ≤ infoDiv (μ.restrict s) (ν.restrict s) +
            infoDiv (μ.restrict sᶜ) (ν.restrict sᶜ) := by
          refine add_le_add ?_ ?_
          · exact sum_pointKL_le_infoDiv Finset.univ (fun i _ ↦ hmeas i)
              (fun i _ j _ hij ↦ hdisj hij) _ _
          · exact sum_pointKL_le_infoDiv Finset.univ (fun i _ ↦ hmeas i)
              (fun i _ j _ hij ↦ hdisj hij) _ _
  · have hsc : infoDiv (μ.restrict sᶜ) (ν.restrict sᶜ) ≤ infoDiv μ ν :=
      infoDiv_restrict_le μ ν hs.compl
    rw [infoDiv_eq_iSup_partition (μ.restrict s) (ν.restrict s)]
    rw [ENNReal.iSup_add]; refine iSup_le fun n₁ ↦ ?_
    rw [ENNReal.iSup_add]; refine iSup_le fun E₁ ↦ ?_
    refine iSup_prop_add_le hsc fun h₁m ↦ iSup_prop_add_le hsc fun h₁d ↦
      iSup_prop_add_le hsc fun h₁c ↦ ?_
    have hs₁ : ∑ i : Fin n₁, pointKL (μ.restrict s (E₁ i)) (ν.restrict s (E₁ i)) ≤ infoDiv μ ν :=
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [Measure.restrict_apply (h₁m i), Measure.restrict_apply (h₁m i)]).trans_le
        (sum_pointKL_le_infoDiv Finset.univ (fun i _ ↦ (h₁m i).inter hs)
          (fun i _ j _ hij ↦ (h₁d hij).mono Set.inter_subset_left Set.inter_subset_left) μ ν)
    rw [infoDiv_eq_iSup_partition (μ.restrict sᶜ) (ν.restrict sᶜ)]
    rw [ENNReal.add_iSup]; refine iSup_le fun n₂ ↦ ?_
    rw [ENNReal.add_iSup]; refine iSup_le fun E₂ ↦ ?_
    refine add_iSup_prop_le hs₁ fun h₂m ↦ add_iSup_prop_le hs₁ fun h₂d ↦
      add_iSup_prop_le hs₁ fun h₂c ↦ ?_
    let E : Fin n₁ ⊕ Fin n₂ → Set α
      | Sum.inl i => E₁ i ∩ s
      | Sum.inr j => E₂ j ∩ sᶜ
    have hE_meas : ∀ k, MeasurableSet (E k)
      | Sum.inl i => (h₁m i).inter hs
      | Sum.inr j => (h₂m j).inter hs.compl
    have hE_disj : Pairwise (Disjoint on E) := by
      rintro (i₁ | j₁) (i₂ | j₂) hne
      · exact (h₁d (fun h ↦ hne (congrArg Sum.inl h))).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
      · exact disjoint_compl_left.mono Set.inter_subset_right Set.inter_subset_right
      · exact (h₂d (fun h ↦ hne (congrArg Sum.inr h))).mono
          Set.inter_subset_left Set.inter_subset_left
    have hE_cov : ⋃ k, E k = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hxs : x ∈ s
      · have hx₁ : x ∈ ⋃ i, E₁ i := h₁c ▸ Set.mem_univ x
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx₁
        exact ⟨Sum.inl i, hxi, hxs⟩
      · have hx₂ : x ∈ ⋃ j, E₂ j := h₂c ▸ Set.mem_univ x
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx₂
        exact ⟨Sum.inr j, hxj, hxs⟩
    have hle := sum_partition_le_infoDiv hE_meas hE_disj hE_cov μ ν
    rw [Fintype.sum_sum_type] at hle
    refine le_trans ?_ hle
    refine le_of_eq (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Measure.restrict_apply (h₁m i), Measure.restrict_apply (h₁m i)]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Measure.restrict_apply (h₂m j), Measure.restrict_apply (h₂m j)]

theorem infoDiv_eq_discreteInfoDiv [Countable α] [DiscreteMeasurableSpace α]
    (μ ν : @Measure α mα) : infoDiv μ ν = discreteInfoDiv μ ν := by
  classical
  refine le_antisymm ?_ ?_
  · rw [infoDiv_eq_iSup_partition, discreteInfoDiv_def]
    refine iSup₂_le fun n E ↦ iSup₂_le fun hmeas hdisj ↦ iSup_le fun _ ↦ ?_
    have hμ_eq : ∀ i, μ (E i) = ∑' a : α, if a ∈ E i then μ {a} else 0 := fun i ↦ by
      have hbi : E i = ⋃ a ∈ E i, ({a} : Set α) := by simp
      conv_lhs => rw [hbi]
      rw [measure_biUnion (Set.to_countable _)
        (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ .of_discrete),
        _root_.tsum_subtype (E i) (fun a ↦ μ {a})]
      exact tsum_congr fun a ↦ by by_cases ha : a ∈ E i <;> simp [ha]
    have hν_eq : ∀ i, ν (E i) = ∑' a : α, if a ∈ E i then ν {a} else 0 := fun i ↦ by
      have hbi : E i = ⋃ a ∈ E i, ({a} : Set α) := by simp
      conv_lhs => rw [hbi]
      rw [measure_biUnion (Set.to_countable _)
        (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ .of_discrete),
        _root_.tsum_subtype (E i) (fun a ↦ ν {a})]
      exact tsum_congr fun a ↦ by by_cases ha : a ∈ E i <;> simp [ha]
    calc ∑ i : Fin n, pointKL (μ (E i)) (ν (E i))
        ≤ ∑ i : Fin n, ∑' a : α,
            pointKL (if a ∈ E i then μ {a} else 0) (if a ∈ E i then ν {a} else 0) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hμ_eq i, hν_eq i]
          exact pointKL_tsum_le _ _
      _ = ∑' a : α, ∑ i : Fin n,
            (if a ∈ E i then pointKL (μ {a}) (ν {a}) else 0) := by
          rw [← Summable.tsum_finsetSum fun i _ ↦ CompleteLattice.summable]
          exact tsum_congr fun a ↦ Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      _ ≤ ∑' a : α, pointKL (μ {a}) (ν {a}) := by
          refine tsum_le_tsum fun a ↦ ?_
          by_cases ha : ∃ i, a ∈ E i
          · obtain ⟨i₀, hi₀⟩ := ha
            have huniq : ∀ i, a ∈ E i ↔ i = i₀ := fun i ↦ ⟨fun hi ↦ by
              by_contra hne
              exact Set.disjoint_left.mp (hdisj hne) hi hi₀, fun h ↦ h ▸ hi₀⟩
            simp [huniq]
          · push Not at ha
            simp [ha]
  · rw [discreteInfoDiv_def, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hdisj : (s : Set α).PairwiseDisjoint (fun a : α ↦ ({a} : Set α)) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    exact sum_pointKL_le_infoDiv s (fun _ _ ↦ .of_discrete) hdisj μ ν

end GeneralInfoDiv

end Papers.arxiv_2501_17554
