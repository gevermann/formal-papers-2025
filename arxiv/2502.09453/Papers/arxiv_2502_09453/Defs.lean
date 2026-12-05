module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Definitions for RTD-Conjecture and Concept Classes Induced by Graphs

Core definitions for `arXiv:2502.09453` (*RTD-Conjecture and Concept Classes Induced by Graphs*
by Hans U. Simon): graph neighborhoods (`def:neighborhood`), the SM-GK teaching model
(`def:gk-model`), the recursive teaching model (`def:rt-model`), the preference-based teaching
model (`def:pbt-model`), subset and superset preferences, the star concept class
$\mathcal{C}_{\mathrm{star}}(G)$, the connected-set concept class $\mathcal{C}_{\mathrm{con}}(G)$,
the maximum-leaf spanning-tree parameter $\ell(G)$, and (maximal) opponents of connected sets.

All declarations live in `namespace Papers.arxiv_2502_09453` and build directly on Mathlib's
`SimpleGraph`, `SimpleGraph.IsTree`, `Finset.Shatters`, and `Finset.vcDim`.
-/

public section

namespace Papers.arxiv_2502_09453

section GraphNeighborhoods

variable {V : Type*} [Fintype V]

/-- The open neighborhood $N_G^o(x)$ of a vertex `x` in a finite simple graph `G`
(`def:neighborhood`, `main.tex:170`). -/
noncomputable def openNeighborhood (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact G.neighborFinset x

/-- The closed neighborhood $N_G(x) = N_G^o(x) \cup \{x\}$ of a vertex `x` in `G`
(`def:neighborhood`, `main.tex:173`). -/
noncomputable def closedNeighborhood (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact insert x (openNeighborhood G x)

/-- The closed neighborhood $N_G(X) = \bigcup_{x \in X} N_G(x)$ of a vertex set `X` in `G`
(`def:neighborhood`, `main.tex:175`). -/
noncomputable def setClosedNeighborhood (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical
  exact X.biUnion (closedNeighborhood G)

/-- The open neighborhood $N_G^o(X) = N_G(X) \setminus X$ of a vertex set `X` in `G`
(`def:neighborhood`, `main.tex:176`). -/
noncomputable def setOpenNeighborhood (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical
  exact setClosedNeighborhood G X \ X

@[simp]
theorem mem_openNeighborhood {G : SimpleGraph V} {x y : V} :
    y ∈ openNeighborhood G x ↔ G.Adj x y := by
  classical
  simp [openNeighborhood]

@[simp]
theorem mem_closedNeighborhood {G : SimpleGraph V} {x y : V} :
    y ∈ closedNeighborhood G x ↔ y = x ∨ G.Adj x y := by
  classical
  simp [closedNeighborhood]

theorem self_mem_closedNeighborhood (G : SimpleGraph V) (x : V) :
    x ∈ closedNeighborhood G x := by
  simp

theorem notMem_openNeighborhood_self (G : SimpleGraph V) (x : V) :
    x ∉ openNeighborhood G x := by
  simp

theorem card_openNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (openNeighborhood G x).card = G.degree x := by
  classical
  have h : openNeighborhood G x = G.neighborFinset x := by
    ext y
    simp
  rw [h, SimpleGraph.card_neighborFinset_eq_degree]

theorem card_closedNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (closedNeighborhood G x).card = G.degree x + 1 := by
  classical
  rw [closedNeighborhood, Finset.card_insert_of_notMem (notMem_openNeighborhood_self G x),
    card_openNeighborhood]

theorem mem_setClosedNeighborhood {G : SimpleGraph V} {X : Finset V} {y : V} :
    y ∈ setClosedNeighborhood G X ↔ y ∈ X ∨ ∃ x ∈ X, G.Adj x y := by
  classical
  simp only [setClosedNeighborhood, Finset.mem_biUnion, mem_closedNeighborhood]
  constructor
  · rintro ⟨x, hx, rfl | hadj⟩
    · exact Or.inl hx
    · exact Or.inr ⟨x, hx, hadj⟩
  · rintro (hy | ⟨x, hx, hadj⟩)
    · exact ⟨y, hy, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr hadj⟩

theorem mem_setOpenNeighborhood {G : SimpleGraph V} {X : Finset V} {y : V} :
    y ∈ setOpenNeighborhood G X ↔ y ∉ X ∧ ∃ x ∈ X, G.Adj x y := by
  classical
  simp only [setOpenNeighborhood, Finset.mem_sdiff, mem_setClosedNeighborhood]
  tauto

theorem subset_setClosedNeighborhood (G : SimpleGraph V) (X : Finset V) :
    X ⊆ setClosedNeighborhood G X :=
  fun _ hx ↦ mem_setClosedNeighborhood.2 (Or.inl hx)

theorem setClosedNeighborhood_eq_union [DecidableEq V] (G : SimpleGraph V) (X : Finset V) :
    setClosedNeighborhood G X = X ∪ setOpenNeighborhood G X := by
  ext y
  simp only [Finset.mem_union, mem_setClosedNeighborhood, mem_setOpenNeighborhood]
  tauto

theorem disjoint_setOpenNeighborhood (G : SimpleGraph V) (X : Finset V) :
    Disjoint X (setOpenNeighborhood G X) :=
  Finset.disjoint_left.2 fun _ hx hy ↦ (mem_setOpenNeighborhood.1 hy).1 hx

@[simp]
theorem setOpenNeighborhood_empty (G : SimpleGraph V) :
    setOpenNeighborhood G ∅ = ∅ := by
  ext y
  simp [mem_setOpenNeighborhood]

@[simp]
theorem setOpenNeighborhood_singleton (G : SimpleGraph V) (x : V) :
    setOpenNeighborhood G {x} = openNeighborhood G x := by
  ext y
  simp only [mem_setOpenNeighborhood, Finset.mem_singleton, exists_eq_left, mem_openNeighborhood]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

/-- Remark (`main.tex:179-190`): for all (not necessarily distinct) vertices `x, y`,
$N_G^o(x) \neq N_G(y)$. -/
theorem openNeighborhood_ne_closedNeighborhood (G : SimpleGraph V) (x y : V) :
    openNeighborhood G x ≠ closedNeighborhood G y := by
  intro h
  have hy : y ∈ openNeighborhood G x := h.symm ▸ self_mem_closedNeighborhood G y
  have hxy : G.Adj x y := mem_openNeighborhood.1 hy
  have hx : x ∈ closedNeighborhood G y := mem_closedNeighborhood.2 (Or.inr hxy.symm)
  exact notMem_openNeighborhood_self G x (h ▸ hx)

end GraphNeighborhoods

section TeachingModels

variable {X : Type*}

/-- A subset `D ⊆ X` is an SM-GK teaching set for concept `c` within concept class `C` if for
every `c' ∈ C` with `c' ≠ c`, there is `x ∈ D` where `c` and `c'` disagree
(`def:gk-model`, `main.tex:278-281`). -/
@[expose]
def IsTeachingSet (C : Finset (Finset X)) (c D : Finset X) : Prop :=
  ∀ c' ∈ C, c' ≠ c → ∃ x ∈ D, (x ∈ c) ≠ (x ∈ c')

theorem exists_isTeachingSet (C : Finset (Finset X)) (c : Finset X) :
    ∃ D : Finset X, IsTeachingSet C c D := by
  classical
  refine ⟨c ∪ C.biUnion id, fun c' hc' hne ↦ ?_⟩
  by_contra h
  push Not at h
  apply hne
  ext x
  constructor
  · intro hx
    have hmem : x ∈ c ∪ C.biUnion id :=
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c', hc', hx⟩)
    exact (h x hmem).mpr hx
  · intro hx
    have hmem : x ∈ c ∪ C.biUnion id := Finset.mem_union_left _ hx
    exact (h x hmem).mp hx

theorem isTeachingSet_univ [Fintype X] (C : Finset (Finset X)) (c : Finset X) :
    IsTeachingSet C c Finset.univ := by
  intro c' _ hne
  by_contra h
  push Not at h
  apply hne
  ext x
  exact (h x (Finset.mem_univ x)).symm.to_iff

theorem isTeachingSet_mono_set {C : Finset (Finset X)} {c D₁ D₂ : Finset X}
    (hD : D₁ ⊆ D₂) (h : IsTeachingSet C c D₁) : IsTeachingSet C c D₂ :=
  fun c' hc' hne ↦ let ⟨x, hx, hdiff⟩ := h c' hc' hne; ⟨x, hD hx, hdiff⟩

theorem isTeachingSet_anti_class {C₁ C₂ : Finset (Finset X)} {c D : Finset X}
    (hC : C₁ ⊆ C₂) (h : IsTeachingSet C₂ c D) : IsTeachingSet C₁ c D :=
  fun c' hc' hne ↦ h c' (hC hc') hne

/-- The teaching dimension $\mathrm{TD}(C, \mathcal{C})$ of a concept `c` in class `C`: the
minimum size of a teaching set for `c` in `C` (`def:gk-model`, `main.tex:281-282`). -/
noncomputable def tdConcept (C : Finset (Finset X)) (c : Finset X) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset X, IsTeachingSet C c D ∧ D.card = k}

theorem tdConcept_le_card {C : Finset (Finset X)} {c D : Finset X}
    (hD : IsTeachingSet C c D) : tdConcept C c ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

theorem exists_isTeachingSet_card_eq_tdConcept (C : Finset (Finset X)) (c : Finset X) :
    ∃ D : Finset X, IsTeachingSet C c D ∧ D.card = tdConcept C c := by
  have hne : {k : ℕ | ∃ D : Finset X, IsTeachingSet C c D ∧ D.card = k}.Nonempty :=
    let ⟨D, hD⟩ := exists_isTeachingSet C c; ⟨D.card, D, hD, rfl⟩
  exact Nat.sInf_mem hne

theorem le_tdConcept_iff {C : Finset (Finset X)} {c : Finset X} {k : ℕ} :
    k ≤ tdConcept C c ↔ ∀ D : Finset X, IsTeachingSet C c D → k ≤ D.card := by
  constructor
  · intro hk D hD
    exact hk.trans (tdConcept_le_card hD)
  · intro h
    obtain ⟨D, hD, hcard⟩ := exists_isTeachingSet_card_eq_tdConcept C c
    rw [← hcard]
    exact h D hD

theorem tdConcept_le_iff {C : Finset (Finset X)} {c : Finset X} {k : ℕ} :
    tdConcept C c ≤ k ↔ ∃ D : Finset X, IsTeachingSet C c D ∧ D.card ≤ k := by
  constructor
  · intro hk
    obtain ⟨D, hD, hcard⟩ := exists_isTeachingSet_card_eq_tdConcept C c
    exact ⟨D, hD, hcard.le.trans hk⟩
  · rintro ⟨D, hD, hcard⟩
    exact (tdConcept_le_card hD).trans hcard

theorem tdConcept_mono_class {C₁ C₂ : Finset (Finset X)} (hC : C₁ ⊆ C₂) (c : Finset X) :
    tdConcept C₁ c ≤ tdConcept C₂ c := by
  obtain ⟨D, hD, hcard⟩ := exists_isTeachingSet_card_eq_tdConcept C₂ c
  rw [← hcard]
  exact tdConcept_le_card (isTeachingSet_anti_class hC hD)

/-- The SM-GK teaching dimension $\mathrm{TD}(\mathcal{C}) = \max_{C \in \mathcal{C}}
\mathrm{TD}(C, \mathcal{C})$ (`def:gk-model`, `main.tex:285`). -/
noncomputable def td (C : Finset (Finset X)) : ℕ :=
  C.sup (tdConcept C)

/-- The minimum teaching dimension $\mathrm{TD}_{\min}(\mathcal{C}) = \min_{C \in \mathcal{C}}
\mathrm{TD}(C, \mathcal{C})$, set to `0` on the empty class (`def:gk-model`, `main.tex:289`). -/
noncomputable def tdMin (C : Finset (Finset X)) : ℕ := by
  classical
  exact if h : C.Nonempty then (C.image (tdConcept C)).min' (h.image _) else 0

theorem tdMin_empty : tdMin (∅ : Finset (Finset X)) = 0 := by
  classical
  simp [tdMin]

theorem tdMin_le_tdConcept {C : Finset (Finset X)} {c : Finset X} (hc : c ∈ C) :
    tdMin C ≤ tdConcept C c := by
  classical
  have hne : C.Nonempty := ⟨c, hc⟩
  simp only [tdMin, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc)

theorem exists_mem_tdConcept_eq_tdMin {C : Finset (Finset X)} (hC : C.Nonempty) :
    ∃ c ∈ C, tdConcept C c = tdMin C := by
  classical
  simp only [tdMin, hC, ↓reduceDIte]
  have hmem := Finset.min'_mem (C.image (tdConcept C)) (hC.image _)
  rcases Finset.mem_image.1 hmem with ⟨c, hc, hce⟩
  exact ⟨c, hc, hce⟩

theorem le_tdMin_iff {C : Finset (Finset X)} (hC : C.Nonempty) {k : ℕ} :
    k ≤ tdMin C ↔ ∀ c ∈ C, k ≤ tdConcept C c := by
  constructor
  · intro hk c hc
    exact hk.trans (tdMin_le_tdConcept hc)
  · intro h
    obtain ⟨c, hc, hce⟩ := exists_mem_tdConcept_eq_tdMin hC
    rw [← hce]
    exact h c hc

theorem tdMin_le_iff {C : Finset (Finset X)} (hC : C.Nonempty) {k : ℕ} :
    tdMin C ≤ k ↔ ∃ c ∈ C, tdConcept C c ≤ k := by
  constructor
  · intro hk
    obtain ⟨c, hc, hce⟩ := exists_mem_tdConcept_eq_tdMin hC
    exact ⟨c, hc, hce.le.trans hk⟩
  · rintro ⟨c, hc, hck⟩
    exact (tdMin_le_tdConcept hc).trans hck

/-- An SM-GK teacher for `C` assigns a teaching set `T c` to each `c ∈ C`
(`def:gk-model`, `main.tex:291-293`). -/
@[expose]
def IsSMGKTeacher (C : Finset (Finset X)) (T : Finset X → Finset X) : Prop :=
  ∀ c ∈ C, IsTeachingSet C c (T c)

/-- The order $\mathrm{order}(T) = \max_{C \in \mathcal{C}} |T(C)|$ of a teacher `T` on `C`
(`def:gk-model`, `main.tex:295`, and `def:pbt-model`, `main.tex:380`). -/
def teacherOrder (C : Finset (Finset X)) (T : Finset X → Finset X) : ℕ :=
  C.sup (fun c ↦ (T c).card)

theorem le_teacherOrder {C : Finset (Finset X)} {T : Finset X → Finset X}
    {c : Finset X} (hc : c ∈ C) : (T c).card ≤ teacherOrder C T :=
  Finset.le_sup (f := fun c' ↦ (T c').card) hc

theorem teacherOrder_le_iff {C : Finset (Finset X)} {T : Finset X → Finset X} {d : ℕ} :
    teacherOrder C T ≤ d ↔ ∀ c ∈ C, (T c).card ≤ d :=
  Finset.sup_le_iff

/-- The labeled sample $S_{T, C} = \{(x, C(x)) : x \in T(C)\}$ associated with a teacher `T` and
concept `c` (`main.tex:301`). -/
noncomputable def sampleOfTeacher (T : Finset X → Finset X) (c : Finset X) :
    Finset (X × Bool) := by
  classical
  exact (T c).image (fun x ↦ (x, decide (x ∈ c)))

/-- A concept `c'` is consistent with a labeled sample `S` if `c'(x) = b` for all `(x, b) ∈ S`
(`main.tex:213-214`). -/
@[expose]
def ConsistentWithSample (S : Finset (X × Bool)) (c' : Finset X) : Prop :=
  ∀ p ∈ S, (p.1 ∈ c' ↔ p.2 = true)

/-- The version space induced by a sample `S` inside concept class `C`
(`main.tex:215-216`). -/
noncomputable def versionSpace (C : Finset (Finset X)) (S : Finset (X × Bool)) :
    Finset (Finset X) := by
  classical
  exact C.filter (ConsistentWithSample S)

theorem mem_versionSpace {C : Finset (Finset X)} {S : Finset (X × Bool)} {c' : Finset X} :
    c' ∈ versionSpace C S ↔ c' ∈ C ∧ ConsistentWithSample S c' := by
  classical
  simp [versionSpace]

/-- Characterization of membership in the version space of `sampleOfTeacher T c`
(`main.tex:301-312`). -/
theorem mem_versionSpace_sampleOfTeacher {C : Finset (Finset X)} {T : Finset X → Finset X}
    {c c' : Finset X} :
    c' ∈ versionSpace C (sampleOfTeacher T c) ↔
      c' ∈ C ∧ ∀ x ∈ T c, (x ∈ c' ↔ x ∈ c) := by
  classical
  rw [mem_versionSpace]
  simp only [ConsistentWithSample, sampleOfTeacher, Finset.mem_image]
  constructor
  · rintro ⟨hc', h⟩
    refine ⟨hc', fun x hx ↦ ?_⟩
    simpa using h (x, decide (x ∈ c)) ⟨x, hx, rfl⟩
  · rintro ⟨hc', h⟩
    refine ⟨hc', ?_⟩
    rintro p ⟨x, hx, rfl⟩
    simpa using h x hx

/-- The set $\mathcal{C}_{\min}$ of easiest-to-teach concepts in `C`
(`def:rt-model`, `main.tex:335`). -/
noncomputable def easiestConcepts (C : Finset (Finset X)) : Finset (Finset X) := by
  classical
  exact C.filter (fun c ↦ tdConcept C c = tdMin C)

theorem mem_easiestConcepts {C : Finset (Finset X)} {c : Finset X} :
    c ∈ easiestConcepts C ↔ c ∈ C ∧ tdConcept C c = tdMin C := by
  classical
  simp [easiestConcepts]

theorem easiestConcepts_subset (C : Finset (Finset X)) : easiestConcepts C ⊆ C := by
  classical
  exact Finset.filter_subset _ _

theorem easiestConcepts_nonempty {C : Finset (Finset X)} (hC : C.Nonempty) :
    (easiestConcepts C).Nonempty := by
  classical
  obtain ⟨c, hc, hce⟩ := exists_mem_tdConcept_eq_tdMin hC
  exact ⟨c, Finset.mem_filter.2 ⟨hc, hce⟩⟩

theorem card_sdiff_easiestConcepts_lt [DecidableEq X] {C : Finset (Finset X)} (hC : C.Nonempty) :
    (C \ easiestConcepts C).card < C.card := by
  have hsub : easiestConcepts C ⊆ C := easiestConcepts_subset C
  have hpos : 0 < (easiestConcepts C).card := (easiestConcepts_nonempty hC).card_pos
  rw [Finset.card_sdiff_of_subset hsub]
  exact Nat.sub_lt (hpos.trans_le (Finset.card_le_card hsub)) hpos

/-- The recursive teaching dimension $\mathrm{RTD}(\mathcal{C})$ (`def:rt-model`,
`main.tex:339-344`). On the empty class we set $\mathrm{RTD}(\emptyset) = 0$. -/
noncomputable def rtd (C : Finset (Finset X)) : ℕ := by
  classical
  exact if hC : C.Nonempty then
    let Cmin := easiestConcepts C
    if C \ Cmin = ∅ then tdMin C
    else max (tdMin C) (rtd (C \ Cmin))
  else 0
termination_by C.card
decreasing_by
  classical
  exact card_sdiff_easiestConcepts_lt hC

theorem rtd_empty : rtd (∅ : Finset (Finset X)) = 0 := by
  rw [rtd]
  simp

theorem rtd_eq_of_nonempty [DecidableEq X] {C : Finset (Finset X)} (hC : C.Nonempty) :
    rtd C = if C \ easiestConcepts C = ∅ then tdMin C
      else max (tdMin C) (rtd (C \ easiestConcepts C)) := by
  rw [rtd]
  simp only [hC, ↓reduceDIte]
  have hs : @SDiff.sdiff (Finset (Finset X))
      (@Finset.instSDiff (Finset X) (@Finset.decidableEq X (Classical.decEq X)))
      C (easiestConcepts C) = C \ easiestConcepts C := by
    ext c
    simp
  rw [hs]
  split_ifs <;> rfl

/-- A preference relation `r` on a concept class `C` is a strict partial order on `C`, where
`r c' c` means "`c` is preferred over `c'`" (`def:pbt-model`, `main.tex:357-360`). -/
@[expose]
def IsPreferenceRel (C : Finset (Finset X)) (r : Finset X → Finset X → Prop) : Prop :=
  (∀ c ∈ C, ¬ r c c) ∧
  (∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, r a b → r b c → r a c)

/-- A teaching set `D` for `c ∈ C` with respect to preference relation `r` distinguishes `c`
from every `c' ∈ C \ {c}` that does not satisfy `r c' c` (`def:pbt-model`,
`main.tex:360-367`). -/
@[expose]
def IsPrefTeachingSet (C : Finset (Finset X)) (r : Finset X → Finset X → Prop)
    (c D : Finset X) : Prop :=
  ∀ c' ∈ C, c' ≠ c → ¬ r c' c → ∃ x ∈ D, (x ∈ c) ≠ (x ∈ c')

theorem exists_isPrefTeachingSet (C : Finset (Finset X)) (r : Finset X → Finset X → Prop)
    (c : Finset X) : ∃ D : Finset X, IsPrefTeachingSet C r c D :=
  let ⟨D, hD⟩ := exists_isTeachingSet C c
  ⟨D, fun c' hc' hne _ ↦ hD c' hc' hne⟩

theorem isPrefTeachingSet_univ [Fintype X] (C : Finset (Finset X))
    (r : Finset X → Finset X → Prop) (c : Finset X) :
    IsPrefTeachingSet C r c Finset.univ :=
  fun c' hc' hne _ ↦ isTeachingSet_univ C c c' hc' hne

/-- The preference-based teaching dimension $\mathrm{TD}_{\prec}(c, \mathcal{C})$ of a concept
`c` with respect to `r` (`def:pbt-model`, `main.tex:367-368`). -/
noncomputable def tdPrefConcept (C : Finset (Finset X)) (r : Finset X → Finset X → Prop)
    (c : Finset X) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset X, IsPrefTeachingSet C r c D ∧ D.card = k}

theorem tdPrefConcept_le_card {C : Finset (Finset X)} {r : Finset X → Finset X → Prop}
    {c D : Finset X} (hD : IsPrefTeachingSet C r c D) : tdPrefConcept C r c ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

theorem exists_isPrefTeachingSet_card_eq_tdPrefConcept (C : Finset (Finset X))
    (r : Finset X → Finset X → Prop) (c : Finset X) :
    ∃ D : Finset X, IsPrefTeachingSet C r c D ∧ D.card = tdPrefConcept C r c := by
  have hne : {k : ℕ | ∃ D : Finset X, IsPrefTeachingSet C r c D ∧ D.card = k}.Nonempty :=
    let ⟨D, hD⟩ := exists_isPrefTeachingSet C r c; ⟨D.card, D, hD, rfl⟩
  exact Nat.sInf_mem hne

/-- The preference-based teaching dimension $\mathrm{TD}_{\prec}(\mathcal{C})$ with respect to
`r` (`def:pbt-model`, `main.tex:371`). -/
noncomputable def tdPref (C : Finset (Finset X)) (r : Finset X → Finset X → Prop) : ℕ :=
  C.sup (tdPrefConcept C r)

theorem le_tdPref {C : Finset (Finset X)} {r : Finset X → Finset X → Prop}
    {c : Finset X} (hc : c ∈ C) : tdPrefConcept C r c ≤ tdPref C r :=
  Finset.le_sup (f := tdPrefConcept C r) hc

theorem tdPref_le_iff {C : Finset (Finset X)} {r : Finset X → Finset X → Prop} {d : ℕ} :
    tdPref C r ≤ d ↔ ∀ c ∈ C, tdPrefConcept C r c ≤ d :=
  Finset.sup_le_iff

theorem isPreferenceRel_empty_rel (C : Finset (Finset X)) :
    IsPreferenceRel C (fun _ _ ↦ False) :=
  ⟨fun _ _ h ↦ h, fun _ _ _ _ _ _ h _ ↦ h.elim⟩

/-- The preference-based teaching dimension $\mathrm{PBTD}(\mathcal{C}) = \min_{\prec}
\mathrm{TD}_{\prec}(\mathcal{C})$ (`def:pbt-model`, `main.tex:374`). -/
noncomputable def pbtd (C : Finset (Finset X)) : ℕ :=
  sInf {k : ℕ | ∃ r : Finset X → Finset X → Prop, IsPreferenceRel C r ∧ tdPref C r = k}

theorem exists_isPreferenceRel_tdPref_eq_pbtd (C : Finset (Finset X)) :
    ∃ r : Finset X → Finset X → Prop, IsPreferenceRel C r ∧ tdPref C r = pbtd C := by
  have hne : {k : ℕ | ∃ r : Finset X → Finset X → Prop,
      IsPreferenceRel C r ∧ tdPref C r = k}.Nonempty :=
    ⟨tdPref C (fun _ _ ↦ False), fun _ _ ↦ False, isPreferenceRel_empty_rel C, rfl⟩
  exact Nat.sInf_mem hne

/-- First inequality of Remark `rem:order-teacher` (`main.tex:398-399`):
$\mathrm{PBTD}(\mathcal{C}) \le \mathrm{TD}_{\prec}(\mathcal{C})$. -/
theorem pbtd_le_tdPref {C : Finset (Finset X)} {r : Finset X → Finset X → Prop}
    (hr : IsPreferenceRel C r) : pbtd C ≤ tdPref C r :=
  Nat.sInf_le ⟨r, hr, rfl⟩

/-- A PB-teacher for `C` is a pair `(T, r)` where `r` is a preference relation on `C` and `T c`
is a preference-based teaching set for every `c ∈ C` (`def:pbt-model`, `main.tex:376-379`). -/
@[expose]
def IsPBTeacher (C : Finset (Finset X)) (T : Finset X → Finset X)
    (r : Finset X → Finset X → Prop) : Prop :=
  IsPreferenceRel C r ∧ ∀ c ∈ C, IsPrefTeachingSet C r c (T c)

/-- Subset-preferences on `C₀`: smaller sets are preferred over strictly larger sets
(`main.tex:386-392`). -/
@[expose]
def HasSubsetPreferences (C₀ : Finset (Finset X)) (r : Finset X → Finset X → Prop) : Prop :=
  ∀ c ∈ C₀, ∀ c' ∈ C₀, c ⊂ c' → r c' c

/-- Superset-preferences on `C₀`: larger sets are preferred over strictly smaller sets
(`main.tex:386-392`). -/
@[expose]
def HasSupersetPreferences (C₀ : Finset (Finset X)) (r : Finset X → Finset X → Prop) : Prop :=
  ∀ c ∈ C₀, ∀ c' ∈ C₀, c ⊂ c' → r c c'

end TeachingModels

section GraphConceptClasses

variable {V : Type*} [Fintype V]

/-- The star concept class $\mathcal{C}_{\mathrm{star}}(G) = \{X \cup \{x\} : x \in V,
X \subseteq N_G^o(x)\}$ (`main.tex:496`). -/
noncomputable def starConcepts (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.biUnion fun x : V ↦ (openNeighborhood G x).powerset.image (insert x)

theorem mem_starConcepts {G : SimpleGraph V} {C : Finset V} :
    C ∈ starConcepts G ↔ ∃ x : V, x ∈ C ∧ C ⊆ closedNeighborhood G x := by
  classical
  simp only [starConcepts, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_powerset]
  constructor
  · rintro ⟨x, X, hX, rfl⟩
    refine ⟨x, Finset.mem_insert_self x X, ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with hyx | hyX
    · subst hyx
      exact self_mem_closedNeighborhood G y
    · exact mem_closedNeighborhood.2 (Or.inr (mem_openNeighborhood.1 (hX hyX)))
  · rintro ⟨x, hxC, hsub⟩
    refine ⟨x, C.erase x, ?_, Finset.insert_erase hxC⟩
    intro y hy
    rcases Finset.mem_erase.1 hy with ⟨hyx, hyC⟩
    rcases mem_closedNeighborhood.1 (hsub hyC) with rfl | hadj
    · exact (hyx rfl).elim
    · exact mem_openNeighborhood.2 hadj

/-- Predicate stating that `X ⊆ V` is a connected vertex set in `G`, with the empty set
considered connected (`main.tex:497-503`). -/
@[expose]
def IsConnectedSet (G : SimpleGraph V) (X : Finset V) : Prop :=
  (G.induce (X : Set V)).Preconnected

/-- The connected-set concept class $\mathcal{C}_{\mathrm{con}}(G)$ (`main.tex:497-503`),
including $\emptyset$ as emphasized in the source text. -/
noncomputable def conConcepts (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsConnectedSet G)

theorem mem_conConcepts {G : SimpleGraph V} {X : Finset V} :
    X ∈ conConcepts G ↔ IsConnectedSet G X := by
  classical
  simp [conConcepts]

theorem empty_mem_conConcepts (G : SimpleGraph V) : (∅ : Finset V) ∈ conConcepts G := by
  rw [mem_conConcepts, IsConnectedSet]
  intro u
  exact False.elim (by simpa using u.2)

theorem singleton_mem_conConcepts (G : SimpleGraph V) (v : V) : {v} ∈ conConcepts G := by
  rw [mem_conConcepts, IsConnectedSet]
  intro u w
  have hu : u.1 = v := by simpa using u.2
  have hw : w.1 = v := by simpa using w.2
  have heq : u = w := Subtype.ext (hu.trans hw.symm)
  subst heq
  exact SimpleGraph.Reachable.refl _

/-- The set of leaves of a graph `T` on finite vertex set `W`: vertices of degree at most `1`.
On any tree with `|W| ≥ 2`, this coincides with `{v | T.degree v = 1}`; on a 1-vertex tree it
counts the single vertex as a leaf, matching `rem:con`(3) and `th:con-rtd`(1). -/
noncomputable def treeLeaves {W : Type*} [Fintype W] (T : SimpleGraph W) : Finset W := by
  classical
  exact Finset.univ.filter fun v ↦ (openNeighborhood T v).card ≤ 1

theorem mem_treeLeaves {W : Type*} [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj] {v : W} :
    v ∈ treeLeaves T ↔ T.degree v ≤ 1 := by
  classical
  simp only [treeLeaves, Finset.mem_filter, Finset.mem_univ, true_and, card_openNeighborhood]

theorem mem_treeLeaves_iff_card {W : Type*} [Fintype W] {T : SimpleGraph W} {v : W} :
    v ∈ treeLeaves T ↔ (openNeighborhood T v).card ≤ 1 := by
  classical
  simp [treeLeaves]

/-- The number of leaves of a graph `T` on finite vertex set `W`. -/
noncomputable def numTreeLeaves {W : Type*} [Fintype W] (T : SimpleGraph W) : ℕ :=
  (treeLeaves T).card

theorem numTreeLeaves_eq_card {W : Type*} [Fintype W] (T : SimpleGraph W) :
    numTreeLeaves T = (treeLeaves T).card := by
  unfold numTreeLeaves
  rfl

theorem numTreeLeaves_congr_fintype {W : Type*} {inst₁ inst₂ : Fintype W} (T : SimpleGraph W) :
    @numTreeLeaves W inst₁ T = @numTreeLeaves W inst₂ T :=
  congrArg (fun i ↦ @numTreeLeaves W i T) (Subsingleton.elim inst₁ inst₂)

/-- The leaf count of a subgraph `T : G.Subgraph` (computed on `T.coe`). -/
noncomputable def subgraphLeaves {G : SimpleGraph V} (T : G.Subgraph) : ℕ := by
  classical
  exact numTreeLeaves T.coe

theorem subgraphLeaves_eq {G : SimpleGraph V} (T : G.Subgraph) [inst : Fintype T.verts] :
    subgraphLeaves T = @numTreeLeaves T.verts inst T.coe := by
  unfold subgraphLeaves
  exact numTreeLeaves_congr_fintype T.coe

/-- The maximum number of leaves of a spanning tree of a connected graph `G`, returning `0` if
`G` is not connected (`main.tex:782-783`). -/
noncomputable def maxLeafConnected (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ numTreeLeaves T = k}

theorem maxLeafConnected_congr_fintype {W : Type*} {inst₁ inst₂ : Fintype W}
    (G : SimpleGraph W) :
    @maxLeafConnected W inst₁ G = @maxLeafConnected W inst₂ G :=
  congrArg (fun i ↦ @maxLeafConnected W i G) (Subsingleton.elim inst₁ inst₂)

theorem numTreeLeaves_le_maxLeafConnected {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) :
    numTreeLeaves T ≤ maxLeafConnected G := by
  unfold maxLeafConnected
  refine le_csSup ?_ ⟨T, hTG, hT, rfl⟩
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨T', _, _, rfl⟩
  exact Finset.card_le_univ _

theorem exists_spanningTree_numTreeLeaves_eq {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ numTreeLeaves T = maxLeafConnected G := by
  obtain ⟨T₀, hT₀G, hT₀⟩ := hG.exists_isTree_le
  have hne : {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ numTreeLeaves T = k}.Nonempty :=
    ⟨numTreeLeaves T₀, T₀, hT₀G, hT₀, rfl⟩
  have hbdd : BddAbove {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ numTreeLeaves T = k} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨T', _, _, rfl⟩
    exact Finset.card_le_univ _
  exact Nat.sSup_mem hne hbdd

theorem maxLeafConnected_le_iff {G : SimpleGraph V} {m : ℕ} :
    maxLeafConnected G ≤ m ↔ ∀ T : SimpleGraph V, T ≤ G → T.IsTree → numTreeLeaves T ≤ m := by
  constructor
  · intro hm T hTG hT
    exact (numTreeLeaves_le_maxLeafConnected hTG hT).trans hm
  · intro h
    unfold maxLeafConnected
    refine csSup_le' ?_
    rintro k ⟨T, hTG, hT, rfl⟩
    exact h T hTG hT

/-- For an arbitrary finite graph `G`, $\ell(G) = \max_{C} \ell(G_C)$ is the maximum of
`maxLeafConnected` over all connected components `C` of `G` (`main.tex:783-787`). -/
noncomputable def maxLeafParam (G : SimpleGraph V) : ℕ := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact Finset.univ.sup fun c : G.ConnectedComponent ↦
    @maxLeafConnected c.supp (Fintype.ofFinite _) c.toSimpleGraph

theorem maxLeafConnected_component_le_maxLeafParam {G : SimpleGraph V}
    (c : G.ConnectedComponent) [inst : Fintype c.supp] :
    @maxLeafConnected c.supp inst c.toSimpleGraph ≤ maxLeafParam G := by
  classical
  unfold maxLeafParam
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hle := Finset.le_sup (s := (Finset.univ : Finset G.ConnectedComponent))
    (f := fun c' : G.ConnectedComponent ↦
      @maxLeafConnected c'.supp (Fintype.ofFinite _) c'.toSimpleGraph) (Finset.mem_univ c)
  exact (maxLeafConnected_congr_fintype c.toSimpleGraph).le.trans hle

theorem maxLeafParam_le_iff {G : SimpleGraph V} {m : ℕ} :
    maxLeafParam G ≤ m ↔
      ∀ (c : G.ConnectedComponent),
        @maxLeafConnected c.supp (Fintype.ofFinite _) c.toSimpleGraph ≤ m := by
  classical
  unfold maxLeafParam
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact Finset.sup_le_iff.trans (by simp)

/-- A nonempty connected set `Y` is a maximal opponent of `X` in `G` if `Y` is the vertex set
of a connected component of $\langle V \setminus N_G(X) \rangle_G$ (`main.tex:1065-1068`). -/
@[expose]
def IsMaximalOpponent (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  X ∈ conConcepts G ∧ X.Nonempty ∧
  ∃ c : (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).ConnectedComponent,
    ∀ y : V, y ∈ Y ↔
      ∃ hy : y ∈ ((setClosedNeighborhood G X)ᶜ : Set V), (⟨y, hy⟩ : _) ∈ c.supp

/-- A connected set `Z` is an opponent of `X` if it is a connected subset of some maximal
opponent of `X` (`main.tex:1069-1070`). -/
@[expose]
def IsOpponent (G : SimpleGraph V) (X Z : Finset V) : Prop :=
  Z ∈ conConcepts G ∧ ∃ Y : Finset V, IsMaximalOpponent G X Y ∧ Z ⊆ Y

end GraphConceptClasses

end Papers.arxiv_2502_09453
