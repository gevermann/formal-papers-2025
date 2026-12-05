module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Tight analysis of the
   primal-dual method for edge-covering pliable set families", arXiv:2504.03910,
   https://arxiv.org/abs/2504.03910. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03910.LaminarWitness

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Augmented Laminar Witness Trees, Core Ownership, and Lemma `l:Si`

Tree operations on an augmented laminar witness family $\mathcal{L} \cup \{V\}$
(`main.tex:397-425`) and the fundamental white-set crossing lemma:

* `augLaminar`, `laminarParent`, `laminarChildren`, `owner`, `IsBlackSet`, `IsWhiteSet`,
  `coreUnion`.
* Witness-edge orientation (`edgeOfSet`, `innerEnd`, `outerEnd`), ancestry lemmas
  (`subset_of_innerEnd_mem`, `parent_subset_of_outerEnd_mem`), and the core-union edge-weight
  formula (`edgeWeight_eq_indicators`).
* Lemma `l:Si` (`main.tex:548-562`): `white_child_crosses` and `white_uniqueChild_sdiff_subset`.
-/

public section

namespace Papers.arxiv_2504_03910

open Finset

variable {V E : Type*}

section LaminarTreeOps

/-- Augment a laminar family `ℒ₀` with the full vertex set `Finset.univ` (`main.tex:397`). -/
def augLaminar [Fintype V] [DecidableEq V] (ℒ₀ : Finset (Finset V)) : Finset (Finset V) :=
  insert Finset.univ ℒ₀

/-- Membership in `augLaminar ℒ₀`. -/
theorem mem_augLaminar [Fintype V] [DecidableEq V] {ℒ₀ : Finset (Finset V)} {S : Finset V} :
    S ∈ augLaminar ℒ₀ ↔ S = Finset.univ ∨ S ∈ ℒ₀ := by
  simp [augLaminar]

/-- `Finset.univ` belongs to `augLaminar ℒ₀`. -/
theorem univ_mem_augLaminar [Fintype V] [DecidableEq V] (ℒ₀ : Finset (Finset V)) :
    Finset.univ ∈ augLaminar ℒ₀ :=
  mem_augLaminar.mpr (Or.inl rfl)

/-- `augLaminar` preserves laminarity. -/
theorem IsLaminar.of_augLaminar [Fintype V] [DecidableEq V] {ℒ₀ : Finset (Finset V)}
    (hlam : IsLaminar ℒ₀) : IsLaminar (augLaminar ℒ₀) := by
  rw [isLaminar_iff]
  intro A hA B hB
  rcases mem_augLaminar.mp hA with rfl | hA' <;> rcases mem_augLaminar.mp hB with rfl | hB'
  · exact .of_subset Subset.rfl
  · exact .of_superset (Finset.subset_univ B)
  · exact .of_subset (Finset.subset_univ A)
  · exact hlam.nestedOrDisjoint hA' hB'

/-- The parent of `S` in an augmented laminar family `ℒ`: the smallest set in `ℒ` properly
containing `S` (or `Finset.univ` if none exists) (`main.tex:424`). -/
noncomputable def laminarParent [Fintype V] [DecidableEq V]
    (ℒ : Finset (Finset V)) (S : Finset V) : Finset V := by
  classical
  let sups := ℒ.filter fun T ↦ S ⊂ T
  exact if h : sups.Nonempty then (Finset.exists_min_image sups Finset.card h).choose
    else Finset.univ

/-- Characterization of `laminarParent` for a nonempty proper set `S ∈ ℒ`. -/
theorem laminarParent_spec [Fintype V] [DecidableEq V] {ℒ : Finset (Finset V)}
    (hlam : IsLaminar ℒ) (huniv : Finset.univ ∈ ℒ) {S : Finset V}
    (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    laminarParent ℒ S ∈ ℒ ∧ S ⊂ laminarParent ℒ S ∧
      ∀ T ∈ ℒ, S ⊂ T → laminarParent ℒ S ⊆ T := by
  classical
  have hne : (ℒ.filter fun T ↦ S ⊂ T).Nonempty :=
    ⟨Finset.univ, mem_filter.mpr ⟨huniv, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S, hSnu⟩⟩⟩
  have hdef : laminarParent ℒ S =
      (Finset.exists_min_image (ℒ.filter fun T ↦ S ⊂ T) Finset.card hne).choose := by
    unfold laminarParent
    dsimp only
    simp only [hne, ↓reduceDIte]
  have hspec := (Finset.exists_min_image (ℒ.filter fun T ↦ S ⊂ T) Finset.card hne).choose_spec
  rw [← hdef] at hspec
  obtain ⟨hPmem, hPsub⟩ := mem_filter.mp hspec.1
  refine ⟨hPmem, hPsub, fun T hTℒ hST ↦ ?_⟩
  have hTsups : T ∈ ℒ.filter fun T ↦ S ⊂ T := mem_filter.mpr ⟨hTℒ, hST⟩
  have hcard_le : #(laminarParent ℒ S) ≤ #T := hspec.2 T hTsups
  have hnod := hlam.nestedOrDisjoint hPmem hTℒ
  rw [Finset.nestedOrDisjoint_def] at hnod
  rcases hnod with h1 | h2 | h3
  · exact h1
  · exact (Finset.eq_of_subset_of_card_le h2 hcard_le) ▸ Subset.rfl
  · obtain ⟨v, hvS⟩ := hSne
    exact False.elim (Finset.disjoint_left.mp h3 (hPsub.subset hvS) (hST.subset hvS))

/-- The children of `P` in `ℒ`: sets `S ∈ ℒ \ {univ}` whose `laminarParent` is `P`. -/
noncomputable def laminarChildren [Fintype V] [DecidableEq V]
    (ℒ : Finset (Finset V)) (P : Finset V) : Finset (Finset V) := by
  classical
  exact ℒ.filter fun S ↦ S ≠ Finset.univ ∧ laminarParent ℒ S = P

/-- Membership in `laminarChildren`. -/
theorem mem_laminarChildren [Fintype V] [DecidableEq V] {ℒ : Finset (Finset V)} {P S : Finset V} :
    S ∈ laminarChildren ℒ P ↔ S ∈ ℒ ∧ S ≠ Finset.univ ∧ laminarParent ℒ S = P := by
  classical
  simp [laminarChildren]

/-- Any proper subset `T ∈ ℒ` of `P` is contained in some child of `P` in `ℒ`. -/
theorem exists_child_superset [Fintype V] [DecidableEq V] {ℒ : Finset (Finset V)}
    (hlam : IsLaminar ℒ) (huniv : Finset.univ ∈ ℒ)
    (hne_all : ∀ S ∈ ℒ, S ≠ Finset.univ → S.Nonempty)
    {P T : Finset V} (hP : P ∈ ℒ) (hT : T ∈ ℒ) (hTP : T ⊂ P) :
    ∃ C ∈ laminarChildren ℒ P, T ⊆ C := by
  classical
  let between := ℒ.filter fun Q ↦ T ⊆ Q ∧ Q ⊂ P
  have hne : between.Nonempty := ⟨T, mem_filter.mpr ⟨hT, Subset.rfl, hTP⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image between Finset.card hne
  obtain ⟨hCℒ, hTC, hCP⟩ := mem_filter.mp hCmem
  have hCnu : C ≠ Finset.univ := fun h ↦ by
    rw [h] at hCP
    exact (Finset.ssubset_iff_subset_ne.mp hCP).2
      (Finset.Subset.antisymm hCP.subset (Finset.subset_univ P))
  have hCne : C.Nonempty := hne_all C hCℒ hCnu
  obtain ⟨hparℒ, hCpar, hparMin⟩ := laminarParent_spec hlam huniv hCne hCnu
  have hpar_le : laminarParent ℒ C ⊆ P := hparMin P hP hCP
  have hpar_eq : laminarParent ℒ C = P := by
    by_contra hne_par
    have hpar_lt : laminarParent ℒ C ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hpar_le, hne_par⟩
    have hpar_bet : laminarParent ℒ C ∈ between :=
      mem_filter.mpr ⟨hparℒ, hTC.trans hCpar.subset, hpar_lt⟩
    have hle : #(laminarParent ℒ C) ≤ #C := hCmax (laminarParent ℒ C) hpar_bet
    have hlt : #C < #(laminarParent ℒ C) := Finset.card_lt_card hCpar
    omega
  exact ⟨C, mem_laminarChildren.mpr ⟨hCℒ, hCnu, hpar_eq⟩, hTC⟩

/-- The owner of a set `C` in `ℒ`: the inclusion-minimal set in `ℒ` containing `C`
(`main.tex:398`). -/
noncomputable def owner [Fintype V] [DecidableEq V]
    (ℒ : Finset (Finset V)) (C : Finset V) : Finset V := by
  classical
  let sups := ℒ.filter fun S ↦ C ⊆ S
  exact if h : sups.Nonempty then (Finset.exists_min_image sups Finset.card h).choose
    else Finset.univ

/-- Characterization of `owner ℒ C` for any nonempty set `C` when `ℒ` is laminar with
`univ ∈ ℒ`. -/
theorem owner_spec [Fintype V] [DecidableEq V] {ℒ : Finset (Finset V)}
    (hlam : IsLaminar ℒ) (huniv : Finset.univ ∈ ℒ) {C : Finset V} (hCne : C.Nonempty) :
    owner ℒ C ∈ ℒ ∧ C ⊆ owner ℒ C ∧ ∀ S ∈ ℒ, C ⊆ S → owner ℒ C ⊆ S := by
  classical
  have hne : (ℒ.filter fun S ↦ C ⊆ S).Nonempty :=
    ⟨Finset.univ, mem_filter.mpr ⟨huniv, Finset.subset_univ C⟩⟩
  have hdef : owner ℒ C =
      (Finset.exists_min_image (ℒ.filter fun S ↦ C ⊆ S) Finset.card hne).choose := by
    unfold owner
    dsimp only
    simp only [hne, ↓reduceDIte]
  have hspec := (Finset.exists_min_image (ℒ.filter fun S ↦ C ⊆ S) Finset.card hne).choose_spec
  rw [← hdef] at hspec
  obtain ⟨hOmem, hOC⟩ := mem_filter.mp hspec.1
  refine ⟨hOmem, hOC, fun S hSℒ hCS ↦ ?_⟩
  have hSsups : S ∈ ℒ.filter fun S ↦ C ⊆ S := mem_filter.mpr ⟨hSℒ, hCS⟩
  have hcard_le : #(owner ℒ C) ≤ #S := hspec.2 S hSsups
  have hnod := hlam.nestedOrDisjoint hOmem hSℒ
  rw [Finset.nestedOrDisjoint_def] at hnod
  rcases hnod with h1 | h2 | h3
  · exact h1
  · exact (Finset.eq_of_subset_of_card_le h2 hcard_le) ▸ Subset.rfl
  · obtain ⟨v, hvC⟩ := hCne
    exact False.elim (Finset.disjoint_left.mp h3 (hOC hvC) (hCS hvC))

/-- A set `S ∈ ℒ` is **black** if it owns some `ℱ`-core (`main.tex:399`). -/
def IsBlackSet [Fintype V] [DecidableEq V] (ℱ ℒ : Finset (Finset V)) (S : Finset V) : Prop :=
  S ∈ ℒ ∧ ∃ C ∈ cores ℱ, owner ℒ C = S

/-- A set `S ∈ ℒ` is **white** if it belongs to `ℒ` and is not black (`main.tex:399`). -/
def IsWhiteSet [Fintype V] [DecidableEq V] (ℱ ℒ : Finset (Finset V)) (S : Finset V) : Prop :=
  S ∈ ℒ ∧ ¬ IsBlackSet ℱ ℒ S

/-- Semantic characterization of `IsBlackSet`. -/
theorem isBlackSet_iff [Fintype V] [DecidableEq V] {ℱ ℒ : Finset (Finset V)} {S : Finset V} :
    IsBlackSet ℱ ℒ S ↔ S ∈ ℒ ∧ ∃ C ∈ cores ℱ, owner ℒ C = S := by rfl

/-- Semantic characterization of `IsWhiteSet`. -/
theorem isWhiteSet_iff [Fintype V] [DecidableEq V] {ℱ ℒ : Finset (Finset V)} {S : Finset V} :
    IsWhiteSet ℱ ℒ S ↔ S ∈ ℒ ∧ ¬ IsBlackSet ℱ ℒ S := by rfl

/-- Every black set owns a core, so `#(black sets) ≤ #(cores ℱ)` (`main.tex:447, 853`). -/
theorem card_blackSets_le_card_cores [Fintype V] [DecidableEq V]
    (ℱ ℒ : Finset (Finset V)) [DecidablePred (IsBlackSet ℱ ℒ)] :
    #(ℒ.filter (IsBlackSet ℱ ℒ)) ≤ #(cores ℱ) := by
  classical
  have hsub : ℒ.filter (IsBlackSet ℱ ℒ) ⊆ (cores ℱ).image (owner ℒ) := by
    intro S hS
    obtain ⟨_, C, hC, rfl⟩ := isBlackSet_iff.mp (mem_filter.mp hS).2
    exact mem_image.mpr ⟨C, hC, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The union $U = \bigcup_{C \in \mathcal{C}_{\mathcal{F}}} C$ of all cores (`main.tex:591`). -/
noncomputable def coreUnion [DecidableEq V] (ℱ : Finset (Finset V)) : Finset V :=
  (cores ℱ).biUnion id

/-- Membership in `coreUnion ℱ`. -/
theorem mem_coreUnion [DecidableEq V] {ℱ : Finset (Finset V)} {v : V} :
    v ∈ coreUnion ℱ ↔ ∃ C ∈ cores ℱ, v ∈ C := by
  simp [coreUnion]

/-- If `S ∈ ℒ` is white and `C ∈ cores ℱ` satisfies `C ⊆ S`, then `owner ℒ C ⊂ S`. -/
theorem owner_ssubset_of_white [Fintype V] [DecidableEq V] {ℱ ℒ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ) (huniv : Finset.univ ∈ ℒ)
    {S C : Finset V} (hSw : IsWhiteSet ℱ ℒ S) (hC : C ∈ cores ℱ) (hCS : C ⊆ S) :
    owner ℒ C ⊂ S := by
  have hCne := hℱ.nonempty_of_mem (cores_subset ℱ hC)
  have hO := owner_spec hlam huniv hCne
  have hsub : owner ℒ C ⊆ S := hO.2.2 S (isWhiteSet_iff.mp hSw).1 hCS
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  exact (isWhiteSet_iff.mp hSw).2 (isBlackSet_iff.mpr ⟨(isWhiteSet_iff.mp hSw).1, C, hC, heq⟩)

/-- Every leaf `S ∈ ℒ \ {univ}` with `S ∈ ℱ` is black (`main.tex:449`). -/
theorem leaf_isBlackSet [Fintype V] [DecidableEq V] {ℱ ℒ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ) (huniv : Finset.univ ∈ ℒ)
    (hne_all : ∀ T ∈ ℒ, T ≠ Finset.univ → T.Nonempty)
    {S : Finset V} (hSℒ : S ∈ ℒ) (hSℱ : S ∈ ℱ) (hleaf : laminarChildren ℒ S = ∅) :
    IsBlackSet ℱ ℒ S := by
  obtain ⟨C, hC, hCS⟩ := exists_core_subset hSℱ
  by_contra hnb
  have hOw := owner_ssubset_of_white hℱ hlam huniv (isWhiteSet_iff.mpr ⟨hSℒ, hnb⟩) hC hCS
  have hOmem := (owner_spec hlam huniv (hℱ.nonempty_of_mem (cores_subset ℱ hC))).1
  obtain ⟨ch, hch, _⟩ := exists_child_superset hlam huniv hne_all hSℒ hOmem hOw
  rw [hleaf] at hch
  exact Finset.notMem_empty ch hch

/-- If `ℱ.Nonempty` and `Finset.univ` is a leaf of `ℒ`, then `Finset.univ` is black. -/
theorem univ_leaf_isBlackSet [Fintype V] [DecidableEq V] {ℱ ℒ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ) (huniv : Finset.univ ∈ ℒ)
    (hne_all : ∀ T ∈ ℒ, T ≠ Finset.univ → T.Nonempty)
    (hℱne : ℱ.Nonempty) (hleaf : laminarChildren ℒ Finset.univ = ∅) :
    IsBlackSet ℱ ℒ Finset.univ := by
  obtain ⟨C, hC⟩ := cores_nonempty_iff.mpr hℱne
  by_contra hnb
  have hOw := owner_ssubset_of_white hℱ hlam huniv (isWhiteSet_iff.mpr ⟨huniv, hnb⟩) hC
    (Finset.subset_univ C)
  have hOmem := (owner_spec hlam huniv (hℱ.nonempty_of_mem (cores_subset ℱ hC))).1
  obtain ⟨ch, hch, _⟩ := exists_child_superset hlam huniv hne_all huniv hOmem hOw
  rw [hleaf] at hch
  exact Finset.notMem_empty ch hch

end LaminarTreeOps

section WitnessEdges

/-- Every set `S ∈ ℒ₀` is a witness set for a unique edge `e ∈ I`. -/
theorem IsWitnessFamily.exists_unique_edge {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)} (hwit : IsWitnessFamily ends I ℱ ℒ₀) {S : Finset V}
    (hS : S ∈ ℒ₀) :
    ∃! e, e ∈ I ∧ IsWitnessSet ends I ℱ e S := by
  classical
  let pick : E → Finset V := fun e ↦ if he : e ∈ I then (hwit.exists_witness he).choose else ∅
  have hmem : ∀ e ∈ I, pick e ∈ ℒ₀ := fun e he ↦ by
    simp only [pick, he, ↓reduceDIte]; exact (hwit.exists_witness he).choose_spec.1
  have hws : ∀ e ∈ I, IsWitnessSet ends I ℱ e (pick e) := fun e he ↦ by
    simp only [pick, he, ↓reduceDIte]; exact (hwit.exists_witness he).choose_spec.2
  have hinj : Set.InjOn pick (I : Set E) := fun e₁ he₁ e₂ he₂ heq ↦ by
    by_contra hne
    exact IsWitnessSet.ne_of_edge_ne (hws e₁ he₁) (hws e₂ he₂) hne heq
  have himg : I.image pick = ℒ₀ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro U hU; obtain ⟨e, he, rfl⟩ := mem_image.mp hU; exact hmem e he
    · rw [Finset.card_image_of_injOn hinj, hwit.card_eq]
  rw [← himg] at hS
  obtain ⟨e, he, rfl⟩ := mem_image.mp hS
  refine ⟨e, ⟨he, hws e he⟩, fun f ⟨_, hwf⟩ ↦ ?_⟩
  exact Finset.singleton_injective (hwf.cutEdges_eq.symm.trans (hws e he).cutEdges_eq)

/-- Every edge `e ∈ I` has a unique witness set `S ∈ ℒ₀`, and distinct sets in `ℒ₀` witness
distinct edges. -/
theorem IsWitnessFamily.edge_inj {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) {S₁ S₂ : Finset V} {e : E}
    (hS₁ : S₁ ∈ ℒ₀) (hS₂ : S₂ ∈ ℒ₀)
    (hw₁ : IsWitnessSet ends I ℱ e S₁) (hw₂ : IsWitnessSet ends I ℱ e S₂) : S₁ = S₂ := by
  classical
  let edgeOf : Finset V → E := fun S ↦
    if h : S ∈ ℒ₀ then (hwit.exists_unique_edge h).choose else e
  have hedge_mem : ∀ S ∈ ℒ₀, edgeOf S ∈ I := fun S hS ↦ by
    simp only [edgeOf, hS, ↓reduceDIte]; exact (hwit.exists_unique_edge hS).choose_spec.1.1
  have hedge_ws : ∀ S ∈ ℒ₀, IsWitnessSet ends I ℱ (edgeOf S) S := fun S hS ↦ by
    simp only [edgeOf, hS, ↓reduceDIte]; exact (hwit.exists_unique_edge hS).choose_spec.1.2
  have hsurj : ℒ₀.image edgeOf = I := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro g hg; obtain ⟨S, hS, rfl⟩ := mem_image.mp hg; exact hedge_mem S hS
    · refine Finset.card_le_card fun g hg ↦ ?_
      obtain ⟨S, hS, hwg⟩ := hwit.exists_witness hg
      refine mem_image.mpr ⟨S, hS, ?_⟩
      exact Finset.singleton_injective ((hedge_ws S hS).cutEdges_eq.symm.trans hwg.cutEdges_eq)
  have hinj : Set.InjOn edgeOf (ℒ₀ : Set (Finset V)) := by
    have hcard : #(ℒ₀.image edgeOf) = #ℒ₀ := by rw [hsurj, hwit.card_eq]
    exact Finset.injOn_of_card_image_eq hcard
  have he1 : edgeOf S₁ = e :=
    Finset.singleton_injective ((hedge_ws S₁ hS₁).cutEdges_eq.symm.trans hw₁.cutEdges_eq)
  have he2 : edgeOf S₂ = e :=
    Finset.singleton_injective ((hedge_ws S₂ hS₂).cutEdges_eq.symm.trans hw₂.cutEdges_eq)
  exact hinj hS₁ hS₂ (he1.trans he2.symm)

/-- Oriented endpoints of a witness edge `e` crossing `S`: there exist unique `a ∈ S` and
`b ∉ S` with `ends e = s(a, b)`. -/
theorem IsWitnessSet.exists_unique_ends {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    {e : E} {S : Finset V} (hw : IsWitnessSet ends I ℱ e S) :
    ∃ a b : V, a ∈ S ∧ b ∉ S ∧ ends e = s(a, b) ∧
      ∀ a' b' : V, a' ∈ S → b' ∉ S → ends e = s(a', b') → a' = a ∧ b' = b := by
  obtain ⟨a, ha, b, hb, heq⟩ := sym2_crosses_coe_iff.mp hw.crosses
  refine ⟨a, b, ha, hb, heq, fun a' b' ha' hb' heq' ↦ ?_⟩
  have h := Sym2.eq_iff.mp (heq'.symm.trans heq)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact False.elim (hb' ha)

/-- The witness edge `e ∈ I` of `S ∈ ℒ₀`. -/
noncomputable def edgeOfSet {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (S : Finset V) (hS : S ∈ ℒ₀) : E :=
  (hwit.exists_unique_edge hS).choose

/-- The inner endpoint `a ∈ S` of the witness edge of `S ∈ ℒ₀` (`main.tex:406`). -/
noncomputable def innerEnd {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (S : Finset V) (hS : S ∈ ℒ₀) : V :=
  (IsWitnessSet.exists_unique_ends (hwit.exists_unique_edge hS).choose_spec.1.2).choose

/-- The outer endpoint `b ∉ S` of the witness edge of `S ∈ ℒ₀` (`main.tex:406`). -/
noncomputable def outerEnd {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (S : Finset V) (hS : S ∈ ℒ₀) : V :=
  (IsWitnessSet.exists_unique_ends (hwit.exists_unique_edge hS).choose_spec.1.2).choose_spec.choose

/-- Specification of `edgeOfSet`, `innerEnd`, and `outerEnd`. -/
theorem edgeOfSet_ends_spec {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) {S : Finset V} (hS : S ∈ ℒ₀) :
    edgeOfSet hwit S hS ∈ I ∧
    IsWitnessSet ends I ℱ (edgeOfSet hwit S hS) S ∧
    innerEnd hwit S hS ∈ S ∧
    outerEnd hwit S hS ∉ S ∧
    ends (edgeOfSet hwit S hS) = s(innerEnd hwit S hS, outerEnd hwit S hS) := by
  have h1 := (hwit.exists_unique_edge hS).choose_spec.1
  have h2 := (IsWitnessSet.exists_unique_ends h1.2).choose_spec.choose_spec
  exact ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2.1⟩

/-- Bijection between `ℒ₀` and `I` via `edgeOfSet`: sum of any function over `I` equals the sum
over `ℒ₀` of the function evaluated at `edgeOfSet`. -/
theorem sum_edges_eq_sum_laminar {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (f : E → ℕ) :
    ∑ e ∈ I, f e = ∑ S ∈ ℒ₀.attach, f (edgeOfSet hwit S.1 S.2) := by
  classical
  refine Finset.sum_bij'
    (fun e he ↦ ⟨(hwit.exists_witness he).choose, (hwit.exists_witness he).choose_spec.1⟩)
    (fun S _ ↦ edgeOfSet hwit S.1 S.2)
    (fun _ _ ↦ mem_attach _ _)
    (fun S _ ↦ (edgeOfSet_ends_spec hwit S.2).1)
    (fun e he ↦ ?_)
    (fun S _ ↦ ?_)
    (fun e he ↦ ?_)
  · have hws := (hwit.exists_witness he).choose_spec.2
    have hmem := (hwit.exists_witness he).choose_spec.1
    have hspec := (edgeOfSet_ends_spec hwit hmem).2.1
    exact Finset.singleton_injective (hspec.cutEdges_eq.symm.trans hws.cutEdges_eq)
  · apply Subtype.ext
    have h1 := (edgeOfSet_ends_spec hwit S.2).1
    have h2 := (edgeOfSet_ends_spec hwit S.2).2.1
    have h3 := (hwit.exists_witness h1).choose_spec
    exact hwit.edge_inj h3.1 S.2 h3.2 h2
  · have hws := (hwit.exists_witness he).choose_spec.2
    have hmem := (hwit.exists_witness he).choose_spec.1
    have hspec := (edgeOfSet_ends_spec hwit hmem).2.1
    have heq : e = edgeOfSet hwit _ hmem :=
      Finset.singleton_injective (hws.cutEdges_eq.symm.trans hspec.cutEdges_eq)
    exact congrArg f heq

/-- Lemma A (inner-end ancestry): for any `S ∈ ℒ₀` and `T ∈ augLaminar ℒ₀`, if `innerEnd S ∈ T`
then `S ⊆ T`. -/
theorem subset_of_innerEnd_mem [Fintype V] [DecidableEq V]
    {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    {S T : Finset V} (hS : S ∈ ℒ₀) (hT : T ∈ augLaminar ℒ₀)
    (hin : innerEnd hwit S hS ∈ T) : S ⊆ T := by
  rcases mem_augLaminar.mp hT with rfl | hT₀
  · exact Finset.subset_univ S
  · obtain ⟨heI, hSw, haS, hbS, hend⟩ := edgeOfSet_ends_spec hwit hS
    have hnod := hlam.nestedOrDisjoint hS hT₀
    rw [Finset.nestedOrDisjoint_def] at hnod
    rcases hnod with h1 | h2 | h3
    · exact h1
    · by_cases hST : S = T
      · exact hST ▸ Subset.rfl
      · have hbT : outerEnd hwit S hS ∉ T := fun h ↦ hbS (h2 h)
        have hcross : (ends (edgeOfSet hwit S hS)).Crosses (T : Set V) := by
          rw [hend, Sym2.crosses_mk_iff]
          exact Or.inl ⟨hin, hbT⟩
        have hTw := (edgeOfSet_ends_spec hwit hT₀).2.1
        have hmem : edgeOfSet hwit S hS ∈ cutEdges ends I T := mem_cutEdges.mpr ⟨heI, hcross⟩
        rw [hTw.cutEdges_eq, mem_singleton] at hmem
        have heq := hwit.edge_inj hS hT₀ hSw (hmem ▸ hTw)
        exact False.elim (hST heq)
    · exact False.elim (Finset.disjoint_left.mp h3 haS hin)

/-- Lemma B (outer-end ancestry): for any `S ∈ ℒ₀` and `T ∈ augLaminar ℒ₀`, if `outerEnd S ∈ T`
then `laminarParent (augLaminar ℒ₀) S ⊆ T`. -/
theorem parent_subset_of_outerEnd_mem [Fintype V] [DecidableEq V]
    {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    {S T : Finset V} (hS : S ∈ ℒ₀) (hT : T ∈ augLaminar ℒ₀)
    (hout : outerEnd hwit S hS ∈ T) : laminarParent (augLaminar ℒ₀) S ⊆ T := by
  rcases mem_augLaminar.mp hT with rfl | hT₀
  · exact Finset.subset_univ _
  · obtain ⟨heI, hSw, _, hbS, hend⟩ := edgeOfSet_ends_spec hwit hS
    have hinT : innerEnd hwit S hS ∈ T := by
      by_contra hnot
      have hcross : (ends (edgeOfSet hwit S hS)).Crosses (T : Set V) := by
        rw [hend, Sym2.crosses_mk_iff]
        exact Or.inr ⟨hout, hnot⟩
      have hTw := (edgeOfSet_ends_spec hwit hT₀).2.1
      have hmem : edgeOfSet hwit S hS ∈ cutEdges ends I T := mem_cutEdges.mpr ⟨heI, hcross⟩
      rw [hTw.cutEdges_eq, mem_singleton] at hmem
      have heq := hwit.edge_inj hS hT₀ hSw (hmem ▸ hTw)
      exact hbS (heq ▸ hout)
    have hST_sub : S ⊆ T :=
      subset_of_innerEnd_mem hlam hwit hS (mem_augLaminar.mpr (Or.inr hT₀)) hinT
    have hST_lt : S ⊂ T :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hST_sub, fun heq ↦ hbS (heq ▸ hout)⟩
    have hSne : S.Nonempty := hℱ.nonempty_of_mem (hwit.subset hS)
    have hSnu : S ≠ Finset.univ := fun h ↦ hℱ.univ_notMem (h ▸ hwit.subset hS)
    have hpar := laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hSne hSnu
    exact hpar.2.2 T (mem_augLaminar.mpr (Or.inr hT₀)) hST_lt

/-- `outerEnd` of `S ∈ ℒ₀` belongs to `laminarParent (augLaminar ℒ₀) S \ S`. -/
theorem outerEnd_mem_parent_sdiff [Fintype V] [DecidableEq V]
    {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    {S : Finset V} (hS : S ∈ ℒ₀) :
    outerEnd hwit S hS ∈ laminarParent (augLaminar ℒ₀) S \ S := by
  obtain ⟨heI, hSw, haS, hbS, hend⟩ := edgeOfSet_ends_spec hwit hS
  refine mem_sdiff.mpr ⟨?_, hbS⟩
  have hSne : S.Nonempty := hℱ.nonempty_of_mem (hwit.subset hS)
  have hSnu : S ≠ Finset.univ := fun h ↦ hℱ.univ_notMem (h ▸ hwit.subset hS)
  obtain ⟨hPmem, hSP, _⟩ :=
    laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hSne hSnu
  rcases mem_augLaminar.mp hPmem with hPu | hP₀
  · rw [hPu]; exact mem_univ _
  · by_contra hbP
    have hcross :
        (ends (edgeOfSet hwit S hS)).Crosses (laminarParent (augLaminar ℒ₀) S : Set V) := by
      rw [hend, Sym2.crosses_mk_iff]
      exact Or.inl ⟨hSP.subset haS, hbP⟩
    have hPw := (edgeOfSet_ends_spec hwit hP₀).2.1
    have hmem : edgeOfSet hwit S hS ∈ cutEdges ends I (laminarParent (augLaminar ℒ₀) S) :=
      mem_cutEdges.mpr ⟨heI, hcross⟩
    rw [hPw.cutEdges_eq, mem_singleton] at hmem
    have heq := hwit.edge_inj hS hP₀ hSw (hmem ▸ hPw)
    exact (Finset.ssubset_iff_subset_ne.mp hSP).2 heq

/-- Edge weight formula for an edge covering at least one core of a pliable family:
endpoints cannot share a core, and $w(e) = \mathbf{1}_{x \in U} + \mathbf{1}_{y \in U} \in \{1, 2\}$
(`main.tex:410`). -/
theorem edgeWeight_eq_indicators [Fintype V] [DecidableEq V]
    {ends : E → Sym2 V} {ℱ : Finset (Finset V)} (hℱ : IsPliable ℱ)
    {e : E} {x y : V} (hend : ends e = s(x, y))
    (hcov : ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V)) :
    (∀ C ∈ cores ℱ, ¬ (x ∈ C ∧ y ∈ C)) ∧
    (x ∈ coreUnion ℱ ∨ y ∈ coreUnion ℱ) ∧
    edgeWeight ends (cores ℱ) e =
      (if x ∈ coreUnion ℱ then 1 else 0) + (if y ∈ coreUnion ℱ then 1 else 0) := by
  classical
  have hdisj := hℱ.cores_pairwise_disjoint
  have hnot_same : ∀ C ∈ cores ℱ, ¬ (x ∈ C ∧ y ∈ C) := by
    intro C hC ⟨hxC, hyC⟩
    obtain ⟨C₀, hC₀, hc₀⟩ := hcov
    rw [hend, Sym2.crosses_mk_iff] at hc₀
    simp only [Finset.mem_coe] at hc₀
    rcases hc₀ with ⟨hx₀, hy₀⟩ | ⟨hy₀, hx₀⟩
    · have hne : C ≠ C₀ := fun h ↦ hy₀ (h ▸ hyC)
      exact Finset.disjoint_left.mp (hdisj hC hC₀ hne) hxC hx₀
    · have hne : C ≠ C₀ := fun h ↦ hx₀ (h ▸ hxC)
      exact Finset.disjoint_left.mp (hdisj hC hC₀ hne) hyC hy₀
  have hmem_or : x ∈ coreUnion ℱ ∨ y ∈ coreUnion ℱ := by
    obtain ⟨C₀, hC₀, hc₀⟩ := hcov
    rw [hend, Sym2.crosses_mk_iff] at hc₀
    simp only [Finset.mem_coe] at hc₀
    rcases hc₀ with ⟨hx₀, _⟩ | ⟨hy₀, _⟩
    · exact Or.inl (mem_coreUnion.mpr ⟨C₀, hC₀, hx₀⟩)
    · exact Or.inr (mem_coreUnion.mpr ⟨C₀, hC₀, hy₀⟩)
  have hweight : edgeWeight ends (cores ℱ) e =
      (if x ∈ coreUnion ℱ then 1 else 0) + (if y ∈ coreUnion ℱ then 1 else 0) := by
    rw [edgeWeight_eq_sum]
    have hpt : ∀ C ∈ cores ℱ,
        (if (ends e).Crosses (C : Set V) then (1 : ℕ) else 0) =
        (if x ∈ C then 1 else 0) + (if y ∈ C then 1 else 0) := by
      intro C hC
      rw [hend, Sym2.crosses_mk_iff]
      simp only [Finset.mem_coe]
      have hns := hnot_same C hC
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · exact False.elim (hns ⟨hx, hy⟩)
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have hsum_ind : ∀ z : V, (∑ C ∈ cores ℱ, if z ∈ C then (1 : ℕ) else 0) =
        if z ∈ coreUnion ℱ then 1 else 0 := by
      intro z
      rw [← Finset.card_filter]
      by_cases hz : z ∈ coreUnion ℱ
      · obtain ⟨C₀, hC₀, hz₀⟩ := mem_coreUnion.mp hz
        have hfilt : (cores ℱ).filter (fun C ↦ z ∈ C) = {C₀} := by
          ext C
          rw [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hC, hzC⟩
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hC hC₀ hne) hzC hz₀
          · rintro rfl; exact ⟨hC₀, hz₀⟩
        simp [hfilt, hz]
      · have hfilt : (cores ℱ).filter (fun C ↦ z ∈ C) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro C hC hzC
          exact hz (mem_coreUnion.mpr ⟨C, hC, hzC⟩)
        simp [hfilt, hz]
    rw [hsum_ind x, hsum_ind y]
  exact ⟨hnot_same, hmem_or, hweight⟩

end WitnessEdges

section LemmaSi

/-- Lemma `l:Si` part 1 (`main.tex:548-550`): let `S_prev` be a child of a white set `S_curr ∈ ℒ`
and `C ∈ cores ℱ`. If `C ∩ S_prev` and `C \ S_prev` are both nonempty, then `S_curr ≠ univ`
(so `S_curr ∈ ℱ`) and `C` crosses both `S_prev` and `S_curr`. -/
theorem white_child_crosses [Fintype V] [DecidableEq V]
    {ℱ ℒ₀ : Finset (Finset V)} (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    {S_prev S_curr C : Finset V}
    (hSw : IsWhiteSet ℱ (augLaminar ℒ₀) S_curr)
    (hchild : S_prev ∈ laminarChildren (augLaminar ℒ₀) S_curr)
    (hC : C ∈ cores ℱ) (hinter : (C ∩ S_prev).Nonempty) (hdiff : (C \ S_prev).Nonempty) :
    S_curr ≠ Finset.univ ∧ S_curr ∈ ℱ ∧ C.Crosses S_prev ∧ C.Crosses S_curr := by
  have hlamA := hlam.of_augLaminar
  have huniv : Finset.univ ∈ augLaminar ℒ₀ := univ_mem_augLaminar ℒ₀
  have hCne := hℱ.nonempty_of_mem (cores_subset ℱ hC)
  obtain ⟨hSpmem, hSpnu, hSppar⟩ := mem_laminarChildren.mp hchild
  have hSp₀ : S_prev ∈ ℒ₀ := by
    rcases mem_augLaminar.mp hSpmem with h | h
    · exact False.elim (hSpnu h)
    · exact h
  have hSpℱ : S_prev ∈ ℱ := hsub hSp₀
  have hSpne : S_prev.Nonempty := hℱ.nonempty_of_mem hSpℱ
  have hSpSub : S_prev ⊂ S_curr :=
    hSppar ▸ (laminarParent_spec hlamA huniv hSpne hSpnu).2.1
  have hnotSub : ¬ C ⊆ S_curr := by
    intro hCsub
    have hOw := owner_ssubset_of_white hℱ hlamA huniv hSw hC hCsub
    have hOspec := owner_spec hlamA huniv hCne
    have hne_all : ∀ T ∈ augLaminar ℒ₀, T ≠ Finset.univ → T.Nonempty := by
      intro T hT hTnu
      rcases mem_augLaminar.mp hT with h | h
      · exact False.elim (hTnu h)
      · exact hℱ.nonempty_of_mem (hsub h)
    obtain ⟨ch, hch, hOch⟩ :=
      exists_child_superset hlamA huniv hne_all (isWhiteSet_iff.mp hSw).1 hOspec.1 hOw
    have hCch : C ⊆ ch := hOspec.2.1.trans hOch
    have hne_ch : ch ≠ S_prev := by
      intro heq
      rw [heq] at hCch
      exact (Finset.sdiff_nonempty.mp hdiff) hCch
    obtain ⟨hchMem, hchNu, hchPar⟩ := mem_laminarChildren.mp hch
    have hnod := hlamA.nestedOrDisjoint hchMem hSpmem
    rw [Finset.nestedOrDisjoint_def] at hnod
    rcases hnod with h1 | h2 | h3
    · have hlt : ch ⊂ S_prev := Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne_ch⟩
      have hch_ne := hne_all ch hchMem hchNu
      have hle := (laminarParent_spec hlamA huniv hch_ne hchNu).2.2 S_prev hSpmem hlt
      rw [hchPar] at hle
      exact (Finset.ssubset_iff_subset_ne.mp hSpSub).2 (Finset.Subset.antisymm hSpSub.subset hle)
    · have hlt : S_prev ⊂ ch := Finset.ssubset_iff_subset_ne.mpr ⟨h2, Ne.symm hne_ch⟩
      have hle := (laminarParent_spec hlamA huniv hSpne hSpnu).2.2 ch hchMem hlt
      rw [hSppar] at hle
      have hchSub : ch ⊂ S_curr :=
        hchPar ▸ (laminarParent_spec hlamA huniv (hne_all ch hchMem hchNu) hchNu).2.1
      exact (Finset.ssubset_iff_subset_ne.mp hchSub).2 (Finset.Subset.antisymm hchSub.subset hle)
    · obtain ⟨v, hv⟩ := hinter
      exact Finset.disjoint_left.mp h3 (hCch (mem_inter.mp hv).1) (mem_inter.mp hv).2
  have hScnu : S_curr ≠ Finset.univ := fun h ↦ hnotSub (h ▸ Finset.subset_univ C)
  have hScℱ : S_curr ∈ ℱ := by
    rcases mem_augLaminar.mp (isWhiteSet_iff.mp hSw).1 with h | h
    · exact False.elim (hScnu h)
    · exact hsub h
  have hcross1 : C.Crosses S_prev := by
    rcases hℱ.core_subset_or_crosses hSpℱ hC hinter with hsub1 | hcr1
    · exact False.elim ((Finset.sdiff_nonempty.mp hdiff) hsub1)
    · exact hcr1.1
  have hinter2 : (C ∩ S_curr).Nonempty := by
    obtain ⟨v, hv⟩ := hinter
    exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, hSpSub.subset (mem_inter.mp hv).2⟩⟩
  have hcross2 : C.Crosses S_curr := by
    rcases hℱ.core_subset_or_crosses hScℱ hC hinter2 with hsub2 | hcr2
    · exact False.elim (hnotSub hsub2)
    · exact hcr2.1
  exact ⟨hScnu, hScℱ, hcross1, hcross2⟩

/-- Lemma `l:Si` part 2 (`main.tex:551-562`): if `S_prev` is the unique child of a white set
`S_curr ∈ ℒ` in a $\gamma$-pliable family and `C ∈ cores ℱ` has both `C ∩ S_prev` and
`C \ S_prev` nonempty, then $S_{\mathrm{curr}} \setminus S_{\mathrm{prev}} \subseteq C$. -/
theorem white_uniqueChild_sdiff_subset [Fintype V] [DecidableEq V]
    {ℱ ℒ₀ : Finset (Finset V)} (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    {S_prev S_curr C : Finset V}
    (hSw : IsWhiteSet ℱ (augLaminar ℒ₀) S_curr)
    (huniq : laminarChildren (augLaminar ℒ₀) S_curr = {S_prev})
    (hC : C ∈ cores ℱ) (hinter : (C ∩ S_prev).Nonempty) (hdiff : (C \ S_prev).Nonempty) :
    S_curr \ S_prev ⊆ C := by
  have hchild : S_prev ∈ laminarChildren (augLaminar ℒ₀) S_curr := huniq.symm ▸ mem_singleton_self _
  obtain ⟨_, hScℱ, hcr1, hcr2⟩ :=
    white_child_crosses hℱ.pliable hlam hsub hSw hchild hC hinter hdiff
  obtain ⟨hSpmem, hSpnu, hSppar⟩ := mem_laminarChildren.mp hchild
  have hSp₀ : S_prev ∈ ℒ₀ := by
    rcases mem_augLaminar.mp hSpmem with h | h
    · exact False.elim (hSpnu h)
    · exact h
  have hSpℱ : S_prev ∈ ℱ := hsub hSp₀
  have hSpSub : S_prev ⊂ S_curr :=
    hSppar ▸ (laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
      (hℱ.pliable.nonempty_of_mem hSpℱ) hSpnu).2.1
  rcases hℱ.propertyGamma_self hSpℱ hScℱ hSpSub hC hcr1 hcr2 with hDemp | hDℱ
  · intro x hx
    obtain ⟨hxSc, hxSp⟩ := mem_sdiff.mp hx
    by_contra hxC
    have hxD : x ∈ S_curr \ (S_prev ∪ C) :=
      mem_sdiff.mpr ⟨hxSc, fun h ↦ (mem_union.mp h).elim hxSp hxC⟩
    rw [hDemp] at hxD
    exact Finset.notMem_empty x hxD
  · exfalso
    obtain ⟨C', hC', hC'D⟩ := exists_core_subset hDℱ
    have hC'Sc : C' ⊆ S_curr := hC'D.trans sdiff_subset
    have hOw := owner_ssubset_of_white hℱ.pliable hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
      hSw hC' hC'Sc
    have hC'ne := hℱ.pliable.nonempty_of_mem (cores_subset ℱ hC')
    have hOspec := owner_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hC'ne
    have hne_all : ∀ T ∈ augLaminar ℒ₀, T ≠ Finset.univ → T.Nonempty := by
      intro T hT hTnu
      rcases mem_augLaminar.mp hT with h | h
      · exact False.elim (hTnu h)
      · exact hℱ.pliable.nonempty_of_mem (hsub h)
    obtain ⟨ch, hch, hOch⟩ :=
      exists_child_superset hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hne_all
        (isWhiteSet_iff.mp hSw).1 hOspec.1 hOw
    rw [huniq, mem_singleton] at hch
    rw [hch] at hOch
    obtain ⟨v, hvC'⟩ := hC'ne
    have hvSp : v ∈ S_prev := hOch (hOspec.2.1 hvC')
    have hvD : v ∈ S_curr \ (S_prev ∪ C) := hC'D hvC'
    exact (mem_sdiff.mp hvD).2 (mem_union.mpr (Or.inl hvSp))

end LemmaSi

end Papers.arxiv_2504_03910
