module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bonnie Jacob, "Well-failed graphs",
   arXiv:2501.19357, https://arxiv.org/abs/2501.19357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19357.Basic

import PaperLib.Combinatorics.FailedZeroForcing.Families
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Star Centers and Irrelevant Vertices

Formalization of iterated star removals, star centers ($B_0, B_1, \dots$), and fort-irrelevant,
zero-forcing-irrelevant, and failed-zero-forcing-irrelevant vertices from Definition 1.8 and
Section 2 of Bonnie C. Jacob, *Well-failed graphs* (`arXiv:2501.19357v1`), proved under standard
Lean axioms (`notes_on_well_failed_15.tex`, lines 136–139 and 194–261):

- **Definition 1.8** (lines 136–139): `starRemovalSet`, `starRemove`, `IsStarCenterAt`,
  `IsStarCenter`, and isomorphism invariance (`starRemoveIso`, `isStarCenterAt_iff_of_iso`,
  `isStarCenter_iff_of_iso`).
- **Irrelevant vertices & covers**: `IsFortIrrelevant`, `IsZeroForcingIrrelevant`,
  `IsFailedZeroForcingIrrelevant`, `IsCover`, `IsMinimalCover`.
- **Lemma 2.1** (`\label{lem:minimalzfsintersectminimalfort}`, lines 199–201):
  `IsMinimalZeroForcingSet.inter_isMinimalFort_nonempty`.
- **Proposition 2.2** (`\label{prop:minimalzfsisminimalcover}`, lines 205–213):
  `isMinimalZeroForcingSet_iff_isMinimalCover_isMinimalFort`.
- **Lemma 2.3** (`\label{lem:inminimalfortinzfs}`, lines 217–225):
  `IsMinimalFort.exists_isMinimalZeroForcingSet_mem`.
- **Theorem 2.4** (`\label{thm:antifortimpliesirrelevant}`, lines 228–234):
  `isFortIrrelevant_iff_isZeroForcingIrrelevant`.
- **Corollary 2.6** (`\label{cor:starcenter}`, lines 242–244): `HasDoublePendant.isFortIrrelevant`
  for finite graphs, `IsAcyclic.isFortIrrelevant_of_isStarCenter` for finite acyclic graphs, and
  the 9-vertex triangle counterexample `not_isFortIrrelevant_starCenter_counterexample` for $B_1$.
- **Proposition 2.7 & Corollary 2.8** (`\label{cor:fzfirrelevant}`, lines 247–258):
  `forall_isMinimalFort_mem_iff_forall_isFort_mem`,
  `isFailedZeroForcingIrrelevant_iff_forall_isMinimalFort_mem`,
  `forall_isMinimalFort_mem_iff_exists_iso_pathGraph`, and
  `isFailedZeroForcingIrrelevant_iff_exists_iso_pathGraph`.

## Formalization Notes

- **Corollary 2.6 (`\label{cor:starcenter}`, `arXiv:2501.19357v1`, `notes_on_well_failed_15.tex`,
  lines 242–244)**: The preprint omits an acyclicity hypothesis when asserting that every star
  center in any graph $G$ is fort-irrelevant. For $B_0$, irrelevance holds in every finite graph
  (`HasDoublePendant.isFortIrrelevant`); for $B_k$ ($k \ge 1$), it holds in every finite acyclic
  graph (`IsAcyclic.isFortIrrelevant_of_isStarCenter`) but fails on the 9-vertex graph on `Fin 9`
  with edges `0-1, 2-1, 3-4, 5-4, 1-6, 1-7, 6-7, 4-8, 4-7, 8-7`, where $B_0 = \{1, 4\}$,
  `starRemove G` $\cong P_3$ (`6-7-8`), and $7 \in B_1$, while `{2, 3, 5, 7}` is a minimal zero
  forcing set containing `7` (`not_isZeroForcingIrrelevant_starCenter_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2501_19357

open SimpleGraph

/-! ### 1. Star Removal and Star Centers -/

section StarCenters

/-- The **star-removal surviving vertex set** of `G`: the complement of the union of closed
leaf neighborhoods `insert v (G.leafNeighbors v)` over all vertices `v` having a double pendant. -/
def starRemovalSet {V : Type*} (G : SimpleGraph V) : Set V :=
  (⋃ v ∈ {v | HasDoublePendant G v}, insert v (G.leafNeighbors v))ᶜ

lemma starRemovalSet_def {V : Type*} (G : SimpleGraph V) :
    starRemovalSet G = (⋃ v ∈ {v | HasDoublePendant G v}, insert v (G.leafNeighbors v))ᶜ := rfl

@[simp, grind =]
lemma mem_starRemovalSet_iff {V : Type*} {G : SimpleGraph V} {x : V} :
    x ∈ starRemovalSet G ↔ ∀ v, HasDoublePendant G v → x ≠ v ∧ x ∉ G.leafNeighbors v := by
  simp [starRemovalSet_def, not_or]

/-- The graph obtained from `G` by simultaneous star removals for all vertices with a double
pendant (`G_1` in the iterated star-removal sequence). -/
def starRemove {V : Type*} (G : SimpleGraph V) : SimpleGraph (starRemovalSet G) :=
  G.induce (starRemovalSet G)

lemma starRemove_def {V : Type*} (G : SimpleGraph V) :
    starRemove G = G.induce (starRemovalSet G) := rfl

@[simp, grind =]
lemma starRemove_adj {V : Type*} {G : SimpleGraph V} {x y : starRemovalSet G} :
    (starRemove G).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Graph isomorphisms preserve and reflect membership in `starRemovalSet`. -/
theorem mem_starRemovalSet_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : V) : x ∈ starRemovalSet G ↔ e x ∈ starRemovalSet H := by
  simp only [mem_starRemovalSet_iff]
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := e.surjective w
    have hx := h v ((hasDoublePendant_iff_of_iso e v).mpr hw)
    refine ⟨e.injective.ne hx.1, fun hmem ↦ hx.2 ?_⟩
    rwa [← e.image_leafNeighbors v, e.injective.mem_set_image] at hmem
  · have hex := h (e v) ((hasDoublePendant_iff_of_iso e v).mp hv)
    refine ⟨fun hxv ↦ hex.1 (congrArg e hxv), fun hmem ↦ hex.2 ?_⟩
    rw [← e.image_leafNeighbors v]; exact Set.mem_image_of_mem e hmem

/-- Graph isomorphisms induce isomorphisms between `starRemove G` and `starRemove H`. -/
def starRemoveIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    starRemove G ≃g starRemove H where
  toFun x := ⟨e x.1, (mem_starRemovalSet_iff_of_iso e x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (mem_starRemovalSet_iff_of_iso e.symm y.1).mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_rel_iff'

@[simp]
lemma starRemoveIso_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : starRemovalSet G) : (starRemoveIso e x).1 = e x.1 := rfl

/-- Membership of `v` in the `k`-th star-center layer `B_k` of `G`: `B_0` consists of vertices
having a double pendant, and `B_{k+1}` consists of vertices surviving star removal that lie in
the `k`-th star-center layer of `starRemove G`. -/
def IsStarCenterAt {V : Type*} (G : SimpleGraph V) : ℕ → V → Prop
  | 0, v => HasDoublePendant G v
  | k + 1, v => ∃ hv : v ∈ starRemovalSet G, IsStarCenterAt (starRemove G) k ⟨v, hv⟩

@[simp, grind =]
lemma isStarCenterAt_zero_iff {V : Type*} {G : SimpleGraph V} {v : V} :
    IsStarCenterAt G 0 v ↔ HasDoublePendant G v := Iff.rfl

@[simp, grind =]
lemma isStarCenterAt_succ_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V} :
    IsStarCenterAt G (k + 1) v ↔
      ∃ hv : v ∈ starRemovalSet G, IsStarCenterAt (starRemove G) k ⟨v, hv⟩ := Iff.rfl

lemma HasDoublePendant.isStarCenterAt_zero {V : Type*} {G : SimpleGraph V} {v : V}
    (h : HasDoublePendant G v) : IsStarCenterAt G 0 v := h

/-- Graph isomorphisms preserve and reflect `IsStarCenterAt` at every level `k`. -/
theorem isStarCenterAt_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (v : V) : IsStarCenterAt G k v ↔ IsStarCenterAt H k (e v) := by
  induction k generalizing V W G H with
  | zero => exact hasDoublePendant_iff_of_iso e v
  | succ k ih =>
    simp only [isStarCenterAt_succ_iff]
    refine ⟨fun ⟨hv, hk⟩ ↦ ⟨(mem_starRemovalSet_iff_of_iso e v).mp hv,
      (ih (starRemoveIso e) ⟨v, hv⟩).mp hk⟩, fun ⟨hw, hk⟩ ↦ ?_⟩
    have hv : v ∈ starRemovalSet G := (mem_starRemovalSet_iff_of_iso e v).mpr hw
    exact ⟨hv, (ih (starRemoveIso e) ⟨v, hv⟩).mpr hk⟩

/-- A vertex `v` is a **star center** of `G` if `v ∈ B_k` for some `k : ℕ`. -/
def IsStarCenter {V : Type*} (G : SimpleGraph V) (v : V) : Prop := ∃ k, IsStarCenterAt G k v

lemma isStarCenter_def {V : Type*} (G : SimpleGraph V) (v : V) :
    IsStarCenter G v = ∃ k, IsStarCenterAt G k v := rfl

@[simp, grind =]
lemma isStarCenter_iff {V : Type*} {G : SimpleGraph V} {v : V} :
    IsStarCenter G v ↔ ∃ k, IsStarCenterAt G k v := Iff.rfl

lemma HasDoublePendant.isStarCenter {V : Type*} {G : SimpleGraph V} {v : V}
    (h : HasDoublePendant G v) : IsStarCenter G v := ⟨0, h⟩

/-- Graph isomorphisms preserve and reflect star centers. -/
theorem isStarCenter_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : IsStarCenter G v ↔ IsStarCenter H (e v) :=
  exists_congr fun k ↦ isStarCenterAt_iff_of_iso e k v

end StarCenters

/-! ### 2. Irrelevant Vertices and Covers of Set Families -/

section IrrelevantDefs

variable {V W : Type*}

private lemma image_symm_image_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : Set W) : e '' (e.symm '' T) = T := by
  ext x; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

/-- A vertex `v` is **fort-irrelevant** in `G` if `v` belongs to no minimal fort of `G`. -/
def IsFortIrrelevant (G : SimpleGraph V) (v : V) : Prop := ∀ W, IsMinimalFort G W → v ∉ W

lemma isFortIrrelevant_def (G : SimpleGraph V) (v : V) :
    IsFortIrrelevant G v = ∀ W, IsMinimalFort G W → v ∉ W := rfl

@[simp, grind =]
lemma isFortIrrelevant_iff {G : SimpleGraph V} {v : V} :
    IsFortIrrelevant G v ↔ ∀ W, IsMinimalFort G W → v ∉ W := Iff.rfl

/-- Graph isomorphisms preserve and reflect fort-irrelevant vertices. -/
theorem isFortIrrelevant_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : IsFortIrrelevant G v ↔ IsFortIrrelevant H (e v) :=
  ⟨fun hv U hU hev ↦ hv (e.symm '' U) ((isMinimalFort_image_iff_of_iso e _).mp
    (by rwa [image_symm_image_eq])) ⟨e v, hev, e.symm_apply_apply v⟩,
   fun hev U hU hvU ↦ hev (e '' U) ((isMinimalFort_image_iff_of_iso e U).mpr hU)
    (Set.mem_image_of_mem e hvU)⟩

/-- A vertex `v` is **zero-forcing-irrelevant** in `G` if `v` belongs to no minimal zero forcing
set of `G`. -/
def IsZeroForcingIrrelevant (G : SimpleGraph V) (v : V) : Prop :=
  ∀ S, G.IsMinimalZeroForcingSet S → v ∉ S

lemma isZeroForcingIrrelevant_def (G : SimpleGraph V) (v : V) :
    IsZeroForcingIrrelevant G v = ∀ S, G.IsMinimalZeroForcingSet S → v ∉ S := rfl

@[simp, grind =]
lemma isZeroForcingIrrelevant_iff {G : SimpleGraph V} {v : V} :
    IsZeroForcingIrrelevant G v ↔ ∀ S, G.IsMinimalZeroForcingSet S → v ∉ S := Iff.rfl

/-- Graph isomorphisms preserve and reflect zero-forcing-irrelevant vertices. -/
theorem isZeroForcingIrrelevant_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : IsZeroForcingIrrelevant G v ↔ IsZeroForcingIrrelevant H (e v) :=
  ⟨fun hv T hT hev ↦ hv (e.symm '' T) ((e.isMinimalZeroForcingSet_image_iff _).mp
    (by rwa [image_symm_image_eq])) ⟨e v, hev, e.symm_apply_apply v⟩,
   fun hev S hS hvS ↦ hev (e '' S) ((e.isMinimalZeroForcingSet_image_iff S).mpr hS)
    (Set.mem_image_of_mem e hvS)⟩

/-- A vertex `v` is **failed-zero-forcing-irrelevant** in `G` if `v` belongs to no maximal failed
zero forcing set of `G`. -/
def IsFailedZeroForcingIrrelevant (G : SimpleGraph V) (v : V) : Prop :=
  ∀ S, G.IsMaximalFailedZeroForcingSet S → v ∉ S

lemma isFailedZeroForcingIrrelevant_def (G : SimpleGraph V) (v : V) :
    IsFailedZeroForcingIrrelevant G v = ∀ S, G.IsMaximalFailedZeroForcingSet S → v ∉ S := rfl

@[simp, grind =]
lemma isFailedZeroForcingIrrelevant_iff {G : SimpleGraph V} {v : V} :
    IsFailedZeroForcingIrrelevant G v ↔ ∀ S, G.IsMaximalFailedZeroForcingSet S → v ∉ S := Iff.rfl

/-- Graph isomorphisms preserve and reflect failed-zero-forcing-irrelevant vertices. -/
theorem isFailedZeroForcingIrrelevant_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    IsFailedZeroForcingIrrelevant G v ↔ IsFailedZeroForcingIrrelevant H (e v) :=
  ⟨fun hv T hT hev ↦ hv (e.symm '' T) ((e.isMaximalFailedZeroForcingSet_image_iff _).mp
    (by rwa [image_symm_image_eq])) ⟨e v, hev, e.symm_apply_apply v⟩,
   fun hev S hS hvS ↦ hev (e '' S) ((e.isMaximalFailedZeroForcingSet_image_iff S).mpr hS)
    (Set.mem_image_of_mem e hvS)⟩

/-- A vertex set `C` is a **cover** (hitting set) of a family `ℬ : Set (Set V)` if `C ∩ W` is
nonempty for every `W ∈ ℬ`. -/
def IsCover (ℬ : Set (Set V)) (C : Set V) : Prop := ∀ W ∈ ℬ, (C ∩ W).Nonempty

lemma isCover_def (ℬ : Set (Set V)) (C : Set V) :
    IsCover ℬ C = ∀ W ∈ ℬ, (C ∩ W).Nonempty := rfl

@[simp, grind =]
lemma isCover_iff {ℬ : Set (Set V)} {C : Set V} :
    IsCover ℬ C ↔ ∀ W ∈ ℬ, (C ∩ W).Nonempty := Iff.rfl

lemma IsCover.mono {ℬ : Set (Set V)} {C C' : Set V} (hC : IsCover ℬ C) (hCC' : C ⊆ C') :
    IsCover ℬ C' := fun W hW ↦ (hC W hW).mono (Set.inter_subset_inter_left W hCC')

/-- A vertex set `C` is a **minimal cover** of a family `ℬ : Set (Set V)` if `C` is a cover of `ℬ`
and no strict subset `C' ⊂ C` is a cover of `ℬ`. -/
def IsMinimalCover (ℬ : Set (Set V)) (C : Set V) : Prop :=
  IsCover ℬ C ∧ ∀ C', C' ⊂ C → ¬ IsCover ℬ C'

lemma isMinimalCover_def (ℬ : Set (Set V)) (C : Set V) :
    IsMinimalCover ℬ C = (IsCover ℬ C ∧ ∀ C', C' ⊂ C → ¬ IsCover ℬ C') := rfl

@[simp, grind =]
lemma isMinimalCover_iff {ℬ : Set (Set V)} {C : Set V} :
    IsMinimalCover ℬ C ↔ IsCover ℬ C ∧ ∀ C', C' ⊂ C → ¬ IsCover ℬ C' := Iff.rfl

/-- Single-vertex removal characterization of minimal covers. -/
theorem isMinimalCover_iff_sdiff_singleton (ℬ : Set (Set V)) (C : Set V) :
    IsMinimalCover ℬ C ↔ IsCover ℬ C ∧ ∀ v ∈ C, ¬ IsCover ℬ (C \ {v}) := by
  refine ⟨fun ⟨hC, hmin⟩ ↦ ⟨hC, fun v hv ↦ hmin (C \ {v}) (Set.sdiff_singleton_ssubset.mpr hv)⟩,
    fun ⟨hC, hrem⟩ ↦ ⟨hC, fun C' hC' hcov ↦ ?_⟩⟩
  obtain ⟨v, hvC, hvC'⟩ := Set.exists_of_ssubset hC'
  exact hrem v hvC (hcov.mono (Set.subset_sdiff_singleton hC'.subset hvC'))

/-- Every cover on a finite vertex type contains a minimal cover. -/
theorem IsCover.exists_subset_isMinimalCover [Finite V] {ℬ : Set (Set V)} {C : Set V}
    (hC : IsCover ℬ C) : ∃ C' ⊆ C, IsMinimalCover ℬ C' := by
  obtain ⟨C', hC'C, hC', hcard⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ C' ⊆ C, IsCover ℬ C' ∧ C'.ncard = k}) ⟨C.ncard, C, Set.Subset.rfl, hC, rfl⟩
  refine ⟨C', hC'C, hC', fun U hU hcov ↦ ?_⟩
  exact absurd (hcard ▸ Nat.sInf_le ⟨U, hU.subset.trans hC'C, hcov, rfl⟩)
    (not_le_of_gt (Set.ncard_lt_ncard hU (Set.toFinite C')))

end IrrelevantDefs

/-! ### 3. Minimal Zero Forcing Sets, Minimal Forts, and Irrelevance Equivalence -/

section MinimalFortCovers

variable {V : Type*}

/-- Every zero forcing set of `G` intersects every fort of `G`. -/
theorem IsZeroForcingSet.inter_isFort_nonempty {G : SimpleGraph V} {S W : Set V}
    (hS : G.IsZeroForcingSet S) (hW : IsFort G W) : (S ∩ W).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]; intro hdisj
  have hsub : S ⊆ Wᶜ := fun x hx hxW ↦ by have : x ∈ (∅ : Set V) := hdisj ▸ ⟨hx, hxW⟩; exact this
  exact (isFort_iff_isProperStalledZeroForcingSet_compl.mp hW).isFailedZeroForcingSet (hS.mono hsub)

/-- Every minimal zero forcing set of `G` intersects every minimal fort of `G`. -/
theorem IsMinimalZeroForcingSet.inter_isMinimalFort_nonempty {G : SimpleGraph V} {S W : Set V}
    (hS : G.IsMinimalZeroForcingSet S) (hW : IsMinimalFort G W) : (S ∩ W).Nonempty :=
  IsZeroForcingSet.inter_isFort_nonempty hS.1 hW.isFort

/-- On a finite graph, `S` is a zero forcing set if and only if `S` covers the family of all
minimal forts of `G`. -/
theorem isZeroForcingSet_iff_isCover_isMinimalFort [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.IsZeroForcingSet S ↔ IsCover {W : Set V | IsMinimalFort G W} S := by
  refine ⟨fun hS W hW ↦ IsZeroForcingSet.inter_isFort_nonempty hS hW.isFort, fun hcov ↦ ?_⟩
  rw [isZeroForcingSet_iff]; by_contra hne
  obtain ⟨W, hWsub, hW⟩ :=
    (isProperStalledZeroForcingSet_iff_isFort_compl.mp
      ⟨hne, G.isStalledZeroForcingSet_zeroForcingClosure S⟩).exists_subset_isMinimalFort
  obtain ⟨x, hxS, hxW⟩ := hcov W hW
  exact hWsub hxW (G.subset_zeroForcingClosure S hxS)

/-- On a finite graph, `S` is a minimal zero forcing set of `G` if and only if `S` is a minimal
cover of the family of minimal forts of `G`. -/
theorem isMinimalZeroForcingSet_iff_isMinimalCover_isMinimalFort [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalZeroForcingSet S ↔ IsMinimalCover {W : Set V | IsMinimalFort G W} S := by
  rw [isMinimalZeroForcingSet_iff, isMinimalCover_iff, isZeroForcingSet_iff_isCover_isMinimalFort]
  exact and_congr_right fun _ ↦
    forall₂_congr fun S' _ ↦ not_congr (isZeroForcingSet_iff_isCover_isMinimalFort G S')

/-- Every vertex belonging to a minimal fort of a finite graph belongs to at least one minimal
zero forcing set. -/
theorem IsMinimalFort.exists_isMinimalZeroForcingSet_mem [Finite V] {G : SimpleGraph V}
    {W : Set V} (hW : IsMinimalFort G W) {v : V} (hv : v ∈ W) :
    ∃ S, G.IsMinimalZeroForcingSet S ∧ v ∈ S := by
  let ℬ₀ : Set (Set V) := {U ∈ {U : Set V | IsMinimalFort G U} | v ∉ U}
  have hcov₀ : IsCover ℬ₀ {w | ∃ U ∈ ℬ₀, w ∈ U \ W} := by
    rintro U ⟨hU, hvU⟩
    obtain ⟨w, hwU, hwW⟩ := Set.not_subset.mp fun hsub ↦
      hW.2 U ⟨hsub, fun hWU ↦ hvU (hWU hv)⟩ hU.isFort
    exact ⟨w, ⟨U, ⟨hU, hvU⟩, hwU, hwW⟩, hwU⟩
  obtain ⟨X, hXC₀, hXmin⟩ := hcov₀.exists_subset_isMinimalCover
  have hXdisjW : Disjoint X W := Set.disjoint_left.mpr fun x hxX hxW ↦ by
    obtain ⟨_, _, _, hxnotW⟩ := hXC₀ hxX; exact hxnotW hxW
  refine ⟨insert v X, (isMinimalZeroForcingSet_iff_isMinimalCover_isMinimalFort G _).mpr
    ⟨fun U hU ↦ ?_, fun S' hS' hcovS' ↦ ?_⟩, Set.mem_insert v X⟩
  · by_cases hvU : v ∈ U
    · exact ⟨v, Set.mem_insert v X, hvU⟩
    · exact (hXmin.1 U ⟨hU, hvU⟩).mono (Set.inter_subset_inter_left U (Set.subset_insert v X))
  · obtain ⟨w, hwS', hwW⟩ := hcovS' W hW
    have hvS' : v ∈ S' :=
      ((hS'.subset hwS').resolve_right fun hwX ↦ Set.disjoint_left.mp hXdisjW hwX hwW) ▸ hwS'
    refine hXmin.2 (S' \ {v})
      ⟨fun x ⟨hxS', hxv⟩ ↦ (hS'.subset hxS').resolve_left hxv,
        fun hXsub ↦ hS'.not_subset (Set.insert_subset hvS' (hXsub.trans Set.sdiff_subset))⟩
      fun U ⟨hU, hvU⟩ ↦ ?_
    obtain ⟨u, huS', huU⟩ := hcovS' U hU
    exact ⟨u, ⟨huS', fun huv ↦ hvU (huv ▸ huU)⟩, huU⟩

/-- On a finite graph, a vertex is fort-irrelevant if and only if it is
zero-forcing-irrelevant. -/
theorem isFortIrrelevant_iff_isZeroForcingIrrelevant [Finite V] (G : SimpleGraph V) (v : V) :
    IsFortIrrelevant G v ↔ IsZeroForcingIrrelevant G v := by
  refine ⟨fun hv S hS hvS ↦ ?_, fun hv W hW hvW ↦ ?_⟩
  · have hmin := (isMinimalZeroForcingSet_iff_isMinimalCover_isMinimalFort G S).mp hS
    have hnotcov := ((isMinimalCover_iff_sdiff_singleton _ S).mp hmin).2 v hvS
    rw [isCover_iff] at hnotcov; push Not at hnotcov
    obtain ⟨W, hW, hdisj⟩ := hnotcov
    obtain ⟨x, hxS, hxW⟩ := IsMinimalZeroForcingSet.inter_isMinimalFort_nonempty hS hW
    by_cases hxv : x = v
    · exact hv W hW (hxv ▸ hxW)
    · have hxmem : x ∈ (S \ {v}) ∩ W := ⟨⟨hxS, hxv⟩, hxW⟩; rw [hdisj] at hxmem; exact hxmem
  · obtain ⟨S, hS, hvS⟩ := hW.exists_isMinimalZeroForcingSet_mem hvW; exact hv S hS hvS

end MinimalFortCovers

/-! ### 4. Star Centers Are Irrelevant -/

section StarCenterIrrelevance

/-- Every vertex having a double pendant in a graph is zero-forcing-irrelevant. -/
theorem HasDoublePendant.isZeroForcingIrrelevant {V : Type*} {G : SimpleGraph V}
    {v : V} (hv : HasDoublePendant G v) : IsZeroForcingIrrelevant G v := by
  intro S hS hvS
  obtain ⟨a, b, hab, ha, hb⟩ := hv
  have hdp : AreDoublePendants G a b := ⟨hab, ha.2, hb.2, v, ha.1, hb.1⟩
  obtain ⟨x, hxS, hxab⟩ :=
    IsMinimalZeroForcingSet.inter_isMinimalFort_nonempty hS hdp.isMinimalFort_pair
  have hx : x ∈ G.leafNeighbors v := hxab.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)
  have hzf : G.ZeroForces (S \ {v}) x v :=
    ⟨⟨hxS, G.ne_of_adj hx.1.symm⟩, fun h ↦ h.2 rfl, hx.1.symm,
      fun w hxw _ ↦ IsLeaf.eq_of_adj hx.2 hxw hx.1.symm⟩
  have hS' : G.IsZeroForcingSet (S \ {v}) := by
    rw [← isZeroForcingSet_insert_iff_of_zeroForces hzf, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem hvS]
    exact hS.1
  exact ((isMinimalZeroForcingSet_iff_sdiff_singleton G S).mp hS).2 v hvS hS'

/-- Every vertex having a double pendant in a finite graph is fort-irrelevant. -/
theorem HasDoublePendant.isFortIrrelevant {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} (hv : HasDoublePendant G v) : IsFortIrrelevant G v :=
  (isFortIrrelevant_iff_isZeroForcingIrrelevant G v).mpr hv.isZeroForcingIrrelevant

private lemma HasDoublePendant.mem_of_isStalled_of_insert_isZeroForcingSet {V : Type*}
    {G : SimpleGraph V} {C : Set V} (hC : G.IsStalledZeroForcingSet C) {u v : V}
    (hu : HasDoublePendant G u) (hv_not_leaf : v ∉ G.leafNeighbors u)
    (hins : G.IsZeroForcingSet (insert v C)) : u ∈ C := by
  obtain ⟨a, b, hab, ha, hb⟩ := hu
  have hdp : AreDoublePendants G a b := ⟨hab, ha.2, hb.2, u, ha.1, hb.1⟩
  obtain ⟨x, hxins, hxab⟩ :=
    IsZeroForcingSet.inter_isFort_nonempty hins hdp.isMinimalFort_pair.isFort
  have hx : x ∈ G.leafNeighbors u := hxab.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)
  have hxC : x ∈ C := hxins.resolve_left fun hxv ↦ hv_not_leaf (hxv ▸ hx)
  by_contra huC
  exact huC (hC ▸ (G.mem_zeroForcingStep C u).mpr (Or.inr ⟨x, hxC, huC, hx.1.symm,
    fun w hxw _ ↦ IsLeaf.eq_of_adj hx.2 hxw hx.1.symm⟩))

private lemma IsStalledZeroForcingSet.starRemove {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hC : G.IsStalledZeroForcingSet C) (hB₀ : ∀ u, HasDoublePendant G u → u ∈ C) :
    (starRemove G).IsStalledZeroForcingSet {x : starRemovalSet G | x.1 ∈ C} := by
  rw [isStalledZeroForcingSet_iff_forall_not_zeroForces]
  rintro x y ⟨hxC, hyC, hxy, huniq⟩
  rcases (G.isStalledZeroForcingSet_iff_two_uncolored_neighbors C).mp hC x.1 hxC with
    hall | ⟨w₁, w₂, hne, hw₁C, hw₂C, hxw₁, hxw₂⟩
  · exact hyC (hall y.1 hxy)
  · have hsurv : ∀ w, G.Adj x.1 w → w ∉ C → w ∈ starRemovalSet G := by
      intro w hxw hwC; rw [mem_starRemovalSet_iff]; intro u hu
      exact ⟨fun hwu ↦ hwC (hwu ▸ hB₀ u hu), fun hwℓ ↦ ((mem_starRemovalSet_iff.mp x.2) u hu).1
        (IsLeaf.eq_of_adj hwℓ.2 hxw.symm hwℓ.1.symm)⟩
    exact hne (congrArg Subtype.val ((huniq ⟨w₁, hsurv w₁ hxw₁ hw₁C⟩ hxw₁ hw₁C).trans
      (huniq ⟨w₂, hsurv w₂ hxw₂ hw₂C⟩ hxw₂ hw₂C).symm))

private def complBranch {V : Type*} (G : SimpleGraph V) (u z : V) (huz : G.Adj u z) : Set V :=
  Subtype.val '' {w : ({u}ᶜ : Set V) |
    (G.induce ({u}ᶜ : Set V)).Reachable ⟨z, (G.ne_of_adj huz).symm⟩ w}

private lemma IsAcyclic.not_reachable_induce_compl_singleton {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b) :
    ¬ (G.induce ({v}ᶜ : Set V)).Reachable
      ⟨a, (G.ne_of_adj hva).symm⟩ ⟨b, (G.ne_of_adj hvb).symm⟩ := by
  classical
  rintro ⟨p⟩
  let q : G.Walk a b := p.toPath.val.map (Embedding.induce ({v}ᶜ : Set V) (G := G)).toHom
  have hv_not_q : v ∉ q.support := by
    intro hmem; obtain ⟨x, _, hxv⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hmem); exact x.2 hxv
  have hp₁ : (Walk.cons hva q).IsPath := (Walk.cons_isPath_iff hva q).mpr
    ⟨p.toPath.property.map (Embedding.induce ({v}ᶜ : Set V) (G := G)).injective, hv_not_q⟩
  have hp₂ : (Walk.cons hvb Walk.nil).IsPath := Walk.IsPath.nil.cons (by simp [G.ne_of_adj hvb])
  have heq : Walk.cons hva q = Walk.cons hvb Walk.nil :=
    Subtype.mk.inj ((hG.subsingleton_path v b).elim ⟨_, hp₁⟩ ⟨_, hp₂⟩)
  exact hab (by simpa using congrArg Walk.snd heq)

private lemma IsAcyclic.not_mem_other_branch {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : Set V} (hC : G.IsStalledZeroForcingSet C)
    {u x z v : V} (huC : u ∈ C) (hux : G.Adj u x) (huz : G.Adj u z) (hxz : x ≠ z)
    (hv_not_Tz : v ∉ complBranch G u z huz) :
    ∀ k : ℕ, x ∉ (G.zeroForcingStep)^[k] (insert v C) →
      (G.zeroForcingStep)^[k] (insert v C) ∩ complBranch G u z huz ⊆ C := by
  have hedge : ∀ {a b : V}, a ∈ complBranch G u z huz → G.Adj a b → b ≠ u →
      b ∈ complBranch G u z huz := by
    rintro a b ⟨w, hw, rfl⟩ hab hbu; exact ⟨⟨b, hbu⟩, hw.trans (Adj.reachable hab), rfl⟩
  intro k; induction k with
  | zero => intro _ y ⟨hy0, hyTz⟩; exact hy0.resolve_left fun hyv ↦ hv_not_Tz (hyv ▸ hyTz)
  | succ k ih =>
    rw [Function.iterate_succ_apply']; set D := (G.zeroForcingStep)^[k] (insert v C)
    intro hxk1 y ⟨hyk1, hyTz⟩
    have hxk : x ∉ D := fun hxk ↦ hxk1 ((G.mem_zeroForcingStep D x).mpr (Or.inl hxk))
    rcases (G.mem_zeroForcingStep D y).mp hyk1 with hyD | ⟨a, haD, _, hay, huniq⟩
    · exact ih hxk ⟨hyD, hyTz⟩
    · by_cases hau : a = u
      · subst hau
        have hyz : y = z := by
          by_contra hyz; obtain ⟨w, hw, rfl⟩ := hyTz
          exact IsAcyclic.not_reachable_induce_compl_singleton hG (Ne.symm hyz) huz hay hw
        exact (hxz ((huniq x hux hxk).trans hyz)).elim
      · have haC : a ∈ C := ih hxk ⟨haD, hedge hyTz hay.symm hau⟩
        by_contra hyC
        have hzfC : G.ZeroForces C a y := ⟨haC, hyC, hay, fun r har hrC ↦
          huniq r har fun hrD ↦ hrC (ih hxk ⟨hrD, hedge (hedge hyTz hay.symm hau) har
            (fun hru ↦ hrC (hru ▸ huC))⟩)⟩
        exact hyC (hC ▸ (G.mem_zeroForcingStep C y).mpr (Or.inr ⟨a, hzfC⟩))

private theorem IsAcyclic.mem_of_isStalled_of_insert_isZeroForcingSet_of_isStarCenterAt
    {m : ℕ} :
    ∀ {V : Type*} [Finite V] {G : SimpleGraph V}, G.IsAcyclic →
      ∀ {C : Set V}, G.IsStalledZeroForcingSet C → ∀ {v : V}, v ∉ C →
      G.IsZeroForcingSet (insert v C) → IsStarCenterAt G m v → v ∈ C := by
  induction m with
  | zero =>
    intro V _ G _ C hC v _ hins hv
    exact hv.mem_of_isStalled_of_insert_isZeroForcingSet hC
      (fun hvl ↦ (G.ne_of_adj hvl.1) rfl) hins
  | succ m ih =>
    intro V _ G hG C hC v hvC hins hv
    obtain ⟨hv_surv, hm⟩ := hv
    have hB₀ : ∀ u, HasDoublePendant G u → u ∈ C := fun u hu ↦
      hu.mem_of_isStalled_of_insert_isZeroForcingSet hC
        ((mem_starRemovalSet_iff.mp hv_surv) u hu).2 hins
    let G₁ := starRemove G; let v₁ : starRemovalSet G := ⟨v, hv_surv⟩
    let K : Set (starRemovalSet G) := {y | G₁.Reachable v₁ y}
    let C₁ : Set (starRemovalSet G) := {y | y.1 ∈ C}; let C_K := C₁ ∪ Kᶜ
    have hC₁ : G₁.IsStalledZeroForcingSet C₁ := IsStalledZeroForcingSet.starRemove hC hB₀
    have hC_K : G₁.IsStalledZeroForcingSet C_K := by
      rw [isStalledZeroForcingSet_iff_forall_not_zeroForces]
      rintro x y ⟨hxCK, hyCK, hxy, huniq⟩
      have hyK : y ∈ K := by_contra fun hyK ↦ hyCK (Or.inr hyK)
      have hxK : x ∈ K := hyK.trans (Adj.reachable hxy).symm
      exact ((G₁.isStalledZeroForcingSet_iff_forall_not_zeroForces C₁).mp hC₁ x y)
        ⟨hxCK.resolve_right fun h ↦ h hxK, fun hyC ↦ hyCK (Or.inl hyC), hxy,
          fun z hxz hzC₁ ↦ huniq z hxz fun hzCK ↦
            hzCK.elim hzC₁ fun hzK ↦ hzK (hxK.trans (Adj.reachable hxz))⟩
    have hsub_iter : ∀ k : ℕ, insert v C ⊆ (G.zeroForcingStep)^[k] (insert v C) := by
      intro k; induction k with
      | zero => exact Set.Subset.rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply']; exact ihk.trans (G.subset_zeroForcingStep _)
    have hiter : ∀ n : ℕ, (G.zeroForcingStep)^[n] (insert v C) ∩ (Subtype.val '' K) ⊆
        Subtype.val '' ((G₁.zeroForcingStep)^[n] (insert v₁ C_K)) := by
      intro n; induction n with
      | zero =>
        rintro x ⟨hx0, y, _, rfl⟩
        exact ⟨y, hx0.elim (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Or.inl h)), rfl⟩
      | succ n ihn =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        set D := (G.zeroForcingStep)^[n] (insert v C)
        set E := (G₁.zeroForcingStep)^[n] (insert v₁ C_K)
        rintro x ⟨hxD1, x₁, hx₁K, rfl⟩
        rcases (G.mem_zeroForcingStep D x₁.1).mp hxD1 with hxD | ⟨u, huD, hxD, hux, huniq⟩
        · obtain ⟨y, hyE, hyx⟩ := ihn ⟨hxD, x₁, hx₁K, rfl⟩
          exact ⟨y, (G₁.mem_zeroForcingStep E y).mpr (Or.inl hyE), hyx⟩
        · have hu_surv : u ∈ starRemovalSet G := by
            rw [mem_starRemovalSet_iff]; intro d hd
            refine ⟨?_, fun hu_leaf ↦ ((mem_starRemovalSet_iff.mp x₁.2) d hd).1
              (IsLeaf.eq_of_adj hu_leaf.2 hux hu_leaf.1.symm)⟩
            rintro rfl
            have huC : u ∈ C := hB₀ u hd
            have hxC : x₁.1 ∉ C := fun hxC ↦ hxD (hsub_iter n (Or.inr hxC))
            rcases (G.isStalledZeroForcingSet_iff_two_uncolored_neighbors C).mp hC u huC with
              hall | ⟨z₁, z₂, hzne, hz₁C, hz₂C, huz₁, huz₂⟩
            · exact hxC (hall x₁.1 hux)
            · obtain ⟨z, hzx, hzC, huz⟩ : ∃ z, z ≠ x₁.1 ∧ z ∉ C ∧ G.Adj u z := by
                by_cases h1 : z₁ = x₁.1
                · exact ⟨z₂, fun h2 ↦ hzne (h1.trans h2.symm), hz₂C, huz₂⟩
                · exact ⟨z₁, h1, hz₁C, huz₁⟩
              have hzD : z ∈ D := by_contra fun hzD ↦ hzx (huniq z huz hzD)
              have hv_Tx : v ∈ complBranch G u x₁.1 hux := by
                obtain ⟨p⟩ := hx₁K
                let emb : G₁ ↪g G.induce ({u}ᶜ : Set V) :=
                  { toFun := fun y ↦ ⟨y.1, fun hyu ↦ ((mem_starRemovalSet_iff.mp y.2) u hd).1 hyu⟩
                    inj' := fun a b h ↦ Subtype.ext (Subtype.mk.inj h), map_rel_iff' := Iff.rfl }
                exact ⟨emb v₁, (p.map emb.toHom).reachable.symm, rfl⟩
              have hv_not_Tz : v ∉ complBranch G u z huz := by
                rintro ⟨w, hw, hwv⟩; obtain ⟨wx, hwx, hwxv⟩ := hv_Tx
                obtain rfl : w = wx := Subtype.ext (hwv.trans hwxv.symm)
                exact IsAcyclic.not_reachable_induce_compl_singleton hG hzx.symm hux huz
                  (hwx.trans hw.symm)
              exact hzC (IsAcyclic.not_mem_other_branch hG hC huC hux huz hzx.symm hv_not_Tz n hxD
                ⟨hzD, ⟨z, (G.ne_of_adj huz).symm⟩, Reachable.refl _, rfl⟩)
          let u₁ : starRemovalSet G := ⟨u, hu_surv⟩
          have hu₁K : u₁ ∈ K := hx₁K.trans (Adj.reachable (show G₁.Adj u₁ x₁ from hux)).symm
          obtain ⟨u', hu'E, hu'eq⟩ := ihn ⟨huD, u₁, hu₁K, rfl⟩
          obtain rfl : u' = u₁ := Subtype.ext hu'eq
          refine ⟨x₁, (G₁.mem_zeroForcingStep E x₁).mpr ?_, rfl⟩
          by_cases hx₁E : x₁ ∈ E
          · exact Or.inl hx₁E
          · refine Or.inr ⟨u₁, hu'E, hx₁E, hux, fun r₁ hu₁r₁ hr₁E ↦ ?_⟩
            have hr₁D : r₁.1 ∉ D := fun hr₁D ↦ by
              obtain ⟨r', hr'E, hr'eq⟩ := ihn ⟨hr₁D, r₁, hu₁K.trans (Adj.reachable hu₁r₁), rfl⟩
              exact hr₁E ((Subtype.ext hr'eq) ▸ hr'E)
            exact Subtype.ext (huniq r₁.1 hu₁r₁ hr₁D)
    have hins₁ : G₁.IsZeroForcingSet (insert v₁ C_K) := by
      rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]; intro x₁
      by_cases hx₁K : x₁ ∈ K
      · obtain ⟨n, hxn⟩ := (G.mem_zeroForcingClosure _ _).mp
          ((G.isZeroForcingSet_iff _).mp hins ▸ Set.mem_univ x₁.1)
        obtain ⟨y, hyE, hyx⟩ := hiter n ⟨hxn, x₁, hx₁K, rfl⟩
        obtain rfl : y = x₁ := Subtype.ext hyx
        exact (G₁.mem_zeroForcingClosure _ _).mpr ⟨n, hyE⟩
      · exact G₁.subset_zeroForcingClosure _ (Or.inr (Or.inr hx₁K))
    have hv₁CK : v₁ ∉ C_K := fun h ↦ h.elim hvC fun hv₁K ↦ hv₁K (Reachable.refl v₁)
    exact (ih (hG.induce (starRemovalSet G)) hC_K hv₁CK hins₁ hm).resolve_right
      fun hv₁K ↦ hv₁K (Reachable.refl v₁)

/-- On a finite acyclic graph (a forest or tree), every vertex in the `k`-th star-center layer
`B_k` is zero-forcing-irrelevant. -/
theorem IsAcyclic.isZeroForcingIrrelevant_of_isStarCenterAt {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {k : ℕ} {v : V} (hv : IsStarCenterAt G k v) :
    IsZeroForcingIrrelevant G v := by
  intro S hS hvS
  set C := G.zeroForcingClosure (S \ {v})
  have hC_st : G.IsStalledZeroForcingSet C := G.isStalledZeroForcingSet_zeroForcingClosure (S \ {v})
  have hC_ne : C ≠ Set.univ := ((isMinimalZeroForcingSet_iff_sdiff_singleton G S).mp hS).2 v hvS
  have hsub_C : S \ {v} ⊆ C := G.subset_zeroForcingClosure _
  have hvC : v ∉ C := fun hvC' ↦ hC_ne <| Set.eq_univ_of_univ_subset <|
    hS.1.symm.subset.trans <|
      (G.zeroForcingClosure_mono fun x hx ↦ (Classical.em (x = v)).elim (fun hxv ↦ hxv ▸ hvC')
        (fun hxv ↦ hsub_C (Set.mem_sdiff_singleton.mpr ⟨hx, hxv⟩))).trans
        (G.zeroForcingClosure_idem (S \ {v})).subset
  have hins : G.IsZeroForcingSet (insert v C) := hS.1.mono fun x hx ↦
    (Classical.em (x = v)).elim Or.inl
      (fun hxv ↦ Or.inr (hsub_C (Set.mem_sdiff_singleton.mpr ⟨hx, hxv⟩)))
  exact hvC
    (IsAcyclic.mem_of_isStalled_of_insert_isZeroForcingSet_of_isStarCenterAt hG hC_st hvC hins hv)

/-- On a finite acyclic graph, every star center is zero-forcing-irrelevant. -/
theorem IsAcyclic.isZeroForcingIrrelevant_of_isStarCenter {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {v : V} (hv : IsStarCenter G v) :
    IsZeroForcingIrrelevant G v :=
  let ⟨_, hk⟩ := hv; IsAcyclic.isZeroForcingIrrelevant_of_isStarCenterAt hG hk

/-- On a finite acyclic graph, every star center is fort-irrelevant. -/
theorem IsAcyclic.isFortIrrelevant_of_isStarCenter {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {v : V} (hv : IsStarCenter G v) :
    IsFortIrrelevant G v :=
  (isFortIrrelevant_iff_isZeroForcingIrrelevant G v).mpr
    (IsAcyclic.isZeroForcingIrrelevant_of_isStarCenter hG hv)

private def cAdj (x y : Fin 9) : Bool :=
  let e := fun a b ↦ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  decide (e 0 1 ∨ e 2 1 ∨ e 3 4 ∨ e 5 4 ∨ e 1 6 ∨ e 1 7 ∨ e 6 7 ∨ e 4 8 ∨ e 4 7 ∨ e 8 7)

private lemma cAdj_symm : Std.Symm (fun x y ↦ cAdj x y = true) :=
  ⟨fun x y _ ↦ by revert x y; decide⟩

private lemma cAdj_loopless : Std.Irrefl (fun x y ↦ cAdj x y = true) :=
  ⟨fun x _ ↦ by revert x; decide⟩

private abbrev cGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.mk (fun x y ↦ cAdj x y = true) cAdj_symm cAdj_loopless

/-- Counterexample to Corollary 2.6 in general graphs with triangles: there exist a 9-vertex graph
`G` and a vertex `v ∈ B_1` (`IsStarCenterAt G 1 v`) that is not zero-forcing-irrelevant. -/
theorem not_isZeroForcingIrrelevant_starCenter_counterexample :
    ∃ (G : SimpleGraph (Fin 9)) (v : Fin 9),
      IsStarCenterAt G 1 v ∧ ¬ IsZeroForcingIrrelevant G v := by
  refine ⟨cGraph, 7, ?_, ?_⟩
  · have hleaf0 : cGraph.IsLeaf 0 := ⟨1, by decide, fun w hw ↦ by revert w; decide⟩
    have hleaf2 : cGraph.IsLeaf 2 := ⟨1, by decide, fun w hw ↦ by revert w; decide⟩
    have hleaf3 : cGraph.IsLeaf 3 := ⟨4, by decide, fun w hw ↦ by revert w; decide⟩
    have hleaf5 : cGraph.IsLeaf 5 := ⟨4, by decide, fun w hw ↦ by revert w; decide⟩
    have hdp1 : HasDoublePendant cGraph 1 :=
      ⟨0, 2, by decide, ⟨by decide, hleaf0⟩, ⟨by decide, hleaf2⟩⟩
    have hdp4 : HasDoublePendant cGraph 4 :=
      ⟨3, 5, by decide, ⟨by decide, hleaf3⟩, ⟨by decide, hleaf5⟩⟩
    have hsurv : ∀ x : Fin 9, x ∈ starRemovalSet cGraph ↔ x = 6 ∨ x = 7 ∨ x = 8 := by
      intro x; rw [mem_starRemovalSet_iff]
      refine ⟨fun h ↦ ?_, fun hx u hu ↦ ?_⟩
      · fin_cases x
        · exact absurd ⟨by decide, hleaf0⟩ (h 1 hdp1).2
        · exact absurd rfl (h 1 hdp1).1
        · exact absurd ⟨by decide, hleaf2⟩ (h 1 hdp1).2
        · exact absurd ⟨by decide, hleaf3⟩ (h 4 hdp4).2
        · exact absurd rfl (h 4 hdp4).1
        · exact absurd ⟨by decide, hleaf5⟩ (h 4 hdp4).2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rcases hx with rfl | rfl | rfl <;>
          exact ⟨fun hxu ↦ by
              subst hxu; obtain ⟨a, _, _, ⟨hxa, w, _, huniq⟩, _⟩ := hu
              fin_cases a <;> first
                | exact absurd hxa (by dsimp only; decide)
                | (have h1 : ∀ y : Fin 9, cAdj _ y = true → y = w := huniq
                   revert w; dsimp only; decide),
            fun hxℓ ↦ by
              obtain ⟨w, _, huniq⟩ := hxℓ.2
              have h1 : ∀ y : Fin 9, cAdj _ y = true → y = w := huniq
              revert w; dsimp only; decide⟩
    have h6 := (hsurv 6).mpr (Or.inl rfl)
    have h7 := (hsurv 7).mpr (Or.inr (Or.inl rfl))
    have h8 := (hsurv 8).mpr (Or.inr (Or.inr rfl))
    have hleaf68 : ∀ (z : Fin 9) (hz : z ∈ starRemovalSet cGraph),
        cAdj 7 z = true → (starRemove cGraph).IsLeaf ⟨z, hz⟩ := by
      intro z hz h7z
      refine ⟨⟨7, h7⟩, cAdj_symm.symm _ _ h7z, fun ⟨y, hy⟩ hw ↦ ?_⟩
      dsimp only at hw; rw [starRemove_adj] at hw; dsimp only at hw
      rcases (hsurv z).mp hz with rfl | rfl | rfl <;>
        rcases (hsurv y).mp hy with rfl | rfl | rfl <;>
        first | exact rfl | exact absurd (And.intro h7z hw) (by decide)
    exact ⟨h7, ⟨6, h6⟩, ⟨8, h8⟩, fun h ↦ absurd (Subtype.mk.inj h) (by decide),
      ⟨show cAdj 7 6 = true by decide, hleaf68 6 h6 (by decide)⟩,
      ⟨show cAdj 7 8 = true by decide, hleaf68 8 h8 (by decide)⟩⟩
  · intro hirr
    let S₀ : Set (Fin 9) := {2, 3, 5, 7}
    let L : List (Fin 9 × Fin 9) := [(2, 1), (3, 4), (4, 8), (7, 6), (1, 0)]
    have hzf_S₀ : cGraph.IsZeroForcingSet S₀ := by
      refine isZeroForcingSet_of_isForcingSeq (L := L) (fun i ↦ ?_) ?_
      · fin_cases i <;> simp only [forcingPrefix_def, S₀, L] <;>
          refine ⟨by decide, by decide, by decide, fun w hw hwP ↦ ?_⟩ <;>
          [revert w; revert w; revert w; revert w; revert w] <;> decide
      · ext x; fin_cases x <;> simp [S₀, L]
    obtain ⟨S, hSS₀, hSmin⟩ := exists_subset_isMinimalZeroForcingSet hzf_S₀
    have h7S : (7 : Fin 9) ∈ S := by
      by_contra h7not
      let C_fail : Set (Fin 9) := {1, 2, 3, 4, 5}
      have hsub_fail : S ⊆ C_fail := fun x hx ↦ by
        have hx0 := hSS₀ hx
        fin_cases x <;> simp only [S₀, C_fail, Set.mem_insert_iff, Set.mem_singleton_iff,
          Fin.reduceFinMk, Fin.isValue] at hx0 ⊢ <;>
          rcases hx0 with h | h | h | h <;> first | contradiction | simp
      have hst_fail : cGraph.IsStalledZeroForcingSet C_fail := by
        rw [SimpleGraph.isStalledZeroForcingSet_iff_two_uncolored_neighbors]
        intro u hu; dsimp only [C_fail] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨6, 7, by decide, by decide, by decide, by decide, by decide⟩
        · exact Or.inl fun w hw ↦ by revert w; decide
        · exact Or.inl fun w hw ↦ by revert w; decide
        · exact Or.inr ⟨7, 8, by decide, by decide, by decide, by decide, by decide⟩
        · exact Or.inl fun w hw ↦ by revert w; decide
      have hne_univ : C_fail ≠ Set.univ := fun h ↦ by
        have : (7 : Fin 9) ∈ C_fail := h ▸ Set.mem_univ 7; simp [C_fail] at this
      exact (hst_fail.isFailedZeroForcingSet_of_ne_univ hne_univ)
        (hSmin.1.mono hsub_fail)
    exact hirr S hSmin h7S

/-- Counterexample to Corollary 2.6 for fort-irrelevance in general graphs with triangles. -/
theorem not_isFortIrrelevant_starCenter_counterexample :
    ∃ (G : SimpleGraph (Fin 9)) (v : Fin 9), IsStarCenterAt G 1 v ∧ ¬ IsFortIrrelevant G v := by
  obtain ⟨G, v, hv, hirr⟩ := not_isZeroForcingIrrelevant_starCenter_counterexample
  exact ⟨G, v, hv, fun hf ↦ hirr ((isFortIrrelevant_iff_isZeroForcingIrrelevant G v).mp hf)⟩

end StarCenterIrrelevance

/-! ### 5. Characterization of Failed-Zero-Forcing-Irrelevant Vertices -/

section FailedZeroForcingIrrelevant

variable {V : Type*}

/-- On a finite graph, a vertex belongs to every minimal fort if and only if it belongs to every
fort. -/
theorem forall_isMinimalFort_mem_iff_forall_isFort_mem [Finite V] (G : SimpleGraph V) (v : V) :
    (∀ W, IsMinimalFort G W → v ∈ W) ↔ (∀ W, IsFort G W → v ∈ W) := by
  refine ⟨fun h W hW ↦ ?_, fun h W hW ↦ h W hW.isFort⟩
  obtain ⟨U, hUW, hU⟩ := hW.exists_subset_isMinimalFort; exact hUW (h U hU)

/-- On a finite graph, a vertex is failed-zero-forcing-irrelevant if and only if it belongs to
every minimal fort of `G`. -/
theorem isFailedZeroForcingIrrelevant_iff_forall_isMinimalFort_mem [Finite V]
    (G : SimpleGraph V) (v : V) :
    IsFailedZeroForcingIrrelevant G v ↔ ∀ W, IsMinimalFort G W → v ∈ W := by
  refine ⟨fun hv W hW ↦ ?_, fun hv S hS hvS ↦ ?_⟩
  · by_contra hvW; exact hv Wᶜ (isMinimalFort_iff_isMaximalFailedZeroForcingSet_compl.mp hW) hvW
  · exact hv Sᶜ (isMaximalFailedZeroForcingSet_iff_isMinimalFort_compl.mp hS) hvS

/-- On a finite graph, `{v}` is a zero forcing set if and only if `G` is isomorphic to a nonempty
path graph `pathGraph n` via an isomorphism mapping `v` to one of the two endpoints `0` or
`n - 1`. -/
theorem isZeroForcingSet_singleton_iff_exists_iso_pathGraph [Finite V]
    (G : SimpleGraph V) (v : V) :
    G.IsZeroForcingSet {v} ↔
      ∃ (n : ℕ) (e : G ≃g pathGraph n), 1 ≤ n ∧ ((e v).val = 0 ∨ (e v).val = n - 1) := by
  refine ⟨fun hzf ↦ ?_, fun ⟨n, e, _, hend⟩ ↦ ?_⟩
  · obtain ⟨L, hL, hnodup, hdisj, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hzf
    let x : ℕ → V := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ L.length then (L[k - 1]'(by omega)).2 else v
    have hx_zero : x 0 = v := by simp [x]
    have hx_succ : ∀ (k : ℕ) (hk : k < L.length), x (k + 1) = L[k].2 := fun k hk ↦ by
      have hcond : 1 ≤ k + 1 ∧ k + 1 ≤ L.length := ⟨by omega, by omega⟩; simp [x, hcond]
    have hprefix : ∀ k ≤ L.length, forcingPrefix {v} L k = {x j | j ≤ k} := by
      intro k hk; induction k with
      | zero => ext w; simp [hx_zero]
      | succ k ih =>
        ext w
        simp only [mem_forcingPrefix, List.take_succ_eq_append_getElem hk, List.map_append,
          List.map_singleton, List.mem_append, List.mem_singleton, Set.mem_ofPred_eq, ← or_assoc]
        have hmem_ih : w ∈ ({v} : Set V) ∨ w ∈ (L.take k).map Prod.snd ↔ ∃ j ≤ k, x j = w := by
          simpa [mem_forcingPrefix] using Set.ext_iff.mp (ih (Nat.le_of_succ_le hk)) w
        rw [hmem_ih]
        refine ⟨fun h ↦ h.elim (fun ⟨j, hj, hjw⟩ ↦ ⟨j, by omega, hjw⟩)
          (fun hw ↦ ⟨k + 1, le_rfl, (hx_succ k hk).trans hw.symm⟩), ?_⟩
        rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact Or.inl ⟨j, by omega, rfl⟩
        · exact Or.inr (hx_succ k hk)
    have hx_inj : ∀ j k, j ≤ L.length → k ≤ L.length → x j = x k → j = k := by
      intro j k hj hk heq; by_contra hne
      wlog hlt : j < k generalizing j k
      · exact this k j hk hj heq.symm (Ne.symm hne) (by omega)
      · have hk1 : k = (k - 1) + 1 := by omega
        rw [hk1, hx_succ (k - 1) (by omega)] at heq
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact Set.disjoint_left.mp hdisj (Set.mem_singleton v)
            (hx_zero ▸ heq ▸ List.mem_map.mpr ⟨L[k - 1], List.getElem_mem _, rfl⟩)
        · have hj1 : j = (j - 1) + 1 := by omega
          rw [hj1, hx_succ (j - 1) (by omega)] at heq
          have hidx := List.nodup_iff_injective_getElem.mp hnodup
            (a₁ := ⟨j - 1, by by_cases h : j - 1 < L.length <;> simp [h]; omega⟩)
            (a₂ := ⟨k - 1, by by_cases h : k - 1 < L.length <;> simp [h]; omega⟩)
            (by simpa using heq)
          have hval := congrArg Fin.val hidx; dsimp at hval; omega
    have hx_step : ∀ k ≤ L.length,
        (∀ j < k, ∀ w, G.Adj (x j) w → w ∈ forcingPrefix {v} L (j + 1)) ∧
        (∀ w, G.Adj (x k) w → w ∉ forcingPrefix {v} L k →
          ∃ (hk : k < L.length), w = x (k + 1)) := by
      intro k hk; induction k with
      | zero =>
        refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun w hxw hw0 ↦ ?_⟩
        have hLpos : 0 < L.length := by
          by_contra hlen
          have hvu : ({v} : Set V) = Set.univ := by
            have h1 := huniv; rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hlen)] at h1
            simpa using h1
          rw [forcingPrefix_zero, hvu] at hw0; exact hw0 (Set.mem_univ w)
        have hzf0 := hL ⟨0, hLpos⟩; simp only [Fin.getElem_fin, forcingPrefix_zero] at hzf0
        have hu0 : L[0].1 = v := Set.mem_singleton_iff.mp hzf0.1
        rw [forcingPrefix_zero] at hw0
        exact ⟨hLpos, (hzf0.2.2.2 w (hu0 ▸ (hx_zero ▸ hxw)) hw0).trans (hx_succ 0 hLpos).symm⟩
      | succ k ih =>
        obtain ⟨hall_prev, hlast_prev⟩ := ih (Nat.le_of_succ_le hk)
        have hzf_k := hL ⟨k, hk⟩; simp only [Fin.getElem_fin] at hzf_k
        obtain ⟨j₀, hj₀, hju⟩ := (hprefix k (Nat.le_of_succ_le hk)) ▸ hzf_k.1
        have hj₀_eq : j₀ = k := by
          by_contra hne; have hlt := Nat.lt_of_le_of_ne hj₀ hne
          exact hzf_k.2.1 (forcingPrefix_mono {v} L hlt
            (hall_prev j₀ hlt L[k].2 (hju ▸ hzf_k.2.2.1)))
        subst hj₀_eq
        have hstep_k : ∀ w, G.Adj (x j₀) w → w ∈ forcingPrefix {v} L (j₀ + 1) := by
          intro w hxw; by_cases hw_in : w ∈ forcingPrefix {v} L j₀
          · exact forcingPrefix_mono {v} L (Nat.le_succ j₀) hw_in
          · obtain ⟨_, hweq⟩ := hlast_prev w hxw hw_in
            rw [hprefix (j₀ + 1) hk]; exact ⟨j₀ + 1, le_rfl, hweq.symm⟩
        refine ⟨fun j hj w hjw ↦ ?_, fun w hxw hw_not ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · exact hall_prev j hlt w hjw
          · exact hstep_k w hjw
        · have hk1_lt : j₀ + 1 < L.length := by
            by_contra hlen
            have huniv' : forcingPrefix {v} L (j₀ + 1) = Set.univ := by
              rw [forcingPrefix_of_length_le {v} L (by omega)]; exact huniv
            exact hw_not (huniv' ▸ Set.mem_univ w)
          have hzf_k1 := hL ⟨j₀ + 1, hk1_lt⟩; simp only [Fin.getElem_fin] at hzf_k1
          obtain ⟨j₁, hj₁, hju1⟩ := (hprefix (j₀ + 1) hk1_lt.le) ▸ hzf_k1.1
          have hj₁_eq : j₁ = j₀ + 1 := by
            by_contra hne; have hlt : j₁ < j₀ + 1 := Nat.lt_of_le_of_ne hj₁ hne
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
            · exact hzf_k1.2.1 (forcingPrefix_mono {v} L hlt
                (hall_prev j₁ hlt' L[j₀ + 1].2 (hju1 ▸ hzf_k1.2.2.1)))
            · exact hzf_k1.2.1 (hstep_k L[j₁ + 1].2 (hju1 ▸ hzf_k1.2.2.1))
          subst hj₁_eq
          exact ⟨hk1_lt,
            (hzf_k1.2.2.2 w (hju1 ▸ hxw) hw_not).trans (hx_succ (j₀ + 1) hk1_lt).symm⟩
    have hadj_succ : ∀ j < L.length, G.Adj (x j) (x (j + 1)) := by
      intro j hj; have hzf_j := hL ⟨j, hj⟩; simp only [Fin.getElem_fin] at hzf_j
      obtain ⟨m, hm, hmu⟩ := (hprefix j hj.le) ▸ hzf_j.1
      have hm_eq : m = j := by
        by_contra hne; have hlt := Nat.lt_of_le_of_ne hm hne
        exact hzf_j.2.1 (forcingPrefix_mono {v} L hlt
          ((hx_step j hj.le).1 m hlt L[j].2 (hmu ▸ hzf_j.2.2.1)))
      subst hm_eq; rw [hx_succ m hj]; exact hmu ▸ hzf_j.2.2.1
    have hadj_iff : ∀ j k, j ≤ L.length → k ≤ L.length →
        (G.Adj (x j) (x k) ↔ j + 1 = k ∨ k + 1 = j) := by
      intro j k hj hk
      refine ⟨fun hadj ↦ ?_, fun hsucc ↦ hsucc.elim (fun h ↦ h ▸ hadj_succ j (by omega))
        (fun h ↦ (h ▸ hadj_succ k (by omega)).symm)⟩
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have hnot : x k ∉ forcingPrefix {v} L j := by
          rw [hprefix j hj]; rintro ⟨m, hm, hmeq⟩
          have := hx_inj m k (hm.trans hj) hk hmeq; omega
        obtain ⟨_, hkeq⟩ := (hx_step j hj).2 (x k) hadj hnot
        exact Or.inl (hx_inj (j + 1) k (by omega) hk hkeq.symm)
      · exact (G.ne_of_adj hadj rfl).elim
      · have hnot : x j ∉ forcingPrefix {v} L k := by
          rw [hprefix k hk]; rintro ⟨m, hm, hmeq⟩
          have := hx_inj m j (hm.trans hk) hj hmeq; omega
        obtain ⟨_, hjeq⟩ := (hx_step k hk).2 (x j) hadj.symm hnot
        exact Or.inr (hx_inj (k + 1) j (by omega) hj hjeq.symm)
    let f : Fin (L.length + 1) → V := fun i ↦ x i.val
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a b hab ↦ Fin.ext (hx_inj a.val b.val (by omega) (by omega) hab), fun w ↦ ?_⟩
      have hw : w ∈ forcingPrefix {v} L L.length := by
        rw [forcingPrefix_of_length_le {v} L le_rfl, huniv]; exact Set.mem_univ w
      rw [hprefix L.length le_rfl] at hw
      obtain ⟨j, hj, rfl⟩ := hw; exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
    let equiv : V ≃ Fin (L.length + 1) := (Equiv.ofBijective f hf_bij).symm
    have heq_symm : ∀ i : Fin (L.length + 1), equiv.symm i = x i.val :=
      fun i ↦ Equiv.ofBijective_apply f hf_bij i
    let e : G ≃g pathGraph (L.length + 1) :=
      { toEquiv := equiv
        map_rel_iff' := by
          intro a b
          have ha : equiv.symm (equiv a) = a := equiv.symm_apply_apply a
          have hb : equiv.symm (equiv b) = b := equiv.symm_apply_apply b
          rw [pathGraph_adj]; conv_rhs => rw [← ha, ← hb, heq_symm, heq_symm]
          exact (hadj_iff _ _ (Nat.lt_succ_iff.mp (equiv a).2)
            (Nat.lt_succ_iff.mp (equiv b).2)).symm }
    refine ⟨L.length + 1, e, by omega, Or.inl ?_⟩
    have hv0 : e v = ⟨0, by omega⟩ := e.symm.injective (by
      change equiv.symm (equiv v) = equiv.symm ⟨0, by omega⟩
      rw [equiv.symm_apply_apply, heq_symm, hx_zero])
    exact congrArg Fin.val hv0
  · have hzf_path : (pathGraph n).IsZeroForcingSet ({e v} : Set (Fin n)) :=
      isZeroForcingSet_pathGraph_singleton_of_endpoint hend
    rw [← Set.image_singleton] at hzf_path; exact (e.isZeroForcingSet_image_iff {v}).mp hzf_path

/-- **Characterization of failed-zero-forcing-irrelevant vertices**: on a finite graph `G`, a
vertex `v` is failed-zero-forcing-irrelevant if and only if `G` is isomorphic to a nonempty path
graph `pathGraph n` with `v` corresponding to one of the endpoints `0` or `n - 1`. -/
theorem isFailedZeroForcingIrrelevant_iff_exists_iso_pathGraph [Finite V]
    (G : SimpleGraph V) (v : V) :
    IsFailedZeroForcingIrrelevant G v ↔
      ∃ (n : ℕ) (e : G ≃g pathGraph n), 1 ≤ n ∧ ((e v).val = 0 ∨ (e v).val = n - 1) := by
  have : Nonempty V := ⟨v⟩
  rw [isFailedZeroForcingIrrelevant_iff_forall_isMinimalFort_mem]
  have hsing : (∀ W, IsMinimalFort G W → v ∈ W) ↔ G.IsMinimalZeroForcingSet {v} := by
    rw [isMinimalZeroForcingSet_iff_isMinimalCover_isMinimalFort,
      isMinimalCover_iff_sdiff_singleton]
    refine ⟨fun h ↦ ⟨fun W hW ↦ ⟨v, rfl, h W hW⟩, fun u hu hcov ↦ ?_⟩,
      fun ⟨hcov, _⟩ W hW ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hu; subst hu
      obtain ⟨W₀, hW₀⟩ := exists_isMinimalFort G; obtain ⟨x, hx⟩ := hcov W₀ hW₀; simp at hx
    · obtain ⟨x, hx1, hx2⟩ := hcov W hW; rw [Set.mem_singleton_iff] at hx1; exact hx1 ▸ hx2
  rw [hsing, ← isZeroForcingSet_singleton_iff_exists_iso_pathGraph]
  refine ⟨fun h ↦ h.1,
    fun hzf ↦ (isMinimalZeroForcingSet_iff_sdiff_singleton G {v}).mpr ⟨hzf, fun u hu ↦ ?_⟩⟩
  rw [Set.mem_singleton_iff] at hu; subst hu
  rw [Set.sdiff_self, isZeroForcingSet_empty_iff]; exact not_isEmpty_of_nonempty V

/-- **Proposition 2.7**: on a finite graph `G`, a vertex `v` belongs to every minimal fort of
`G` if and only if `G` is isomorphic to a nonempty path graph `pathGraph n` with `v`
corresponding to one of the endpoints `0` or `n - 1`. -/
theorem forall_isMinimalFort_mem_iff_exists_iso_pathGraph [Finite V]
    (G : SimpleGraph V) (v : V) :
    (∀ W, IsMinimalFort G W → v ∈ W) ↔
      ∃ (n : ℕ) (e : G ≃g pathGraph n), 1 ≤ n ∧ ((e v).val = 0 ∨ (e v).val = n - 1) :=
  (isFailedZeroForcingIrrelevant_iff_forall_isMinimalFort_mem G v).symm.trans
    (isFailedZeroForcingIrrelevant_iff_exists_iso_pathGraph G v)

end FailedZeroForcingIrrelevant

/-! ### 6. Nontrivial Positive and Negative Benchmark Witnesses -/

section Witnesses

private lemma isLeaf_pathGraph_three_end {i : Fin 3} (hi : i = 0 ∨ i = 2) :
    (pathGraph 3).IsLeaf i := by
  rcases hi with rfl | rfl
  · exact ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp [pathGraph_adj] at hw ⊢⟩
  · exact ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp [pathGraph_adj] at hw ⊢⟩

private lemma isLeaf_starGraph_four {i : Fin 4} (hi : i ≠ 0) : (starGraph (0 : Fin 4)).IsLeaf i :=
  ⟨0, starGraph_center_adj' hi.symm, fun _ hw ↦ (starGraph_adj.mp hw).2.resolve_left hi⟩

/-- Vertex `1` in `pathGraph 3` has a double pendant (`0` and `2`), hence lies in `B_0`. -/
theorem isStarCenterAt_zero_pathGraph_three_one : IsStarCenterAt (pathGraph 3) 0 1 :=
  ⟨0, 2, by decide, ⟨by decide, isLeaf_pathGraph_three_end (Or.inl rfl)⟩,
    ⟨by decide, isLeaf_pathGraph_three_end (Or.inr rfl)⟩⟩

/-- Positive witness for `IsStarCenter` on `pathGraph 3`: vertex `1` is a star center. -/
theorem isStarCenter_pathGraph_three_one : IsStarCenter (pathGraph 3) 1 :=
  isStarCenterAt_zero_pathGraph_three_one.isStarCenter

/-- Negative witness for `IsStarCenter` on `pathGraph 3`: endpoint `0` is not a star center. -/
theorem not_isStarCenter_pathGraph_three_zero : ¬ IsStarCenter (pathGraph 3) 0 := by
  rintro ⟨_ | k, hk⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := hk
    have ha' := ha.1; have hb' := hb.1
    fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] at hab ha' hb'
  · exact ((mem_starRemovalSet_iff.mp hk.1) 1 isStarCenterAt_zero_pathGraph_three_one).2
      ⟨by decide, isLeaf_pathGraph_three_end (Or.inl rfl)⟩

/-- Positive witness for `IsFortIrrelevant` on `pathGraph 3`. -/
theorem isFortIrrelevant_pathGraph_three_one : IsFortIrrelevant (pathGraph 3) 1 :=
  HasDoublePendant.isFortIrrelevant isStarCenterAt_zero_pathGraph_three_one

/-- Negative witness for `IsFortIrrelevant` on `pathGraph 3`: `{0, 2}` is a minimal fort
containing `0`. -/
theorem not_isFortIrrelevant_pathGraph_three_zero : ¬ IsFortIrrelevant (pathGraph 3) 0 :=
  fun h ↦ h {0, 2} isMinimalFort_pathGraph_three_pair (Or.inl rfl)

/-- Positive witness for `IsFailedZeroForcingIrrelevant` on `pathGraph 3`: endpoint `0` is
failed-zero-forcing-irrelevant. -/
theorem isFailedZeroForcingIrrelevant_pathGraph_three_zero :
    IsFailedZeroForcingIrrelevant (pathGraph 3) 0 :=
  (isFailedZeroForcingIrrelevant_iff_exists_iso_pathGraph (pathGraph 3) 0).mpr
    ⟨3, SimpleGraph.Iso.refl, by decide, Or.inl rfl⟩

/-- Negative witness for `IsFailedZeroForcingIrrelevant` on `pathGraph 3`: internal vertex `1` is
not failed-zero-forcing-irrelevant. -/
theorem not_isFailedZeroForcingIrrelevant_pathGraph_three_one :
    ¬ IsFailedZeroForcingIrrelevant (pathGraph 3) 1 := by
  rw [isFailedZeroForcingIrrelevant_iff_forall_isMinimalFort_mem]
  intro h
  have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h {0, 2} isMinimalFort_pathGraph_three_pair
  simp at h1

/-- Positive witness for `IsStarCenter` on `starGraph (0 : Fin 4)`: center `0` is a star center. -/
theorem isStarCenter_starGraph_four_zero : IsStarCenter (starGraph (0 : Fin 4)) 0 :=
  ⟨0, 1, 2, by decide, ⟨starGraph_center_adj (by decide), isLeaf_starGraph_four (by decide)⟩,
    ⟨starGraph_center_adj (by decide), isLeaf_starGraph_four (by decide)⟩⟩

/-- Positive witness for `IsZeroForcingIrrelevant` on `starGraph (0 : Fin 4)`. -/
theorem isZeroForcingIrrelevant_starGraph_four_zero :
    IsZeroForcingIrrelevant (starGraph (0 : Fin 4)) 0 :=
  HasDoublePendant.isZeroForcingIrrelevant
    ⟨1, 2, by decide, ⟨starGraph_center_adj (by decide), isLeaf_starGraph_four (by decide)⟩,
      ⟨starGraph_center_adj (by decide), isLeaf_starGraph_four (by decide)⟩⟩

/-- Negative witness for `IsFailedZeroForcingIrrelevant` on `starGraph (0 : Fin 4)`: leaf `1` is
avoided by the minimal fort `{2, 3}`. -/
theorem not_isFailedZeroForcingIrrelevant_starGraph_four_one :
    ¬ IsFailedZeroForcingIrrelevant (starGraph (0 : Fin 4)) 1 := by
  have hdp : AreDoublePendants (starGraph (0 : Fin 4)) 2 3 :=
    ⟨by decide, isLeaf_starGraph_four (by decide), isLeaf_starGraph_four (by decide),
      ⟨0, starGraph_center_adj (by decide), starGraph_center_adj (by decide)⟩⟩
  rw [isFailedZeroForcingIrrelevant_iff_forall_isMinimalFort_mem]
  intro h
  have h1 : (1 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h {2, 3} hdp.isMinimalFort_pair
  simp at h1

end Witnesses

end Papers.arxiv_2501_19357
