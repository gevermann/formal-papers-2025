module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bonnie Jacob, "Well-failed graphs",
   arXiv:2501.19357, https://arxiv.org/abs/2501.19357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.FailedZeroForcing.Basic
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcingComponents

import PaperLib.Combinatorics.FailedZeroForcing.Families

/-!
# Foundational Theory of Forts, Well-Failed Graphs, Double Pendants, and Paths

Foundational definitions, dualities, and preliminary classifications from Section 1 of
Bonnie C. Jacob, *Well-failed graphs* (`arXiv:2501.19357v1`):

1. **Complementary and extremal zero forcing classes**: maximal stalled sets, forts, minimal and
   minimum forts, zero blocking sets, minimal and minimum zero blocking sets, minimal zero forcing
   sets, well-failed graphs, and well-forced graphs on `SimpleGraph V`.
2. **Four-way extremal equivalence**: equivalence of maximal stalled sets, maximal failed sets,
   complementary minimal forts, and complementary minimal zero blocking sets on finite graphs, plus
   the induced fort and zero-blocking characterizations of well-failed graphs.
3. **Double pendants**: pairs of degree-one leaves with a common neighbor, vertices admitting a
   double pendant, and uniqueness of minimal forts (and complementary maximal failed sets)
   containing a double-pendant pair.
4. **Standard path coloring and well-failed paths**: `pathStandardBlueSet`, `pathStandardWhiteSet`,
   minimum-fort optimality of the standard white coloring, and the classification of well-failed
   path graphs $P_n$ ($n \ge 1$) as $n \in \{1, 2, 3, 4, 6\}$.

## Main declarations

- **Extremal stalled sets and forts**: `IsMaximalStalledZeroForcingSet`,
  `isMaximalStalledZeroForcingSet_iff_ne_univ_and_isStalled`, `IsFort`, `isFort_iff_ncard`,
  `isFort_iff_isProperStalledZeroForcingSet_compl`,
  `isProperStalledZeroForcingSet_iff_isFort_compl`, `IsMinimalFort`,
  `IsFort.exists_subset_isMinimalFort`, `exists_isMinimalFort`, `IsMinimumFort`,
  `isMinimumFort_iff_isMaximumFailedZeroForcingSet_compl`, `IsMinimumFort.isMinimalFort`,
  `IsMinimumFort.ncard_add_failedZeroForcingNumber_eq_natCard`.
- **Zero blocking, minimal zero forcing, and well-failed / well-forced graphs**:
  `IsZeroBlockingSet`, `IsMinimalZeroBlockingSet`, `isMinimalZeroBlockingSet_iff_sdiff_singleton`,
  `IsMinimumZeroBlockingSet`, `IsMinimumZeroForcingSet.isMinimalZeroForcingSet`,
  `exists_subset_isMinimalZeroForcingSet`, `IsWellFailed`, `IsWellForced`.
- **Four-way equivalence and well-failed characterizations**:
  `isMaximalStalledZeroForcingSet_iff_isMaximalFailedZeroForcingSet`,
  `isMaximalFailedZeroForcingSet_iff_isMinimalFort_compl`,
  `isMinimalFort_iff_isMaximalFailedZeroForcingSet_compl`,
  `isMaximalFailedZeroForcingSet_iff_isMinimalZeroBlockingSet_compl`,
  `tfae_isMaximalStalled_isMaximalFailed_isMinimalFort_isMinimalZeroBlocking`,
  `isWellFailed_iff_forall_isMinimalFort_isMinimumFort`,
  `isWellFailed_iff_forall_isMinimalFort_ncard_eq`,
  `isWellFailed_iff_forall_isMinimalZeroBlockingSet_isMinimumZeroBlockingSet`.
- **Double pendants and path classification**: `AreDoublePendants`, `HasDoublePendant`,
  `hasDoublePendant_iff_two_le_ncard_leafNeighbors`, `AreDoublePendants.isMinimalFort_pair`,
  `AreDoublePendants.isMaximalFailedZeroForcingSet_compl_pair`,
  `AreDoublePendants.eq_compl_pair_of_isMaximalFailedZeroForcingSet`,
  `AreDoublePendants.eq_pair_of_isMinimalFort`, `pathStandardBlueSet`, `pathStandardWhiteSet`,
  `ncard_pathStandardBlueSet`, `ncard_pathStandardWhiteSet`,
  `isMaximumFailedZeroForcingSet_pathStandardBlueSet`,
  `isMaximalFailedZeroForcingSet_pathStandardBlueSet`, `isMinimumFort_pathStandardWhiteSet`,
  `isMinimalFort_pathStandardWhiteSet`, `isWellFailed_pathGraph_iff`,
  `isWellFailed_iff_of_iso_pathGraph`.

## Source correspondence

`arXiv:2501.19357v1` (`notes_on_well_failed_15.tex`, Section 1, lines 55–135):
- Section 1.1 (Definitions 1.1–1.2, lines 58–80, 132): set-class predicates, forts, zero blocking
  sets, and well-forced graphs.
- Lemma 1.3 (`\label{lem:equivalent}`, lines 84–100) and Definition 1.4 (lines 102–106):
  `tfae_isMaximalStalled_isMaximalFailed_isMinimalFort_isMinimalZeroBlocking`, `IsWellFailed`, and
  fort / zero-blocking equivalences.
- Observation 1.5 (`\label{obs:doublependants}`, lines 58, 110–112): `AreDoublePendants`,
  `HasDoublePendant`, and minimal-fort / maximal-failed uniqueness.
- Proposition 1.6 and Lemma 1.7 (`\label{lem:path}`, lines 114–130): `pathStandardBlueSet`,
  `pathStandardWhiteSet`, `isMinimumFort_pathStandardWhiteSet`, and `isWellFailed_pathGraph_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_19357

open SimpleGraph

/-! ### 1. Complementary and Extremal Zero Forcing Set Classes -/

section SetClasses

variable {V W : Type*}

private lemma image_compl_eq {α β : Type*} {f : α → β} (hf : Function.Bijective f) (S : Set α) :
    f '' Sᶜ = (f '' S)ᶜ := by
  ext y; obtain ⟨x, rfl⟩ := hf.surjective y; simp [hf.injective.mem_set_image]

private lemma image_symm_image_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : Set W) : e '' (e.symm '' T) = T := by
  ext x; refine ⟨?_, fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz

private lemma forall_ssubset_not_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {P : Set V → Prop} {Q : Set W → Prop} (hPQ : ∀ A, Q (e '' A) ↔ P A) (S : Set V) :
    (∀ U, U ⊂ e '' S → ¬ Q U) ↔ ∀ A, A ⊂ S → ¬ P A := by
  refine ⟨fun h A hAS hA ↦ h (e '' A) (e.injective.image_strictMono hAS) ((hPQ A).mpr hA),
    fun h U hUS hU ↦ ?_⟩
  have hsub : e.symm '' U ⊂ S := by
    simpa [Set.image_image] using e.symm.injective.image_strictMono hUS
  exact h (e.symm '' U) hsub ((hPQ _).mp (by rwa [image_symm_image_eq]))

private lemma forall_ncard_le_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {P : Set V → Prop} {Q : Set W → Prop} (hPQ : ∀ A, Q (e '' A) ↔ P A) (S : Set V) :
    (∀ U, Q U → S.ncard ≤ U.ncard) ↔ ∀ A, P A → S.ncard ≤ A.ncard := by
  refine ⟨fun h A hA ↦ ?_, fun h U hU ↦ ?_⟩
  · simpa [Set.ncard_image_of_injective A e.injective] using h (e '' A) ((hPQ A).mpr hA)
  · simpa [Set.ncard_image_of_injective U e.symm.injective] using
      h (e.symm '' U) ((hPQ _).mp (by rwa [image_symm_image_eq]))

/-- Graph isomorphisms preserve and reflect proper stalled zero forcing sets under direct image. -/
theorem isProperStalledZeroForcingSet_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsProperStalledZeroForcingSet (e '' S) ↔ G.IsProperStalledZeroForcingSet S := by
  rw [isProperStalledZeroForcingSet_iff, isProperStalledZeroForcingSet_iff,
    e.isStalledZeroForcingSet_image_iff]
  exact and_congr_left fun _ ↦ ⟨fun h hS ↦ h (by rw [hS, Set.image_univ, e.surjective.range_eq]),
    fun h himg ↦ h (Set.eq_univ_iff_forall.mpr fun v ↦
      e.injective.mem_set_image.mp (himg ▸ Set.mem_univ (e v)))⟩

/-- Graph isomorphisms preserve and reflect maximum failed zero forcing sets under direct image. -/
theorem isMaximumFailedZeroForcingSet_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMaximumFailedZeroForcingSet (e '' S) ↔ G.IsMaximumFailedZeroForcingSet S := by
  rw [isMaximumFailedZeroForcingSet_iff, isMaximumFailedZeroForcingSet_iff,
    e.isFailedZeroForcingSet_image_iff, Set.ncard_image_of_injective S e.injective]
  refine and_congr_right fun _ ↦ ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · simpa [Set.ncard_image_of_injective T e.injective] using
      h (e '' T) ((e.isFailedZeroForcingSet_image_iff T).mpr hT)
  · simpa [Set.ncard_image_of_injective T e.symm.injective] using
      h (e.symm '' T) ((e.symm.isFailedZeroForcingSet_image_iff T).mpr hT)

/-- Graph isomorphisms preserve and reflect minimum zero forcing sets under direct image. -/
theorem isMinimumZeroForcingSet_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMinimumZeroForcingSet (e '' S) ↔ G.IsMinimumZeroForcingSet S := by
  rw [isMinimumZeroForcingSet_iff, isMinimumZeroForcingSet_iff,
    e.isZeroForcingSet_image_iff, Set.ncard_image_of_injective S e.injective]
  exact and_congr_right fun _ ↦ forall_ncard_le_image_iff e e.isZeroForcingSet_image_iff S

/-- A vertex subset `S` of `G` is a **maximal stalled zero forcing set** if `S` is a proper stalled
zero forcing set and is not strictly contained in any proper stalled zero forcing set. -/
def IsMaximalStalledZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsProperStalledZeroForcingSet S ∧ ∀ T, S ⊂ T → ¬ G.IsProperStalledZeroForcingSet T
lemma isMaximalStalledZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    IsMaximalStalledZeroForcingSet G S =
      (G.IsProperStalledZeroForcingSet S ∧ ∀ T, S ⊂ T → ¬ G.IsProperStalledZeroForcingSet T) := rfl
@[simp, grind =] lemma isMaximalStalledZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    IsMaximalStalledZeroForcingSet G S ↔
      G.IsProperStalledZeroForcingSet S ∧ ∀ T, S ⊂ T → ¬ G.IsProperStalledZeroForcingSet T :=
  Iff.rfl
lemma IsMaximalStalledZeroForcingSet.isProperStalledZeroForcingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsMaximalStalledZeroForcingSet G S) : G.IsProperStalledZeroForcingSet S := hS.1
lemma IsMaximalStalledZeroForcingSet.ne_univ {G : SimpleGraph V} {S : Set V}
    (hS : IsMaximalStalledZeroForcingSet G S) : S ≠ Set.univ := hS.1.1
lemma IsMaximalStalledZeroForcingSet.isStalledZeroForcingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsMaximalStalledZeroForcingSet G S) : G.IsStalledZeroForcingSet S := hS.1.2
lemma IsMaximalStalledZeroForcingSet.isFailedZeroForcingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsMaximalStalledZeroForcingSet G S) : G.IsFailedZeroForcingSet S :=
  hS.1.isFailedZeroForcingSet

/-- Explicit stalled-set characterization of `IsMaximalStalledZeroForcingSet` separating
`S ≠ Set.univ`, stalledness of `S`, and non-stalledness of every proper superset `T ≠ Set.univ`. -/
theorem isMaximalStalledZeroForcingSet_iff_ne_univ_and_isStalled (G : SimpleGraph V) (S : Set V) :
    IsMaximalStalledZeroForcingSet G S ↔
      S ≠ Set.univ ∧ G.IsStalledZeroForcingSet S ∧
        ∀ T, S ⊂ T → T ≠ Set.univ → ¬ G.IsStalledZeroForcingSet T := by
  simp only [isMaximalStalledZeroForcingSet_iff, isProperStalledZeroForcingSet_iff, not_and,
    and_assoc]

/-- Graph isomorphisms preserve and reflect maximal stalled zero forcing sets under direct image. -/
theorem isMaximalStalledZeroForcingSet_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsMaximalStalledZeroForcingSet H (e '' S) ↔ IsMaximalStalledZeroForcingSet G S := by
  rw [isMaximalStalledZeroForcingSet_iff, isMaximalStalledZeroForcingSet_iff,
    isProperStalledZeroForcingSet_image_iff_of_iso e]
  refine and_congr_right fun _ ↦ ⟨fun h T hST hT ↦ ?_, fun h T hST hT ↦ ?_⟩
  · exact h (e '' T) (e.injective.image_strictMono hST)
      ((isProperStalledZeroForcingSet_image_iff_of_iso e T).mpr hT)
  · exact h (e.symm '' T) (by simpa [Set.image_image] using e.symm.injective.image_strictMono hST)
      ((isProperStalledZeroForcingSet_image_iff_of_iso e.symm T).mpr hT)

/-- A vertex subset `W` of `G` is a **fort** if `W` is nonempty and no vertex `v ∉ W` has a unique
neighbor in `W`. -/
def IsFort (G : SimpleGraph V) (W : Set V) : Prop :=
  W.Nonempty ∧ ∀ v ∉ W, ¬ ∃! w, G.Adj v w ∧ w ∈ W
lemma isFort_def (G : SimpleGraph V) (W : Set V) :
    IsFort G W = (W.Nonempty ∧ ∀ v ∉ W, ¬ ∃! w, G.Adj v w ∧ w ∈ W) := rfl
@[simp, grind =] lemma isFort_iff (G : SimpleGraph V) (W : Set V) :
    IsFort G W ↔ W.Nonempty ∧ ∀ v ∉ W, ¬ ∃! w, G.Adj v w ∧ w ∈ W := Iff.rfl
lemma IsFort.nonempty {G : SimpleGraph V} {W : Set V} (hW : IsFort G W) : W.Nonempty := hW.1
lemma not_isFort_empty (G : SimpleGraph V) : ¬ IsFort G ∅ := fun h ↦ Set.not_nonempty_empty h.1
lemma isFort_univ [Nonempty V] (G : SimpleGraph V) : IsFort G Set.univ :=
  ⟨Set.univ_nonempty, fun _ hv ↦ (hv (Set.mem_univ _)).elim⟩

/-- If `W` is a fort of `G` and `v ∉ W` is adjacent to `w ∈ W`, then `v` has another neighbor
`w' ∈ W` distinct from `w`. -/
theorem IsFort.exists_ne_adj_mem_of_adj {G : SimpleGraph V} {W : Set V} (hW : IsFort G W)
    {v w : V} (hv : v ∉ W) (hw : w ∈ W) (hadj : G.Adj v w) :
    ∃ w' ∈ W, w' ≠ w ∧ G.Adj v w' := by
  by_contra hno; push Not at hno
  exact hW.2 v hv ⟨w, ⟨hadj, hw⟩, fun w' ⟨hadj', hw'⟩ ↦ by_contra fun hne ↦ hno w' hw' hne hadj'⟩

/-- Cardinality characterization of forts: `W` is a fort of `G` if and only if `W` is nonempty and
`(G.neighborSet v ∩ W).ncard ≠ 1` for every `v ∉ W`. -/
theorem isFort_iff_ncard {G : SimpleGraph V} {W : Set V} :
    IsFort G W ↔ W.Nonempty ∧ ∀ v ∉ W, (G.neighborSet v ∩ W).ncard ≠ 1 := by
  rw [isFort_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ not_congr ?_
  rw [Set.ncard_eq_one]
  refine ⟨fun ⟨w, ⟨hadj, hw⟩, huniq⟩ ↦ ⟨w, Set.ext fun u ↦
      ⟨fun ⟨hau, hu⟩ ↦ huniq u ⟨hau, hu⟩, fun hu ↦ hu ▸ ⟨hadj, hw⟩⟩⟩,
    fun ⟨w, heq⟩ ↦ ?_⟩
  have hw : w ∈ G.neighborSet v ∩ W := heq ▸ Set.mem_singleton w
  exact ⟨w, hw, fun u hu ↦ Set.mem_singleton_iff.mp (heq ▸ hu)⟩

/-- A set `W` is a fort of `G` if and only if its complement `Wᶜ` is a proper stalled zero forcing
set of `G`. -/
theorem isFort_iff_isProperStalledZeroForcingSet_compl {G : SimpleGraph V} {W : Set V} :
    IsFort G W ↔ G.IsProperStalledZeroForcingSet Wᶜ := by
  rw [isFort_iff, isProperStalledZeroForcingSet_iff, Set.nonempty_iff_ne_empty,
    isStalledZeroForcingSet_iff_forall_not_zeroForces]
  refine and_congr (not_congr Set.compl_univ_iff.symm)
    ⟨fun h u w hzf ↦ ?_, fun h v hv ⟨w, ⟨hvw, hw⟩, huniq⟩ ↦ ?_⟩
  · rw [zeroForces_iff] at hzf
    exact h u hzf.1 ⟨w, ⟨hzf.2.2.1, Set.notMem_compl_iff.mp hzf.2.1⟩,
      fun z ⟨huz, hz⟩ ↦ hzf.2.2.2 z huz (Set.notMem_compl_iff.mpr hz)⟩
  · exact h v w (by rw [zeroForces_iff]; exact ⟨hv, Set.notMem_compl_iff.mpr hw, hvw,
      fun z hvz hz ↦ huniq z ⟨hvz, Set.notMem_compl_iff.mp hz⟩⟩)

/-- A set `S` is a proper stalled zero forcing set of `G` if and only if its complement `Sᶜ` is a
fort of `G`. -/
theorem isProperStalledZeroForcingSet_iff_isFort_compl {G : SimpleGraph V} {S : Set V} :
    G.IsProperStalledZeroForcingSet S ↔ IsFort G Sᶜ := by
  rw [isFort_iff_isProperStalledZeroForcingSet_compl, compl_compl]

/-- Graph isomorphisms preserve and reflect forts under direct image. -/
theorem isFort_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (U : Set V) : IsFort H (e '' U) ↔ IsFort G U := by
  rw [isFort_iff_isProperStalledZeroForcingSet_compl,
    isFort_iff_isProperStalledZeroForcingSet_compl, ← image_compl_eq e.bijective,
    isProperStalledZeroForcingSet_image_iff_of_iso e]

/-- A vertex subset `W` of `G` is a **minimal fort** if `W` is a fort that contains no fort as a
strict subset. -/
def IsMinimalFort (G : SimpleGraph V) (W : Set V) : Prop :=
  IsFort G W ∧ ∀ U, U ⊂ W → ¬ IsFort G U
lemma isMinimalFort_def (G : SimpleGraph V) (W : Set V) :
    IsMinimalFort G W = (IsFort G W ∧ ∀ U, U ⊂ W → ¬ IsFort G U) := rfl
@[simp, grind =] lemma isMinimalFort_iff (G : SimpleGraph V) (W : Set V) :
    IsMinimalFort G W ↔ IsFort G W ∧ ∀ U, U ⊂ W → ¬ IsFort G U := Iff.rfl
lemma IsMinimalFort.isFort {G : SimpleGraph V} {W : Set V} (hW : IsMinimalFort G W) :
    IsFort G W := hW.1
lemma IsMinimalFort.nonempty {G : SimpleGraph V} {W : Set V} (hW : IsMinimalFort G W) :
    W.Nonempty := hW.1.1
lemma IsMinimalFort.eq_of_isFort_subset {G : SimpleGraph V} {W U : Set V}
    (hW : IsMinimalFort G W) (hU : IsFort G U) (hUW : U ⊆ W) : U = W :=
  hUW.eq_or_ssubset.resolve_right fun hss ↦ hW.2 U hss hU

/-- Every fort in a finite graph contains a minimal fort. -/
theorem IsFort.exists_subset_isMinimalFort [Finite V] {G : SimpleGraph V} {W : Set V}
    (hW : IsFort G W) : ∃ U ⊆ W, IsMinimalFort G U := by
  obtain ⟨U, hUW, hU, hcard⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ U ⊆ W, IsFort G U ∧ U.ncard = k})
    ⟨W.ncard, W, Set.Subset.rfl, hW, rfl⟩
  refine ⟨U, hUW, hU, fun U' hU' hfort ↦ ?_⟩
  exact absurd (hcard ▸ Nat.sInf_le ⟨U', hU'.subset.trans hUW, hfort, rfl⟩)
    (not_le_of_gt (Set.ncard_lt_ncard hU' (Set.toFinite U)))

/-- Every finite nonempty graph admits at least one minimal fort. -/
theorem exists_isMinimalFort [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ W : Set V, IsMinimalFort G W :=
  let ⟨W, _, hW⟩ := (isFort_univ G).exists_subset_isMinimalFort; ⟨W, hW⟩

/-- Graph isomorphisms preserve and reflect minimal forts under direct image. -/
theorem isMinimalFort_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (U : Set V) : IsMinimalFort H (e '' U) ↔ IsMinimalFort G U := by
  rw [isMinimalFort_iff, isMinimalFort_iff, isFort_image_iff_of_iso e]
  exact and_congr_right fun _ ↦ forall_ssubset_not_image_iff e (isFort_image_iff_of_iso e) U

/-- A vertex subset `W` of `G` is a **minimum fort** if `W` is a fort of minimum cardinality among
all forts of `G`. -/
def IsMinimumFort (G : SimpleGraph V) (W : Set V) : Prop :=
  IsFort G W ∧ ∀ U, IsFort G U → W.ncard ≤ U.ncard
lemma isMinimumFort_def (G : SimpleGraph V) (W : Set V) :
    IsMinimumFort G W = (IsFort G W ∧ ∀ U, IsFort G U → W.ncard ≤ U.ncard) := rfl
@[simp, grind =] lemma isMinimumFort_iff (G : SimpleGraph V) (W : Set V) :
    IsMinimumFort G W ↔ IsFort G W ∧ ∀ U, IsFort G U → W.ncard ≤ U.ncard := Iff.rfl
lemma IsMinimumFort.isFort {G : SimpleGraph V} {W : Set V} (hW : IsMinimumFort G W) :
    IsFort G W := hW.1
lemma IsMinimumFort.nonempty {G : SimpleGraph V} {W : Set V} (hW : IsMinimumFort G W) :
    W.Nonempty := hW.1.1

/-- Every minimum fort in a finite graph is a minimal fort. -/
theorem IsMinimumFort.isMinimalFort [Finite V] {G : SimpleGraph V} {W : Set V}
    (hW : IsMinimumFort G W) : IsMinimalFort G W :=
  ⟨hW.1, fun U hUW hU ↦ absurd (hW.2 U hU) (not_le_of_gt (Set.ncard_lt_ncard hUW (Set.toFinite W)))⟩

/-- On a finite graph, `W` is a minimum fort of `G` if and only if its complement `Wᶜ` is a
maximum failed zero forcing set of `G`. -/
theorem isMinimumFort_iff_isMaximumFailedZeroForcingSet_compl [Finite V] {G : SimpleGraph V}
    {W : Set V} : IsMinimumFort G W ↔ G.IsMaximumFailedZeroForcingSet Wᶜ := by
  refine ⟨fun ⟨hW, hmin⟩ ↦
      ⟨(isFort_iff_isProperStalledZeroForcingSet_compl.mp hW).isFailedZeroForcingSet,
        fun T hT ↦ ?_⟩,
    fun hmax ↦
      ⟨isFort_iff_isProperStalledZeroForcingSet_compl.mpr hmax.isProperStalledZeroForcingSet,
        fun U hU ↦ ?_⟩⟩
  · set C := G.zeroForcingClosure T
    have hC_prop : G.IsProperStalledZeroForcingSet C :=
      ⟨by rwa [isFailedZeroForcingSet_iff, isZeroForcingSet_iff] at hT,
        G.isStalledZeroForcingSet_zeroForcingClosure T⟩
    have hW_le : W.ncard ≤ Cᶜ.ncard :=
      hmin Cᶜ (isProperStalledZeroForcingSet_iff_isFort_compl.mp hC_prop)
    have hTC : T.ncard ≤ C.ncard :=
      Set.ncard_le_ncard (G.subset_zeroForcingClosure T) (Set.toFinite C)
    have hsumW := Set.ncard_add_ncard_compl W
    have hsumC := Set.ncard_add_ncard_compl C
    omega
  · have hle := hmax.2 Uᶜ
      (isFort_iff_isProperStalledZeroForcingSet_compl.mp hU).isFailedZeroForcingSet
    have hsumW := Set.ncard_add_ncard_compl W
    have hsumU := Set.ncard_add_ncard_compl U
    omega

/-- On a finite graph, `S` is a maximum failed zero forcing set of `G` if and only if `Sᶜ` is a
minimum fort of `G`. -/
theorem isMaximumFailedZeroForcingSet_iff_isMinimumFort_compl [Finite V] {G : SimpleGraph V}
    {S : Set V} : G.IsMaximumFailedZeroForcingSet S ↔ IsMinimumFort G Sᶜ := by
  rw [isMinimumFort_iff_isMaximumFailedZeroForcingSet_compl, compl_compl]

/-- Every finite nonempty graph admits a minimum fort. -/
theorem exists_isMinimumFort [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ W : Set V, IsMinimumFort G W :=
  let ⟨S, hS⟩ := G.exists_isMaximumFailedZeroForcingSet
  ⟨Sᶜ, isMaximumFailedZeroForcingSet_iff_isMinimumFort_compl.mp hS⟩

/-- Every minimum fort `W` of a finite graph satisfies
`W.ncard + G.failedZeroForcingNumber = Nat.card V`. -/
theorem IsMinimumFort.ncard_add_failedZeroForcingNumber_eq_natCard [Finite V] {G : SimpleGraph V}
    {W : Set V} (hW : IsMinimumFort G W) :
    W.ncard + G.failedZeroForcingNumber = Nat.card V := by
  have hmax := isMinimumFort_iff_isMaximumFailedZeroForcingSet_compl.mp hW
  rw [← (isMaximumFailedZeroForcingSet_iff_ncard_eq.mp hmax).2]
  exact Set.ncard_add_ncard_compl W

/-- Graph isomorphisms preserve and reflect minimum forts under direct image. -/
theorem isMinimumFort_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (U : Set V) : IsMinimumFort H (e '' U) ↔ IsMinimumFort G U := by
  rw [isMinimumFort_iff, isMinimumFort_iff, isFort_image_iff_of_iso e,
    Set.ncard_image_of_injective U e.injective]
  exact and_congr_right fun _ ↦ forall_ncard_le_image_iff e (isFort_image_iff_of_iso e) U

/-- A vertex subset `B` of `G` is a **zero blocking set** if its complement `Bᶜ` is a failed zero
forcing set of `G`. -/
def IsZeroBlockingSet (G : SimpleGraph V) (B : Set V) : Prop := G.IsFailedZeroForcingSet Bᶜ
lemma isZeroBlockingSet_def (G : SimpleGraph V) (B : Set V) :
    IsZeroBlockingSet G B = G.IsFailedZeroForcingSet Bᶜ := rfl
@[simp, grind =] lemma isZeroBlockingSet_iff (G : SimpleGraph V) (B : Set V) :
    IsZeroBlockingSet G B ↔ G.IsFailedZeroForcingSet Bᶜ := Iff.rfl
lemma IsZeroBlockingSet.nonempty {G : SimpleGraph V} {B : Set V} (hB : IsZeroBlockingSet G B) :
    B.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hB.ne_univ (by simp [h])
lemma IsZeroBlockingSet.mono {G : SimpleGraph V} {B B' : Set V}
    (hB : IsZeroBlockingSet G B) (hBB' : B ⊆ B') : IsZeroBlockingSet G B' :=
  hB.anti (Set.compl_subset_compl.mpr hBB')
lemma IsFort.isZeroBlockingSet {G : SimpleGraph V} {W : Set V} (hW : IsFort G W) :
    IsZeroBlockingSet G W :=
  (isFort_iff_isProperStalledZeroForcingSet_compl.mp hW).isFailedZeroForcingSet

/-- A set `B` is a zero blocking set of `G` if and only if `Bᶜ` is not a zero forcing set. -/
theorem isZeroBlockingSet_iff_not_isZeroForcingSet_compl (G : SimpleGraph V) (B : Set V) :
    IsZeroBlockingSet G B ↔ ¬ G.IsZeroForcingSet Bᶜ :=
  isFailedZeroForcingSet_iff G Bᶜ

/-- Graph isomorphisms preserve and reflect zero blocking sets under direct image. -/
theorem isZeroBlockingSet_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) : IsZeroBlockingSet H (e '' B) ↔ IsZeroBlockingSet G B := by
  rw [isZeroBlockingSet_iff, isZeroBlockingSet_iff, ← image_compl_eq e.bijective,
    e.isFailedZeroForcingSet_image_iff]

/-- A vertex subset `B` of `G` is a **minimal zero blocking set** if `B` is a zero blocking set and
contains no strict subset that is a zero blocking set. -/
def IsMinimalZeroBlockingSet (G : SimpleGraph V) (B : Set V) : Prop :=
  IsZeroBlockingSet G B ∧ ∀ U, U ⊂ B → ¬ IsZeroBlockingSet G U
lemma isMinimalZeroBlockingSet_def (G : SimpleGraph V) (B : Set V) :
    IsMinimalZeroBlockingSet G B =
      (IsZeroBlockingSet G B ∧ ∀ U, U ⊂ B → ¬ IsZeroBlockingSet G U) := rfl
@[simp, grind =] lemma isMinimalZeroBlockingSet_iff (G : SimpleGraph V) (B : Set V) :
    IsMinimalZeroBlockingSet G B ↔
      IsZeroBlockingSet G B ∧ ∀ U, U ⊂ B → ¬ IsZeroBlockingSet G U := Iff.rfl

/-- Single-vertex removal characterization: `B` is a minimal zero blocking set if and only if `B`
is a zero blocking set and removing any vertex `v ∈ B` destroys the zero blocking property. -/
theorem isMinimalZeroBlockingSet_iff_sdiff_singleton (G : SimpleGraph V) (B : Set V) :
    IsMinimalZeroBlockingSet G B ↔
      IsZeroBlockingSet G B ∧ ∀ v ∈ B, ¬ IsZeroBlockingSet G (B \ {v}) := by
  refine ⟨fun ⟨hB, hmin⟩ ↦ ⟨hB, fun v hv ↦ hmin (B \ {v}) (Set.sdiff_singleton_ssubset.mpr hv)⟩,
    fun ⟨hB, hrem⟩ ↦ ⟨hB, fun U hUB hU ↦ ?_⟩⟩
  obtain ⟨v, hvB, hvU⟩ := Set.exists_of_ssubset hUB
  exact hrem v hvB (hU.mono (Set.subset_sdiff_singleton hUB.subset hvU))

/-- Graph isomorphisms preserve and reflect minimal zero blocking sets under direct image. -/
theorem isMinimalZeroBlockingSet_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) :
    IsMinimalZeroBlockingSet H (e '' B) ↔ IsMinimalZeroBlockingSet G B := by
  rw [isMinimalZeroBlockingSet_iff, isMinimalZeroBlockingSet_iff,
    isZeroBlockingSet_image_iff_of_iso e]
  exact and_congr_right fun _ ↦
    forall_ssubset_not_image_iff e (isZeroBlockingSet_image_iff_of_iso e) B

/-- A vertex subset `B` of `G` is a **minimum zero blocking set** if `B` is a zero blocking set of
minimum cardinality among all zero blocking sets of `G`. -/
def IsMinimumZeroBlockingSet (G : SimpleGraph V) (B : Set V) : Prop :=
  IsZeroBlockingSet G B ∧ ∀ U, IsZeroBlockingSet G U → B.ncard ≤ U.ncard
lemma isMinimumZeroBlockingSet_def (G : SimpleGraph V) (B : Set V) :
    IsMinimumZeroBlockingSet G B =
      (IsZeroBlockingSet G B ∧ ∀ U, IsZeroBlockingSet G U → B.ncard ≤ U.ncard) := rfl
@[simp, grind =] lemma isMinimumZeroBlockingSet_iff (G : SimpleGraph V) (B : Set V) :
    IsMinimumZeroBlockingSet G B ↔
      IsZeroBlockingSet G B ∧ ∀ U, IsZeroBlockingSet G U → B.ncard ≤ U.ncard := Iff.rfl

/-- Every minimum zero blocking set in a finite graph is a minimal zero blocking set. -/
theorem IsMinimumZeroBlockingSet.isMinimalZeroBlockingSet [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : IsMinimumZeroBlockingSet G B) : IsMinimalZeroBlockingSet G B :=
  ⟨hB.1, fun U hUB hU ↦ absurd (hB.2 U hU) (not_le_of_gt (Set.ncard_lt_ncard hUB (Set.toFinite B)))⟩

/-- On a finite graph, `B` is a minimum zero blocking set if and only if `Bᶜ` is a maximum failed
zero forcing set. -/
theorem isMinimumZeroBlockingSet_iff_isMaximumFailedZeroForcingSet_compl [Finite V]
    {G : SimpleGraph V} {B : Set V} :
    IsMinimumZeroBlockingSet G B ↔ G.IsMaximumFailedZeroForcingSet Bᶜ := by
  rw [isMinimumZeroBlockingSet_iff, isMaximumFailedZeroForcingSet_iff, isZeroBlockingSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T hT ↦ ?_, fun h U hU ↦ ?_⟩
  · have hle := h Tᶜ (by rwa [isZeroBlockingSet_iff, compl_compl])
    have hsumB := Set.ncard_add_ncard_compl B; have hsumT := Set.ncard_add_ncard_compl T; omega
  · have hle := h Uᶜ hU
    have hsumB := Set.ncard_add_ncard_compl B; have hsumU := Set.ncard_add_ncard_compl U; omega

/-- On a finite graph, minimum zero blocking sets and minimum forts coincide. -/
theorem isMinimumZeroBlockingSet_iff_isMinimumFort [Finite V] {G : SimpleGraph V} {B : Set V} :
    IsMinimumZeroBlockingSet G B ↔ IsMinimumFort G B :=
  isMinimumZeroBlockingSet_iff_isMaximumFailedZeroForcingSet_compl.trans
    isMinimumFort_iff_isMaximumFailedZeroForcingSet_compl.symm

/-- Every minimum zero forcing set in a finite graph is a minimal zero forcing set. -/
theorem IsMinimumZeroForcingSet.isMinimalZeroForcingSet [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsMinimumZeroForcingSet S) : G.IsMinimalZeroForcingSet S :=
  ⟨hS.1, fun T hTS hT ↦ absurd (hS.2 T hT) (not_le_of_gt (Set.ncard_lt_ncard hTS (Set.toFinite S)))⟩

/-- Every zero forcing set in a finite graph contains a minimal zero forcing set. -/
theorem exists_subset_isMinimalZeroForcingSet [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsZeroForcingSet S) : ∃ T ⊆ S, G.IsMinimalZeroForcingSet T := by
  obtain ⟨T, hTS, hT, hcard⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ T ⊆ S, G.IsZeroForcingSet T ∧ T.ncard = k})
    ⟨S.ncard, S, Set.Subset.rfl, hS, rfl⟩
  refine ⟨T, hTS, hT, fun T' hT' hzf ↦ ?_⟩
  exact absurd (hcard ▸ Nat.sInf_le ⟨T', hT'.subset.trans hTS, hzf, rfl⟩)
    (not_le_of_gt (Set.ncard_lt_ncard hT' (Set.toFinite T)))

/-- A graph `G` is **well-failed** if every maximal failed zero forcing set of `G` is a maximum
failed zero forcing set of `G`. -/
def IsWellFailed (G : SimpleGraph V) : Prop :=
  ∀ S, G.IsMaximalFailedZeroForcingSet S → G.IsMaximumFailedZeroForcingSet S
lemma isWellFailed_def (G : SimpleGraph V) :
    IsWellFailed G = ∀ S, G.IsMaximalFailedZeroForcingSet S → G.IsMaximumFailedZeroForcingSet S :=
  rfl
@[simp, grind =] lemma isWellFailed_iff (G : SimpleGraph V) :
    IsWellFailed G ↔ ∀ S, G.IsMaximalFailedZeroForcingSet S → G.IsMaximumFailedZeroForcingSet S :=
  Iff.rfl

/-- Graph isomorphisms preserve the `IsWellFailed` property. -/
theorem isWellFailed_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsWellFailed G ↔ IsWellFailed H := by
  rw [isWellFailed_iff, isWellFailed_iff]
  refine ⟨fun h T hT ↦ ?_, fun h S hS ↦ (isMaximumFailedZeroForcingSet_image_iff_of_iso e S).mp
    (h (e '' S) ((e.isMaximalFailedZeroForcingSet_image_iff S).mpr hS))⟩
  rw [← image_symm_image_eq e T] at hT ⊢
  exact (isMaximumFailedZeroForcingSet_image_iff_of_iso e _).mpr
    (h _ ((e.isMaximalFailedZeroForcingSet_image_iff _).mp hT))

/-- A graph `G` is **well-forced** if every minimal zero forcing set of `G` is a minimum zero
forcing set of `G`. -/
def IsWellForced (G : SimpleGraph V) : Prop :=
  ∀ S, G.IsMinimalZeroForcingSet S → G.IsMinimumZeroForcingSet S
lemma isWellForced_def (G : SimpleGraph V) :
    IsWellForced G = ∀ S, G.IsMinimalZeroForcingSet S → G.IsMinimumZeroForcingSet S := rfl
@[simp, grind =] lemma isWellForced_iff (G : SimpleGraph V) :
    IsWellForced G ↔ ∀ S, G.IsMinimalZeroForcingSet S → G.IsMinimumZeroForcingSet S := Iff.rfl

/-- Graph isomorphisms preserve the `IsWellForced` property. -/
theorem isWellForced_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsWellForced G ↔ IsWellForced H := by
  rw [isWellForced_iff, isWellForced_iff]
  refine ⟨fun h T hT ↦ ?_, fun h S hS ↦ (isMinimumZeroForcingSet_image_iff_of_iso e S).mp
    (h (e '' S) ((e.isMinimalZeroForcingSet_image_iff S).mpr hS))⟩
  rw [← image_symm_image_eq e T] at hT ⊢
  exact (isMinimumZeroForcingSet_image_iff_of_iso e _).mpr
    (h _ ((e.isMinimalZeroForcingSet_image_iff _).mp hT))

end SetClasses

/-! ### 2. Four-Way Extremal Equivalence and Well-Failed Characterizations -/

section Equivalences

variable {V : Type*}

private lemma compl_ssubset_compl_of_ssubset {A B : Set V} (h : A ⊂ B) : Bᶜ ⊂ Aᶜ :=
  ⟨Set.compl_subset_compl.mpr h.subset, fun hsub ↦ h.not_subset (Set.compl_subset_compl.mp hsub)⟩

/-- A set `S` is a maximal stalled zero forcing set of `G` if and only if its complement `Sᶜ` is a
minimal fort of `G`. -/
theorem isMaximalStalledZeroForcingSet_iff_isMinimalFort_compl {G : SimpleGraph V} {S : Set V} :
    IsMaximalStalledZeroForcingSet G S ↔ IsMinimalFort G Sᶜ := by
  rw [isMaximalStalledZeroForcingSet_iff, isMinimalFort_iff,
    isProperStalledZeroForcingSet_iff_isFort_compl]
  refine and_congr_right fun _ ↦ ⟨fun h U hUS hU ↦ ?_, fun h T hST hT ↦ ?_⟩
  · exact h Uᶜ (compl_compl S ▸ compl_ssubset_compl_of_ssubset hUS)
      (isFort_iff_isProperStalledZeroForcingSet_compl.mp hU)
  · exact h Tᶜ (compl_ssubset_compl_of_ssubset hST)
      (isProperStalledZeroForcingSet_iff_isFort_compl.mp hT)

/-- A set `W` is a minimal fort of `G` if and only if its complement `Wᶜ` is a maximal stalled
zero forcing set of `G`. -/
theorem isMinimalFort_iff_isMaximalStalledZeroForcingSet_compl {G : SimpleGraph V} {W : Set V} :
    IsMinimalFort G W ↔ IsMaximalStalledZeroForcingSet G Wᶜ := by
  rw [isMaximalStalledZeroForcingSet_iff_isMinimalFort_compl, compl_compl]

/-- A set `S` is a maximal failed zero forcing set of `G` if and only if its complement `Sᶜ` is a
minimal zero blocking set of `G`. -/
theorem isMaximalFailedZeroForcingSet_iff_isMinimalZeroBlockingSet_compl {G : SimpleGraph V}
    {S : Set V} : G.IsMaximalFailedZeroForcingSet S ↔ IsMinimalZeroBlockingSet G Sᶜ := by
  rw [isMaximalFailedZeroForcingSet_iff, isMinimalZeroBlockingSet_iff, isZeroBlockingSet_iff,
    compl_compl]
  refine and_congr_right fun _ ↦ ⟨fun h U hUS hU ↦ ?_, fun h T hST ↦ by_contra fun hT ↦ ?_⟩
  · rw [isZeroBlockingSet_iff] at hU
    exact hU (h Uᶜ (compl_compl S ▸ compl_ssubset_compl_of_ssubset hUS))
  · exact h Tᶜ (compl_ssubset_compl_of_ssubset hST)
      (by rwa [isZeroBlockingSet_iff, compl_compl])

/-- A set `B` is a minimal zero blocking set of `G` if and only if its complement `Bᶜ` is a
maximal failed zero forcing set of `G`. -/
theorem isMinimalZeroBlockingSet_iff_isMaximalFailedZeroForcingSet_compl {G : SimpleGraph V}
    {B : Set V} : IsMinimalZeroBlockingSet G B ↔ G.IsMaximalFailedZeroForcingSet Bᶜ := by
  rw [isMaximalFailedZeroForcingSet_iff_isMinimalZeroBlockingSet_compl, compl_compl]

/-- On a finite graph, a set `S` is a maximal stalled zero forcing set if and only if `S` is a
maximal failed zero forcing set. -/
theorem isMaximalStalledZeroForcingSet_iff_isMaximalFailedZeroForcingSet [Finite V]
    {G : SimpleGraph V} {S : Set V} :
    IsMaximalStalledZeroForcingSet G S ↔ G.IsMaximalFailedZeroForcingSet S := by
  refine ⟨fun hS ↦ ⟨hS.isFailedZeroForcingSet, fun T hST ↦ ?_⟩,
    fun hS ↦ ⟨hS.isProperStalledZeroForcingSet, fun T hST hT ↦
      hT.isFailedZeroForcingSet (hS.2 T hST)⟩⟩
  rw [isZeroForcingSet_iff]; by_contra hne
  exact hS.2 (G.zeroForcingClosure T) (hST.trans_subset (G.subset_zeroForcingClosure T))
    ⟨hne, G.isStalledZeroForcingSet_zeroForcingClosure T⟩

/-- On a finite graph, `S` is a maximal failed zero forcing set if and only if `Sᶜ` is a minimal
fort. -/
theorem isMaximalFailedZeroForcingSet_iff_isMinimalFort_compl [Finite V] {G : SimpleGraph V}
    {S : Set V} : G.IsMaximalFailedZeroForcingSet S ↔ IsMinimalFort G Sᶜ :=
  isMaximalStalledZeroForcingSet_iff_isMaximalFailedZeroForcingSet.symm.trans
    isMaximalStalledZeroForcingSet_iff_isMinimalFort_compl

/-- On a finite graph, `W` is a minimal fort if and only if `Wᶜ` is a maximal failed zero forcing
set. -/
theorem isMinimalFort_iff_isMaximalFailedZeroForcingSet_compl [Finite V] {G : SimpleGraph V}
    {W : Set V} : IsMinimalFort G W ↔ G.IsMaximalFailedZeroForcingSet Wᶜ := by
  rw [isMaximalFailedZeroForcingSet_iff_isMinimalFort_compl, compl_compl]

/-- On a finite graph, minimal forts and minimal zero blocking sets coincide. -/
theorem isMinimalFort_iff_isMinimalZeroBlockingSet [Finite V] {G : SimpleGraph V} {W : Set V} :
    IsMinimalFort G W ↔ IsMinimalZeroBlockingSet G W :=
  isMinimalFort_iff_isMaximalFailedZeroForcingSet_compl.trans
    isMinimalZeroBlockingSet_iff_isMaximalFailedZeroForcingSet_compl.symm

/-- **Four-way equivalence of extremal obstructions**: for any vertex subset `S` of a finite graph
`G`, the following four conditions are equivalent:
1. `S` is a maximal stalled zero forcing set;
2. `S` is a maximal failed zero forcing set;
3. `Sᶜ` is a minimal fort;
4. `Sᶜ` is a minimal zero blocking set. -/
theorem tfae_isMaximalStalled_isMaximalFailed_isMinimalFort_isMinimalZeroBlocking [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    [IsMaximalStalledZeroForcingSet G S,
     G.IsMaximalFailedZeroForcingSet S,
     IsMinimalFort G Sᶜ,
     IsMinimalZeroBlockingSet G Sᶜ].TFAE := by
  tfae_have 1 ↔ 2 := isMaximalStalledZeroForcingSet_iff_isMaximalFailedZeroForcingSet
  tfae_have 1 ↔ 3 := isMaximalStalledZeroForcingSet_iff_isMinimalFort_compl
  tfae_have 2 ↔ 4 := isMaximalFailedZeroForcingSet_iff_isMinimalZeroBlockingSet_compl
  tfae_finish

/-- On a finite graph, `G` is well-failed if and only if every minimal fort of `G` is a minimum
fort of `G`. -/
theorem isWellFailed_iff_forall_isMinimalFort_isMinimumFort [Finite V] {G : SimpleGraph V} :
    IsWellFailed G ↔ ∀ W, IsMinimalFort G W → IsMinimumFort G W :=
  ⟨fun hG W hW ↦ isMinimumFort_iff_isMaximumFailedZeroForcingSet_compl.mpr
      (hG Wᶜ (isMinimalFort_iff_isMaximalFailedZeroForcingSet_compl.mp hW)),
    fun h S hS ↦ isMaximumFailedZeroForcingSet_iff_isMinimumFort_compl.mpr
      (h Sᶜ (isMaximalFailedZeroForcingSet_iff_isMinimalFort_compl.mp hS))⟩

/-- On a finite graph, `G` is well-failed if and only if all minimal forts of `G` have equal
cardinality. -/
theorem isWellFailed_iff_forall_isMinimalFort_ncard_eq [Finite V] {G : SimpleGraph V} :
    IsWellFailed G ↔ ∀ W₁ W₂, IsMinimalFort G W₁ → IsMinimalFort G W₂ → W₁.ncard = W₂.ncard := by
  rw [isWellFailed_iff_forall_isMinimalFort_isMinimumFort]
  refine ⟨fun h W₁ W₂ h₁ h₂ ↦ le_antisymm ((h W₁ h₁).2 W₂ h₂.isFort) ((h W₂ h₂).2 W₁ h₁.isFort),
    fun h W hW ↦ ⟨hW.isFort, fun U hU ↦ ?_⟩⟩
  obtain ⟨U', hU'U, hU'⟩ := hU.exists_subset_isMinimalFort
  exact (h W U' hW hU').trans_le (Set.ncard_le_ncard hU'U (Set.toFinite U))

/-- On a finite graph, `G` is well-failed if and only if all maximal failed zero forcing sets of
`G` have equal cardinality. -/
theorem isWellFailed_iff_forall_isMaximalFailedZeroForcingSet_ncard_eq [Finite V]
    {G : SimpleGraph V} : IsWellFailed G ↔ ∀ S₁ S₂,
      G.IsMaximalFailedZeroForcingSet S₁ → G.IsMaximalFailedZeroForcingSet S₂ →
        S₁.ncard = S₂.ncard := by
  rw [isWellFailed_iff_forall_isMinimalFort_ncard_eq]
  refine ⟨fun h S₁ S₂ h₁ h₂ ↦ ?_, fun h W₁ W₂ h₁ h₂ ↦ ?_⟩
  · have hc := h S₁ᶜ S₂ᶜ (isMaximalFailedZeroForcingSet_iff_isMinimalFort_compl.mp h₁)
      (isMaximalFailedZeroForcingSet_iff_isMinimalFort_compl.mp h₂)
    have hs1 := Set.ncard_add_ncard_compl S₁; have hs2 := Set.ncard_add_ncard_compl S₂; omega
  · have hc := h W₁ᶜ W₂ᶜ (isMinimalFort_iff_isMaximalFailedZeroForcingSet_compl.mp h₁)
      (isMinimalFort_iff_isMaximalFailedZeroForcingSet_compl.mp h₂)
    have hs1 := Set.ncard_add_ncard_compl W₁; have hs2 := Set.ncard_add_ncard_compl W₂; omega

/-- On a finite graph, `G` is well-failed if and only if every minimal zero blocking set of `G` is
a minimum zero blocking set of `G`. -/
theorem isWellFailed_iff_forall_isMinimalZeroBlockingSet_isMinimumZeroBlockingSet [Finite V]
    {G : SimpleGraph V} :
    IsWellFailed G ↔ ∀ B, IsMinimalZeroBlockingSet G B → IsMinimumZeroBlockingSet G B :=
  ⟨fun hG B hB ↦ isMinimumZeroBlockingSet_iff_isMaximumFailedZeroForcingSet_compl.mpr
      (hG Bᶜ (isMinimalZeroBlockingSet_iff_isMaximalFailedZeroForcingSet_compl.mp hB)),
    fun h S hS ↦ by
      have hmin := h Sᶜ (isMaximalFailedZeroForcingSet_iff_isMinimalZeroBlockingSet_compl.mp hS)
      rwa [isMinimumZeroBlockingSet_iff_isMaximumFailedZeroForcingSet_compl, compl_compl] at hmin⟩

end Equivalences

/-! ### 3. Double Pendants -/

section DoublePendants

variable {V W : Type*}

/-- Distinct vertices `v` and `v'` are **double pendants** in `G` if both are degree-one leaves
sharing a common neighbor `w`. -/
def AreDoublePendants (G : SimpleGraph V) (v v' : V) : Prop :=
  v ≠ v' ∧ G.IsLeaf v ∧ G.IsLeaf v' ∧ ∃ w, G.Adj w v ∧ G.Adj w v'
lemma areDoublePendants_def (G : SimpleGraph V) (v v' : V) :
    AreDoublePendants G v v' =
      (v ≠ v' ∧ G.IsLeaf v ∧ G.IsLeaf v' ∧ ∃ w, G.Adj w v ∧ G.Adj w v') := rfl
@[simp, grind =] lemma areDoublePendants_iff (G : SimpleGraph V) (v v' : V) :
    AreDoublePendants G v v' ↔
      v ≠ v' ∧ G.IsLeaf v ∧ G.IsLeaf v' ∧ ∃ w, G.Adj w v ∧ G.Adj w v' := Iff.rfl
lemma AreDoublePendants.ne {G : SimpleGraph V} {v v' : V} (h : AreDoublePendants G v v') :
    v ≠ v' := h.1
lemma AreDoublePendants.isLeaf_left {G : SimpleGraph V} {v v' : V}
    (h : AreDoublePendants G v v') : G.IsLeaf v := h.2.1
lemma AreDoublePendants.isLeaf_right {G : SimpleGraph V} {v v' : V}
    (h : AreDoublePendants G v v') : G.IsLeaf v' := h.2.2.1
lemma AreDoublePendants.symm {G : SimpleGraph V} {v v' : V} (h : AreDoublePendants G v v') :
    AreDoublePendants G v' v :=
  ⟨h.1.symm, h.2.2.1, h.2.1, let ⟨w, hv, hv'⟩ := h.2.2.2; ⟨w, hv', hv⟩⟩

/-- Double pendants have identical open neighborhoods in `G`. -/
theorem AreDoublePendants.adj_iff {G : SimpleGraph V} {v v' u : V}
    (h : AreDoublePendants G v v') : G.Adj u v ↔ G.Adj u v' :=
  let ⟨_, hv, hv', _, hwv, hwv'⟩ := h
  ⟨fun huv ↦ (hv.eq_of_adj huv.symm hwv.symm) ▸ hwv',
    fun huv' ↦ (hv'.eq_of_adj huv'.symm hwv'.symm) ▸ hwv⟩

/-- Graph isomorphisms preserve double-pendant pairs. -/
theorem areDoublePendants_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v v' : V) : AreDoublePendants G v v' ↔ AreDoublePendants H (e v) (e v') := by
  rw [areDoublePendants_iff, areDoublePendants_iff, e.injective.ne_iff,
    ← e.isLeaf_iff v, ← e.isLeaf_iff v']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨w, hv, hv'⟩ ↦ ⟨e w, e.map_adj_iff.mpr hv, e.map_adj_iff.mpr hv'⟩,
      fun ⟨w', hv, hv'⟩ ↦ let ⟨w, hw⟩ := e.surjective w'
        ⟨w, e.map_adj_iff.mp (hw ▸ hv), e.map_adj_iff.mp (hw ▸ hv')⟩⟩

/-- A vertex `w` **has a double pendant** in `G` if `w` is adjacent to at least two distinct leaf
vertices. -/
def HasDoublePendant (G : SimpleGraph V) (w : V) : Prop :=
  ∃ v v', v ≠ v' ∧ v ∈ G.leafNeighbors w ∧ v' ∈ G.leafNeighbors w
lemma hasDoublePendant_def (G : SimpleGraph V) (w : V) :
    HasDoublePendant G w =
      (∃ v v', v ≠ v' ∧ v ∈ G.leafNeighbors w ∧ v' ∈ G.leafNeighbors w) := rfl
@[simp, grind =] lemma hasDoublePendant_iff (G : SimpleGraph V) (w : V) :
    HasDoublePendant G w ↔
      ∃ v v', v ≠ v' ∧ v ∈ G.leafNeighbors w ∧ v' ∈ G.leafNeighbors w := Iff.rfl

/-- Vertex `w` has a double pendant if and only if there exist double pendants `v, v'` both
adjacent to `w`. -/
theorem hasDoublePendant_iff_exists_areDoublePendants (G : SimpleGraph V) (w : V) :
    HasDoublePendant G w ↔ ∃ v v', AreDoublePendants G v v' ∧ G.Adj w v ∧ G.Adj w v' := by
  simp only [hasDoublePendant_iff, mem_leafNeighbors_iff, areDoublePendants_iff]
  exact ⟨fun ⟨v, v', hne, ⟨hwv, hv⟩, ⟨hwv', hv'⟩⟩ ↦
      ⟨v, v', ⟨hne, hv, hv', ⟨w, hwv, hwv'⟩⟩, hwv, hwv'⟩,
    fun ⟨v, v', ⟨hne, hv, hv', _⟩, hwv, hwv'⟩ ↦ ⟨v, v', hne, ⟨hwv, hv⟩, ⟨hwv', hv'⟩⟩⟩

/-- On a finite graph, `w` has a double pendant if and only if `2 ≤ (G.leafNeighbors w).ncard`. -/
theorem hasDoublePendant_iff_two_le_ncard_leafNeighbors [Finite V] {G : SimpleGraph V} {w : V} :
    HasDoublePendant G w ↔ 2 ≤ (G.leafNeighbors w).ncard := by
  have hlt : 1 < (G.leafNeighbors w).ncard ↔ 2 ≤ (G.leafNeighbors w).ncard := by omega
  rw [← hlt, Set.one_lt_ncard_iff (Set.toFinite _), hasDoublePendant_iff]
  exact ⟨fun ⟨v, v', hne, hv, hv'⟩ ↦ ⟨v, v', hv, hv', hne⟩,
    fun ⟨v, v', hv, hv', hne⟩ ↦ ⟨v, v', hne, hv, hv'⟩⟩

/-- Graph isomorphisms preserve vertices that have a double pendant. -/
theorem hasDoublePendant_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : V) : HasDoublePendant G w ↔ HasDoublePendant H (e w) := by
  rw [hasDoublePendant_iff, hasDoublePendant_iff, ← e.image_leafNeighbors w]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, v', hne, hv, hv'⟩
    exact ⟨e v, e v', e.injective.ne hne, Set.mem_image_of_mem e hv, Set.mem_image_of_mem e hv'⟩
  · rintro ⟨_, _, hne, ⟨v, hv, rfl⟩, ⟨v', hv', rfl⟩⟩
    exact ⟨v, v', fun h ↦ hne (congrArg e h), hv, hv'⟩

/-- Any pair of double pendants `{v, v'}` forms a fort of `G`. -/
theorem AreDoublePendants.isFort_pair {G : SimpleGraph V} {v v' : V}
    (h : AreDoublePendants G v v') : IsFort G ({v, v'} : Set V) := by
  refine ⟨Set.insert_nonempty v {v'}, fun u _ ⟨x, ⟨hux, hx⟩, huniq⟩ ↦ ?_⟩
  rcases hx with hxv | hxv'
  · subst x; exact h.ne (huniq v' ⟨h.adj_iff.mp hux, Or.inr rfl⟩).symm
  · subst x; exact h.ne (huniq v ⟨h.adj_iff.mpr hux, Or.inl rfl⟩)

/-- Any pair of double pendants `{v, v'}` forms a minimal fort of `G`. -/
theorem AreDoublePendants.isMinimalFort_pair {G : SimpleGraph V} {v v' : V}
    (h : AreDoublePendants G v v') : IsMinimalFort G ({v, v'} : Set V) := by
  have hsingle : ∀ {a b : V}, AreDoublePendants G a b →
      ∀ U : Set V, U ⊂ {a, b} → a ∈ U → ¬ IsFort G U := by
    intro a b ⟨_, _, _, w, hwa, _⟩ U hU haU hfort
    have hbU : b ∉ U := fun hbU ↦ hU.not_subset (Set.pair_subset haU hbU)
    have hUeq : U = {a} := Set.Subset.antisymm
      (fun x hx ↦ (hU.subset hx).resolve_right fun hxb ↦ hbU (hxb ▸ hx))
      (Set.singleton_subset_iff.mpr haU)
    subst hUeq
    exact hfort.2 w (Set.mem_singleton_iff.not.mpr (G.ne_of_adj hwa))
      ⟨a, ⟨hwa, rfl⟩, fun _ ⟨_, hx⟩ ↦ hx⟩
  refine ⟨h.isFort_pair, fun U hU hfort ↦ ?_⟩
  obtain ⟨a, haU⟩ := hfort.nonempty
  rcases hU.subset haU with hav | hav'
  · subst a; exact hsingle h U hU haU hfort
  · subst a; rw [Set.pair_comm] at hU; exact hsingle h.symm U hU haU hfort

/-- For any double pendants `v, v'` of `G`, the complement `{v, v'}ᶜ` is a maximal failed zero
forcing set of `G`. -/
theorem AreDoublePendants.isMaximalFailedZeroForcingSet_compl_pair {G : SimpleGraph V} {v v' : V}
    (h : AreDoublePendants G v v') : G.IsMaximalFailedZeroForcingSet ({v, v'}ᶜ : Set V) := by
  have haux : ∀ {a b : V}, AreDoublePendants G a b →
      G.IsZeroForcingSet (insert a ({a, b}ᶜ : Set V)) := by
    intro a b ⟨hne, _, _, w, hwa, hwb⟩
    have hzf : G.ZeroForces (insert a ({a, b}ᶜ : Set V)) w b := by
      rw [zeroForces_iff]
      refine ⟨Or.inr fun hmem ↦ ?_, by simp [hne.symm], hwb, fun z _ hz ↦ ?_⟩
      · rcases hmem with rfl | rfl <;> [exact G.ne_of_adj hwa rfl; exact G.ne_of_adj hwb rfl]
      · by_contra hzb; exact hz (by by_cases hza : z = a <;> simp [hza, hzb])
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    by_cases hzb : z = b
    · subst z; exact G.zeroForcingStep_subset_zeroForcingClosure _
        ((G.mem_zeroForcingStep _ _).mpr (Or.inr ⟨w, hzf⟩))
    · exact G.subset_zeroForcingClosure _ (by by_cases hza : z = a <;> simp [hza, hzb])
  rw [isMaximalFailedZeroForcingSet_iff_insert]
  refine ⟨(isFort_iff_isProperStalledZeroForcingSet_compl.mp h.isFort_pair).isFailedZeroForcingSet,
    fun x hx ↦ ?_⟩
  rcases (by simpa using Set.notMem_compl_iff.mp hx : x = v ∨ x = v') with hxv | hxv'
  · subst x; exact haux h
  · subst x; rw [Set.pair_comm]; exact haux h.symm

/-- If `v` and `v'` are double pendants of `G` and `W` is a minimal fort containing both `v` and
`v'`, then `W = {v, v'}`. -/
theorem AreDoublePendants.eq_pair_of_isMinimalFort {G : SimpleGraph V} {v v' : V} {W : Set V}
    (hvv' : AreDoublePendants G v v') (hW : IsMinimalFort G W) (hv : v ∈ W) (hv' : v' ∈ W) :
    W = {v, v'} :=
  (hW.eq_of_isFort_subset hvv'.isFort_pair (Set.pair_subset hv hv')).symm

/-- If `v` and `v'` are double pendants of `G` and `S` is a maximal failed zero forcing set
avoiding both `v` and `v'`, then `S = {v, v'}ᶜ`. -/
theorem AreDoublePendants.eq_compl_pair_of_isMaximalFailedZeroForcingSet {G : SimpleGraph V}
    {v v' : V} {S : Set V} (hvv' : AreDoublePendants G v v')
    (hS : G.IsMaximalFailedZeroForcingSet S) (hv : v ∉ S) (hv' : v' ∉ S) :
    S = ({v, v'}ᶜ : Set V) := by
  have hsub : S ⊆ ({v, v'}ᶜ : Set V) := fun x hx hmem ↦
    hmem.elim (fun hxv ↦ hv (hxv ▸ hx)) (fun hxv' ↦ hv' (hxv' ▸ hx))
  exact hsub.eq_or_ssubset.resolve_right fun hss ↦
    (isFort_iff_isProperStalledZeroForcingSet_compl.mp hvv'.isFort_pair).isFailedZeroForcingSet
      (hS.2 _ hss)

end DoublePendants

/-! ### 4. Standard Coloring of a Path and Well-Failed Path Classification -/

section Paths

/-- The **standard blue set** of `pathGraph n`: every odd-indexed internal vertex `i` satisfying
`i.val % 2 = 1 ∧ i.val + 1 < n` (matching the 1-indexed vertices $v_{2j}$ with $2j < n$). -/
def pathStandardBlueSet (n : ℕ) : Set (Fin n) := {i : Fin n | i.val % 2 = 1 ∧ i.val + 1 < n}
lemma pathStandardBlueSet_def (n : ℕ) :
    pathStandardBlueSet n = {i : Fin n | i.val % 2 = 1 ∧ i.val + 1 < n} := rfl
@[simp, grind =] lemma mem_pathStandardBlueSet_iff {n : ℕ} {i : Fin n} :
    i ∈ pathStandardBlueSet n ↔ i.val % 2 = 1 ∧ i.val + 1 < n := Iff.rfl

/-- The **standard white set** of `pathGraph n`: the complement `(pathStandardBlueSet n)ᶜ`. -/
def pathStandardWhiteSet (n : ℕ) : Set (Fin n) := (pathStandardBlueSet n)ᶜ
lemma pathStandardWhiteSet_def (n : ℕ) : pathStandardWhiteSet n = (pathStandardBlueSet n)ᶜ := rfl
@[simp, grind =] lemma mem_pathStandardWhiteSet_iff {n : ℕ} {i : Fin n} :
    i ∈ pathStandardWhiteSet n ↔ i ∉ pathStandardBlueSet n := Iff.rfl
@[simp, grind =] lemma compl_pathStandardWhiteSet (n : ℕ) :
    (pathStandardWhiteSet n)ᶜ = pathStandardBlueSet n := compl_compl (pathStandardBlueSet n)

/-- Exact cardinality of the standard blue set: `(pathStandardBlueSet n).ncard = (n - 1) / 2`. -/
theorem ncard_pathStandardBlueSet (n : ℕ) : (pathStandardBlueSet n).ncard = (n - 1) / 2 := by
  let f : Fin ((n - 1) / 2) → Fin n := fun k ↦ ⟨2 * k.val + 1, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
  have hrange : Set.range f = pathStandardBlueSet n := by
    ext i; simp only [Set.mem_range, mem_pathStandardBlueSet_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hodd, hlt⟩ ↦ ⟨⟨i.val / 2, by omega⟩,
      Fin.ext (by dsimp [f]; omega)⟩⟩
    rw [← hk]; exact ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

/-- Exact cardinality of the standard white set on a nonempty path:
`(pathStandardWhiteSet n).ncard = n / 2 + 1` for `1 ≤ n`. -/
theorem ncard_pathStandardWhiteSet {n : ℕ} (hn : 1 ≤ n) :
    (pathStandardWhiteSet n).ncard = n / 2 + 1 := by
  have hsum := Set.ncard_add_ncard_compl (pathStandardBlueSet n)
  rw [ncard_pathStandardBlueSet, Nat.card_fin] at hsum
  change (n - 1) / 2 + (pathStandardWhiteSet n).ncard = n at hsum; omega

private lemma isProperStalled_pathGraph_of_isolated {n : ℕ} (hn : 1 ≤ n) {S : Set (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∉ S)
    (hiso : ∀ u ∈ S, ∃ (h1 : 1 ≤ u.val) (h2 : u.val + 1 < n),
      (⟨u.val - 1, by omega⟩ : Fin n) ∉ S ∧ (⟨u.val + 1, h2⟩ : Fin n) ∉ S) :
    (pathGraph n).IsProperStalledZeroForcingSet S :=
  ⟨fun huniv ↦ h0 (huniv ▸ Set.mem_univ _),
    ((pathGraph n).isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mpr fun u hu ↦ by
      obtain ⟨h1, h2, hprev, hnext⟩ := hiso u hu
      exact Or.inr ⟨⟨u.val - 1, by omega⟩, ⟨u.val + 1, h2⟩,
        fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, hprev, hnext,
        pathGraph_adj.mpr (Or.inr (by dsimp; omega)), pathGraph_adj.mpr (Or.inl rfl)⟩⟩

/-- For `1 ≤ n`, `pathStandardBlueSet n` is a maximum failed zero forcing set of `pathGraph n`. -/
theorem isMaximumFailedZeroForcingSet_pathStandardBlueSet {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).IsMaximumFailedZeroForcingSet (pathStandardBlueSet n) := by
  refine isMaximumFailedZeroForcingSet_iff_ncard_eq.mpr ⟨?_,
    by rw [ncard_pathStandardBlueSet, failedZeroForcingNumber_pathGraph]⟩
  exact (isProperStalled_pathGraph_of_isolated hn (by simp) fun u hu ↦ by
    rw [mem_pathStandardBlueSet_iff] at hu
    exact ⟨by omega, hu.2, by simp only [mem_pathStandardBlueSet_iff]; omega,
      by simp only [mem_pathStandardBlueSet_iff]; omega⟩).isFailedZeroForcingSet

/-- For `1 ≤ n`, `pathStandardBlueSet n` is a maximal failed zero forcing set of `pathGraph n`. -/
theorem isMaximalFailedZeroForcingSet_pathStandardBlueSet {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).IsMaximalFailedZeroForcingSet (pathStandardBlueSet n) :=
  (isMaximumFailedZeroForcingSet_pathStandardBlueSet hn).isMaximalFailedZeroForcingSet

/-- **White vertices of the standard path coloring form a minimum fort**: for `1 ≤ n`,
`pathStandardWhiteSet n` is a minimum fort of `pathGraph n`. -/
theorem isMinimumFort_pathStandardWhiteSet {n : ℕ} (hn : 1 ≤ n) :
    IsMinimumFort (pathGraph n) (pathStandardWhiteSet n) := by
  rw [isMinimumFort_iff_isMaximumFailedZeroForcingSet_compl, compl_pathStandardWhiteSet]
  exact isMaximumFailedZeroForcingSet_pathStandardBlueSet hn

/-- For `1 ≤ n`, `pathStandardWhiteSet n` is a minimal fort of `pathGraph n`. -/
theorem isMinimalFort_pathStandardWhiteSet {n : ℕ} (hn : 1 ≤ n) :
    IsMinimalFort (pathGraph n) (pathStandardWhiteSet n) :=
  (isMinimumFort_pathStandardWhiteSet hn).isMinimalFort

private lemma isFailedZeroForcingSet_pathGraph_singleton_internal {n : ℕ} {v : Fin n}
    (hv1 : 1 ≤ v.val) (hv2 : v.val + 1 < n) :
    (pathGraph n).IsFailedZeroForcingSet ({v} : Set (Fin n)) :=
  (isProperStalled_pathGraph_of_isolated (by omega)
    (fun h ↦ by have := congrArg Fin.val (Set.mem_singleton_iff.mp h); dsimp at this; omega)
    fun u hu ↦ by
      rw [Set.mem_singleton_iff] at hu; subst u
      exact ⟨hv1, hv2,
        fun h ↦ by have := congrArg Fin.val (Set.mem_singleton_iff.mp h); dsimp at this; omega,
        fun h ↦ by have := congrArg Fin.val (Set.mem_singleton_iff.mp h); dsimp at this; omega⟩
  ).isFailedZeroForcingSet

private lemma isFailedZeroForcingSet_pathGraph_pair_internal {n : ℕ} {a b : Fin n}
    (ha : 1 ≤ a.val) (hab : a.val + 2 ≤ b.val) (hb : b.val + 1 < n) :
    (pathGraph n).IsFailedZeroForcingSet ({a, b} : Set (Fin n)) :=
  (isProperStalled_pathGraph_of_isolated (by omega)
    (by rintro (h | h) <;> { have := congrArg Fin.val h; dsimp at this; omega })
    fun u hu ↦ by
      rcases hu with rfl | rfl
      · refine ⟨ha, by omega, ?_, ?_⟩ <;>
          (rintro (h | h) <;> { have := congrArg Fin.val h; dsimp at this; omega })
      · refine ⟨by omega, hb, ?_, ?_⟩ <;>
          (rintro (h | h) <;> { have := congrArg Fin.val h; dsimp at this; omega })
  ).isFailedZeroForcingSet

private lemma not_isWellFailed_pathGraph_of_five_or_seven_le {n : ℕ} (hn : n = 5 ∨ 7 ≤ n) :
    ¬ IsWellFailed (pathGraph n) := by
  have hn5 : 5 ≤ n := by omega
  let u₁ : Fin n := ⟨1, by omega⟩
  let u₂ : Fin n := ⟨2, by omega⟩
  let u₃ : Fin n := ⟨3, by omega⟩
  let S' : Set (Fin n) := insert u₂ (pathStandardBlueSet n \ {u₁, u₃})
  have hmemS' : ∀ x : Fin n, x ∈ S' ↔ x.val = 2 ∨ (5 ≤ x.val ∧ x.val % 2 = 1 ∧ x.val + 1 < n) := by
    intro x
    simp only [S', Set.mem_insert_iff, Set.mem_sdiff, mem_pathStandardBlueSet_iff,
      Set.mem_singleton_iff, Fin.ext_iff, u₁, u₂, u₃]; omega
  have hfail : (pathGraph n).IsFailedZeroForcingSet S' :=
    (isProperStalled_pathGraph_of_isolated (by omega)
      (fun h0 ↦ by have := (hmemS' _).mp h0; dsimp at this; omega) fun x hx ↦ by
        rcases (hmemS' x).mp hx with hx2 | ⟨hx5, hxodd, hxlt⟩
        · exact ⟨by omega, by omega, by rw [hmemS']; dsimp; omega, by rw [hmemS']; dsimp; omega⟩
        · exact ⟨by omega, hxlt, by rw [hmemS']; dsimp; omega, by rw [hmemS']; dsimp; omega⟩
    ).isFailedZeroForcingSet
  have hmaxl : (pathGraph n).IsMaximalFailedZeroForcingSet S' := by
    refine ((pathGraph n).isMaximalFailedZeroForcingSet_iff_insert S').mpr ⟨hfail, fun v hv ↦ ?_⟩
    have hvnot := mt (hmemS' v).mpr hv
    by_cases hend : v.val = 0 ∨ v.val = n - 1
    · exact (isZeroForcingSet_pathGraph_singleton_of_endpoint hend).mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert v S'))
    · by_cases h13 : v.val = 1 ∨ v.val = 3
      · have hadj : (pathGraph n).Adj v u₂ := by rw [pathGraph_adj]; dsimp [u₂]; omega
        exact (isZeroForcingSet_pathGraph_pair_of_adj hadj).mono
          (Set.pair_subset (Set.mem_insert v S') (Set.mem_insert_of_mem v (Set.mem_insert u₂ _)))
      · by_cases hv4 : v.val = 4
        · have hn7 : 7 ≤ n := by have := v.isLt; omega
          let u₅ : Fin n := ⟨5, by omega⟩
          have hu₅ : u₅ ∈ S' := (hmemS' u₅).mpr
            (Or.inr ⟨by dsimp [u₅]; omega, by dsimp [u₅]; omega⟩)
          exact (isZeroForcingSet_pathGraph_pair_of_adj
            (pathGraph_adj.mpr (Or.inl (by dsimp [u₅]; omega)))).mono
            (Set.pair_subset (Set.mem_insert v S') (Set.mem_insert_of_mem v hu₅))
        · have hv6 : 6 ≤ v.val ∧ v.val % 2 = 0 ∧ v.val + 1 < n := by have := v.isLt; omega
          let uprev : Fin n := ⟨v.val - 1, by omega⟩
          have huprev : uprev ∈ S' := (hmemS' uprev).mpr
            (Or.inr ⟨by dsimp [uprev]; omega, by dsimp [uprev]; omega⟩)
          exact (isZeroForcingSet_pathGraph_pair_of_adj
            (pathGraph_adj.mpr (Or.inl (by dsimp [uprev]; omega)))).mono
            (Set.pair_subset (Set.mem_insert_of_mem v huprev) (Set.mem_insert v S'))
  have hcard_lt : S'.ncard < (pathGraph n).failedZeroForcingNumber := by
    have hpair_sub : ({u₁, u₃} : Set (Fin n)) ⊆ pathStandardBlueSet n :=
      Set.pair_subset (by simp [u₁]; omega) (by simp [u₃]; omega)
    have hdiff := Set.ncard_sdiff hpair_sub (Set.toFinite _)
    rw [ncard_pathStandardBlueSet, Set.ncard_pair (by simp [Fin.ext_iff, u₁, u₃])] at hdiff
    have hu₂_not : u₂ ∉ pathStandardBlueSet n \ {u₁, u₃} := fun h ↦ by
      have := h.1.1; dsimp [u₂] at this; omega
    rw [Set.ncard_insert_of_notMem hu₂_not (Set.toFinite _), hdiff,
      failedZeroForcingNumber_pathGraph]
    omega
  exact fun hwf ↦ absurd (isMaximumFailedZeroForcingSet_iff_ncard_eq.mp (hwf S' hmaxl)).2
    (ne_of_lt hcard_lt)

/-- **Classification of well-failed path graphs**: for `1 ≤ n`, `pathGraph n` is well-failed if and
only if `n ∈ ({1, 2, 3, 4, 6} : Set ℕ)`. -/
theorem isWellFailed_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    IsWellFailed (pathGraph n) ↔ n ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  refine ⟨fun hwf ↦ by_contra fun hnot ↦ ?_, fun hmem S hS ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
    exact not_isWellFailed_pathGraph_of_five_or_seven_le (by omega) hwf
  · refine isMaximumFailedZeroForcingSet_iff_ncard_eq.mpr ⟨hS.1, le_antisymm
      hS.1.ncard_le_failedZeroForcingNumber ?_⟩
    rw [failedZeroForcingNumber_pathGraph]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · by_contra hlt
      obtain rfl : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp (by omega)
      exact isFailedZeroForcingSet_pathGraph_singleton_internal (n := 3) (v := 1)
        (by decide) (by decide) (hS.2 {1} (by simp))
    · by_contra hlt
      obtain rfl : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp (by omega)
      exact isFailedZeroForcingSet_pathGraph_singleton_internal (n := 4) (v := 1)
        (by decide) (by decide) (hS.2 {1} (by simp))
    · by_contra hlt
      rcases (by omega : S.ncard = 0 ∨ S.ncard = 1) with h0 | h1
      · obtain rfl : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp h0
        exact (isMaximumFailedZeroForcingSet_pathStandardBlueSet (n := 6) (by omega)).1
          (hS.2 (pathStandardBlueSet 6) (Set.empty_ssubset.mpr ⟨⟨1, by omega⟩, by simp⟩))
      · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
        have hv0 : v.val ≠ 0 := fun h ↦ hS.1
          (isZeroForcingSet_pathGraph_singleton_of_endpoint (Or.inl h))
        have hv5 : v.val ≠ 5 := fun h ↦ hS.1
          (isZeroForcingSet_pathGraph_singleton_of_endpoint (Or.inr h))
        have hv_lt := v.isLt
        by_cases hle2 : v.val ≤ 2
        · have hss : ({v} : Set (Fin 6)) ⊂ {v, ⟨4, by omega⟩} :=
            Set.pair_comm v _ ▸ Set.ssubset_insert fun h ↦ by
              have := congrArg Fin.val (Set.mem_singleton_iff.mp h); dsimp at this; omega
          exact isFailedZeroForcingSet_pathGraph_pair_internal (a := v) (b := ⟨4, by omega⟩)
            (by omega) (by dsimp; omega) (by dsimp; omega) (hS.2 _ hss)
        · have hss : ({v} : Set (Fin 6)) ⊂ {⟨1, by omega⟩, v} :=
            Set.ssubset_insert fun h ↦ by
              have := congrArg Fin.val (Set.mem_singleton_iff.mp h); dsimp at this; omega
          exact isFailedZeroForcingSet_pathGraph_pair_internal (a := ⟨1, by omega⟩) (b := v)
            (by dsimp; omega) (by dsimp; omega) (by omega) (hS.2 _ hss)

/-- Isomorphism-invariant classification of well-failed path graphs: any graph `G` isomorphic to
`pathGraph n` (`1 ≤ n`) is well-failed if and only if `n ∈ ({1, 2, 3, 4, 6} : Set ℕ)`. -/
theorem isWellFailed_iff_of_iso_pathGraph {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (e : G ≃g pathGraph n) (hn : 1 ≤ n) :
    IsWellFailed G ↔ n ∈ ({1, 2, 3, 4, 6} : Set ℕ) :=
  (isWellFailed_iff_of_iso e).trans (isWellFailed_pathGraph_iff hn)

end Paths

/-! ### 5. Nontrivial Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- Positive witness for `IsFort` and `IsMinimalFort` on `pathGraph 3`: `{0, 2}` is a minimal
fort (and minimum fort). -/
theorem isMinimalFort_pathGraph_three_pair : IsMinimalFort (pathGraph 3) ({0, 2} : Set (Fin 3)) :=
  AreDoublePendants.isMinimalFort_pair ⟨by decide,
    ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩,
    ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩,
    ⟨1, by decide, by decide⟩⟩

/-- Negative witness for `IsFort` on `pathGraph 3`: `{0}` is not a fort. -/
theorem not_isFort_pathGraph_three_singleton : ¬ IsFort (pathGraph 3) ({0} : Set (Fin 3)) :=
  fun h ↦ h.2 1 (by simp) ⟨0, ⟨by decide, rfl⟩, fun _ ⟨_, hw⟩ ↦ hw⟩

/-- Negative witness separating `IsFort` from `IsMinimalFort` on `pathGraph 3`. -/
theorem not_isMinimalFort_pathGraph_three_univ :
    ¬ IsMinimalFort (pathGraph 3) (Set.univ : Set (Fin 3)) :=
  fun h ↦ h.2 {0, 2} (Set.ssubset_univ_iff.mpr fun huniv ↦ by
    have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := huniv ▸ Set.mem_univ 1
    simp at h1) isMinimalFort_pathGraph_three_pair.isFort

/-- Positive witness for `IsWellFailed` on `pathGraph 3`. -/
theorem isWellFailed_pathGraph_three : IsWellFailed (pathGraph 3) :=
  (isWellFailed_pathGraph_iff (by omega)).mpr (by simp)

/-- Negative witness for `IsWellFailed` on `pathGraph 5`. -/
theorem not_isWellFailed_pathGraph_five : ¬ IsWellFailed (pathGraph 5) :=
  (isWellFailed_pathGraph_iff (by omega)).not.mpr (by simp)

/-- Positive witness for `IsWellForced` on `pathGraph 3`. -/
theorem isWellForced_pathGraph_three : IsWellForced (pathGraph 3) := by
  intro S hS
  refine isMinimumZeroForcingSet_iff_ncard_eq.mpr ⟨hS.1, ?_⟩
  rw [zeroForcingNumber_pathGraph (by omega)]
  by_cases h0 : (0 : Fin 3) ∈ S
  · have hSeq : S = {0} := (hS.2 {0} · (isZeroForcingSet_pathGraph_singleton_zero (by omega)))
      |> (Set.singleton_subset_iff.mpr h0).eq_or_ssubset.resolve_right |> Eq.symm
    simp [hSeq]
  · by_cases h2 : (2 : Fin 3) ∈ S
    · have hSeq : S = {2} := (hS.2 {2} · (isZeroForcingSet_pathGraph_singleton_last (by omega)))
        |> (Set.singleton_subset_iff.mpr h2).eq_or_ssubset.resolve_right |> Eq.symm
      simp [hSeq]
    · have hsub : S ⊆ {1} := fun x hx ↦ by
        fin_cases x <;> [exact (h0 hx).elim; rfl; exact (h2 hx).elim]
      exact (isFailedZeroForcingSet_pathGraph_three (hS.1.mono hsub)).elim

/-- Negative witness for `IsWellForced` on `pathGraph 4` (which is well-failed, separating
`IsWellFailed` from `IsWellForced`). -/
theorem not_isWellForced_pathGraph_four : ¬ IsWellForced (pathGraph 4) := by
  intro hwf
  have hmin : (pathGraph 4).IsMinimalZeroForcingSet ({1, 2} : Set (Fin 4)) := by
    rw [isMinimalZeroForcingSet_iff_sdiff_singleton]
    refine ⟨isZeroForcingSet_pathGraph_pair_of_adj (by decide), fun v hv ↦ ?_⟩
    rcases hv with rfl | rfl
    · have heq : ({1, 2} \ {1} : Set (Fin 4)) = {2} := by ext x; fin_cases x <;> simp
      rw [heq]; exact isFailedZeroForcingSet_pathGraph_singleton_internal (n := 4) (v := 2)
        (by decide) (by decide)
    · have heq : ({1, 2} \ {2} : Set (Fin 4)) = {1} := by ext x; fin_cases x <;> simp
      rw [heq]; exact isFailedZeroForcingSet_pathGraph_singleton_internal (n := 4) (v := 1)
        (by decide) (by decide)
  have hcard := (isMinimumZeroForcingSet_iff_ncard_eq.mp (hwf {1, 2} hmin)).2
  rw [Set.ncard_pair (by decide), zeroForcingNumber_pathGraph (by omega)] at hcard; omega

end Witnesses

end Papers.arxiv_2501_19357
