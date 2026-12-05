module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerry Toft, "A new minor-closed class of
   transversal matroids", arXiv:2511.13089 (v1), https://arxiv.org/abs/2511.13089. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.Flat
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Co-Transversal Matroids, Maximal Presentations, and Mason's $\alpha$-Criterion

This module formalizes the foundational theory of transversal and co-transversal matroids,
presentations, cyclic-flat decompositions, maximal presentations, and Mason's $\alpha$-criterion in
Lean with standard axioms, corresponding to Section 2 of Gerry Toft, *A new minor-closed class of
transversal matroids* (`arXiv:2511.13089v1`).

## Main declarations

- `Papers.arxiv_2511_13089.HasTransversal`, `hasTransversal_iff_forall_ncard_biUnion_ge`:
  full transversals of indexed set families and Hall's marriage criterion in `Set.ncard` form.
- `Papers.arxiv_2511_13089.IsPresentation`, `IsTransversalMatroid`, `IsCotransversalMatroid`,
  `presentedSubsets`, `IsPresentation.exists_subset_card_eq_rank`,
  `IsTransversalMatroid.exists_fin_rank_presentation`: presentations, transversal/co-transversal
  predicates, minor closure, and rank-sized presentations.
- `Papers.arxiv_2511_13089.cotransversal_rk_eq_sInf`, `cotransversal_rk_eq_of_isFlat`,
  `cotransversal_indep_iff`: co-transversal rank min-formula, flat rank identity, and independence
  characterization.
- `Papers.arxiv_2511_13089.eq_biUnion_presentedSubsets_of_isCyclicFlat`,
  `IsPresentation.replace`, `IsPresentation.update`, `IsMaximalPresentation`,
  `isMaximalPresentation_dual_closure`: cyclic-flat union decomposition, single-set presentation
  replacement, and Bondy–Welsh maximal presentations via dual closure.
- `Papers.arxiv_2511_13089.masonAlpha`, `finite_setOf_isCyclicFlat`,
  `ncard_eq_masonAlpha_of_isMaximalPresentation`,
  `isCotransversalMatroid_iff_forall_masonAlpha_nonneg`: Mason's recursive $\alpha$-function,
  finiteness of cyclic flats, cyclic-flat multiplicity in rank-sized maximal presentations, and
  Mason's $\alpha$-criterion.

## Source correspondence

In `transversal2.tex` (Section 2, `\label{prelims}`):

- Transversals, presentations, and $\mathcal{A}(X)$ (lines 250–255, 275, 367, 404):
  `HasTransversal`, `IsPresentation`, `IsTransversalMatroid`, `IsCotransversalMatroid`,
  `presentedSubsets`, `IsPresentation.exists_subset_card_eq_rank`,
  `IsTransversalMatroid.exists_fin_rank_presentation`.
- Lemma 2.1 (`\label{lem: Hall}`): `hasTransversal_iff_forall_finset_ncard_ge`,
  `hasTransversal_iff_forall_ncard_biUnion_ge`.
- Lemma 2.2 (`\label{lem: deletion presentation}`): `IsPresentation.restrict`,
  `IsPresentation.delete`, `IsTransversalMatroid.restrict`, `IsTransversalMatroid.delete`.
- Lemma 2.3 (`\label{lem: rank_general}`): `cotransversal_rk_add_presentedSubsets_le_offset`,
  `cotransversal_rk_le_offset_int`, `exists_cotransversal_rk_add_presentedSubsets_eq_offset`,
  `presentedSubsets_ncard_le`, `cotransversal_rk_le_ncard_sub`, `cotransversal_rk_eq_sInf`.
- Lemma 2.4 (`\label{lem: rank}`): `cotransversal_rk_add_presentedSubsets_eq_offset_of_isFlat`,
  `cotransversal_rk_eq_offset_of_isFlat_int`, `cotransversal_rk_add_presentedSubsets_eq_of_isFlat`,
  `cotransversal_rk_eq_of_isFlat`.
- Lemma 2.5 (`\label{lem: independent}`): `cotransversal_indep_iff_add`, `cotransversal_indep_iff`.
- Lemma 2.6 (`\label{lem: flats}`): `eq_biUnion_presentedSubsets_of_isCyclicFlat`,
  `exists_eq_biUnion_of_isCyclicFlat`.
- Lemma 2.7 (`\label{lem: move between presentation}`): `IsPresentation.replace`,
  `IsPresentation.update`.
- Maximal presentations and Lemma 2.8 (`\label{lem: closure is maximal}`):
  `IsMaximalPresentation`, `isPresentation_dual_closure`, `isMaximalPresentation_dual_closure`.
- Mason's $\alpha$-function and Lemma 2.9 (`\label{lem: alpha_construction}`): `masonAlpha`,
  `masonAlpha_eq`, `masonAlpha_eq_sum_toFinset`, `ncard_eq_masonAlpha_of_isMaximalPresentation`,
  `masonAlpha_nonneg_of_isMaximalPresentation`, `exists_isMaximalPresentation_ncard_ne_masonAlpha`.
- Lemma 2.10 (`\label{lem: alpha}`): `isCotransversalMatroid_iff_forall_masonAlpha_nonneg`.

## Formalization notes

- **Lemma 2.9 (`\label{lem: alpha_construction}`, line 417 of `arXiv:2511.13089v1`)**: The stated
  lemma omits the hypothesis $r = r^*(M)$ requiring the number of sets in the maximal presentation
  $\mathcal{A} = (A_1, \ldots, A_r)$ of $M^*$ to equal $r(M^*) = r^*(M)$ (explicitly included in
  Lemmas 2.3–2.5 and 2.8). Without $r = r^*(M)$, $\mathcal{A} = (\{0, 1\}, \emptyset)$ is a maximal
  presentation of $U_{1,2}^* = U_{1,2}$ on the connected, loopless, coloopless matroid $M = U_{1,2}$
  in which $\emptyset \in \mathcal{Z}(M)$ appears once whereas $\alpha_M(\emptyset) = 0$
  (`exists_isMaximalPresentation_ncard_ne_masonAlpha`), and repeating $\{0, 1\}$ three times on
  $M = U_{0,2}$ gives a maximal presentation of nonempty sets with multiplicity $3 \neq 2 =
  \alpha_M(\{0, 1\})$ (`exists_nonempty_isMaximalPresentation_ncard_ne_masonAlpha`). Under
  `Fintype.card ι = M✶.rank`, equality holds (`ncard_eq_masonAlpha_of_isMaximalPresentation`).
-/

@[expose] public section

namespace Papers.arxiv_2511_13089

open Set Function
open scoped Matroid BigOperators

/-! ### 1. Transversals, Hall's Criterion, and Presentations -/

/-- An indexed family `A : ι → Set α` has a *transversal* (system of distinct representatives) if
there exists an injective map `f : ι → α` with `f i ∈ A i` for every `i : ι`. -/
def HasTransversal {ι α : Type*} (A : ι → Set α) : Prop :=
  ∃ f : ι → α, Injective f ∧ ∀ i, f i ∈ A i

/-- Unfolding characterization of `HasTransversal`. -/
theorem hasTransversal_def {ι α : Type*} (A : ι → Set α) :
    HasTransversal A ↔ ∃ f : ι → α, Injective f ∧ ∀ i, f i ∈ A i := Iff.rfl

/-- Every family indexed by an empty type has a transversal. -/
@[simp]
theorem hasTransversal_empty {ι α : Type*} [IsEmpty ι] (A : ι → Set α) : HasTransversal A :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- Over a finite index type `ι`, `A` has a transversal if and only if `A` admits a partial
transversal of cardinality `Fintype.card ι`. -/
theorem hasTransversal_iff_exists_isPartialTransversal_ncard {ι α : Type*} [Fintype ι]
    {A : ι → Set α} :
    HasTransversal A ↔
      ∃ X : Set α, Matroid.IsPartialTransversal A X ∧ X.ncard = Fintype.card ι := by
  classical
  constructor
  · rintro ⟨f, hf, hmem⟩
    let Xf : Finset α := Finset.univ.image f
    have hcard : (Xf : Set α).ncard = Fintype.card ι := by
      rw [ncard_coe_finset, Finset.card_image_of_injective _ hf, Finset.card_univ]
    have hpre (x : (Xf : Set α)) : ∃ i : ι, f i = x.1 := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp x.2)
      exact ⟨i, hi⟩
    refine ⟨Xf, ⟨fun x ↦ Classical.choose (hpre x), fun x y hxy ↦ ?_, fun x ↦ ?_⟩, hcard⟩
    · dsimp only at hxy
      exact Subtype.ext ((Classical.choose_spec (hpre x)).symm.trans
        (by rw [hxy, Classical.choose_spec (hpre y)]))
    · rw [← Classical.choose_spec (hpre x)]; exact hmem _
  · rintro ⟨X, hpt, hcard⟩
    obtain ⟨g, hg, hmem⟩ := (Matroid.isPartialTransversal_def A X).mp hpt
    have : Finite X := Finite.of_injective g hg
    let _ : Fintype X := Fintype.ofFinite X
    have hcardX : Fintype.card X = Fintype.card ι := by
      have hnc : X.ncard = Fintype.card X := by rw [ncard_eq_toFinset_card']; simp
      exact hnc.symm.trans hcard
    let e : X ≃ ι :=
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, hcardX⟩)
    refine ⟨fun i ↦ (e.symm i).1, Subtype.val_injective.comp e.symm.injective, fun i ↦ ?_⟩
    have hgi : g (e.symm i) = i := e.apply_symm_apply i
    simpa [hgi] using hmem (e.symm i)

/-- When every set `A i` is contained in `E`, `Matroid.transversalMatroid E A` has rank
`Fintype.card ι` if and only if `A` has a transversal. -/
theorem transversalMatroid_rank_eq_card_iff_hasTransversal {ι α : Type*} [Fintype ι]
    {E : Set α} {A : ι → Set α} (hAE : ∀ i, A i ⊆ E) :
    (Matroid.transversalMatroid E A).rank = Fintype.card ι ↔ HasTransversal A := by
  rw [hasTransversal_iff_exists_isPartialTransversal_ncard]
  constructor
  · intro hrank
    obtain ⟨B, hB⟩ := (Matroid.transversalMatroid E A).exists_isBase
    exact ⟨B, (Matroid.transversalMatroid_indep_iff.mp hB.indep).2, hB.ncard_eq_rank.trans hrank⟩
  · rintro ⟨X, hpt, hXcard⟩
    obtain ⟨g, hg, hmem⟩ := (Matroid.isPartialTransversal_def A X).mp hpt
    have hXE : X ⊆ E := fun x hx ↦ hAE (g ⟨x, hx⟩) (hmem ⟨x, hx⟩)
    have hind : (Matroid.transversalMatroid E A).Indep X :=
      Matroid.transversalMatroid_indep_iff.mpr ⟨hXE, g, hg, hmem⟩
    refine le_antisymm (by simpa [Nat.card_eq_fintype_card] using
      Matroid.transversalMatroid_rank_le E A) ?_
    rw [← hXcard, ← hind.rk_eq_ncard]
    exact (Matroid.transversalMatroid E A).rk_le_rank X

/-- Hall's marriage criterion (`Finset` index form): a finite family of finite sets `A : ι → Set α`
has a transversal if and only if `J.card ≤ (⋃ j ∈ J, A j).ncard` for every `J : Finset ι`. -/
theorem hasTransversal_iff_forall_finset_ncard_ge {ι α : Type*} [Finite ι] {A : ι → Set α}
    (hfin : ∀ i, (A i).Finite) :
    HasTransversal A ↔ ∀ J : Finset ι, J.card ≤ (⋃ j ∈ J, A j).ncard := by
  classical
  let t : ι → Finset α := fun i ↦ (hfin i).toFinset
  have ht_mem (i : ι) (x : α) : x ∈ t i ↔ x ∈ A i := (hfin i).mem_toFinset
  have hiff : HasTransversal A ↔ ∃ f : ι → α, Injective f ∧ ∀ i, f i ∈ t i := by
    simp only [hasTransversal_def, ht_mem]
  rw [hiff, ← Finset.all_card_le_biUnion_card_iff_existsInjective']
  refine forall_congr' fun J ↦ ?_
  have hcoe : ((J.biUnion t : Finset α) : Set α) = ⋃ j ∈ J, A j := by ext x; simp [ht_mem]
  rw [← hcoe, ncard_coe_finset]

/-- Hall's marriage criterion (`Set` index form): a finite family of finite sets `A : ι → Set α`
has a transversal if and only if `J.ncard ≤ (⋃ j ∈ J, A j).ncard` for every `J : Set ι`. -/
theorem hasTransversal_iff_forall_ncard_biUnion_ge {ι α : Type*} [Finite ι] {A : ι → Set α}
    (hfin : ∀ i, (A i).Finite) :
    HasTransversal A ↔ ∀ J : Set ι, J.ncard ≤ (⋃ j ∈ J, A j).ncard := by
  classical
  cases nonempty_fintype ι
  rw [hasTransversal_iff_forall_finset_ncard_ge hfin]
  constructor
  · intro h J
    have hU : (⋃ j ∈ J.toFinset, A j) = ⋃ j ∈ J, A j := by ext x; simp
    rw [ncard_eq_toFinset_card' J, ← hU]
    exact h J.toFinset
  · intro h J
    have hU : (⋃ j ∈ (J : Set ι), A j) = ⋃ j ∈ J, A j := by ext x; simp
    simpa [ncard_coe_finset, hU] using h (J : Set ι)

/-- An indexed family `A : ι → Set α` over a finite index type `ι` is a *presentation* of a matroid
`M` if each `A i` is contained in `M.E` and `M = Matroid.transversalMatroid M.E A`. -/
def IsPresentation {ι α : Type*} [Finite ι] (M : Matroid α) (A : ι → Set α) : Prop :=
  (∀ i, A i ⊆ M.E) ∧ M = Matroid.transversalMatroid M.E A

/-- Unfolding characterization of `IsPresentation`. -/
theorem isPresentation_def {ι α : Type*} [Finite ι] (M : Matroid α) (A : ι → Set α) :
    IsPresentation M A ↔ (∀ i, A i ⊆ M.E) ∧ M = Matroid.transversalMatroid M.E A := Iff.rfl

/-- Every set in a presentation of `M` is a subset of the ground set `M.E`. -/
theorem IsPresentation.subset_ground {ι α : Type*} [Finite ι] {M : Matroid α} {A : ι → Set α}
    (h : IsPresentation M A) (i : ι) : A i ⊆ M.E := h.1 i

/-- A presentation of `M` identifies `M` with `Matroid.transversalMatroid M.E A`. -/
theorem IsPresentation.eq_transversalMatroid {ι α : Type*} [Finite ι] {M : Matroid α}
    {A : ι → Set α} (h : IsPresentation M A) : M = Matroid.transversalMatroid M.E A := h.2

/-- Independence in a matroid `M` with presentation `A` is partial-transversal membership inside
`M.E`. -/
theorem IsPresentation.indep_iff {ι α : Type*} [Finite ι] {M : Matroid α} {A : ι → Set α}
    (h : IsPresentation M A) {I : Set α} :
    M.Indep I ↔ I ⊆ M.E ∧ Matroid.IsPartialTransversal A I := by
  conv_lhs => rw [h.2]
  exact Matroid.transversalMatroid_indep_iff

/-- Any matroid admitting a finite presentation has finite rank. -/
theorem IsPresentation.rankFinite {ι α : Type*} [Finite ι] {M : Matroid α} {A : ι → Set α}
    (h : IsPresentation M A) : M.RankFinite := by
  rw [h.2]; infer_instance

/-- The rank of a matroid `M` with presentation `A : ι → Set α` is at most `Nat.card ι`. -/
theorem IsPresentation.rank_le {ι α : Type*} [Finite ι] {M : Matroid α} {A : ι → Set α}
    (h : IsPresentation M A) : M.rank ≤ Nat.card ι := by
  rw [congr_arg Matroid.rank h.2]
  exact Matroid.transversalMatroid_rank_le M.E A

/-- `Fintype.card` version of `IsPresentation.rank_le`. -/
theorem IsPresentation.rank_le_card {ι α : Type*} [Fintype ι] {M : Matroid α} {A : ι → Set α}
    (h : IsPresentation M A) : M.rank ≤ Fintype.card ι := by
  simpa [Nat.card_eq_fintype_card] using h.rank_le

/-- For a presentation `A : ι → Set α` of `M`, `A` has a transversal if and only if
`M.rank = Fintype.card ι`. -/
theorem IsPresentation.hasTransversal_iff_rank_eq_card {ι α : Type*} [Fintype ι] {M : Matroid α}
    {A : ι → Set α} (h : IsPresentation M A) :
    HasTransversal A ↔ M.rank = Fintype.card ι := by
  rw [congr_arg Matroid.rank h.2, transversalMatroid_rank_eq_card_iff_hasTransversal h.1]

/-- Reindexing a presentation along an equivalence preserves `IsPresentation`. -/
theorem IsPresentation.reindex {ι ι' α : Type*} [Finite ι] [Finite ι'] {M : Matroid α}
    {A : ι → Set α} (h : IsPresentation M A) (e : ι' ≃ ι) : IsPresentation M (A ∘ e) := by
  refine ⟨fun i ↦ h.1 (e i), h.2.trans <| Matroid.ext_indep rfl fun I _ ↦ ?_⟩
  simp only [Matroid.transversalMatroid_indep_iff, Matroid.isPartialTransversal_def, comp_apply]
  refine and_congr_right fun _ ↦ ⟨fun ⟨g, hg, hmem⟩ ↦ ?_, fun ⟨g, hg, hmem⟩ ↦ ?_⟩
  · exact ⟨e.symm ∘ g, e.symm.injective.comp hg, fun x ↦ by simpa using hmem x⟩
  · exact ⟨e ∘ g, e.injective.comp hg, hmem⟩

/-- Restricting a presentation `A` of `M` to a subset `X ⊆ M.E` gives a presentation
`fun i ↦ A i ∩ X` of `M ↾ X`. -/
theorem IsPresentation.restrict {ι α : Type*} [Finite ι] {M : Matroid α} {A : ι → Set α}
    {X : Set α} (hA : IsPresentation M A) (hX : X ⊆ M.E) :
    IsPresentation (M ↾ X) (fun i ↦ A i ∩ X) := by
  refine ⟨fun _ ↦ by simp, Matroid.ext_indep (by simp) fun I hIX ↦ ?_⟩
  have hIX' : I ⊆ X := by simpa using hIX
  simp only [Matroid.restrict_ground_eq, Matroid.restrict_indep_iff, hA.indep_iff,
    Matroid.transversalMatroid_indep_iff, Matroid.isPartialTransversal_def, mem_inter_iff]
  exact ⟨fun ⟨⟨_, g, hg, hmem⟩, _⟩ ↦ ⟨hIX', g, hg, fun x ↦ ⟨hmem x, hIX' x.2⟩⟩,
    fun ⟨_, g, hg, hmem⟩ ↦ ⟨⟨hIX'.trans hX, g, hg, fun x ↦ (hmem x).1⟩, hIX'⟩⟩

/-- Deleting a set `D` from a matroid `M` with presentation `A` yields the presentation
`fun i ↦ A i \ D` of `M ＼ D`. -/
theorem IsPresentation.delete {ι α : Type*} [Finite ι] {M : Matroid α} {A : ι → Set α}
    (hA : IsPresentation M A) (D : Set α) :
    IsPresentation (M ＼ D) (fun i ↦ A i \ D) := by
  rw [Matroid.delete_eq_restrict]
  have hres := hA.restrict (sdiff_subset (t := D))
  have hfun : (fun i ↦ A i ∩ (M.E \ D)) = fun i ↦ A i \ D := by
    funext i; have := hA.1 i; tauto_set
  rwa [hfun] at hres

/-- A matroid `M` is *transversal* if it admits a presentation indexed by `Fin r` for some
`r : ℕ`. -/
def IsTransversalMatroid {α : Type*} (M : Matroid α) : Prop :=
  ∃ (r : ℕ) (A : Fin r → Set α), IsPresentation M A

/-- Unfolding characterization of `IsTransversalMatroid`. -/
theorem isTransversalMatroid_def {α : Type*} (M : Matroid α) :
    IsTransversalMatroid M ↔ ∃ (r : ℕ) (A : Fin r → Set α), IsPresentation M A := Iff.rfl

/-- Any presentation over a finite index type witnesses `IsTransversalMatroid`. -/
theorem isTransversalMatroid_of_isPresentation {ι α : Type*} [Finite ι] {M : Matroid α}
    {A : ι → Set α} (h : IsPresentation M A) : IsTransversalMatroid M := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨r, A ∘ e.symm, h.reindex e.symm⟩

/-- `IsTransversalMatroid M` holds iff `M` has a presentation over some `Fintype`. -/
theorem isTransversalMatroid_iff_exists_fintype {α : Type*} {M : Matroid α} :
    IsTransversalMatroid M ↔ ∃ (ι : Type) (_ : Fintype ι) (A : ι → Set α), IsPresentation M A :=
  ⟨fun ⟨r, A, hA⟩ ↦ ⟨Fin r, inferInstance, A, hA⟩,
    fun ⟨_, _, _, hA⟩ ↦ isTransversalMatroid_of_isPresentation hA⟩

/-- Restrictions of transversal matroids to subsets of the ground set are transversal. -/
theorem IsTransversalMatroid.restrict {α : Type*} {M : Matroid α} {X : Set α}
    (hM : IsTransversalMatroid M) (hX : X ⊆ M.E) : IsTransversalMatroid (M ↾ X) :=
  let ⟨r, _, hA⟩ := hM; ⟨r, _, hA.restrict hX⟩

/-- Deletions of transversal matroids are transversal. -/
theorem IsTransversalMatroid.delete {α : Type*} {M : Matroid α} (hM : IsTransversalMatroid M)
    (D : Set α) : IsTransversalMatroid (M ＼ D) :=
  let ⟨r, _, hA⟩ := hM; ⟨r, _, hA.delete D⟩

/-- Single-step index-deletion helper: if `M` is finite and `M.rank < Fintype.card ι` for a
presentation `A : ι → Set α` of `M`, some index `i₀ : ι` is redundant in `A`. -/
private lemma exists_ne_isPresentation_of_rank_lt {ι α : Type*} [Fintype ι] {M : Matroid α}
    [M.Finite] {A : ι → Set α} (hA : IsPresentation M A) (hlt : M.rank < Fintype.card ι) :
    ∃ i₀ : ι, IsPresentation M (fun i : {i : ι // i ≠ i₀} ↦ A i.1) := by
  classical
  have hEE : (M.E ∩ M.E).Finite := by simpa using M.ground_finite
  obtain ⟨S₀, hS₀⟩ := Matroid.exists_finset_transversalMatroid_rk_eq M.E A hEE
  have hM_rk : (Matroid.transversalMatroid M.E A).rk M.E = M.rank := by
    have hEq := congr_arg Matroid.rank hA.2
    rw [← Matroid.rk_ground (Matroid.transversalMatroid M.E A),
      Matroid.transversalMatroid_ground] at hEq
    exact hEq.symm
  have hS₀_inter : (⋃ i ∈ S₀, A i ∩ (M.E ∩ M.E)) = ⋃ i ∈ S₀, A i :=
    iUnion₂_congr fun i _ ↦ by rw [inter_self, inter_eq_self_of_subset_left (hA.1 i)]
  rw [hM_rk, hS₀_inter] at hS₀
  have hS₀_le : S₀.card ≤ Fintype.card ι := S₀.card_le_univ
  have hex : ∃ m : ℕ, ∃ S : Finset ι, S.card = m ∧ (⋃ i ∈ S, A i).ncard < S.card :=
    ⟨S₀.card, S₀, rfl, by omega⟩
  obtain ⟨S, hScard, hSlt⟩ := Nat.find_spec hex
  have hSmin (T : Finset ι) (hTlt : T.card < S.card) : T.card ≤ (⋃ i ∈ T, A i).ncard := by
    by_contra hnot; push Not at hnot
    exact Nat.find_min hex (hScard ▸ hTlt) ⟨T, rfl, hnot⟩
  obtain ⟨i₀, hi₀S⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let T₀ : Finset ι := S.erase i₀
  have hBhall : HasTransversal (fun j : T₀ ↦ A j.1) := by
    rw [hasTransversal_iff_forall_finset_ncard_ge (A := fun j : T₀ ↦ A j.1)
      (fun j ↦ M.set_finite _ (hA.1 j.1))]
    intro J
    let T : Finset ι := J.image Subtype.val
    have hTsub : T ⊂ S := Finset.ssubset_iff_of_subset
      (fun k hk ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.erase_subset _ _ j.2)
      |>.mpr ⟨i₀, hi₀S, fun hi₀T ↦ by
        obtain ⟨j, _, hji₀⟩ := Finset.mem_image.mp hi₀T
        exact (Finset.mem_erase.mp j.2).1 hji₀⟩
    have hUeq : (⋃ j ∈ J, A j.1) = ⋃ k ∈ T, A k := by ext x; simp [T]
    rw [← Finset.card_image_of_injective J Subtype.val_injective, hUeq]
    exact hSmin T (Finset.card_lt_card hTsub)
  obtain ⟨f, hf_inj, hf_mem⟩ := hBhall
  let U : Set α := ⋃ i ∈ S, A i
  have hUfin : U.Finite := M.ground_finite.subset (iUnion₂_subset fun i _ ↦ hA.1 i)
  have hrange_sub : range f ⊆ U := by
    rintro x ⟨j, rfl⟩; exact mem_iUnion₂.mpr ⟨j.1, Finset.erase_subset i₀ S j.2, hf_mem j⟩
  have hrange_ncard : (range f).ncard = S.card - 1 := by
    have h1 : (range f).ncard = (Finset.univ.image f).card := by
      rw [← ncard_coe_finset]; congr 1; ext x; simp
    rw [h1, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe,
      Finset.card_erase_of_mem hi₀S]
  have hrange_le : (range f).ncard ≤ U.ncard := ncard_le_ncard hrange_sub hUfin
  change U.ncard < S.card at hSlt
  have hrange_eq : range f = U := eq_of_subset_of_ncard_le hrange_sub (by omega) hUfin
  refine ⟨i₀, fun i ↦ hA.1 i.1, hA.2.trans <| Matroid.ext_indep rfl fun I _ ↦ ?_⟩
  simp only [Matroid.transversalMatroid_indep_iff, Matroid.isPartialTransversal_def]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨g, hg, hmem⟩ ↦
    ⟨Subtype.val ∘ g, Subtype.val_injective.comp hg, hmem⟩⟩
  rintro ⟨g, hg, hmem⟩
  have hpre (x : α) (hx : x ∈ U) : ∃ j : T₀, f j = x := by rwa [← hrange_eq] at hx
  have hg_notS (x : I) (hx : (x : α) ∉ U) : g x ∉ S :=
    fun hgS ↦ hx (mem_iUnion₂.mpr ⟨g x, hgS, hmem x⟩)
  let g' : I → {i : ι // i ≠ i₀} := fun x ↦
    if hx : (x : α) ∈ U then
      ⟨(Classical.choose (hpre x.1 hx)).1,
        (Finset.mem_erase.mp (Classical.choose (hpre x.1 hx)).2).1⟩
    else ⟨g x, fun h_eq ↦ hg_notS x hx (h_eq ▸ hi₀S)⟩
  refine ⟨g', fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · have hval : (g' x).1 = (g' y).1 := congr_arg Subtype.val hxy
    simp only [g'] at hval
    split_ifs at hval with hx hy hy <;> dsimp only at hval
    · have hj : Classical.choose (hpre x.1 hx) = Classical.choose (hpre y.1 hy) := Subtype.ext hval
      exact Subtype.ext ((Classical.choose_spec (hpre x.1 hx)).symm.trans
        (by rw [hj, Classical.choose_spec (hpre y.1 hy)]))
    · exact (hg_notS y hy (hval ▸ Finset.erase_subset i₀ S (Classical.choose (hpre x.1 hx)).2)).elim
    · exact (hg_notS x hx
        (hval.symm ▸ Finset.erase_subset i₀ S (Classical.choose (hpre y.1 hy)).2)).elim
    · exact hg hval
  · simp only [g']
    split_ifs with hx
    · let j := Classical.choose (hpre x.1 hx)
      have hfx : f j = x.1 := Classical.choose_spec (hpre x.1 hx)
      change (x : α) ∈ A j.1
      rw [← hfx]; exact hf_mem j
    · exact hmem x

/-- Every presentation `A : ι → Set α` of a finite matroid `M` restricts to a sub-index-set
`I₀ : Finset ι` of cardinality `M.rank` that still presents `M`. -/
theorem IsPresentation.exists_subset_card_eq_rank {ι : Type*} {α : Type*} [Finite ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M A) :
    ∃ I₀ : Finset ι, I₀.card = M.rank ∧ IsPresentation M (fun i : I₀ ↦ A i.1) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ (n : ℕ) {κ : Type _} [Fintype κ] (B : κ → Set α),
      Fintype.card κ = n → IsPresentation M B →
      ∃ I₀ : Finset κ, I₀.card = M.rank ∧ IsPresentation M (fun i : I₀ ↦ B i.1) from
    this (Fintype.card ι) A rfl hA
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro κ _ B hcard hB
    rcases eq_or_lt_of_le hB.rank_le_card with heq | hlt
    · refine ⟨Finset.univ, by rw [Finset.card_univ, heq], ?_⟩
      exact hB.reindex ⟨Subtype.val, fun k ↦ ⟨k, Finset.mem_univ k⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · obtain ⟨i₀, hB'⟩ := exists_ne_isPresentation_of_rank_lt hB hlt
      have hcard' : Fintype.card {i : κ // i ≠ i₀} < n := by
        rw [← hcard]
        have hlt_fs : (Finset.univ.image (Subtype.val : {i : κ // i ≠ i₀} → κ)).card <
            (Finset.univ : Finset κ).card :=
          Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
            ⟨i₀, Finset.mem_univ i₀, by simp⟩)
        simpa [Finset.card_image_of_injective _ Subtype.val_injective] using hlt_fs
      obtain ⟨I', hI'card, hB''⟩ := ih _ hcard' _ rfl hB'
      let I₀ : Finset κ := I'.image Subtype.val
      have hI₀card : I₀.card = M.rank := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hI'card]
      have hk_ne (k : I₀) : k.1 ≠ i₀ := by
        obtain ⟨j, -, hjk⟩ := Finset.mem_image.mp k.2
        exact hjk ▸ j.2
      have hk_mem (k : I₀) : (⟨k.1, hk_ne k⟩ : {i : κ // i ≠ i₀}) ∈ I' := by
        obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.2
        have hsub : (⟨k.1, hk_ne k⟩ : {i : κ // i ≠ i₀}) = j := Subtype.ext hjk.symm
        rwa [hsub]
      let e : I₀ ≃ I' :=
        { toFun := fun k ↦ ⟨⟨k.1, hk_ne k⟩, hk_mem k⟩
          invFun := fun j ↦ ⟨j.1.1, Finset.mem_image_of_mem Subtype.val j.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      exact ⟨I₀, hI₀card, hB''.reindex e⟩

/-- Every finite transversal matroid `M` admits a presentation indexed by `Fin M.rank`. -/
theorem IsTransversalMatroid.exists_fin_rank_presentation {α : Type*} {M : Matroid α} [M.Finite]
    (hM : IsTransversalMatroid M) : ∃ A : Fin M.rank → Set α, IsPresentation M A := by
  obtain ⟨r, A₀, hA₀⟩ := hM
  obtain ⟨I₀, hcard, hI₀⟩ := hA₀.exists_subset_card_eq_rank
  let e : I₀ ≃ Fin M.rank :=
    (Fintype.equivFin I₀).trans (finCongr ((Fintype.card_coe I₀).trans hcard))
  exact ⟨_, hI₀.reindex e.symm⟩

/-- A matroid `M` is *co-transversal* if its dual matroid `M✶` is transversal. -/
def IsCotransversalMatroid {α : Type*} (M : Matroid α) : Prop :=
  IsTransversalMatroid M✶

/-- Unfolding characterization of `IsCotransversalMatroid`. -/
theorem isCotransversalMatroid_def {α : Type*} (M : Matroid α) :
    IsCotransversalMatroid M ↔ IsTransversalMatroid M✶ := Iff.rfl

/-- Duality involution between `IsCotransversalMatroid` and `IsTransversalMatroid`. -/
@[simp]
theorem isCotransversalMatroid_dual_iff {α : Type*} {M : Matroid α} :
    IsCotransversalMatroid M✶ ↔ IsTransversalMatroid M := by
  rw [isCotransversalMatroid_def, Matroid.dual_dual]

/-- Contractions of co-transversal matroids are co-transversal. -/
theorem IsCotransversalMatroid.contract {α : Type*} {M : Matroid α}
    (hM : IsCotransversalMatroid M) (C : Set α) : IsCotransversalMatroid (M ／ C) := by
  rw [isCotransversalMatroid_def, Matroid.dual_contract]
  exact hM.delete C

/-- For an indexed family `A : ι → Set α` and a set `X : Set α`, `presentedSubsets A X` is the set
of indices `{i : ι | A i ⊆ X}` ($\mathcal{A}(X)$ in the source paper). -/
def presentedSubsets {ι α : Type*} (A : ι → Set α) (X : Set α) : Set ι :=
  {i : ι | A i ⊆ X}

/-- Unfolding equation for `presentedSubsets`. -/
theorem presentedSubsets_def {ι α : Type*} (A : ι → Set α) (X : Set α) :
    presentedSubsets A X = {i : ι | A i ⊆ X} := rfl

/-- Membership characterization of `presentedSubsets A X`. -/
@[simp, grind =]
theorem mem_presentedSubsets_iff {ι α : Type*} {A : ι → Set α} {X : Set α} {i : ι} :
    i ∈ presentedSubsets A X ↔ A i ⊆ X := Iff.rfl

/-- Monotonicity of `presentedSubsets A` with respect to set inclusion. -/
theorem presentedSubsets_mono {ι α : Type*} (A : ι → Set α) : Monotone (presentedSubsets A) :=
  fun _ _ hXY _ hi ↦ hi.trans hXY

/-! ### 2. Co-Transversal Rank, Flat Rank, and Independence Formulas -/

/-- General subtraction-free upper bound on `M.rk X` for any presentation `A : ι → Set α` of `M✶`
(without requiring `Fintype.card ι = M✶.rank`): for all `X ⊆ Y ⊆ M.E`,
`M.rk X + M✶.rank + (presentedSubsets A Y).ncard ≤ Fintype.card ι + Y.ncard`. -/
theorem cotransversal_rk_add_presentedSubsets_le_offset {ι α : Type*} [Fintype ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A)
    {X Y : Set α} (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) :
    M.rk X + M✶.rank + (presentedSubsets A Y).ncard ≤ Fintype.card ι + Y.ncard := by
  classical
  have hXE : X ⊆ M.E := hXY.trans hYE
  have hdual : M.rk X + M✶.rank = M✶.rk (M.E \ X) + X.ncard := by
    simpa [Matroid.dual_dual, Matroid.dual_ground] using M✶.dual_rk_add_rank hXE
  let S : Finset ι := (presentedSubsets A Y).toFinset
  have hScard : S.card = (presentedSubsets A Y).ncard := (ncard_eq_toFinset_card' _).symm
  have hSle : S.card ≤ Fintype.card ι := S.card_le_univ
  have hEX_fin : ((M.E \ X) ∩ M.E).Finite := M.ground_finite.subset inter_subset_right
  have hKHO : M✶.rk (M.E \ X) ≤
      (⋃ i ∈ S, A i ∩ ((M.E \ X) ∩ M.E)).ncard + (Fintype.card ι - S.card) := by
    have hEq := congr_arg (fun N : Matroid α ↦ N.rk (M.E \ X)) hA.2
    rw [Matroid.dual_ground] at hEq; rw [hEq]
    exact Matroid.transversalMatroid_rk_le_ncard M.E A hEX_fin S
  have hU_sub : (⋃ i ∈ S, A i ∩ ((M.E \ X) ∩ M.E)) ⊆ Y \ X := by
    rintro x hx
    obtain ⟨i, hiS, hxA, hxEX, -⟩ := mem_iUnion₂.mp hx
    exact ⟨(by simpa [S] using hiS : A i ⊆ Y) hxA, hxEX.2⟩
  have hYfin : Y.Finite := M.set_finite Y hYE
  have hU_le : (⋃ i ∈ S, A i ∩ ((M.E \ X) ∩ M.E)).ncard ≤ (Y \ X).ncard :=
    ncard_le_ncard hU_sub hYfin.sdiff
  have hYsum : X.ncard + (Y \ X).ncard = Y.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (hYfin.subset hXY) hYfin.sdiff,
      union_sdiff_cancel hXY]
  omega

/-- Attainment companion to `cotransversal_rk_add_presentedSubsets_le_offset`: for any
presentation `A : ι → Set α` of `M✶` and any `X ⊆ M.E`, there exists `Y` with `X ⊆ Y ⊆ M.E`
attaining `M.rk X + M✶.rank + (presentedSubsets A Y).ncard = Fintype.card ι + Y.ncard`. -/
theorem exists_cotransversal_rk_add_presentedSubsets_eq_offset {ι α : Type*} [Fintype ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A)
    {X : Set α} (hX : X ⊆ M.E) :
    ∃ Y, X ⊆ Y ∧ Y ⊆ M.E ∧
      M.rk X + M✶.rank + (presentedSubsets A Y).ncard = Fintype.card ι + Y.ncard := by
  have hdual : M.rk X + M✶.rank = M✶.rk (M.E \ X) + X.ncard := by
    simpa [Matroid.dual_dual, Matroid.dual_ground] using M✶.dual_rk_add_rank hX
  have hEX_fin : ((M.E \ X) ∩ M.E).Finite := M.ground_finite.subset inter_subset_right
  obtain ⟨S, hS⟩ := Matroid.exists_finset_transversalMatroid_rk_eq M.E A hEX_fin
  have hM_rk : M✶.rk (M.E \ X) = (Matroid.transversalMatroid M.E A).rk (M.E \ X) := by
    simpa [Matroid.dual_ground] using congr_arg (fun N : Matroid α ↦ N.rk (M.E \ X)) hA.2
  rw [← hM_rk] at hS
  let Y : Set α := X ∪ ⋃ i ∈ S, A i
  have hXY : X ⊆ Y := subset_union_left
  have hYE : Y ⊆ M.E :=
    union_subset hX (iUnion₂_subset fun i _ ↦ by simpa [Matroid.dual_ground] using hA.1 i)
  have hYfin : Y.Finite := M.set_finite Y hYE
  have hYX_eq : Y \ X = ⋃ i ∈ S, A i ∩ ((M.E \ X) ∩ M.E) := by
    ext x
    simp only [Y, mem_sdiff, mem_union, mem_iUnion, mem_inter_iff]
    refine ⟨?_, fun ⟨i, hiS, hxA, ⟨_, hnxX⟩, _⟩ ↦ ⟨Or.inr ⟨i, hiS, hxA⟩, hnxX⟩⟩
    rintro ⟨hxX | ⟨i, hiS, hxA⟩, hnxX⟩
    · exact (hnxX hxX).elim
    · have hxE : x ∈ M.E := (show A i ⊆ M.E by simpa [Matroid.dual_ground] using hA.1 i) hxA
      exact ⟨i, hiS, hxA, ⟨hxE, hnxX⟩, hxE⟩
  have hYsum : X.ncard + (Y \ X).ncard = Y.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (hYfin.subset hXY) hYfin.sdiff,
      union_sdiff_cancel hXY]
  have hS_sub : (S : Set ι) ⊆ presentedSubsets A Y :=
    fun _ hiS ↦ (subset_biUnion_of_mem hiS).trans subset_union_right
  have hS_le_pres : S.card ≤ (presentedSubsets A Y).ncard := by
    rw [← ncard_coe_finset]; exact ncard_le_ncard hS_sub (toFinite _)
  have hSle : S.card ≤ Fintype.card ι := S.card_le_univ
  have hbound := cotransversal_rk_add_presentedSubsets_le_offset hA hXY hYE
  rw [← hYX_eq] at hS
  exact ⟨Y, hXY, hYE, by omega⟩

/-- General offset flat rank identity (without requiring `Fintype.card ι = M✶.rank`): for any
presentation `A : ι → Set α` of `M✶` and any flat `F` of `M`,
`M.rk F + M✶.rank + (presentedSubsets A F).ncard = Fintype.card ι + F.ncard`. -/
theorem cotransversal_rk_add_presentedSubsets_eq_offset_of_isFlat {ι α : Type*} [Fintype ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A)
    {F : Set α} (hF : M.IsFlat F) :
    M.rk F + M✶.rank + (presentedSubsets A F).ncard = Fintype.card ι + F.ncard := by
  obtain ⟨Y, hFY, hYE, hYeq⟩ :=
    exists_cotransversal_rk_add_presentedSubsets_eq_offset hA hF.subset_ground
  have hYY := cotransversal_rk_add_presentedSubsets_le_offset hA Subset.rfl hYE
  have hrk_eq : M.rk Y = M.rk F := le_antisymm (by omega) (M.rk_mono hFY)
  have hYF : Y = F := Subset.antisymm (fun y hyY ↦ by
    have hrk_ins : M.rk (insert y F) = M.rk F :=
      le_antisymm ((M.rk_mono (insert_subset hyY hFY)).trans_eq hrk_eq)
        (M.rk_mono (subset_insert y F))
    have hycl : y ∈ M.closure F :=
      (Matroid.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) (hYE hyY)).mpr hrk_ins
    rwa [hF.closure] at hycl) hFY
  rwa [hYF] at hYeq

/-- Integer-valued offset upper bound on `M.rk X` for `X ⊆ Y ⊆ M.E` without `card ι = M✶.rank`. -/
theorem cotransversal_rk_le_offset_int {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M✶ A) {X Y : Set α} (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) :
    (M.rk X : ℤ) ≤ (Fintype.card ι : ℤ) - (M✶.rank : ℤ) +
      ((Y.ncard : ℤ) - ((presentedSubsets A Y).ncard : ℤ)) := by
  have := cotransversal_rk_add_presentedSubsets_le_offset hA hXY hYE; omega

/-- Integer-valued offset flat rank identity without `card ι = M✶.rank`. -/
theorem cotransversal_rk_eq_offset_of_isFlat_int {ι α : Type*} [Fintype ι] {M : Matroid α}
    [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A) {F : Set α} (hF : M.IsFlat F) :
    (M.rk F : ℤ) = (Fintype.card ι : ℤ) - (M✶.rank : ℤ) +
      ((F.ncard : ℤ) - ((presentedSubsets A F).ncard : ℤ)) := by
  have := cotransversal_rk_add_presentedSubsets_eq_offset_of_isFlat hA hF; omega

/-- When `Fintype.card ι = M✶.rank`, every `Y ⊆ M.E` satisfies
`(presentedSubsets A Y).ncard ≤ Y.ncard`. -/
theorem presentedSubsets_ncard_le {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {Y : Set α} (hYE : Y ⊆ M.E) :
    (presentedSubsets A Y).ncard ≤ Y.ncard := by
  have := cotransversal_rk_add_presentedSubsets_le_offset hA Subset.rfl hYE; omega

/-- Subtraction-free rank bound for a co-transversal matroid under `Fintype.card ι = M✶.rank`:
for `X ⊆ Y ⊆ M.E`, `M.rk X + (presentedSubsets A Y).ncard ≤ Y.ncard`. -/
theorem cotransversal_rk_add_presentedSubsets_le {ι α : Type*} [Fintype ι] {M : Matroid α}
    [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {X Y : Set α} (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) :
    M.rk X + (presentedSubsets A Y).ncard ≤ Y.ncard := by
  have := cotransversal_rk_add_presentedSubsets_le_offset hA hXY hYE; omega

/-- Upper bound `M.rk X ≤ Y.ncard - (presentedSubsets A Y).ncard` for `X ⊆ Y ⊆ M.E` under
`Fintype.card ι = M✶.rank`. -/
theorem cotransversal_rk_le_ncard_sub {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {X Y : Set α} (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) :
    M.rk X ≤ Y.ncard - (presentedSubsets A Y).ncard := by
  have := cotransversal_rk_add_presentedSubsets_le hA hr hXY hYE; omega

/-- Integer-valued form of `cotransversal_rk_le_ncard_sub`. -/
theorem cotransversal_rk_le_ncard_sub_int {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {X Y : Set α} (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) :
    (M.rk X : ℤ) ≤ (Y.ncard : ℤ) - ((presentedSubsets A Y).ncard : ℤ) := by
  have := cotransversal_rk_add_presentedSubsets_le hA hr hXY hYE; omega

/-- Co-transversal rank formula: if `M✶` has presentation `A : ι → Set α` with
`Fintype.card ι = M✶.rank`, then for every `X ⊆ M.E`, `M.rk X` is the minimum over `Y`
(`X ⊆ Y ⊆ M.E`) of `Y.ncard - (presentedSubsets A Y).ncard`. -/
theorem cotransversal_rk_eq_sInf {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {X : Set α} (hX : X ⊆ M.E) :
    M.rk X = sInf ((fun Y ↦ Y.ncard - (presentedSubsets A Y).ncard) '' {Y | X ⊆ Y ∧ Y ⊆ M.E}) := by
  obtain ⟨Y₀, hXY₀, hY₀E, hY₀eq⟩ := exists_cotransversal_rk_add_presentedSubsets_eq_offset hA hX
  have hmem : M.rk X ∈
      (fun Y ↦ Y.ncard - (presentedSubsets A Y).ncard) '' {Y | X ⊆ Y ∧ Y ⊆ M.E} :=
    ⟨Y₀, ⟨hXY₀, hY₀E⟩, show Y₀.ncard - (presentedSubsets A Y₀).ncard = M.rk X by omega⟩
  refine le_antisymm (le_csInf ⟨M.rk X, hmem⟩ ?_) (Nat.sInf_le hmem)
  rintro _ ⟨Y, ⟨hXY, hYE⟩, rfl⟩
  exact cotransversal_rk_le_ncard_sub hA hr hXY hYE

/-- Subtraction-free flat rank formula for a co-transversal matroid under
`Fintype.card ι = M✶.rank`: `M.rk F + (presentedSubsets A F).ncard = F.ncard`. -/
theorem cotransversal_rk_add_presentedSubsets_eq_of_isFlat {ι α : Type*} [Fintype ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {F : Set α} (hF : M.IsFlat F) :
    M.rk F + (presentedSubsets A F).ncard = F.ncard := by
  have := cotransversal_rk_add_presentedSubsets_eq_offset_of_isFlat hA hF; omega

/-- Exact flat rank formula for a co-transversal matroid under `Fintype.card ι = M✶.rank`:
`M.rk F = F.ncard - (presentedSubsets A F).ncard` for every flat `F` of `M`. -/
theorem cotransversal_rk_eq_of_isFlat {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {F : Set α} (hF : M.IsFlat F) :
    M.rk F = F.ncard - (presentedSubsets A F).ncard := by
  have := cotransversal_rk_add_presentedSubsets_eq_of_isFlat hA hr hF; omega

/-- When `A : ι → Set α` presents a finite matroid `N` with `Fintype.card ι = N.rank`, Hall's
inequality `J.ncard ≤ (⋃ j ∈ J, A j).ncard` holds for every `J : Set ι`. -/
theorem ncard_le_ncard_biUnion_of_isPresentation {ι α : Type*} [Fintype ι] {N : Matroid α}
    [N.Finite] {A : ι → Set α} (hA : IsPresentation N A) (hr : Fintype.card ι = N.rank)
    (J : Set ι) : J.ncard ≤ (⋃ j ∈ J, A j).ncard :=
  (hasTransversal_iff_forall_ncard_biUnion_ge (fun i ↦ N.set_finite _ (hA.1 i))).mp
    (hA.hasTransversal_iff_rank_eq_card.mpr hr.symm) J

/-- Subtraction-free independence characterization of a finite co-transversal matroid under
`Fintype.card ι = M✶.rank`. -/
theorem cotransversal_indep_iff_add {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {X : Set α} (hX : X ⊆ M.E) :
    M.Indep X ↔ ∀ J : Set ι, (X ∩ ⋃ j ∈ J, A j).ncard + J.ncard ≤ (⋃ j ∈ J, A j).ncard := by
  have hXfin : X.Finite := M.set_finite X hX
  have hind_rk : M.Indep X ↔ M.rk X = X.ncard := by
    rw [← Matroid.nullity_eq_zero_iff_indep hX hXfin, Matroid.nullity_def,
      inter_eq_self_of_subset_left hX]
    have := Matroid.rk_le_ncard (M := M) hXfin; omega
  have hdual : M.rk X + M✶.rank = M✶.rk (M.E \ X) + X.ncard := by
    simpa [Matroid.dual_dual, Matroid.dual_ground] using M✶.dual_rk_add_rank hX
  have hrk_iff : M.rk X = X.ncard ↔ M✶.rk (M.E \ X) = Fintype.card ι := by omega
  have hA_res : IsPresentation (M✶ ↾ (M.E \ X)) (fun i ↦ A i ∩ (M.E \ X)) :=
    hA.restrict (by simp [sdiff_subset])
  have hres_rank : (M✶ ↾ (M.E \ X)).rank = M✶.rk (M.E \ X) := by
    rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Subset.rfl]
  rw [hind_rk, hrk_iff, ← hres_rank, ← hA_res.hasTransversal_iff_rank_eq_card,
    hasTransversal_iff_forall_ncard_biUnion_ge
      (fun _ ↦ M.ground_finite.subset (inter_subset_right.trans sdiff_subset))]
  refine forall_congr' fun J ↦ ?_
  let U : Set α := ⋃ j ∈ J, A j
  have hUE : U ⊆ M.E := iUnion₂_subset fun j _ ↦ by simpa [Matroid.dual_ground] using hA.1 j
  have hUfin : U.Finite := M.set_finite U hUE
  have hUdiff : (⋃ j ∈ J, A j ∩ (M.E \ X)) = U \ X := by
    ext x
    simp only [U, mem_iUnion, mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨j, hjJ, hxA, _, hnxX⟩ ↦ ⟨⟨j, hjJ, hxA⟩, hnxX⟩,
      fun ⟨⟨j, hjJ, hxA⟩, hnxX⟩ ↦ ⟨j, hjJ, hxA, hUE (mem_iUnion₂.mpr ⟨j, hjJ, hxA⟩), hnxX⟩⟩
  have hUpart : (X ∩ U).ncard + (U \ X).ncard = U.ncard := by
    have hunion : (X ∩ U) ∪ (U \ X) = U := by tauto_set
    have hdisj : Disjoint (X ∩ U) (U \ X) := disjoint_iff_inter_eq_empty.mpr (by tauto_set)
    rw [← ncard_union_eq hdisj (hUfin.subset inter_subset_right) hUfin.sdiff, hunion]
  rw [hUdiff]
  change J.ncard ≤ (U \ X).ncard ↔ (X ∩ U).ncard + J.ncard ≤ U.ncard
  omega

/-- Independence characterization of a finite co-transversal matroid under
`Fintype.card ι = M✶.rank`: `X ⊆ M.E` is independent in `M` if and only if
`(X ∩ ⋃ j ∈ J, A j).ncard ≤ (⋃ j ∈ J, A j).ncard - J.ncard` for every `J : Set ι`. -/
theorem cotransversal_indep_iff {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {X : Set α} (hX : X ⊆ M.E) :
    M.Indep X ↔ ∀ J : Set ι, (X ∩ ⋃ j ∈ J, A j).ncard ≤ (⋃ j ∈ J, A j).ncard - J.ncard := by
  rw [cotransversal_indep_iff_add hA hr hX]
  refine forall_congr' fun J ↦ ?_
  have := ncard_le_ncard_biUnion_of_isPresentation hA hr J
  omega

/-! ### 3. Cyclic Flats of Co-Transversal Matroids -/

/-- Every cyclic flat `F` of a finite co-transversal matroid `M` (with presentation `A` of `M✶`,
with no restriction on `Nat.card ι`) equals the union of the sets of `A` contained in `F`. -/
theorem eq_biUnion_presentedSubsets_of_isCyclicFlat {ι α : Type*} [Finite ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A)
    {F : Set α} (hF : M.IsCyclicFlat F) :
    F = ⋃ j ∈ presentedSubsets A F, A j := by
  classical
  cases nonempty_fintype ι
  obtain ⟨I₀, hI₀card, hA₀⟩ := hA.exists_subset_card_eq_rank
  have hr₀ : Fintype.card I₀ = M✶.rank := (Fintype.card_coe I₀).trans hI₀card
  refine Subset.antisymm (fun e heF ↦ ?_) (iUnion₂_subset fun _ hj ↦ hj)
  obtain ⟨C, hC, hCF, heC⟩ :=
    Matroid.mem_cyclicCore_iff.mp (hF.isCyclic.cyclicCore_eq.symm ▸ heF)
  have hCE : C ⊆ M.E := hCF.trans hF.subset_ground
  have hCdep : ¬ M.Indep C := hC.not_indep
  rw [cotransversal_indep_iff_add hA₀ hr₀ hCE] at hCdep
  push Not at hCdep
  obtain ⟨Je, hJe⟩ := hCdep
  let Xe : Set α := ⋃ j ∈ Je, A j.1
  have hXeE : Xe ⊆ M.E :=
    iUnion₂_subset fun j _ ↦ by simpa [Matroid.dual_ground] using hA.1 j.1
  have hCXe_dep : ¬ M.Indep (C ∩ Xe) := by
    rw [cotransversal_indep_iff_add hA₀ hr₀ (inter_subset_left.trans hCE)]
    push Not; exact ⟨Je, by simpa [Xe, inter_assoc] using hJe⟩
  have hCXe : C ⊆ Xe := inter_eq_left.mp (hC.eq_of_not_indep_subset hCXe_dep inter_subset_left)
  have hXe_cl : Xe ⊆ M.closure C := fun x hxXe ↦ by
    by_cases hxC : x ∈ C
    · exact M.subset_closure C hCE hxC
    · have hCe_ind : M.Indep (C \ {e}) := hC.sdiff_singleton_indep heC
      have hins_E : insert x (C \ {e}) ⊆ M.E :=
        insert_subset (hXeE hxXe) (sdiff_subset.trans hCE)
      have hins_dep : ¬ M.Indep (insert x (C \ {e})) := by
        rw [cotransversal_indep_iff_add hA₀ hr₀ hins_E]
        push Not
        refine ⟨Je, ?_⟩
        have hCfin : C.Finite := M.set_finite C hCE
        have h1 : (insert x (C \ {e})) ∩ Xe = insert x (C \ {e}) :=
          inter_eq_self_of_subset_left (insert_subset hxXe (sdiff_subset.trans hCXe))
        have h2 : C ∩ Xe = C := inter_eq_self_of_subset_left hCXe
        have hnc1 : (insert x (C \ {e})).ncard = (C \ {e}).ncard + 1 :=
          ncard_insert_of_notMem (fun h ↦ hxC h.1) hCfin.sdiff
        have hnc2 : (C \ {e}).ncard + 1 = C.ncard := ncard_sdiff_singleton_add_one heC hCfin
        change Xe.ncard < ((insert x (C \ {e})) ∩ Xe).ncard + Je.ncard
        rw [h1, hnc1, hnc2, ← h2]
        exact hJe
      have hx_cl : x ∈ M.closure (C \ {e}) := by_contra fun hnot_cl ↦
        hins_dep ((hCe_ind.insert_indep_iff_of_notMem (fun h ↦ hxC h.1)).mpr ⟨hXeE hxXe, hnot_cl⟩)
      exact M.closure_subset_closure sdiff_subset hx_cl
  have hXeF : Xe ⊆ F := hXe_cl.trans ((M.closure_subset_closure hCF).trans_eq hF.isFlat.closure)
  obtain ⟨j, hjJe, heAj⟩ := mem_iUnion₂.mp (hCXe heC)
  exact mem_iUnion₂.mpr ⟨j.1, (subset_biUnion_of_mem hjJe).trans hXeF, heAj⟩

/-- Existential form: every cyclic flat `F` of a finite co-transversal matroid `M` with dual
presentation `A : ι → Set α` equals `⋃ j ∈ J, A j` for some `J : Set ι`. -/
theorem exists_eq_biUnion_of_isCyclicFlat {ι α : Type*} [Finite ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M✶ A) {F : Set α} (hF : M.IsCyclicFlat F) :
    ∃ J : Set ι, F = ⋃ j ∈ J, A j :=
  ⟨presentedSubsets A F, eq_biUnion_presentedSubsets_of_isCyclicFlat hA hF⟩

/-! ### 4. Moving Between Presentations and Maximal Presentations -/

/-- Extensionality of finite matroids on a common ground set via natural-number set rank `rk`. -/
private lemma eq_of_rk_eq {α : Type*} {M N : Matroid α} [M.Finite] (hE : M.E = N.E)
    (hrk : ∀ X ⊆ M.E, M.rk X = N.rk X) : M = N := by
  have : N.Finite := ⟨hE ▸ M.ground_finite⟩
  refine Matroid.ext_indep hE fun I hIE ↦ ?_
  have hIfin : I.Finite := M.set_finite I hIE
  rw [← Matroid.nullity_eq_zero_iff_indep hIE hIfin,
    ← Matroid.nullity_eq_zero_iff_indep (hE ▸ hIE) hIfin,
    Matroid.nullity_def, Matroid.nullity_def,
    inter_eq_self_of_subset_left hIE, inter_eq_self_of_subset_left (hE ▸ hIE), hrk I hIE]

/-- Single-set presentation replacement (`DecidableEq`-free): given a presentation `A` of a finite
matroid `M`, replacing `A i` by `Bi ⊆ M.E` preserves `IsPresentation M` whenever
`M✶.closure Bi = M✶.closure (A i)` and
`(M✶.rk B : ℤ) < (B.ncard : ℤ) - (presentedSubsets A B).ncard` for every `B ⊆ M.E` with `Bi ⊆ B`
and `¬ A i ⊆ B`. -/
theorem IsPresentation.replace {ι α : Type*} [Finite ι] {M : Matroid α} [M.Finite]
    {A A' : ι → Set α} (hA : IsPresentation M A) {i : ι} {Bi : Set α}
    (hA'_ne : ∀ j ≠ i, A' j = A j) (hA'_eq : A' i = Bi)
    (hBi_sub : Bi ⊆ M.E) (hcl : M✶.closure Bi = M✶.closure (A i))
    (hstrict : ∀ B ⊆ M.E, Bi ⊆ B → ¬ A i ⊆ B →
      (M✶.rk B : ℤ) < (B.ncard : ℤ) - ((presentedSubsets A B).ncard : ℤ)) :
    IsPresentation M A' := by
  classical
  cases nonempty_fintype ι
  have hA'_sub : ∀ j, A' j ⊆ M.E := fun j ↦ by
    by_cases hj : j = i
    · rw [hj, hA'_eq]; exact hBi_sub
    · rw [hA'_ne j hj]; exact hA.1 j
  let N : Matroid α := Matroid.transversalMatroid M.E A'
  have : N.Finite := ⟨M.ground_finite⟩
  have hAN : IsPresentation N A' := ⟨hA'_sub, rfl⟩
  have hAM_dual : IsPresentation (M✶)✶ A := by rwa [Matroid.dual_dual]
  have hAN_dual : IsPresentation (N✶)✶ A' := by rwa [Matroid.dual_dual]
  have hMrank_le : M.rank ≤ Fintype.card ι := hA.rank_le_card
  have hNrank_le : N.rank ≤ Fintype.card ι := hAN.rank_le_card
  have hlower (Y : Set α) (hYE : Y ⊆ M.E) :
      (M✶.rk Y : ℤ) - ((Fintype.card ι : ℤ) - (M.rank : ℤ)) ≤
        (Y.ncard : ℤ) - ((presentedSubsets A' Y).ncard : ℤ) := by
    have hbase := cotransversal_rk_add_presentedSubsets_le_offset hAM_dual Subset.rfl
      (show Y ⊆ M✶.E by simpa using hYE)
    rw [Matroid.dual_dual] at hbase
    by_cases hAi : A i ⊆ Y <;> by_cases hBi : Bi ⊆ Y
    · have hpres : presentedSubsets A' Y = presentedSubsets A Y := by
        ext j; by_cases hj : j = i <;> [simp [hj, hA'_eq, hAi, hBi]; simp [hA'_ne j hj]]
      rw [hpres]; omega
    · have hpres_sub : presentedSubsets A' Y ⊆ presentedSubsets A Y := fun j hj ↦ by
        by_cases hji : j = i
        · simp [hji, hA'_eq, hBi] at hj
        · simpa [hA'_ne j hji] using hj
      have := ncard_le_ncard hpres_sub (toFinite _); omega
    · have hpres_eq : presentedSubsets A' Y = insert i (presentedSubsets A Y) := by
        ext j; by_cases hj : j = i <;> [simp [hj, hA'_eq, hBi]; simp [hA'_ne j hj, hj]]
      have hpres_card : (presentedSubsets A' Y).ncard = (presentedSubsets A Y).ncard + 1 := by
        rw [hpres_eq, ncard_insert_of_notMem hAi (toFinite _)]
      have := hstrict Y hYE hBi hAi; omega
    · have hpres : presentedSubsets A' Y = presentedSubsets A Y := by
        ext j; by_cases hj : j = i <;> [simp [hj, hA'_eq, hAi, hBi]; simp [hA'_ne j hj]]
      rw [hpres]; omega
  have hcl_eq (X : Set α) (hXE : X ⊆ M.E) :
      ((M✶.closure X).ncard : ℤ) - ((presentedSubsets A' (M✶.closure X)).ncard : ℤ) =
        (M✶.rk X : ℤ) - ((Fintype.card ι : ℤ) - (M.rank : ℤ)) := by
    let F := M✶.closure X
    have hF : M✶.IsFlat F := M✶.isFlat_closure X
    have hAi_iff : A i ⊆ F ↔ Bi ⊆ F :=
      ⟨fun hsub ↦ (M✶.subset_closure Bi hBi_sub).trans
          (hcl.trans_subset ((M✶.closure_subset_closure hsub).trans_eq hF.closure)),
        fun hsub ↦ (M✶.subset_closure (A i) (hA.1 i)).trans
          (hcl.symm.trans_subset ((M✶.closure_subset_closure hsub).trans_eq hF.closure))⟩
    have hpres : presentedSubsets A' F = presentedSubsets A F := by
      ext j; by_cases hj : j = i <;> [simp [hj, hA'_eq, hAi_iff]; simp [hA'_ne j hj]]
    have hF_off := cotransversal_rk_add_presentedSubsets_eq_offset_of_isFlat hAM_dual hF
    rw [Matroid.dual_dual] at hF_off
    have hrkF : M✶.rk F = M✶.rk X := Matroid.rk_closure_eq M✶ X
    change (F.ncard : ℤ) - ((presentedSubsets A' F).ncard : ℤ) =
      (M✶.rk X : ℤ) - ((Fintype.card ι : ℤ) - (M.rank : ℤ))
    rw [hpres]; omega
  have hrk_diff (X : Set α) (hXE : X ⊆ M.E) :
      (N✶.rk X : ℤ) = ((M.rank : ℤ) - (N.rank : ℤ)) + (M✶.rk X : ℤ) := by
    obtain ⟨Y₁, hXY₁, hY₁E, hY₁eq⟩ := exists_cotransversal_rk_add_presentedSubsets_eq_offset
      hAN_dual (show X ⊆ N✶.E by simpa [N] using hXE)
    rw [Matroid.dual_dual] at hY₁eq
    have hlow₁ := hlower Y₁ (by simpa [N] using hY₁E)
    have hrk_mono : M✶.rk X ≤ M✶.rk Y₁ := M✶.rk_mono hXY₁
    have hup₁ := cotransversal_rk_add_presentedSubsets_le_offset hAN_dual
      (M✶.subset_closure X hXE) (show M✶.closure X ⊆ N✶.E by
        simpa [N] using M✶.closure_subset_ground X)
    rw [Matroid.dual_dual] at hup₁
    have hcl_val := hcl_eq X hXE
    omega
  have hrank_eq : N.rank = M.rank := by
    have h0 := hrk_diff ∅ (empty_subset M.E)
    simp only [Matroid.rk_empty, Nat.cast_zero] at h0; omega
  have hdual_eq : M✶ = N✶ := eq_of_rk_eq (by simp [N]) fun X hXE ↦ by
    have h := hrk_diff X (by simpa using hXE); rw [hrank_eq] at h; omega
  have hMN : M = N := by rw [← Matroid.dual_dual M, ← Matroid.dual_dual N, hdual_eq]
  exact ⟨hA'_sub, hMN⟩

/-- `Function.update` form of single-set presentation replacement. -/
theorem IsPresentation.update {ι α : Type*} [Finite ι] [DecidableEq ι] {M : Matroid α}
    [M.Finite] {A : ι → Set α} (hA : IsPresentation M A) {i : ι} {Bi : Set α}
    (hBi_sub : Bi ⊆ M.E) (hcl : M✶.closure Bi = M✶.closure (A i))
    (hstrict : ∀ B ⊆ M.E, Bi ⊆ B → ¬ A i ⊆ B →
      (M✶.rk B : ℤ) < (B.ncard : ℤ) - ((presentedSubsets A B).ncard : ℤ)) :
    IsPresentation M (Function.update A i Bi) :=
  hA.replace (fun _ hj ↦ Function.update_of_ne hj Bi A) (Function.update_self i Bi A)
    hBi_sub hcl hstrict

/-- A *maximal presentation* of a transversal matroid `M` is a presentation `A : ι → Set α` of `M`
in which every set `A i` is a cyclic flat of the dual matroid `M✶`. -/
def IsMaximalPresentation {ι α : Type*} [Finite ι] (M : Matroid α) (A : ι → Set α) : Prop :=
  IsPresentation M A ∧ ∀ i, M✶.IsCyclicFlat (A i)

/-- Unfolding characterization of `IsMaximalPresentation`. -/
theorem isMaximalPresentation_def {ι α : Type*} [Finite ι] (M : Matroid α) (A : ι → Set α) :
    IsMaximalPresentation M A ↔ IsPresentation M A ∧ ∀ i, M✶.IsCyclicFlat (A i) := Iff.rfl

/-- Every maximal presentation of `M` is a presentation of `M`. -/
theorem IsMaximalPresentation.isPresentation {ι α : Type*} [Finite ι] {M : Matroid α}
    {A : ι → Set α} (h : IsMaximalPresentation M A) : IsPresentation M A := h.1

/-- Every member of a maximal presentation of `M` is a cyclic flat of `M✶`. -/
theorem IsMaximalPresentation.isCyclicFlat_dual {ι α : Type*} [Finite ι] {M : Matroid α}
    {A : ι → Set α} (h : IsMaximalPresentation M A) (i : ι) : M✶.IsCyclicFlat (A i) := h.2 i

/-- Replacing every set `A i` in a presentation of a finite matroid `M` by its coclosure
`M✶.closure (A i)` yields another presentation of `M` (without requiring
`Nat.card ι = M.rank`). -/
theorem isPresentation_dual_closure {ι α : Type*} [Finite ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M A) :
    IsPresentation M (fun i ↦ M✶.closure (A i)) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ S : Finset ι,
      IsPresentation M (fun j ↦ if j ∈ S then M✶.closure (A j) else A j) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hA
  | @insert i S hiS ih =>
    refine ih.replace (i := i) (Bi := M✶.closure (A i)) (fun j hji ↦ by simp [hji]) (by simp)
      (by simpa using M✶.closure_subset_ground (A i)) (by simp [hiS])
      fun B _ hBiB hnAiB ↦ ?_
    exact False.elim (hnAiB (by
      simpa [hiS] using (M✶.subset_closure (A i) (by simpa using hA.1 i)).trans hBiB))

/-- Bondy–Welsh maximal presentation theorem: if `A : ι → Set α` is a presentation of a finite
matroid `M` with `Fintype.card ι = M.rank`, then `fun i ↦ M✶.closure (A i)` is a maximal
presentation of `M`. -/
theorem isMaximalPresentation_dual_closure {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M A) (hr : Fintype.card ι = M.rank) :
    IsMaximalPresentation M (fun i ↦ M✶.closure (A i)) := by
  classical
  refine ⟨isPresentation_dual_closure hA, fun i ↦ ?_⟩
  let F : Set α := M✶.closure (A i)
  have hF_flat : M✶.IsFlat F := M✶.isFlat_closure (A i)
  have hFE : F ⊆ M.E := by simpa using hF_flat.subset_ground
  have hAM_dual : IsPresentation (M✶)✶ A := by rwa [Matroid.dual_dual]
  have hr_dual : Fintype.card ι = (M✶)✶.rank := by rwa [Matroid.dual_dual]
  let U : Set α := ⋃ j ∈ presentedSubsets A F, A j
  have hAiU : A i ⊆ U :=
    subset_biUnion_of_mem (M✶.subset_closure (A i) (by simpa using hA.1 i))
  have hUF : U ⊆ F := iUnion₂_subset fun _ hj ↦ hj
  have hrkUF : M✶.rk U = M✶.rk F := le_antisymm (M✶.rk_mono hUF) (by
    have h := M✶.rk_mono hAiU; rwa [← Matroid.rk_closure_eq M✶ (A i)] at h)
  have hpresUF : presentedSubsets A U = presentedSubsets A F :=
    Subset.antisymm (presentedSubsets_mono A hUF) fun _ hj ↦ subset_biUnion_of_mem hj
  have hF_eq := cotransversal_rk_add_presentedSubsets_eq_of_isFlat hAM_dual hr_dual hF_flat
  have hU_le := cotransversal_rk_add_presentedSubsets_le hAM_dual hr_dual Subset.rfl
    (show U ⊆ M✶.E by simpa using hUF.trans hFE)
  rw [hrkUF, hpresUF] at hU_le
  have hUF_eq : U = F := eq_of_subset_of_ncard_le hUF (by omega) (M.set_finite F hFE)
  change M✶.IsCyclicFlat F
  refine ⟨hF_flat, ?_⟩
  rw [Matroid.isCyclic_iff_compl_isFlat_dual, Matroid.dual_dual, Matroid.dual_ground]
  refine ⟨hFE, Matroid.isFlat_iff_closure_eq.mpr <|
    Subset.antisymm (fun y hycl ↦ ?_) (M.subset_closure _ sdiff_subset)⟩
  have hyE : y ∈ M.E := M.closure_subset_ground _ hycl
  refine ⟨hyE, fun hyF ↦ ?_⟩
  rw [← hUF_eq] at hyF
  obtain ⟨j₀, hj₀F, hyAj₀⟩ := mem_iUnion₂.mp hyF
  obtain ⟨I, hI⟩ := M.exists_isBasis (M.E \ F)
  have hy_clI : y ∈ M.closure I := by rwa [hI.closure_eq_closure]
  have hy_notI : y ∉ I :=
    fun hyI ↦ (hI.subset hyI).2 (hUF_eq ▸ mem_iUnion₂.mpr ⟨j₀, hj₀F, hyAj₀⟩)
  have hnot_ind : ¬ M.Indep (insert y I) :=
    fun hind ↦ ((hI.indep.insert_indep_iff_of_notMem hy_notI).mp hind).2 hy_clI
  obtain ⟨_, g, hg, hmem⟩ := hA.indep_iff.mp hI.indep
  have hgj₀ (x : I) : g x ≠ j₀ := fun h_eq ↦ (hI.subset x.2).2 (hj₀F (h_eq ▸ hmem x))
  let g' : ↑(insert y I) → ι := fun z ↦ if hz : (z : α) ∈ I then g ⟨z.1, hz⟩ else j₀
  have hpt : Matroid.IsPartialTransversal A (insert y I) :=
    ⟨g', fun a b hab ↦ by
      dsimp [g'] at hab
      split_ifs at hab with ha hb hb
      · exact Subtype.ext (Subtype.mk.inj (hg hab))
      · exact (hgj₀ ⟨a.1, ha⟩ hab).elim
      · exact (hgj₀ ⟨b.1, hb⟩ hab.symm).elim
      · exact Subtype.ext ((a.2.elim id fun h ↦ (ha h).elim).trans
          (b.2.elim id fun h ↦ (hb h).elim).symm),
    fun z ↦ by
      dsimp [g']
      split_ifs with hz
      · exact hmem ⟨z.1, hz⟩
      · rwa [z.2.elim id fun h ↦ (hz h).elim]⟩
  exact hnot_ind (hA.indep_iff.mpr ⟨insert_subset hyE hI.indep.subset_ground, hpt⟩)

/-! ### 5. Mason's $\alpha$-Function and $\alpha$-Criterion -/

/-- The family of cyclic flats of a finite matroid `M` is finite. -/
theorem finite_setOf_isCyclicFlat {α : Type*} (M : Matroid α) [M.Finite] :
    {F : Set α | M.IsCyclicFlat F}.Finite :=
  M.ground_finite.powerset.subset fun _ hF ↦ hF.subset_ground

/-- For any finite matroid `M` and set `X`, `{F : Set α | M.IsCyclicFlat F ∧ F ⊂ X}` is finite. -/
theorem finite_setOf_isCyclicFlat_ssubset {α : Type*} (M : Matroid α) [M.Finite] (X : Set α) :
    {F : Set α | M.IsCyclicFlat F ∧ F ⊂ X}.Finite :=
  (finite_setOf_isCyclicFlat M).subset fun _ hF ↦ hF.1

/-- For any finite matroid `M` and set `X`, `{F : Set α | M.IsCyclicFlat F ∧ F ⊆ X}` is finite. -/
theorem finite_setOf_isCyclicFlat_subset {α : Type*} (M : Matroid α) [M.Finite] (X : Set α) :
    {F : Set α | M.IsCyclicFlat F ∧ F ⊆ X}.Finite :=
  (finite_setOf_isCyclicFlat M).subset fun _ hF ↦ hF.1

/-- Mason's recursive invariant $\alpha_M(X) \in \mathbb{Z}$ on a matroid `M`, defined by
well-founded recursion on `(X ∩ M.E).ncard` as
`|(X ∩ M.E)| - r_M(X) - ∑_{F ∈ Z(M), F ⊂ X ∩ M.E} α_M(F)` when `X ∩ M.E` is finite (`0`
otherwise). -/
noncomputable def masonAlpha {α : Type*} (M : Matroid α) (X : Set α) : ℤ :=
  @dite ℤ (X ∩ M.E).Finite (Classical.dec _)
    (fun hfin ↦
      let hS : {F : Set α | M.IsCyclicFlat F ∧ F ⊂ X ∩ M.E}.Finite :=
        hfin.powerset.subset fun _ hF ↦ hF.2.subset
      ((X ∩ M.E).ncard : ℤ) - (M.rk X : ℤ) -
        hS.toFinset.attach.sum fun F ↦ masonAlpha M F.1)
    (fun _ ↦ 0)
termination_by (X ∩ M.E).ncard
decreasing_by
  have hmem : F.1 ∈ {F : Set α | M.IsCyclicFlat F ∧ F ⊂ X ∩ M.E} := hS.mem_toFinset.mp F.2
  rw [inter_eq_self_of_subset_left hmem.1.subset_ground]
  exact ncard_lt_ncard hmem.2 hfin

/-- Proof-irrelevant `finsum` (`∑ᶠ`) unfolding equation for `masonAlpha M X`. -/
theorem masonAlpha_def {α : Type*} (M : Matroid α) (X : Set α) :
    masonAlpha M X =
      @ite ℤ (X ∩ M.E).Finite (Classical.dec _)
        (((X ∩ M.E).ncard : ℤ) - (M.rk X : ℤ) -
          ∑ᶠ F ∈ {F : Set α | M.IsCyclicFlat F ∧ F ⊂ X ∩ M.E}, masonAlpha M F)
        0 := by
  rw [masonAlpha]
  split_ifs with hfin
  · dsimp only
    let hS : {F : Set α | M.IsCyclicFlat F ∧ F ⊂ X ∩ M.E}.Finite :=
      hfin.powerset.subset fun _ hF ↦ hF.2.subset
    rw [Finset.sum_attach, finsum_mem_eq_finite_toFinset_sum _ hS]
  · rfl

/-- Intersecting `X` with `M.E` preserves `masonAlpha M`. -/
@[simp]
theorem masonAlpha_inter_ground {α : Type*} (M : Matroid α) (X : Set α) :
    masonAlpha M (X ∩ M.E) = masonAlpha M X := by
  have hEq : (X ∩ M.E) ∩ M.E = X ∩ M.E := by rw [inter_assoc, inter_self]
  rw [masonAlpha_def M (X ∩ M.E), masonAlpha_def M X, Matroid.rk_inter_ground, hEq]

/-- Mason's $\alpha$-function vanishes at the empty set for every matroid `M`. -/
@[simp]
theorem masonAlpha_empty {α : Type*} (M : Matroid α) : masonAlpha M ∅ = 0 := by
  rw [masonAlpha_def]
  have hfin : ((∅ : Set α) ∩ M.E).Finite := by simp
  split_ifs
  have hS : {F : Set α | M.IsCyclicFlat F ∧ F ⊂ (∅ : Set α) ∩ M.E} = ∅ :=
    eq_empty_of_forall_notMem fun F ⟨_, hF⟩ ↦ hF.not_ge (inter_subset_left.trans (empty_subset F))
  rw [hS]
  simp

/-- `finsum` (`∑ᶠ`) recursion equation for `masonAlpha M X` over `{F | M.IsCyclicFlat F ∧ F ⊂ X}`
when `M` is finite and `X ⊆ M.E`. -/
theorem masonAlpha_eq_finsum_ssubset {α : Type*} {M : Matroid α} [M.Finite] {X : Set α}
    (hX : X ⊆ M.E) :
    masonAlpha M X = (X.ncard : ℤ) - (M.rk X : ℤ) -
      ∑ᶠ F ∈ {F : Set α | M.IsCyclicFlat F ∧ F ⊂ X}, masonAlpha M F := by
  have hfin : (X ∩ M.E).Finite := M.set_finite _ inter_subset_right
  rw [masonAlpha_def]
  split_ifs
  rw [inter_eq_self_of_subset_left hX]

/-- `Finset.sum` recursion equation for `masonAlpha M X` when `M` is finite and `X ⊆ M.E`. -/
theorem masonAlpha_eq_sum_toFinset {α : Type*} {M : Matroid α} [M.Finite] {X : Set α}
    (hX : X ⊆ M.E) (hfin : {F : Set α | M.IsCyclicFlat F ∧ F ⊂ X}.Finite) :
    masonAlpha M X = (X.ncard : ℤ) - (M.rk X : ℤ) - ∑ F ∈ hfin.toFinset, masonAlpha M F := by
  rw [masonAlpha_eq_finsum_ssubset hX, finsum_mem_eq_finite_toFinset_sum _ hfin]

/-- Bundled `Matroid.CyclicFlat` `finsum` equation for `masonAlpha M X` when `M` is finite and
`X ⊆ M.E`. -/
theorem masonAlpha_eq {α : Type*} {M : Matroid α} [M.Finite] {X : Set α} (hX : X ⊆ M.E) :
    masonAlpha M X = (X.ncard : ℤ) - (M.rk X : ℤ) -
      ∑ᶠ (F : {F : M.CyclicFlat // (F : Set α) ⊂ X}), masonAlpha M (F.1 : Set α) := by
  classical
  let hfin := finite_setOf_isCyclicFlat_ssubset M X
  rw [masonAlpha_eq_sum_toFinset hX hfin]
  congr 1
  have : Finite {F : M.CyclicFlat // (F : Set α) ⊂ X} :=
    Finite.of_injective
      (fun F : {F : M.CyclicFlat // (F : Set α) ⊂ X} ↦
        (⟨(F.1 : Set α), hfin.mem_toFinset.mpr ⟨F.1.isCyclicFlat, F.2⟩⟩ : hfin.toFinset))
      fun _ _ hab ↦ Subtype.ext (SetLike.coe_injective (Subtype.mk.inj hab))
  let _ : Fintype {F : M.CyclicFlat // (F : Set α) ⊂ X} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.sum_bij (fun (F : {F : M.CyclicFlat // (F : Set α) ⊂ X}) _ ↦ (F.1 : Set α))
    (fun F _ ↦ hfin.mem_toFinset.mpr ⟨F.1.isCyclicFlat, F.2⟩)
    (fun _ _ _ _ hab ↦ Subtype.ext (SetLike.coe_injective hab))
    (fun Z hZ ↦
      let ⟨hZcf, hZX⟩ := hfin.mem_toFinset.mp hZ
      ⟨⟨⟨Z, hZcf⟩, hZX⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Rearranged proper-subset cyclic-flat sum identity for `masonAlpha`: for `X ⊆ M.E`,
`∑_{F ∈ Z(M), F ⊂ X} α_M(F) = |X| - r_M(X) - α_M(X)`. -/
theorem sum_masonAlpha_isCyclicFlat_ssubset_eq {α : Type*} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) (hfin : {F : Set α | M.IsCyclicFlat F ∧ F ⊂ X}.Finite) :
    ∑ F ∈ hfin.toFinset, masonAlpha M F = (X.ncard : ℤ) - (M.rk X : ℤ) - masonAlpha M X := by
  have := masonAlpha_eq_sum_toFinset hX hfin; omega

/-- On a cyclic flat `F` of `M`, summing `masonAlpha M Z` over all cyclic flats `Z ⊆ F` yields
`F.ncard - M.rk F`. -/
theorem sum_masonAlpha_isCyclicFlat_subset_eq_of_isCyclicFlat {α : Type*} {M : Matroid α}
    [M.Finite] {F : Set α} (hF : M.IsCyclicFlat F)
    (hfin : {Z : Set α | M.IsCyclicFlat Z ∧ Z ⊆ F}.Finite) :
    ∑ Z ∈ hfin.toFinset, masonAlpha M Z = (F.ncard : ℤ) - (M.rk F : ℤ) := by
  classical
  let hS := finite_setOf_isCyclicFlat_ssubset M F
  have hF_mem : F ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hF, Subset.rfl⟩
  have herase : hfin.toFinset.erase F = hS.toFinset := by
    ext Z; simp only [Finset.mem_erase, Finite.mem_toFinset, mem_ofPred_eq, ssubset_iff_subset_ne]
    tauto
  rw [← Finset.add_sum_erase _ _ hF_mem, herase,
    sum_masonAlpha_isCyclicFlat_ssubset_eq hF.subset_ground hS]
  omega

/-- On a subset `X ⊆ M.E` that is *not* a cyclic flat of `M`, summing `masonAlpha M Z` over all
cyclic flats `Z ⊆ X` yields `(X.ncard : ℤ) - (M.rk X : ℤ) - masonAlpha M X`. -/
theorem sum_masonAlpha_isCyclicFlat_subset_eq_of_not_isCyclicFlat {α : Type*} {M : Matroid α}
    [M.Finite] {X : Set α} (hX : X ⊆ M.E) (hnCF : ¬ M.IsCyclicFlat X)
    (hfin : {Z : Set α | M.IsCyclicFlat Z ∧ Z ⊆ X}.Finite) :
    ∑ Z ∈ hfin.toFinset, masonAlpha M Z = (X.ncard : ℤ) - (M.rk X : ℤ) - masonAlpha M X := by
  let hS := finite_setOf_isCyclicFlat_ssubset M X
  have htf : hfin.toFinset = hS.toFinset := by
    ext Z; simp only [Finite.mem_toFinset, mem_ofPred_eq, ssubset_iff_subset_ne]
    exact ⟨fun ⟨hZ, hZX⟩ ↦ ⟨hZ, hZX, fun hEq ↦ hnCF (hEq ▸ hZ)⟩, fun ⟨hZ, hZX, _⟩ ↦ ⟨hZ, hZX⟩⟩
  rw [htf, sum_masonAlpha_isCyclicFlat_ssubset_eq hX hS]

/-- Combined subset cyclic-flat sum identity for `masonAlpha` on any `X ⊆ M.E`. -/
theorem sum_masonAlpha_isCyclicFlat_subset_eq {α : Type*} {M : Matroid α} [M.Finite]
    {X : Set α} [Decidable (M.IsCyclicFlat X)] (hX : X ⊆ M.E)
    (hfin : {Z : Set α | M.IsCyclicFlat Z ∧ Z ⊆ X}.Finite) :
    ∑ Z ∈ hfin.toFinset, masonAlpha M Z =
      (X.ncard : ℤ) - (M.rk X : ℤ) - if M.IsCyclicFlat X then 0 else masonAlpha M X := by
  split_ifs with hCF
  · simpa using sum_masonAlpha_isCyclicFlat_subset_eq_of_isCyclicFlat hCF hfin
  · exact sum_masonAlpha_isCyclicFlat_subset_eq_of_not_isCyclicFlat hX hCF hfin

/-- At the minimum cyclic flat `M.loops`, `masonAlpha M M.loops` equals `(M.loops.ncard : ℤ)`. -/
@[simp]
theorem masonAlpha_loops {α : Type*} (M : Matroid α) [M.Finite] :
    masonAlpha M M.loops = (M.loops.ncard : ℤ) := by
  let hfin := finite_setOf_isCyclicFlat_ssubset M M.loops
  rw [masonAlpha_eq_sum_toFinset M.loops_subset_ground hfin]
  have htf : hfin.toFinset = ∅ := by
    ext Z; simp only [Finite.mem_toFinset, mem_ofPred_eq, Finset.notMem_empty, iff_false]
    exact fun ⟨hZ, hZss⟩ ↦ hZss.not_ge hZ.isFlat.loops_subset
  have hrk : M.rk M.loops = 0 := by rw [Matroid.loops, Matroid.rk_closure_eq, Matroid.rk_empty]
  simp [htf, hrk]

/-- Multiplicity of cyclic flats in a rank-sized maximal presentation: if `M✶` has maximal
presentation `A : ι → Set α` with `Fintype.card ι = M✶.rank`, then for every cyclic flat `F` of
`M`, the number of indices `i : ι` with `A i = F` equals `masonAlpha M F`. -/
theorem ncard_eq_masonAlpha_of_isMaximalPresentation {ι α : Type*} [Fintype ι] {M : Matroid α}
    [M.Finite] {A : ι → Set α} (hA : IsMaximalPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {F : Set α} (hF : M.IsCyclicFlat F) :
    (({i : ι | A i = F}.ncard : ℤ)) = masonAlpha M F := by
  classical
  have hA_cf : ∀ i, M.IsCyclicFlat (A i) := fun i ↦ by simpa [Matroid.dual_dual] using hA.2 i
  suffices ∀ n : ℕ, ∀ {Z : Set α}, M.IsCyclicFlat Z → Z.ncard = n →
      (({i : ι | A i = Z}.ncard : ℤ)) = masonAlpha M Z from this F.ncard hF rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Z hZ hZcard
    let hS := finite_setOf_isCyclicFlat_ssubset M Z
    let Pf : Finset ι := (presentedSubsets A Z).toFinset
    let Ef : Finset ι := {i : ι | A i = Z}.toFinset
    let fib : Set α → Finset ι := fun W ↦ {i : ι | A i = W}.toFinset
    have hdisj_fib : (hS.toFinset : Set (Set α)).PairwiseDisjoint fib := fun W₁ _ W₂ _ hne ↦ by
      change Disjoint (fib W₁) (fib W₂); rw [Finset.disjoint_left]
      exact fun i hi₁ hi₂ ↦
        hne ((by simpa [fib] using hi₁ : A i = W₁).symm.trans (by simpa [fib] using hi₂))
    have hdisj_E : Disjoint Ef (hS.toFinset.biUnion fib) := Finset.disjoint_left.mpr
      fun i hiE hiU ↦ by
        obtain ⟨W, hWmem, hiW⟩ := Finset.mem_biUnion.mp hiU
        exact (hS.mem_toFinset.mp hWmem).2.ne
          ((by simpa [fib] using hiW : A i = W).symm.trans (by simpa [Ef] using hiE))
    have hPf_eq : Pf = Ef ∪ hS.toFinset.biUnion fib := by
      ext i
      simp only [Pf, Ef, fib, mem_toFinset, mem_presentedSubsets_iff, mem_ofPred_eq,
        Finset.mem_union, Finset.mem_biUnion, Finite.mem_toFinset]
      exact ⟨fun hsub ↦ (eq_or_ssubset_of_subset hsub).imp id fun hss ↦ ⟨A i, ⟨hA_cf i, hss⟩, rfl⟩,
        fun h ↦ h.elim Eq.subset fun ⟨_, ⟨_, hWss⟩, hEq⟩ ↦ hEq.trans_subset hWss.subset⟩
    have hPf_card : (presentedSubsets A Z).ncard =
        {i : ι | A i = Z}.ncard + ∑ W ∈ hS.toFinset, {i : ι | A i = W}.ncard := by
      rw [ncard_eq_toFinset_card' (presentedSubsets A Z),
        ncard_eq_toFinset_card' {i : ι | A i = Z}]
      change Pf.card = Ef.card + ∑ W ∈ hS.toFinset, {i : ι | A i = W}.ncard
      rw [hPf_eq, Finset.card_union_of_disjoint hdisj_E, Finset.card_biUnion hdisj_fib]
      exact congr_arg (Ef.card + ·)
        (Finset.sum_congr rfl fun W _ ↦ (ncard_eq_toFinset_card' {i : ι | A i = W}).symm)
    have hsum_ih : ∑ W ∈ hS.toFinset, (({i : ι | A i = W}.ncard : ℤ)) =
        ∑ W ∈ hS.toFinset, masonAlpha M W :=
      Finset.sum_congr rfl fun W hW ↦ by
        obtain ⟨hWcf, hWss⟩ := hS.mem_toFinset.mp hW
        exact ih W.ncard (hZcard ▸ ncard_lt_ncard hWss (M.set_finite Z hZ.subset_ground)) hWcf rfl
    have hrk_flat := cotransversal_rk_add_presentedSubsets_eq_of_isFlat hA.1 hr hZ.isFlat
    have halpha := masonAlpha_eq_sum_toFinset hZ.subset_ground hS
    have hPf_int : ((presentedSubsets A Z).ncard : ℤ) =
        ({i : ι | A i = Z}.ncard : ℤ) + ∑ W ∈ hS.toFinset, masonAlpha M W := by
      rw [hPf_card]; push_cast; rw [hsum_ih]
    omega

/-- Nonnegativity of `masonAlpha M F` on cyclic flats `F` when `M✶` admits a rank-sized maximal
presentation. -/
theorem masonAlpha_nonneg_of_isMaximalPresentation {ι α : Type*} [Fintype ι] {M : Matroid α}
    [M.Finite] {A : ι → Set α} (hA : IsMaximalPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {F : Set α} (hF : M.IsCyclicFlat F) : 0 ≤ masonAlpha M F := by
  rw [← ncard_eq_masonAlpha_of_isMaximalPresentation hA hr hF]; omega

/-- Hypothesis-sharpness counterexample for `ncard_eq_masonAlpha_of_isMaximalPresentation` when
`Fintype.card ι = M✶.rank` is omitted: on the connected, loopless, coloopless uniform matroid
$M = U_{1,2}$ on `{0, 1}`, `A = ![{0, 1}, ∅]` is a maximal presentation of `M✶` and `∅` is a
cyclic flat of `M`, yet `({i | A i = ∅}.ncard : ℤ) = 1 ≠ 0 = masonAlpha M ∅`. -/
theorem exists_isMaximalPresentation_ncard_ne_masonAlpha :
    ∃ (M : Matroid ℕ) (_ : M.Finite) (_ : M.Nonempty) (_ : M.Connected)
      (_ : M.Loopless) (_ : M✶.Loopless) (A : Fin 2 → Set ℕ) (F : Set ℕ),
      IsMaximalPresentation M✶ A ∧ M.IsCyclicFlat F ∧
      (({i : Fin 2 | A i = F}.ncard : ℤ)) = 1 ∧ masonAlpha M F = 0 ∧
      (({i : Fin 2 | A i = F}.ncard : ℤ)) ≠ masonAlpha M F := by
  let E : Set ℕ := {0, 1}
  let M : Matroid ℕ := Matroid.unifOn E 1
  have hEfin : E.Finite := by simp [E]
  have hEncard : E.ncard = 2 := by simp [E]
  have hEencard : E.encard = 2 := by rw [← hEfin.cast_ncard_eq, hEncard]; rfl
  have hMfin : M.Finite := ⟨hEfin⟩
  have hMconn : M.Connected :=
    Matroid.unifOn_connected_of_pos (by omega) (by rw [hEencard]; norm_cast)
  have hMdual : M✶ = M := by
    change (Matroid.unifOn E 1)✶ = Matroid.unifOn E 1
    rw [Matroid.unifOn_dual_eq hEfin (by omega), hEncard]
  have hMloop : M.Loopless := Matroid.loopless_iff_forall_isNonloop.mpr fun e heE ↦ by
    rw [← Matroid.indep_singleton, Matroid.unifOn_indep_iff]
    exact ⟨singleton_subset_iff.mpr heE, by simp⟩
  let A : Fin 2 → Set ℕ := ![E, ∅]
  have hA_pres : IsPresentation M✶ A := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [A, M, E], ?_⟩
    rw [hMdual]; refine Matroid.ext_indep rfl fun I hIE ↦ ?_
    have hIE' : I ⊆ E := by simpa [M] using hIE
    have hIfin : I.Finite := hEfin.subset hIE'
    simp only [M, Matroid.unifOn_indep_iff, Matroid.unifOn_ground,
      Matroid.transversalMatroid_indep_iff, and_iff_right hIE', ← hIfin.cast_ncard_eq,
      Nat.cast_one, Nat.cast_le_one]
    refine ⟨fun hle ↦ ?_, fun ⟨g, hg, hmem⟩ ↦ ?_⟩
    · rcases (show I.ncard = 0 ∨ I.ncard = 1 by omega) with h0 | h1
      · rw [(ncard_eq_zero hIfin).mp h0]; exact Matroid.isPartialTransversal_empty A
      · obtain ⟨x, rfl⟩ := ncard_eq_one.mp h1
        exact Matroid.isPartialTransversal_singleton_iff.mpr ⟨0, hIE' (mem_singleton x)⟩
    · by_contra hgt
      have hle2 : I.ncard ≤ E.ncard := ncard_le_ncard hIE' hEfin
      have hIE_eq : I = E := eq_of_subset_of_ncard_le hIE' (by omega) hEfin
      subst hIE_eq
      have hg0 (x : E) : g x = 0 := by
        have hm := hmem x
        rcases Fin.eq_zero_or_eq_succ (g x) with h0 | ⟨j, hj⟩
        · exact h0
        · rw [Fin.eq_zero j] at hj; simp [A, hj] at hm
      exact absurd (Subtype.mk.inj (hg ((hg0 ⟨0, by simp [E]⟩).trans
        (hg0 ⟨1, by simp [E]⟩).symm))) (by omega)
  have hE_cf : M.IsCyclicFlat E := ⟨M.ground_isFlat,
    (Matroid.unifOn_isCircuit_iff.mpr ⟨Subset.rfl, by rw [hEencard]; rfl⟩).isCyclic⟩
  have hempty_cf : M.IsCyclicFlat ∅ := by simpa [M.loops_eq_empty] using M.isCyclicFlat_loops
  have hA_max : IsMaximalPresentation M✶ A := ⟨hA_pres, fun i ↦ by
    rw [Matroid.dual_dual]; fin_cases i <;> [simpa [A] using hE_cf; simpa [A] using hempty_cf]⟩
  have hset_eq : {i : Fin 2 | A i = ∅} = {1} := by
    ext i; fin_cases i <;> [simp [A, E, (insert_nonempty 0 ({1} : Set ℕ)).ne_empty]; simp [A]]
  have hncard : (({i : Fin 2 | A i = ∅}.ncard : ℤ)) = 1 := by rw [hset_eq, ncard_singleton]; rfl
  exact ⟨M, hMfin, ⟨⟨0, by simp [M, E]⟩⟩, hMconn, hMloop, by rwa [hMdual], A, ∅, hA_max, hempty_cf,
    hncard, masonAlpha_empty M, by rw [hncard, masonAlpha_empty]; omega⟩

/-- Companion counterexample where every member of the maximal presentation is nonempty: on
$M = U_{0,2}$ (`Matroid.loopyOn {0, 1}`), `A : Fin 3 → Set ℕ := fun _ ↦ {0, 1}` is a maximal
presentation of `M✶ = freeOn {0, 1}` with nonempty sets, yet `{0, 1}` appears `3` times while
`masonAlpha M {0, 1} = 2`. -/
theorem exists_nonempty_isMaximalPresentation_ncard_ne_masonAlpha :
    ∃ (M : Matroid ℕ) (_ : M.Finite) (_ : M.Nonempty) (A : Fin 3 → Set ℕ) (F : Set ℕ),
      (∀ i, (A i).Nonempty) ∧ IsMaximalPresentation M✶ A ∧ M.IsCyclicFlat F ∧
      (({i : Fin 3 | A i = F}.ncard : ℤ)) = 3 ∧ masonAlpha M F = 2 ∧
      (({i : Fin 3 | A i = F}.ncard : ℤ)) ≠ masonAlpha M F := by
  let E : Set ℕ := {0, 1}
  let M : Matroid ℕ := Matroid.loopyOn E
  let A : Fin 3 → Set ℕ := fun _ ↦ E
  have hA_pres : IsPresentation M✶ A := by
    refine ⟨fun _ ↦ by simp [A, M], ?_⟩
    rw [show M✶ = Matroid.freeOn E from Matroid.loopyOn_dual_eq]
    refine Matroid.ext_indep rfl fun I hIE ↦ ?_
    have hIE' : I ⊆ E := by simpa using hIE
    simp only [Matroid.freeOn_indep_iff, Matroid.transversalMatroid_indep_iff]
    refine ⟨fun _ ↦ ⟨hIE', ⟨fun x ↦ if (x : ℕ) = 0 then 0 else 1, fun a b hab ↦ ?_,
      fun x ↦ hIE' x.2⟩⟩, fun h ↦ h.1⟩
    dsimp at hab
    rcases (by simpa [E] using hIE' a.2 : (a : ℕ) = 0 ∨ (a : ℕ) = 1) with ha0 | ha1 <;>
      rcases (by simpa [E] using hIE' b.2 : (b : ℕ) = 0 ∨ (b : ℕ) = 1) with hb0 | hb1
    · exact Subtype.ext (ha0.trans hb0.symm)
    · simp [ha0, hb1] at hab
    · simp [ha1, hb0] at hab
    · exact Subtype.ext (ha1.trans hb1.symm)
  have hMloops : M.loops = E := by rw [Matroid.loops, Matroid.loopyOn_closure_eq]
  have hE_cf : M.IsCyclicFlat E := hMloops ▸ M.isCyclicFlat_loops
  have hncard : (({i : Fin 3 | A i = E}.ncard : ℤ)) = 3 := by
    rw [show {i : Fin 3 | A i = E} = univ by ext i; simp [A],
      ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hMfin : M.Finite := ⟨by simp [M, E]⟩
  have halpha : masonAlpha M E = 2 := by rw [← hMloops, masonAlpha_loops, hMloops]; simp [E]
  exact ⟨M, hMfin, ⟨⟨0, by simp [M, E]⟩⟩, A, E, fun _ ↦ ⟨0, by simp [A, E]⟩,
    ⟨hA_pres, fun _ ↦ by simpa [Matroid.dual_dual, A] using hE_cf⟩, hE_cf, hncard, halpha, by omega⟩

/-- **Mason's $\alpha$-criterion**: a finite matroid `M` is co-transversal if and only if
`0 ≤ masonAlpha M X` for every subset `X ⊆ M.E`. -/
theorem isCotransversalMatroid_iff_forall_masonAlpha_nonneg {α : Type*} {M : Matroid α}
    [M.Finite] :
    IsCotransversalMatroid M ↔ ∀ X ⊆ M.E, 0 ≤ masonAlpha M X := by
  classical
  constructor
  · intro hM X hXE
    obtain ⟨A₀, hA₀⟩ := hM.exists_fin_rank_presentation
    let A : Fin M✶.rank → Set α := fun i ↦ (M✶)✶.closure (A₀ i)
    have hr : Fintype.card (Fin M✶.rank) = M✶.rank := Fintype.card_fin M✶.rank
    have hmax : IsMaximalPresentation M✶ A := isMaximalPresentation_dual_closure hA₀ hr
    let hS := finite_setOf_isCyclicFlat_ssubset M X
    let fib : Set α → Finset (Fin M✶.rank) := fun Z ↦ {i | A i = Z}.toFinset
    have hdisj : (hS.toFinset : Set (Set α)).PairwiseDisjoint fib := fun Z₁ _ Z₂ _ hne ↦ by
      change Disjoint (fib Z₁) (fib Z₂); rw [Finset.disjoint_left]
      exact fun i hi₁ hi₂ ↦
        hne ((by simpa [fib] using hi₁ : A i = Z₁).symm.trans (by simpa [fib] using hi₂))
    have hsub_pres : hS.toFinset.biUnion fib ⊆ (presentedSubsets A X).toFinset := fun i hi ↦ by
      obtain ⟨Z, hZmem, hiZ⟩ := Finset.mem_biUnion.mp hi
      simpa [show A i = Z by simpa [fib] using hiZ] using (hS.mem_toFinset.mp hZmem).2.subset
    have hsum_le_pres : ∑ Z ∈ hS.toFinset, {i : Fin M✶.rank | A i = Z}.ncard ≤
        (presentedSubsets A X).ncard := by
      have hcard_le := Finset.card_le_card hsub_pres
      rw [Finset.card_biUnion hdisj, ← ncard_eq_toFinset_card' (presentedSubsets A X)] at hcard_le
      exact (Finset.sum_congr rfl fun Z _ ↦
        ncard_eq_toFinset_card' {i : Fin M✶.rank | A i = Z}).trans_le hcard_le
    have hpres_le := cotransversal_rk_add_presentedSubsets_le hmax.1 hr Subset.rfl hXE
    have hsum_alpha : ∑ Z ∈ hS.toFinset, masonAlpha M Z =
        ∑ Z ∈ hS.toFinset, (({i : Fin M✶.rank | A i = Z}.ncard : ℤ)) :=
      Finset.sum_congr rfl fun Z hZ ↦
        (ncard_eq_masonAlpha_of_isMaximalPresentation hmax hr (hS.mem_toFinset.mp hZ).1).symm
    have halpha_eq := masonAlpha_eq_sum_toFinset hXE hS
    have hsum_int : ∑ Z ∈ hS.toFinset, masonAlpha M Z ≤ ((presentedSubsets A X).ncard : ℤ) := by
      rw [hsum_alpha]; exact_mod_cast hsum_le_pres
    omega
  · intro hα
    let hCF := finite_setOf_isCyclicFlat M
    let CF : Finset (Set α) := hCF.toFinset
    let ι : Type _ := Σ Z : CF, Fin (masonAlpha M Z.1).toNat
    let A : ι → Set α := fun p ↦ p.1.1
    have hA_sub : ∀ p : ι, A p ⊆ M.E := fun p ↦ (hCF.mem_toFinset.mp p.1.2).subset_ground
    let N : Matroid α := Matroid.transversalMatroid M.E A
    have : N.Finite := ⟨M.ground_finite⟩
    have hAN : IsPresentation N A := ⟨hA_sub, rfl⟩
    have hpres_eq (Y : Set α) (hYE : Y ⊆ M.E) :
        ((presentedSubsets A Y).ncard : ℤ) =
          ∑ Z ∈ (finite_setOf_isCyclicFlat_subset M Y).toFinset, masonAlpha M Z := by
      let hSub := finite_setOf_isCyclicFlat_subset M Y
      let S_cf : Finset CF := (Finset.univ : Finset CF).filter fun Z : CF ↦ Z.1 ⊆ Y
      let P_fin : Finset ι := S_cf.sigma fun _ ↦ Finset.univ
      have hP_coe : (P_fin : Set ι) = presentedSubsets A Y := by
        ext ⟨Z, k⟩; rw [Finset.mem_coe, mem_presentedSubsets_iff]
        dsimp only [P_fin, S_cf, A]; rw [Finset.mem_sigma, Finset.mem_filter]; simp
      rw [show (presentedSubsets A Y).ncard = P_fin.card by rw [← hP_coe, ncard_coe_finset],
        Finset.card_sigma]
      simp only [Finset.card_univ, Fintype.card_fin]; push_cast
      refine Finset.sum_bij (s := S_cf) (fun (Z : CF) _ ↦ Z.1)
        (fun Z hZ ↦ hSub.mem_toFinset.mpr ⟨hCF.mem_toFinset.mp Z.2, (Finset.mem_filter.mp hZ).2⟩)
        (fun _ _ _ _ hab ↦ Subtype.ext hab)
        (fun W hW ↦ let ⟨hWcf, hWY⟩ := hSub.mem_toFinset.mp hW
          ⟨⟨W, hCF.mem_toFinset.mpr hWcf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWY⟩, rfl⟩)
        (fun Z _ ↦ Int.toNat_of_nonneg (hα Z.1 (hCF.mem_toFinset.mp Z.2).subset_ground))
    have hpres_cf (Z : Set α) (hZ : M.IsCyclicFlat Z) :
        M.rk Z + (presentedSubsets A Z).ncard = Z.ncard := by
      have := hpres_eq Z hZ.subset_ground
      have := sum_masonAlpha_isCyclicFlat_subset_eq_of_isCyclicFlat hZ
        (finite_setOf_isCyclicFlat_subset M Z)
      omega
    have hpres_le (Y : Set α) (hYE : Y ⊆ M.E) :
        M.rk Y + (presentedSubsets A Y).ncard ≤ Y.ncard := by
      by_cases hYcf : M.IsCyclicFlat Y
      · exact (hpres_cf Y hYcf).le
      · have := hpres_eq Y hYE; have := hα Y hYE
        have := sum_masonAlpha_isCyclicFlat_subset_eq_of_not_isCyclicFlat hYE hYcf
          (finite_setOf_isCyclicFlat_subset M Y)
        omega
    have hHall : HasTransversal A := by
      rw [hasTransversal_iff_forall_ncard_biUnion_ge (fun p ↦ M.set_finite _ (hA_sub p))]
      intro J
      let U : Set α := ⋃ j ∈ J, A j
      have hJ_le : J.ncard ≤ (presentedSubsets A U).ncard :=
        ncard_le_ncard (fun _ hj ↦ subset_biUnion_of_mem hj) (toFinite _)
      have hU_le := hpres_le U (iUnion₂_subset fun j _ ↦ hA_sub j)
      change J.ncard ≤ U.ncard; omega
    have hrN : Fintype.card ι = N.rank := (hAN.hasTransversal_iff_rank_eq_card.mp hHall).symm
    have hAN_dual : IsPresentation (N✶)✶ A := by rwa [Matroid.dual_dual]
    have hrN_dual : Fintype.card ι = (N✶)✶.rank := by rwa [Matroid.dual_dual]
    have hNdual_eq : N✶ = M := eq_of_rk_eq (by simp [N]) fun X hXE ↦ by
      have hXE' : X ⊆ M.E := by simpa [N] using hXE
      apply le_antisymm
      · let F : Set α := M.closure X
        let Z : Set α := M.cyclicCore F
        have hF_flat : M.IsFlat F := M.isFlat_closure X
        have hZ_cf : M.IsCyclicFlat Z := ⟨hF_flat.cyclicCore, M.isCyclic_cyclicCore F⟩
        let W : Set α := X ∪ Z
        have hXW : X ⊆ W := subset_union_left
        have hZW : Z ⊆ W := subset_union_right
        have hWF : W ⊆ F := union_subset (M.subset_closure X hXE') (M.cyclicCore_subset F)
        have hWE : W ⊆ M.E := hWF.trans hF_flat.subset_ground
        have hWfin : W.Finite := M.set_finite W hWE
        have hrkWX : M.rk W = M.rk X :=
          le_antisymm ((M.rk_mono hWF).trans_eq (Matroid.rk_closure_eq M X)) (M.rk_mono hXW)
        have hpres_WZ : presentedSubsets A W = presentedSubsets A Z := by
          refine Subset.antisymm (fun p hp ↦ ?_) (presentedSubsets_mono A hZW)
          have hp_cf : M.IsCyclicFlat (A p) := hCF.mem_toFinset.mp p.1.2
          rw [mem_presentedSubsets_iff, ← hp_cf.isCyclic.cyclicCore_eq]
          exact M.cyclicCore_mono (hp.trans hWF)
        have hrk_add (K : Finset α) : (K : Set α) ⊆ W \ Z → M.rk (Z ∪ K) = M.rk Z + K.card := by
          induction K using Finset.induction_on with
          | empty => simp
          | @insert y K hyK ih =>
            intro hins_sub
            have hyWZ : y ∈ W \ Z := hins_sub (Finset.mem_coe.mpr (Finset.mem_insert_self y K))
            have hK_sub : (K : Set α) ⊆ W \ Z :=
              (Finset.coe_subset.mpr (Finset.subset_insert y K)).trans hins_sub
            have hy_not_cl : y ∉ M.closure (Z ∪ (K : Set α)) := fun hy_cl ↦ by
              obtain ⟨C, hCsub, hC, hyC⟩ :=
                Matroid.exists_isCircuit_of_mem_closure hy_cl (fun h ↦ h.elim hyWZ.2 hyK)
              have hCF_sub : C ⊆ F := hCsub.trans (insert_subset (hWF hyWZ.1)
                (union_subset (M.cyclicCore_subset F) ((hK_sub.trans sdiff_subset).trans hWF)))
              exact hyWZ.2 (Matroid.mem_cyclicCore_iff.mpr ⟨C, hC, hCF_sub, hyC⟩)
            have heRk := M.eRk_insert_eq_add_one (X := Z ∪ (K : Set α)) ⟨hWE hyWZ.1, hy_not_cl⟩
            rw [← Matroid.cast_rk_eq (M.isRkFinite_set _),
              ← Matroid.cast_rk_eq (M.isRkFinite_set _), ← Nat.cast_one, ← Nat.cast_add,
              Nat.cast_inj] at heRk
            rw [Finset.coe_insert, union_insert, heRk, ih hK_sub, Finset.card_insert_of_notMem hyK]
            omega
        have hrkW_eq : M.rk W = M.rk Z + (W \ Z).ncard := by
          have hWZfin : (W \ Z).Finite := hWfin.sdiff
          let Kf : Finset α := hWZfin.toFinset
          have hKf_coe : (Kf : Set α) = W \ Z := hWZfin.coe_toFinset
          have h := hrk_add Kf (by rw [hKf_coe])
          rwa [hKf_coe, union_sdiff_cancel hZW, ← ncard_eq_toFinset_card (W \ Z) hWZfin] at h
        have hW_ncard : Z.ncard + (W \ Z).ncard = W.ncard := by
          rw [← ncard_union_eq disjoint_sdiff_right (hWfin.subset hZW) hWfin.sdiff,
            union_sdiff_cancel hZW]
        have := hpres_cf Z hZ_cf
        have hN_bound := cotransversal_rk_add_presentedSubsets_le hAN_dual hrN_dual hXW
          (show W ⊆ N✶.E by simpa [N] using hWE)
        rw [hpres_WZ] at hN_bound; omega
      · obtain ⟨Y, hXY, hYE, hYeq⟩ :=
          exists_cotransversal_rk_add_presentedSubsets_eq_offset hAN_dual hXE
        rw [Matroid.dual_dual] at hYeq
        have := hpres_le Y (by simpa [N] using hYE); have := M.rk_mono hXY; omega
    have hMdual_N : M✶ = N := by rw [← hNdual_eq, Matroid.dual_dual]
    rw [isCotransversalMatroid_def, hMdual_N]
    exact isTransversalMatroid_of_isPresentation hAN

end Papers.arxiv_2511_13089
