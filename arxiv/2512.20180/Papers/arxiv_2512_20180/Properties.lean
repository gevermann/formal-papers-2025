module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Anael Vaknin, "Approximation
   and parameterized algorithms for covering disjointness-compliable set families",
   arXiv:2512.20180, https://arxiv.org/abs/2512.20180. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20180.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Quotient

/-!
# Structural Properties of Disjointness-Compliable Set Families

Formalization of Lemma `l:disj` (`main.tex:292-298`), residual family preservation
(`main.tex:150`), Section 2 (Lemmas `l:forest`, `l:A'`, `l:2`, `main.tex:412-495`), and Section 4
closure properties (Lemma `l:union` and Remark, `main.tex:676-686`) of `arXiv:2512.20180`.

## Main results

* `disj_inter_or_diff`, `core_subset_or_disjoint`, `cores_pairwise_disjoint`,
  `core_eq_singleton`: Lemma `l:disj` (`main.tex:292-298`).
* `residualFamily_isDisjointnessCompliable`, `residualFamily_isProper`,
  `numCores_eq_ncard_comp_mem`, `numCores_empty_eq_card_terminals`,
  `numCores_anti`, `numCores_eq_zero_iff_coversFamily`: closure and core-counting of residual
  families.
* `minimal_cover_isAcyclic`: Lemma `l:forest` (`main.tex:417-425`).
* `sdiff_mem_of_disjoint_terminals`, `union_mem_of_proper_disjoint_terminals`:
  Lemma `l:A'` (`main.tex:439-454`).
* `component_isTree`, `component_exists_terminal`, `component_unique_terminal_restricted_cover`,
  `component_leaf_is_terminal`, `component_two_terminals_of_proper`:
  Lemma `l:2` (`main.tex:456-495`).
* `union_isDisjointnessCompliable`, `iUnion_isDisjointnessCompliable`,
  `monotone_isDisjointnessCompliable`, `monotone_inter_isDisjointnessCompliable`:
  Lemma `l:union` and Remark (`main.tex:676-686`).
-/

public section

namespace Papers.arxiv_2512_20180

open SimpleGraph

section DisjointnessLemma

variable {V : Type*}

/-- **Lemma `l:disj` (part 1)** (`main.tex:292-294`): for a disjointness-compliable family `ℱ`
and `A, B ∈ ℱ`, either `A ∩ B ∈ ℱ` or both `A \ B ∈ ℱ` and `B \ A ∈ ℱ`. -/
theorem disj_inter_or_diff [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) {A B : Finset V} (hA : A ∈ ℱ) (hB : B ∈ ℱ) :
    A ∩ B ∈ ℱ ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ) := by
  rw [isDisjointnessCompliable_iff] at hℱ
  by_cases hAB : A ∩ B ∈ ℱ
  · exact Or.inl hAB
  · refine Or.inr ⟨?_, ?_⟩
    · rcases hℱ hA Finset.inter_subset_left with h | h
      · exact (hAB h).elim
      · simpa [Finset.sdiff_inter_self_left] using h
    · rcases hℱ hB Finset.inter_subset_right with h | h
      · exact (hAB h).elim
      · simpa [Finset.sdiff_inter_self_right] using h

/-- **Lemma `l:disj` (part 2)** (`main.tex:295-296`): every `ℱ`-core `C` is either contained in
or disjoint from every set `A` (in particular every `A ∈ ℱ`). -/
theorem core_subset_or_disjoint [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) {C A : Finset V} (hC : IsCore ℱ C) :
    C ⊆ A ∨ Disjoint C A := by
  rw [isDisjointnessCompliable_iff] at hℱ
  rcases hℱ hC.mem Finset.inter_subset_left with h | h
  · left
    have hsub : C ∩ A ⊆ C := Finset.inter_subset_left
    by_cases heq : C ∩ A = C
    · exact heq ▸ Finset.inter_subset_right
    · exact (hC.minimal (C ∩ A) (lt_of_le_of_ne hsub heq) h).elim
  · right
    have hdiff : C \ (C ∩ A) = C \ A := Finset.sdiff_inter_self_left C A
    rw [hdiff] at h
    by_cases heq : C \ A = C
    · rw [Finset.disjoint_left]
      intro x hxC hxA
      have hx' : x ∈ C \ A := heq.symm ▸ hxC
      exact (Finset.mem_sdiff.mp hx').2 hxA
    · exact (hC.minimal (C \ A) (lt_of_le_of_ne Finset.sdiff_subset heq) h).elim

/-- **Lemma `l:disj` (part 3)** (`main.tex:297`): the `ℱ`-cores of a disjointness-compliable
family are pairwise disjoint. -/
theorem cores_pairwise_disjoint [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) : (cores ℱ).Pairwise Disjoint := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [mem_cores_iff] at hC₁ hC₂
  rcases core_subset_or_disjoint hℱ hC₁ (A := C₂) with hsub | hdisj
  · exact (hC₂.minimal C₁ (lt_of_le_of_ne hsub hne) hC₁.mem).elim
  · exact hdisj

/-- Every core of a disjointness-compliable family has cardinality at most `1`. -/
theorem core_card_le_one [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) {C : Finset V} (hC : IsCore ℱ C) :
    C.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  rcases core_subset_or_disjoint hℱ hC (A := {x}) with hsub | hdisj
  · exact hxy (Finset.mem_singleton.mp (hsub hy)).symm
  · exact Finset.disjoint_left.mp hdisj hx (Finset.mem_singleton_self x)

/-- Every member of an arbitrary set family contains an `ℱ`-core. -/
theorem exists_core_subset {ℱ : Set (Finset V)} {A : Finset V} (hA : A ∈ ℱ) :
    ∃ C, IsCore ℱ C ∧ C ⊆ A := by
  classical
  let S : Finset (Finset V) := A.powerset.filter (fun X => X ∈ ℱ)
  have hne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self A, hA⟩⟩
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image S Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hC_mem
  refine ⟨C, isCore_iff.mpr ⟨hC_mem.2, fun C' hC' hC'F => ?_⟩, hC_mem.1⟩
  have hC'_mem : C' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hC'.subset.trans hC_mem.1), hC'F⟩
  have hle : C.card ≤ C'.card := hC_min C' hC'_mem
  have hlt : C'.card < C.card := Finset.card_lt_card hC'
  omega

/-- When `∅ ∉ ℱ`, every core of a disjointness-compliable family is a singleton `{v}` with
`v ∈ terminals ℱ`. -/
theorem core_eq_singleton [Fintype V] [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {C : Finset V} (hC : IsCore ℱ C) :
    ∃ v, C = {v} ∧ v ∈ terminals ℱ := by
  have hne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hempty hC.mem
  obtain ⟨v, hv⟩ := hne
  have hcard : C.card ≤ 1 := core_card_le_one hℱ hC
  have hEq : C = {v} := by
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨fun hx => Finset.card_le_one.mp hcard x hx v hv, fun hx => hx ▸ hv⟩
  refine ⟨v, hEq, ?_⟩
  rw [mem_terminals_iff]
  exact hEq ▸ hC.mem

/-- For a family with `∅ ∉ ℱ`, `{v}` is a core iff `v ∈ terminals ℱ`. -/
theorem isCore_singleton_iff [Fintype V] {ℱ : Set (Finset V)}
    (hempty : (∅ : Finset V) ∉ ℱ) {v : V} :
    IsCore ℱ {v} ↔ v ∈ terminals ℱ := by
  rw [isCore_iff, mem_terminals_iff]
  constructor
  · exact fun h => h.1
  · intro hv
    refine ⟨hv, fun C' hC' hC'F => ?_⟩
    have hlt : C'.card < ({v} : Finset V).card := Finset.card_lt_card hC'
    simp only [Finset.card_singleton, Nat.lt_one_iff, Finset.card_eq_zero] at hlt
    exact hempty (hlt ▸ hC'F)

/-- Every member of a disjointness-compliable family with `∅ ∉ ℱ` contains a terminal. -/
theorem exists_terminal_mem [Fintype V] [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {A : Finset V} (hA : A ∈ ℱ) :
    ∃ t ∈ terminals ℱ, t ∈ A := by
  obtain ⟨C, hC, hCA⟩ := exists_core_subset hA
  obtain ⟨t, rfl, ht⟩ := core_eq_singleton hℱ hempty hC
  exact ⟨t, ht, hCA (Finset.mem_singleton_self t)⟩

/-- Every proper family is uncrossable (`main.tex:158-159`). -/
theorem isProper_isUncrossable [Fintype V] [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsProper ℱ) : IsUncrossable ℱ := by
  rw [isUncrossable_iff]
  intro A B hA hB
  have hsym := isSymmetric_iff.mp hℱ.isSymmetric
  rcases disj_inter_or_diff hℱ.isDisjointnessCompliable hA hB with hInter | hDiff
  · rcases disj_inter_or_diff hℱ.isDisjointnessCompliable (hsym hA) (hsym hB) with
      hComplInter | hComplDiff
    · left
      refine ⟨hInter, ?_⟩
      have hEq : (Aᶜ ∩ Bᶜ)ᶜ = A ∪ B := by ext x; simp
      exact hEq ▸ hsym hComplInter
    · right
      have h1 : Aᶜ \ Bᶜ = B \ A := by ext x; simp; tauto
      have h2 : Bᶜ \ Aᶜ = A \ B := by ext x; simp; tauto
      exact ⟨h2 ▸ hComplDiff.2, h1 ▸ hComplDiff.1⟩
  · exact Or.inr hDiff

end DisjointnessLemma

section WalkAndForest

variable {V : Type*}

/-- If a walk in `edgeGraph J` starts inside `A` and ends outside `A`, then some edge on the
walk covers `A`. -/
theorem exists_edge_covers_of_walk {J : Finset (Sym2 V)} {u v : V}
    (p : (edgeGraph J).Walk u v) {A : Finset V} (hu : u ∈ A) (hv : v ∉ A) :
    ∃ e ∈ p.edges, EdgeCoversSet e A := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ A
    · obtain ⟨e, he, hcov⟩ := ih hy hv
      exact ⟨e, List.mem_cons_of_mem _ he, hcov⟩
    · exact ⟨s(x, y), List.mem_cons_self, edgeCoversSet_mk_iff.mpr (Or.inl ⟨hu, hy⟩)⟩

/-- Every edge of a walk in `edgeGraph J` belongs to `J`. -/
theorem mem_of_mem_walk_edges {J : Finset (Sym2 V)} {u v : V}
    {p : (edgeGraph J).Walk u v} {e : Sym2 V} (he : e ∈ p.edges) : e ∈ J := by
  have he' : e ∈ (edgeGraph J).edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p he
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet, edgeGraph_adj_iff] at he'
    exact he'.1

/-- If `u` and `v` are reachable in `edgeGraph J` with `u ∈ A` and `v ∉ A`, then `J` covers
`A`. -/
theorem edgeSetCoversSet_of_reachable {J : Finset (Sym2 V)} {u v : V}
    (h : (edgeGraph J).Reachable u v) {A : Finset V} (hu : u ∈ A) (hv : v ∉ A) :
    EdgeSetCoversSet J A := by
  obtain ⟨p⟩ := h
  obtain ⟨e, he, hcov⟩ := exists_edge_covers_of_walk p hu hv
  exact edgeSetCoversSet_iff.mpr ⟨e, mem_of_mem_walk_edges he, hcov⟩

/-- If `J` does not cover `A`, then `A` is invariant under reachability in `edgeGraph J`. -/
theorem mem_iff_of_reachable_of_not_covers {J : Finset (Sym2 V)} {A : Finset V}
    (hnot : ¬ EdgeSetCoversSet J A) {u v : V} (h : (edgeGraph J).Reachable u v) :
    u ∈ A ↔ v ∈ A := by
  constructor
  · intro hu
    by_contra hv
    exact hnot (edgeSetCoversSet_of_reachable h hu hv)
  · intro hv
    by_contra hu
    exact hnot (edgeSetCoversSet_of_reachable h.symm hv hu)

/-- **Lemma `l:forest`** (`main.tex:417-425`): any inclusion-minimal cover `J` of an arbitrary
set family `ℱ` is a forest (`(edgeGraph J).IsAcyclic`). -/
theorem minimal_cover_isAcyclic {G : SimpleGraph V} {ℱ : Set (Finset V)} {J : Finset (Sym2 V)}
    (hJ : IsMinimalCover G ℱ J) : (edgeGraph J).IsAcyclic := by
  classical
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hvw q =>
    have heJ : s(v, w) ∈ J := (edgeGraph_adj_iff.mp hvw).1
    have hnotmem : s(v, w) ∉ q.edges := by
      have hnodup := hc.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    have hnotcov : ¬ CoversFamily ℱ (J.erase s(v, w)) :=
      (isMinimalCover_iff_erase.mp hJ).2 s(v, w) heJ
    apply hnotcov
    rw [coversFamily_iff]
    intro A hA
    obtain ⟨e, he, hcov⟩ :=
      edgeSetCoversSet_iff.mp (coversFamily_iff.mp hJ.isFeasibleCover.coversFamily A hA)
    rw [edgeSetCoversSet_iff]
    by_cases hEq : e = s(v, w)
    · subst hEq
      have hvw_cov : (v ∈ A ∧ w ∉ A) ∨ (w ∈ A ∧ v ∉ A) := edgeCoversSet_mk_iff.mp hcov
      rcases hvw_cov with ⟨hvA, hwA⟩ | ⟨hwA, hvA⟩
      · obtain ⟨e', he'q, hcov'⟩ := exists_edge_covers_of_walk q.reverse hvA hwA
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he'q
        have he'J : e' ∈ J := mem_of_mem_walk_edges he'q
        have hne' : e' ≠ s(v, w) := fun h => hnotmem (h ▸ he'q)
        exact ⟨e', Finset.mem_erase.mpr ⟨hne', he'J⟩, hcov'⟩
      · obtain ⟨e', he'q, hcov'⟩ := exists_edge_covers_of_walk q hwA hvA
        have he'J : e' ∈ J := mem_of_mem_walk_edges he'q
        have hne' : e' ≠ s(v, w) := fun h => hnotmem (h ▸ he'q)
        exact ⟨e', Finset.mem_erase.mpr ⟨hne', he'J⟩, hcov'⟩
    · exact ⟨e, Finset.mem_erase.mpr ⟨hEq, he⟩, hcov⟩

end WalkAndForest

section ResidualProperties

variable {V : Type*} [Fintype V]

theorem uncontract_empty (J : Finset (Sym2 V)) : uncontract J ∅ = ∅ := by
  ext v
  simp [mem_uncontract_iff]

theorem uncontract_subset_iff {J : Finset (Sym2 V)}
    {B₁ B₂ : Finset (edgeGraph J).ConnectedComponent} :
    uncontract J B₁ ⊆ uncontract J B₂ ↔ B₁ ⊆ B₂ := by
  constructor
  · intro h c hc
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact mem_uncontract_iff.mp (h (mem_uncontract_iff.mpr hc))
  · intro h v hv
    exact mem_uncontract_iff.mpr (h (mem_uncontract_iff.mp hv))

theorem uncontract_sdiff {J : Finset (Sym2 V)} [DecidableEq V]
    [DecidableEq (edgeGraph J).ConnectedComponent]
    (B₁ B₂ : Finset (edgeGraph J).ConnectedComponent) :
    uncontract J (B₁ \ B₂) = uncontract J B₁ \ uncontract J B₂ := by
  ext v
  simp [mem_uncontract_iff]

theorem uncontract_compl {J : Finset (Sym2 V)} [DecidableEq V]
    [Fintype (edgeGraph J).ConnectedComponent]
    [DecidableEq (edgeGraph J).ConnectedComponent]
    (B : Finset (edgeGraph J).ConnectedComponent) :
    uncontract J Bᶜ = (uncontract J B)ᶜ := by
  ext v
  simp [mem_uncontract_iff]

theorem not_edgeSetCoversSet_uncontract (J : Finset (Sym2 V))
    (B : Finset (edgeGraph J).ConnectedComponent) :
    ¬ EdgeSetCoversSet J (uncontract J B) := by
  intro h
  obtain ⟨e, heJ, hcov⟩ := edgeSetCoversSet_iff.mp h
  obtain ⟨u, v, rfl, hu, hv⟩ := edgeCoversSet_iff.mp hcov
  have hne : u ≠ v := by
    rintro rfl
    exact hv hu
  have hadj : (edgeGraph J).Adj u v := edgeGraph_adj_iff.mpr ⟨heJ, hne⟩
  have hcomp : (edgeGraph J).connectedComponentMk u = (edgeGraph J).connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  rw [mem_uncontract_iff] at hu hv
  exact hv (hcomp ▸ hu)

theorem exists_uncontract_eq_of_not_covers {J : Finset (Sym2 V)} {A : Finset V}
    (hnot : ¬ EdgeSetCoversSet J A) :
    ∃ B : Finset (edgeGraph J).ConnectedComponent, uncontract J B = A := by
  classical
  refine ⟨A.image (edgeGraph J).connectedComponentMk, ?_⟩
  ext v
  rw [mem_uncontract_iff, Finset.mem_image]
  constructor
  · rintro ⟨u, huA, hEq⟩
    have hreach : (edgeGraph J).Reachable u v :=
      SimpleGraph.ConnectedComponent.exact hEq
    exact (mem_iff_of_reachable_of_not_covers hnot hreach).mp huA
  · intro hvA
    exact ⟨v, hvA, rfl⟩

/-- **Residual closure** (`main.tex:150`): if `ℱ` is disjointness-compliable, then so is every
residual family `ℱ^J`. -/
theorem residualFamily_isDisjointnessCompliable [DecidableEq V]
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (J : Finset (Sym2 V))
    [DecidableEq (edgeGraph J).ConnectedComponent] :
    IsDisjointnessCompliable (residualFamily ℱ J) := by
  rw [isDisjointnessCompliable_iff] at hℱ ⊢
  intro B B' hB hsub
  rw [mem_residualFamily_iff] at hB ⊢
  rw [mem_residualFamily_iff, uncontract_sdiff]
  exact hℱ hB (uncontract_subset_iff.mpr hsub)

/-- If `ℱ` is proper, then every residual family `ℱ^J` is proper. -/
theorem residualFamily_isProper [DecidableEq V] {ℱ : Set (Finset V)} (hℱ : IsProper ℱ)
    (J : Finset (Sym2 V)) [Fintype (edgeGraph J).ConnectedComponent]
    [DecidableEq (edgeGraph J).ConnectedComponent] :
    IsProper (residualFamily ℱ J) := by
  rw [isProper_iff]
  refine ⟨residualFamily_isDisjointnessCompliable hℱ.isDisjointnessCompliable J, ?_⟩
  rw [isSymmetric_iff]
  intro B hB
  rw [mem_residualFamily_iff] at hB ⊢
  rw [uncontract_compl]
  exact isSymmetric_iff.mp hℱ.isSymmetric hB

theorem residualFamily_notMem_empty {ℱ : Set (Finset V)} (hempty : (∅ : Finset V) ∉ ℱ)
    (J : Finset (Sym2 V)) :
    (∅ : Finset (edgeGraph J).ConnectedComponent) ∉ residualFamily ℱ J := by
  rw [mem_residualFamily_iff, uncontract_empty]
  exact hempty

/-- The cores of a disjointness-compliable residual family `ℱ^J` are in bijection with the
connected components `c` of `(V, J)` whose vertex set `compVerts J c` belongs to `ℱ`. -/
theorem numCores_eq_ncard_comp_mem [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ) (J : Finset (Sym2 V)) :
    numCores ℱ J = {c : (edgeGraph J).ConnectedComponent | compVerts J c ∈ ℱ}.ncard := by
  classical
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  have hres : IsDisjointnessCompliable (residualFamily ℱ J) :=
    residualFamily_isDisjointnessCompliable hℱ J
  have hres_empty : (∅ : Finset (edgeGraph J).ConnectedComponent) ∉ residualFamily ℱ J :=
    residualFamily_notMem_empty hempty J
  have hEq : cores (residualFamily ℱ J) =
      (fun c => ({c} : Finset (edgeGraph J).ConnectedComponent)) ''
        {c : (edgeGraph J).ConnectedComponent | compVerts J c ∈ ℱ} := by
    ext C
    rw [mem_cores_iff]
    constructor
    · intro hC
      obtain ⟨c, rfl, hc⟩ := core_eq_singleton hres hres_empty hC
      have hc' : compVerts J c ∈ ℱ := by
        rw [compVerts_eq_uncontract, ← mem_residualFamily_iff]
        exact mem_terminals_iff.mp hc
      exact ⟨c, hc', rfl⟩
    · rintro ⟨c, hc, rfl⟩
      have hc' : ({c} : Finset (edgeGraph J).ConnectedComponent) ∈ residualFamily ℱ J := by
        rw [mem_residualFamily_iff, ← compVerts_eq_uncontract]
        exact hc
      exact (isCore_singleton_iff hres_empty).mpr (mem_terminals_iff.mpr hc')
  rw [numCores_eq_ncard, hEq, Set.ncard_image_of_injective _ Finset.singleton_injective]

/-- For `J = ∅`, the connected components are singletons, so `ν(∅) = |T|`. -/
theorem numCores_empty_eq_card_terminals [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ) :
    numCores ℱ ∅ = (terminals ℱ).card := by
  classical
  rw [numCores_eq_ncard_comp_mem hℱ hempty ∅]
  have hbot : edgeGraph (∅ : Finset (Sym2 V)) = ⊥ := by
    ext u v
    simp [edgeGraph_adj_iff]
  have hinj : Function.Injective (edgeGraph (∅ : Finset (Sym2 V))).connectedComponentMk := by
    intro u v huv
    have hr := SimpleGraph.ConnectedComponent.exact huv
    rw [hbot, SimpleGraph.reachable_bot] at hr
    exact hr
  have hcomp_eq : ∀ v : V,
      compVerts (∅ : Finset (Sym2 V)) ((edgeGraph ∅).connectedComponentMk v) = {v} := by
    intro v
    ext u
    rw [mem_compVerts_iff, Finset.mem_singleton]
    exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
  have hSet : {c : (edgeGraph (∅ : Finset (Sym2 V))).ConnectedComponent |
        compVerts (∅ : Finset (Sym2 V)) c ∈ ℱ} =
      (edgeGraph (∅ : Finset (Sym2 V))).connectedComponentMk '' (terminals ℱ : Set V) := by
    ext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_terminals_iff]
      rw [hcomp_eq]
      constructor
      · intro hv
        exact ⟨v, hv, rfl⟩
      · rintro ⟨u, hu, hEq⟩
        exact hinj hEq ▸ hu
  rw [hSet, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- Every connected component of `(V, J₁)` maps into a unique connected component of `(V, J₂)`
when `J₁ ⊆ J₂`, and `ν(J₂) ≤ ν(J₁)` whenever `ℱ` is disjointness-compliable with `∅ ∉ ℱ`. -/
theorem numCores_anti [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {J₁ J₂ : Finset (Sym2 V)} (hsub : J₁ ⊆ J₂) :
    numCores ℱ J₂ ≤ numCores ℱ J₁ := by
  classical
  rw [numCores_eq_ncard_comp_mem hℱ hempty J₁, numCores_eq_ncard_comp_mem hℱ hempty J₂]
  let S₁ : Set (edgeGraph J₁).ConnectedComponent := {c | compVerts J₁ c ∈ ℱ}
  let S₂ : Set (edgeGraph J₂).ConnectedComponent := {c | compVerts J₂ c ∈ ℱ}
  let _ : Fintype (edgeGraph J₁).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J₁))
  let _ : Fintype (edgeGraph J₂).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J₂))
  have hpick : ∀ c₂ ∈ S₂, ∃ c₁ ∈ S₁, compVerts J₁ c₁ ⊆ compVerts J₂ c₂ := by
    intro c₂ hc₂
    have hnotcov : ¬ EdgeSetCoversSet J₁ (compVerts J₂ c₂) := fun hcov => by
      rw [compVerts_eq_uncontract] at hcov
      exact not_edgeSetCoversSet_uncontract J₂ {c₂} (edgeSetCoversSet_mono hsub hcov)
    obtain ⟨B, hB⟩ := exists_uncontract_eq_of_not_covers hnotcov
    have hBmem : B ∈ residualFamily ℱ J₁ := by
      rw [mem_residualFamily_iff, hB]
      exact hc₂
    obtain ⟨C, hCcore, hCB⟩ := exists_core_subset hBmem
    obtain ⟨c₁, rfl, hc₁⟩ := core_eq_singleton
      (residualFamily_isDisjointnessCompliable hℱ J₁)
      (residualFamily_notMem_empty hempty J₁) hCcore
    refine ⟨c₁, ?_, ?_⟩
    · change compVerts J₁ c₁ ∈ ℱ
      rw [compVerts_eq_uncontract, ← mem_residualFamily_iff]
      exact mem_terminals_iff.mp hc₁
    · rw [compVerts_eq_uncontract, ← hB]
      exact uncontract_subset_iff.mpr hCB
  let f : S₂ → S₁ := fun x =>
    ⟨(hpick x.1 x.2).choose, (hpick x.1 x.2).choose_spec.1⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hEq : (hpick x.1 x.2).choose = (hpick y.1 y.2).choose := congrArg Subtype.val hxy
    obtain ⟨v, hv⟩ := (hpick x.1 x.2).choose.exists_rep
    have hv₁ : v ∈ compVerts J₁ (hpick x.1 x.2).choose := mem_compVerts_iff.mpr hv
    have hvx : v ∈ compVerts J₂ x.1 := (hpick x.1 x.2).choose_spec.2 hv₁
    have hvy : v ∈ compVerts J₂ y.1 := (hpick y.1 y.2).choose_spec.2 (hEq ▸ hv₁)
    rw [mem_compVerts_iff] at hvx hvy
    exact Subtype.ext (hvx.symm.trans hvy)
  have hcard_le : Fintype.card S₂ ≤ Fintype.card S₁ := Fintype.card_le_of_injective f hfinj
  simpa [Set.ncard_eq_toFinset_card', S₁, S₂] using hcard_le

theorem numCores_le_numCores_empty [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ) (J : Finset (Sym2 V)) :
    numCores ℱ J ≤ numCores ℱ ∅ :=
  numCores_anti hℱ hempty (Finset.empty_subset J)

/-- `ν(J) = 0` iff `J` covers `ℱ` (for disjointness-compliable `ℱ` with `∅ ∉ ℱ`). -/
theorem numCores_eq_zero_iff_coversFamily [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ) (J : Finset (Sym2 V)) :
    numCores ℱ J = 0 ↔ CoversFamily ℱ J := by
  classical
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  rw [numCores_eq_ncard_comp_mem hℱ hempty J]
  have hfin : {c : (edgeGraph J).ConnectedComponent | compVerts J c ∈ ℱ}.Finite :=
    Set.toFinite _
  rw [Set.ncard_eq_zero hfin, coversFamily_iff]
  constructor
  · intro hEmpty A hA
    by_contra hnot
    obtain ⟨B, hB⟩ := exists_uncontract_eq_of_not_covers hnot
    have hBmem : B ∈ residualFamily ℱ J := by
      rw [mem_residualFamily_iff, hB]
      exact hA
    obtain ⟨C, hCcore, _⟩ := exists_core_subset hBmem
    obtain ⟨c, rfl, hc⟩ := core_eq_singleton
      (residualFamily_isDisjointnessCompliable hℱ J)
      (residualFamily_notMem_empty hempty J) hCcore
    have hmem : c ∈ {c : (edgeGraph J).ConnectedComponent | compVerts J c ∈ ℱ} := by
      change compVerts J c ∈ ℱ
      rw [compVerts_eq_uncontract, ← mem_residualFamily_iff]
      exact mem_terminals_iff.mp hc
    rw [hEmpty] at hmem
    exact hmem
  · intro hcov
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hc
    have hcov_c := hcov (compVerts J c) hc
    rw [compVerts_eq_uncontract] at hcov_c
    exact not_edgeSetCoversSet_uncontract J {c} hcov_c

end ResidualProperties

section Section2Lemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma `l:A'` (part i)** (`main.tex:439-443`): for disjointness-compliable `ℱ` (`∅ ∉ ℱ`),
`A ∈ ℱ`, and `B ⊆ V \ T`, we have `A \ B ∈ ℱ`. -/
theorem sdiff_mem_of_disjoint_terminals {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {A B : Finset V} (hA : A ∈ ℱ) (hB : Disjoint B (terminals ℱ)) :
    A \ B ∈ ℱ := by
  rcases (isDisjointnessCompliable_iff.mp hℱ) hA Finset.inter_subset_left (A' := A ∩ B) with
    hInter | hDiff
  · obtain ⟨t, htT, htAB⟩ := exists_terminal_mem hℱ hempty hInter
    exact (Finset.disjoint_left.mp hB (Finset.mem_inter.mp htAB).2 htT).elim
  · simpa [Finset.sdiff_inter_self_left] using hDiff

/-- **Lemma `l:A'` (part ii)** (`main.tex:444-445`): if `ℱ` is proper (`∅ ∉ ℱ`), `A ∈ ℱ`, and
`B ⊆ V \ T`, then `A ∪ B ∈ ℱ`. -/
theorem union_mem_of_proper_disjoint_terminals {ℱ : Set (Finset V)}
    (hℱ : IsProper ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {A B : Finset V} (hA : A ∈ ℱ) (hB : Disjoint B (terminals ℱ)) :
    A ∪ B ∈ ℱ := by
  have hsym := isSymmetric_iff.mp hℱ.isSymmetric
  have h1 : Aᶜ \ B ∈ ℱ :=
    sdiff_mem_of_disjoint_terminals hℱ.isDisjointnessCompliable hempty (hsym hA) hB
  have hEq : (Aᶜ \ B)ᶜ = A ∪ B := by ext x; simp; tauto
  exact hEq ▸ hsym h1

/-- For proper `ℱ` (`∅ ∉ ℱ`) and `S ⊆ T`, `S ∈ ℱ ↔ T \ S ∈ ℱ`. -/
theorem terminals_sdiff_mem_iff_of_proper {ℱ : Set (Finset V)}
    (hℱ : IsProper ℱ) (hempty : (∅ : Finset V) ∉ ℱ) {S : Finset V} (hS : S ⊆ terminals ℱ) :
    S ∈ ℱ ↔ terminals ℱ \ S ∈ ℱ := by
  have hsym := isSymmetric_iff.mp hℱ.isSymmetric
  have hdisj : Disjoint (terminals ℱ)ᶜ (terminals ℱ) := disjoint_compl_left
  constructor
  · intro hSmem
    have h1 : S ∪ (terminals ℱ)ᶜ ∈ ℱ :=
      union_mem_of_proper_disjoint_terminals hℱ hempty hSmem hdisj
    have hEq : (S ∪ (terminals ℱ)ᶜ)ᶜ = terminals ℱ \ S := by
      ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]; tauto
    exact hEq ▸ hsym h1
  · intro hTSmem
    have h1 : (terminals ℱ \ S) ∪ (terminals ℱ)ᶜ ∈ ℱ :=
      union_mem_of_proper_disjoint_terminals hℱ hempty hTSmem hdisj
    have hEq : ((terminals ℱ \ S) ∪ (terminals ℱ)ᶜ)ᶜ = S := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hx; tauto
      · intro hx; have hxT := hS hx; tauto
    exact hEq ▸ hsym h1

/-- For proper `ℱ` (`∅ ∉ ℱ`), the full terminal set `T` does not belong to `ℱ`. -/
theorem terminals_notMem_of_proper {ℱ : Set (Finset V)}
    (hℱ : IsProper ℱ) (hempty : (∅ : Finset V) ∉ ℱ) :
    terminals ℱ ∉ ℱ := by
  intro hT
  have h := (terminals_sdiff_mem_iff_of_proper hℱ hempty Finset.Subset.rfl).mp hT
  rw [Finset.sdiff_self] at h
  exact hempty h

omit [DecidableEq V] in
/-- **Lemma `l:2` (tree property)** (`main.tex:457-458`): every connected component of an
inclusion-minimal cover `J` induces a tree. -/
theorem component_isTree {G : SimpleGraph V} {ℱ : Set (Finset V)} {J : Finset (Sym2 V)}
    (hJ : IsMinimalCover G ℱ J) (c : (edgeGraph J).ConnectedComponent) :
    ((edgeGraph J).induce (compVerts J c : Set V)).IsTree := by
  have hacyc : (edgeGraph J).IsAcyclic := minimal_cover_isAcyclic hJ
  have hconn : ((edgeGraph J).induce (compVerts J c : Set V)).Connected := by
    have hne : Nonempty (compVerts J c : Set V) := by
      obtain ⟨v, hv⟩ := c.exists_rep
      exact ⟨⟨v, mem_compVerts_iff.mpr hv⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
    have hu' : (edgeGraph J).connectedComponentMk u = c := mem_compVerts_iff.mp hu
    have hv' : (edgeGraph J).connectedComponentMk v = c := mem_compVerts_iff.mp hv
    have hreach : (edgeGraph J).Reachable u v :=
      SimpleGraph.ConnectedComponent.exact (hu'.trans hv'.symm)
    obtain ⟨p⟩ := hreach
    have hp : ∀ w ∈ p.support, w ∈ (compVerts J c : Set V) := by
      intro w hw
      have hrw : (edgeGraph J).Reachable u w :=
        SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support hw
      exact mem_compVerts_iff.mpr ((SimpleGraph.ConnectedComponent.eq.mpr hrw).symm.trans hu')
    exact ⟨p.induce (compVerts J c : Set V) hp⟩
  refine ⟨hconn, ?_⟩
  intro ⟨v, hv⟩ p hp
  let emb := SimpleGraph.Embedding.induce (G := edgeGraph J) (compVerts J c : Set V)
  exact hacyc (p.map emb.toHom) (hp.map emb.injective)

/-- **Lemma `l:2` (part i)** (`main.tex:460-461`): every non-trivial connected component of an
inclusion-minimal cover `J` of a disjointness-compliable family `ℱ` contains at least one
terminal. -/
theorem component_exists_terminal {G : SimpleGraph V} {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) {J : Finset (Sym2 V)} (hJ : IsMinimalCover G ℱ J)
    (c : (edgeGraph J).ConnectedComponent) (hnt : 2 ≤ (compVerts J c).card) :
    ∃ t ∈ terminals ℱ, t ∈ compVerts J c := by
  have hempty : (∅ : Finset V) ∉ ℱ := notMem_empty_of_coversFamily hJ.isFeasibleCover.coversFamily
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (compVerts J c).card)
  have hreach : (edgeGraph J).Reachable x y :=
    SimpleGraph.ConnectedComponent.exact
      ((mem_compVerts_iff.mp hx).trans (mem_compVerts_iff.mp hy).symm)
  obtain ⟨u, hadj_xu⟩ : ∃ u, (edgeGraph J).Adj x u :=
    hreach.nonempty_neighborSet_left hxy
  have heJ : s(x, u) ∈ J := (edgeGraph_adj_iff.mp hadj_xu).1
  have hnotcov : ¬ CoversFamily ℱ (J.erase s(x, u)) :=
    (isMinimalCover_iff_erase.mp hJ).2 s(x, u) heJ
  rw [coversFamily_iff] at hnotcov
  push Not at hnotcov
  obtain ⟨A, hAF, hA_notcov⟩ := hnotcov
  have hA_cov : EdgeSetCoversSet J A :=
    coversFamily_iff.mp hJ.isFeasibleCover.coversFamily A hAF
  have he_cov : EdgeCoversSet s(x, u) A := by
    obtain ⟨e, he, hcov⟩ := edgeSetCoversSet_iff.mp hA_cov
    by_cases hEq : e = s(x, u)
    · exact hEq ▸ hcov
    · exact (hA_notcov (edgeSetCoversSet_iff.mpr ⟨e, Finset.mem_erase.mpr ⟨hEq, he⟩, hcov⟩)).elim
  have hcases := edgeCoversSet_mk_iff.mp he_cov
  suffices hmain : ∀ a b : V, s(a, b) = s(x, u) → a ∈ compVerts J c → a ∈ A → b ∉ A →
      ∃ t ∈ terminals ℱ, t ∈ compVerts J c by
    rcases hcases with ⟨hxA, huA⟩ | ⟨huA, hxA⟩
    · exact hmain x u rfl hx hxA huA
    · have hu_comp : u ∈ compVerts J c := by
        rw [mem_compVerts_iff] at hx ⊢
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_xu.reachable).symm.trans hx
      exact hmain u x Sym2.eq_swap hu_comp huA hxA
  intro a b hab ha_comp haA hbA
  let J' := J.erase s(x, u)
  let Ka := compVerts J' ((edgeGraph J').connectedComponentMk a)
  have hKa_sub_A : Ka ⊆ A := by
    intro w hw
    have hr : (edgeGraph J').Reachable a w :=
      SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hw).symm
    exact (mem_iff_of_reachable_of_not_covers hA_notcov hr).mp haA
  have hKa_sub_c : Ka ⊆ compVerts J c := by
    intro w hw
    have hr : (edgeGraph J').Reachable a w :=
      SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hw).symm
    have hle : edgeGraph J' ≤ edgeGraph J := by
      intro p q hpq
      rw [edgeGraph_adj_iff] at hpq ⊢
      exact ⟨Finset.erase_subset _ _ hpq.1, hpq.2⟩
    have hrJ : (edgeGraph J).Reachable a w := hr.mono hle
    rw [mem_compVerts_iff] at ha_comp ⊢
    exact (SimpleGraph.ConnectedComponent.eq.mpr hrJ).symm.trans ha_comp
  have hJ_notcov_diff : ¬ EdgeSetCoversSet J (A \ Ka) := by
    intro h
    obtain ⟨e, heJ', hcov⟩ := edgeSetCoversSet_iff.mp h
    obtain ⟨p, q, rfl, hp, hq⟩ := edgeCoversSet_iff.mp hcov
    rw [Finset.mem_sdiff] at hp hq
    by_cases hEq : s(p, q) = s(x, u)
    · rw [← hab, Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.2 (mem_compVerts_iff.mpr rfl)
      · exact hbA hp.1
    · have he_erase : s(p, q) ∈ J' := Finset.mem_erase.mpr ⟨hEq, heJ'⟩
      have hpq_ne : p ≠ q := by
        rintro rfl
        exact hq hp
      have hadj' : (edgeGraph J').Adj p q := edgeGraph_adj_iff.mpr ⟨he_erase, hpq_ne⟩
      have hqA : q ∈ A :=
        (mem_iff_of_reachable_of_not_covers hA_notcov hadj'.reachable).mp hp.1
      have hqKa : q ∈ Ka := by
        by_contra hqKa'
        exact hq ⟨hqA, hqKa'⟩
      have hpKa : p ∈ Ka := by
        rw [mem_compVerts_iff] at hqKa ⊢
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj'.reachable).trans hqKa
      exact hp.2 hpKa
  have hdiff_notF : A \ Ka ∉ ℱ := fun hmem =>
    hJ_notcov_diff (coversFamily_iff.mp hJ.isFeasibleCover.coversFamily (A \ Ka) hmem)
  have hKa_F : Ka ∈ ℱ := by
    rcases (isDisjointnessCompliable_iff.mp hℱ) hAF hKa_sub_A with h | h
    · exact h
    · exact (hdiff_notF h).elim
  obtain ⟨t, htT, htKa⟩ := exists_terminal_mem hℱ hempty hKa_F
  exact ⟨t, htT, hKa_sub_c htKa⟩

/-- **Lemma `l:2` (part ii)** (`main.tex:462-464`): if a connected component `c` of an
inclusion-minimal cover `J` of a disjointness-compliable family `ℱ` contains exactly one
terminal `t`, then `compEdges J c` is a restricted `ℱ({t})`-cover. -/
theorem component_unique_terminal_restricted_cover {G : SimpleGraph V} {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) {J : Finset (Sym2 V)} (hJ : IsMinimalCover G ℱ J)
    (c : (edgeGraph J).ConnectedComponent) {t : V}
    (ht : compVerts J c ∩ terminals ℱ = {t}) :
    IsRestrictedCover G ℱ {t} (compEdges J c) := by
  have hempty : (∅ : Finset V) ∉ ℱ := notMem_empty_of_coversFamily hJ.isFeasibleCover.coversFamily
  have ht_mem : t ∈ compVerts J c ∧ t ∈ terminals ℱ := by
    have : t ∈ compVerts J c ∩ terminals ℱ := ht ▸ Finset.mem_singleton_self t
    exact Finset.mem_inter.mp this
  rw [isRestrictedCover_iff, isFeasibleCover_iff, coversFamily_iff]
  refine ⟨⟨fun e he => hJ.isFeasibleCover.subset_edgeSet e (mem_compEdges_iff.mp he).1, ?_⟩, ?_⟩
  · intro A hA
    rw [mem_haloFamily_iff] at hA
    by_contra hnotcov
    have htA : t ∈ A := by
      obtain ⟨t', ht'T, ht'A⟩ := exists_terminal_mem hℱ hempty hA.1
      by_cases hEq : t' = t
      · exact hEq ▸ ht'A
      · have hcore : IsCore ℱ {t'} := (isCore_singleton_iff hempty).mpr ht'T
        have hne : ({t'} : Finset V) ≠ {t} := fun h =>
          hEq (Finset.singleton_injective h)
        exact (hA.2 {t'} hcore hne (Finset.singleton_subset_iff.mpr ht'A)).elim
    have hsub : compVerts J c ⊆ A := by
      intro w hw
      have hr : (edgeGraph J).Reachable t w :=
        SimpleGraph.ConnectedComponent.exact
          ((mem_compVerts_iff.mp ht_mem.1).trans (mem_compVerts_iff.mp hw).symm)
      obtain ⟨p⟩ := hr
      by_contra hwA
      obtain ⟨e, he, hcov⟩ := exists_edge_covers_of_walk p htA hwA
      have heJ : e ∈ J := mem_of_mem_walk_edges he
      have he_in : ∀ z ∈ e, z ∈ compVerts J c := by
        intro z hz
        obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.mp hz
        have hsupp : z ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he
        have hrz : (edgeGraph J).Reachable t z :=
          SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support hsupp
        rw [mem_compVerts_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hrz).symm.trans (mem_compVerts_iff.mp ht_mem.1)
      exact hnotcov (edgeSetCoversSet_iff.mpr ⟨e, mem_compEdges_iff.mpr ⟨heJ, he_in⟩, hcov⟩)
    have hdisj : Disjoint (A \ compVerts J c) (terminals ℱ) := by
      rw [Finset.disjoint_left]
      intro w hw hwT
      rw [Finset.mem_sdiff] at hw
      by_cases hwt : w = t
      · exact hw.2 (hwt ▸ ht_mem.1)
      · have hcore : IsCore ℱ {w} := (isCore_singleton_iff hempty).mpr hwT
        have hne : ({w} : Finset V) ≠ {t} := fun h => hwt (Finset.singleton_injective h)
        exact hA.2 {w} hcore hne (Finset.singleton_subset_iff.mpr hw.1)
    have hcompF : compVerts J c ∈ ℱ := by
      have hdiff := sdiff_mem_of_disjoint_terminals hℱ hempty hA.1 hdisj
      have hEq : A \ (A \ compVerts J c) = compVerts J c := by
        ext x
        simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨_, h⟩ => by tauto, fun hx => ⟨hsub hx, fun h => h.2 hx⟩⟩
      exact hEq ▸ hdiff
    have hcov_c := coversFamily_iff.mp hJ.isFeasibleCover.coversFamily (compVerts J c) hcompF
    rw [compVerts_eq_uncontract] at hcov_c
    exact not_edgeSetCoversSet_uncontract J {c} hcov_c
  · intro e he C' hC' hne v hvC' hve
    obtain ⟨u, rfl, huT⟩ := core_eq_singleton hℱ hempty hC'
    have hvu : v = u := Finset.mem_singleton.mp hvC'
    subst hvu
    have hv_comp : v ∈ compVerts J c := (mem_compEdges_iff.mp he).2 v hve
    have hv_inter : v ∈ compVerts J c ∩ terminals ℱ := Finset.mem_inter.mpr ⟨hv_comp, huT⟩
    rw [ht, Finset.mem_singleton] at hv_inter
    exact hne (hv_inter ▸ rfl)

/-- **Lemma `l:2` (part iii, leaves)** (`main.tex:466`): for a proper family `ℱ` and an
inclusion-minimal cover `J`, every vertex of degree `1` in `J` is a terminal. -/
theorem component_leaf_is_terminal {G : SimpleGraph V} {ℱ : Set (Finset V)}
    (hℱ : IsProper ℱ) {J : Finset (Sym2 V)} (hJ : IsMinimalCover G ℱ J)
    {v : V} (hdeg : edgeDeg J v = 1) :
    v ∈ terminals ℱ := by
  rw [edgeDeg_eq_card] at hdeg
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdeg
  have he_filt : e ∈ J.filter (fun f => v ∈ f) := he_eq ▸ Finset.mem_singleton_self e
  obtain ⟨heJ, hve⟩ := Finset.mem_filter.mp he_filt
  have he_loopless : ¬ e.IsDiag :=
    G.not_isDiag_of_mem_edgeSet (hJ.isFeasibleCover.subset_edgeSet e heJ)
  obtain ⟨u, hEq_e⟩ := Sym2.mem_iff_exists.mp hve
  have hvu : v ≠ u := by
    rintro rfl
    exact he_loopless (hEq_e ▸ Sym2.mk_isDiag_iff.mpr rfl)
  have hnotcov : ¬ CoversFamily ℱ (J.erase e) :=
    (isMinimalCover_iff_erase.mp hJ).2 e heJ
  rw [coversFamily_iff] at hnotcov
  push Not at hnotcov
  obtain ⟨A₀, hA₀F, hA₀_notcov⟩ := hnotcov
  have he_cov₀ : EdgeCoversSet e A₀ := by
    obtain ⟨f, hf, hcov⟩ :=
      edgeSetCoversSet_iff.mp (coversFamily_iff.mp hJ.isFeasibleCover.coversFamily A₀ hA₀F)
    by_cases hfe : f = e
    · exact hfe ▸ hcov
    · exact (hA₀_notcov (edgeSetCoversSet_iff.mpr
        ⟨f, Finset.mem_erase.mpr ⟨hfe, hf⟩, hcov⟩)).elim
  have hsym := isSymmetric_iff.mp hℱ.isSymmetric
  have hpick : ∃ A ∈ ℱ, ¬ EdgeSetCoversSet (J.erase e) A ∧ v ∈ A ∧ u ∉ A := by
    rw [hEq_e, edgeCoversSet_mk_iff] at he_cov₀
    rcases he_cov₀ with ⟨hvA, huA⟩ | ⟨huA, hvA⟩
    · exact ⟨A₀, hA₀F, hA₀_notcov, hvA, huA⟩
    · refine ⟨A₀ᶜ, hsym hA₀F, ?_, Finset.mem_compl.mpr hvA, ?_⟩
      · rwa [edgeSetCoversSet_compl_iff]
      · simp [huA]
  obtain ⟨A, hAF, hA_notcov, hvA, huA⟩ := hpick
  have hnotcov_erase : ¬ EdgeSetCoversSet J (A \ {v}) := by
    intro h
    obtain ⟨f, hfJ, hcov⟩ := edgeSetCoversSet_iff.mp h
    obtain ⟨a, b, rfl, ha, hb⟩ := edgeCoversSet_iff.mp hcov
    rw [Finset.mem_sdiff, Finset.mem_singleton] at ha hb
    by_cases hfe : s(a, b) = e
    · rw [hEq_e, Sym2.eq_iff] at hfe
      rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha.2 rfl
      · exact huA ha.1
    · have hvf : v ∉ s(a, b) := by
        intro hmem
        have hf_filt : s(a, b) ∈ J.filter (fun g => v ∈ g) :=
          Finset.mem_filter.mpr ⟨hfJ, hmem⟩
        rw [he_eq, Finset.mem_singleton] at hf_filt
        exact hfe hf_filt
      have hbv : b ≠ v := fun h => hvf (h ▸ Sym2.mem_mk_right a b)
      have hbA : b ∉ A := fun h => hb ⟨h, hbv⟩
      exact hA_notcov (edgeSetCoversSet_iff.mpr ⟨s(a, b), Finset.mem_erase.mpr ⟨hfe, hfJ⟩,
        edgeCoversSet_mk_iff.mpr (Or.inl ⟨ha.1, hbA⟩)⟩)
  have hdiff_notF : A \ {v} ∉ ℱ := fun hmem =>
    hnotcov_erase (coversFamily_iff.mp hJ.isFeasibleCover.coversFamily _ hmem)
  rcases (isDisjointnessCompliable_iff.mp hℱ.isDisjointnessCompliable)
      hAF (Finset.singleton_subset_iff.mpr hvA) with hsing | hdiff
  · exact mem_terminals_iff.mpr hsing
  · exact (hdiff_notF hdiff).elim

/-- In a connected component `c` of `(V, J)` (with `J ⊆ E(G)`), the degree in the induced
subgraph equals `edgeDeg J v`. -/
theorem induced_degree_eq_edgeDeg {G : SimpleGraph V} {J : Finset (Sym2 V)}
    (hJ : ∀ e ∈ J, e ∈ G.edgeSet) (c : (edgeGraph J).ConnectedComponent)
    {v : V} (hv : v ∈ compVerts J c) :
    let H := (edgeGraph J).induce (compVerts J c : Set V)
    let _ : DecidableRel H.Adj := Classical.decRel _
    H.degree ⟨v, hv⟩ = edgeDeg J v := by
  classical
  intro H _
  rw [edgeDeg_eq_card, SimpleGraph.degree]
  refine Finset.card_bij (fun w _ => s(v, w.1)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hadj : (edgeGraph J).Adj v w.1 := hw
    rw [edgeGraph_adj_iff] at hadj
    exact Finset.mem_filter.mpr ⟨hadj.1, Sym2.mem_mk_left v w.1⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h₁, _⟩
    · exact Subtype.ext h
    · rw [SimpleGraph.mem_neighborFinset] at hw₂
      exact (hw₂.ne (Subtype.ext h₁)).elim
  · intro e he
    obtain ⟨heJ, hve⟩ := Finset.mem_filter.mp he
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hJ e heJ)
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hvu : v ≠ u := by
      rintro rfl
      exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
    have hadj : (edgeGraph J).Adj v u := edgeGraph_adj_iff.mpr ⟨heJ, hvu⟩
    have hu : u ∈ compVerts J c := by
      rw [mem_compVerts_iff] at hv ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hv
    refine ⟨⟨u, hu⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj

/-- **Lemma `l:2` (part iii, two terminals)** (`main.tex:466`): if `ℱ` is proper and `c` is a
non-trivial connected component of an inclusion-minimal cover `J`, then `compVerts J c` contains
at least two terminals. -/
theorem component_two_terminals_of_proper {G : SimpleGraph V} {ℱ : Set (Finset V)}
    (hℱ : IsProper ℱ) {J : Finset (Sym2 V)} (hJ : IsMinimalCover G ℱ J)
    (c : (edgeGraph J).ConnectedComponent) (hnt : 2 ≤ (compVerts J c).card) :
    2 ≤ (compVerts J c ∩ terminals ℱ).card := by
  classical
  have htree := component_isTree hJ c
  have hNontriv : Nontrivial (compVerts J c : Set V) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (compVerts J c).card)
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩
  obtain ⟨u, v, huv, hdu, hdv⟩ := htree.exists_ne_and_degree_eq_one
  have hu_deg : edgeDeg J u.1 = 1 := by
    have h := induced_degree_eq_edgeDeg hJ.isFeasibleCover.subset_edgeSet c u.2
    simpa using h.symm.trans hdu
  have hv_deg : edgeDeg J v.1 = 1 := by
    have h := induced_degree_eq_edgeDeg hJ.isFeasibleCover.subset_edgeSet c v.2
    simpa using h.symm.trans hdv
  have huT : u.1 ∈ terminals ℱ := component_leaf_is_terminal hℱ hJ hu_deg
  have hvT : v.1 ∈ terminals ℱ := component_leaf_is_terminal hℱ hJ hv_deg
  have hsub : ({u.1, v.1} : Finset V) ⊆ compVerts J c ∩ terminals ℱ := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨u.2, huT⟩
    · exact Finset.mem_inter.mpr ⟨v.2, hvT⟩
  have hpair : ({u.1, v.1} : Finset V).card = 2 :=
    Finset.card_pair (fun h => huv (Subtype.ext h))
  exact hpair ▸ Finset.card_le_card hsub

end Section2Lemmas

section ClosureProperties

variable {V : Type*}

/-- **Lemma `l:union`** (`main.tex:676-678`): the union of two disjointness-compliable families
is disjointness-compliable. -/
theorem union_isDisjointnessCompliable [DecidableEq V] {ℱ₁ ℱ₂ : Set (Finset V)}
    (h₁ : IsDisjointnessCompliable ℱ₁) (h₂ : IsDisjointnessCompliable ℱ₂) :
    IsDisjointnessCompliable (ℱ₁ ∪ ℱ₂) := by
  rw [isDisjointnessCompliable_iff] at h₁ h₂ ⊢
  intro A A' hA hsub
  rcases hA with hA₁ | hA₂
  · rcases h₁ hA₁ hsub with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rcases h₂ hA₂ hsub with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- An indexed union of disjointness-compliable families is disjointness-compliable. -/
theorem iUnion_isDisjointnessCompliable [DecidableEq V] {ι : Type*}
    {ℱ : ι → Set (Finset V)} (h : ∀ i, IsDisjointnessCompliable (ℱ i)) :
    IsDisjointnessCompliable (⋃ i, ℱ i) := by
  rw [isDisjointnessCompliable_iff]
  intro A A' hA hsub
  rw [Set.mem_iUnion] at hA
  obtain ⟨i, hAi⟩ := hA
  rcases (isDisjointnessCompliable_iff.mp (h i)) hAi hsub with h₁ | h₂
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i, h₁⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i, h₂⟩)

/-- **Remark (part 1)** (`main.tex:682`): every monotone set family is
disjointness-compliable. -/
theorem monotone_isDisjointnessCompliable [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsMonotone ℱ) : IsDisjointnessCompliable ℱ := by
  rw [isDisjointnessCompliable_iff]
  rw [isMonotone_iff] at hℱ
  intro A A' hA hsub
  by_cases hne : A'.Nonempty
  · exact Or.inl (hℱ hA hne hsub)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact Or.inr (by simpa using hA)

/-- **Remark (part 2)** (`main.tex:684-685`): the intersection of a monotone family and a
disjointness-compliable family is disjointness-compliable. -/
theorem monotone_inter_isDisjointnessCompliable [DecidableEq V] {ℱ₁ ℱ₂ : Set (Finset V)}
    (h₁ : IsMonotone ℱ₁) (h₂ : IsDisjointnessCompliable ℱ₂) :
    IsDisjointnessCompliable (ℱ₁ ∩ ℱ₂) := by
  rw [isDisjointnessCompliable_iff] at h₂ ⊢
  rw [isMonotone_iff] at h₁
  intro A A' hA hsub
  by_cases hne₁ : A'.Nonempty
  · by_cases hne₂ : (A \ A').Nonempty
    · rcases h₂ hA.2 hsub with h | h
      · exact Or.inl ⟨h₁ hA.1 hne₁ hsub, h⟩
      · exact Or.inr ⟨h₁ hA.1 hne₂ Finset.sdiff_subset, h⟩
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne₂
      have hEq : A' = A := Finset.Subset.antisymm hsub hne₂
      exact Or.inl (hEq ▸ hA)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne₁
    subst hne₁
    exact Or.inr (by simpa using hA)

end ClosureProperties

end Papers.arxiv_2512_20180

end
