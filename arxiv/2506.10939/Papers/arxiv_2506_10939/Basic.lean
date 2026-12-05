module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Castro Herrejón, Frédéric Mynard, "On
   connected subsets of a convergence space", arXiv:2506.10939 (v1),
   https://arxiv.org/abs/2506.10939, DOI: https://doi.org/10.3390/ijt2030013. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.UniformSpace.ConvergenceConnectedness
public import Mathlib.Topology.Sequences

/-!
# Preliminaries on Convergence Spaces and Connected Subsets (Sections 1–2)

Formalization of Sections 1 and 2 of Bryan Castro Herrejón and Frédéric Mynard,
*On connected subsets of a convergence space* (`arXiv:2506.10939v1`):

* Topological defect 1 (`HasTopologicalDefectOne`), equivalence with `S₀ ξ = T ξ`, and the
  characterization of topological spaces among pretopologies via idempotence of adherence.
* `prop:pretopconnect` (`isConnectedSubset_iff_pretopologicalModification`): a subset `A` of a
  convergence space `(X, ξ)` is `ξ`-connected if and only if it is `S₀ ξ`-connected.
* `prop:adhsandwich` (`isConnectedSubset_of_subset_adherence`): Dolecki–Mynard adherence sandwich.
* `prop:closedconn` (`isConnectedSubset_closure`): closure of a connected subset is connected.
* `prop:unionconnected` (`isConnectedSubset_iUnion`): union of connected subspaces with nonempty
  intersection is connected.
* `prop:iterated` (`isConnectedSubset_iteratedAdherence`): transfinite iterated adherences of a
  connected subspace are connected.
* `prop:S0xiTxi` (`isConnectedSubset_iff_topologicalModification_of_defectOne`,
  `isConnectedSubset_iff_topologicalModification_of_eq`): when `S₀ ξ = T ξ`,
  `ξ`-connected and `T ξ`-connected subsets coincide.
* Whyburn's accessibility spaces (`IsAccessibilitySpace`), Dolecki–Greco topologically maximal
  pretopologies (`IsTopologicallyMaximalPretopology`), the implication from accessibility to
  topological maximality (`isTopologicallyMaximalPretopology_of_isAccessibilitySpace`), the
  implication from Fréchet–Urysohn spaces with unique sequential limits
  (`isAccessibilitySpace_of_frechetUrysohn_unique_seq`), and the Corollary for convergence spaces
  whose topological modification is Hausdorff Fréchet–Urysohn
  (`isConnectedSubset_iff_topologicalModification_of_t2_frechetUrysohn`).
-/

namespace Papers.arxiv_2506_10939

@[expose] public section

open Filter Set FilterConvergence
open scoped Topology

section TopologicalDefectOne

variable {X : Type*}

/-- A convergence space `(X, L)` has *topological defect 1* when the principal adherence operator
coincides with the closure operator of its topological modification (`adh_L A = cl_L A` for all
`A ⊆ X`). -/
def HasTopologicalDefectOne (L : Filter X → Set X) : Prop :=
  ∀ A : Set X, adherence L A = FilterConvergence.closure L A

private lemma pretopologicalModification_eq_adherenceLimit (M : Filter X → Set X) :
    pretopologicalModification M = adherenceLimit (adherence M) := by
  ext G z
  simp only [mem_pretopologicalModification_iff, mem_adherenceLimit_iff, mem_adherence_iff,
    Filter.le_def, mem_nhds_iff]
  refine ⟨fun h S hS ↦ ?_, fun h B hB ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hSc : Sᶜ ∈ G := h Sᶜ fun H hzH ↦ by_contra fun hScH ↦
      hnot H (Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hScH)) hzH
    exact Filter.mem_grill_iff_compl_notMem.mp hS hSc
  · by_contra hnot
    obtain ⟨H, hBcH, hzH⟩ := h Bᶜ (Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hnot))
    exact Filter.mem_grill_iff_compl_notMem.mp hBcH (by simpa using hB H hzH)

/-- Helper lemma: the adherence of `topologicalModification L` coincides with
`FilterConvergence.closure L` for any Kent convergence space `L`. -/
lemma adherence_topologicalModification {L : Filter X → Set X} (hL : IsKentSpace L)
    (A : Set X) :
    adherence (topologicalModification L) A = FilterConvergence.closure L A := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  have htop : topologicalLimit X = topologicalModification L :=
    topologicalLimit_topologicalModificationTopology hL
  have hcl : _root_.closure A = FilterConvergence.closure L A :=
    closure_topologicalModificationTopology_eq hL A
  rw [← htop, ← hcl]
  ext x
  simp only [mem_adherence_iff, mem_topologicalLimit_iff_opens, _root_.mem_closure_iff]
  refine ⟨fun ⟨F, hAF, hxF⟩ U hU hxU ↦ ?_, fun hx ↦ ?_⟩
  · rcases hAF U (hxF U hU hxU) with ⟨y, hyU, hyA⟩
    exact ⟨y, hyU, hyA⟩
  · refine ⟨𝓝 x ⊓ 𝓟 A, ?_, fun U hU hxU ↦ Filter.mem_inf_of_left (hU.mem_nhds hxU)⟩
    intro S hS
    rw [Filter.mem_inf_principal] at hS
    rcases mem_nhds_iff.mp hS with ⟨U, hUT, hU, hxU⟩
    rcases hx U hU hxU with ⟨y, hyU, hyA⟩
    exact ⟨y, hUT hyU hyA, hyA⟩

/-- Topological defect 1 is equivalent to the equality `S₀ L = T L` between the pretopological
and topological modifications of a Kent convergence space `L`. -/
theorem hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification
    {L : Filter X → Set X} (hL : IsKentSpace L) :
    HasTopologicalDefectOne L ↔
      pretopologicalModification L = topologicalModification L := by
  constructor
  · intro hdef
    rw [pretopologicalModification_eq_adherenceLimit]
    ext F x
    simp only [mem_adherenceLimit_iff, mem_topologicalModification_iff]
    refine ⟨fun h A hAF hAclosed ↦ ?_, fun h A hAF ↦ ?_⟩
    · have hAeq : adherence L A = A :=
        Set.Subset.antisymm (isClosed_iff_adherence_subset.mp hAclosed)
          ((forall_subset_adherence_iff_isCentered hL.1).mpr hL.2 A)
      exact hAeq ▸ h A hAF
    · rw [hdef A]
      exact mem_closure_iff.mpr fun B hB hAB ↦ h B (Filter.grill_mono_set hAB hAF) hB
  · intro heq A
    have hadhS0 : adherence (pretopologicalModification L) A = adherence L A := by
      rw [pretopologicalModification_eq_adherenceLimit,
        adherence_adherenceLimit (isCechClosureOp_adherence hL)]
    rw [← hadhS0, heq, adherence_topologicalModification hL]

/-- A pretopological space is topological (i.e. `L = topologicalModification L`) if and only if
its principal adherence operator is idempotent (`adh_L (adh_L A) = adh_L A` for all `A`),
equivalently if it has topological defect 1. -/
theorem isTopological_iff_adherence_idem {L : Filter X → Set X}
    (hL : IsPretopologicalSpace L) :
    L = topologicalModification L ↔ ∀ A : Set X, adherence L (adherence L A) = adherence L A := by
  have hS0 : pretopologicalModification L = L := by
    rw [pretopologicalModification_eq_adherenceLimit, adherenceLimit_adherence hL]
  constructor
  · intro htop A
    have hdef : HasTopologicalDefectOne L :=
      (hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification hL.1).mpr
        (hS0.trans htop)
    rw [hdef A, hdef (FilterConvergence.closure L A), closure_idem]
  · intro hidem
    have hdef : HasTopologicalDefectOne L := by
      intro A
      refine Set.Subset.antisymm
        (fun x hx ↦ mem_closure_iff.mpr fun B hB hAB ↦
          isClosed_iff_adherence_subset.mp hB ((isAdherenceOp_adherence L).monotone hAB hx))
        (closure_minimal ?_ ((forall_subset_adherence_iff_isCentered hL.1.1).mpr hL.1.2 A))
      rw [isClosed_iff_adherence_subset]
      exact (hidem A).subset
    have heq : pretopologicalModification L = topologicalModification L :=
      (hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification
        hL.1).mp hdef
    rw [hS0] at heq
    exact heq

end TopologicalDefectOne

section ConnectednessProperties

variable {X : Type*}

/-- **Proposition `prop:pretopconnect`** (Castro Herrejón & Mynard, Section 2): a subset `A` of
a convergence space `(X, ξ)` is `ξ`-connected if and only if it is `S₀ ξ`-connected. -/
theorem isConnectedSubset_iff_pretopologicalModification {L : Filter X → Set X}
    (hL : IsKentSpace L) (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (pretopologicalModification L) A :=
  isConnectedSubset_pretopologicalModification_iff hL A

/-- **Proposition `prop:adhsandwich`** (Dolecki–Mynard, Prop. XII.1.25): if `A` is a
`ξ`-connected subset of `X` and `A ⊆ B ⊆ adh_ξ A`, then `B` is also `ξ`-connected. -/
theorem isConnectedSubset_of_subset_adherence {L : Filter X → Set X} (hL : IsKentSpace L)
    {A B : Set X} (hA : IsConnectedSubset L A) (hAB : A ⊆ B) (hBadh : B ⊆ adherence L A) :
    IsConnectedSubset L B :=
  hA.of_subset_adherence hL hAB hBadh

/-- **Proposition `prop:closedconn`** (Castro Herrejón & Mynard, Section 2): if `S` is a
`ξ`-connected subset of `X`, then `cl_ξ S` is `ξ`-connected. -/
theorem isConnectedSubset_closure {L : Filter X → Set X} (hL : IsKentSpace L) {S : Set X}
    (hS : IsConnectedSubset L S) :
    IsConnectedSubset L (FilterConvergence.closure L S) :=
  hS.closure hL

/-- **Proposition `prop:unionconnected`** (Dolecki–Mynard, Corollary XX.1.22): if
`{A_t : t ∈ T}` is a collection of connected subspaces of a convergence space `(X, ξ)` and
`⋂ t, A_t` is nonempty, then `⋃ t, A_t` is also a connected subspace. -/
theorem isConnectedSubset_iUnion {ι : Sort*} {L : Filter X → Set X}
    {A : ι → Set X} (hA : ∀ i, IsConnectedSubset L (A i)) (hne : (⋂ i, A i).Nonempty) :
    IsConnectedSubset L (⋃ i, A i) :=
  FilterConvergence.isConnectedSubset_iUnion hA hne

/-- **Proposition `prop:iterated`** (Castro Herrejón & Mynard, Section 2): if `A` is a connected
subspace of a convergence space `(X, ξ)`, then `adh_ξ^α A` is connected for every ordinal `α`. -/
theorem isConnectedSubset_iteratedAdherence {L : Filter X → Set X} (hL : IsKentSpace L)
    {A : Set X} (hA : IsConnectedSubset L A) (α : Ordinal) :
    IsConnectedSubset L (iteratedAdherence L α A) :=
  hA.iteratedAdherence hL α

/-- **Proposition `prop:S0xiTxi`** (Castro Herrejón & Mynard, Section 2): if `(X, ξ)` is a
convergence space with topological defect 1 (equivalently, `S₀ ξ = T ξ`), then `ξ`-connected
subsets and `T ξ`-connected subsets coincide. -/
theorem isConnectedSubset_iff_topologicalModification_of_defectOne {L : Filter X → Set X}
    (hL : IsKentSpace L) (hdef : HasTopologicalDefectOne L) (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (topologicalModification L) A := by
  have heq : pretopologicalModification L = topologicalModification L :=
    (hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification hL).mp hdef
  rw [isConnectedSubset_iff_pretopologicalModification hL A, heq]

/-- Variant of Proposition `prop:S0xiTxi` phrased directly in terms of `S₀ ξ = T ξ`. -/
theorem isConnectedSubset_iff_topologicalModification_of_eq {L : Filter X → Set X}
    (hL : IsKentSpace L) (heq : pretopologicalModification L = topologicalModification L)
    (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (topologicalModification L) A := by
  rw [isConnectedSubset_iff_pretopologicalModification hL A, heq]

end ConnectednessProperties

section AccessibilityAndFrechetUrysohn

variable {X : Type*}

/-- Whyburn's *accessibility space* property (Whyburn 1970; Castro Herrejón & Mynard, Section 2):
a topological space `(X, τ)` is an accessibility space if for each `x₀ ∈ X` and every `H ⊆ X` with
`x₀ ∈ cl_τ(H \ {x₀})`, there is a closed subset `F` of `X` with `x₀ ∈ cl_τ(F \ {x₀})` and
`x₀ ∉ cl_τ((F \ H) \ {x₀})`. -/
def IsAccessibilitySpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x₀ : X) (H : Set X), x₀ ∈ _root_.closure (H \ {x₀}) →
    ∃ F : Set X, _root_.IsClosed F ∧ x₀ ∈ _root_.closure (F \ {x₀}) ∧
      x₀ ∉ _root_.closure ((F \ H) \ {x₀})

/-- Dolecki–Greco *topologically maximal pretopology* (Dolecki & Greco 1984; Castro Herrejón &
Mynard, Section 2): a pretopology `τ` on `X` is topologically maximal within the class of
pretopologies if every pretopology `σ` finer than `τ` with `T σ = T τ` coincides with `τ`. -/
def IsTopologicallyMaximalPretopology (τ : Filter X → Set X) : Prop :=
  ∀ σ : Filter X → Set X, IsPretopologicalSpace σ → IsFiner σ τ →
    topologicalModification σ = topologicalModification τ → σ = τ

/-- Every accessibility topological space `(X, τ)` has its induced limit operator
`topologicalLimit X` topologically maximal within the class of pretopologies (Dolecki & Greco
1984; Dolecki & Pillot 1998). -/
theorem isTopologicallyMaximalPretopology_of_isAccessibilitySpace [TopologicalSpace X]
    (hacc : IsAccessibilitySpace X) :
    IsTopologicallyMaximalPretopology (topologicalLimit X) := by
  intro σ hσ hfiner htop
  have hadh_top : ∀ S : Set X, adherence (topologicalLimit X) S = _root_.closure S := by
    intro S
    ext x
    simp only [mem_adherence_iff, mem_topologicalLimit_iff_opens, _root_.mem_closure_iff]
    refine ⟨fun ⟨F, hSF, hxF⟩ U hU hxU ↦ ?_, fun hx ↦ ?_⟩
    · rcases hSF U (hxF U hU hxU) with ⟨y, hyU, hyS⟩
      exact ⟨y, hyU, hyS⟩
    · refine ⟨𝓝 x ⊓ 𝓟 S, ?_, fun U hU hxU ↦ Filter.mem_inf_of_left (hU.mem_nhds hxU)⟩
      intro T hT
      rw [Filter.mem_inf_principal] at hT
      rcases mem_nhds_iff.mp hT with ⟨U, hUT, hU, hxU⟩
      rcases hx U hU hxU with ⟨y, hyU, hyS⟩
      exact ⟨y, hUT hyU hyS, hyS⟩
  have hclosed_top : ∀ A : Set X, FilterConvergence.IsClosed (topologicalLimit X) A ↔
      _root_.IsClosed A := by
    intro A
    rw [isClosed_iff_adherence_subset, hadh_top, closure_subset_iff_isClosed]
  have htop_tau : topologicalModification (topologicalLimit X) = topologicalLimit X := by
    ext F x
    simp only [mem_topologicalModification_iff, mem_topologicalLimit_iff_opens, hclosed_top]
    refine ⟨fun h U hU hxU ↦ by_contra fun hUF ↦ ?_, fun h A hAF hAclosed ↦ by_contra fun hxA ↦ ?_⟩
    · have hUc : Uᶜ ∈ F.grill := Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hUF)
      exact h Uᶜ hUc hU.isClosed_compl hxU
    · have hAc_mem : Aᶜ ∈ F := h Aᶜ hAclosed.isOpen_compl hxA
      exact Filter.mem_grill_iff_compl_notMem.mp hAF hAc_mem
  rw [htop_tau] at htop
  suffices hadh : adherence σ = _root_.closure by
    rw [← adherenceLimit_adherence hσ, hadh]
    ext F x
    simp only [mem_adherenceLimit_iff, mem_topologicalLimit_iff_opens]
    constructor
    · intro h U hU hxU
      by_contra hUF
      have hUc : Uᶜ ∈ F.grill :=
        Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hUF)
      have hxUc : x ∈ _root_.closure Uᶜ := h Uᶜ hUc
      rw [hU.isClosed_compl.closure_eq] at hxUc
      exact hxUc hxU
    · intro h S hSF
      by_contra hxS
      have hx_in : x ∈ (_root_.closure S)ᶜ := by
        simpa using hxS
      exact Filter.mem_grill_iff_compl_notMem.mp hSF
        (Filter.mem_of_superset (h (_root_.closure S)ᶜ isClosed_closure.isOpen_compl hx_in)
          (Set.compl_subset_compl.mpr subset_closure))
  ext H x₀
  refine ⟨fun ⟨F, hHF, hxF⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hadh_top H]
    exact ⟨F, hHF, hfiner F hxF⟩
  · by_contra hnot
    have hx₀H : x₀ ∉ H := fun hxH ↦
      hnot ((forall_subset_adherence_iff_isCentered hσ.1.1).mpr hσ.1.2 H hxH)
    have hHdiff : H \ {x₀} = H := Set.sdiff_singleton_eq_self hx₀H
    have hxcl : x₀ ∈ _root_.closure (H \ {x₀}) := by rwa [hHdiff]
    rcases hacc x₀ H hxcl with ⟨F, hFclosed, hxF, hxFH⟩
    have hnot1 : x₀ ∉ adherence σ (H \ {x₀}) := by rwa [hHdiff]
    have hnot2 : x₀ ∉ adherence σ ((F \ H) \ {x₀}) := fun ⟨G, hG, hxG⟩ ↦ by
      have hmem' : x₀ ∈ adherence (topologicalLimit X) ((F \ H) \ {x₀}) :=
        ⟨G, hG, hfiner G hxG⟩
      rw [hadh_top] at hmem'
      exact hxFH hmem'
    have hnot_union :
        x₀ ∉ adherence σ ((H \ {x₀}) ∪ ((F \ H) \ {x₀})) := by
      rw [(isAdherenceOp_adherence σ).2]
      exact not_or.mpr ⟨hnot1, hnot2⟩
    have hsub_union : F \ {x₀} ⊆ (H \ {x₀}) ∪ ((F \ H) \ {x₀}) := by
      intro y ⟨hyF, hyx⟩
      by_cases hyH : y ∈ H
      · exact Or.inl ⟨hyH, hyx⟩
      · exact Or.inr ⟨⟨hyF, hyH⟩, hyx⟩
    have hnotF : x₀ ∉ adherence σ (F \ {x₀}) := fun hmem ↦
      hnot_union ((isAdherenceOp_adherence σ).monotone hsub_union hmem)
    have hF_sigma_closed : FilterConvergence.IsClosed σ F := by
      rw [← isClosed_topologicalModification_iff, htop, hclosed_top]
      exact hFclosed
    have hFdiff_sigma_closed : FilterConvergence.IsClosed σ (F \ {x₀}) := by
      rw [isClosed_iff_adherence_subset]
      intro y hy
      have hyF : y ∈ F :=
        isClosed_iff_adherence_subset.mp hF_sigma_closed
          ((isAdherenceOp_adherence σ).monotone Set.sdiff_subset hy)
      refine ⟨hyF, ?_⟩
      rintro rfl
      exact hnotF hy
    have hFdiff_tau_closed : _root_.IsClosed (F \ {x₀}) := by
      rw [← hclosed_top, ← htop, isClosed_topologicalModification_iff]
      exact hFdiff_sigma_closed
    rw [hFdiff_tau_closed.closure_eq] at hxF
    exact hxF.2 rfl

/-- Any Fréchet–Urysohn topological space in which convergent sequences have unique limits is an
accessibility space (Whyburn 1970; Chigr & Mynard 2019; Castro Herrejón & Mynard, Section 2). -/
theorem isAccessibilitySpace_of_frechetUrysohn_unique_seq [TopologicalSpace X]
    [FrechetUrysohnSpace X]
    (huniq : ∀ {u : ℕ → X} {a b : X}, Tendsto u atTop (𝓝 a) → Tendsto u atTop (𝓝 b) → a = b) :
    IsAccessibilitySpace X := by
  intro x₀ H hxcl
  rcases seqClosure_eq_closure (s := H \ {x₀}) ▸ hxcl with ⟨u, huH, hux₀⟩
  let F : Set X := {x₀} ∪ Set.range u
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    rcases seqClosure_eq_closure (s := F) ▸ hy with ⟨v, hvF, hvy⟩
    by_cases hinf_x₀ : ∃ᶠ m in atTop, v m = x₀
    · rcases extraction_of_frequently_atTop hinf_x₀ with ⟨φ, hφ_mono, hφ_eq⟩
      have hconst : Tendsto (fun _ : ℕ ↦ x₀) atTop (𝓝 y) :=
        (hvy.comp hφ_mono.tendsto_atTop).congr fun n ↦ hφ_eq n
      exact Or.inl (huniq hconst tendsto_const_nhds)
    · rw [Filter.not_frequently, Filter.eventually_atTop] at hinf_x₀
      rcases hinf_x₀ with ⟨m₀, hm₀⟩
      classical
      let k : ℕ → ℕ := fun m ↦ if hm : ∃ n, u n = v m then hm.choose else 0
      have hk_eq : ∀ m ≥ m₀, u (k m) = v m := by
        intro m hm
        have hv_mem : ∃ n, u n = v m := by
          rcases hvF m with h0 | hmem
          · exact False.elim (hm₀ m hm h0)
          · exact hmem
        simp only [k, hv_mem, ↓reduceDIte]
        exact hv_mem.choose_spec
      by_cases hbdd : BddAbove (Set.range k)
      · rcases hbdd with ⟨M, hM⟩
        have hmem_fin : ∀ m, k m ∈ Finset.Iic M :=
          fun m ↦ Finset.mem_Iic.mpr (hM ⟨m, rfl⟩)
        have hex_freq : ∃ n₀ ∈ Finset.Iic M, ∃ᶠ m in atTop, k m = n₀ := by
          by_contra hall
          push Not at hall
          have hev_all : ∀ᶠ m in atTop, ∀ n₀ ∈ Finset.Iic M, k m ≠ n₀ :=
            Filter.eventually_all_finset (Finset.Iic M) |>.mpr hall
          rcases (hev_all.and (Filter.eventually_ge_atTop m₀)).exists with ⟨m, hm1, _⟩
          exact hm1 (k m) (hmem_fin m) rfl
        rcases hex_freq with ⟨n₀, _, hfreq_n₀⟩
        rcases extraction_of_frequently_atTop
          (hfreq_n₀.and_eventually (Filter.eventually_ge_atTop m₀)) with ⟨φ, hφ_mono, hφ_prop⟩
        have hconst : Tendsto (fun _ : ℕ ↦ u n₀) atTop (𝓝 y) := by
          refine (hvy.comp hφ_mono.tendsto_atTop).congr fun i ↦ ?_
          change v (φ i) = u n₀
          rw [← hk_eq (φ i) (hφ_prop i).2, (hφ_prop i).1]
        exact Or.inr ⟨n₀, huniq tendsto_const_nhds hconst⟩
      · have hstep : ∀ (a b : ℕ), ∃ m > a, b < k m := by
          intro a b
          by_contra hno_m
          push Not at hno_m
          refine hbdd ⟨max b ((Finset.Iic a).sup k), ?_⟩
          rintro _ ⟨m, rfl⟩
          by_cases hma : m ≤ a
          · exact le_max_of_le_right (Finset.le_sup (Finset.mem_Iic.mpr hma))
          · exact le_max_of_le_left (hno_m m (Nat.lt_of_not_ge hma))
        let ψ : ℕ → ℕ := Nat.rec m₀ fun _ prev ↦ (hstep prev (k prev)).choose
        have hψ_ge : ∀ i, m₀ ≤ ψ i := by
          intro i
          induction i with
          | zero => exact le_rfl
          | succ i ih => exact le_trans ih (le_of_lt (hstep (ψ i) (k (ψ i))).choose_spec.1)
        have hψ_strict : StrictMono ψ :=
          strictMono_nat_of_lt_succ fun i ↦ (hstep (ψ i) (k (ψ i))).choose_spec.1
        have hkψ_strict : StrictMono (k ∘ ψ) :=
          strictMono_nat_of_lt_succ fun i ↦ (hstep (ψ i) (k (ψ i))).choose_spec.2
        have hlim_x₀ : Tendsto (u ∘ k ∘ ψ) atTop (𝓝 x₀) :=
          hux₀.comp hkψ_strict.tendsto_atTop
        have hlim_y : Tendsto (u ∘ k ∘ ψ) atTop (𝓝 y) :=
          (hvy.comp hψ_strict.tendsto_atTop).congr fun i ↦ (hk_eq (ψ i) (hψ_ge i)).symm
        exact Or.inl (huniq hlim_y hlim_x₀)
  · rw [← seqClosure_eq_closure]
    refine ⟨u, fun n ↦ ⟨Or.inr ⟨n, rfl⟩, (huH n).2⟩, hux₀⟩
  · have hempty : (F \ H) \ {x₀} = ∅ := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and,
        F, Set.mem_union, Set.mem_range]
      rintro ⟨rfl | ⟨n, rfl⟩, hzH⟩ hzx₀
      · exact hzx₀ rfl
      · exact hzH (huH n).1
    rw [hempty, closure_empty]
    exact Set.notMem_empty x₀

/-- Any Hausdorff Fréchet–Urysohn topological space is an accessibility space. -/
theorem isAccessibilitySpace_of_frechetUrysohn_t2 [TopologicalSpace X] [FrechetUrysohnSpace X]
    [T2Space X] :
    IsAccessibilitySpace X :=
  isAccessibilitySpace_of_frechetUrysohn_unique_seq fun ha hb ↦ tendsto_nhds_unique ha hb

/-- If `(X, ξ)` is a convergence space whose topological modification `T ξ` is an accessibility
space, then `S₀ ξ = T ξ` and `ξ`-connected subsets coincide with `T ξ`-connected subsets
(Castro Herrejón & Mynard, Section 2). -/
theorem isConnectedSubset_iff_topologicalModification_of_accessibility {L : Filter X → Set X}
    (hL : IsKentSpace L)
    (hacc : @IsAccessibilitySpace X (topologicalModificationTopology hL)) (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (topologicalModification L) A := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  have hmax : IsTopologicallyMaximalPretopology (topologicalLimit X) :=
    isTopologicallyMaximalPretopology_of_isAccessibilitySpace hacc
  have htop_eq : topologicalLimit X = topologicalModification L :=
    topologicalLimit_topologicalModificationTopology hL
  have hS0_eq : pretopologicalModification L = topologicalModification L := by
    rw [← htop_eq]
    refine hmax (pretopologicalModification L)
      (isPretopologicalSpace_pretopologicalModification hL.2) ?_ ?_
    · rw [htop_eq]
      exact pretopologicalModification_minimal
        (htop_eq ▸ isPretopologicalSpace_topologicalLimit)
        (isFiner_topologicalModification L)
    · rw [htop_eq]
      ext F x
      simp only [mem_topologicalModification_iff, isClosed_iff_adherence_subset]
      have hadhS0 : adherence (pretopologicalModification L) = adherence L := by
        rw [pretopologicalModification_eq_adherenceLimit,
          adherence_adherenceLimit (isCechClosureOp_adherence hL)]
      simp only [hadhS0, adherence_topologicalModification hL]
      refine forall₂_congr fun B _ ↦ imp_congr_left
        ⟨fun hB ↦ FilterConvergence.closure_minimal
            (isClosed_iff_adherence_subset.mpr hB) Set.Subset.rfl,
          fun hB x hx ↦ hB (mem_closure_iff.mpr fun C hC hBC ↦
            isClosed_iff_adherence_subset.mp hC ((isAdherenceOp_adherence L).monotone hBC hx))⟩
  exact isConnectedSubset_iff_topologicalModification_of_eq hL hS0_eq A

/-- **Corollary** (Castro Herrejón & Mynard, Section 2): if `(X, ξ)` is a convergence space for
which `T ξ` is a Hausdorff Fréchet–Urysohn topology, then `ξ`-connected and `T ξ`-connected
subsets coincide. -/
theorem isConnectedSubset_iff_topologicalModification_of_t2_frechetUrysohn {L : Filter X → Set X}
    (hL : IsKentSpace L)
    (hfu : @FrechetUrysohnSpace X (topologicalModificationTopology hL))
    (ht2 : @T2Space X (topologicalModificationTopology hL)) (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (topologicalModification L) A := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  exact isConnectedSubset_iff_topologicalModification_of_accessibility hL
    isAccessibilitySpace_of_frechetUrysohn_t2 A

end AccessibilityAndFrechetUrysohn

end

end Papers.arxiv_2506_10939
