module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.Smoothing

/-!
# Admissible Edge Sets, Support-Tree Bijection, and Support-Network Bijections

Admissible edge selections `(C1)–(C3)` and `(C1*)–(C2*)`, Theorem 3,
and the first half of Lemma 8 establishing explicit bijections
between admissible/𝒜/ℬ/𝒞-admissible edge sets and support trees/networks (`arXiv:2505.11947v1`).

## Main declarations

- `IsAdmissibleOn`, `IsAdmissible`, `IsAAdmissibleOn`, `IsBAdmissibleOn`, `IsCAdmissibleOn`,
  `IsAAdmissible`, `IsBAdmissible`, `IsCAdmissible`
- `IsRootedBinaryPhylogeneticNetwork.isSupportNetwork_edgeInduce_iff`,
  `IsRootedBinaryPhylogeneticNetwork.isSupportTree_edgeInduce_iff`,
  `IsRootedBinaryPhylogeneticNetwork.admissibleEquivSupportTrees`,
  `IsRootedBinaryPhylogeneticNetwork.aAdmissibleEquivSupportNetworks`,
  `IsRootedBinaryPhylogeneticNetwork.isMinimalSupportNetwork_edgeInduce_iff`,
  `IsRootedBinaryPhylogeneticNetwork.isMinimumSupportNetwork_edgeInduce_iff`,
  `IsRootedBinaryPhylogeneticNetwork.bAdmissibleEquivMinimalSupportNetworks`,
  `IsRootedBinaryPhylogeneticNetwork.cAdmissibleEquivMinimumSupportNetworks`,
  `IsRootedBinaryPhylogeneticNetwork.minimumSupportNetworks_eq_supportTrees`

## Source correspondence

- `takatora-counting.tex`:
  - Definition 2 & Theorem 3:
    `IsAdmissibleOn`, `IsAdmissible`,
    `IsRootedBinaryPhylogeneticNetwork.isSupportTree_edgeInduce_iff`,
    `IsRootedBinaryPhylogeneticNetwork.admissibleEquivSupportTrees`
  - Definition 7 & first half of Lemma 8: `IsAAdmissibleOn`, `IsBAdmissibleOn`, `IsCAdmissibleOn`,
    `IsAAdmissible`, `IsBAdmissible`, `IsCAdmissible`,
    `IsRootedBinaryPhylogeneticNetwork.isSupportNetwork_edgeInduce_iff`,
    `IsRootedBinaryPhylogeneticNetwork.aAdmissibleEquivSupportNetworks`,
    `IsRootedBinaryPhylogeneticNetwork.bAdmissibleEquivMinimalSupportNetworks`,
    `IsRootedBinaryPhylogeneticNetwork.cAdmissibleEquivMinimumSupportNetworks`,
    `IsRootedBinaryPhylogeneticNetwork.minimumSupportNetworks_eq_supportTrees`
-/

public section
namespace Papers.arxiv_2505_11947
open Digraph Finset Function Relation

/-! ### 1. Admissible and `𝒜`/`ℬ`/`𝒞`-Admissible Edge Selections -/

section Admissibility
variable {V : Type*} [Fintype V]

/-- A subset `S ⊆ G.edgeSet` is admissible on `G` (`(C1)`, `(C2)`, `(C3)`). -/
def IsAdmissibleOn (N : Digraph V) (G : Subdigraph N) (S : Set (V × V)) : Prop :=
  S ⊆ G.edgeSet ∧ (∀ u v : V, G.adj u v → N.outDegree u = 1 ∨ N.inDegree v = 1 → (u, v) ∈ S) ∧
    (∀ u v₁ v₂ : V, G.adj u v₁ → G.adj u v₂ → v₁ ≠ v₂ → (u, v₁) ∈ S ∨ (u, v₂) ∈ S) ∧
    (∀ u₁ u₂ v : V, G.adj u₁ v → G.adj u₂ v → u₁ ≠ u₂ →
      ((u₁, v) ∈ S ∧ (u₂, v) ∉ S) ∨ ((u₂, v) ∈ S ∧ (u₁, v) ∉ S))
lemma isAdmissibleOn_def (N : Digraph V) (G : Subdigraph N) (S : Set (V × V)) :
    IsAdmissibleOn N G S = (S ⊆ G.edgeSet ∧
      (∀ u v : V, G.adj u v → N.outDegree u = 1 ∨ N.inDegree v = 1 → (u, v) ∈ S) ∧
      (∀ u v₁ v₂ : V, G.adj u v₁ → G.adj u v₂ → v₁ ≠ v₂ → (u, v₁) ∈ S ∨ (u, v₂) ∈ S) ∧
      (∀ u₁ u₂ v : V, G.adj u₁ v → G.adj u₂ v → u₁ ≠ u₂ →
        ((u₁, v) ∈ S ∧ (u₂, v) ∉ S) ∨ ((u₂, v) ∈ S ∧ (u₁, v) ∉ S))) := by rfl
theorem isAdmissibleOn_iff {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)} :
    IsAdmissibleOn N G S ↔ S ⊆ G.edgeSet ∧
      (∀ u v : V, G.adj u v → N.outDegree u = 1 ∨ N.inDegree v = 1 → (u, v) ∈ S) ∧
      (∀ u v₁ v₂ : V, G.adj u v₁ → G.adj u v₂ → v₁ ≠ v₂ → (u, v₁) ∈ S ∨ (u, v₂) ∈ S) ∧
      (∀ u₁ u₂ v : V, G.adj u₁ v → G.adj u₂ v → u₁ ≠ u₂ →
        ((u₁, v) ∈ S ∧ (u₂, v) ∉ S) ∨ ((u₂, v) ∈ S ∧ (u₁, v) ∉ S)) := .rfl

/-- A subset `S ⊆ N.arcSet` is admissible in `N`. -/
def IsAdmissible (N : Digraph V) (S : Set (V × V)) : Prop :=
  IsAdmissibleOn N (ofSpanning N N le_rfl) S
lemma isAdmissible_def (N : Digraph V) (S : Set (V × V)) :
    IsAdmissible N S = IsAdmissibleOn N (ofSpanning N N le_rfl) S := by rfl
@[simp] theorem isAdmissibleOn_ofSpanning_self {N : Digraph V} {S : Set (V × V)} :
    IsAdmissibleOn N (ofSpanning N N le_rfl) S ↔ IsAdmissible N S := .rfl
theorem isAdmissible_iff_isAdmissibleOn {N : Digraph V} {S : Set (V × V)} :
    IsAdmissible N S ↔ IsAdmissibleOn N (ofSpanning N N le_rfl) S := .rfl
theorem isAdmissible_iff {N : Digraph V} {S : Set (V × V)} :
    IsAdmissible N S ↔ S ⊆ N.arcSet ∧
      (∀ u v : V, N.Adj u v → N.outDegree u = 1 ∨ N.inDegree v = 1 → (u, v) ∈ S) ∧
      (∀ u v₁ v₂ : V, N.Adj u v₁ → N.Adj u v₂ → v₁ ≠ v₂ → (u, v₁) ∈ S ∨ (u, v₂) ∈ S) ∧
      (∀ u₁ u₂ v : V, N.Adj u₁ v → N.Adj u₂ v → u₁ ≠ u₂ →
        ((u₁, v) ∈ S ∧ (u₂, v) ∉ S) ∨ ((u₂, v) ∈ S ∧ (u₁, v) ∉ S)) := by
  simp [IsAdmissible, IsAdmissibleOn]

/-- A subset `S ⊆ G.edgeSet` is `𝒜`-admissible on `G` (`(C1*)` and `(C2*)`). -/
def IsAAdmissibleOn (N : Digraph V) (G : Subdigraph N) (S : Set (V × V)) : Prop :=
  S ⊆ G.edgeSet ∧ (∀ u v : V, G.adj u v → N.outDegree u = 1 ∨ N.inDegree v = 1 → (u, v) ∈ S) ∧
    (∀ u v₁ v₂ : V, G.adj u v₁ → G.adj u v₂ → v₁ ≠ v₂ → (u, v₁) ∈ S ∨ (u, v₂) ∈ S) ∧
    (∀ u₁ u₂ v : V, G.adj u₁ v → G.adj u₂ v → u₁ ≠ u₂ → (u₁, v) ∈ S ∨ (u₂, v) ∈ S)
lemma isAAdmissibleOn_def (N : Digraph V) (G : Subdigraph N) (S : Set (V × V)) :
    IsAAdmissibleOn N G S = (S ⊆ G.edgeSet ∧
      (∀ u v : V, G.adj u v → N.outDegree u = 1 ∨ N.inDegree v = 1 → (u, v) ∈ S) ∧
      (∀ u v₁ v₂ : V, G.adj u v₁ → G.adj u v₂ → v₁ ≠ v₂ → (u, v₁) ∈ S ∨ (u, v₂) ∈ S) ∧
      (∀ u₁ u₂ v : V, G.adj u₁ v → G.adj u₂ v → u₁ ≠ u₂ → (u₁, v) ∈ S ∨ (u₂, v) ∈ S)) := by rfl
theorem isAAdmissibleOn_iff {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)} :
    IsAAdmissibleOn N G S ↔ S ⊆ G.edgeSet ∧
      (∀ u v : V, G.adj u v → N.outDegree u = 1 ∨ N.inDegree v = 1 → (u, v) ∈ S) ∧
      (∀ u v₁ v₂ : V, G.adj u v₁ → G.adj u v₂ → v₁ ≠ v₂ → (u, v₁) ∈ S ∨ (u, v₂) ∈ S) ∧
      (∀ u₁ u₂ v : V, G.adj u₁ v → G.adj u₂ v → u₁ ≠ u₂ → (u₁, v) ∈ S ∨ (u₂, v) ∈ S) := .rfl

/-- A subset `S` is `ℬ`-admissible on `G` if it is minimal among `𝒜`-admissible subsets on `G`. -/
def IsBAdmissibleOn (N : Digraph V) (G : Subdigraph N) (S : Set (V × V)) : Prop :=
  Minimal (IsAAdmissibleOn N G) S
lemma isBAdmissibleOn_def (N : Digraph V) (G : Subdigraph N) (S : Set (V × V)) :
    IsBAdmissibleOn N G S = Minimal (IsAAdmissibleOn N G) S := by rfl
theorem isBAdmissibleOn_iff {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)} :
    IsBAdmissibleOn N G S ↔ Minimal (IsAAdmissibleOn N G) S := .rfl

/-- A subset `S` is `𝒞`-admissible on `G` if it is `𝒜`-admissible on `G` of minimum cardinality. -/
def IsCAdmissibleOn (N : Digraph V) (G : Subdigraph N) (S : Set (V × V)) : Prop :=
  IsAAdmissibleOn N G S ∧ ∀ S' : Set (V × V), IsAAdmissibleOn N G S' → S.ncard ≤ S'.ncard
lemma isCAdmissibleOn_def (N : Digraph V) (G : Subdigraph N) (S : Set (V × V)) :
    IsCAdmissibleOn N G S = (IsAAdmissibleOn N G S ∧
      ∀ S' : Set (V × V), IsAAdmissibleOn N G S' → S.ncard ≤ S'.ncard) := by rfl
theorem isCAdmissibleOn_iff {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)} :
    IsCAdmissibleOn N G S ↔
      IsAAdmissibleOn N G S ∧ ∀ S' : Set (V × V), IsAAdmissibleOn N G S' → S.ncard ≤ S'.ncard :=
  .rfl

/-- `𝒜`-admissibility on `N`. -/
def IsAAdmissible (N : Digraph V) (S : Set (V × V)) : Prop :=
  IsAAdmissibleOn N (ofSpanning N N le_rfl) S
lemma isAAdmissible_def (N : Digraph V) (S : Set (V × V)) :
    IsAAdmissible N S = IsAAdmissibleOn N (ofSpanning N N le_rfl) S := by rfl
@[simp] theorem isAAdmissibleOn_ofSpanning_self {N : Digraph V} {S : Set (V × V)} :
    IsAAdmissibleOn N (ofSpanning N N le_rfl) S ↔ IsAAdmissible N S := .rfl
theorem isAAdmissible_iff_isAAdmissibleOn {N : Digraph V} {S : Set (V × V)} :
    IsAAdmissible N S ↔ IsAAdmissibleOn N (ofSpanning N N le_rfl) S := .rfl
theorem isAAdmissible_iff {N : Digraph V} {S : Set (V × V)} :
    IsAAdmissible N S ↔ S ⊆ N.arcSet ∧
      (∀ u v : V, N.Adj u v → N.outDegree u = 1 ∨ N.inDegree v = 1 → (u, v) ∈ S) ∧
      (∀ u v₁ v₂ : V, N.Adj u v₁ → N.Adj u v₂ → v₁ ≠ v₂ → (u, v₁) ∈ S ∨ (u, v₂) ∈ S) ∧
      (∀ u₁ u₂ v : V, N.Adj u₁ v → N.Adj u₂ v → u₁ ≠ u₂ → (u₁, v) ∈ S ∨ (u₂, v) ∈ S) := by
  simp [IsAAdmissible, IsAAdmissibleOn]

/-- `ℬ`-admissibility on `N`. -/
def IsBAdmissible (N : Digraph V) (S : Set (V × V)) : Prop :=
  IsBAdmissibleOn N (ofSpanning N N le_rfl) S
lemma isBAdmissible_def (N : Digraph V) (S : Set (V × V)) :
    IsBAdmissible N S = IsBAdmissibleOn N (ofSpanning N N le_rfl) S := by rfl
@[simp] theorem isBAdmissibleOn_ofSpanning_self {N : Digraph V} {S : Set (V × V)} :
    IsBAdmissibleOn N (ofSpanning N N le_rfl) S ↔ IsBAdmissible N S := .rfl
theorem isBAdmissible_iff_isBAdmissibleOn {N : Digraph V} {S : Set (V × V)} :
    IsBAdmissible N S ↔ IsBAdmissibleOn N (ofSpanning N N le_rfl) S := .rfl
theorem isBAdmissible_iff {N : Digraph V} {S : Set (V × V)} :
    IsBAdmissible N S ↔ Minimal (IsAAdmissible N) S := .rfl

/-- `𝒞`-admissibility on `N`. -/
def IsCAdmissible (N : Digraph V) (S : Set (V × V)) : Prop :=
  IsCAdmissibleOn N (ofSpanning N N le_rfl) S
lemma isCAdmissible_def (N : Digraph V) (S : Set (V × V)) :
    IsCAdmissible N S = IsCAdmissibleOn N (ofSpanning N N le_rfl) S := by rfl
@[simp] theorem isCAdmissibleOn_ofSpanning_self {N : Digraph V} {S : Set (V × V)} :
    IsCAdmissibleOn N (ofSpanning N N le_rfl) S ↔ IsCAdmissible N S := .rfl
theorem isCAdmissible_iff_isCAdmissibleOn {N : Digraph V} {S : Set (V × V)} :
    IsCAdmissible N S ↔ IsCAdmissibleOn N (ofSpanning N N le_rfl) S := .rfl
theorem isCAdmissible_iff {N : Digraph V} {S : Set (V × V)} :
    IsCAdmissible N S ↔
      IsAAdmissible N S ∧ ∀ S' : Set (V × V), IsAAdmissible N S' → S.ncard ≤ S'.ncard := .rfl

/-- Every admissible subset on `G` is contained in `G.edgeSet`. -/
theorem IsAdmissibleOn.subset_edgeSet {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)}
    (h : IsAdmissibleOn N G S) : S ⊆ G.edgeSet := h.1
/-- Every `𝒜`-admissible subset on `G` is contained in `G.edgeSet`. -/
theorem IsAAdmissibleOn.subset_edgeSet {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)}
    (h : IsAAdmissibleOn N G S) : S ⊆ G.edgeSet := h.1
/-- Any admissible subset of `G` is `𝒜`-admissible on `G`. -/
theorem IsAdmissibleOn.isAAdmissibleOn {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)}
    (h : IsAdmissibleOn N G S) : IsAAdmissibleOn N G S :=
  ⟨h.1, h.2.1, h.2.2.1, fun u₁ u₂ v h₁ h₂ hne ↦
    (h.2.2.2 u₁ u₂ v h₁ h₂ hne).elim (fun hL ↦ .inl hL.1) (fun hR ↦ .inr hR.1)⟩
/-- Every `ℬ`-admissible subset on `G` is `𝒜`-admissible on `G`. -/
theorem IsBAdmissibleOn.isAAdmissibleOn {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)}
    (h : IsBAdmissibleOn N G S) : IsAAdmissibleOn N G S := h.prop
/-- Every `𝒞`-admissible subset on `G` is `𝒜`-admissible on `G`. -/
theorem IsCAdmissibleOn.isAAdmissibleOn {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)}
    (h : IsCAdmissibleOn N G S) : IsAAdmissibleOn N G S := h.1
/-- Every `𝒞`-admissible subset on `G` is `ℬ`-admissible on `G`. -/
theorem IsCAdmissibleOn.isBAdmissibleOn {N : Digraph V} {G : Subdigraph N} {S : Set (V × V)}
    (h : IsCAdmissibleOn N G S) : IsBAdmissibleOn N G S :=
  ⟨h.1, fun S' hS' hsub ↦ (Set.eq_of_subset_of_ncard_le hsub (h.2 S' hS')
    ((Set.toFinite G.edgeSet).subset h.1.1)).symm.subset⟩

/-- Every admissible subset of `N` is contained in `N.arcSet`. -/
theorem IsAdmissible.subset_arcSet {N : Digraph V} {S : Set (V × V)} (h : IsAdmissible N S) :
    S ⊆ N.arcSet := (isAdmissible_iff.mp h).1
/-- Every `𝒜`-admissible subset of `N` is contained in `N.arcSet`. -/
theorem IsAAdmissible.subset_arcSet {N : Digraph V} {S : Set (V × V)} (h : IsAAdmissible N S) :
    S ⊆ N.arcSet := (isAAdmissible_iff.mp h).1
/-- Any admissible subset of `N` is `𝒜`-admissible in `N`. -/
theorem IsAdmissible.isAAdmissible {N : Digraph V} {S : Set (V × V)}
    (h : IsAdmissible N S) : IsAAdmissible N S := h.isAAdmissibleOn
/-- Every `ℬ`-admissible subset of `N` is `𝒜`-admissible in `N`. -/
theorem IsBAdmissible.isAAdmissible {N : Digraph V} {S : Set (V × V)}
    (h : IsBAdmissible N S) : IsAAdmissible N S := h.prop
/-- Every `𝒞`-admissible subset of `N` is `𝒜`-admissible in `N`. -/
theorem IsCAdmissible.isAAdmissible {N : Digraph V} {S : Set (V × V)}
    (h : IsCAdmissible N S) : IsAAdmissible N S := h.1
/-- Every `𝒞`-admissible subset of `N` is `ℬ`-admissible in `N`. -/
theorem IsCAdmissible.isBAdmissible {N : Digraph V} {S : Set (V × V)}
    (h : IsCAdmissible N S) : IsBAdmissible N S := h.isBAdmissibleOn

/-! ### 2. Support-Network and Support-Tree Bijections -/

omit [Fintype V] in
private lemma mem_pair_iff_of_ncard_eq_two {s : Set V} (hs : s.ncard = 2) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : s = {a, b} := by
  refine Set.eq_of_subset_of_ncard_le (fun z hz ↦ ?_) (by rw [hs, Set.ncard_pair hab])
  obtain ⟨x, y, _, hxy⟩ := (Set.ncard_eq_two (s := s)).mp hs
  have ha' : a ∈ ({x, y} : Set V) := hxy ▸ ha
  have hb' : b ∈ ({x, y} : Set V) := hxy ▸ hb
  have hz' : z ∈ ({x, y} : Set V) := hxy ▸ hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb' hz' ⊢
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> tauto

/-- Characterization of `𝒜`-admissible edge sets as edge-induced spanning support networks of `N`.
-/
theorem IsRootedBinaryPhylogeneticNetwork.isSupportNetwork_edgeInduce_iff {N : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    ((edgeInduce N S).IsSpanning ∧ (edgeInduce N S).spanningCoe ∈ supportNetworks N) ↔
      IsAAdmissible N S := by
  rw [spanningCoe_edgeInduce_of_subset hS, isAAdmissible_iff]
  have hG_adj : ∀ u v : V, (ofArcSet S).Adj u v ↔ (u, v) ∈ S := fun u v ↦ ofArcSet_adj S u v
  have hGN : ofArcSet S ≤ N := fun u v huv ↦ hS ((hG_adj u v).mp huv)
  have hG_out_le : ∀ u : V, (ofArcSet S).outDegree u ≤ N.outDegree u := fun u ↦ outDegree_mono hGN u
  have hG_in_le : ∀ v : V, (ofArcSet S).inDegree v ≤ N.inDegree v := fun v ↦ inDegree_mono hGN v
  constructor
  · rintro ⟨_, hG_mem⟩
    obtain ⟨_, hin0, hroot_out, hleaf_eq, hleaf_in, hint⟩ :=
      hN.isSupportNetwork_iff_degrees.mp (mem_supportNetworks_iff.mp hG_mem)
    refine ⟨hS, fun u v huv hdeg ↦ ?_, fun u v₁ v₂ h₁ h₂ hne ↦ ?_, fun u₁ u₂ v h₁ h₂ hne ↦ ?_⟩
    · rcases hdeg with hu1 | hv1
      · have hpos : 0 < (ofArcSet S).outDegree u := by
          by_cases huρ : u = hN.root
          · subst huρ; rcases Set.mem_insert_iff.mp hroot_out with h1 | h2
            · omega
            · rw [Set.mem_singleton_iff] at h2; omega
          · have huX : u ∉ leafSet N := fun hx ↦ by rw [mem_leafSet_iff.mp hx] at hu1; omega
            have hmem := hint u huX huρ
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        obtain ⟨w, hw⟩ := outDegree_pos_iff.mp hpos
        exact (hG_adj u v).mp ((outNeighbor_eq_of_outDegree_one hu1 (hGN hw) huv) ▸ hw)
      · have hpos : 0 < (ofArcSet S).inDegree v := by
          by_cases hvX : v ∈ leafSet N
          · rw [hleaf_in v hvX]; omega
          · have hvρ : v ≠ hN.root := fun heq ↦ by rw [heq, hN.inDegree_root] at hv1; omega
            have hmem := hint v hvX hvρ
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        obtain ⟨w, hw⟩ := inDegree_pos_iff.mp hpos
        exact (hG_adj u v).mp ((inNeighbor_eq_of_inDegree_one hv1 (hGN hw) huv) ▸ hw)
    · have hu_out2 : N.outDegree u = 2 := by
        have hpair : ({v₁, v₂} : Set V) ⊆ N.outNeighborSet u := fun z hz ↦ by
          rcases hz with rfl | rfl <;> assumption
        have h2 : 2 ≤ N.outDegree u := by
          rw [outDegree_def, ← Set.ncard_pair hne]; exact Set.ncard_le_ncard hpair (Set.toFinite _)
        have := hN.outDegree_le_two u; omega
      have hG_pos : 0 < (ofArcSet S).outDegree u := by
        by_cases huρ : u = hN.root
        · subst huρ; rcases Set.mem_insert_iff.mp hroot_out with h1 | h2
          · omega
          · rw [Set.mem_singleton_iff] at h2; omega
        · have huX : u ∉ leafSet N := fun hx ↦ by rw [mem_leafSet_iff.mp hx] at hu_out2; omega
          have hmem := hint u huX huρ
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      obtain ⟨w, hw⟩ := outDegree_pos_iff.mp hG_pos
      have hw_mem : w ∈ N.outNeighborSet u := hGN hw
      have hpair_eq := mem_pair_iff_of_ncard_eq_two (s := N.outNeighborSet u)
        (by rw [← outDegree_def, hu_out2]) h₁ h₂ hne
      rw [hpair_eq] at hw_mem
      rcases hw_mem with rfl | rfl
      · exact .inl ((hG_adj u w).mp hw)
      · exact .inr ((hG_adj u w).mp hw)
    · have hv_in2 : N.inDegree v = 2 := by
        have hpair : ({u₁, u₂} : Set V) ⊆ N.inNeighborSet v := fun z hz ↦ by
          rcases hz with rfl | rfl <;> assumption
        have h2 : 2 ≤ N.inDegree v := by
          rw [inDegree_def, ← Set.ncard_pair hne]; exact Set.ncard_le_ncard hpair (Set.toFinite _)
        have := hN.inDegree_le_two v; omega
      have hG_pos : 0 < (ofArcSet S).inDegree v := by
        by_cases hvX : v ∈ leafSet N
        · rw [hleaf_in v hvX]; omega
        · have hvρ : v ≠ hN.root := fun heq ↦ by rw [heq, hN.inDegree_root] at hv_in2; omega
          have hmem := hint v hvX hvρ
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      obtain ⟨w, hw⟩ := inDegree_pos_iff.mp hG_pos
      have hw_mem : w ∈ N.inNeighborSet v := hGN hw
      have hpair_eq := mem_pair_iff_of_ncard_eq_two (s := N.inNeighborSet v)
        (by rw [← inDegree_def, hv_in2]) h₁ h₂ hne
      rw [hpair_eq] at hw_mem
      rcases hw_mem with rfl | rfl
      · exact .inl ((hG_adj w v).mp hw)
      · exact .inr ((hG_adj w v).mp hw)
  · rintro ⟨_, hC1, hC2_out, hC2_in⟩
    have hG_out_pos : ∀ u : V, 0 < N.outDegree u → 0 < (ofArcSet S).outDegree u := fun u hu ↦ by
      rcases Nat.lt_trichotomy (N.outDegree u) 1 with h0 | h1 | hgt1
      · omega
      · obtain ⟨v, hv⟩ := outDegree_pos_iff.mp hu
        exact outDegree_pos_iff.mpr ⟨v, (hG_adj u v).mpr (hC1 u v hv (.inl h1))⟩
      · have h2 : N.outDegree u = 2 := by have := hN.outDegree_le_two u; omega
        rw [outDegree_def, Set.ncard_eq_two] at h2; obtain ⟨v₁, v₂, hne, heq⟩ := h2
        have hv₁ : N.Adj u v₁ := by change v₁ ∈ N.outNeighborSet u; rw [heq]; exact .inl rfl
        have hv₂ : N.Adj u v₂ := by change v₂ ∈ N.outNeighborSet u; rw [heq]; exact .inr rfl
        rcases hC2_out u v₁ v₂ hv₁ hv₂ hne with hs₁ | hs₂
        · exact outDegree_pos_iff.mpr ⟨v₁, (hG_adj u v₁).mpr hs₁⟩
        · exact outDegree_pos_iff.mpr ⟨v₂, (hG_adj u v₂).mpr hs₂⟩
    have hG_in_pos : ∀ v : V, 0 < N.inDegree v → 0 < (ofArcSet S).inDegree v := fun v hv ↦ by
      rcases Nat.lt_trichotomy (N.inDegree v) 1 with h0 | h1 | hgt1
      · omega
      · obtain ⟨u, hu⟩ := inDegree_pos_iff.mp hv
        exact inDegree_pos_iff.mpr ⟨u, (hG_adj u v).mpr (hC1 u v hu (.inr h1))⟩
      · have h2 : N.inDegree v = 2 := by have := hN.inDegree_le_two v; omega
        rw [inDegree_def, Set.ncard_eq_two] at h2; obtain ⟨u₁, u₂, hne, heq⟩ := h2
        have hu₁ : N.Adj u₁ v := by change u₁ ∈ N.inNeighborSet v; rw [heq]; exact .inl rfl
        have hu₂ : N.Adj u₂ v := by change u₂ ∈ N.inNeighborSet v; rw [heq]; exact .inr rfl
        rcases hC2_in u₁ u₂ v hu₁ hu₂ hne with hs₁ | hs₂
        · exact inDegree_pos_iff.mpr ⟨u₁, (hG_adj u₁ v).mpr hs₁⟩
        · exact inDegree_pos_iff.mpr ⟨u₂, (hG_adj u₂ v).mpr hs₂⟩
    have hG_in1 : ∀ v : V, N.inDegree v = 1 → (ofArcSet S).inDegree v = 1 :=
      fun v h1 ↦ by have := hG_in_pos v (by omega); have := hG_in_le v; omega
    have hG_out1 : ∀ u : V, N.outDegree u = 1 → (ofArcSet S).outDegree u = 1 :=
      fun u h1 ↦ by have := hG_out_pos u (by omega); have := hG_out_le u; omega
    have hspan : (edgeInduce N S).IsSpanning := by
      rw [isSpanning_edgeInduce_iff]; intro v
      by_cases hvρ : v = hN.root
      · subst hvρ
        have hpos : 0 < N.outDegree hN.root := by rcases hN.outDegree_root with h1 | h2 <;> omega
        obtain ⟨w, hw⟩ := outDegree_pos_iff.mp (hG_out_pos hN.root hpos)
        exact ⟨w, .inl ⟨hGN hw, (hG_adj hN.root w).mp hw⟩⟩
      · have hpos : 0 < N.inDegree v := Nat.pos_of_ne_zero (mt hN.inDegree_eq_zero_iff.mp hvρ)
        obtain ⟨u, hu⟩ := inDegree_pos_iff.mp (hG_in_pos v hpos)
        exact ⟨u, .inr ⟨hGN hu, (hG_adj u v).mp hu⟩⟩
    refine ⟨hspan, mem_supportNetworks_iff.mpr ?_⟩
    rw [hN.isSupportNetwork_iff_degrees]
    refine ⟨hGN, ?_, ?_, ?_, fun x hx ↦ hG_in1 x (hN.inDegree_of_mem_leafSet hx), ?_⟩
    · have := hG_in_le hN.root; rw [hN.inDegree_root] at this; omega
    · rcases hN.outDegree_root with h1 | h2
      · rw [hG_out1 hN.root h1]; simp
      · have := hG_out_pos hN.root (by omega); have := hG_out_le hN.root
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    · ext v; simp only [mem_leafSet_iff]
      refine ⟨fun hv0 ↦ by_contra fun hvpos ↦ ?_, fun hv0 ↦ ?_⟩
      · have := hG_out_pos v (Nat.pos_of_ne_zero hvpos); omega
      · have := hG_out_le v; omega
    · intro v hvX hvρ
      rcases hN.internal_degrees hvX hvρ with ⟨hin1, hout2⟩ | ⟨hin2, hout1⟩
      · have := hG_in1 v hin1; have := hG_out_pos v (by omega); have := hG_out_le v
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega
      · have := hG_out1 v hout1; have := hG_in_pos v (by omega); have := hG_in_le v
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega

/-- Characterization of admissible edge sets as edge-induced spanning support trees of `N`. -/
theorem IsRootedBinaryPhylogeneticNetwork.isSupportTree_edgeInduce_iff {N : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    ((edgeInduce N S).IsSpanning ∧ IsSupportTree N (edgeInduce N S).spanningCoe) ↔
      IsAdmissible N S := by
  have hAA_iff := hN.isSupportNetwork_edgeInduce_iff hS
  rw [spanningCoe_edgeInduce_of_subset hS] at hAA_iff ⊢
  have hG_adj : ∀ u v : V, (ofArcSet S).Adj u v ↔ (u, v) ∈ S := fun u v ↦ ofArcSet_adj S u v
  have hGN : ofArcSet S ≤ N := fun u v huv ↦ hS ((hG_adj u v).mp huv)
  constructor
  · rintro ⟨hspan, hT⟩
    have hG_in_le1 : ∀ v : V, (ofArcSet S).inDegree v ≤ 1 :=
      hT.isRootedTree.isRootedForest.inDegree_le_one
    have hAA : IsAAdmissible N S := by
      rw [← hAA_iff]
      refine ⟨hspan, mem_supportNetworks_iff.mpr ?_⟩
      rw [hN.isSupportNetwork_iff_degrees]
      have hleaf_eq : leafSet (ofArcSet S) = leafSet N := by
        ext v; constructor
        · intro hv
          have hv0 : (ofArcSet S).outDegree v = 0 := mem_leafSet_iff.mp hv
          have hv_sm : v ∈ smoothedSet (ofArcSet S) := by
            rw [mem_smoothedSet_iff, mem_subdivisionSet_iff]; omega
          have hsm_leaf : (⟨v, hv_sm⟩ : smoothedSet (ofArcSet S)) ∈
              leafSet (smoothSimple (ofArcSet S)) := by
            rw [mem_leafSet_iff, outDegree_smoothSimple_of_isRootedTree hT.isRootedTree]; exact hv0
          rw [← hT.image_leafSet]; exact ⟨⟨v, hv_sm⟩, hsm_leaf, rfl⟩
        · intro hv
          have := outDegree_mono hGN v; rw [mem_leafSet_iff.mp hv] at this
          exact mem_leafSet_iff.mpr (by omega)
      have ⟨_, _, _, ⟨ρ_sm, hρ_in0, hρ_out⟩, hint_sm⟩ :=
        isRootedBinaryPhylogeneticTreeOn_iff_isRootedTree.mp hT.isRootedBinaryPhylogeneticTreeOn
      have ⟨_, ⟨r_G, hr_G0, hr_Guniq⟩, _⟩ :=
        isRootedTree_iff_isAcyclic_and_existsUnique_inDegree_zero.mp ⟨⟨hN.root⟩, hT.isRootedTree⟩
      have hroot_eq : r_G = hN.root := by
        have h0 : (ofArcSet S).inDegree hN.root = 0 := by
          have := inDegree_mono hGN hN.root; rw [hN.inDegree_root] at this; omega
        exact (hr_Guniq hN.root h0).symm
      have hρ_G0 : (ofArcSet S).inDegree hN.root = 0 := hroot_eq ▸ hr_G0
      have hρ_sm_eq : ρ_sm.1 = hN.root := by
        have h1 : (ofArcSet S).inDegree ρ_sm.1 = 0 := by
          simpa [inDegree_smoothSimple_of_isRootedTree hT.isRootedTree] using hρ_in0
        exact (hr_Guniq ρ_sm.1 h1).trans hroot_eq
      have hroot_out : (ofArcSet S).outDegree hN.root ∈ ({1, 2} : Set ℕ) := by
        have h2 : (ofArcSet S).outDegree ρ_sm.1 = 1 ∨ (ofArcSet S).outDegree ρ_sm.1 = 2 := by
          simpa [outDegree_smoothSimple_of_isRootedTree hT.isRootedTree] using hρ_out
        rw [hρ_sm_eq] at h2; simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h2
      have hG_in_pos : ∀ v : V, v ≠ hN.root → (ofArcSet S).inDegree v = 1 := fun v hvρ ↦ by
        have hne0 : (ofArcSet S).inDegree v ≠ 0 := fun h0 ↦ hvρ ((hr_Guniq v h0).trans hroot_eq)
        have := hG_in_le1 v; omega
      refine ⟨hGN, hρ_G0, hroot_out, hleaf_eq, fun x hx ↦ hG_in_pos x ?_, fun v hvX hvρ ↦ ?_⟩
      · exact fun heq ↦ hN.root_notMem_leafSet (heq ▸ hx)
      · have hv_in1 := hG_in_pos v hvρ
        by_cases hv_sub : v ∈ subdivisionSet (ofArcSet S)
        · rw [mem_subdivisionSet_iff] at hv_sub
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
          exact .inl ⟨hv_sub.1, hv_sub.2⟩
        · let u : smoothedSet (ofArcSet S) := ⟨v, mem_smoothedSet_iff.mpr hv_sub⟩
          have hu_in_ne0 : (smoothSimple (ofArcSet S)).inDegree u ≠ 0 := by
            rw [inDegree_smoothSimple_of_isRootedTree hT.isRootedTree]
            change (ofArcSet S).inDegree v ≠ 0; omega
          have hu_out2 := hint_sm u hvX hu_in_ne0
          rw [outDegree_smoothSimple_of_isRootedTree hT.isRootedTree] at hu_out2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
          exact .inr (.inl ⟨hv_in1, hu_out2⟩)
    rw [isAAdmissible_iff] at hAA
    refine isAdmissible_iff.mpr ⟨hAA.1, hAA.2.1, hAA.2.2.1, fun u₁ u₂ v h₁ h₂ hne ↦ ?_⟩
    rcases hAA.2.2.2 u₁ u₂ v h₁ h₂ hne with hL | hR
    · refine .inl ⟨hL, fun hR ↦ hne ?_⟩
      exact hT.isRootedTree.isRootedForest.eq_of_adj_right ((hG_adj u₁ v).mpr hL)
        ((hG_adj u₂ v).mpr hR)
    · refine .inr ⟨hR, fun hL ↦ hne ?_⟩
      exact hT.isRootedTree.isRootedForest.eq_of_adj_right ((hG_adj u₁ v).mpr hL)
        ((hG_adj u₂ v).mpr hR)
  · intro hAdm
    have ⟨hspan, hG_mem⟩ := hAA_iff.mpr hAdm.isAAdmissible
    have hG_sup := mem_supportNetworks_iff.mp hG_mem
    obtain ⟨_, hin0, hroot_out, hleaf_eq, _, hint⟩ := hN.isSupportNetwork_iff_degrees.mp hG_sup
    have hG_acyc : (ofArcSet S).IsAcyclic := hN.isAcyclic.anti hGN
    have hAdm' := isAdmissible_iff.mp hAdm
    have hG_in_le1 : ∀ v : V, (ofArcSet S).inDegree v ≤ 1 := fun v ↦ by
      by_contra hgt1
      have hN_in2 : N.inDegree v = 2 := by
        have := inDegree_mono hGN v; have := hN.inDegree_le_two v; omega
      have hG_eq2 : (ofArcSet S).inDegree v = 2 := by have := inDegree_mono hGN v; omega
      rw [inDegree_def, Set.ncard_eq_two] at hN_in2; obtain ⟨u₁, u₂, hne, heq⟩ := hN_in2
      have hcard_eq : (ofArcSet S).inNeighborSet v = N.inNeighborSet v :=
        Set.eq_of_subset_of_ncard_le (fun _ hz ↦ hGN hz)
          (by rw [← inDegree_def, ← inDegree_def, hG_eq2]; exact hN.inDegree_le_two v)
          (Set.toFinite _)
      have hu₁ : N.Adj u₁ v := by change u₁ ∈ N.inNeighborSet v; rw [heq]; exact .inl rfl
      have hu₂ : N.Adj u₂ v := by change u₂ ∈ N.inNeighborSet v; rw [heq]; exact .inr rfl
      have hGu₁ : (u₁, v) ∈ S := (hG_adj u₁ v).mp (by
        change u₁ ∈ (ofArcSet S).inNeighborSet v; rw [hcard_eq]; exact hu₁)
      have hGu₂ : (u₂, v) ∈ S := (hG_adj u₂ v).mp (by
        change u₂ ∈ (ofArcSet S).inNeighborSet v; rw [hcard_eq]; exact hu₂)
      rcases hAdm'.2.2.2 u₁ u₂ v hu₁ hu₂ hne with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn hGu₂
      · exact hn hGu₁
    have hRT : (ofArcSet S).IsRootedTree :=
      (isRootedTree_iff_isAcyclic_and_existsUnique_inDegree_zero.mpr
        ⟨hG_acyc, ⟨hN.root, hin0, fun v hv ↦ (hG_sup.inDegree_eq_zero_iff hN).mp hv⟩,
          hG_in_le1⟩).2
    have hleaf_sm_img : Subtype.val '' leafSet (smoothSimple (ofArcSet S)) = leafSet N := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩
        rw [mem_leafSet_iff, outDegree_smoothSimple_of_isRootedTree hRT] at hu
        rw [← hleaf_eq]; exact mem_leafSet_iff.mpr hu
      · intro hx
        have hx0 : (ofArcSet S).outDegree x = 0 := mem_leafSet_iff.mp (hleaf_eq.symm ▸ hx)
        have hx_sm : x ∈ smoothedSet (ofArcSet S) := by
          rw [mem_smoothedSet_iff, mem_subdivisionSet_iff]; omega
        refine ⟨⟨x, hx_sm⟩, ?_, rfl⟩
        rw [mem_leafSet_iff, outDegree_smoothSimple_of_isRootedTree hRT]; exact hx0
    have hroot_sm : hN.root ∈ smoothedSet (ofArcSet S) := by
      rw [mem_smoothedSet_iff, mem_subdivisionSet_iff]; omega
    have hsm_tree : IsRootedBinaryPhylogeneticTreeOn (smoothSimple (ofArcSet S))
        {u : smoothedSet (ofArcSet S) | u.1 ∈ leafSet N} := by
      rw [isRootedBinaryPhylogeneticTreeOn_iff_isRootedTree]
      have hXne : ({u : smoothedSet (ofArcSet S) | u.1 ∈ leafSet N}).Nonempty := by
        obtain ⟨x, hx⟩ := hN.leafSet_nonempty
        have hx0 : (ofArcSet S).outDegree x = 0 := mem_leafSet_iff.mp (hleaf_eq.symm ▸ hx)
        have hx_sm : x ∈ smoothedSet (ofArcSet S) := by
          rw [mem_smoothedSet_iff, mem_subdivisionSet_iff]; omega
        exact ⟨⟨x, hx_sm⟩, hx⟩
      have hRT_sm : (smoothSimple (ofArcSet S)).IsRootedTree := by
        refine (isRootedTree_iff_isAcyclic_and_existsUnique_inDegree_zero.mpr
          ⟨isAcyclic_smoothSimple hG_acyc, ⟨⟨hN.root, hroot_sm⟩, ?_, ?_⟩, ?_⟩).2
        · change (smoothSimple (ofArcSet S)).inDegree ⟨hN.root, hroot_sm⟩ = 0
          rw [inDegree_smoothSimple_of_isRootedTree hRT]; exact hin0
        · intro u hu; change (smoothSimple (ofArcSet S)).inDegree u = 0 at hu
          rw [inDegree_smoothSimple_of_isRootedTree hRT] at hu
          exact Subtype.ext ((hG_sup.inDegree_eq_zero_iff hN).mp hu)
        · intro u; rw [inDegree_smoothSimple_of_isRootedTree hRT]; exact hG_in_le1 u.1
      have hleaf_sm_eq : leafSet (smoothSimple (ofArcSet S)) =
          {u : smoothedSet (ofArcSet S) | u.1 ∈ leafSet N} := by
        ext u; rw [mem_leafSet_iff, outDegree_smoothSimple_of_isRootedTree hRT, Set.mem_ofPred_eq,
          ← hleaf_eq, mem_leafSet_iff]
      refine ⟨hXne, hRT_sm, hleaf_sm_eq, ⟨⟨hN.root, hroot_sm⟩, ?_, ?_⟩, fun u huX hu0 ↦ ?_⟩
      · rw [inDegree_smoothSimple_of_isRootedTree hRT]; exact hin0
      · rw [outDegree_smoothSimple_of_isRootedTree hRT]
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hroot_out
      · have huρ : u.1 ≠ hN.root := fun heq ↦ hu0 <| by
          rw [inDegree_smoothSimple_of_isRootedTree hRT, heq]; exact hin0
        have hmem := hint u.1 huX huρ
        have hnsub : ¬ ((ofArcSet S).inDegree u.1 = 1 ∧ (ofArcSet S).outDegree u.1 = 1) :=
          mem_subdivisionSet_iff.not.mp (mem_smoothedSet_iff.mp u.2)
        have hle1 := hG_in_le1 u.1
        rw [outDegree_smoothSimple_of_isRootedTree hRT]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        rcases hmem with h11 | h12 | h21
        · exact (hnsub h11).elim
        · exact h12.2
        · omega
    exact ⟨hspan, by rw [isSupportTree_def]; exact ⟨hGN, hRT, hleaf_sm_img, hsm_tree⟩⟩

/-- Every support network `G` of `N` has `G.arcSet` `𝒜`-admissible in `N`. -/
theorem IsSupportNetwork.isAAdmissible_arcSet {N G : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G) :
    IsAAdmissible N G.arcSet := by
  have hsub : G.arcSet ⊆ N.arcSet := fun _ he ↦ hG.le he
  rw [← hN.isSupportNetwork_edgeInduce_iff hsub]
  refine ⟨hG.isSpanning_edgeInduce, ?_⟩
  rw [spanningCoe_edgeInduce_arcSet_of_le hG.le]; exact mem_supportNetworks_iff.mpr hG

/-- Every support tree `T` of `N` has `T.arcSet` admissible in `N`. -/
theorem IsSupportTree.isAdmissible_arcSet {N T : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) (hT : IsSupportTree N T) :
    IsAdmissible N T.arcSet := by
  have hsub : T.arcSet ⊆ N.arcSet := fun _ he ↦ hT.le he
  rw [← hN.isSupportTree_edgeInduce_iff hsub]
  refine ⟨?_, ?_⟩
  · rw [isSpanning_edgeInduce_iff]; intro v
    have ⟨_, ⟨_, _, huniq⟩, _⟩ :=
      isRootedTree_iff_isAcyclic_and_existsUnique_inDegree_zero.mp ⟨⟨hN.root⟩, hT.isRootedTree⟩
    by_cases hv : T.inDegree v = 0
    · obtain ⟨_, _, _, ⟨ρ_sm, hρ0, hρ_out⟩, _⟩ :=
        isRootedBinaryPhylogeneticTreeOn_iff_isRootedTree.mp hT.isRootedBinaryPhylogeneticTreeOn
      have hpos : 0 < T.outDegree v := by
        have hvr : v = ρ_sm.1 := (huniq v hv).trans (huniq ρ_sm.1 (by
          simpa [inDegree_smoothSimple_of_isRootedTree hT.isRootedTree] using hρ0)).symm
        have hout : T.outDegree ρ_sm.1 = 1 ∨ T.outDegree ρ_sm.1 = 2 := by
          simpa [outDegree_smoothSimple_of_isRootedTree hT.isRootedTree] using hρ_out
        rw [hvr]; rcases hout with h1 | h2 <;> omega
      obtain ⟨w, hw⟩ := outDegree_pos_iff.mp hpos; exact ⟨w, .inl ⟨hT.le hw, hw⟩⟩
    · obtain ⟨u, hu⟩ := inDegree_pos_iff.mp (Nat.pos_of_ne_zero hv)
      exact ⟨u, .inr ⟨hT.le hu, hu⟩⟩
  · rw [spanningCoe_edgeInduce_arcSet_of_le hT.le]; exact hT

/-- Equivalence between admissible arc finsets of `N` and support trees `𝒯`. -/
noncomputable def IsRootedBinaryPhylogeneticNetwork.admissibleEquivSupportTrees
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N) :
    {S : Finset (V × V) // IsAdmissible N (S : Set (V × V))} ≃
      {T : Digraph V // T ∈ supportTrees N} where
  toFun S := ⟨ofArcSet (S : Set (V × V)), mem_supportTrees_iff.mpr <| by
    have h := (hN.isSupportTree_edgeInduce_iff S.2.subset_arcSet).mpr S.2
    rw [spanningCoe_edgeInduce_of_subset S.2.subset_arcSet] at h; exact h.2⟩
  invFun T := ⟨arcFinset T.1, by
    rw [coe_arcFinset]; exact (mem_supportTrees_iff.mp T.2).isAdmissible_arcSet hN⟩
  left_inv S := Subtype.ext (arcFinset_ofArcSet S.1)
  right_inv T := Subtype.ext (ofArcSet_coe_arcFinset T.1)
@[simp] theorem IsRootedBinaryPhylogeneticNetwork.admissibleEquivSupportTrees_apply
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (S : {S : Finset (V × V) // IsAdmissible N (S : Set (V × V))}) :
    (hN.admissibleEquivSupportTrees S : Digraph V) = ofArcSet (S : Set (V × V)) := by rfl
@[simp] theorem IsRootedBinaryPhylogeneticNetwork.admissibleEquivSupportTrees_symm_apply
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (T : {T : Digraph V // T ∈ supportTrees N}) :
    (hN.admissibleEquivSupportTrees.symm T : Finset (V × V)) = arcFinset (T : Digraph V) := by rfl

/-- Equivalence between `𝒜`-admissible arc finsets and all support networks `𝒜_N`. -/
noncomputable def IsRootedBinaryPhylogeneticNetwork.aAdmissibleEquivSupportNetworks
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N) :
    {S : Finset (V × V) // IsAAdmissible N (S : Set (V × V))} ≃
      {G : Digraph V // G ∈ supportNetworks N} where
  toFun S := ⟨ofArcSet (S : Set (V × V)), by
    have h := (hN.isSupportNetwork_edgeInduce_iff S.2.subset_arcSet).mpr S.2
    rw [spanningCoe_edgeInduce_of_subset S.2.subset_arcSet] at h; exact h.2⟩
  invFun G := ⟨arcFinset G.1, by
    rw [coe_arcFinset]; exact (mem_supportNetworks_iff.mp G.2).isAAdmissible_arcSet hN⟩
  left_inv S := Subtype.ext (arcFinset_ofArcSet S.1)
  right_inv G := Subtype.ext (ofArcSet_coe_arcFinset G.1)
@[simp] theorem IsRootedBinaryPhylogeneticNetwork.aAdmissibleEquivSupportNetworks_apply
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (S : {S : Finset (V × V) // IsAAdmissible N (S : Set (V × V))}) :
    (hN.aAdmissibleEquivSupportNetworks S : Digraph V) = ofArcSet (S : Set (V × V)) := by rfl
@[simp] theorem IsRootedBinaryPhylogeneticNetwork.aAdmissibleEquivSupportNetworks_symm_apply
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (G : {G : Digraph V // G ∈ supportNetworks N}) :
    (hN.aAdmissibleEquivSupportNetworks.symm G : Finset (V × V)) = arcFinset (G : Digraph V) := by
  rfl

/-- Characterization of `ℬ`-admissible edge sets as minimal support networks `ℬ_N`. -/
theorem IsRootedBinaryPhylogeneticNetwork.isMinimalSupportNetwork_edgeInduce_iff {N : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    ((edgeInduce N S).IsSpanning ∧ (edgeInduce N S).spanningCoe ∈ minimalSupportNetworks N) ↔
      IsBAdmissible N S := by
  have hG_eq : (edgeInduce N S).spanningCoe = ofArcSet S := spanningCoe_edgeInduce_of_subset hS
  have hAA_iff := hN.isSupportNetwork_edgeInduce_iff hS
  rw [isBAdmissible_iff]
  constructor
  · rintro ⟨hspan, hG_min⟩
    obtain ⟨hG_sup, hmin⟩ := mem_minimalSupportNetworks_iff.mp hG_min
    refine ⟨hAA_iff.mp ⟨hspan, mem_supportNetworks_iff.mpr hG_sup⟩, fun S' hS' hle ↦ ?_⟩
    have hS'sub := hS'.subset_arcSet
    have hG' := (hN.isSupportNetwork_edgeInduce_iff hS'sub).mpr hS'
    have hG'le : (edgeInduce N S').spanningCoe ≤ (edgeInduce N S).spanningCoe := fun u v huv ↦ by
      rw [spanningCoe_edgeInduce_of_subset hS'sub, ofArcSet_adj] at huv
      rw [hG_eq, ofArcSet_adj]; exact hle huv
    have hback := hmin (mem_supportNetworks_iff.mp hG'.2) hG'le
    intro e he
    have hadj : (edgeInduce N S).spanningCoe.Adj e.1 e.2 := by rw [hG_eq, ofArcSet_adj]; exact he
    have hadj' := hback hadj
    rwa [spanningCoe_edgeInduce_of_subset hS'sub, ofArcSet_adj] at hadj'
  · rintro ⟨hAA, hmin⟩
    obtain ⟨hspan, hG_mem⟩ := hAA_iff.mpr hAA
    refine ⟨hspan, mem_minimalSupportNetworks_iff.mpr ⟨mem_supportNetworks_iff.mp hG_mem, ?_⟩⟩
    intro G' hG's hle
    have hsub : G'.arcSet ⊆ S := fun e he ↦ by
      have hadj : (edgeInduce N S).spanningCoe.Adj e.1 e.2 := hle he
      rwa [hG_eq, ofArcSet_adj] at hadj
    have hback := hmin (hG's.isAAdmissible_arcSet hN) hsub
    intro u v huv; rw [hG_eq, ofArcSet_adj] at huv; exact hback huv

/-- Characterization of `𝒞`-admissible edge sets as minimum support networks `𝒞_N`. -/
theorem IsRootedBinaryPhylogeneticNetwork.isMinimumSupportNetwork_edgeInduce_iff {N : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    ((edgeInduce N S).IsSpanning ∧ (edgeInduce N S).spanningCoe ∈ minimumSupportNetworks N) ↔
      IsCAdmissible N S := by
  have hG_eq : (edgeInduce N S).spanningCoe = ofArcSet S := spanningCoe_edgeInduce_of_subset hS
  have hG_card : (edgeInduce N S).spanningCoe.arcCount = S.ncard := by
    rw [arcCount_def, hG_eq, arcSet_ofArcSet]
  have hAA_iff := hN.isSupportNetwork_edgeInduce_iff hS
  rw [isCAdmissible_iff]
  constructor
  · rintro ⟨hspan, hG_min⟩
    obtain ⟨hG_sup, hmin⟩ := mem_minimumSupportNetworks_iff.mp hG_min
    refine ⟨hAA_iff.mp ⟨hspan, mem_supportNetworks_iff.mpr hG_sup⟩, fun S' hS' ↦ ?_⟩
    have hS'sub := hS'.subset_arcSet
    have hG' := (hN.isSupportNetwork_edgeInduce_iff hS'sub).mpr hS'
    have hle := hmin _ (mem_supportNetworks_iff.mp hG'.2)
    rw [hG_card, arcCount_def, spanningCoe_edgeInduce_of_subset hS'sub, arcSet_ofArcSet] at hle
    exact hle
  · rintro ⟨hAA, hmin⟩
    obtain ⟨hspan, hG_mem⟩ := hAA_iff.mpr hAA
    refine ⟨hspan, mem_minimumSupportNetworks_iff.mpr ⟨mem_supportNetworks_iff.mp hG_mem, ?_⟩⟩
    intro G' hG's
    have hle := hmin G'.arcSet (hG's.isAAdmissible_arcSet hN)
    rw [← hG_card, ← arcCount_def] at hle; exact hle

/-- Equivalence between `ℬ`-admissible arc finsets and minimal support networks `ℬ_N`. -/
noncomputable def IsRootedBinaryPhylogeneticNetwork.bAdmissibleEquivMinimalSupportNetworks
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N) :
    {S : Finset (V × V) // IsBAdmissible N (S : Set (V × V))} ≃
      {G : Digraph V // G ∈ minimalSupportNetworks N} where
  toFun S := ⟨ofArcSet (S : Set (V × V)), by
    have hsub := S.2.isAAdmissible.subset_arcSet
    have h := (hN.isMinimalSupportNetwork_edgeInduce_iff hsub).mpr S.2
    rw [spanningCoe_edgeInduce_of_subset hsub] at h; exact h.2⟩
  invFun G := ⟨arcFinset G.1, by
    have hG := mem_minimalSupportNetworks_iff.mp G.2
    have hsub : G.1.arcSet ⊆ N.arcSet := fun _ he ↦ hG.prop.le he
    rw [coe_arcFinset, ← hN.isMinimalSupportNetwork_edgeInduce_iff hsub]
    refine ⟨hG.prop.isSpanning_edgeInduce, ?_⟩
    rw [spanningCoe_edgeInduce_arcSet_of_le hG.prop.le]; exact G.2⟩
  left_inv S := Subtype.ext (arcFinset_ofArcSet S.1)
  right_inv G := Subtype.ext (ofArcSet_coe_arcFinset G.1)
@[simp] theorem IsRootedBinaryPhylogeneticNetwork.bAdmissibleEquivMinimalSupportNetworks_apply
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (S : {S : Finset (V × V) // IsBAdmissible N (S : Set (V × V))}) :
    (hN.bAdmissibleEquivMinimalSupportNetworks S : Digraph V) = ofArcSet (S : Set (V × V)) := by
  rfl
@[simp] theorem IsRootedBinaryPhylogeneticNetwork.bAdmissibleEquivMinimalSupportNetworks_symm_apply
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (G : {G : Digraph V // G ∈ minimalSupportNetworks N}) :
    (hN.bAdmissibleEquivMinimalSupportNetworks.symm G : Finset (V × V)) =
      arcFinset (G : Digraph V) := by rfl

/-- Equivalence between `𝒞`-admissible arc finsets and minimum support networks `𝒞_N`. -/
noncomputable def IsRootedBinaryPhylogeneticNetwork.cAdmissibleEquivMinimumSupportNetworks
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N) :
    {S : Finset (V × V) // IsCAdmissible N (S : Set (V × V))} ≃
      {G : Digraph V // G ∈ minimumSupportNetworks N} where
  toFun S := ⟨ofArcSet (S : Set (V × V)), by
    have hsub := S.2.isAAdmissible.subset_arcSet
    have h := (hN.isMinimumSupportNetwork_edgeInduce_iff hsub).mpr S.2
    rw [spanningCoe_edgeInduce_of_subset hsub] at h; exact h.2⟩
  invFun G := ⟨arcFinset G.1, by
    have hG := mem_minimumSupportNetworks_iff.mp G.2
    have hsub : G.1.arcSet ⊆ N.arcSet := fun _ he ↦ hG.1.le he
    rw [coe_arcFinset, ← hN.isMinimumSupportNetwork_edgeInduce_iff hsub]
    refine ⟨hG.1.isSpanning_edgeInduce, ?_⟩
    rw [spanningCoe_edgeInduce_arcSet_of_le hG.1.le]; exact G.2⟩
  left_inv S := Subtype.ext (arcFinset_ofArcSet S.1)
  right_inv G := Subtype.ext (ofArcSet_coe_arcFinset G.1)
@[simp] theorem IsRootedBinaryPhylogeneticNetwork.cAdmissibleEquivMinimumSupportNetworks_apply
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (S : {S : Finset (V × V) // IsCAdmissible N (S : Set (V × V))}) :
    (hN.cAdmissibleEquivMinimumSupportNetworks S : Digraph V) = ofArcSet (S : Set (V × V)) := by
  rfl
@[simp] theorem IsRootedBinaryPhylogeneticNetwork.cAdmissibleEquivMinimumSupportNetworks_symm_apply
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (G : {G : Digraph V // G ∈ minimumSupportNetworks N}) :
    (hN.cAdmissibleEquivMinimumSupportNetworks.symm G : Finset (V × V)) =
      arcFinset (G : Digraph V) := by rfl

/-- If `N` is tree-based, then `𝒞_N = 𝒯` (the minimum support networks are the support trees). -/
theorem IsRootedBinaryPhylogeneticNetwork.minimumSupportNetworks_eq_supportTrees
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N) (hTB : IsTreeBased N) :
    minimumSupportNetworks N = supportTrees N := by
  obtain ⟨T₀, hT₀⟩ := isTreeBased_iff.mp hTB
  have hT₀_arc : T₀.arcCount + 1 = Fintype.card V := hT₀.isRootedTree.arcCount_add_one_eq_card
  have hT₀_sup : IsSupportNetwork N T₀ := by
    have hsub : T₀.arcSet ⊆ N.arcSet := fun _ he ↦ hT₀.le he
    have hmem := ((hN.isSupportNetwork_edgeInduce_iff hsub).mpr
      (hT₀.isAdmissible_arcSet hN).isAAdmissible).2
    rw [spanningCoe_edgeInduce_arcSet_of_le hT₀.le] at hmem; exact mem_supportNetworks_iff.mp hmem
  ext G; rw [mem_minimumSupportNetworks_iff, mem_supportTrees_iff]
  constructor
  · rintro ⟨hGs, hmin⟩
    have hle := hmin T₀ hT₀_sup
    have hret_card := hGs.reticulationCount_add_card_eq_arcCount_add_one hN
    have hret0 : reticulationCount G = 0 := by omega
    have hG_in_le1 : ∀ v : V, G.inDegree v ≤ 1 := by
      obtain ⟨_, hin0, _, _, hleaf_in, hint⟩ := hN.isSupportNetwork_iff_degrees.mp hGs
      intro v; by_cases hvρ : v = hN.root
      · subst hvρ; omega
      · by_cases hvX : v ∈ leafSet N
        · rw [hleaf_in v hvX]
        · have hmem := hint v hvX hvρ
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, h1⟩
          · omega
          · omega
          · have hmem_fin : v ∈ reticulationFinset G :=
              mem_reticulationFinset_iff.mpr (isReticulation_iff.mpr ⟨h2, h1⟩)
            have hempty : reticulationFinset G = ∅ :=
              Finset.card_eq_zero.mp (reticulationCount_def G ▸ hret0)
            rw [hempty] at hmem_fin; simp at hmem_fin
    have hAdm : IsAdmissible N G.arcSet := by
      have hAA := isAAdmissible_iff.mp (hGs.isAAdmissible_arcSet hN)
      refine isAdmissible_iff.mpr ⟨hAA.1, hAA.2.1, hAA.2.2.1, fun u₁ u₂ v h₁ h₂ hne ↦ ?_⟩
      rcases hAA.2.2.2 u₁ u₂ v h₁ h₂ hne with hL | hR
      · refine .inl ⟨hL, fun hR ↦ hne ?_⟩
        have hpair : ({u₁, u₂} : Set V) ⊆ G.inNeighborSet v := fun z hz ↦ by
          rcases hz with rfl | rfl <;> assumption
        have h2 : 2 ≤ G.inDegree v := by
          rw [inDegree_def, ← Set.ncard_pair hne]; exact Set.ncard_le_ncard hpair (Set.toFinite _)
        have := hG_in_le1 v; omega
      · refine .inr ⟨hR, fun hL ↦ hne ?_⟩
        have hpair : ({u₁, u₂} : Set V) ⊆ G.inNeighborSet v := fun z hz ↦ by
          rcases hz with rfl | rfl <;> assumption
        have h2 : 2 ≤ G.inDegree v := by
          rw [inDegree_def, ← Set.ncard_pair hne]; exact Set.ncard_le_ncard hpair (Set.toFinite _)
        have := hG_in_le1 v; omega
    have hT := ((hN.isSupportTree_edgeInduce_iff (fun _ he ↦ hGs.le he)).mpr hAdm).2
    rwa [spanningCoe_edgeInduce_arcSet_of_le hGs.le] at hT
  · intro hT
    have hsub : G.arcSet ⊆ N.arcSet := fun _ he ↦ hT.le he
    have hGs : IsSupportNetwork N G := by
      have hmem := ((hN.isSupportNetwork_edgeInduce_iff hsub).mpr
        (hT.isAdmissible_arcSet hN).isAAdmissible).2
      rw [spanningCoe_edgeInduce_arcSet_of_le hT.le] at hmem; exact mem_supportNetworks_iff.mp hmem
    refine ⟨hGs, fun G' hG' ↦ ?_⟩
    have hG_arc : G.arcCount + 1 = Fintype.card V := hT.isRootedTree.arcCount_add_one_eq_card
    have hG'_arc := hG'.reticulationCount_add_card_eq_arcCount_add_one hN; omega

end Admissibility

end Papers.arxiv_2505_11947
