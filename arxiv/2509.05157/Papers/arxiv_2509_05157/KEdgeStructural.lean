module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.Defs
public import Papers.arxiv_2509_05157.DKLWedge
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Theory of Maximal `k`-Edge-Connected Subgraphs and Multigraph Reduction

This module develops the exact combinatorial theory underlying Section 5.2
(`main.tex`, lines 593–650):

* **Partition structure**: Intersecting `k`-edge-connected vertex subsets have `k`-edge-connected
  union (`isKEdgeConnectedOn_union`), so the maximal `k`-edge-connected subgraphs uniquely
  partition the vertex set (`existsUnique_isMaximalKEdgeConnected_mem`, `maximalKEdgePartition`).
* **Algorithm 3 invariants (`IsKEdgeClosed`)**: Degree-`< k` peeling (`isKEdgeClosed_peel`),
  cut-`< k` splitting (`isKEdgeClosed_split`), certification (`isMaximalKEdgeConnected_of_closed`),
  and the Kawarabayashi–Thorup simple-graph cut-side bound (`simple_cut_side_ge_k_add_one`): in any
  simple graph with minimum degree `≥ k`, both sides of any proper cut of weight `< k` have size
  at least `k + 1`.
* **Multigraph-to-simple-graph reduction (`lemma_reduction`, `main.tex:640–650`)**: Contracting
  pairs of vertices joined by `≥ k` parallel edges (`exists_heavyContracted_multigraph`) and
  replacing each remaining vertex by a `(k + 1)`-clique (`cliqueBlowupGraph`) reduces any
  `n`-vertex, `m`-edge multigraph to an `n'`-vertex, `m'`-edge simple graph with
  `n ≤ n' ≤ (k + 1) * n` and `m' ≤ m + k² * n` preserving the exact partition into maximal
  `k`-edge-connected subgraphs.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.WeightedCut

/-! ### Cross-weight characterizations and partition structure -/

section PartitionStructure

/-- Monotonicity of `crossWeight` in both vertex sets. -/
theorem crossWeight_mono {V : Type*} {W : V → V → ℕ} {P₁ P₂ Q₁ Q₂ : Finset V}
    (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) :
    crossWeight W P₁ Q₁ ≤ crossWeight W P₂ Q₂ := by
  rw [crossWeight_eq_sum, crossWeight_eq_sum]
  calc ∑ u ∈ P₁, ∑ v ∈ Q₁, W u v
      ≤ ∑ u ∈ P₁, ∑ v ∈ Q₂, W u v :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset hQ
    _ ≤ ∑ u ∈ P₂, ∑ v ∈ Q₂, W u v :=
        Finset.sum_le_sum_of_subset hP

/-- Under a contraction `IsContractionOf W π W'`, `crossWeight` between disjoint sets `A, B` in
the quotient equals `crossWeight` between their pullbacks. -/
theorem crossWeight_pullbackCut {V U : Type*} [Fintype V] [DecidableEq U]
    {W : V → V → ℕ} {π : V → U} {W' : U → U → ℕ}
    (hcon : IsContractionOf W π W') {A B : Finset U} (hdisj : Disjoint A B) :
    crossWeight W' A B = crossWeight W (pullbackCut π A) (pullbackCut π B) := by
  classical
  have hfib : ∀ S : Finset U,
      pullbackCut π S = S.biUnion (fun a => Finset.univ.filter fun u => π u = a) := by
    intro S; ext u; simp [mem_pullbackCut]
  have hpw : ∀ S : Finset U,
      (S : Set U).PairwiseDisjoint (fun a => Finset.univ.filter fun u => π u = a) := by
    intro S a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  rw [crossWeight_eq_sum, crossWeight_eq_sum, hfib A, hfib B, Finset.sum_biUnion (hpw A)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hinner :
      ∑ u ∈ Finset.univ.filter (fun u => π u = a),
        ∑ v ∈ B.biUnion (fun b => Finset.univ.filter fun v => π v = b), W u v =
      ∑ b ∈ B, ∑ u ∈ Finset.univ.filter (fun u => π u = a),
        ∑ v ∈ Finset.univ.filter (fun v => π v = b), W u v := by
    simp_rw [Finset.sum_biUnion (hpw B)]
    rw [Finset.sum_comm]
  rw [hinner]
  refine Finset.sum_congr rfl fun b hb => ?_
  exact hcon.offDiag a b (fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb))

/-- The cut weight of `A : Finset S` inside the induced subgraph `inducedWeight W S` equals
`crossWeight W (A.image Subtype.val) (S \ A.image Subtype.val)`. -/
theorem cutWeight_inducedWeight_eq_crossWeight {V : Type*} [DecidableEq V]
    (W : V → V → ℕ) (S : Finset V) (A : Finset S) :
    cutWeight (inducedWeight W S) A =
      crossWeight W (A.image Subtype.val) (S \ A.image Subtype.val) := by
  rw [cutWeight, crossWeight_eq_sum, Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hcomp : S \ A.image Subtype.val = (Finset.univ \ A).image Subtype.val := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxS, hxn⟩
      exact ⟨⟨x, hxS⟩, fun hA => hxn ⟨⟨x, hxS⟩, hA, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hyS⟩, hynA, rfl⟩
      exact ⟨hyS, fun ⟨⟨z, hzS⟩, hzA, hzy⟩ => hynA ((Subtype.ext hzy) ▸ hzA)⟩
  rw [hcomp, Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
  exact Finset.sum_congr rfl fun v _ => inducedWeight_eq W S u v

/-- A vertex subset `S` induces a `k`-edge-connected subgraph iff `S` is nonempty and every
nonempty proper subset `B ⊂ S` has `crossWeight W B (S \ B) ≥ k`. -/
theorem isKEdgeConnectedOn_iff_crossWeight {V : Type*} [DecidableEq V]
    {W : V → V → ℕ} {k : ℕ} {S : Finset V} :
    IsKEdgeConnectedOn W k S ↔
      S.Nonempty ∧ ∀ B : Finset V, B ⊆ S → B.Nonempty → B ≠ S → k ≤ crossWeight W B (S \ B) := by
  rw [isKEdgeConnectedOn_iff]
  refine and_congr_right fun _ => ⟨fun h B hBS hBne hBneS => ?_, fun h A hA => ?_⟩
  · let A : Finset S := Finset.univ.filter fun x : S => x.1 ∈ B
    have hAimg : A.image Subtype.val = B := by
      ext x
      simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hy, hEq⟩ => hEq ▸ hy, fun hx => ⟨⟨x, hBS hx⟩, hx, rfl⟩⟩
    have hAnt : IsNonTrivialCut A := by
      constructor
      · obtain ⟨b, hb⟩ := hBne
        exact ⟨⟨b, hBS hb⟩, by simp [A, hb]⟩
      · intro huniv
        apply hBneS
        rw [← hAimg, huniv]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    have hle := h A hAnt
    rwa [cutWeight_inducedWeight_eq_crossWeight, hAimg] at hle
  · have hsub : A.image Subtype.val ⊆ S := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    have hne : (A.image Subtype.val).Nonempty := hA.1.image Subtype.val
    have hneS : A.image Subtype.val ≠ S := by
      intro hEq
      apply hA.2
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, iff_true]
      have hx' : x ∈ A.image Subtype.val := hEq.symm ▸ hx
      obtain ⟨y, hyA, hyx⟩ := Finset.mem_image.mp hx'
      have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
      exact hy_eq ▸ hyA
    rw [cutWeight_inducedWeight_eq_crossWeight]
    exact h (A.image Subtype.val) hsub hne hneS

/-- Every 1-vertex subset is `k`-edge-connected. -/
theorem isKEdgeConnectedOn_of_card_eq_one {V : Type*} [DecidableEq V]
    (W : V → V → ℕ) (k : ℕ) {S : Finset V} (hS : S.card = 1) :
    IsKEdgeConnectedOn W k S := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
  exact isKEdgeConnectedOn_singleton W k v

/-- Any vertex subset `S` of size `≥ 2` whose induced minimum cut is at least `k` is
`k`-edge-connected. -/
theorem isKEdgeConnectedOn_of_minCut_ge {V : Type*} [DecidableEq V]
    {W : V → V → ℕ} {k : ℕ} {S : Finset V}
    (hS : 2 ≤ S.card) (hmc : k ≤ minCut (inducedWeight W S)) :
    IsKEdgeConnectedOn W k S := by
  refine isKEdgeConnectedOn_iff.mpr ⟨Finset.card_pos.mp (by omega), fun A hA => ?_⟩
  exact hmc.trans (minCut_le_cutWeight (inducedWeight W S) hA)

/-- The union of two intersecting `k`-edge-connected subsets is `k`-edge-connected. -/
theorem isKEdgeConnectedOn_union {V : Type*} [DecidableEq V]
    {W : V → V → ℕ} {k : ℕ} {S₁ S₂ : Finset V}
    (h₁ : IsKEdgeConnectedOn W k S₁) (h₂ : IsKEdgeConnectedOn W k S₂)
    (hint : (S₁ ∩ S₂).Nonempty) :
    IsKEdgeConnectedOn W k (S₁ ∪ S₂) := by
  rw [isKEdgeConnectedOn_iff_crossWeight] at h₁ h₂ ⊢
  refine ⟨h₁.1.mono Finset.subset_union_left, fun B hBsub hBne hBneU => ?_⟩
  let B₁ := B ∩ S₁
  let B₂ := B ∩ S₂
  by_cases h1 : B₁.Nonempty ∧ B₁ ≠ S₁
  · have hle := h₁.2 B₁ Finset.inter_subset_right h1.1 h1.2
    refine hle.trans (crossWeight_mono Finset.inter_subset_left ?_)
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨Finset.mem_union_left S₂ hx.1, fun hxB => hx.2 (Finset.mem_inter.mpr ⟨hxB, hx.1⟩)⟩
  · by_cases h2 : B₂.Nonempty ∧ B₂ ≠ S₂
    · have hle := h₂.2 B₂ Finset.inter_subset_right h2.1 h2.2
      refine hle.trans (crossWeight_mono Finset.inter_subset_left ?_)
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_union_right S₁ hx.1, fun hxB => hx.2 (Finset.mem_inter.mpr ⟨hxB, hx.1⟩)⟩
    · exfalso
      obtain ⟨x, hx⟩ := hint
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      by_cases hxB : x ∈ B
      · have hB1_eq : B₁ = S₁ := by
          by_contra hne
          exact h1 ⟨⟨x, Finset.mem_inter.mpr ⟨hxB, hx1⟩⟩, hne⟩
        have hB2_eq : B₂ = S₂ := by
          by_contra hne
          exact h2 ⟨⟨x, Finset.mem_inter.mpr ⟨hxB, hx2⟩⟩, hne⟩
        apply hBneU
        apply Finset.Subset.antisymm hBsub
        intro y hy
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact (Finset.mem_inter.mp (hB1_eq ▸ hy1)).1
        · exact (Finset.mem_inter.mp (hB2_eq ▸ hy2)).1
      · have hB1_emp : B₁ = ∅ := by
          by_contra hne
          have hEq : B₁ = S₁ := by
            by_contra hneS
            exact h1 ⟨Finset.nonempty_iff_ne_empty.mpr hne, hneS⟩
          exact hxB (Finset.mem_inter.mp (hEq ▸ hx1)).1
        have hB2_emp : B₂ = ∅ := by
          by_contra hne
          have hEq : B₂ = S₂ := by
            by_contra hneS
            exact h2 ⟨Finset.nonempty_iff_ne_empty.mpr hne, hneS⟩
          exact hxB (Finset.mem_inter.mp (hEq ▸ hx2)).1
        obtain ⟨y, hyB⟩ := hBne
        rcases Finset.mem_union.mp (hBsub hyB) with hy1 | hy2
        · have : y ∈ B₁ := Finset.mem_inter.mpr ⟨hyB, hy1⟩
          rw [hB1_emp] at this; exact Finset.notMem_empty y this
        · have : y ∈ B₂ := Finset.mem_inter.mpr ⟨hyB, hy2⟩
          rw [hB2_emp] at this; exact Finset.notMem_empty y this

/-- Every vertex in a finite graph belongs to a unique maximal `k`-edge-connected subgraph. -/
theorem existsUnique_isMaximalKEdgeConnected_mem {V : Type*} [Finite V] [DecidableEq V]
    (W : V → V → ℕ) (k : ℕ) (v : V) :
    ∃! S : Finset V, IsMaximalKEdgeConnected W k S ∧ v ∈ S := by
  classical
  have := Fintype.ofFinite V
  let cands : Finset (Finset V) :=
    Finset.univ.filter fun T => IsKEdgeConnectedOn W k T ∧ v ∈ T
  have hcne : cands.Nonempty :=
    ⟨{v}, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isKEdgeConnectedOn_singleton W k v, Finset.mem_singleton_self v⟩⟩
  obtain ⟨S, hSc, hSmax⟩ := Finset.exists_max_image cands Finset.card hcne
  obtain ⟨hSk, hvS⟩ := (Finset.mem_filter.mp hSc).2
  have hS_isMax : IsMaximalKEdgeConnected W k S := by
    refine isMaximalKEdgeConnected_iff.mpr ⟨hSk, fun T hTk hST => ?_⟩
    have hTc : T ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTk, hST hvS⟩
    have hcard : T.card ≤ S.card := hSmax T hTc
    exact (Finset.eq_of_subset_of_card_le hST hcard).ge
  refine ⟨S, ⟨hS_isMax, hvS⟩, fun T ⟨hTmax, hvT⟩ => ?_⟩
  have hTmax' := isMaximalKEdgeConnected_iff.mp hTmax
  have hSmax' := isMaximalKEdgeConnected_iff.mp hS_isMax
  have hU : IsKEdgeConnectedOn W k (T ∪ S) :=
    isKEdgeConnectedOn_union hTmax'.1 hSk ⟨v, Finset.mem_inter.mpr ⟨hvT, hvS⟩⟩
  have hTS : T ∪ S ⊆ T := hTmax'.2 hU Finset.subset_union_left
  have hST : T ∪ S ⊆ S := hSmax'.2 hU Finset.subset_union_right
  exact Finset.Subset.antisymm (Finset.subset_union_left.trans hST)
    (Finset.subset_union_right.trans hTS)

/-- The canonical partition of `V` into the vertex sets of the maximal `k`-edge-connected
subgraphs of `W`. -/
noncomputable def maximalKEdgePartition {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) (k : ℕ) : Finset (Finset V) :=
  @Finset.filter _ (IsMaximalKEdgeConnected W k) (Classical.decPred _) Finset.univ

/-- Membership in `maximalKEdgePartition W k` is equivalent to `IsMaximalKEdgeConnected W k`. -/
theorem mem_maximalKEdgePartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} {k : ℕ} {S : Finset V} :
    S ∈ maximalKEdgePartition W k ↔ IsMaximalKEdgeConnected W k S := by
  classical
  simp [maximalKEdgePartition]

/-- Distinct maximal `k`-edge-connected subgraphs are vertex-disjoint. -/
theorem maximalKEdgePartition_pairwiseDisjoint {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) (k : ℕ) :
    (maximalKEdgePartition W k : Set (Finset V)).PairwiseDisjoint id := by
  intro S₁ h₁ S₂ h₂ hne
  change Disjoint S₁ S₂
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have hm₁ := mem_maximalKEdgePartition_iff.mp h₁
  have hm₂ := mem_maximalKEdgePartition_iff.mp h₂
  obtain ⟨S, _, huniq⟩ := existsUnique_isMaximalKEdgeConnected_mem W k v
  exact hne ((huniq S₁ ⟨hm₁, hv₁⟩).trans (huniq S₂ ⟨hm₂, hv₂⟩).symm)

/-- The maximal `k`-edge-connected subgraphs cover all of `V`. -/
theorem maximalKEdgePartition_biUnion_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) (k : ℕ) :
    (maximalKEdgePartition W k).biUnion id = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, mem_maximalKEdgePartition_iff]
  obtain ⟨S, hS, _⟩ := existsUnique_isMaximalKEdgeConnected_mem W k v
  exact ⟨S, hS⟩

/-- Any covering family of maximal `k`-edge-connected subgraphs equals
`maximalKEdgePartition W k`. -/
theorem eq_maximalKEdgePartition_of_cover {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} {k : ℕ} {P : Finset (Finset V)}
    (hmax : ∀ S ∈ P, IsMaximalKEdgeConnected W k S)
    (hcov : P.biUnion id = Finset.univ) :
    P = maximalKEdgePartition W k := by
  ext S
  rw [mem_maximalKEdgePartition_iff]
  constructor
  · exact hmax S
  · intro hS
    obtain ⟨v, hvS⟩ := (isKEdgeConnectedOn_iff.mp (isMaximalKEdgeConnected_iff.mp hS).1).1
    have hv : v ∈ P.biUnion id := hcov ▸ Finset.mem_univ v
    obtain ⟨T, hTP, hvT⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, _, huniq⟩ := existsUnique_isMaximalKEdgeConnected_mem W k v
    have hEq : S = T := (huniq S ⟨hS, hvS⟩).trans (huniq T ⟨hmax T hTP, hvT⟩).symm
    exact hEq ▸ hTP

end PartitionStructure

/-! ### Hereditary invariants and Kawarabayashi–Thorup cut-side bound -/

section AlgorithmInvariants

/-- A vertex subset `S` is **`k`-edge-closed** in `W` if every `k`-edge-connected subset `T` of
`W` that meets `S` is contained in `S` (equivalently, `S` is a union of maximal
`k`-edge-connected subgraphs). -/
def IsKEdgeClosed {V : Type*} [DecidableEq V] (W : V → V → ℕ) (k : ℕ) (S : Finset V) : Prop :=
  ∀ T : Finset V, IsKEdgeConnectedOn W k T → (T ∩ S).Nonempty → T ⊆ S

/-- The full vertex set is always `k`-edge-closed. -/
theorem isKEdgeClosed_univ {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℕ) (k : ℕ) :
    IsKEdgeClosed W k Finset.univ :=
  fun _ _ _ => Finset.subset_univ _

/-- Splitting a `k`-edge-closed set `S` across any cut `(A, S \ A)` of weight `< k` produces
two `k`-edge-closed subsets `A` and `S \ A`. -/
theorem isKEdgeClosed_split {V : Type*} [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {k : ℕ} {S A : Finset V}
    (hS : IsKEdgeClosed W k S) (hAS : A ⊆ S) (hcut : crossWeight W A (S \ A) < k) :
    IsKEdgeClosed W k A ∧ IsKEdgeClosed W k (S \ A) := by
  constructor
  · intro T hTk hTA
    have hTS : T ⊆ S := hS T hTk (hTA.mono (Finset.inter_subset_inter_left hAS))
    by_contra hnot
    have hBneS : T ∩ A ≠ T := fun hEq => hnot (hEq ▸ Finset.inter_subset_right)
    have hge := (isKEdgeConnectedOn_iff_crossWeight.mp hTk).2 (T ∩ A) Finset.inter_subset_left
      hTA hBneS
    have hle : crossWeight W (T ∩ A) (T \ (T ∩ A)) ≤ crossWeight W A (S \ A) := by
      refine crossWeight_mono Finset.inter_subset_right fun x hx => ?_
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hTS hx.1, fun hxA => hx.2 (Finset.mem_inter.mpr ⟨hx.1, hxA⟩)⟩
    omega
  · intro T hTk hTB
    have hTS : T ⊆ S := hS T hTk (hTB.mono (Finset.inter_subset_inter_left Finset.sdiff_subset))
    by_contra hnot
    have hBneS : T ∩ (S \ A) ≠ T := fun hEq => hnot (hEq ▸ Finset.inter_subset_right)
    have hge := (isKEdgeConnectedOn_iff_crossWeight.mp hTk).2 (T ∩ (S \ A))
      Finset.inter_subset_left hTB hBneS
    have hle : crossWeight W (T ∩ (S \ A)) (T \ (T ∩ (S \ A))) ≤ crossWeight W (S \ A) A := by
      refine crossWeight_mono Finset.inter_subset_right fun x hx => ?_
      rw [Finset.mem_sdiff] at hx
      by_contra hxnA
      exact hx.2 (Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨hTS hx.1, hxnA⟩⟩)
    rw [crossWeight_comm hW (S \ A) A] at hle
    omega

/-- Peeling a vertex `v ∈ S` with induced degree `< k` in a `k`-edge-closed set `S` certifies
`{v}` as a maximal `k`-edge-connected subgraph and leaves `S.erase v` `k`-edge-closed. -/
theorem isKEdgeClosed_peel {V : Type*} [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {k : ℕ} {S : Finset V} {v : V}
    (hS : IsKEdgeClosed W k S) (hvS : v ∈ S) (hdeg : crossWeight W {v} (S \ {v}) < k) :
    IsMaximalKEdgeConnected W k {v} ∧ IsKEdgeClosed W k (S.erase v) := by
  obtain ⟨hv_cl, her_cl⟩ :=
    isKEdgeClosed_split hW hS (Finset.singleton_subset_iff.mpr hvS) hdeg
  have her_eq : S \ {v} = S.erase v := by ext x; simp [and_comm]
  rw [her_eq] at her_cl
  refine ⟨isMaximalKEdgeConnected_iff.mpr
    ⟨isKEdgeConnectedOn_singleton W k v, fun T hTk hsub => ?_⟩, her_cl⟩
  exact hv_cl T hTk ⟨v, Finset.mem_inter.mpr ⟨hsub (Finset.mem_singleton_self v),
    Finset.mem_singleton_self v⟩⟩

/-- A `k`-edge-closed subset `S` that is itself `k`-edge-connected is maximal. -/
theorem isMaximalKEdgeConnected_of_closed {V : Type*} [DecidableEq V]
    {W : V → V → ℕ} {k : ℕ} {S : Finset V}
    (hcl : IsKEdgeClosed W k S) (hconn : IsKEdgeConnectedOn W k S) :
    IsMaximalKEdgeConnected W k S := by
  refine isMaximalKEdgeConnected_iff.mpr ⟨hconn, fun T hTk hST => ?_⟩
  obtain ⟨v, hvS⟩ := (isKEdgeConnectedOn_iff.mp hconn).1
  exact hcl T hTk ⟨v, Finset.mem_inter.mpr ⟨hST hvS, hvS⟩⟩

/-- Induced vertex degree `rowDeg (inducedWeight W S) ⟨v, hv⟩` equals
`crossWeight W {v} (S \ {v})`. -/
theorem rowDeg_inducedWeight_eq_crossWeight {V : Type*} [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {S : Finset V} {v : V} (hv : v ∈ S) :
    rowDeg (inducedWeight W S) ⟨v, hv⟩ = crossWeight W {v} (S \ {v}) := by
  rw [← cutWeight_singleton (isMultigraph_inducedWeight hW S) ⟨v, hv⟩,
    cutWeight_inducedWeight_eq_crossWeight]
  simp

/-- **Kawarabayashi–Thorup simple-graph cut-side lower bound (`main.tex:600`)**:
In a simple graph `G`, if every vertex of `S` has degree at least `k` inside `G[S]`, then any
nonempty subset `A ⊆ S` with cut weight `< k` inside `G[S]` has cardinality at least `k + 1`. -/
theorem simple_cut_side_ge_k_add_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S A : Finset V} {k : ℕ}
    (hmin : ∀ v ∈ S, k ≤ crossWeight (adjWeight G) {v} (S \ {v}))
    (hAS : A ⊆ S) (hAne : A.Nonempty) (hcut : crossWeight (adjWeight G) A (S \ A) < k) :
    k + 1 ≤ A.card := by
  by_contra hlt
  have hle_k : A.card ≤ k := by omega
  have hpos : 1 ≤ A.card := Finset.card_pos.mpr hAne
  have hrow_ge : ∀ u ∈ A, k + 1 - A.card ≤ ∑ v ∈ S \ A, adjWeight G u v := by
    intro u huA
    have huS : u ∈ S := hAS huA
    have hdeg := hmin u huS
    rw [crossWeight_singleton_left] at hdeg
    have hsplit : S \ {u} = (A.erase u) ∪ (S \ A) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨hxS, hxu⟩
        by_cases hxA : x ∈ A
        · exact Or.inl ⟨hxu, hxA⟩
        · exact Or.inr ⟨hxS, hxA⟩
      · rintro (⟨hxu, hxA⟩ | ⟨hxS, hxA⟩)
        · exact ⟨hAS hxA, hxu⟩
        · exact ⟨hxS, fun h => hxA (h ▸ huA)⟩
    have hdisj : Disjoint (A.erase u) (S \ A) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_erase.mp hx1).2
    rw [hsplit, Finset.sum_union hdisj] at hdeg
    have hin : ∑ v ∈ A.erase u, adjWeight G u v ≤ A.card - 1 := by
      calc ∑ v ∈ A.erase u, adjWeight G u v
          ≤ ∑ _v ∈ A.erase u, 1 := Finset.sum_le_sum fun v _ => by
            by_cases h : G.Adj u v
            · rw [adjWeight_of_adj h]
            · rw [adjWeight_of_not_adj h]; exact Nat.zero_le 1
        _ = (A.erase u).card := by simp
        _ = A.card - 1 := Finset.card_erase_of_mem huA
    omega
  have hsum : A.card * (k + 1 - A.card) ≤ crossWeight (adjWeight G) A (S \ A) := by
    rw [crossWeight_eq_sum]
    calc A.card * (k + 1 - A.card) = ∑ _u ∈ A, (k + 1 - A.card) := by simp
      _ ≤ ∑ u ∈ A, ∑ v ∈ S \ A, adjWeight G u v := Finset.sum_le_sum hrow_ge
  have hquad : k ≤ A.card * (k + 1 - A.card) := by
    zify [show A.card ≤ k + 1 by omega]
    nlinarith
  omega

/-- Symmetric version of `simple_cut_side_ge_k_add_one`: both sides of any proper cut of weight
`< k` inside a simple subgraph `G[S]` of minimum degree `≥ k` have size at least `k + 1`. -/
theorem simple_cut_both_sides_ge_k_add_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S A : Finset V} {k : ℕ}
    (hmin : ∀ v ∈ S, k ≤ crossWeight (adjWeight G) {v} (S \ {v}))
    (hAS : A ⊆ S) (hAne : A.Nonempty) (hAneS : A ≠ S)
    (hcut : crossWeight (adjWeight G) A (S \ A) < k) :
    k + 1 ≤ A.card ∧ k + 1 ≤ (S \ A).card := by
  refine ⟨simple_cut_side_ge_k_add_one hmin hAS hAne hcut, ?_⟩
  have hBne : (S \ A).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hAneS (Finset.Subset.antisymm hAS hsub)
  have hBcut : crossWeight (adjWeight G) (S \ A) (S \ (S \ A)) < k := by
    have hs : S \ (S \ A) = A := Finset.sdiff_sdiff_eq_self hAS
    rw [hs, crossWeight_comm (isMultigraph_adjWeight G)]
    exact hcut
  exact simple_cut_side_ge_k_add_one hmin Finset.sdiff_subset hBne hBcut

end AlgorithmInvariants

/-! ### Multigraph-to-simple-graph reduction (`lemma:reduction`, `main.tex:640–650`) -/

section MultigraphReduction

/-- Two distinct vertices joined by at least `k` parallel edges form a `k`-edge-connected pair. -/
theorem isKEdgeConnectedOn_pair_of_weight_ge {V : Type*} [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {k : ℕ} {u v : V} (huv : u ≠ v) (hge : k ≤ W u v) :
    IsKEdgeConnectedOn W k {u, v} := by
  rw [isKEdgeConnectedOn_iff_crossWeight]
  refine ⟨⟨u, Finset.mem_insert_self u {v}⟩, fun B hBsub hBne hBneP => ?_⟩
  have hB_cases : B = {u} ∨ B = {v} := by
    have hcard : B.card < ({u, v} : Finset V).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, hBneP⟩)
    rw [Finset.card_pair huv] at hcard
    have h1 : B.card = 1 := by
      have := Finset.card_pos.mpr hBne; omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    rcases Finset.mem_insert.mp (hBsub (Finset.mem_singleton_self x)) with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (by rw [Finset.mem_singleton.mp hx])
  rcases hB_cases with rfl | rfl
  · have hs : ({u, v} : Finset V) \ {u} = {v} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hxu⟩
        · exact absurd rfl hxu
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Ne.symm huv⟩
    rw [hs, crossWeight_singleton]; exact hge
  · have hs : ({u, v} : Finset V) \ {v} = {u} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hxv⟩
        · rfl
        · exact absurd rfl hxv
      · rintro rfl; exact ⟨Or.inl rfl, huv⟩
    rw [hs, crossWeight_singleton, hW.1]; exact hge

/-- Contraction of a multigraph never increases `totalDoubledWeight`. -/
theorem totalDoubledWeight_contractBy_le {V U : Type*} [Fintype V] [Fintype U] [DecidableEq U]
    (W : V → V → ℕ) (π : V → U) :
    totalDoubledWeight (contractBy W π) ≤ totalDoubledWeight W := by
  classical
  have hrow : ∀ a : U,
      rowDeg (contractBy W π) a ≤
        ∑ u ∈ Finset.univ.filter (fun x => π x = a), rowDeg W u := by
    intro a
    unfold rowDeg
    calc ∑ b : U, contractBy W π a b
        = ∑ b ∈ Finset.univ.erase a,
            ∑ u ∈ Finset.univ.filter (fun x => π x = a),
              ∑ v ∈ Finset.univ.filter (fun y => π y = b), W u v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), contractBy_self, zero_add]
          exact Finset.sum_congr rfl fun b hb =>
            contractBy_of_ne W π (Ne.symm (Finset.ne_of_mem_erase hb))
      _ = ∑ u ∈ Finset.univ.filter (fun x => π x = a),
            ∑ b ∈ Finset.univ.erase a,
              ∑ v ∈ Finset.univ.filter (fun y => π y = b), W u v := by
          rw [Finset.sum_comm]
      _ ≤ ∑ u ∈ Finset.univ.filter (fun x => π x = a), ∑ v : V, W u v := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hpw : ((Finset.univ.erase a : Finset U) : Set U).PairwiseDisjoint
              (fun b => Finset.univ.filter fun y => π y = b) := by
            intro b₁ _ b₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro y h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [← Finset.sum_biUnion hpw]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  unfold totalDoubledWeight
  calc ∑ a : U, rowDeg (contractBy W π) a
      ≤ ∑ a : U, ∑ u ∈ Finset.univ.filter (fun x => π x = a), rowDeg W u :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = ∑ u : V, rowDeg W u := by
        have hpw : ((Finset.univ : Finset U) : Set U).PairwiseDisjoint
            (fun a => Finset.univ.filter fun x => π x = a) := by
          intro a _ b _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.sum_biUnion hpw]
        congr 1; ext x; simp

/-- Contracting one heavy pair `(u, v)` with `W u v ≥ k` preserves the exact partition into
maximal `k`-edge-connected subgraphs via `pullbackCut`. -/
private theorem contract_heavy_pair_step {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {k : ℕ} {u v : V} (huv : u ≠ v) (hge : k ≤ W u v) :
    let U := { x : V // x ≠ v }
    let π : V → U := fun x => if h : x = v then ⟨u, huv⟩ else ⟨x, h⟩
    let W' := contractBy W π
    Fintype.card U + 1 = Fintype.card V ∧
    Function.Surjective π ∧
    IsMultigraph W' ∧
    totalDoubledWeight W' ≤ totalDoubledWeight W ∧
    maximalKEdgePartition W k = (maximalKEdgePartition W' k).image (pullbackCut π) := by
  classical
  intro U π W'
  have hUcard : Fintype.card U + 1 = Fintype.card V := by
    rw [Fintype.card_subtype]
    have hf : (Finset.univ.filter fun x : V => x ≠ v) = Finset.univ.erase v := by
      ext x; simp
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hπ_surj : Function.Surjective π := fun ⟨x, hx⟩ => ⟨x, by simp [π, hx]⟩
  have hcon : IsContractionOf W π W' := contractBy_isContractionOf hW hπ_surj
  have hpb_inj : Function.Injective (pullbackCut π) := by
    intro A B hAB
    ext a
    obtain ⟨x, rfl⟩ := hπ_surj a
    have := Finset.ext_iff.mp hAB x
    simpa [mem_pullbackCut] using this
  have hpb_sdiff : ∀ A B : Finset U, pullbackCut π (A \ B) = pullbackCut π A \ pullbackCut π B := by
    intro A B; ext x; simp [mem_pullbackCut]
  have hpb_sub : ∀ {A B : Finset U}, A ⊆ B ↔ pullbackCut π A ⊆ pullbackCut π B := by
    intro A B
    constructor
    · intro h x hx; rw [mem_pullbackCut] at hx ⊢; exact h hx
    · intro h a ha
      obtain ⟨x, rfl⟩ := hπ_surj a
      have hx : x ∈ pullbackCut π A := by rwa [mem_pullbackCut]
      exact (mem_pullbackCut π B x).mp (h hx)
  have hpb_ne : ∀ A : Finset U, (pullbackCut π A).Nonempty ↔ A.Nonempty := by
    intro A
    constructor
    · rintro ⟨x, hx⟩; exact ⟨π x, (mem_pullbackCut π A x).mp hx⟩
    · rintro ⟨a, ha⟩; obtain ⟨x, rfl⟩ := hπ_surj a; exact ⟨x, (mem_pullbackCut π A x).mpr ha⟩
  have hsat : ∀ S : Finset V, (u ∈ S ↔ v ∈ S) → pullbackCut π (S.image π) = S := by
    intro S hiff
    ext x
    simp only [mem_pullbackCut, Finset.mem_image]
    constructor
    · rintro ⟨y, hyS, hyx⟩
      by_cases hxv : x = v
      · by_cases hyv : y = v
        · exact (hxv.trans hyv.symm) ▸ hyS
        · have hyx' : (⟨y, hyv⟩ : U) = ⟨u, huv⟩ := by
            dsimp only [π] at hyx
            rwa [dite_eq_right_of_eq_false (eq_false hyv),
              dite_eq_left_of_eq_true (eq_true hxv)] at hyx
          have hyu : y = u := congrArg Subtype.val hyx'
          exact hxv.symm ▸ hiff.mp (hyu ▸ hyS)
      · by_cases hyv : y = v
        · have hyx' : (⟨u, huv⟩ : U) = ⟨x, hxv⟩ := by
            dsimp only [π] at hyx
            rwa [dite_eq_left_of_eq_true (eq_true hyv),
              dite_eq_right_of_eq_false (eq_false hxv)] at hyx
          have hux : u = x := congrArg Subtype.val hyx'
          exact hux ▸ hiff.mpr (hyv ▸ hyS)
        · have hyx' : (⟨y, hyv⟩ : U) = ⟨x, hxv⟩ := by
            dsimp only [π] at hyx
            rwa [dite_eq_right_of_eq_false (eq_false hyv),
              dite_eq_right_of_eq_false (eq_false hxv)] at hyx
          have hyx'' : y = x := congrArg Subtype.val hyx'
          exact hyx'' ▸ hyS
    · intro hxS; exact ⟨x, hxS, rfl⟩
  have hfwd : ∀ S' : Finset U,
      IsKEdgeConnectedOn W' k S' → IsKEdgeConnectedOn W k (pullbackCut π S') := by
    intro S' hS'
    rw [isKEdgeConnectedOn_iff_crossWeight] at hS' ⊢
    refine ⟨(hpb_ne S').mpr hS'.1, fun B hBsub hBne hBneP => ?_⟩
    by_cases huv_same : u ∈ B ↔ v ∈ B
    · let B' := B.image π
      have hBpb : pullbackCut π B' = B := hsat B huv_same
      have hB'sub : B' ⊆ S' := hpb_sub.mpr (hBpb.symm ▸ hBsub)
      have hB'ne : B'.Nonempty := (hpb_ne B').mp (hBpb.symm ▸ hBne)
      have hB'neS : B' ≠ S' := fun hEq => hBneP (by rw [← hBpb, hEq])
      have hge := hS'.2 B' hB'sub hB'ne hB'neS
      rwa [crossWeight_pullbackCut hcon Finset.disjoint_sdiff, hpb_sdiff, hBpb] at hge
    · have huv_in : u ∈ pullbackCut π S' ∧ v ∈ pullbackCut π S' := by
        have hπuv : π u = π v := by simp [π, huv]
        by_cases huB : u ∈ B
        · have huP : u ∈ pullbackCut π S' := hBsub huB
          exact ⟨huP, by rw [mem_pullbackCut, ← hπuv]; exact (mem_pullbackCut π S' u).mp huP⟩
        · have hvB : v ∈ B := by tauto
          have hvP : v ∈ pullbackCut π S' := hBsub hvB
          exact ⟨by rw [mem_pullbackCut, hπuv]; exact (mem_pullbackCut π S' v).mp hvP, hvP⟩
      by_cases huB : u ∈ B
      · have hvNB : v ∈ pullbackCut π S' \ B :=
          Finset.mem_sdiff.mpr ⟨huv_in.2, fun hvB => huv_same (iff_of_true huB hvB)⟩
        exact hge.trans (by
          rw [← crossWeight_singleton W u v]
          exact crossWeight_mono (Finset.singleton_subset_iff.mpr huB)
            (Finset.singleton_subset_iff.mpr hvNB))
      · have hvB : v ∈ B := by tauto
        have huNB : u ∈ pullbackCut π S' \ B := Finset.mem_sdiff.mpr ⟨huv_in.1, huB⟩
        exact hge.trans (by
          rw [hW.1, ← crossWeight_singleton W v u]
          exact crossWeight_mono (Finset.singleton_subset_iff.mpr hvB)
            (Finset.singleton_subset_iff.mpr huNB))
  have hbwd : ∀ S' : Finset U,
      IsKEdgeConnectedOn W k (pullbackCut π S') → IsKEdgeConnectedOn W' k S' := by
    intro S' hS
    rw [isKEdgeConnectedOn_iff_crossWeight] at hS ⊢
    refine ⟨(hpb_ne S').mp hS.1, fun B' hB'sub hB'ne hB'neS => ?_⟩
    rw [crossWeight_pullbackCut hcon Finset.disjoint_sdiff, hpb_sdiff]
    exact hS.2 (pullbackCut π B') (hpb_sub.mp hB'sub) ((hpb_ne B').mpr hB'ne)
      (fun hEq => hB'neS (hpb_inj hEq))
  have hmax_sat : ∀ S : Finset V, IsMaximalKEdgeConnected W k S → (u ∈ S ↔ v ∈ S) := by
    intro S hS
    have hS' := isMaximalKEdgeConnected_iff.mp hS
    have hpair := isKEdgeConnectedOn_pair_of_weight_ge hW huv hge
    constructor
    · intro huS
      have hU := isKEdgeConnectedOn_union hS'.1 hpair
        ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_insert_self u {v}⟩⟩
      exact hS'.2 hU Finset.subset_union_left
        (Finset.mem_union_right S (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    · intro hvS
      have hU := isKEdgeConnectedOn_union hS'.1 hpair
        ⟨v, Finset.mem_inter.mpr ⟨hvS, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩⟩
      exact hS'.2 hU Finset.subset_union_left
        (Finset.mem_union_right S (Finset.mem_insert_self u {v}))
  refine ⟨hUcard, hπ_surj, hcon.multigraph, totalDoubledWeight_contractBy_le W π, ?_⟩
  ext S
  simp only [mem_maximalKEdgePartition_iff, Finset.mem_image]
  constructor
  · intro hS
    have hSm := isMaximalKEdgeConnected_iff.mp hS
    let S' := S.image π
    have hSpb : pullbackCut π S' = S := hsat S (hmax_sat S hS)
    refine ⟨S', isMaximalKEdgeConnected_iff.mpr
      ⟨hbwd S' (hSpb.symm ▸ hSm.1), fun T' hT' hST' => ?_⟩, hSpb⟩
    have hTpb : pullbackCut π T' ⊆ pullbackCut π S' := by
      rw [hSpb]; exact hSm.2 (hfwd T' hT') (hSpb ▸ hpb_sub.mp hST')
    exact hpb_sub.mpr hTpb
  · rintro ⟨S', hS', rfl⟩
    have hS'm := isMaximalKEdgeConnected_iff.mp hS'
    refine isMaximalKEdgeConnected_iff.mpr ⟨hfwd S' hS'm.1, fun T hTk hST => ?_⟩
    obtain ⟨v₀, hv₀⟩ := (hpb_ne S').mpr (isKEdgeConnectedOn_iff.mp hS'm.1).1
    obtain ⟨M, ⟨hMmax, hv₀M⟩, _⟩ := existsUnique_isMaximalKEdgeConnected_mem W k v₀
    have hMm := isMaximalKEdgeConnected_iff.mp hMmax
    have hTM : T ⊆ M := by
      have hU := isKEdgeConnectedOn_union hTk hMm.1
        ⟨v₀, Finset.mem_inter.mpr ⟨hST hv₀, hv₀M⟩⟩
      exact Finset.subset_union_left.trans (hMm.2 hU Finset.subset_union_right)
    let M' := M.image π
    have hMpb : pullbackCut π M' = M := hsat M (hmax_sat M hMmax)
    have hM'k : IsKEdgeConnectedOn W' k M' := hbwd M' (hMpb.symm ▸ hMm.1)
    have hS'M' : S' ⊆ M' := hpb_sub.mpr (hMpb.symm ▸ (hST.trans hTM))
    have hM'S' : M' ⊆ S' := hS'm.2 hM'k hS'M'
    exact hTM.trans (hMpb ▸ hpb_sub.mp hM'S')

/-- Repeatedly contracting pairs of vertices connected by at least `k` parallel edges produces a
quotient multigraph `W_red` on `Fin u` (`u ≤ Fintype.card V`) with all edge multiplicities `< k`,
no increase in total weight, and the exact same maximal `k`-edge-connected subgraphs via
`pullbackCut π`. -/
theorem exists_heavyContracted_multigraph.{u_v} {V : Type u_v} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (u : ℕ) (π : V → Fin u) (W_red : Fin u → Fin u → ℕ),
      u ≤ Fintype.card V ∧
      Function.Surjective π ∧
      IsMultigraph W_red ∧
      totalDoubledWeight W_red ≤ totalDoubledWeight W ∧
      (∀ a b : Fin u, W_red a b < k) ∧
      maximalKEdgePartition W k = (maximalKEdgePartition W_red k).image (pullbackCut π) := by
  suffices h : ∀ n : ℕ, ∀ {V' : Type u_v} [Fintype V'] [DecidableEq V'],
      Fintype.card V' = n → ∀ {W' : V' → V' → ℕ}, IsMultigraph W' →
        ∃ (u : ℕ) (π : V' → Fin u) (W_red : Fin u → Fin u → ℕ),
          u ≤ n ∧
          Function.Surjective π ∧
          IsMultigraph W_red ∧
          totalDoubledWeight W_red ≤ totalDoubledWeight W' ∧
          (∀ a b : Fin u, W_red a b < k) ∧
          maximalKEdgePartition W' k = (maximalKEdgePartition W_red k).image (pullbackCut π) by
    exact h (Fintype.card V) rfl hW
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V' _ _ hcard W' hW'
    classical
    by_cases hheavy : ∃ u v : V', u ≠ v ∧ k ≤ W' u v
    · obtain ⟨u, v, huv, hge⟩ := hheavy
      obtain ⟨hUcard, hπ_surj, hW''_mg, hW''_wt, hpart⟩ := contract_heavy_pair_step hW' huv hge
      set U := { x : V' // x ≠ v }
      set π : V' → U := fun x => if h : x = v then ⟨u, huv⟩ else ⟨x, h⟩
      set W'' := contractBy W' π
      have hUcard' : Fintype.card U + 1 = n := hUcard.trans hcard
      have hlt : Fintype.card U < n := by omega
      obtain ⟨u', π', W_red, hu'_le, hπ'_surj, hW_red, hwt_le, hlt_k, hpart'⟩ :=
        ih (Fintype.card U) hlt rfl hW''_mg
      refine ⟨u', π' ∘ π, W_red, by omega, hπ'_surj.comp hπ_surj, hW_red, hwt_le.trans hW''_wt,
        hlt_k, ?_⟩
      rw [hpart, hpart', Finset.image_image]
      refine Finset.image_congr fun S _ => ?_
      ext x; simp [pullbackCut]
    · push Not at hheavy
      let e : V' ≃ Fin n := Fintype.equivFinOfCardEq hcard
      let W_red : Fin n → Fin n → ℕ := fun a b => W' (e.symm a) (e.symm b)
      have hW_red : IsMultigraph W_red :=
        ⟨fun a b => hW'.1 (e.symm a) (e.symm b), fun a => hW'.2 (e.symm a)⟩
      have hlt_k : ∀ a b : Fin n, W_red a b < k := by
        intro a b
        by_cases hab : a = b
        · subst hab
          have hz : W_red a a = 0 := hW_red.2 a
          omega
        · exact hheavy (e.symm a) (e.symm b) (fun h => hab (e.symm.injective h))
      refine ⟨n, e, W_red, le_rfl, e.surjective, hW_red, ?_, hlt_k, ?_⟩
      · unfold totalDoubledWeight rowDeg
        have hsum : ∀ a : Fin n, ∑ b : Fin n, W' (e.symm a) (e.symm b) =
            ∑ v : V', W' (e.symm a) v := fun a =>
          Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
        simp_rw [W_red, hsum]
        exact le_of_eq (Fintype.sum_equiv e.symm _ _ (fun _ => rfl))
      · have hconn_iff : ∀ S' : Finset (Fin n),
            IsKEdgeConnectedOn W_red k S' ↔ IsKEdgeConnectedOn W' k (pullbackCut e S') := by
          intro S'
          rw [isKEdgeConnectedOn_iff_crossWeight, isKEdgeConnectedOn_iff_crossWeight]
          have hpb_eq : pullbackCut e S' = S'.map e.symm.toEmbedding := by
            ext x; simp [mem_pullbackCut]
          have hpb_ne : S'.Nonempty ↔ (pullbackCut e S').Nonempty := by
            rw [hpb_eq]; exact Finset.map_nonempty.symm
          refine and_congr hpb_ne ⟨fun h B hBsub hBne hBneP => ?_,
            fun h B' hB'sub hB'ne hB'neS => ?_⟩
          · let B' := B.map e.toEmbedding
            have hB'sub : B' ⊆ S' := by
              intro a ha
              obtain ⟨x, hxB, rfl⟩ := Finset.mem_map.mp ha
              exact (mem_pullbackCut e S' x).mp (hBsub hxB)
            have hB'ne : B'.Nonempty := hBne.map
            have hB'neS : B' ≠ S' := fun hEq => hBneP (by
              ext x
              rw [mem_pullbackCut, ← hEq]
              simp [B'])
            have hge := h B' hB'sub hB'ne hB'neS
            have hcw : crossWeight W_red B' (S' \ B') =
                crossWeight W' B (pullbackCut e S' \ B) := by
              rw [crossWeight_eq_sum, crossWeight_eq_sum, Finset.sum_map]
              refine Finset.sum_congr rfl fun x _ => ?_
              have hsd : S' \ B' = (pullbackCut e S' \ B).map e.toEmbedding := by
                ext a
                simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.toEmbedding_apply,
                  mem_pullbackCut, B']
                constructor
                · rintro ⟨haS, hanB⟩
                  exact ⟨e.symm a, ⟨by simpa using haS, fun h => hanB ⟨e.symm a, h, by simp⟩⟩,
                    by simp⟩
                · rintro ⟨y, ⟨hyS, hynB⟩, rfl⟩
                  exact ⟨hyS, fun ⟨z, hzB, hzy⟩ => hynB (e.injective hzy ▸ hzB)⟩
              rw [hsd, Finset.sum_map]
              exact Finset.sum_congr rfl fun y _ => by simp [W_red]
            rwa [← hcw]
          · have hsub : pullbackCut e B' ⊆ pullbackCut e S' := fun x hx => by
              rw [mem_pullbackCut] at hx ⊢; exact hB'sub hx
            have hne : (pullbackCut e B').Nonempty := by
              obtain ⟨a, ha⟩ := hB'ne; exact ⟨e.symm a, by simp [mem_pullbackCut, ha]⟩
            have hneP : pullbackCut e B' ≠ pullbackCut e S' := fun hEq => hB'neS (by
              ext a
              have := Finset.ext_iff.mp hEq (e.symm a)
              simpa [mem_pullbackCut] using this)
            have hge := h (pullbackCut e B') hsub hne hneP
            have hcw : crossWeight W_red B' (S' \ B') =
                crossWeight W' (pullbackCut e B') (pullbackCut e S' \ pullbackCut e B') := by
              rw [crossWeight_eq_sum, crossWeight_eq_sum]
              have hpbB : pullbackCut e B' = B'.map e.symm.toEmbedding := by
                ext x; simp [mem_pullbackCut]
              have hpbSd : pullbackCut e S' \ pullbackCut e B' =
                  (S' \ B').map e.symm.toEmbedding := by
                ext x; simp [mem_pullbackCut]
              rw [hpbSd, hpbB, Finset.sum_map]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_map]
              rfl
            rwa [hcw]
        ext S
        simp only [mem_maximalKEdgePartition_iff, Finset.mem_image]
        constructor
        · intro hS
          have hSm := isMaximalKEdgeConnected_iff.mp hS
          let S' := S.map e.toEmbedding
          have hSpb : pullbackCut e S' = S := by ext x; simp [S', mem_pullbackCut]
          refine ⟨S', isMaximalKEdgeConnected_iff.mpr
            ⟨(hconn_iff S').mpr (hSpb.symm ▸ hSm.1), fun T' hT' hST' => ?_⟩, hSpb⟩
          have hTpb : pullbackCut e T' ⊆ S :=
            hSm.2 ((hconn_iff T').mp hT') (by
              rw [← hSpb]; intro x hx; rw [mem_pullbackCut] at hx ⊢; exact hST' hx)
          intro a ha
          have hx : e.symm a ∈ pullbackCut e T' := by simp [mem_pullbackCut, ha]
          have hxS : e.symm a ∈ S := hTpb hx
          simpa [S'] using hxS
        · rintro ⟨S', hS', rfl⟩
          have hS'm := isMaximalKEdgeConnected_iff.mp hS'
          refine isMaximalKEdgeConnected_iff.mpr
            ⟨(hconn_iff S').mp hS'm.1, fun T hTk hST => ?_⟩
          let T' := T.map e.toEmbedding
          have hTpb : pullbackCut e T' = T := by ext x; simp [T', mem_pullbackCut]
          have hT'k : IsKEdgeConnectedOn W_red k T' := (hconn_iff T').mpr (hTpb.symm ▸ hTk)
          have hS'T' : S' ⊆ T' := fun a ha => by
            have hx : e.symm a ∈ pullbackCut e S' := by simp [mem_pullbackCut, ha]
            have hxT : e.symm a ∈ T := hST hx
            simpa [T'] using hxT
          have hT'S' : T' ⊆ S' := hS'm.2 hT'k hS'T'
          intro x hxT
          rw [mem_pullbackCut]
          exact hT'S' (by simp [T', hxT])

/-- Simple graph obtained from a multigraph `W` on `Fin u` (with edge multiplicities `< k`) by
replacing each vertex `a : Fin u` with a `(k + 1)`-clique `K(a) = {a} × Fin (k + 1)` and routing
each of the `W a b` parallel edges between `a` and `b` as `(a, i) ~ (b, i)` for `i < W a b`
(Lemma `lemma:reduction`, `main.tex:648`). -/
def cliqueBlowupGraph {u : ℕ} (W : Fin u → Fin u → ℕ) (hW : IsMultigraph W) (k : ℕ) :
    SimpleGraph (Fin u × Fin (k + 1)) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2 ∧ p.2.val < W p.1 q.1)
  symm := ⟨by
    rintro ⟨a, i⟩ ⟨b, j⟩ (⟨rfl, hij⟩ | ⟨hab, rfl, hlt⟩)
    · exact Or.inl ⟨rfl, Ne.symm hij⟩
    · exact Or.inr ⟨Ne.symm hab, rfl, by rwa [hW.1]⟩⟩
  loopless := ⟨by
    rintro ⟨a, i⟩ (⟨_, h⟩ | ⟨h, _, _⟩)
    · exact h rfl
    · exact h rfl⟩

/-- Adjacency characterization for `cliqueBlowupGraph`. -/
theorem cliqueBlowupGraph_adj_iff {u : ℕ} {W : Fin u → Fin u → ℕ}
    (hW : IsMultigraph W) (k : ℕ) (p q : Fin u × Fin (k + 1)) :
    (cliqueBlowupGraph W hW k).Adj p q ↔
      (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2 ∧ p.2.val < W p.1 q.1) :=
  Iff.rfl

/-- Decidability of adjacency in `cliqueBlowupGraph`. -/
instance instDecidableRelCliqueBlowupGraph {u : ℕ} (W : Fin u → Fin u → ℕ)
    (hW : IsMultigraph W) (k : ℕ) : DecidableRel (cliqueBlowupGraph W hW k).Adj :=
  fun p q => decidable_of_iff _ (cliqueBlowupGraph_adj_iff hW k p q).symm

/-- Every clique fiber `K(a) = pullbackCut Prod.fst {a}` in `cliqueBlowupGraph` is
`k`-edge-connected. -/
theorem cliqueBlowupGraph_clique_kEdgeConnected {u : ℕ} {W : Fin u → Fin u → ℕ}
    (hW : IsMultigraph W) (k : ℕ) (a : Fin u) :
    IsKEdgeConnectedOn (adjWeight (cliqueBlowupGraph W hW k)) k (pullbackCut Prod.fst {a}) := by
  rw [isKEdgeConnectedOn_iff_crossWeight]
  let K_a : Finset (Fin u × Fin (k + 1)) := pullbackCut Prod.fst {a}
  have hK_card : K_a.card = k + 1 := by
    have hK_eq : K_a = Finset.univ.image (fun i : Fin (k + 1) => (a, i)) := by
      ext ⟨b, i⟩
      simp only [K_a, mem_pullbackCut, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and, Prod.mk.injEq]
      exact ⟨fun h => ⟨i, h.symm, rfl⟩, fun ⟨j, hb, _⟩ => hb.symm⟩
    rw [hK_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨(a, ⟨0, Nat.succ_pos k⟩), by simp [mem_pullbackCut]⟩, fun B hBsub hBne hBneK => ?_⟩
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  have hBltK : B.card < K_a.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, hBneK⟩)
  have hBlt : B.card < k + 1 := by omega
  have hsd_card : (K_a \ B).card = k + 1 - B.card := by
    rw [Finset.card_sdiff_of_subset hBsub, hK_card]
  have hcross : crossWeight (adjWeight (cliqueBlowupGraph W hW k)) B (K_a \ B) =
      B.card * (K_a \ B).card := by
    rw [crossWeight_eq_sum]
    calc ∑ p ∈ B, ∑ q ∈ K_a \ B, adjWeight (cliqueBlowupGraph W hW k) p q
        = ∑ _p ∈ B, ∑ _q ∈ K_a \ B, 1 := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
          have hp1 : p.1 = a := Finset.mem_singleton.mp ((mem_pullbackCut Prod.fst {a} p).mp
            (hBsub hp))
          have hq1 : q.1 = a := Finset.mem_singleton.mp ((mem_pullbackCut Prod.fst {a} q).mp
            (Finset.mem_sdiff.mp hq).1)
          have hpq : p ≠ q := fun hEq => (Finset.mem_sdiff.mp hq).2 (hEq ▸ hp)
          have hpq2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext (hp1.trans hq1.symm) h2)
          exact adjWeight_of_adj (Or.inl ⟨hp1.trans hq1.symm, hpq2⟩)
      _ = B.card * (K_a \ B).card := by simp
  rw [hcross, hsd_card]
  zify [show B.card ≤ k + 1 by omega]
  nlinarith

/-- Exact cross-weight preservation between disjoint clique unions in `cliqueBlowupGraph`. -/
theorem crossWeight_cliqueBlowupGraph {u : ℕ} {W : Fin u → Fin u → ℕ}
    (hW : IsMultigraph W) {k : ℕ} (hlt : ∀ a b : Fin u, W a b < k)
    {A B : Finset (Fin u)} (hdisj : Disjoint A B) :
    crossWeight (adjWeight (cliqueBlowupGraph W hW k))
        (pullbackCut Prod.fst A) (pullbackCut Prod.fst B) =
      crossWeight W A B := by
  have hprod : ∀ S : Finset (Fin u),
      pullbackCut Prod.fst S = S ×ˢ (Finset.univ : Finset (Fin (k + 1))) := by
    intro S; ext ⟨a, i⟩; simp [mem_pullbackCut]
  rw [hprod A, hprod B, crossWeight_eq_sum, crossWeight_eq_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp_rw [Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hlt_ab : W a b ≤ k + 1 := by have := hlt a b; omega
  have hinner : ∀ i : Fin (k + 1),
      ∑ j : Fin (k + 1), adjWeight (cliqueBlowupGraph W hW k) (a, i) (b, j) =
        if i.val < W a b then 1 else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · by_cases hi : i.val < W a b
      · simp only [hi, ↓reduceIte]
        exact adjWeight_of_adj (Or.inr ⟨hab, rfl, hi⟩)
      · simp only [hi, ↓reduceIte]
        refine adjWeight_of_not_adj ?_
        rintro (⟨h, _⟩ | ⟨_, _, h⟩)
        · exact hab h
        · exact hi h
    · intro j _ hji
      refine adjWeight_of_not_adj ?_
      rintro (⟨h, _⟩ | ⟨_, h, _⟩)
      · exact hab h
      · exact hji h.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, Finset.sum_boole, Nat.cast_id]
  have hbij :
      Finset.univ.filter (fun i : Fin (k + 1) => i.val < W a b) =
        (Finset.range (W a b)).attach.image (fun m => ⟨m.1, lt_of_lt_of_le
          (Finset.mem_range.mp m.2) hlt_ab⟩) := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Fin.mk.injEq, Subtype.exists, Finset.mem_range]
    exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨m, hm, hmi⟩ => hmi ▸ hm⟩
  rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

/-- Exact doubled-weight identity for `cliqueBlowupGraph`:
`totalDoubledWeight (adjWeight (cliqueBlowupGraph W hW k)) = totalDoubledWeight W + u * (k+1) * k`.
-/
theorem totalDoubledWeight_cliqueBlowupGraph {u : ℕ} {W : Fin u → Fin u → ℕ}
    (hW : IsMultigraph W) {k : ℕ} (hlt : ∀ a b : Fin u, W a b < k) :
    totalDoubledWeight (adjWeight (cliqueBlowupGraph W hW k)) =
      totalDoubledWeight W + u * ((k + 1) * k) := by
  unfold totalDoubledWeight rowDeg
  rw [Fintype.sum_prod_type]
  have hsum_a : ∀ a : Fin u,
      ∑ i : Fin (k + 1), ∑ q : Fin u × Fin (k + 1),
          adjWeight (cliqueBlowupGraph W hW k) (a, i) q =
        (∑ b : Fin u, W a b) + (k + 1) * k := by
    intro a
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hdiag :
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), adjWeight (cliqueBlowupGraph W hW k) (a, i) (a, j) =
          (k + 1) * k := by
      have hi : ∀ i : Fin (k + 1),
          ∑ j : Fin (k + 1), adjWeight (cliqueBlowupGraph W hW k) (a, i) (a, j) = k := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h0 : adjWeight (cliqueBlowupGraph W hW k) (a, i) (a, i) = 0 :=
          (isMultigraph_adjWeight _).2 (a, i)
        rw [h0, zero_add]
        calc ∑ j ∈ Finset.univ.erase i, adjWeight (cliqueBlowupGraph W hW k) (a, i) (a, j)
            = ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_congr rfl fun j hj =>
                adjWeight_of_adj (Or.inl ⟨rfl, Ne.symm (Finset.ne_of_mem_erase hj)⟩)
          _ = (Finset.univ.erase i).card := by simp
          _ = k := by simp [Finset.card_erase_of_mem]
      simp [hi]
    have hoff :
        ∑ b ∈ Finset.univ.erase a,
          ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            adjWeight (cliqueBlowupGraph W hW k) (a, i) (b, j) =
        ∑ b : Fin u, W a b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hW.2 a, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
      have hcw := crossWeight_cliqueBlowupGraph hW hlt (Finset.disjoint_singleton.mpr hab)
      rw [crossWeight_singleton, crossWeight_eq_sum] at hcw
      have hpa : pullbackCut Prod.fst ({a} : Finset (Fin u)) =
          Finset.univ.image (fun i : Fin (k + 1) => (a, i)) := by
        ext ⟨x, i⟩
        simp only [mem_pullbackCut, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and, Prod.mk.injEq]
        exact ⟨fun h => ⟨i, h.symm, rfl⟩, fun ⟨j, hxa, _⟩ => hxa.symm⟩
      have hpb : pullbackCut Prod.fst ({b} : Finset (Fin u)) =
          Finset.univ.image (fun j : Fin (k + 1) => (b, j)) := by
        ext ⟨x, j⟩
        simp only [mem_pullbackCut, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and, Prod.mk.injEq]
        exact ⟨fun h => ⟨j, h.symm, rfl⟩, fun ⟨i, hxb, _⟩ => hxb.symm⟩
      rw [hpa, hpb, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)] at hcw
      simpa only [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)] using hcw
    rw [hdiag, hoff, add_comm]
  simp_rw [hsum_a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Exact 1:1 bijection between maximal `k`-edge-connected subgraphs of `W` and those of
`cliqueBlowupGraph W hW k`. -/
theorem cliqueBlowupGraph_maximalKEdgePartition {u : ℕ} {W : Fin u → Fin u → ℕ}
    (hW : IsMultigraph W) {k : ℕ} (hlt : ∀ a b : Fin u, W a b < k) :
    maximalKEdgePartition (adjWeight (cliqueBlowupGraph W hW k)) k =
      (maximalKEdgePartition W k).image (pullbackCut Prod.fst) := by
  let G := cliqueBlowupGraph W hW k
  have hπ_surj : Function.Surjective (Prod.fst : Fin u × Fin (k + 1) → Fin u) :=
    fun a => ⟨(a, ⟨0, Nat.succ_pos k⟩), rfl⟩
  have hpb_inj : Function.Injective (pullbackCut (Prod.fst : Fin u × Fin (k + 1) → Fin u)) := by
    intro A B hAB
    ext a
    obtain ⟨x, rfl⟩ := hπ_surj a
    simpa [mem_pullbackCut] using Finset.ext_iff.mp hAB x
  have hpb_sub : ∀ {A B : Finset (Fin u)},
      A ⊆ B ↔ pullbackCut (Prod.fst : Fin u × Fin (k + 1) → Fin u) A ⊆
        pullbackCut Prod.fst B := by
    intro A B
    constructor
    · intro h x hx; rw [mem_pullbackCut] at hx ⊢; exact h hx
    · intro h a ha
      obtain ⟨x, rfl⟩ := hπ_surj a
      exact (mem_pullbackCut Prod.fst B x).mp (h ((mem_pullbackCut Prod.fst A x).mpr ha))
  have hpb_ne : ∀ A : Finset (Fin u),
      (pullbackCut (Prod.fst : Fin u × Fin (k + 1) → Fin u) A).Nonempty ↔ A.Nonempty := by
    intro A
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x.1, (mem_pullbackCut Prod.fst A x).mp hx⟩
    · rintro ⟨a, ha⟩; obtain ⟨x, rfl⟩ := hπ_surj a; exact ⟨x, (mem_pullbackCut Prod.fst A x).mpr ha⟩
  have hpb_sdiff : ∀ A B : Finset (Fin u),
      pullbackCut (Prod.fst : Fin u × Fin (k + 1) → Fin u) (A \ B) =
        pullbackCut Prod.fst A \ pullbackCut Prod.fst B := by
    intro A B; ext x; simp [mem_pullbackCut]
  have hconn_iff : ∀ S : Finset (Fin u),
      IsKEdgeConnectedOn W k S ↔ IsKEdgeConnectedOn (adjWeight G) k (pullbackCut Prod.fst S) := by
    intro S
    rw [isKEdgeConnectedOn_iff_crossWeight, isKEdgeConnectedOn_iff_crossWeight]
    refine and_congr (hpb_ne S).symm ⟨fun h B hBsub hBne hBneP => ?_,
      fun h B' hB'sub hB'ne hB'neS => ?_⟩
    · by_cases hsplit : ∃ a ∈ S,
          (B ∩ pullbackCut Prod.fst {a}).Nonempty ∧
          B ∩ pullbackCut Prod.fst {a} ≠ pullbackCut Prod.fst {a}
      · obtain ⟨a, haS, hne_a, hneK_a⟩ := hsplit
        have hKa := cliqueBlowupGraph_clique_kEdgeConnected hW k a
        have hge := (isKEdgeConnectedOn_iff_crossWeight.mp hKa).2 (B ∩ pullbackCut Prod.fst {a})
          Finset.inter_subset_right hne_a hneK_a
        refine hge.trans (crossWeight_mono Finset.inter_subset_left fun q hq => ?_)
        rw [Finset.mem_sdiff] at hq ⊢
        have hqS : q ∈ pullbackCut Prod.fst S := by
          rw [mem_pullbackCut]
          have hqa : q.1 = a := Finset.mem_singleton.mp ((mem_pullbackCut Prod.fst {a} q).mp hq.1)
          exact hqa ▸ haS
        exact ⟨hqS, fun hqB => hq.2 (Finset.mem_inter.mpr ⟨hqB, hq.1⟩)⟩
      · push Not at hsplit
        let B' := B.image Prod.fst
        have hBpb : pullbackCut Prod.fst B' = B := by
          ext p
          simp only [mem_pullbackCut, B', Finset.mem_image]
          constructor
          · rintro ⟨q, hqB, hqp⟩
            have hqS : q.1 ∈ S := (mem_pullbackCut Prod.fst S q).mp (hBsub hqB)
            have hne_a : (B ∩ pullbackCut Prod.fst {q.1}).Nonempty :=
              ⟨q, Finset.mem_inter.mpr ⟨hqB, by simp [mem_pullbackCut]⟩⟩
            have hEq := hsplit q.1 hqS hne_a
            have hpK : p ∈ pullbackCut Prod.fst {q.1} := by simp [mem_pullbackCut, hqp]
            exact (Finset.mem_inter.mp (hEq.symm ▸ hpK)).1
          · intro hpB; exact ⟨p, hpB, rfl⟩
        have hB'sub : B' ⊆ S := hpb_sub.mpr (hBpb.symm ▸ hBsub)
        have hB'ne : B'.Nonempty := (hpb_ne B').mp (hBpb.symm ▸ hBne)
        have hB'neS : B' ≠ S := fun hEq => hBneP (by rw [← hBpb, hEq])
        have hge := h B' hB'sub hB'ne hB'neS
        rw [← crossWeight_cliqueBlowupGraph hW hlt Finset.disjoint_sdiff, hpb_sdiff, hBpb] at hge
        exact hge
    · rw [← crossWeight_cliqueBlowupGraph hW hlt Finset.disjoint_sdiff, hpb_sdiff]
      exact h (pullbackCut Prod.fst B') (hpb_sub.mp hB'sub) ((hpb_ne B').mpr hB'ne)
        (fun hEq => hB'neS (hpb_inj hEq))
  have hmax_sat : ∀ T : Finset (Fin u × Fin (k + 1)),
      IsMaximalKEdgeConnected (adjWeight G) k T → pullbackCut Prod.fst (T.image Prod.fst) = T := by
    intro T hT
    have hTm := isMaximalKEdgeConnected_iff.mp hT
    ext p
    simp only [mem_pullbackCut, Finset.mem_image]
    constructor
    · rintro ⟨q, hqT, hqp⟩
      have hKa := cliqueBlowupGraph_clique_kEdgeConnected hW k p.1
      have hU := isKEdgeConnectedOn_union hTm.1 hKa
        ⟨q, Finset.mem_inter.mpr ⟨hqT, by simp [mem_pullbackCut, hqp]⟩⟩
      exact hTm.2 hU Finset.subset_union_left
        (Finset.mem_union_right T (by simp [mem_pullbackCut]))
    · intro hpT; exact ⟨p, hpT, rfl⟩
  ext T
  simp only [mem_maximalKEdgePartition_iff, Finset.mem_image]
  constructor
  · intro hT
    have hTm := isMaximalKEdgeConnected_iff.mp hT
    let S := T.image Prod.fst
    have hTpb : pullbackCut Prod.fst S = T := hmax_sat T hT
    refine ⟨S, isMaximalKEdgeConnected_iff.mpr
      ⟨(hconn_iff S).mpr (hTpb.symm ▸ hTm.1), fun S' hS' hSS' => ?_⟩, hTpb⟩
    exact hpb_sub.mpr (hTpb ▸ hTm.2 ((hconn_iff S').mp hS') (hTpb ▸ hpb_sub.mp hSS'))
  · rintro ⟨S, hS, rfl⟩
    have hSm := isMaximalKEdgeConnected_iff.mp hS
    refine isMaximalKEdgeConnected_iff.mpr ⟨(hconn_iff S).mp hSm.1, fun T hTk hST => ?_⟩
    obtain ⟨v₀, hv₀⟩ := (hpb_ne S).mpr (isKEdgeConnectedOn_iff.mp hSm.1).1
    obtain ⟨M, ⟨hMmax, hv₀M⟩, _⟩ := existsUnique_isMaximalKEdgeConnected_mem (adjWeight G) k v₀
    have hMm := isMaximalKEdgeConnected_iff.mp hMmax
    have hTM : T ⊆ M := by
      have hU := isKEdgeConnectedOn_union hTk hMm.1
        ⟨v₀, Finset.mem_inter.mpr ⟨hST hv₀, hv₀M⟩⟩
      exact Finset.subset_union_left.trans (hMm.2 hU Finset.subset_union_right)
    let M' := M.image Prod.fst
    have hMpb : pullbackCut Prod.fst M' = M := hmax_sat M hMmax
    have hM'k : IsKEdgeConnectedOn W k M' := (hconn_iff M').mpr (hMpb.symm ▸ hMm.1)
    have hM'S : M' ⊆ S := hSm.2 hM'k (hpb_sub.mpr (hMpb.symm ▸ (hST.trans hTM)))
    exact hTM.trans (hMpb ▸ hpb_sub.mp hM'S)

/-- **Structural multigraph-to-simple-graph reduction (`lemma:reduction`, `main.tex:640–650`)**:
Every `n`-vertex multigraph `W` with `m = totalDoubledWeight W / 2` edges and any `k ≥ 1` reduces
to an `n'`-vertex simple graph `G'` with `n ≤ n' ≤ (k + 1) * n` and
`G'.edgeFinset.card ≤ m + k² * n`, together with a decoding map `dec` recovering the exact
partition `maximalKEdgePartition W k` from `maximalKEdgePartition (adjWeight G') k`.
(Padding with isolated vertices when `u * (k + 1) < n` guarantees `n ≤ n'` so high-probability
error bounds `1 / n'^c ≤ 1 / n^c` compose directly.) -/
theorem multigraph_to_simple_reduction {n k : ℕ} (hk : 1 ≤ k)
    {W : Fin n → Fin n → ℕ} (hW : IsMultigraph W) :
    ∃ (n' : ℕ) (G' : SimpleGraph (Fin n')) (_ : DecidableRel G'.Adj)
      (dec : Finset (Finset (Fin n')) → Finset (Finset (Fin n))),
      n ≤ n' ∧ n' ≤ (k + 1) * n ∧
      G'.edgeFinset.card ≤ totalDoubledWeight W / 2 + k ^ 2 * n ∧
      dec (maximalKEdgePartition (adjWeight G') k) = maximalKEdgePartition W k := by
  classical
  obtain ⟨u, π, W_red, hu_le, _, hW_red, hwt_le, hlt_k, hpart_red⟩ :=
    exists_heavyContracted_multigraph hW hk
  rw [Fintype.card_fin] at hu_le
  let G_b := cliqueBlowupGraph W_red hW_red k
  let e_b : Fin u × Fin (k + 1) ≃ Fin (u * (k + 1)) := finProdFinEquiv
  let n_b : ℕ := u * (k + 1)
  let n' : ℕ := max n n_b
  have hn_le : n ≤ n' := le_max_left n n_b
  have hn'_le : n' ≤ (k + 1) * n := by
    apply max_le
    · calc n = 1 * n := (one_mul n).symm
        _ ≤ (k + 1) * n := Nat.mul_le_mul_right n (by omega)
    · calc u * (k + 1) ≤ n * (k + 1) := Nat.mul_le_mul_right (k + 1) hu_le
        _ = (k + 1) * n := mul_comm n (k + 1)
  let G' : SimpleGraph (Fin n') := {
    Adj := fun x y =>
      if hx : x.val < n_b then
        if hy : y.val < n_b then
          G_b.Adj (e_b.symm ⟨x.val, hx⟩) (e_b.symm ⟨y.val, hy⟩)
        else False
      else False
    symm := ⟨by
      intro x y h
      by_cases hx : x.val < n_b
      · by_cases hy : y.val < n_b
        · simp only [hx, hy, ↓reduceDIte] at h ⊢
          exact G_b.symm.symm _ _ h
        · simp [hx, hy] at h
      · simp [hx] at h⟩
    loopless := ⟨by
      intro x h
      by_cases hx : x.val < n_b
      · simp only [hx, ↓reduceDIte] at h
        exact G_b.loopless.irrefl _ h
      · simp [hx] at h⟩
  }
  have hnb_le : n_b ≤ n' := le_max_right n n_b
  have hG'_wt : totalDoubledWeight (adjWeight G') = totalDoubledWeight (adjWeight G_b) := by
    unfold totalDoubledWeight rowDeg
    let inc : Fin n_b ↪ Fin n' :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hnb_le⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    have hzero_out : ∀ x : Fin n', x ∉ Finset.univ.map inc →
        ∀ y : Fin n', adjWeight G' x y = 0 := by
      intro x hx y
      have hge : ¬x.val < n_b := by
        intro hlt
        exact hx (Finset.mem_map.mpr ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      refine adjWeight_of_not_adj ?_
      simp [G', hge]
    have hsum1 : ∑ x : Fin n', ∑ y : Fin n', adjWeight G' x y =
        ∑ i : Fin n_b, ∑ j : Fin n_b, adjWeight G' (inc i) (inc j) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map inc))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map inc))]
        · rw [Finset.sum_map]
        · intro y _ hy
          rw [(isMultigraph_adjWeight G').1]
          exact hzero_out y hy (inc i)
      · intro x _ hx
        exact Finset.sum_eq_zero fun y _ => hzero_out x hx y
    rw [hsum1]
    have hadj_eq : ∀ i j : Fin n_b,
        adjWeight G' (inc i) (inc j) = adjWeight G_b (e_b.symm i) (e_b.symm j) := by
      intro i j
      have hinc_v : ∀ t : Fin n_b, (inc t).val = t.val := fun _ => rfl
      have hiff : G'.Adj (inc i) (inc j) ↔ G_b.Adj (e_b.symm i) (e_b.symm j) := by
        change (if hx : (inc i).val < n_b then
          if hy : (inc j).val < n_b then
            G_b.Adj (e_b.symm ⟨(inc i).val, hx⟩) (e_b.symm ⟨(inc j).val, hy⟩)
          else False else False) ↔ _
        simp only [hinc_v, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
      by_cases h : G_b.Adj (e_b.symm i) (e_b.symm j)
      · rw [adjWeight_of_adj (hiff.mpr h), adjWeight_of_adj h]
      · rw [adjWeight_of_not_adj (mt hiff.mp h), adjWeight_of_not_adj h]
    simp_rw [hadj_eq]
    calc ∑ i : Fin n_b, ∑ j : Fin n_b, adjWeight G_b (e_b.symm i) (e_b.symm j)
        = ∑ i : Fin n_b, ∑ q : Fin u × Fin (k + 1), adjWeight G_b (e_b.symm i) q :=
          Finset.sum_congr rfl fun i _ => Fintype.sum_equiv e_b.symm _ _ (fun _ => rfl)
      _ = ∑ p : Fin u × Fin (k + 1), ∑ q : Fin u × Fin (k + 1), adjWeight G_b p q :=
          Fintype.sum_equiv e_b.symm _ _ (fun _ => rfl)
  have hG'_edges : G'.edgeFinset.card ≤ totalDoubledWeight W / 2 + k ^ 2 * n := by
    have h2m : 2 * G'.edgeFinset.card = totalDoubledWeight (adjWeight G') := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      unfold totalDoubledWeight
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [rowDeg_adjWeight]
    have hGb_wt := totalDoubledWeight_cliqueBlowupGraph hW_red hlt_k
    have hkk : (k + 1) * k ≤ 2 * k ^ 2 := by nlinarith
    have hmul : u * ((k + 1) * k) ≤ 2 * (k ^ 2 * n) := by
      calc u * ((k + 1) * k) ≤ n * (2 * k ^ 2) := Nat.mul_le_mul hu_le hkk
        _ = 2 * (k ^ 2 * n) := by ring
    have heven : Even (totalDoubledWeight W) := by
      unfold totalDoubledWeight rowDeg
      have hsplit : ∀ a : Fin n, ∑ b : Fin n, W a b =
          (∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b), W a b) +
          (∑ b ∈ Finset.univ.filter (fun b : Fin n => b < a), W a b) := by
        intro a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hW.2 a, zero_add]
        have hdisj : Disjoint (Finset.univ.filter fun b : Fin n => a < b)
            (Finset.univ.filter fun b : Fin n => b < a) := by
          rw [Finset.disjoint_left]
          intro b h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : Finset.univ.erase a =
            (Finset.univ.filter fun b : Fin n => a < b) ∪
            (Finset.univ.filter fun b : Fin n => b < a) := by
          ext b
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, true_and]
          exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
        rw [hunion, Finset.sum_union hdisj]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap :
          ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => b < a), W a b =
          ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b), W a b := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          by_cases h : a < b <;> simp [h, hW.1 b a]
      rw [hswap]
      exact ⟨_, rfl⟩
    rcases heven with ⟨mW, hmW⟩
    rw [hG'_wt] at h2m
    dsimp only [G_b] at h2m
    omega
  let emb : Fin u × Fin (k + 1) ↪ Fin n' :=
    ⟨fun p => ⟨(e_b p).val, lt_of_lt_of_le (e_b p).isLt hnb_le⟩,
      fun _ _ h => e_b.injective (Fin.ext (Fin.mk.inj h))⟩
  have hemb_v : ∀ p : Fin u × Fin (k + 1), (emb p).val = (e_b p).val := fun _ => rfl
  let realVerts : Finset (Fin n') := Finset.univ.map emb
  let decSet : Finset (Fin n') → Finset (Fin n) := fun T =>
    pullbackCut π ((Finset.univ.filter fun p : Fin u × Fin (k + 1) => emb p ∈ T).image Prod.fst)
  let dec : Finset (Finset (Fin n')) → Finset (Finset (Fin n)) := fun P =>
    (P.filter fun T => (T ∩ realVerts).Nonempty).image decSet
  have hreal_closed : IsKEdgeClosed (adjWeight G') k realVerts := by
    have hcut0 : crossWeight (adjWeight G') realVerts (Finset.univ \ realVerts) = 0 := by
      rw [crossWeight_eq_sum]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => ?_
      have hyn : ¬y.val < n_b := by
        intro hlt
        refine (Finset.mem_sdiff.mp hy).2 (Finset.mem_map.mpr ⟨e_b.symm ⟨y.val, hlt⟩,
          Finset.mem_univ _, Fin.ext ?_⟩)
        rw [hemb_v, e_b.apply_symm_apply]
      refine adjWeight_of_not_adj ?_
      simp [G', hyn]
    exact (isKEdgeClosed_split (isMultigraph_adjWeight G') (isKEdgeClosed_univ _ k)
      (Finset.subset_univ realVerts) (by omega)).1
  have hadj_emb : ∀ p q : Fin u × Fin (k + 1),
      adjWeight G' (emb p) (emb q) = adjWeight G_b p q := by
    intro p q
    have hp_lt : (e_b p).val < n_b := (e_b p).isLt
    have hq_lt : (e_b q).val < n_b := (e_b q).isLt
    have hiff : G'.Adj (emb p) (emb q) ↔ G_b.Adj p q := by
      change (if hx : (emb p).val < n_b then
        if hy : (emb q).val < n_b then
          G_b.Adj (e_b.symm ⟨(emb p).val, hx⟩) (e_b.symm ⟨(emb q).val, hy⟩)
        else False else False) ↔ _
      simp only [hemb_v, hp_lt, hq_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    by_cases h : G_b.Adj p q
    · rw [adjWeight_of_adj (hiff.mpr h), adjWeight_of_adj h]
    · rw [adjWeight_of_not_adj (mt hiff.mp h), adjWeight_of_not_adj h]
  have hconn_emb : ∀ S : Finset (Fin u × Fin (k + 1)),
      IsKEdgeConnectedOn (adjWeight G_b) k S ↔
        IsKEdgeConnectedOn (adjWeight G') k (S.map emb) := by
    intro S
    rw [isKEdgeConnectedOn_iff_crossWeight, isKEdgeConnectedOn_iff_crossWeight]
    refine and_congr Finset.map_nonempty.symm ⟨fun h B hBsub hBne hBneM => ?_,
      fun h B₀ hB₀sub hB₀ne hB₀neS => ?_⟩
    · let B₀ : Finset (Fin u × Fin (k + 1)) := Finset.univ.filter fun p => emb p ∈ B
      have hB₀map : B₀.map emb = B := by
        ext x
        simp only [Finset.mem_map, B₀, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨p, hpB, rfl⟩; exact hpB
        · intro hxB
          obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp (hBsub hxB)
          exact ⟨p, hxB, rfl⟩
      have hB₀sub : B₀ ⊆ S := by
        intro p hp
        have hpm : emb p ∈ S.map emb := hBsub (Finset.mem_filter.mp hp).2
        obtain ⟨q, hqS, hqp⟩ := Finset.mem_map.mp hpm
        exact (emb.injective hqp) ▸ hqS
      have hB₀ne : B₀.Nonempty := Finset.map_nonempty.mp (hB₀map.symm ▸ hBne)
      have hB₀neS : B₀ ≠ S := fun hEq => hBneM (by rw [← hB₀map, hEq])
      have hge := h B₀ hB₀sub hB₀ne hB₀neS
      have hcw : crossWeight (adjWeight G_b) B₀ (S \ B₀) =
          crossWeight (adjWeight G') B (S.map emb \ B) := by
        rw [← hB₀map]
        have hsd : S.map emb \ B₀.map emb = (S \ B₀).map emb := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_map]
          constructor
          · rintro ⟨⟨p, hpS, rfl⟩, hnp⟩
            exact ⟨p, ⟨hpS, fun h => hnp ⟨p, h, rfl⟩⟩, rfl⟩
          · rintro ⟨p, ⟨hpS, hnp⟩, rfl⟩
            exact ⟨⟨p, hpS, rfl⟩, fun ⟨q, hq, hqp⟩ => hnp (emb.injective hqp ▸ hq)⟩
        rw [hsd, crossWeight_eq_sum, crossWeight_eq_sum, Finset.sum_map]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun q _ => (hadj_emb p q).symm
      rwa [← hcw]
    · have hge := h (B₀.map emb) (Finset.map_subset_map.mpr hB₀sub) hB₀ne.map
        (fun hEq => hB₀neS (Finset.map_injective emb hEq))
      have hsd : S.map emb \ B₀.map emb = (S \ B₀).map emb := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_map]
        constructor
        · rintro ⟨⟨p, hpS, rfl⟩, hnp⟩
          exact ⟨p, ⟨hpS, fun h => hnp ⟨p, h, rfl⟩⟩, rfl⟩
        · rintro ⟨p, ⟨hpS, hnp⟩, rfl⟩
          exact ⟨⟨p, hpS, rfl⟩, fun ⟨q, hq, hqp⟩ => hnp (emb.injective hqp ▸ hq)⟩
      rw [hsd, crossWeight_eq_sum] at hge
      rw [crossWeight_eq_sum]
      rw [Finset.sum_map] at hge
      simpa only [Finset.sum_map, hadj_emb] using hge
  have hdec_eq : dec (maximalKEdgePartition (adjWeight G') k) = maximalKEdgePartition W k := by
    rw [hpart_red]
    have hGb_part := cliqueBlowupGraph_maximalKEdgePartition hW_red hlt_k
    ext X
    simp only [dec, Finset.mem_image, Finset.mem_filter, mem_maximalKEdgePartition_iff]
    constructor
    · rintro ⟨T, ⟨hTmax, hTreal⟩, rfl⟩
      have hTm := isMaximalKEdgeConnected_iff.mp hTmax
      have hTsub : T ⊆ realVerts := hreal_closed T hTm.1 hTreal
      let S : Finset (Fin u × Fin (k + 1)) := Finset.univ.filter fun p => emb p ∈ T
      have hSmap : S.map emb = T := by
        ext x
        simp only [Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨p, hpT, rfl⟩; exact hpT
        · intro hxT
          obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp (hTsub hxT)
          exact ⟨p, hxT, rfl⟩
      have hSmax : IsMaximalKEdgeConnected (adjWeight G_b) k S := by
        refine isMaximalKEdgeConnected_iff.mpr
          ⟨(hconn_emb S).mpr (hSmap.symm ▸ hTm.1), fun S' hS' hSS' => ?_⟩
        have hT'sub : S'.map emb ⊆ T :=
          hTm.2 ((hconn_emb S').mp hS') (hSmap ▸ Finset.map_subset_map.mpr hSS')
        intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hT'sub (Finset.mem_map_of_mem emb hp)⟩
      have hSmem : S ∈ maximalKEdgePartition (adjWeight G_b) k :=
        mem_maximalKEdgePartition_iff.mpr hSmax
      rw [hGb_part, Finset.mem_image] at hSmem
      obtain ⟨A, hAmax, hApb⟩ := hSmem
      have hSimg : S.image Prod.fst = A := by
        rw [← hApb]
        ext a
        simp only [Finset.mem_image, mem_pullbackCut]
        exact ⟨fun ⟨p, hp, hpa⟩ => hpa ▸ hp, fun ha => ⟨(a, ⟨0, Nat.succ_pos k⟩), ha, rfl⟩⟩
      refine ⟨A, mem_maximalKEdgePartition_iff.mp hAmax, ?_⟩
      dsimp only [decSet]
      exact (congrArg (pullbackCut π) hSimg).symm
    · rintro ⟨A, hAmax, rfl⟩
      let S : Finset (Fin u × Fin (k + 1)) := pullbackCut Prod.fst A
      have hSmem : S ∈ maximalKEdgePartition (adjWeight G_b) k := by
        rw [hGb_part]
        exact Finset.mem_image_of_mem _ (mem_maximalKEdgePartition_iff.mpr hAmax)
      have hSmax : IsMaximalKEdgeConnected (adjWeight G_b) k S :=
        mem_maximalKEdgePartition_iff.mp hSmem
      have hSm := isMaximalKEdgeConnected_iff.mp hSmax
      let T : Finset (Fin n') := S.map emb
      have hTreal : (T ∩ realVerts).Nonempty := by
        obtain ⟨p, hpS⟩ := (isKEdgeConnectedOn_iff.mp hSm.1).1
        exact ⟨emb p, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem emb hpS,
          Finset.mem_map_of_mem emb (Finset.mem_univ p)⟩⟩
      have hTmax : IsMaximalKEdgeConnected (adjWeight G') k T := by
        refine isMaximalKEdgeConnected_iff.mpr
          ⟨(hconn_emb S).mp hSm.1, fun T' hT' hTT' => ?_⟩
        have hT'sub : T' ⊆ realVerts := hreal_closed T' hT'
          (hTreal.mono (Finset.inter_subset_inter_right hTT'))
        let S' : Finset (Fin u × Fin (k + 1)) := Finset.univ.filter fun p => emb p ∈ T'
        have hS'map : S'.map emb = T' := by
          ext x
          simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨p, hp, rfl⟩; exact hp
          · intro hx
            obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp (hT'sub hx)
            exact ⟨p, hx, rfl⟩
        have hS'k : IsKEdgeConnectedOn (adjWeight G_b) k S' :=
          (hconn_emb S').mpr (hS'map.symm ▸ hT')
        have hSS' : S ⊆ S' := fun p hpS =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, hTT' (Finset.mem_map_of_mem emb hpS)⟩
        have hS'S : S' ⊆ S := hSm.2 hS'k hSS'
        exact hS'map ▸ Finset.map_subset_map.mpr hS'S
      refine ⟨T, ⟨hTmax, hTreal⟩, ?_⟩
      dsimp only [decSet]
      have hfilt : (Finset.univ.filter fun p : Fin u × Fin (k + 1) => emb p ∈ T) = S := by
        ext p; simp [T]
      rw [hfilt]
      have hSimg : S.image Prod.fst = A := by
        ext a
        simp only [S, Finset.mem_image, mem_pullbackCut]
        exact ⟨fun ⟨p, hp, hpa⟩ => hpa ▸ hp, fun ha => ⟨(a, ⟨0, Nat.succ_pos k⟩), ha, rfl⟩⟩
      rw [hSimg]
  exact ⟨n', G', inferInstance, dec, hn_le, hn'_le, hG'_edges, hdec_eq⟩

/-- **Lemma `lemma:reduction` (`main.tex`, lines 640–650)**:
Any algorithm computing the maximal `k`-edge-connected subgraphs of an `n'`-vertex, `m'`-edge
simple graph in time `T(n', m', k)` yields an algorithm computing the maximal `k`-edge-connected
subgraphs of any `n`-vertex, `m`-edge multigraph in time `T(n', m', k)` for some
`n ≤ n' ≤ (k + 1) * n` and `m' ≤ m + k² * n`. -/
theorem lemma_reduction {T : ℕ → ℕ → ℕ → ℕ}
    (hA : ∀ (n' : ℕ) (G' : SimpleGraph (Fin n')) [DecidableRel G'.Adj] (k : ℕ), 1 ≤ k →
      ∃ (P : Finset (Finset (Fin n'))) (cost : ℕ),
        P = maximalKEdgePartition (adjWeight G') k ∧ cost ≤ T n' G'.edgeFinset.card k)
    {n k : ℕ} (hk : 1 ≤ k) {W : Fin n → Fin n → ℕ} (hW : IsMultigraph W) :
    ∃ (n' m' : ℕ) (P : Finset (Finset (Fin n))) (cost : ℕ),
      n ≤ n' ∧ n' ≤ (k + 1) * n ∧
      m' ≤ totalDoubledWeight W / 2 + k ^ 2 * n ∧
      P = maximalKEdgePartition W k ∧
      cost ≤ T n' m' k := by
  obtain ⟨n', G', _, dec, hn_le, hn'_le, hm'_le, hdec⟩ := multigraph_to_simple_reduction hk hW
  obtain ⟨P', cost, hP', hcost⟩ := hA n' G' k hk
  exact ⟨n', G'.edgeFinset.card, dec P', cost, hn_le, hn'_le, hm'_le, hP'.symm ▸ hdec, hcost⟩

end MultigraphReduction

end Papers.arxiv_2509_05157
