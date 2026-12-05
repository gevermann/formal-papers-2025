module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dransfeld, Marvin Künnemann, Mirza
   Redzic, Marcus Wunderlich, "Engineering Dominating Patterns: A Fine-grained Case Study",
   arXiv:2510.12232, https://arxiv.org/abs/2510.12232. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood
public import Papers.arxiv_2510_12232.BnBFramework
public import Papers.arxiv_2510_12232.Defs
public import Papers.arxiv_2510_12232.Heuristics
public import Papers.arxiv_2510_12232.LinearForest
public import Papers.arxiv_2510_12232.MatchingBnB

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Tailored Branch-and-Bound Solver for Paths (`P_k`)

Formalizes the path-specific Branch-and-Bound theory from Section 2.3.4 (`sssec:bnb-paths`,
`main.tex:454-460`) of *Engineering Dominating Patterns: A Fine-grained Case Study*
(`arXiv:2510.12232`).

## Main definitions

- `IsExtendablePath`: whether a host vertex subset `A` extends to a dominating induced `k`-path.
- `IsPartialPath`: valid partial `P_k`-assignment state (`|A| ≤ k`, induced linear forest, and
  path segment gap bound `ℓ ≤ (k - |A|) + 1`).
- `segmentEndNeighborhood`: combined exclusive neighborhood `⋃_{u ∈ ends(C)} (N_G(u) \ A)` of the
  endpoints of a path segment `C` (`main.tex:457-459`).
- `pathNextCandidates`, `pathBnBExtend`, `pathBnBSolve`: tailored path Branch-and-Bound solver
  combining `DominationRule`, `PathExtensionRule`, and `3`-scattered pruning.

## Main results

- `pathPattern_isOrbitCover_half`: the reversal automorphism halves the starting orbits of `P_k`
  to size `⌈k / 2⌉ = (k + 1) / 2` (`main.tex:377,455`).
- `isInducedLinearForest_of_subset_path` and `segmentCount_le_card_sdiff_add_one_of_subset_path`:
  every subset of an induced `P_k` is an induced linear forest with `ℓ ≤ (k - |A|) + 1`.
- `not_extendable_path_of_same_segment_close`: closing two endpoints of the same segment is never
  valid for `P_k` (`main.tex:455`).
- `cycleExtensionRule_unsafe_for_path_empty_nbhd` and
  `cycleExtensionRule_unsafe_for_path_nonempty_nbhd`: concrete counterexamples proving that
  `CycleExtensionRule` is unsafe for `P_k` (`main.tex:457`).
- `path_extensionRule_safe`: safety of branching over the combined endpoint neighborhood of any
  path segment (`main.tex:457-459`).
- `pathBnBSolve_isSome_iff`: complete soundness and completeness of `pathBnBSolve` for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2510_12232

open SimpleGraph SimpleGraph.CoreOps

section PathSymmetryAndStructure

variable {V : Type*}

/-- Symmetry breaking for `P_k` (`main.tex:377,455`): under the reversal automorphism
`pathPatternRevIso k`, the first `⌈k / 2⌉` vertices `{i : Fin k | 2 * i.val < k}` form an orbit
cover of `pathPattern k`. -/
theorem pathPattern_isOrbitCover_half (k : ℕ) :
    IsOrbitCover (pathPattern k)
      ((Finset.univ : Finset (Fin k)).filter fun i ↦ 2 * i.val < k).toList := by
  rw [isOrbitCover_iff]
  intro i
  by_cases h : 2 * i.val < k
  · refine ⟨i, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), ?_⟩
    exact areOrbitEquivalent_iff.2 ⟨RelIso.refl _, rfl⟩
  · refine ⟨pathPatternRevIso k i,
      Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩),
      areOrbitEquivalent_iff.2 ⟨pathPatternRevIso k, ?_⟩⟩
    · rw [pathPatternRevIso_apply]
      omega
    · apply Fin.ext
      rw [pathPatternRevIso_apply, pathPatternRevIso_apply]
      omega

/-- Cardinality of the half-path orbit cover is `⌈k / 2⌉ = (k + 1) / 2`. -/
theorem card_pathOrbitCover_eq (k : ℕ) :
    ((Finset.univ : Finset (Fin k)).filter fun i ↦ 2 * i.val < k).card = (k + 1) / 2 := by
  have hbij : ((Finset.univ : Finset (Fin k)).filter fun i ↦ 2 * i.val < k).card =
      (Finset.univ : Finset (Fin ((k + 1) / 2))).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
        have := (Finset.mem_filter.1 hi).2
        omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j _
      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      exact Fin.ext rfl
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Every vertex in `P_k` has degree at most `2`. -/
theorem pathPattern_degree_le_two (k : ℕ) (i : Fin k) :
    (pathPattern k).degree i ≤ 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hle : ((pathPattern k).neighborFinset i).card ≤ (Finset.univ : Finset Bool).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ decide (j.val + 1 = i.val))
      (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    have hadj₁ : (SimpleGraph.pathGraph k).Adj i j₁ :=
      (SimpleGraph.mem_neighborFinset _ _ _).1 hj₁
    have hadj₂ : (SimpleGraph.pathGraph k).Adj i j₂ :=
      (SimpleGraph.mem_neighborFinset _ _ _).1 hj₂
    rw [SimpleGraph.pathGraph_adj] at hadj₁ hadj₂
    by_cases h1 : j₁.val + 1 = i.val
    · have h2 : j₂.val + 1 = i.val := by
        have : decide (j₂.val + 1 = i.val) = true := heq.symm.trans (decide_eq_true h1)
        exact of_decide_eq_true this
      exact Fin.ext (by omega)
    · have h2 : ¬ (j₂.val + 1 = i.val) := by
        intro h2
        have : decide (j₁.val + 1 = i.val) = true := heq.trans (decide_eq_true h2)
        exact h1 (of_decide_eq_true this)
      exact Fin.ext (by omega)
  simpa using hle

/-- Every subset `A ⊆ S` of an induced `k`-path `S` induces a linear forest (`main.tex:455`). -/
theorem isInducedLinearForest_of_subset_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {A S : Finset V} (hAS : A ⊆ S)
    (hS : Nonempty (G.induce (S : Set V) ≃g pathPattern k)) :
    IsInducedLinearForest G A := by
  classical
  obtain ⟨e⟩ := hS
  have hdegA : ∀ u ∈ A, inducedDeg G A u ≤ 2 := fun u huA ↦ by
    calc
      inducedDeg G A u = (A.filter (G.Adj u)).card := inducedDeg_eq_card_filter _ _ _
      _ ≤ (S.filter (G.Adj u)).card := Finset.card_le_card (Finset.filter_subset_filter _ hAS)
      _ = inducedDeg G S u := (inducedDeg_eq_card_filter _ _ _).symm
      _ = (G.induce (S : Set V)).degree ⟨u, hAS huA⟩ := (inducedDeg_eq_degree_induce (hAS huA)).symm
      _ = (pathPattern k).degree (e ⟨u, hAS huA⟩) := (e.degree_eq ⟨u, hAS huA⟩).symm
      _ ≤ 2 := pathPattern_degree_le_two k _
  let emb : G.induce (A : Set V) ↪g pathPattern k :=
    { toFun := fun x ↦ e ⟨x.1, hAS x.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (e.injective h))
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff (a := ⟨a.1, hAS a.2⟩) (b := ⟨b.1, hAS b.2⟩) }
  exact isInducedLinearForest_iff.2 ⟨hdegA, (SimpleGraph.isAcyclic_pathGraph k).embedding emb⟩

/-- **Path Segment Gap Bound (`main.tex:455`)**: if `A ⊆ S` is a subset of an induced `k`-path `S`,
then the number of path segments `segmentCount G A` is at most `(S \ A).card + 1 = (k - |A|) + 1`.
-/
theorem segmentCount_le_card_sdiff_add_one_of_subset_path [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {A S : Finset V} (hAS : A ⊆ S)
    (hS : Nonempty (G.induce (S : Set V) ≃g pathPattern k)) :
    segmentCount G A ≤ (S \ A).card + 1 := by
  classical
  obtain ⟨e⟩ := hS
  let B : Finset (Fin k) := A.attach.image fun x ↦ e ⟨x.1, hAS x.2⟩
  have hBcard : B.card = A.card := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro x _ y _ h
    exact Subtype.ext (Subtype.mk.inj (e.injective h))
  have hScard : S.card = k := by
    simpa [Fintype.card_coe] using Fintype.card_congr e.toEquiv
  let isoB : G.induce (A : Set V) ≃g (pathPattern k).induce (B : Set (Fin k)) :=
    { toFun := fun x ↦ ⟨e ⟨x.1, hAS x.2⟩,
        Finset.mem_image.2 ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩⟩
      invFun := fun y ↦
        let w := e.symm y.1
        ⟨w.1, by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.1 y.2
          have hwx : w = ⟨x.1, hAS x.2⟩ := by
            apply e.injective
            simpa [w] using hx.symm
          exact (congrArg Subtype.val hwx) ▸ x.2⟩
      left_inv := fun x ↦ by
        dsimp only
        exact Subtype.ext
          (congrArg (Subtype.val : ↑(S : Set V) → V) (e.symm_apply_apply ⟨x.1, hAS x.2⟩))
      right_inv := fun y ↦ by
        dsimp only
        exact Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff (a := ⟨a.1, hAS a.2⟩) (b := ⟨b.1, hAS b.2⟩) }
  have hsc_eq : segmentCount G A =
      Nat.card ((pathPattern k).induce (B : Set (Fin k))).ConnectedComponent := by
    rw [segmentCount_eq]
    exact Nat.card_congr isoB.connectedComponentEquiv
  have hcompl_card : (Finset.univ \ B).card = (S \ A).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have h2 := Finset.card_sdiff_add_card_eq_card hAS
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [hsc_eq, ← hcompl_card]
  have hex_max : ∀ c : ((pathPattern k).induce (B : Set (Fin k))).ConnectedComponent,
      ∃ y : ↑(B : Set (Fin k)),
        ((pathPattern k).induce (B : Set (Fin k))).connectedComponentMk y = c ∧
        ∀ hlt : y.1.val + 1 < k, (⟨y.1.val + 1, hlt⟩ : Fin k) ∉ B := by
    intro c
    let compSet : Finset ↑(B : Set (Fin k)) :=
      Finset.univ.filter fun z ↦
        ((pathPattern k).induce (B : Set (Fin k))).connectedComponentMk z = c
    have hne : compSet.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := c.exists_rep
      exact ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀⟩⟩
    obtain ⟨y, hycomp, hymax⟩ := Finset.exists_max_image compSet (fun z ↦ z.1.val) hne
    have hyc : ((pathPattern k).induce (B : Set (Fin k))).connectedComponentMk y = c :=
      (Finset.mem_filter.1 hycomp).2
    refine ⟨y, hyc, fun hlt hmem ↦ ?_⟩
    let y' : ↑(B : Set (Fin k)) := ⟨⟨y.1.val + 1, hlt⟩, hmem⟩
    have hadj : ((pathPattern k).induce (B : Set (Fin k))).Adj y y' := by
      change (SimpleGraph.pathGraph k).Adj y.1 ⟨y.1.val + 1, hlt⟩
      rw [SimpleGraph.pathGraph_adj]
      exact Or.inl rfl
    have hy'c : ((pathPattern k).induce (B : Set (Fin k))).connectedComponentMk y' = c := by
      rw [← hyc]
      exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
    have hle := hymax y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy'c⟩)
    dsimp [y'] at hle
    omega
  have : Fintype ((pathPattern k).induce (B : Set (Fin k))).ConnectedComponent :=
    Fintype.ofFinite _
  let target : Finset (Option (Fin k)) := insert none ((Finset.univ \ B).image some)
  have htarget_card : target.card = (Finset.univ \ B).card + 1 := by
    have hnot : none ∉ (Finset.univ \ B).image some := by
      simp
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Option.some_injective (Fin k))]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← htarget_card]
  let f : ((pathPattern k).induce (B : Set (Fin k))).ConnectedComponent → Option (Fin k) :=
    fun c ↦
      let y := Classical.choose (hex_max c)
      if hlt : y.1.val + 1 < k then some ⟨y.1.val + 1, hlt⟩ else none
  refine Finset.card_le_card_of_injOn f (fun c _ ↦ ?_) (fun c₁ _ c₂ _ heq ↦ ?_)
  · dsimp [f, target]
    split_ifs with hlt
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨_, hlt⟩, ?_, rfl⟩)
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Classical.choose_spec (hex_max c)).2 hlt⟩
    · exact Finset.mem_insert_self none _
  · dsimp [f] at heq
    set y₁ := Classical.choose (hex_max c₁)
    set y₂ := Classical.choose (hex_max c₂)
    have hy₁ : ((pathPattern k).induce (B : Set (Fin k))).connectedComponentMk y₁ = c₁ :=
      (Classical.choose_spec (hex_max c₁)).1
    have hy₂ : ((pathPattern k).induce (B : Set (Fin k))).connectedComponentMk y₂ = c₂ :=
      (Classical.choose_spec (hex_max c₂)).1
    have hy_eq : y₁ = y₂ := by
      by_cases h1 : y₁.1.val + 1 < k <;> by_cases h2 : y₂.1.val + 1 < k
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hfin : (⟨y₁.1.val + 1, h1⟩ : Fin k) = ⟨y₂.1.val + 1, h2⟩ := Option.some.inj heq
        have hval : y₁.1.val = y₂.1.val := by
          have := Fin.mk.inj hfin
          omega
        exact Subtype.ext (Fin.ext hval)
      · simp only [h1, h2, ↓reduceDIte] at heq
        cases heq
      · simp only [h1, h2, ↓reduceDIte] at heq
        cases heq
      · have h1lt := y₁.1.isLt
        have h2lt := y₂.1.isLt
        exact Subtype.ext (Fin.ext (by omega))
    rw [← hy₁, ← hy₂, hy_eq]

end PathSymmetryAndStructure

section PathExtensionAndBranching

variable {V : Type*}

/-- A host vertex subset `A` is **path-extendable** to `P_k` if some superset `S ⊇ A` is a
dominating `P_k` in `G`. -/
def IsExtendablePath (G : SimpleGraph V) (k : ℕ) (A : Finset V) : Prop :=
  ∃ S : Finset V, A ⊆ S ∧ IsDominatingPattern G (pathPattern k) (S : Set V)

/-- Characterization of `IsExtendablePath`. -/
theorem isExtendablePath_iff {G : SimpleGraph V} {k : ℕ} {A : Finset V} :
    IsExtendablePath G k A ↔
      ∃ S : Finset V, A ⊆ S ∧ IsDominatingPattern G (pathPattern k) (S : Set V) := by
  rfl

/-- **Internal-Vertex Obstruction (`main.tex:455`)**: a vertex `v ∉ A` adjacent to an internal
degree-`2` segment vertex `w ∈ A` can never extend `A` to an induced `P_k`. -/
theorem not_extendable_path_of_adj_internal [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} {v w : V}
    (hv : v ∉ A) (hw : w ∈ segmentInternals G A) (hvw : G.Adj v w) :
    ¬ ∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g pathPattern k) := by
  classical
  rintro ⟨S, hsub, ⟨e⟩⟩
  obtain ⟨hwA, hdw2⟩ := mem_segmentInternals_iff.1 hw
  have hdwS : inducedDeg G S w ≤ 2 := by
    rw [← inducedDeg_eq_degree_induce (hsub (Finset.mem_insert_of_mem hwA)),
      ← e.degree_eq ⟨w, hsub (Finset.mem_insert_of_mem hwA)⟩]
    exact pathPattern_degree_le_two k _
  have hvnot : v ∉ A.filter (G.Adj w) := fun h ↦ hv (Finset.mem_filter.1 h).1
  have hins_sub : insert v (A.filter (G.Adj w)) ⊆ S.filter (G.Adj w) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hxv | hxA
    · rw [hxv]
      exact Finset.mem_filter.2 ⟨hsub (Finset.mem_insert_self v A), hvw.symm⟩
    · obtain ⟨hxAm, hwx⟩ := Finset.mem_filter.1 hxA
      exact Finset.mem_filter.2 ⟨hsub (Finset.mem_insert_of_mem hxAm), hwx⟩
  have h3 : 3 ≤ inducedDeg G S w := by
    have := Finset.card_le_card hins_sub
    rw [Finset.card_insert_of_notMem hvnot, ← inducedDeg_eq_card_filter,
      ← inducedDeg_eq_card_filter] at this
    omega
  omega

/-- **High-Degree Obstruction (`main.tex:455`)**: if `v ∉ A` has at least `3` neighbors in `A`,
then `insert v A` can never extend to an induced `P_k`. -/
theorem not_extendable_path_of_three_le_deg [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} {v : V}
    (h3 : 3 ≤ inducedDeg G A v) :
    ¬ ∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g pathPattern k) := by
  classical
  rintro ⟨S, hsub, ⟨e⟩⟩
  have hdvS : inducedDeg G S v ≤ 2 := by
    rw [← inducedDeg_eq_degree_induce (hsub (Finset.mem_insert_self v A)),
      ← e.degree_eq ⟨v, hsub (Finset.mem_insert_self v A)⟩]
    exact pathPattern_degree_le_two k _
  have hle : inducedDeg G A v ≤ inducedDeg G S v := by
    rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
    exact Finset.card_le_card
      (Finset.filter_subset_filter _ ((Finset.subset_insert v A).trans hsub))
  omega

/-- **Same-Segment Closure is Forbidden for Paths (`main.tex:455`)**: unlike cycles, connecting two
distinct vertices `w₁, w₂` of the same path segment in `A` via `v ∉ A` creates a cycle in
`G[insert v A]`, so `insert v A` can never be contained in any induced `k`-path `P_k`. -/
theorem not_extendable_path_of_same_segment_close [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} (hA : IsInducedLinearForest G A)
    {v w₁ w₂ : V} (hv : v ∉ A) (hw₁ : w₁ ∈ A) (hw₂ : w₂ ∈ A) (hne : w₁ ≠ w₂)
    (hv₁ : G.Adj v w₁) (hv₂ : G.Adj v w₂)
    (hsame : (G.induce (A : Set V)).Reachable ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩) :
    ¬ ∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g pathPattern k) := by
  rintro ⟨S, hsub, hS⟩
  have hacyc' : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic :=
    (isInducedLinearForest_iff.1 (isInducedLinearForest_of_subset_path hsub hS)).2
  exact (isAcyclic_induce_insert_iff hv (isInducedLinearForest_iff.1 hA).2).1 hacyc'
    w₁ hw₁ w₂ hw₂ hv₁ hv₂ hne hsame

private lemma segmentCount_insert_le_path_rem [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {A : Finset V} {v : V} (hv : v ∉ A)
    (hext : ∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g pathPattern k)) :
    segmentCount G (insert v A) ≤ (k - (A.card + 1)) + 1 := by
  obtain ⟨S, hsub, ⟨e⟩⟩ := hext
  have hScard : S.card = k := by
    simpa [Fintype.card_coe] using Fintype.card_congr e.toEquiv
  have hgap := segmentCount_le_card_sdiff_add_one_of_subset_path hsub ⟨e⟩
  have hdiff : (S \ insert v A).card = k - (A.card + 1) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_insert_of_notMem hv] at h1
    omega
  omega

/-- **Path Extension Case `D_end = 0` (`main.tex:455`)**: adding an isolated vertex `v ∉ A` with
`inducedDeg G A v = 0` starts a new path segment (`ℓ' = ℓ + 1`), which can extend to `P_k` only if
`ℓ + 1 ≤ (k - (A.card + 1)) + 1`. -/
theorem path_extend_D0_spec [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {A : Finset V} (hA : IsInducedLinearForest G A)
    {v : V} (hv : v ∉ A) (hdeg : inducedDeg G A v = 0) :
    IsInducedLinearForest G (insert v A) ∧
    segmentCount G (insert v A) = segmentCount G A + 1 ∧
    ((∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g pathPattern k)) →
      segmentCount G A + 1 ≤ (k - (A.card + 1)) + 1) := by
  have hno_adj : ∀ u ∈ A, ¬ G.Adj v u := by
    intro u hu hadj
    have hpos : 0 < (A.filter (G.Adj v)).card :=
      Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, hadj⟩⟩
    rw [← inducedDeg_eq_card_filter] at hpos
    omega
  have hacyc' : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic :=
    (isAcyclic_induce_insert_iff hv (isInducedLinearForest_iff.1 hA).2).2
      fun u₁ h₁ _ _ hv₁ _ _ _ ↦ False.elim (hno_adj u₁ h₁ hv₁)
  have hlf' : IsInducedLinearForest G (insert v A) := by
    refine isInducedLinearForest_iff.2 ⟨fun u hu ↦ ?_, hacyc'⟩
    rcases Finset.mem_insert.1 hu with rfl | huA
    · rw [inducedDeg_insert_of_notMem hv]
      simp [hdeg]
    · rw [inducedDeg_insert_of_notMem hv]
      have hnv : ¬ G.Adj u v := fun h ↦ hno_adj u huA h.symm
      simp only [hnv, ↓reduceIte, add_zero]
      exact (isInducedLinearForest_iff.1 hA).1 u huA
  have hsc' : segmentCount G (insert v A) = segmentCount G A + 1 := by
    have htr := segmentCount_insert_add_deg hv (isInducedLinearForest_iff.1 hA).2 hacyc'
    omega
  refine ⟨hlf', hsc', fun hext ↦ ?_⟩
  have hle := segmentCount_insert_le_path_rem hv hext
  omega

/-- **Path Extension Case `D_end = 1` (`main.tex:455`)**: appending `v ∉ A` to a single segment end
`w ∈ segmentEnds G A` keeps `segmentCount` unchanged (`ℓ' = ℓ`) and requires
`ℓ ≤ (k - (A.card + 1)) + 1`. -/
theorem path_extend_D1_spec [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {A : Finset V} (hA : IsInducedLinearForest G A)
    {v w : V} (hv : v ∉ A) (hfilt : A.filter (G.Adj v) = {w}) (hw : w ∈ segmentEnds G A) :
    IsInducedLinearForest G (insert v A) ∧
    segmentCount G (insert v A) = segmentCount G A ∧
    ((∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g pathPattern k)) →
      segmentCount G A ≤ (k - (A.card + 1)) + 1) := by
  have hdegv : inducedDeg G A v = 1 := by
    rw [inducedDeg_eq_card_filter, hfilt, Finset.card_singleton]
  have hno_other : ∀ u ∈ A, u ≠ w → ¬ G.Adj v u := by
    intro u huA hne hadj
    have : u ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨huA, hadj⟩
    rw [hfilt, Finset.mem_singleton] at this
    exact hne this
  have hacyc' : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic := by
    refine (isAcyclic_induce_insert_iff hv (isInducedLinearForest_iff.1 hA).2).2
      fun u₁ h₁ u₂ h₂ hv₁ hv₂ hne _ ↦ ?_
    have h1 : u₁ = w := Finset.mem_singleton.1 (hfilt ▸ Finset.mem_filter.2 ⟨h₁, hv₁⟩)
    have h2 : u₂ = w := Finset.mem_singleton.1 (hfilt ▸ Finset.mem_filter.2 ⟨h₂, hv₂⟩)
    exact hne (h1.trans h2.symm)
  have hlf' : IsInducedLinearForest G (insert v A) := by
    refine isInducedLinearForest_iff.2 ⟨fun u hu ↦ ?_, hacyc'⟩
    rcases Finset.mem_insert.1 hu with rfl | huA
    · rw [inducedDeg_insert_of_notMem hv]; simp [hdegv]
    · rw [inducedDeg_insert_of_notMem hv]
      by_cases huw : u = w
      · subst huw
        have hdw := (mem_segmentEnds_iff.1 hw).2
        split_ifs <;> omega
      · have hnv : ¬ G.Adj u v := fun h ↦ hno_other u huA huw h.symm
        simp only [hnv, ↓reduceIte, add_zero]
        exact (isInducedLinearForest_iff.1 hA).1 u huA
  have hsc' : segmentCount G (insert v A) = segmentCount G A := by
    have htr := segmentCount_insert_add_deg hv (isInducedLinearForest_iff.1 hA).2 hacyc'
    omega
  refine ⟨hlf', hsc', fun hext ↦ ?_⟩
  have hle := segmentCount_insert_le_path_rem hv hext
  omega

/-- **Path Extension Case `D_end = 2` (distinct segments, `main.tex:455`)**: joining two distinct
path segments via `v ∉ A` preserves linearity, decrements `segmentCount` by `1`, and requires
`ℓ - 1 ≤ (k - (A.card + 1)) + 1`. -/
theorem path_extend_D2_diff_spec [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {A : Finset V} (hA : IsInducedLinearForest G A)
    {v w₁ w₂ : V} (hv : v ∉ A) (hne : w₁ ≠ w₂)
    (hfilt : A.filter (G.Adj v) = {w₁, w₂})
    (hw₁ : w₁ ∈ segmentEnds G A) (hw₂ : w₂ ∈ segmentEnds G A)
    (hdiff_comp : ¬ (G.induce (A : Set V)).Reachable
      ⟨w₁, (mem_segmentEnds_iff.1 hw₁).1⟩ ⟨w₂, (mem_segmentEnds_iff.1 hw₂).1⟩) :
    IsInducedLinearForest G (insert v A) ∧
    segmentCount G (insert v A) + 1 = segmentCount G A ∧
    ((∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g pathPattern k)) →
      segmentCount G A - 1 ≤ (k - (A.card + 1)) + 1) := by
  have hdegv : inducedDeg G A v = 2 := by
    rw [inducedDeg_eq_card_filter, hfilt, Finset.card_pair hne]
  have hno_other : ∀ u ∈ A, u ≠ w₁ → u ≠ w₂ → ¬ G.Adj v u := by
    intro u huA h1 h2 hadj
    have : u ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨huA, hadj⟩
    rw [hfilt, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  have hacyc' : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic := by
    refine (isAcyclic_induce_insert_iff hv (isInducedLinearForest_iff.1 hA).2).2
      fun u₁ h₁ u₂ h₂ hv₁ hv₂ hu₁₂ hreach ↦ ?_
    have hm₁ : u₁ = w₁ ∨ u₁ = w₂ := by
      have : u₁ ∈ ({w₁, w₂} : Finset V) := hfilt ▸ Finset.mem_filter.2 ⟨h₁, hv₁⟩
      simpa using this
    have hm₂ : u₂ = w₁ ∨ u₂ = w₂ := by
      have : u₂ ∈ ({w₁, w₂} : Finset V) := hfilt ▸ Finset.mem_filter.2 ⟨h₂, hv₂⟩
      simpa using this
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · exact hu₁₂ rfl
    · exact hdiff_comp hreach
    · exact hdiff_comp hreach.symm
    · exact hu₁₂ rfl
  have hlf' : IsInducedLinearForest G (insert v A) := by
    refine isInducedLinearForest_iff.2 ⟨fun u hu ↦ ?_, hacyc'⟩
    rcases Finset.mem_insert.1 hu with rfl | huA
    · rw [inducedDeg_insert_of_notMem hv]; simp [hdegv]
    · rw [inducedDeg_insert_of_notMem hv]
      by_cases h1 : u = w₁
      · subst h1; have := (mem_segmentEnds_iff.1 hw₁).2; split_ifs <;> omega
      · by_cases h2 : u = w₂
        · subst h2; have := (mem_segmentEnds_iff.1 hw₂).2; split_ifs <;> omega
        · have hnv : ¬ G.Adj u v := fun h ↦ hno_other u huA h1 h2 h.symm
          simp only [hnv, ↓reduceIte, add_zero]
          exact (isInducedLinearForest_iff.1 hA).1 u huA
  have hsc' : segmentCount G (insert v A) + 1 = segmentCount G A := by
    have htr := segmentCount_insert_add_deg hv (isInducedLinearForest_iff.1 hA).2 hacyc'
    omega
  refine ⟨hlf', hsc', fun hext ↦ ?_⟩
  have hle := segmentCount_insert_le_path_rem hv hext
  omega

/-- **Counterexample: `CycleExtensionRule` is Unsafe for `P_k` (Empty Endpoint Neighborhood,
`main.tex:457`)**: in `G = P_4`, the partial assignment `A = {0, 1}` extends to the dominating
`P_4` `S = univ`, yet endpoint `0 ∈ segmentEnds G A` has `G.neighborFinset 0 \ A = ∅`, so
branching over the single endpoint `0` misses every vertex of `S \ A`. -/
theorem cycleExtensionRule_unsafe_for_path_empty_nbhd :
    let G := pathPattern 4
    let A : Finset (Fin 4) := {0, 1}
    IsExtendablePath G 4 A ∧
    (0 : Fin 4) ∈ segmentEnds G A ∧
    (G.neighborFinset 0 \ A) = ∅ := by
  refine ⟨⟨Finset.univ, Finset.subset_univ _, ?_⟩, ?_, ?_⟩
  · refine isDominatingPattern_iff.2 ⟨?_, ?_⟩
    · rw [SimpleGraph.isDominatingSet_iff]
      intro v; exact Or.inl (Finset.mem_univ v)
    · exact ⟨{ toFun := fun x ↦ x.1
               invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
               left_inv := fun _ ↦ rfl
               right_inv := fun _ ↦ rfl
               map_rel_iff' := Iff.rfl }⟩
  · rw [mem_segmentEnds_iff]
    refine ⟨by decide, ?_⟩
    rw [inducedDeg_eq_card_filter]
    decide
  · decide

/-- **Counterexample: `CycleExtensionRule` is Unsafe for `P_k` (Nonempty Dead-End Neighborhood,
`main.tex:457`)**: in `G = P_6` (`0—1—2—3—4—5`), `A = {1, 2}` extends to the unique dominating
`P_4` `S = {1, 2, 3, 4}`, and endpoint `1 ∈ segmentEnds G A` has nonempty exclusive neighborhood
`G.neighborFinset 1 \ A = {0}`, yet `insert 0 A = {0, 1, 2}` cannot extend to ANY dominating `P_4`
(because vertex `5` cannot be dominated using only one remaining vertex). -/
theorem cycleExtensionRule_unsafe_for_path_nonempty_nbhd :
    let G := pathPattern 6
    let A : Finset (Fin 6) := {1, 2}
    IsExtendablePath G 4 A ∧
    (1 : Fin 6) ∈ segmentEnds G A ∧
    G.neighborFinset 1 \ A = {0} ∧
    ∀ v ∈ G.neighborFinset 1 \ A, ¬ IsExtendablePath G 4 (insert v A) := by
  let G := pathPattern 6
  let A : Finset (Fin 6) := {1, 2}
  have hS_dom :
      IsDominatingPattern G (pathPattern 4) (({1, 2, 3, 4} : Finset (Fin 6)) : Set _) := by
    refine isDominatingPattern_iff.2 ⟨?_, ?_⟩
    · rw [SimpleGraph.isDominatingSet_iff]
      intro v
      fin_cases v
      · exact Or.inr ⟨1, by decide, by decide⟩
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inr ⟨4, by decide, by decide⟩
    · let toF : ↑(({1, 2, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) → Fin 4 :=
        fun x ↦ ⟨x.1.val - 1, by
          rcases x with ⟨x, hx⟩
          have hmem : x ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := hx
          fin_cases x <;> simp_all⟩
      let invF : Fin 4 → ↑(({1, 2, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) :=
        fun i ↦ ⟨⟨i.val + 1, by omega⟩, by fin_cases i <;> decide⟩
      refine ⟨{ toFun := toF
                invFun := invF
                left_inv := fun ⟨x, hx⟩ ↦ by
                  have hmem : x ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := hx
                  fin_cases x <;> simp_all [toF, invF]
                right_inv := fun i ↦ by fin_cases i <;> rfl
                map_rel_iff' := fun {a b} ↦ by
                  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                  have ha' : a ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := ha
                  have hb' : b ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := hb
                  fin_cases a <;> fin_cases b <;>
                    simp_all [toF, G, SimpleGraph.pathGraph_adj] }⟩
  have hnbhd : G.neighborFinset 1 \ A = {0} := by decide
  refine ⟨⟨{1, 2, 3, 4}, by decide, hS_dom⟩, ?_, hnbhd, ?_⟩
  · rw [mem_segmentEnds_iff]
    refine ⟨by decide, ?_⟩
    rw [inducedDeg_eq_card_filter]
    decide
  · intro v hv
    rw [hnbhd, Finset.mem_singleton] at hv
    subst hv
    rintro ⟨S, hsub, hS⟩
    have hcard : S.card = 4 := by simpa using hS.card_eq
    have hdom5 := (SimpleGraph.isDominatingSet_iff.1 (isDominatingPattern_iff.1 hS).1) (5 : Fin 6)
    have h45 : (4 : Fin 6) ∈ S ∨ (5 : Fin 6) ∈ S := by
      rcases hdom5 with h5 | ⟨u, huS, hadj⟩
      · exact Or.inr h5
      · have hu4 : u = 4 := by
          fin_cases u <;> simp [SimpleGraph.pathGraph_adj] at hadj ⊢
        exact Or.inl (hu4 ▸ huS)
    have hA_card : (insert (0 : Fin 6) A).card = 3 := by decide
    have hS_eq : ∃ z : Fin 6, (z = 4 ∨ z = 5) ∧ S = insert z (insert 0 A) := by
      rcases h45 with h4 | h5
      · refine ⟨4, Or.inl rfl, ?_⟩
        have hsub' : insert (4 : Fin 6) (insert 0 A) ⊆ S := Finset.insert_subset_iff.2 ⟨h4, hsub⟩
        have hc4 : (insert (4 : Fin 6) (insert 0 A)).card = 4 := by decide
        exact (Finset.eq_of_subset_of_card_le hsub' (by omega)).symm
      · refine ⟨5, Or.inr rfl, ?_⟩
        have hsub' : insert (5 : Fin 6) (insert 0 A) ⊆ S := Finset.insert_subset_iff.2 ⟨h5, hsub⟩
        have hc5 : (insert (5 : Fin 6) (insert 0 A)).card = 4 := by decide
        exact (Finset.eq_of_subset_of_card_le hsub' (by omega)).symm
    obtain ⟨z, hz4 | hz5, rfl⟩ := hS_eq
    · subst hz4
      obtain ⟨e⟩ := (isDominatingPattern_iff.1 hS).2
      have hconn :
          (G.induce ((insert (4 : Fin 6) (insert 0 A) : Finset (Fin 6)) : Set _)).Connected :=
        e.connected_iff.2 (SimpleGraph.connected_pathGraph.2 (by omega))
      obtain ⟨p⟩ := hconn.preconnected ⟨4, by decide⟩ ⟨0, by decide⟩
      cases p with
      | @cons _ w _ hadj _ =>
        rcases w with ⟨w, hw⟩
        have hw' : w ∈ insert (4 : Fin 6) (insert 0 A) := hw
        have hadj' : G.Adj 4 w := hadj
        fin_cases w <;> simp_all [G, A, SimpleGraph.pathGraph_adj]
    · subst hz5
      obtain ⟨e⟩ := (isDominatingPattern_iff.1 hS).2
      have hconn :
          (G.induce ((insert (5 : Fin 6) (insert 0 A) : Finset (Fin 6)) : Set _)).Connected :=
        e.connected_iff.2 (SimpleGraph.connected_pathGraph.2 (by omega))
      obtain ⟨p⟩ := hconn.preconnected ⟨5, by decide⟩ ⟨0, by decide⟩
      cases p with
      | @cons _ w _ hadj _ =>
        rcases w with ⟨w, hw⟩
        have hw' : w ∈ insert (5 : Fin 6) (insert 0 A) := hw
        have hadj' : G.Adj 5 w := hadj
        fin_cases w <;> simp_all [G, A, SimpleGraph.pathGraph_adj]

/-- Combined exclusive endpoint neighborhood `⋃_{u ∈ ends(C)} (N_G(u) \ A)` of a connected
component (path segment) `c` of `G[A]` (`main.tex:457-459`). -/
noncomputable def segmentEndNeighborhood [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (c : (G.induce (A : Set V)).ConnectedComponent) : Finset V := by
  classical
  exact ((segmentEnds G A).filter fun u ↦
      ∃ h : u ∈ A, (G.induce (A : Set V)).connectedComponentMk ⟨u, h⟩ = c).biUnion
    fun u ↦ G.neighborFinset u \ A

/-- Membership characterization for `segmentEndNeighborhood`. -/
theorem mem_segmentEndNeighborhood_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
    {c : (G.induce (A : Set V)).ConnectedComponent} {w : V} :
    w ∈ segmentEndNeighborhood G A c ↔
      w ∉ A ∧ ∃ (u : V) (hu : u ∈ A),
        u ∈ segmentEnds G A ∧
        (G.induce (A : Set V)).connectedComponentMk ⟨u, hu⟩ = c ∧
        G.Adj u w := by
  classical
  simp only [segmentEndNeighborhood, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨u, ⟨huEnd, huA, huc⟩, huw, hwA⟩
    exact ⟨hwA, u, huA, huEnd, huc, huw⟩
  · rintro ⟨hwA, u, huA, huEnd, huc, huw⟩
    exact ⟨u, ⟨huEnd, huA, huc⟩, huw, hwA⟩

/-- Discrete intermediate value property for walks in `pathGraph k`: every vertex index between the
endpoints of a walk appears in its support. -/
private lemma pathGraph_walk_ivt {k : ℕ} {a b : Fin k}
    (w : (SimpleGraph.pathGraph k).Walk a b) {t : Fin k}
    (hlo : a.val ≤ t.val) (hhi : t.val ≤ b.val) :
    t ∈ w.support := by
  induction w with
  | @nil u =>
    have htu : t = u := Fin.ext (by omega)
    subst htu
    simp
  | @cons u v z huv tail ih =>
    by_cases htu : t = u
    · subst htu
      simp
    · rw [SimpleGraph.pathGraph_adj] at huv
      have htv_lo : v.val ≤ t.val := by
        have htne : t.val ≠ u.val := fun h ↦ htu (Fin.ext h)
        omega
      exact List.mem_cons_of_mem u (ih htv_lo hhi)

/-- **`PathExtensionRule` Safety (`main.tex:457-459`)**: whenever `A ⊂ S` is a proper subset of an
induced `k`-path `S`, for EVERY path segment `c` of `G[A]` (covering both the single-segment case
`ℓ = 1` and the multi-segment case `ℓ ≥ 2` in `main.tex:459`), the combined exclusive neighborhood
`segmentEndNeighborhood G A c` of the endpoints of `c` contains at least one vertex `w ∈ S \ A`.
-/
theorem path_extensionRule_safe [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A S : Finset V} (hAS : A ⊂ S)
    (hS : Nonempty (G.induce (S : Set V) ≃g pathPattern k))
    (c : (G.induce (A : Set V)).ConnectedComponent) :
    ∃ w ∈ segmentEndNeighborhood G A c, w ∈ S \ A := by
  classical
  obtain ⟨e⟩ := hS
  let compA : Finset ↑(A : Set V) :=
    Finset.univ.filter fun x ↦ (G.induce (A : Set V)).connectedComponentMk x = c
  have hcomp_ne : compA.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := c.exists_rep
    exact ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀⟩⟩
  obtain ⟨xmin, hxmin_mem, hxmin_le⟩ :=
    Finset.exists_min_image compA (fun x ↦ (e ⟨x.1, hAS.1 x.2⟩).val) hcomp_ne
  obtain ⟨xmax, hxmax_mem, hxmax_ge⟩ :=
    Finset.exists_max_image compA (fun x ↦ (e ⟨x.1, hAS.1 x.2⟩).val) hcomp_ne
  have hxmin_c : (G.induce (A : Set V)).connectedComponentMk xmin = c :=
    (Finset.mem_filter.1 hxmin_mem).2
  have hxmax_c : (G.induce (A : Set V)).connectedComponentMk xmax = c :=
    (Finset.mem_filter.1 hxmax_mem).2
  set imin : Fin k := e ⟨xmin.1, hAS.1 xmin.2⟩
  set imax : Fin k := e ⟨xmax.1, hAS.1 xmax.2⟩
  have hmin_end : xmin.1 ∈ segmentEnds G A := by
    rw [mem_segmentEnds_iff]
    refine ⟨xmin.2, ?_⟩
    rw [inducedDeg_eq_card_filter]
    have hsub : A.filter (G.Adj xmin.1) ⊆
        if h : imin.val + 1 < k then {(e.symm ⟨imin.val + 1, h⟩).1} else ∅ := by
      intro y hy
      obtain ⟨hyA, hadj⟩ := Finset.mem_filter.1 hy
      have hyc : (G.induce (A : Set V)).connectedComponentMk ⟨y, hyA⟩ = c := by
        rw [← hxmin_c]
        exact (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable
            (show (G.induce (A : Set V)).Adj xmin ⟨y, hyA⟩ from hadj))).symm
      have hge : imin.val ≤ (e ⟨y, hAS.1 hyA⟩).val :=
        hxmin_le ⟨y, hyA⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyc⟩)
      have he_adj : (SimpleGraph.pathGraph k).Adj imin (e ⟨y, hAS.1 hyA⟩) :=
        (e.map_rel_iff (a := ⟨xmin.1, hAS.1 xmin.2⟩) (b := ⟨y, hAS.1 hyA⟩)).2 hadj
      rw [SimpleGraph.pathGraph_adj] at he_adj
      have hsucc : (e ⟨y, hAS.1 hyA⟩).val = imin.val + 1 := by omega
      have hlt : imin.val + 1 < k := hsucc ▸ (e ⟨y, hAS.1 hyA⟩).isLt
      simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
      have heq_fin : e ⟨y, hAS.1 hyA⟩ = ⟨imin.val + 1, hlt⟩ := Fin.ext hsucc
      have := congrArg (fun j ↦ (e.symm j).1) heq_fin
      simpa using this
    have hcard := Finset.card_le_card hsub
    by_cases hlt : imin.val + 1 < k
    · simp only [hlt, ↓reduceDIte, Finset.card_singleton] at hcard; omega
    · simp only [hlt, ↓reduceDIte, Finset.card_empty] at hcard; omega
  have hmax_end : xmax.1 ∈ segmentEnds G A := by
    rw [mem_segmentEnds_iff]
    refine ⟨xmax.2, ?_⟩
    rw [inducedDeg_eq_card_filter]
    have hsub : A.filter (G.Adj xmax.1) ⊆
        if h : 0 < imax.val then {(e.symm ⟨imax.val - 1, by omega⟩).1} else ∅ := by
      intro y hy
      obtain ⟨hyA, hadj⟩ := Finset.mem_filter.1 hy
      have hyc : (G.induce (A : Set V)).connectedComponentMk ⟨y, hyA⟩ = c := by
        rw [← hxmax_c]
        exact (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable
            (show (G.induce (A : Set V)).Adj xmax ⟨y, hyA⟩ from hadj))).symm
      have hle : (e ⟨y, hAS.1 hyA⟩).val ≤ imax.val :=
        hxmax_ge ⟨y, hyA⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyc⟩)
      have he_adj : (SimpleGraph.pathGraph k).Adj imax (e ⟨y, hAS.1 hyA⟩) :=
        (e.map_rel_iff (a := ⟨xmax.1, hAS.1 xmax.2⟩) (b := ⟨y, hAS.1 hyA⟩)).2 hadj
      rw [SimpleGraph.pathGraph_adj] at he_adj
      have hpred : (e ⟨y, hAS.1 hyA⟩).val + 1 = imax.val := by omega
      have hpos : 0 < imax.val := by omega
      simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
      have heq_fin : e ⟨y, hAS.1 hyA⟩ = ⟨imax.val - 1, by omega⟩ :=
        Fin.ext (show (e ⟨y, hAS.1 hyA⟩).val = imax.val - 1 by omega)
      have := congrArg (fun j ↦ (e.symm j).1) heq_fin
      simpa using this
    have hcard := Finset.card_le_card hsub
    by_cases hpos : 0 < imax.val
    · simp only [hpos, ↓reduceDIte, Finset.card_singleton] at hcard; omega
    · simp only [hpos, ↓reduceDIte, Finset.card_empty] at hcard; omega
  by_cases hleft : 0 < imin.val
  · let j : Fin k := ⟨imin.val - 1, by omega⟩
    let wS : ↑(S : Set V) := e.symm j
    have hadj : G.Adj xmin.1 wS.1 := by
      have he_adj : (SimpleGraph.pathGraph k).Adj imin (e wS) := by
        rw [SimpleGraph.pathGraph_adj]
        dsimp [wS]
        rw [RelIso.apply_symm_apply]
        dsimp [j]
        omega
      exact (e.map_rel_iff (a := ⟨xmin.1, hAS.1 xmin.2⟩) (b := wS)).1 he_adj
    have hw_notA : wS.1 ∉ A := by
      intro hwA
      have hwc : (G.induce (A : Set V)).connectedComponentMk ⟨wS.1, hwA⟩ = c := by
        rw [← hxmin_c]
        exact (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable
            (show (G.induce (A : Set V)).Adj xmin ⟨wS.1, hwA⟩ from hadj))).symm
      have hge := hxmin_le ⟨wS.1, hwA⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwc⟩)
      have heq : (⟨wS.1, hAS.1 hwA⟩ : ↑(S : Set V)) = wS := Subtype.ext rfl
      rw [heq] at hge
      dsimp [wS] at hge
      rw [RelIso.apply_symm_apply] at hge
      dsimp [j] at hge
      omega
    refine ⟨wS.1, mem_segmentEndNeighborhood_iff.2 ⟨hw_notA, xmin.1, xmin.2, hmin_end,
      hxmin_c, hadj⟩, Finset.mem_sdiff.2 ⟨wS.2, hw_notA⟩⟩
  · have hright : imax.val + 1 < k := by
      by_contra hnot
      have himin0 : imin.val = 0 := by omega
      have himaxk : imax.val + 1 = k := by
        have := imax.isLt
        omega
      obtain ⟨z, hzS, hz_notA⟩ := Finset.exists_of_ssubset hAS
      have hreach : (G.induce (A : Set V)).Reachable xmin xmax :=
        SimpleGraph.ConnectedComponent.exact (hxmin_c.trans hxmax_c.symm)
      obtain ⟨p⟩ := hreach
      let emb : G.induce (A : Set V) →g SimpleGraph.pathGraph k :=
        { toFun := fun x ↦ e ⟨x.1, hAS.1 x.2⟩
          map_rel' := fun {a b} h ↦
            (e.map_rel_iff (a := ⟨a.1, hAS.1 a.2⟩) (b := ⟨b.1, hAS.1 b.2⟩)).2 h }
      let q : (SimpleGraph.pathGraph k).Walk imin imax := p.map emb
      have htz : e ⟨z, hzS⟩ ∈ q.support :=
        pathGraph_walk_ivt q (by omega) (by have := (e ⟨z, hzS⟩).isLt; omega)
      rw [SimpleGraph.Walk.support_map] at htz
      obtain ⟨x, _, hx⟩ := List.mem_map.1 htz
      have hxz : x.1 = z := Subtype.mk.inj (e.injective hx)
      exact hz_notA (hxz ▸ x.2)
    let j : Fin k := ⟨imax.val + 1, hright⟩
    let wS : ↑(S : Set V) := e.symm j
    have hadj : G.Adj xmax.1 wS.1 := by
      have he_adj : (SimpleGraph.pathGraph k).Adj imax (e wS) := by
        rw [SimpleGraph.pathGraph_adj]
        dsimp [wS]
        rw [RelIso.apply_symm_apply]
        dsimp [j]
        exact Or.inl rfl
      exact (e.map_rel_iff (a := ⟨xmax.1, hAS.1 xmax.2⟩) (b := wS)).1 he_adj
    have hw_notA : wS.1 ∉ A := by
      intro hwA
      have hwc : (G.induce (A : Set V)).connectedComponentMk ⟨wS.1, hwA⟩ = c := by
        rw [← hxmax_c]
        exact (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable
            (show (G.induce (A : Set V)).Adj xmax ⟨wS.1, hwA⟩ from hadj))).symm
      have hle := hxmax_ge ⟨wS.1, hwA⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwc⟩)
      have heq : (⟨wS.1, hAS.1 hwA⟩ : ↑(S : Set V)) = wS := Subtype.ext rfl
      rw [heq] at hle
      dsimp [wS] at hle
      rw [RelIso.apply_symm_apply] at hle
      dsimp [j] at hle
      omega
    refine ⟨wS.1, mem_segmentEndNeighborhood_iff.2 ⟨hw_notA, xmax.1, xmax.2, hmax_end,
      hxmax_c, hadj⟩, Finset.mem_sdiff.2 ⟨wS.2, hw_notA⟩⟩

/-- **`DominationRule` Safety for Paths (`main.tex:455`)**: if `u` is not dominated by `A`, then
any dominating `P_k` extending `A` must contain a vertex of `N_G[u] \ A`. -/
theorem path_dominationRule_safe [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} {u : V}
    (hu : u ∉ closedNeighborFinsetOfSet G A) (hext : IsExtendablePath G k A) :
    ∃ v ∈ closedNeighborFinsetOf G u \ A, IsExtendablePath G k (insert v A) := by
  obtain ⟨S, hAS, hS⟩ := hext
  obtain ⟨v, hvS, hvu⟩ :=
    dominatingSet_inter_closedNeighbor_nonempty (isDominatingPattern_iff.1 hS).1 u
  have hvN : v ∈ closedNeighborFinsetOf G u := by
    rwa [← Finset.mem_coe, coe_closedNeighborFinsetOf]
  have hvnotA : v ∉ A := by
    intro hvA
    apply hu
    rw [mem_closedNeighborFinsetOfSet_iff]
    rcases (mem_closedNeighborSetOf G u v).1 hvu with rfl | hadj
    · exact Or.inl hvA
    · exact Or.inr ⟨v, hvA, hadj⟩
  exact ⟨v, Finset.mem_sdiff.2 ⟨hvN, hvnotA⟩, S, Finset.insert_subset_iff.2 ⟨hvS, hAS⟩, hS⟩

end PathExtensionAndBranching

section PathBnBSolver

variable {V : Type*}

/-- Valid partial `P_k`-assignment state (`main.tex:455`): `|A| ≤ k`, `G[A]` is an induced linear
forest, and `segmentCount G A ≤ (k - |A|) + 1`. Note that at `|A| = k ≥ 1`, this automatically
forces `segmentCount G A = 1`, hence `G[A] ≃g P_k`. -/
def IsPartialPath (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (A : Finset V) : Prop :=
  A.card ≤ k ∧ IsInducedLinearForest G A ∧ segmentCount G A ≤ (k - A.card) + 1

/-- Characterization of `IsPartialPath`. -/
theorem isPartialPath_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {A : Finset V} :
    IsPartialPath G k A ↔
      A.card ≤ k ∧ IsInducedLinearForest G A ∧ segmentCount G A ≤ (k - A.card) + 1 := by
  rfl

/-- Every path-extendable set satisfies `IsPartialPath`. -/
theorem IsExtendablePath.isPartialPath {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {A : Finset V} (h : IsExtendablePath G k A) :
    IsPartialPath G k A := by
  classical
  obtain ⟨S, hAS, hS⟩ := h
  have hScard : S.card = k := by simpa using hS.card_eq
  have hle : A.card ≤ k := hScard ▸ Finset.card_le_card hAS
  have hlf := isInducedLinearForest_of_subset_path hAS (isDominatingPattern_iff.1 hS).2
  have hgap := segmentCount_le_card_sdiff_add_one_of_subset_path hAS
    (isDominatingPattern_iff.1 hS).2
  have hdiff : (S \ A).card = k - A.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hAS
    omega
  exact isPartialPath_iff.2 ⟨hle, hlf, hdiff ▸ hgap⟩

/-- At full cardinality `|A| = k ≥ 1`, `IsPartialPath G k A` implies `G[A] ≃g P_k`. -/
theorem IsPartialPath.iso_pathPattern_of_card_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) {A : Finset V} (hP : IsPartialPath G k A) (hcard : A.card = k) :
    Nonempty (G.induce (A : Set V) ≃g pathPattern k) := by
  classical
  obtain ⟨_, hlf, hgap⟩ := isPartialPath_iff.1 hP
  have hsc_le : segmentCount G A ≤ 1 := by omega
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a₀, ha₀⟩ := hne
  have hsc_pos : 0 < segmentCount G A := by
    rw [segmentCount_eq, Nat.card_pos_iff]
    exact ⟨⟨(G.induce (A : Set V)).connectedComponentMk ⟨a₀, ha₀⟩⟩, inferInstance⟩
  exact connected_linearForest_iso_pathPattern k hk A hlf (by omega) hcard

/-- Branching candidate selection for `BnB-Solver for Paths` (`main.tex:457-459`): chooses the
smaller candidate finset among the minimum-degree `DominationRule` pivot (when an undominated
vertex exists) and the minimum-combined-endpoint-neighborhood `PathExtensionRule` segment, filtered
by `IsPartialPath G k (insert v A)`. -/
noncomputable def pathNextCandidates [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (A : Finset V) : Finset V := by
  classical
  let undom : Finset V := Finset.univ \ closedNeighborFinsetOfSet G A
  let domCand : Option (Finset V) :=
    if h : undom.Nonempty then
      let u := Classical.choose (Finset.exists_min_image undom (fun x ↦ G.degree x) h)
      some (closedNeighborFinsetOf G u \ A)
    else none
  let comps : Finset (G.induce (A : Set V)).ConnectedComponent :=
    @Finset.univ _ (Fintype.ofFinite _)
  let extCand : Option (Finset V) :=
    if h : comps.Nonempty then
      let c := Classical.choose
        (Finset.exists_min_image comps (fun c ↦ (segmentEndNeighborhood G A c).card) h)
      some (segmentEndNeighborhood G A c)
    else none
  let raw : Finset V :=
    match domCand, extCand with
    | some d, some e => if d.card ≤ e.card then d else e
    | some d, none => d
    | none, some e => e
    | none, none => ∅
  exact raw.filter fun v ↦ IsPartialPath G k (insert v A)

/-- Safety of `pathNextCandidates` (`main.tex:457-459`). -/
theorem pathNextCandidates_safe [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V}
    (hAne : A.Nonempty) (hcard : A.card < k) (hext : IsExtendablePath G k A) :
    ∃ v ∈ pathNextCandidates G k A, v ∉ A ∧ IsExtendablePath G k (insert v A) := by
  classical
  unfold pathNextCandidates
  dsimp only
  set undom : Finset V := Finset.univ \ closedNeighborFinsetOfSet G A
  set domCand : Option (Finset V) :=
    if h : undom.Nonempty then
      let u := Classical.choose (Finset.exists_min_image undom (fun x ↦ G.degree x) h)
      some (closedNeighborFinsetOf G u \ A)
    else none
  have hcomps_ne :
      (@Finset.univ (G.induce (A : Set V)).ConnectedComponent (Fintype.ofFinite _)).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne
    exact ⟨(G.induce (A : Set V)).connectedComponentMk ⟨a₀, ha₀⟩,
      @Finset.mem_univ _ (Fintype.ofFinite _) _⟩
  set extCand : Option (Finset V) :=
    if h : (@Finset.univ (G.induce (A : Set V)).ConnectedComponent
        (Fintype.ofFinite _)).Nonempty then
      let c := Classical.choose
        (Finset.exists_min_image
          (@Finset.univ (G.induce (A : Set V)).ConnectedComponent (Fintype.ofFinite _))
          (fun c ↦ (segmentEndNeighborhood G A c).card) h)
      some (segmentEndNeighborhood G A c)
    else none
  have hdom_ok : ∀ d, domCand = some d →
      ∃ v ∈ d, v ∉ A ∧ IsExtendablePath G k (insert v A) := by
    intro d hd
    dsimp only [domCand] at hd
    by_cases hund : undom.Nonempty
    · simp only [hund, ↓reduceDIte, Option.some.injEq] at hd
      subst hd
      set u := Classical.choose (Finset.exists_min_image undom (fun x ↦ G.degree x) hund)
      have hu_mem : u ∈ undom := (Classical.choose_spec
        (Finset.exists_min_image undom (fun x ↦ G.degree x) hund)).1
      have hu_not : u ∉ closedNeighborFinsetOfSet G A := (Finset.mem_sdiff.1 hu_mem).2
      obtain ⟨v, hv, hext'⟩ := path_dominationRule_safe hu_not hext
      exact ⟨v, hv, (Finset.mem_sdiff.1 hv).2, hext'⟩
    · simp only [hund, ↓reduceDIte] at hd
      cases hd
  have hext_ok : ∀ e, extCand = some e →
      ∃ v ∈ e, v ∉ A ∧ IsExtendablePath G k (insert v A) := by
    intro e he
    dsimp only [extCand] at he
    simp only [hcomps_ne, ↓reduceDIte, Option.some.injEq] at he
    subst he
    set c := Classical.choose
      (Finset.exists_min_image
        (@Finset.univ (G.induce (A : Set V)).ConnectedComponent (Fintype.ofFinite _))
        (fun c ↦ (segmentEndNeighborhood G A c).card) hcomps_ne)
    obtain ⟨S, hAS, hS⟩ := hext
    have hScard : S.card = k := by simpa using hS.card_eq
    have hssub : A ⊂ S :=
      Finset.ssubset_iff_subset_ne.2 ⟨hAS, fun heq ↦ by rw [heq] at hcard; omega⟩
    obtain ⟨w, hwN, hwSA⟩ :=
      path_extensionRule_safe hssub (isDominatingPattern_iff.1 hS).2 c
    obtain ⟨hwS, hw_notA⟩ := Finset.mem_sdiff.1 hwSA
    exact ⟨w, hwN, hw_notA, S, Finset.insert_subset_iff.2 ⟨hwS, hAS⟩, hS⟩
  have hraw : ∃ v ∈ (match domCand, extCand with
      | some d, some e => if d.card ≤ e.card then d else e
      | some d, none => d
      | none, some e => e
      | none, none => ∅), v ∉ A ∧ IsExtendablePath G k (insert v A) := by
    cases hd : domCand with
    | none =>
      cases he : extCand with
      | none =>
        dsimp only [extCand] at he
        simp [hcomps_ne] at he
      | some e => exact hext_ok e he
    | some d =>
      cases he : extCand with
      | none => exact hdom_ok d hd
      | some e =>
        dsimp only
        split_ifs
        · exact hdom_ok d hd
        · exact hext_ok e he
  obtain ⟨v, hv_raw, hv_notA, hext'⟩ := hraw
  refine ⟨v, ?_, hv_notA, hext'⟩
  rw [Finset.mem_filter]
  exact ⟨hv_raw, hext'.isPartialPath⟩

/-- Recursive Branch-and-Bound extension procedure for `P_k` (`main.tex:454-460`) with `3`-scattered
pruning and `pathNextCandidates`. -/
noncomputable def pathBnBExtend [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    ℕ → Finset V → Option (Finset V)
  | 0, A =>
      if A.card = k ∧ G.IsDominatingSet (A : Set V) then some A else none
  | fuel + 1, A =>
      if A.card = k then
        if G.IsDominatingSet (A : Set V) then some A else none
      else if k < A.card + (undominatedThreeScattered G S A).card then
        none
      else
        (pathNextCandidates G k A).toList.findSome? fun v ↦
          pathBnBExtend G k S fuel (insert v A)

/-- Soundness of `pathBnBExtend`. -/
theorem pathBnBExtend_sound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {S : Finset V} :
    ∀ (fuel : ℕ) (A : Finset V),
      IsPartialPath G k A →
      ∀ M : Finset V, pathBnBExtend G k S fuel A = some M →
        IsDominatingPattern G (pathPattern k) (M : Set V)
  | 0, A, hP, M, hres => by
      simp only [pathBnBExtend] at hres
      split_ifs at hres with h
      injection hres with hAM
      subst hAM
      exact isDominatingPattern_iff.2 ⟨h.2, hP.iso_pathPattern_of_card_eq hk h.1⟩
  | fuel + 1, A, hP, M, hres => by
      classical
      simp only [pathBnBExtend] at hres
      by_cases hcard : A.card = k
      · simp only [hcard, ↓reduceIte] at hres
        by_cases hdom : G.IsDominatingSet (A : Set V)
        · simp only [hdom, ↓reduceIte, Option.some.injEq] at hres
          subst hres
          exact isDominatingPattern_iff.2 ⟨hdom, hP.iso_pathPattern_of_card_eq hk hcard⟩
        · simp only [hdom, ↓reduceIte] at hres
          cases hres
      · simp only [hcard, ↓reduceIte] at hres
        by_cases hprune : k < A.card + (undominatedThreeScattered G S A).card
        · simp only [hprune, ↓reduceIte] at hres
          cases hres
        · simp only [hprune, ↓reduceIte] at hres
          obtain ⟨_, v, _, hsplit, hrec, _⟩ := List.findSome?_eq_some_iff.1 hres
          have hv_cand : v ∈ pathNextCandidates G k A :=
            Finset.mem_toList.1 (by rw [hsplit]; simp)
          have hP' : IsPartialPath G k (insert v A) := by
            unfold pathNextCandidates at hv_cand
            exact (Finset.mem_filter.1 hv_cand).2
          exact pathBnBExtend_sound hk fuel (insert v A) hP' M hrec

/-- Completeness of `pathBnBExtend` whenever `fuel ≥ k - A.card` and `A` is nonempty. -/
theorem pathBnBExtend_complete [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {S : Finset V} (hS : IsThreeScattered G (S : Set V)) :
    ∀ (fuel : ℕ) (A : Finset V),
      A.Nonempty →
      k - A.card ≤ fuel →
      IsExtendablePath G k A →
      (pathBnBExtend G k S fuel A).isSome = true
  | 0, A, _, hfuel, hext => by
      obtain ⟨T, hAT, hT⟩ := hext
      have hTcard : T.card = k := by simpa using hT.card_eq
      have hle : A.card ≤ k := hTcard ▸ Finset.card_le_card hAT
      have heq : A.card = k := by omega
      have hATeq : A = T := Finset.eq_of_subset_of_card_le hAT (by omega)
      subst hATeq
      simp [pathBnBExtend, heq, (isDominatingPattern_iff.1 hT).1]
  | fuel + 1, A, hAne, hfuel, hext => by
      simp only [pathBnBExtend]
      by_cases hcard : A.card = k
      · obtain ⟨T, hAT, hT⟩ := hext
        have hTcard : T.card = k := by simpa using hT.card_eq
        have hATeq : A = T := Finset.eq_of_subset_of_card_le hAT (by omega)
        subst hATeq
        simp [hcard, (isDominatingPattern_iff.1 hT).1]
      · have hlt : A.card < k := by
          obtain ⟨T, hAT, hT⟩ := hext
          have hTcard : T.card = k := by simpa using hT.card_eq
          have hle : A.card ≤ k := hTcard ▸ Finset.card_le_card hAT
          omega
        have hnot_prune : ¬ (k < A.card + (undominatedThreeScattered G S A).card) := by
          intro hgt
          obtain ⟨T, hAT, hT⟩ := hext
          have hTcard : T.card = k := by simpa using hT.card_eq
          exact no_dominatingSet_of_undominated_threeScattered_gt hS hgt
            ⟨T, hAT, by omega, (isDominatingPattern_iff.1 hT).1⟩
        simp only [hcard, ↓reduceIte, hnot_prune]
        obtain ⟨v, hv_cand, hv_notA, hext'⟩ := pathNextCandidates_safe hAne hlt hext
        have hcard' : (insert v A).card = A.card + 1 := Finset.card_insert_of_notMem hv_notA
        have hrec := pathBnBExtend_complete hS fuel (insert v A)
          (Finset.insert_nonempty v A) (by omega) hext'
        obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 hrec
        have hmem_list : v ∈ (pathNextCandidates G k A).toList := Finset.mem_toList.2 hv_cand
        cases hfind : (pathNextCandidates G k A).toList.findSome?
            (fun u ↦ pathBnBExtend G k S fuel (insert u A)) with
        | some _ => rfl
        | none =>
          have hnone := List.findSome?_eq_none_iff.1 hfind v hmem_list
          rw [hM] at hnone
          cases hnone

/-- Complete `BnB-Solver for Paths` (`main.tex:454-460`): branches from `N_G[v₀]` (for any start
vertex `v₀`, e.g., a minimum-degree vertex) and searches with `pathBnBExtend`. -/
noncomputable def pathBnBSolve [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v₀ : V) (S : Finset V) :
    Option (Finset V) :=
  (closedNeighborFinsetOf G v₀).toList.findSome? fun u ↦
    pathBnBExtend G k S (k - 1) {u}

/-- **Full Correctness of `BnB-Solver for Paths` (`main.tex:454-460`)**: for any `k ≥ 1`, any start
vertex `v₀ : V`, and any `3`-scattered set `S`, `pathBnBSolve G k v₀ S` returns `some M` iff `G`
admits a dominating `k`-path `P_k`. -/
theorem pathBnBSolve_isSome_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (v₀ : V)
    {S : Finset V} (hS : IsThreeScattered G (S : Set V)) :
    (pathBnBSolve G k v₀ S).isSome = true ↔ HasDominatingPattern G (pathPattern k) := by
  classical
  constructor
  · intro h
    obtain ⟨M, hM_all⟩ := Option.isSome_iff_exists.1 h
    unfold pathBnBSolve at hM_all
    obtain ⟨_, u, _, _, hM, _⟩ := List.findSome?_eq_some_iff.1 hM_all
    have hsingle : IsPartialPath G k ({u} : Finset V) := by
      refine isPartialPath_iff.2 ⟨by simp; omega, isInducedLinearForest_singleton G u, ?_⟩
      rw [segmentCount_singleton, Finset.card_singleton]
      omega
    exact hasDominatingPattern_iff.2
      ⟨(M : Set V), pathBnBExtend_sound hk (S := S) (k - 1) {u} hsingle M hM⟩
  · intro hhas
    obtain ⟨T, hT⟩ := hasDominatingPattern_iff.1 hhas
    let M : Finset V := T.toFinset
    have hMT : (M : Set V) = T := Set.coe_toFinset T
    have hM : IsDominatingPattern G (pathPattern k) (M : Set V) := hMT.symm ▸ hT
    obtain ⟨u, huM, huv₀⟩ :=
      dominatingSet_inter_closedNeighbor_nonempty (isDominatingPattern_iff.1 hM).1 v₀
    have huN : u ∈ closedNeighborFinsetOf G v₀ := by
      rwa [← Finset.mem_coe, coe_closedNeighborFinsetOf]
    have hext1 : IsExtendablePath G k ({u} : Finset V) :=
      ⟨M, Finset.singleton_subset_iff.2 huM, hM⟩
    have hrec := pathBnBExtend_complete hS (k - 1) {u} (Finset.singleton_nonempty u)
      (by simp) hext1
    obtain ⟨M', hM'⟩ := Option.isSome_iff_exists.1 hrec
    unfold pathBnBSolve
    cases hfind : (closedNeighborFinsetOf G v₀).toList.findSome?
        (fun w ↦ pathBnBExtend G k S (k - 1) {w}) with
    | some _ => rfl
    | none =>
      have hnone := List.findSome?_eq_none_iff.1 hfind u (Finset.mem_toList.2 huN)
      rw [hM'] at hnone
      cases hnone

end PathBnBSolver

end Papers.arxiv_2510_12232
