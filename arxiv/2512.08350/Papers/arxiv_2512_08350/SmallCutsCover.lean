module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "A tight example for
   approximation ratio 5 for covering small cuts by the primal-dual method", arXiv:2512.08350,
   https://arxiv.org/abs/2512.08350. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.WeightedCut.Multigraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Small Cuts Cover and the WGMV Primal-Dual Algorithm

This module formalizes the **Small Cuts Cover** problem and the primal-dual algorithm of
Williamson, Goemans, Mihail, and Vazirani (WGMV) for covering an arbitrary set family
`ℱ : Finset (Finset V)` on a finite vertex set `V` by a min-cost link set, following
Sections 1–2 of Zeev Nutov, *"A tight example for approximation ratio 5 for covering small cuts
by the primal-dual method"* (`arXiv:2512.08350`).

We build directly on `Cslib.Multigraph` (`CslibFrontier.Foundations.Combinatorics.Multigraph`)
and `Cslib.WeightedCut` (`CslibFrontier.Foundations.Combinatorics.WeightedCut`):
- an undirected multigraph `G = (V, E)` is represented by its endpoint map `ends : E → Sym2 V`,
- its edge cut `δ(S)` is `Cslib.Multigraph.edgeCut ends S`,
- its cut degree `d(S)` is `#(Cslib.Multigraph.edgeCut ends S)`,
- proper cuts `∅ ≠ S ⊂ V` are `Cslib.WeightedCut.IsNonTrivialCut S`.

## Main definitions

- `Papers.arxiv_2512_08350.smallCuts`: the family `ℱ = {∅ ≠ S ⊂ V : d(S) < k}` of small cuts.
- `Papers.arxiv_2512_08350.cores`: inclusion-minimal sets (`ℱ`-cores) of a set family `ℱ`.
- `Papers.arxiv_2512_08350.CoversFamily`, `Papers.arxiv_2512_08350.IsMinimalCover`:
  covering and inclusion-minimal feasible solutions.
- `Papers.arxiv_2512_08350.linkCost`, `Papers.arxiv_2512_08350.optCost`: link-set cost and
  optimal feasible cost `opt`.
- `Papers.arxiv_2512_08350.dualLoad`, `Papers.arxiv_2512_08350.IsDualFeasible`,
  `Papers.arxiv_2512_08350.IsTight`: the dual LP **(D)** and tightness.
- `Papers.arxiv_2512_08350.WGMVPhase1`, `Papers.arxiv_2512_08350.reverseDelete`,
  `Papers.arxiv_2512_08350.WGMVRun`: Phase 1 (uniform dual growth on uncovered cores),
  Phase 2 (reverse delete), and full WGMV primal-dual execution.

## Main results

- `Papers.arxiv_2512_08350.disjoint_of_mem_cores_smallCuts`: distinct cores of `smallCuts` are
  pairwise disjoint (via posimodularity of `Cslib.WeightedCut.cutWeight`).
- `Papers.arxiv_2512_08350.weak_duality`, `Papers.arxiv_2512_08350.sum_dual_le_optCost`:
  LP weak duality `∑ S ∈ ℱ, y S ≤ linkCost cost J` and `≤ optCost`.
- `Papers.arxiv_2512_08350.IsMaxDualStep.unique`: the uniform dual step `Δ` in each Phase 1
  iteration is uniquely determined.
- `Papers.arxiv_2512_08350.WGMVRun.isMinimalCover`: every WGMV output is an inclusion-minimal
  feasible solution.
-/

public section

namespace Papers.arxiv_2512_08350

open Finset Cslib.Multigraph Cslib.WeightedCut

section SetFamily

variable {V : Type*} [DecidableEq V]

/-- The family `ℱ^r = {S ∈ ℱ : r ∉ S}` of sets in `ℱ` not containing a root vertex `r`. -/
def cutsWithout (ℱ : Finset (Finset V)) (r : V) : Finset (Finset V) :=
  ℱ.filter fun S ↦ r ∉ S

/-- Membership characterization for `cutsWithout`. -/
theorem mem_cutsWithout {ℱ : Finset (Finset V)} {r : V} {S : Finset V} :
    S ∈ cutsWithout ℱ r ↔ S ∈ ℱ ∧ r ∉ S := by
  simp [cutsWithout]

/-- The family `ℱ^r_C = {S ∈ ℱ : r ∉ S, C ⊆ S}` of sets in `ℱ` containing `C` and not `r`. -/
def cutsContainingWithout (ℱ : Finset (Finset V)) (C : Finset V) (r : V) : Finset (Finset V) :=
  ℱ.filter fun S ↦ r ∉ S ∧ C ⊆ S

/-- Membership characterization for `cutsContainingWithout`. -/
theorem mem_cutsContainingWithout {ℱ : Finset (Finset V)} {C : Finset V} {r : V} {S : Finset V} :
    S ∈ cutsContainingWithout ℱ C r ↔ S ∈ ℱ ∧ r ∉ S ∧ C ⊆ S := by
  simp [cutsContainingWithout]

/-- An inclusion-minimal set in a set family `ℱ` (an `ℱ`-core). -/
def IsCore (ℱ : Finset (Finset V)) (S : Finset V) : Prop :=
  S ∈ ℱ ∧ ∀ T ∈ ℱ, T ⊆ S → T = S

omit [DecidableEq V] in
/-- Characterization of `IsCore`. -/
theorem isCore_iff {ℱ : Finset (Finset V)} {S : Finset V} :
    IsCore ℱ S ↔ S ∈ ℱ ∧ ∀ T ∈ ℱ, T ⊆ S → T = S :=
  Iff.rfl

/-- The finset `𝒞` of all `ℱ`-cores of a set family `ℱ`. -/
noncomputable def cores (ℱ : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact ℱ.filter fun S ↦ ∀ T ∈ ℱ, T ⊆ S → T = S

/-- Membership characterization for `cores`. -/
theorem mem_cores {ℱ : Finset (Finset V)} {S : Finset V} :
    S ∈ cores ℱ ↔ IsCore ℱ S := by
  classical
  simp [cores, IsCore]

/-- Every core of `ℱ` belongs to `ℱ`. -/
theorem cores_subset (ℱ : Finset (Finset V)) : cores ℱ ⊆ ℱ := by
  intro S hS
  exact (mem_cores.mp hS).1

/-- Every set in `ℱ` contains an `ℱ`-core. -/
theorem exists_core_subset {ℱ : Finset (Finset V)} {S : Finset V} (hS : S ∈ ℱ) :
    ∃ C ∈ cores ℱ, C ⊆ S := by
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hmin : ∀ T ∈ ℱ, T ⊆ S → T = S
    · exact ⟨S, mem_cores.mpr ⟨hS, hmin⟩, Subset.rfl⟩
    · push Not at hmin
      rcases hmin with ⟨T, hT, hTS, hne⟩
      have hss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩
      have hlt : #T < n := hn ▸ card_lt_card hss
      rcases ih #T hlt hT rfl with ⟨C, hC, hCT⟩
      exact ⟨C, hC, hCT.trans hTS⟩

end SetFamily

section SmallCuts

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- An unordered pair `s(a, b)` crosses a vertex set `S` iff `a ∈ S ↔ b ∉ S`. -/
theorem exists_crosses_mk_iff {S : Finset V} {a b : V} :
    (∃ u ∈ S, ∃ v ∈ Sᶜ, s(a, b) = s(u, v)) ↔ (a ∈ S ↔ b ∉ S) := by
  constructor
  · rintro ⟨u, hu, v, hv, heq⟩
    rw [Finset.mem_compl] at hv
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iff_of_true hu hv
    · exact iff_of_false hv (not_not.mpr hu)
  · intro h
    by_cases ha : a ∈ S
    · exact ⟨a, ha, b, Finset.mem_compl.mpr (h.mp ha), rfl⟩
    · have hb : b ∈ S := by
        by_contra hnb
        exact ha (h.mpr hnb)
      exact ⟨b, hb, a, Finset.mem_compl.mpr ha, Sym2.eq_swap⟩

/-- For a multigraph whose edges are indexed as a sigma type `Σ i : ι, Fin (mult i)` with
endpoints `kindEnds i`, the cut size `d(S)` equals the sum of `mult i` over bundles `i`
whose endpoints cross `S`. -/
theorem card_edgeCut_sigma {ι : Type*} [Fintype ι]
    (mult : ι → ℕ) (kindEnds : ι → Sym2 V) (S : Finset V) :
    #(edgeCut (fun e : Σ i : ι, Fin (mult i) ↦ kindEnds e.1) S) =
      ∑ i : ι, if ∃ u ∈ S, ∃ v ∈ Sᶜ, kindEnds i = s(u, v) then mult i else 0 := by
  classical
  have hcut : edgeCut (fun e : Σ i : ι, Fin (mult i) ↦ kindEnds e.1) S =
      (Finset.univ.filter fun i : ι ↦ ∃ u ∈ S, ∃ v ∈ Sᶜ, kindEnds i = s(u, v)).sigma
        fun i ↦ (Finset.univ : Finset (Fin (mult i))) := by
    ext ⟨i, j⟩
    simp [mem_edgeCut]
  rw [hcut, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_filter]

/-- The family `ℱ = {∅ ≠ S ⊂ V : d(S) < k}` of small cuts of the multigraph `ends : E → Sym2 V`
with threshold `k`. -/
noncomputable def smallCuts (ends : E → Sym2 V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S ↦ IsNonTrivialCut S ∧ #(edgeCut ends S) < k

/-- Membership characterization for `smallCuts`. -/
theorem mem_smallCuts {ends : E → Sym2 V} {k : ℕ} {S : Finset V} :
    S ∈ smallCuts ends k ↔ IsNonTrivialCut S ∧ #(edgeCut ends S) < k := by
  classical
  simp [smallCuts]

/-- A cut is small iff its complement is small (`ℱ` is symmetric). -/
theorem compl_mem_smallCuts_iff (ends : E → Sym2 V) (k : ℕ) (S : Finset V) :
    Sᶜ ∈ smallCuts ends k ↔ S ∈ smallCuts ends k := by
  simp only [mem_smallCuts, edgeCut_compl]
  have hnt : IsNonTrivialCut Sᶜ ↔ IsNonTrivialCut S := by
    rw [Finset.compl_eq_univ_sdiff]
    constructor
    · intro h
      have h' := isNonTrivialCut_compl h
      rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] at h'
    · exact isNonTrivialCut_compl
  exact and_congr_left' hnt

/-- Posimodularity of the edge-cut size function `#(edgeCut ends ·)` on any finite multigraph. -/
theorem card_edgeCut_sdiff_add_le (ends : E → Sym2 V) (A B : Finset V) :
    #(edgeCut ends (A \ B)) + #(edgeCut ends (B \ A)) ≤
      #(edgeCut ends A) + #(edgeCut ends B) := by
  simp only [← cutWeight_weightMatrix ends]
  exact cutWeight_sdiff_add_cutWeight_sdiff_le (isMultigraph_weightMatrix ends) A B

/-- Distinct `ℱ`-cores of the small-cut family of any finite multigraph are pairwise disjoint. -/
theorem disjoint_of_mem_cores_smallCuts {ends : E → Sym2 V} {k : ℕ} {A B : Finset V}
    (hA : A ∈ cores (smallCuts ends k)) (hB : B ∈ cores (smallCuts ends k)) (hne : A ≠ B) :
    Disjoint A B := by
  by_contra hnd
  rw [Finset.not_disjoint_iff] at hnd
  rcases hnd with ⟨v, hvA, hvB⟩
  rcases mem_cores.mp hA with ⟨hA_mem, hA_min⟩
  rcases mem_cores.mp hB with ⟨hB_mem, hB_min⟩
  rcases mem_smallCuts.mp hA_mem with ⟨hA_nt, hA_lt⟩
  rcases mem_smallCuts.mp hB_mem with ⟨hB_nt, hB_lt⟩
  have hAB_ne : (A \ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (hB_min A hA_mem hemp)
  have hBA_ne : (B \ A).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (hA_min B hB_mem hemp).symm
  have hAB_nt : IsNonTrivialCut (A \ B) := by
    refine ⟨hAB_ne, fun huniv ↦ ?_⟩
    have hv : v ∈ A \ B := huniv ▸ Finset.mem_univ v
    exact (Finset.mem_sdiff.mp hv).2 hvB
  have hBA_nt : IsNonTrivialCut (B \ A) := by
    refine ⟨hBA_ne, fun huniv ↦ ?_⟩
    have hv : v ∈ B \ A := huniv ▸ Finset.mem_univ v
    exact (Finset.mem_sdiff.mp hv).2 hvA
  have hAB_ge : k ≤ #(edgeCut ends (A \ B)) := by
    by_contra hlt
    push Not at hlt
    have hmem : A \ B ∈ smallCuts ends k := mem_smallCuts.mpr ⟨hAB_nt, hlt⟩
    have heq : A \ B = A := hA_min (A \ B) hmem sdiff_subset
    exact (Finset.mem_sdiff.mp (heq ▸ hvA)).2 hvB
  have hBA_ge : k ≤ #(edgeCut ends (B \ A)) := by
    by_contra hlt
    push Not at hlt
    have hmem : B \ A ∈ smallCuts ends k := mem_smallCuts.mpr ⟨hBA_nt, hlt⟩
    have heq : B \ A = B := hB_min (B \ A) hmem sdiff_subset
    exact (Finset.mem_sdiff.mp (heq ▸ hvB)).2 hvA
  have hpos := card_edgeCut_sdiff_add_le ends A B
  omega

end SmallCuts

section LinkCost

variable {L : Type*}

/-- Total cost `c(J) = ∑_{e ∈ J} c_e` of a link set `J`. -/
def linkCost (cost : L → ℝ) (J : Finset L) : ℝ :=
  ∑ e ∈ J, cost e

/-- The empty link set has cost `0`. -/
@[simp]
theorem linkCost_empty (cost : L → ℝ) : linkCost cost ∅ = 0 :=
  Finset.sum_empty

/-- A singleton link set `{e}` has cost `cost e`. -/
@[simp]
theorem linkCost_singleton (cost : L → ℝ) (e : L) : linkCost cost {e} = cost e :=
  Finset.sum_singleton cost e

/-- Inserting a fresh link adds its cost. -/
theorem linkCost_insert [DecidableEq L] {cost : L → ℝ} {J : Finset L} {e : L} (he : e ∉ J) :
    linkCost cost (insert e J) = cost e + linkCost cost J :=
  Finset.sum_insert he

/-- Cost is additive over disjoint unions of link sets. -/
theorem linkCost_union [DecidableEq L] {cost : L → ℝ} {J₁ J₂ : Finset L} (h : Disjoint J₁ J₂) :
    linkCost cost (J₁ ∪ J₂) = linkCost cost J₁ + linkCost cost J₂ :=
  Finset.sum_union h

/-- Cost of an injective image of links equals the sum over the index set. -/
theorem linkCost_image [DecidableEq L] {ι : Type*} {cost : L → ℝ} {s : Finset ι}
    {f : ι → L} (hf : Set.InjOn f s) :
    linkCost cost (s.image f) = ∑ x ∈ s, cost (f x) :=
  Finset.sum_image hf

/-- Congruence for `linkCost` when two cost functions agree on `J`. -/
theorem linkCost_congr {cost₁ cost₂ : L → ℝ} {J : Finset L}
    (h : ∀ e ∈ J, cost₁ e = cost₂ e) :
    linkCost cost₁ J = linkCost cost₂ J :=
  Finset.sum_congr rfl h

end LinkCost

section CoveringAndOpt

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]

/-- A link set `J` covers a cut `S` if some link in `J` has exactly one endpoint in `S`. -/
def CoversCut (linkEnds : L → Sym2 V) (J : Finset L) (S : Finset V) : Prop :=
  ∃ e ∈ J, e ∈ edgeCut linkEnds S

/-- Characterization of `CoversCut`. -/
theorem coversCut_iff {linkEnds : L → Sym2 V} {J : Finset L} {S : Finset V} :
    CoversCut linkEnds J S ↔ ∃ e ∈ J, e ∈ edgeCut linkEnds S :=
  Iff.rfl

/-- A link set `J` covers a set family `ℱ` if it covers every set `S ∈ ℱ`. -/
def CoversFamily (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V)) (J : Finset L) : Prop :=
  ∀ S ∈ ℱ, CoversCut linkEnds J S

/-- Characterization of `CoversFamily`. -/
theorem coversFamily_iff {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)} {J : Finset L} :
    CoversFamily linkEnds ℱ J ↔ ∀ S ∈ ℱ, CoversCut linkEnds J S :=
  Iff.rfl

/-- `CoversCut` is monotone in the link set `J`. -/
theorem CoversCut.mono {linkEnds : L → Sym2 V} {J₁ J₂ : Finset L} {S : Finset V}
    (h : CoversCut linkEnds J₁ S) (hsub : J₁ ⊆ J₂) : CoversCut linkEnds J₂ S :=
  let ⟨e, he, hcut⟩ := h; ⟨e, hsub he, hcut⟩

/-- `CoversFamily` is monotone in the link set `J`. -/
theorem CoversFamily.mono {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)} {J₁ J₂ : Finset L}
    (h : CoversFamily linkEnds ℱ J₁) (hsub : J₁ ⊆ J₂) : CoversFamily linkEnds ℱ J₂ :=
  fun S hS ↦ (h S hS).mono hsub

/-- Covering a cut `S` is equivalent to covering its complement `Sᶜ`. -/
theorem coversCut_compl_iff (linkEnds : L → Sym2 V) (J : Finset L) (S : Finset V) :
    CoversCut linkEnds J Sᶜ ↔ CoversCut linkEnds J S := by
  simp only [CoversCut, edgeCut_compl]

/-- For a symmetric family `ℱ` (such as `smallCuts`), covering `ℱ` is equivalent to covering
`ℱ^r = cutsWithout ℱ r`. -/
theorem coversFamily_iff_cutsWithout {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)}
    (hsymm : ∀ S, Sᶜ ∈ ℱ ↔ S ∈ ℱ) (r : V) (J : Finset L) :
    CoversFamily linkEnds ℱ J ↔ CoversFamily linkEnds (cutsWithout ℱ r) J := by
  constructor
  · intro h S hS
    exact h S (mem_cutsWithout.mp hS).1
  · intro h S hS
    by_cases hr : r ∈ S
    · rw [← coversCut_compl_iff]
      apply h Sᶜ
      rw [mem_cutsWithout]
      exact ⟨(hsymm S).mpr hS, by simp [hr]⟩
    · exact h S (mem_cutsWithout.mpr ⟨hS, hr⟩)

/-- A link set `J` is an inclusion-minimal feasible cover of `ℱ` if `J` covers `ℱ` and deleting
any single link from `J` yields an infeasible set. -/
def IsMinimalCover [DecidableEq L] (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V))
    (J : Finset L) : Prop :=
  CoversFamily linkEnds ℱ J ∧ ∀ e ∈ J, ¬ CoversFamily linkEnds ℱ (J.erase e)

/-- Characterization of `IsMinimalCover`. -/
theorem isMinimalCover_iff [DecidableEq L] {linkEnds : L → Sym2 V}
    {ℱ : Finset (Finset V)} {J : Finset L} :
    IsMinimalCover linkEnds ℱ J ↔
      CoversFamily linkEnds ℱ J ∧ ∀ e ∈ J, ¬ CoversFamily linkEnds ℱ (J.erase e) :=
  Iff.rfl

/-- An inclusion-minimal cover is in particular a feasible cover. -/
theorem IsMinimalCover.covers [DecidableEq L] {linkEnds : L → Sym2 V}
    {ℱ : Finset (Finset V)} {J : Finset L} (h : IsMinimalCover linkEnds ℱ J) :
    CoversFamily linkEnds ℱ J :=
  h.1

/-- Equivalent characterization of `IsMinimalCover` in terms of proper subsets. -/
theorem isMinimalCover_iff_ssubset [DecidableEq L] {linkEnds : L → Sym2 V}
    {ℱ : Finset (Finset V)} {J : Finset L} :
    IsMinimalCover linkEnds ℱ J ↔
      CoversFamily linkEnds ℱ J ∧ ∀ J' ⊂ J, ¬ CoversFamily linkEnds ℱ J' := by
  constructor
  · rintro ⟨hcov, hmin⟩
    refine ⟨hcov, fun J' hss hcov' ↦ ?_⟩
    obtain ⟨e, heJ, heJ'⟩ := Finset.exists_of_ssubset hss
    have hsub : J' ⊆ J.erase e := Finset.subset_erase.mpr ⟨hss.subset, heJ'⟩
    exact hmin e heJ (hcov'.mono hsub)
  · rintro ⟨hcov, hmin⟩
    exact ⟨hcov, fun e he ↦ hmin (J.erase e) (Finset.erase_ssubset he)⟩

/-- The optimal solution cost `opt = min { c(J) : J ⊆ L covers ℱ }`, defined as the infimum over
feasible link sets. -/
noncomputable def optCost (linkEnds : L → Sym2 V) (cost : L → ℝ) (ℱ : Finset (Finset V)) : ℝ :=
  sInf (linkCost cost '' {J : Finset L | CoversFamily linkEnds ℱ J})

/-- The optimal cost is at most the cost of any feasible cover `J`. -/
theorem optCost_le_of_covers {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {J : Finset L} (hJ : CoversFamily linkEnds ℱ J) :
    optCost linkEnds cost ℱ ≤ linkCost cost J := by
  apply csInf_le
  · exact (Set.toFinite _).bddBelow
  · exact ⟨J, hJ, rfl⟩

/-- If `ℱ` admits a feasible cover and every feasible cover has cost at least `m`, then
`m ≤ optCost`. -/
theorem le_optCost_of_forall_covers {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {m : ℝ} (hne : ∃ J : Finset L, CoversFamily linkEnds ℱ J)
    (hbound : ∀ J : Finset L, CoversFamily linkEnds ℱ J → m ≤ linkCost cost J) :
    m ≤ optCost linkEnds cost ℱ := by
  apply le_csInf
  · rcases hne with ⟨J, hJ⟩
    exact ⟨linkCost cost J, J, hJ, rfl⟩
  · rintro _ ⟨J, hJ, rfl⟩
    exact hbound J hJ

/-- The uncovered sub-family of `ℱ` with respect to a link set `J`. -/
noncomputable def uncovered (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V)) (J : Finset L) :
    Finset (Finset V) := by
  classical
  exact ℱ.filter fun S ↦ ¬ CoversCut linkEnds J S

/-- Membership characterization for `uncovered`. -/
theorem mem_uncovered {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)} {J : Finset L}
    {S : Finset V} :
    S ∈ uncovered linkEnds ℱ J ↔ S ∈ ℱ ∧ ¬ CoversCut linkEnds J S := by
  classical
  simp [uncovered]

/-- `uncovered` is always a subset of `ℱ`. -/
theorem uncovered_subset (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V)) (J : Finset L) :
    uncovered linkEnds ℱ J ⊆ ℱ := by
  intro S hS
  exact (mem_uncovered.mp hS).1

/-- `J` covers `ℱ` iff `uncovered` is empty. -/
theorem uncovered_eq_empty_iff {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)} {J : Finset L} :
    uncovered linkEnds ℱ J = ∅ ↔ CoversFamily linkEnds ℱ J := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_uncovered, CoversFamily]
  push Not
  rfl

/-- With no links selected (`J = ∅`), every set in `ℱ` is uncovered. -/
@[simp]
theorem uncovered_empty (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V)) :
    uncovered linkEnds ℱ ∅ = ℱ := by
  ext S
  simp [mem_uncovered, CoversCut]

end CoveringAndOpt

section RaiseDual

variable {V : Type*} [DecidableEq V]

/-- Uniformly raise dual variables on a family `𝒞` by step size `Δ`. -/
def raiseDual (𝒞 : Finset (Finset V)) (Δ : ℝ) (y : Finset V → ℝ) : Finset V → ℝ :=
  fun S ↦ y S + if S ∈ 𝒞 then Δ else 0

/-- Evaluation of `raiseDual` on a set `S ∈ 𝒞`. -/
@[simp]
theorem raiseDual_apply_of_mem {𝒞 : Finset (Finset V)} {Δ : ℝ} {y : Finset V → ℝ}
    {S : Finset V} (hS : S ∈ 𝒞) :
    raiseDual 𝒞 Δ y S = y S + Δ := by
  simp [raiseDual, hS]

/-- Evaluation of `raiseDual` on a set `S ∉ 𝒞`. -/
@[simp]
theorem raiseDual_apply_of_notMem {𝒞 : Finset (Finset V)} {Δ : ℝ} {y : Finset V → ℝ}
    {S : Finset V} (hS : S ∉ 𝒞) :
    raiseDual 𝒞 Δ y S = y S := by
  simp [raiseDual, hS]

/-- `raiseDual` preserves nonnegativity when `Δ ≥ 0`. -/
theorem raiseDual_nonneg {𝒞 : Finset (Finset V)} {Δ : ℝ} {y : Finset V → ℝ}
    (hy : ∀ S, 0 ≤ y S) (hΔ : 0 ≤ Δ) (S : Finset V) :
    0 ≤ raiseDual 𝒞 Δ y S := by
  by_cases hS : S ∈ 𝒞
  · rw [raiseDual_apply_of_mem hS]; linarith [hy S]
  · rw [raiseDual_apply_of_notMem hS]; exact hy S

end RaiseDual

section DualAndWGMV

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- The dual load `∑_{S ∈ ℱ, e ∈ δ(S)} y_S` on a link `e` under dual variables `y`. -/
def dualLoad (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V)) (y : Finset V → ℝ) (e : L) : ℝ :=
  ∑ S ∈ ℱ.filter fun S ↦ e ∈ edgeCut linkEnds S, y S

/-- The zero dual vector induces zero dual load on every link. -/
@[simp]
theorem dualLoad_zero (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V)) (e : L) :
    dualLoad linkEnds ℱ (fun _ ↦ 0) e = 0 := by
  simp [dualLoad]

/-- Feasibility of a dual vector `y` for the standard dual LP **(D)**:
nonnegative, supported on `ℱ`, and `∑_{S ∈ ℱ, e ∈ δ(S)} y_S ≤ c_e` for every link `e`. -/
def IsDualFeasible (linkEnds : L → Sym2 V) (cost : L → ℝ) (ℱ : Finset (Finset V))
    (y : Finset V → ℝ) : Prop :=
  (∀ S, 0 ≤ y S) ∧ (∀ S, S ∉ ℱ → y S = 0) ∧ ∀ e : L, dualLoad linkEnds ℱ y e ≤ cost e

/-- Characterization of `IsDualFeasible`. -/
theorem isDualFeasible_iff {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {y : Finset V → ℝ} :
    IsDualFeasible linkEnds cost ℱ y ↔
      (∀ S, 0 ≤ y S) ∧ (∀ S, S ∉ ℱ → y S = 0) ∧ ∀ e : L, dualLoad linkEnds ℱ y e ≤ cost e :=
  Iff.rfl

/-- A link `e` is tight under dual solution `y` if its dual constraint holds with equality. -/
def IsTight (linkEnds : L → Sym2 V) (cost : L → ℝ) (ℱ : Finset (Finset V))
    (y : Finset V → ℝ) (e : L) : Prop :=
  dualLoad linkEnds ℱ y e = cost e

/-- Characterization of `IsTight`. -/
theorem isTight_iff {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {y : Finset V → ℝ} {e : L} :
    IsTight linkEnds cost ℱ y e ↔ dualLoad linkEnds ℱ y e = cost e :=
  Iff.rfl

/-- **LP Weak Duality**: for any dual-feasible `y` and any feasible cover `J` of `ℱ`,
`∑_{S ∈ ℱ} y_S ≤ c(J)`. -/
theorem weak_duality {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {y : Finset V → ℝ} {J : Finset L} (hy : IsDualFeasible linkEnds cost ℱ y)
    (hJ : CoversFamily linkEnds ℱ J) :
    ∑ S ∈ ℱ, y S ≤ linkCost cost J := by
  rcases hy with ⟨hy_nonneg, _, hy_le⟩
  calc
    ∑ S ∈ ℱ, y S
        ≤ ∑ S ∈ ℱ, ∑ e ∈ J, if e ∈ edgeCut linkEnds S then y S else 0 := by
          apply Finset.sum_le_sum
          intro S hS
          rcases hJ S hS with ⟨e₀, he₀J, he₀cut⟩
          have hsingle : (if e₀ ∈ edgeCut linkEnds S then y S else 0) ≤
              ∑ e ∈ J, if e ∈ edgeCut linkEnds S then y S else 0 :=
            Finset.single_le_sum
              (f := fun e ↦ if e ∈ edgeCut linkEnds S then y S else 0)
              (fun e _ ↦ by split_ifs <;> [exact hy_nonneg S; exact le_rfl]) he₀J
          simpa [he₀cut] using hsingle
    _ = ∑ e ∈ J, ∑ S ∈ ℱ, if e ∈ edgeCut linkEnds S then y S else 0 := Finset.sum_comm
    _ = ∑ e ∈ J, dualLoad linkEnds ℱ y e := by
          apply Finset.sum_congr rfl
          intro e _
          rw [dualLoad, Finset.sum_filter]
    _ ≤ ∑ e ∈ J, cost e := Finset.sum_le_sum fun e _ ↦ hy_le e
    _ = linkCost cost J := rfl

/-- Any dual-feasible objective value lower-bounds `optCost` when `ℱ` is coverable. -/
theorem sum_dual_le_optCost {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {y : Finset V → ℝ} (hy : IsDualFeasible linkEnds cost ℱ y)
    (hne : ∃ J : Finset L, CoversFamily linkEnds ℱ J) :
    ∑ S ∈ ℱ, y S ≤ optCost linkEnds cost ℱ :=
  le_optCost_of_forall_covers hne fun _ hJ ↦ weak_duality hy hJ

/-- Effect of `raiseDual` on `dualLoad` when `𝒞 ⊆ ℱ`. -/
theorem dualLoad_raiseDual {linkEnds : L → Sym2 V} {ℱ 𝒞 : Finset (Finset V)}
    (hsub : 𝒞 ⊆ ℱ) (Δ : ℝ) (y : Finset V → ℝ) (e : L) :
    dualLoad linkEnds ℱ (raiseDual 𝒞 Δ y) e =
      dualLoad linkEnds ℱ y e +
        ((𝒞.filter fun S ↦ e ∈ edgeCut linkEnds S).card : ℝ) * Δ := by
  classical
  simp only [dualLoad, raiseDual, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (ℱ.filter fun S ↦ e ∈ edgeCut linkEnds S).filter (fun S ↦ S ∈ 𝒞) =
      𝒞.filter fun S ↦ e ∈ edgeCut linkEnds S := by
    ext S
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨_, hcut⟩, hC⟩ ↦ ⟨hC, hcut⟩, fun ⟨hC, hcut⟩ ↦ ⟨⟨hsub hC, hcut⟩, hC⟩⟩
  rw [hfilt]

/-- Predicate expressing that `Δ` is the exact uniform dual step size in a Phase 1 iteration of
WGMV from current edge set `J` and dual solution `y`: `Δ ≥ 0`, the raised dual vector remains
feasible, and some link `e ∉ J` crossing an active core becomes tight. -/
def IsMaxDualStep (linkEnds : L → Sym2 V) (cost : L → ℝ) (ℱ : Finset (Finset V))
    (J : Finset L) (y : Finset V → ℝ) (Δ : ℝ) : Prop :=
  let 𝒞 := cores (uncovered linkEnds ℱ J)
  0 ≤ Δ ∧
    IsDualFeasible linkEnds cost ℱ (raiseDual 𝒞 Δ y) ∧
    ∃ e : L, e ∉ J ∧ (∃ S ∈ 𝒞, e ∈ edgeCut linkEnds S) ∧
      IsTight linkEnds cost ℱ (raiseDual 𝒞 Δ y) e

/-- Constructor lemma for `IsMaxDualStep`. -/
theorem isMaxDualStep_of {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {J : Finset L} {y : Finset V → ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ)
    (hfeas : IsDualFeasible linkEnds cost ℱ (raiseDual (cores (uncovered linkEnds ℱ J)) Δ y))
    {e : L} (heJ : e ∉ J) {S : Finset V} (hSC : S ∈ cores (uncovered linkEnds ℱ J))
    (hcut : e ∈ edgeCut linkEnds S)
    (htight : IsTight linkEnds cost ℱ (raiseDual (cores (uncovered linkEnds ℱ J)) Δ y) e) :
    IsMaxDualStep linkEnds cost ℱ J y Δ :=
  ⟨hΔ, hfeas, e, heJ, ⟨S, hSC, hcut⟩, htight⟩

/-- The uniform dual step size `Δ` in each Phase 1 iteration is uniquely determined. -/
theorem IsMaxDualStep.unique {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {J : Finset L} {y : Finset V → ℝ} {Δ₁ Δ₂ : ℝ}
    (h₁ : IsMaxDualStep linkEnds cost ℱ J y Δ₁)
    (h₂ : IsMaxDualStep linkEnds cost ℱ J y Δ₂) :
    Δ₁ = Δ₂ := by
  have hle : ∀ {a b : ℝ},
      IsMaxDualStep linkEnds cost ℱ J y a →
      IsMaxDualStep linkEnds cost ℱ J y b → b ≤ a := by
    intro a b ha hb
    rcases ha with ⟨_, _, e, _, ⟨S, hSC, hcut⟩, htight⟩
    rcases hb with ⟨_, ⟨_, _, hfeas⟩, _⟩
    have hsub : cores (uncovered linkEnds ℱ J) ⊆ ℱ :=
      (cores_subset _).trans (uncovered_subset linkEnds ℱ J)
    have hpos : 0 < ((cores (uncovered linkEnds ℱ J)).filter
        fun T ↦ e ∈ edgeCut linkEnds T).card :=
      Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hSC, hcut⟩⟩
    have hposR : (0 : ℝ) < (((cores (uncovered linkEnds ℱ J)).filter
        fun T ↦ e ∈ edgeCut linkEnds T).card : ℝ) := Nat.cast_pos.mpr hpos
    have he_eq := htight
    rw [IsTight, dualLoad_raiseDual hsub] at he_eq
    have he_le := hfeas e
    rw [dualLoad_raiseDual hsub] at he_le
    nlinarith
  exact le_antisymm (hle h₂ h₁) (hle h₁ h₂)

/-- Zero dual vector is feasible whenever all link costs are nonnegative. -/
theorem isDualFeasible_zero {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    (hcost : ∀ e : L, 0 ≤ cost e) :
    IsDualFeasible linkEnds cost ℱ (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun e ↦ ?_⟩
  simp [dualLoad, hcost e]

/-- **WGMV Phase 1**: starting from an ordered edge list `orderIn` (without duplicates) and a
dual-feasible vector `yIn`, repeatedly compute the cores `𝒞` of the uncovered cuts, raise `y_S`
uniformly for `S ∈ 𝒞` by the unique maximal step `Δ` until some link `e ∉ J` becomes tight,
append all newly tight links (in some tie-breaking order `batch`), and stop once `ℱ` is covered. -/
inductive WGMVPhase1 (linkEnds : L → Sym2 V) (cost : L → ℝ) (ℱ : Finset (Finset V)) :
    List L → (Finset V → ℝ) → List L → (Finset V → ℝ) → Prop where
  | done {order : List L} {y : Finset V → ℝ}
      (hnodup : order.Nodup)
      (hfeas : IsDualFeasible linkEnds cost ℱ y)
      (hcov : CoversFamily linkEnds ℱ order.toFinset) :
      WGMVPhase1 linkEnds cost ℱ order y order y
  | step {order batch finalOrder : List L} {y yFinal : Finset V → ℝ} {Δ : ℝ}
      (hnodup : order.Nodup)
      (hfeas : IsDualFeasible linkEnds cost ℱ y)
      (huncov : ¬ CoversFamily linkEnds ℱ order.toFinset)
      (hstep : IsMaxDualStep linkEnds cost ℱ order.toFinset y Δ)
      (hbatch_nodup : batch.Nodup)
      (hbatch_eq : ∀ e : L, e ∈ batch ↔
        e ∉ order.toFinset ∧
          IsTight linkEnds cost ℱ (raiseDual (cores (uncovered linkEnds ℱ order.toFinset)) Δ y) e)
      (hnext : WGMVPhase1 linkEnds cost ℱ (order ++ batch)
        (raiseDual (cores (uncovered linkEnds ℱ order.toFinset)) Δ y) finalOrder yFinal) :
      WGMVPhase1 linkEnds cost ℱ order y finalOrder yFinal

/-- Auxiliary loop for **WGMV Phase 2** (reverse delete): iterates through a list of edges,
removing `e` from `J` whenever `J.erase e` still covers `ℱ`. -/
noncomputable def reverseDeleteAux (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V))
    (J : Finset L) : List L → Finset L
  | [] => J
  | e :: rest =>
    have : Decidable (CoversFamily linkEnds ℱ (J.erase e)) := Classical.dec _
    if CoversFamily linkEnds ℱ (J.erase e) then
      reverseDeleteAux linkEnds ℱ (J.erase e) rest
    else
      reverseDeleteAux linkEnds ℱ J rest

/-- **WGMV Phase 2** (reverse delete): process edges in the reverse order of `order`, deleting
each edge `e` if removing it preserves coverage of `ℱ`. -/
noncomputable def reverseDelete (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V))
    (order : List L) : Finset L :=
  reverseDeleteAux linkEnds ℱ order.toFinset order.reverse

/-- `reverseDeleteAux` always returns a subset of its starting set `J`. -/
theorem reverseDeleteAux_subset (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V))
    (J : Finset L) (l : List L) :
    reverseDeleteAux linkEnds ℱ J l ⊆ J := by
  induction l generalizing J with
  | nil => exact Subset.rfl
  | cons e rest ih =>
    unfold reverseDeleteAux
    split_ifs
    · exact (ih (J.erase e)).trans (Finset.erase_subset e J)
    · exact ih J

/-- `reverseDeleteAux` preserves feasibility (`CoversFamily`). -/
theorem reverseDeleteAux_covers {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)}
    {J : Finset L} (hJ : CoversFamily linkEnds ℱ J) (l : List L) :
    CoversFamily linkEnds ℱ (reverseDeleteAux linkEnds ℱ J l) := by
  induction l generalizing J with
  | nil => exact hJ
  | cons e rest ih =>
    unfold reverseDeleteAux
    split_ifs with h
    · exact ih h
    · exact ih hJ

/-- Any element processed by `reverseDeleteAux` that survives in the output is essential
(deleting it breaks coverage of `ℱ`). -/
theorem reverseDeleteAux_essential {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)}
    (J : Finset L) (l : List L) :
    ∀ e ∈ l, e ∈ reverseDeleteAux linkEnds ℱ J l →
      ¬ CoversFamily linkEnds ℱ ((reverseDeleteAux linkEnds ℱ J l).erase e) := by
  induction l generalizing J with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro e he hmem hcov
    unfold reverseDeleteAux at hmem hcov
    rcases List.mem_cons.mp he with rfl | hrest
    · split_ifs at hmem hcov with ha
      · have hsub := reverseDeleteAux_subset linkEnds ℱ (J.erase e) rest
        exact (Finset.mem_erase.mp (hsub hmem)).1 rfl
      · have hsub : (reverseDeleteAux linkEnds ℱ J rest).erase e ⊆ J.erase e :=
          Finset.erase_subset_erase e (reverseDeleteAux_subset linkEnds ℱ J rest)
        exact ha (hcov.mono hsub)
    · split_ifs at hmem hcov
      · exact ih (J.erase a) e hrest hmem hcov
      · exact ih J e hrest hmem hcov

/-- If `order.toFinset` covers `ℱ`, then `reverseDelete` produces an inclusion-minimal feasible
cover of `ℱ`. -/
theorem reverseDelete_isMinimalCover {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)}
    {order : List L} (hcov : CoversFamily linkEnds ℱ order.toFinset) :
    IsMinimalCover linkEnds ℱ (reverseDelete linkEnds ℱ order) := by
  refine ⟨reverseDeleteAux_covers hcov order.reverse, fun e he ↦ ?_⟩
  have he_ord : e ∈ order.reverse := by
    rw [List.mem_reverse, ← List.mem_toFinset]
    exact reverseDeleteAux_subset linkEnds ℱ order.toFinset order.reverse he
  exact reverseDeleteAux_essential order.toFinset order.reverse e he_ord he

/-- If a sublist `l` consists of edges outside a feasible subset `R ⊆ J`, then `reverseDeleteAux`
deletes all edges in `l` (yielding `J \ l.toFinset`). -/
theorem reverseDeleteAux_deletes_of_covers_sdiff {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)}
    {R : Finset L} (hR : CoversFamily linkEnds ℱ R) :
    ∀ (J : Finset L) (l : List L), R ⊆ J → (∀ e ∈ l, e ∉ R) →
      reverseDeleteAux linkEnds ℱ J l = J \ l.toFinset := by
  intro J l
  induction l generalizing J with
  | nil =>
    intro _ _
    simp [reverseDeleteAux]
  | cons a rest ih =>
    intro hRJ hdisj
    have haR : a ∉ R := hdisj a (List.mem_cons_self ..)
    have hRsub : R ⊆ J.erase a := Finset.subset_erase.mpr ⟨hRJ, haR⟩
    have hcov : CoversFamily linkEnds ℱ (J.erase a) := hR.mono hRsub
    simp only [reverseDeleteAux, hcov, ↓reduceIte]
    rw [ih (J.erase a) hRsub (fun e he ↦ hdisj e (List.mem_cons_of_mem a he))]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, not_or]
    tauto

/-- If `J` is already an inclusion-minimal cover of `ℱ`, then `reverseDeleteAux` deletes no
elements from `J`. -/
theorem reverseDeleteAux_of_isMinimalCover {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)}
    {J : Finset L} (hmin : IsMinimalCover linkEnds ℱ J) (l : List L) :
    reverseDeleteAux linkEnds ℱ J l = J := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    by_cases ha : a ∈ J
    · simp only [reverseDeleteAux, hmin.2 a ha, ↓reduceIte]
      exact ih
    · have her : J.erase a = J := Finset.erase_eq_of_notMem ha
      simp only [reverseDeleteAux, her, hmin.1, ↓reduceIte]
      exact ih

/-- Helper: `reverseDeleteAux` distributes over list append. -/
theorem reverseDeleteAux_append (linkEnds : L → Sym2 V) (ℱ : Finset (Finset V))
    (J : Finset L) (l₁ l₂ : List L) :
    reverseDeleteAux linkEnds ℱ J (l₁ ++ l₂) =
      reverseDeleteAux linkEnds ℱ (reverseDeleteAux linkEnds ℱ J l₁) l₂ := by
  induction l₁ generalizing J with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, reverseDeleteAux]
    split_ifs <;> exact ih _

/-- If `order.toFinset` is already an inclusion-minimal cover of `ℱ`, then `reverseDelete`
returns `order.toFinset` unchanged. -/
theorem reverseDelete_eq_of_isMinimalCover {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)}
    {order : List L} (hmin : IsMinimalCover linkEnds ℱ order.toFinset) :
    reverseDelete linkEnds ℱ order = order.toFinset :=
  reverseDeleteAux_of_isMinimalCover hmin order.reverse

/-- If `l₁.toFinset` is an inclusion-minimal cover of `ℱ` disjoint from `l₂.toFinset`, then
`reverseDelete` on `l₁ ++ l₂` deletes all of `l₂` and returns `l₁.toFinset`. -/
theorem reverseDelete_append_deletes_right {linkEnds : L → Sym2 V} {ℱ : Finset (Finset V)}
    {l₁ l₂ : List L} (hmin : IsMinimalCover linkEnds ℱ l₁.toFinset)
    (hdisj : Disjoint l₁.toFinset l₂.toFinset) :
    reverseDelete linkEnds ℱ (l₁ ++ l₂) = l₁.toFinset := by
  rw [reverseDelete, List.reverse_append, reverseDeleteAux_append]
  have hsub : l₁.toFinset ⊆ (l₁ ++ l₂).toFinset := by
    intro e he
    rw [List.toFinset_append]
    exact Finset.mem_union_left _ he
  have hnot : ∀ e ∈ l₂.reverse, e ∉ l₁.toFinset := by
    intro e he
    rw [List.mem_reverse, ← List.mem_toFinset] at he
    exact Finset.disjoint_right.mp hdisj he
  rw [reverseDeleteAux_deletes_of_covers_sdiff hmin.1 _ l₂.reverse hsub hnot]
  have hsdiff : (l₁ ++ l₂).toFinset \ l₂.reverse.toFinset = l₁.toFinset := by
    ext e
    simp only [List.toFinset_append, List.toFinset_reverse, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hnot2⟩
      · exact h1
      · exact absurd h2 hnot2
    · intro h1
      exact ⟨Or.inl h1, Finset.disjoint_left.mp hdisj h1⟩
  rw [hsdiff]
  exact reverseDeleteAux_of_isMinimalCover hmin l₁.reverse

/-- A complete execution of the WGMV primal-dual algorithm on `(linkEnds, cost, ℱ)` producing
output link set `J` and dual feasible solution `y`. -/
def WGMVRun (linkEnds : L → Sym2 V) (cost : L → ℝ) (ℱ : Finset (Finset V))
    (J : Finset L) (y : Finset V → ℝ) : Prop :=
  ∃ order : List L,
    WGMVPhase1 linkEnds cost ℱ [] (fun _ ↦ 0) order y ∧
    J = reverseDelete linkEnds ℱ order

/-- Characterization of `WGMVRun`. -/
theorem wgmvRun_iff {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {J : Finset L} {y : Finset V → ℝ} :
    WGMVRun linkEnds cost ℱ J y ↔
      ∃ order : List L,
        WGMVPhase1 linkEnds cost ℱ [] (fun _ ↦ 0) order y ∧
        J = reverseDelete linkEnds ℱ order :=
  Iff.rfl

/-- Phase 1 outputs a feasible cover and a dual-feasible solution. -/
theorem WGMVPhase1.covers_and_dual {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {o₁ o₂ : List L} {y₁ y₂ : Finset V → ℝ}
    (h : WGMVPhase1 linkEnds cost ℱ o₁ y₁ o₂ y₂) :
    CoversFamily linkEnds ℱ o₂.toFinset ∧ IsDualFeasible linkEnds cost ℱ y₂ := by
  induction h with
  | done _ hfeas hcov => exact ⟨hcov, hfeas⟩
  | step _ _ _ _ _ _ _ ih => exact ih

/-- Every output of the WGMV primal-dual algorithm is an inclusion-minimal feasible cover and
its dual vector is dual-feasible. -/
theorem WGMVRun.isMinimalCover {linkEnds : L → Sym2 V} {cost : L → ℝ} {ℱ : Finset (Finset V)}
    {J : Finset L} {y : Finset V → ℝ} (h : WGMVRun linkEnds cost ℱ J y) :
    IsMinimalCover linkEnds ℱ J ∧ IsDualFeasible linkEnds cost ℱ y := by
  rcases h with ⟨order, hph1, rfl⟩
  rcases hph1.covers_and_dual with ⟨hcov, hfeas⟩
  exact ⟨reverseDelete_isMinimalCover hcov, hfeas⟩

end DualAndWGMV

end Papers.arxiv_2512_08350
