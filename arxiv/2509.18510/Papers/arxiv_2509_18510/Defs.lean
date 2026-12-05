module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Detherage, "Curvature of basis
   exchange walks", arXiv:2509.18510, https://arxiv.org/abs/2509.18510. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchangeWalk
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import PaperLib.Probability.MarkovChain.OllivierRicci
public import Mathlib.Basic.Real.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exchange Sets and Benchmark Matroid Constructions for Basis Exchange Curvature

This module formalizes under standard Lean axioms the shared exchange-set definitions, adjacent
basis Ollivier–Ricci reductions, and concrete matroid and graphic constructions analyzed in
Isabel Detherage, *"Curvature of basis exchange walks"* (`arXiv:2509.18510`):
1. Exchange sets `exchangeJ`, `exchangeA` and adjacent-basis `M.basisExchangeWalk` curvature APIs.
2. The rank-`4` Vámoš matroid `vamosMatroid : Matroid (Fin 8)` (`65` bases, non-representable over
   every division ring, and up-neighborhood bounds `|N(B - u)| ∈ {4, 5}` and
   `|N(S - u) ∩ N(T - u)| ≥ 2`).
3. The `14`-element rank-`3` $\mathbb{R}$-linear matroid `negCurvRankThreeMatroid`, its seven
   basis families, and adjacent bases `negCurvBasisS`, `negCurvBasisT`.
4. The $K_6$ outer-cycle spanning trees `k6TreeS`, `k6TreeT` and adjacent graphic-matroid bases
   `k6BasisS`, `k6BasisT`.

## Source correspondence

In `arXiv:2509.18510`: Section 2.2 (`ollivierRicci_basisExchangeWalk_eq_sInf_adj`), Sections 3.2
and 5 (`exchangeJ`, `exchangeA`), Section 4.3 (`vamosMatroid`), Section 6.1
(`negCurvRankThreeMatroid`), and Section 6.2 (`k6TreeS`, `k6TreeT`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_18510

open ProbabilityTheory

/-! ### 1. Paper-Specific Exchange Sets and Adjacent-Basis Curvature Reductions -/

section ExchangeSets

variable {α : Type*}

/-- Shared elements `u ∈ S ∩ T` of bases `S, T` for which `S - u` extends via `T \ S`. -/
def exchangeJ (M : Matroid α) (S T : M.BasisSet) : Set α :=
  { u ∈ S.val ∩ T.val | ∃ t ∈ T.val \ S.val, t ∈ M.upNeighbors S.val u }

/-- Definitional formula for `exchangeJ`. -/
theorem exchangeJ_def (M : Matroid α) (S T : M.BasisSet) :
    exchangeJ M S T =
      { u ∈ S.val ∩ T.val | ∃ t ∈ T.val \ S.val, t ∈ M.upNeighbors S.val u } := by rfl

/-- Membership characterization for `exchangeJ`. -/
@[simp, grind =] theorem mem_exchangeJ_iff {M : Matroid α} {S T : M.BasisSet} {u : α} :
    u ∈ exchangeJ M S T ↔
      u ∈ S.val ∩ T.val ∧ ∃ t ∈ T.val \ S.val, t ∈ M.upNeighbors S.val u := by rfl

/-- Every element of `exchangeJ M S T` lies in `S.val ∩ T.val`. -/
theorem exchangeJ_subset_inter (M : Matroid α) (S T : M.BasisSet) :
    exchangeJ M S T ⊆ S.val ∩ T.val := fun _ h ↦ h.1

/-- On a finite matroid `M`, `exchangeJ M S T` is finite. -/
theorem finite_exchangeJ (M : Matroid α) [M.Finite] (S T : M.BasisSet) :
    (exchangeJ M S T).Finite :=
  M.ground_finite.subset
    ((exchangeJ_subset_inter M S T).trans (Set.inter_subset_left.trans S.subset_ground))

/-- Finite-set view `exchangeJFinset M S T` of `exchangeJ M S T` on a finite matroid. -/
noncomputable def exchangeJFinset (M : Matroid α) [M.Finite] (S T : M.BasisSet) : Finset α :=
  (finite_exchangeJ M S T).toFinset

/-- Definitional formula for `exchangeJFinset`. -/
theorem exchangeJFinset_def (M : Matroid α) [M.Finite] (S T : M.BasisSet) :
    exchangeJFinset M S T = (finite_exchangeJ M S T).toFinset := by rfl

/-- Coercion of `exchangeJFinset M S T` to `Set α` recovers `exchangeJ M S T`. -/
@[simp] theorem coe_exchangeJFinset (M : Matroid α) [M.Finite] (S T : M.BasisSet) :
    (exchangeJFinset M S T : Set α) = exchangeJ M S T := by
  rw [exchangeJFinset_def, Set.Finite.coe_toFinset]

/-- Membership in `exchangeJFinset M S T` agrees with membership in `exchangeJ M S T`. -/
@[simp] theorem mem_exchangeJFinset {M : Matroid α} [M.Finite] {S T : M.BasisSet} {u : α} :
    u ∈ exchangeJFinset M S T ↔ u ∈ exchangeJ M S T := by
  rw [exchangeJFinset_def, Set.Finite.mem_toFinset]

/-- Cardinality of `exchangeJFinset M S T` equals `(exchangeJ M S T).ncard`. -/
@[simp] theorem card_exchangeJFinset (M : Matroid α) [M.Finite] (S T : M.BasisSet) :
    (exchangeJFinset M S T).card = (exchangeJ M S T).ncard := by
  rw [← Set.ncard_coe_finset, coe_exchangeJFinset]

/-- When `T \ S = {t}`, `u ∈ exchangeJ M S T` holds iff `u ∈ S ∩ T` and `t ∈ N(S - u)`. -/
theorem mem_exchangeJ_of_sdiff {M : Matroid α} {S T : M.BasisSet} {t : α}
    (ht : T.val \ S.val = {t}) {u : α} :
    u ∈ exchangeJ M S T ↔ u ∈ S.val ∩ T.val ∧ t ∈ M.upNeighbors S.val u := by
  rw [mem_exchangeJ_iff, ht]; simp

/-- For adjacent bases `S, T` with `S \ T = {s}` and `T \ S = {t}`,
`exchangeJ M S T = {u | t ∈ N(S - u) ∧ u ≠ s}`. -/
theorem exchangeJ_eq_setOf_of_sdiff {M : Matroid α} {S T : M.BasisSet} {s t : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) :
    exchangeJ M S T = { u | t ∈ M.upNeighbors S.val u ∧ u ≠ s } := by
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  ext u; rw [mem_exchangeJ_of_sdiff ht, Set.mem_inter_iff]
  refine ⟨fun ⟨⟨_, huT⟩, htN⟩ ↦ ⟨htN, fun hus ↦ hs_mem.2 (hus ▸ huT)⟩, fun ⟨htN, hus⟩ ↦ ?_⟩
  have huS : u ∈ S.val := by
    by_contra huS
    have hB : M.IsBase (insert t S.val) := by
      simpa [Matroid.mem_upNeighbors_iff, Set.sdiff_singleton_eq_self huS] using htN
    exact ht_mem.2 ((S.isBase.eq_of_subset_isBase hB (Set.subset_insert t S.val)).symm ▸
      Set.mem_insert t S.val)
  exact ⟨⟨huS, by_contra fun huT ↦ hus (Set.mem_singleton_iff.mp (hs ▸ ⟨huS, huT⟩))⟩, htN⟩

/-- Up-step elements `(N(S - u) \ (T \ S)) \ N(T - u)` extending `S - u` outside `T \ S` while
failing to extend `T - u`. -/
def exchangeA (M : Matroid α) (S T : M.BasisSet) (u : α) : Set α :=
  (M.upNeighbors S.val u \ (T.val \ S.val)) \ M.upNeighbors T.val u

/-- Definitional formula for `exchangeA`. -/
theorem exchangeA_def (M : Matroid α) (S T : M.BasisSet) (u : α) :
    exchangeA M S T u = (M.upNeighbors S.val u \ (T.val \ S.val)) \ M.upNeighbors T.val u := by rfl

/-- Membership characterization for `exchangeA`. -/
@[simp, grind =] theorem mem_exchangeA_iff {M : Matroid α} {S T : M.BasisSet} {u a : α} :
    a ∈ exchangeA M S T u ↔
      a ∈ M.upNeighbors S.val u ∧ a ∉ T.val \ S.val ∧ a ∉ M.upNeighbors T.val u := by
  rw [exchangeA_def, Set.mem_sdiff, Set.mem_sdiff, and_assoc]

/-- On a finite matroid `M`, `exchangeA M S T u` is finite. -/
theorem finite_exchangeA (M : Matroid α) [M.Finite] (S T : M.BasisSet) (u : α) :
    (exchangeA M S T u).Finite :=
  (M.finite_upNeighbors S.val u).subset fun _ ha ↦ (mem_exchangeA_iff.mp ha).1

/-- Finite-set view `exchangeAFinset M S T u` of `exchangeA M S T u` on a finite matroid. -/
noncomputable def exchangeAFinset (M : Matroid α) [M.Finite] (S T : M.BasisSet) (u : α) :
    Finset α := (finite_exchangeA M S T u).toFinset

/-- Definitional formula for `exchangeAFinset`. -/
theorem exchangeAFinset_def (M : Matroid α) [M.Finite] (S T : M.BasisSet) (u : α) :
    exchangeAFinset M S T u = (finite_exchangeA M S T u).toFinset := by rfl

/-- Coercion of `exchangeAFinset M S T u` to `Set α` recovers `exchangeA M S T u`. -/
@[simp] theorem coe_exchangeAFinset (M : Matroid α) [M.Finite] (S T : M.BasisSet) (u : α) :
    (exchangeAFinset M S T u : Set α) = exchangeA M S T u := by
  rw [exchangeAFinset_def, Set.Finite.coe_toFinset]

/-- Membership in `exchangeAFinset M S T u` agrees with membership in `exchangeA M S T u`. -/
@[simp] theorem mem_exchangeAFinset {M : Matroid α} [M.Finite] {S T : M.BasisSet} {u a : α} :
    a ∈ exchangeAFinset M S T u ↔ a ∈ exchangeA M S T u := by
  rw [exchangeAFinset_def, Set.Finite.mem_toFinset]

/-- Cardinality of `exchangeAFinset M S T u` equals `(exchangeA M S T u).ncard`. -/
@[simp] theorem card_exchangeAFinset (M : Matroid α) [M.Finite] (S T : M.BasisSet) (u : α) :
    (exchangeAFinset M S T u).card = (exchangeA M S T u).ncard := by
  rw [← Set.ncard_coe_finset, coe_exchangeAFinset]

/-- When `T \ S = {t}`, `a ∈ exchangeA M S T u` holds iff `a ∈ N(S - u)`, `a ≠ t`, and
`a ∉ N(T - u)`. -/
theorem mem_exchangeA_of_sdiff {M : Matroid α} {S T : M.BasisSet} {t : α}
    (ht : T.val \ S.val = {t}) {u a : α} :
    a ∈ exchangeA M S T u ↔
      a ∈ M.upNeighbors S.val u ∧ a ≠ t ∧ a ∉ M.upNeighbors T.val u := by
  rw [mem_exchangeA_iff, ht, Set.mem_singleton_iff]

/-- Adjacent-basis infimum formula for the Ollivier–Ricci curvature of `M.basisExchangeWalk hrk`. -/
theorem ollivierRicci_basisExchangeWalk_eq_sInf_adj (M : Matroid α) [M.Finite] (hrk : 0 < M.rank) :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) =
      sInf { r : WithTop ℝ | ∃ S T : M.BasisSet,
        (Matroid.BasisSet.basisExchangeGraph M).Adj S T ∧
          r = (Kernel.pairOllivierRicci (Matroid.BasisSet.basisExchangeGraph M)
            (M.basisExchangeWalk hrk) S T : WithTop ℝ) } :=
  Kernel.ollivierRicci_eq_sInf_adj (Matroid.BasisSet.basisExchangeGraph M)
    (M.basisExchangeWalk hrk) (fun S T _ ↦ Matroid.BasisSet.basisExchangeGraph_reachable M S T)

/-- Lower bounding the Ollivier–Ricci curvature of `M.basisExchangeWalk hrk` by `c : ℝ` reduces
to adjacent bases `S ~ T`. -/
theorem coe_le_ollivierRicci_basisExchangeWalk_iff_forall_adj (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank) (c : ℝ) :
    (c : WithTop ℝ) ≤
        Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) ↔
      ∀ S T : M.BasisSet, (Matroid.BasisSet.basisExchangeGraph M).Adj S T →
        c ≤ Kernel.pairOllivierRicci (Matroid.BasisSet.basisExchangeGraph M)
          (M.basisExchangeWalk hrk) S T :=
  Kernel.coe_le_ollivierRicci_iff_forall_adj (Matroid.BasisSet.basisExchangeGraph M)
    (M.basisExchangeWalk hrk) (fun S T _ ↦ Matroid.BasisSet.basisExchangeGraph_reachable M S T) c

/-- Global Ollivier–Ricci curvature of `M.basisExchangeWalk hrk` is bounded above by the pair
curvature of any two adjacent bases `S ~ T`. -/
theorem ollivierRicci_basisExchangeWalk_le_pairOllivierRicci_of_adj (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank) {S T : M.BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) ≤
      Kernel.pairOllivierRicci (Matroid.BasisSet.basisExchangeGraph M)
        (M.basisExchangeWalk hrk) S T :=
  Kernel.ollivierRicci_le_pairOllivierRicci_of_adj (Matroid.BasisSet.basisExchangeGraph M)
    (M.basisExchangeWalk hrk) hadj

/-- For adjacent bases `S ~ T`, `pairOllivierRicci` of `M.basisExchangeWalk hrk` equals
`1 - W₁(P(S, ·), P(T, ·))`. -/
theorem pairOllivierRicci_basisExchangeWalk_of_adj (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    {S T : M.BasisSet} (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    Kernel.pairOllivierRicci (Matroid.BasisSet.basisExchangeGraph M)
        (M.basisExchangeWalk hrk) S T =
      1 - (Kernel.wassersteinGraphEDist (Matroid.BasisSet.basisExchangeGraph M)
        (M.basisExchangeWalk hrk) S T).toReal :=
  Kernel.pairOllivierRicci_of_adj (Matroid.BasisSet.basisExchangeGraph M)
    (M.basisExchangeWalk hrk) hadj

end ExchangeSets

/-! ### 2. The Vámoš Matroid on `Fin 8` -/

section VamosMatroid

/-- The five circuit-hyperplanes `{0,1,2,3}, {0,1,4,5}, {2,3,4,5}, {2,3,6,7}, {4,5,6,7}` of the
Vámoš matroid on `Fin 8`. -/
def vamosCircuitHyperplanes : Finset (Finset (Fin 8)) :=
  {{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}}

/-- Definitional formula for `vamosCircuitHyperplanes`. -/
theorem vamosCircuitHyperplanes_def :
    vamosCircuitHyperplanes =
      ({{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}} :
        Finset (Finset (Fin 8))) := by rfl

/-- Membership characterization for `vamosCircuitHyperplanes`. -/
@[simp] theorem mem_vamosCircuitHyperplanes_iff {H : Finset (Fin 8)} :
    H ∈ vamosCircuitHyperplanes ↔
      H = {0, 1, 2, 3} ∨ H = {0, 1, 4, 5} ∨ H = {2, 3, 4, 5} ∨
        H = {2, 3, 6, 7} ∨ H = {4, 5, 6, 7} := by simp [vamosCircuitHyperplanes_def]

/-- Every circuit-hyperplane in `vamosCircuitHyperplanes` has cardinality `4`. -/
theorem card_eq_four_of_mem_vamosCircuitHyperplanes :
    ∀ H ∈ vamosCircuitHyperplanes, H.card = 4 := by
  intro H hH; rw [mem_vamosCircuitHyperplanes_iff] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Any two distinct circuit-hyperplanes of the Vámoš matroid intersect in at most `2` elements. -/
theorem vamosCircuitHyperplanes_pairwise_inter_le :
    ∀ H₁ ∈ vamosCircuitHyperplanes, ∀ H₂ ∈ vamosCircuitHyperplanes,
      H₁ ≠ H₂ → (H₁ ∩ H₂).card ≤ 2 := by
  intro H₁ hH₁ H₂ hH₂ hne; rw [mem_vamosCircuitHyperplanes_iff] at hH₁ hH₂
  rcases hH₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases hH₂ with rfl | rfl | rfl | rfl | rfl <;> (revert hne; decide)

private lemma exists_insert_notMem_vamosCircuitHyperplanes {U : Finset (Fin 8)}
    (hU : U.card = 3) {S : Finset (Fin 8)} (hSU : Disjoint S U) (hScard : 2 ≤ S.card) :
    ∃ x ∈ S, insert x U ∉ vamosCircuitHyperplanes := by
  by_contra! hall
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hHne : insert x₁ U ≠ insert x₂ U := fun heq ↦
    hne ((Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self x₁ U)).resolve_right
      (Finset.disjoint_left.mp hSU hx₁))
  have hle := (Finset.card_le_card (Finset.subset_inter (Finset.subset_insert x₁ U)
    (Finset.subset_insert x₂ U))).trans (vamosCircuitHyperplanes_pairwise_inter_le
      (insert x₁ U) (hall x₁ hx₁) (insert x₂ U) (hall x₂ hx₂) hHne)
  omega

private lemma vamosIndep_coe_finset {I : Finset (Fin 8)} :
    ((I : Set (Fin 8)).ncard ≤ 4 ∧
      ∀ H ∈ vamosCircuitHyperplanes, ¬ (H : Set (Fin 8)) ⊆ (I : Set (Fin 8))) ↔
      I.card ≤ 4 ∧ I ∉ vamosCircuitHyperplanes := by
  rw [Set.ncard_coe_finset]
  refine and_congr_right fun hcard ↦ ⟨fun h hall ↦ h I hall Set.Subset.rfl, fun h H hH hHI ↦ ?_⟩
  exact h (Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hHI)
    (by rw [card_eq_four_of_mem_vamosCircuitHyperplanes H hH]; exact hcard) ▸ hH)

private lemma maximal_vamosIndep_coe_finset {B : Finset (Fin 8)} :
    Maximal (fun X : Set (Fin 8) ↦
      X.ncard ≤ 4 ∧ ∀ H ∈ vamosCircuitHyperplanes, ¬ (H : Set (Fin 8)) ⊆ X)
      (B : Set (Fin 8)) ↔
      Maximal (fun S : Finset (Fin 8) ↦ S.card ≤ 4 ∧ S ∉ vamosCircuitHyperplanes) B := by
  refine ⟨fun ⟨hB, hmax⟩ ↦ ⟨vamosIndep_coe_finset.mp hB, fun G hG hBG ↦
      Finset.coe_subset.mp (hmax (vamosIndep_coe_finset.mpr hG) (Finset.coe_subset.mpr hBG))⟩,
    fun ⟨hB, hmax⟩ ↦ ⟨vamosIndep_coe_finset.mpr hB, fun J hJ hBJ ↦ ?_⟩⟩
  let FJ : Finset (Fin 8) := (Set.toFinite J).toFinset
  have hFJ : (FJ : Set (Fin 8)) = J := (Set.toFinite J).coe_toFinset
  rw [← hFJ] at hJ hBJ ⊢
  exact Finset.coe_subset.mpr (hmax (vamosIndep_coe_finset.mp hJ) (Finset.coe_subset.mp hBJ))

private lemma card_eq_four_of_maximal_vamosIndep {B : Finset (Fin 8)}
    (hB : Maximal (fun S : Finset (Fin 8) ↦ S.card ≤ 4 ∧ S ∉ vamosCircuitHyperplanes) B) :
    B.card = 4 := by
  rcases hB with ⟨⟨hBcard, _⟩, hmax⟩; by_contra hne4
  let C : Finset (Fin 8) := Finset.univ \ B
  have hCcard : C.card = 8 - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
  by_cases hBle2 : B.card ≤ 2
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    have hins_not : insert x B ∉ vamosCircuitHyperplanes := fun hmem ↦ by
      have h4 := card_eq_four_of_mem_vamosCircuitHyperplanes _ hmem
      rw [Finset.card_insert_of_notMem hxB] at h4; omega
    exact hxB (hmax ⟨by rw [Finset.card_insert_of_notMem hxB]; omega, hins_not⟩
      (Finset.subset_insert x B) (Finset.mem_insert_self x B))
  · have hBeq3 : B.card = 3 := by omega
    obtain ⟨x, hx, hxnot⟩ := exists_insert_notMem_vamosCircuitHyperplanes hBeq3
      Finset.sdiff_disjoint (by omega : 2 ≤ C.card)
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    exact hxB (hmax ⟨by rw [Finset.card_insert_of_notMem hxB, hBeq3], hxnot⟩
      (Finset.subset_insert x B) (Finset.mem_insert_self x B))

/-- The **Vámoš matroid** on `Fin 8`: the rank-`4` paving matroid whose bases are the `4`-element
subsets of `Fin 8` outside `vamosCircuitHyperplanes`. -/
def vamosMatroid : Matroid (Fin 8) :=
  (IndepMatroid.ofFinitary Set.univ
    (fun I ↦ I.ncard ≤ 4 ∧ ∀ H ∈ vamosCircuitHyperplanes, ¬ (H : Set (Fin 8)) ⊆ I)
    (by rw [← Finset.coe_empty (α := Fin 8), vamosIndep_coe_finset,
          mem_vamosCircuitHyperplanes_iff]; decide)
    (fun _ _ hJ hIJ ↦ ⟨(Set.ncard_le_ncard hIJ (Set.toFinite _)).trans hJ.1,
      fun H hH hHI ↦ hJ.2 H hH (hHI.trans hIJ)⟩)
    (by
      intro I B hI hImax hBmax
      let FI : Finset (Fin 8) := (Set.toFinite I).toFinset
      let FB : Finset (Fin 8) := (Set.toFinite B).toFinset
      have hFI_eq : (FI : Set (Fin 8)) = I := (Set.toFinite I).coe_toFinset
      have hFB_eq : (FB : Set (Fin 8)) = B := (Set.toFinite B).coe_toFinset
      rw [← hFI_eq] at hI hImax ⊢; rw [← hFB_eq] at hBmax ⊢
      rw [vamosIndep_coe_finset] at hI; rw [maximal_vamosIndep_coe_finset] at hImax hBmax
      have hFBcard : FB.card = 4 := card_eq_four_of_maximal_vamosIndep hBmax
      have hFIlt : FI.card ≤ 3 := by
        by_contra hge
        exact hImax ⟨hI, fun G hG hFIG ↦
          (Finset.eq_of_subset_of_card_le hFIG (by omega)).symm.subset⟩
      have hcard_split := Finset.card_sdiff_add_card_inter FB FI
      have hinter_le : (FB ∩ FI).card ≤ FI.card := Finset.card_le_card Finset.inter_subset_right
      by_cases hFIle2 : FI.card ≤ 2
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (FB \ FI).card)
        obtain ⟨heB, heI⟩ := Finset.mem_sdiff.mp he
        refine ⟨e, ⟨heB, heI⟩, ?_⟩; rw [← Finset.coe_insert, vamosIndep_coe_finset]
        refine ⟨by rw [Finset.card_insert_of_notMem heI]; omega, fun hmem ↦ ?_⟩
        have h4 := card_eq_four_of_mem_vamosCircuitHyperplanes _ hmem
        rw [Finset.card_insert_of_notMem heI] at h4; omega
      · have hFIeq3 : FI.card = 3 := by omega
        by_cases hdiff_le1 : (FB \ FI).card ≤ 1
        · obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (FB \ FI).card)
          obtain ⟨heB, heI⟩ := Finset.mem_sdiff.mp he
          have hins_eq : insert e FI = FB := Finset.eq_of_subset_of_card_le
            (Finset.insert_subset heB (Finset.inter_eq_right.mp
              (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))))
            (by rw [Finset.card_insert_of_notMem heI, hFIeq3, hFBcard])
          exact ⟨e, ⟨heB, heI⟩, by
            rw [← Finset.coe_insert, hins_eq]; exact vamosIndep_coe_finset.mpr hBmax.prop⟩
        · obtain ⟨e, he, henot⟩ := exists_insert_notMem_vamosCircuitHyperplanes hFIeq3
            Finset.sdiff_disjoint (by omega : 2 ≤ (FB \ FI).card)
          obtain ⟨heB, heI⟩ := Finset.mem_sdiff.mp he
          exact ⟨e, ⟨heB, heI⟩, by
            rw [← Finset.coe_insert, vamosIndep_coe_finset]
            exact ⟨by rw [Finset.card_insert_of_notMem heI, hFIeq3], henot⟩⟩)
    (fun I h ↦ h I Set.Subset.rfl (Set.toFinite I))
    (fun I _ ↦ Set.subset_univ I)).matroid

/-- The ground set of `vamosMatroid` is `Set.univ : Set (Fin 8)`. -/
@[simp, grind =] theorem vamosMatroid_ground : vamosMatroid.E = Set.univ := by rfl

/-- `vamosMatroid` has finite ground set. -/
instance instFiniteVamosMatroid : vamosMatroid.Finite := ⟨Set.finite_univ⟩

/-- Set-level characterization of independence in `vamosMatroid`. -/
theorem vamosMatroid_indep_iff {I : Set (Fin 8)} :
    vamosMatroid.Indep I ↔
      I.ncard ≤ 4 ∧ ∀ H ∈ vamosCircuitHyperplanes, ¬ (H : Set (Fin 8)) ⊆ I := by rfl

/-- `Finset` characterization of independence in `vamosMatroid`. -/
theorem vamosMatroid_indep_iff_finset {I : Finset (Fin 8)} :
    vamosMatroid.Indep (I : Set (Fin 8)) ↔ I.card ≤ 4 ∧ I ∉ vamosCircuitHyperplanes :=
  vamosIndep_coe_finset

/-- Set-level characterization of bases in `vamosMatroid`. -/
theorem vamosMatroid_isBase_iff {B : Set (Fin 8)} :
    vamosMatroid.IsBase B ↔
      B.ncard = 4 ∧ ∀ H ∈ vamosCircuitHyperplanes, ¬ (H : Set (Fin 8)) ⊆ B := by
  let FB : Finset (Fin 8) := (Set.toFinite B).toFinset
  have hFB : (FB : Set (Fin 8)) = B := (Set.toFinite B).coe_toFinset
  rw [← hFB, Matroid.isBase_iff_maximal_indep]
  have hmax_iff : Maximal vamosMatroid.Indep (FB : Set (Fin 8)) ↔
      Maximal (fun S : Finset (Fin 8) ↦ S.card ≤ 4 ∧ S ∉ vamosCircuitHyperplanes) FB :=
    maximal_vamosIndep_coe_finset
  rw [hmax_iff, Set.ncard_coe_finset]
  refine ⟨fun h ↦ ⟨card_eq_four_of_maximal_vamosIndep h, fun H hH hHFB ↦ ?_⟩,
    fun ⟨hcard, hnoH⟩ ↦ ⟨vamosIndep_coe_finset.mp ⟨by rw [Set.ncard_coe_finset]; omega, hnoH⟩,
      fun G hG hFBG ↦ (Finset.eq_of_subset_of_card_le hFBG (by omega)).symm.subset⟩⟩
  exact h.prop.2 (Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hHFB)
    (by rw [card_eq_four_of_mem_vamosCircuitHyperplanes H hH,
      card_eq_four_of_maximal_vamosIndep h]) ▸ hH)

/-- `Finset` characterization of bases in `vamosMatroid`. -/
theorem vamosMatroid_isBase_iff_finset {B : Finset (Fin 8)} :
    vamosMatroid.IsBase (B : Set (Fin 8)) ↔ B.card = 4 ∧ B ∉ vamosCircuitHyperplanes := by
  rw [vamosMatroid_isBase_iff, Set.ncard_coe_finset]
  refine and_congr_right fun hcard ↦ ⟨fun h hall ↦ h B hall Set.Subset.rfl, fun h H hH hHB ↦ ?_⟩
  exact h (Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hHB)
    (by rw [card_eq_four_of_mem_vamosCircuitHyperplanes H hH, hcard]) ▸ hH)

/-- The rank of `vamosMatroid` is `4`. -/
@[simp, grind =] theorem vamosMatroid_rank : vamosMatroid.rank = 4 := by
  have hB : vamosMatroid.IsBase (({0, 1, 2, 4} : Finset (Fin 8)) : Set (Fin 8)) := by
    rw [vamosMatroid_isBase_iff_finset, mem_vamosCircuitHyperplanes_iff]; decide
  rw [← hB.ncard_eq_rank, Set.ncard_coe_finset]; decide

/-- `vamosMatroid` has positive rank (`0 < vamosMatroid.rank`). -/
theorem vamosMatroid_rank_pos : 0 < vamosMatroid.rank := by rw [vamosMatroid_rank]; omega

/-- `vamosMatroid` has exactly `65` bases (`70 - 5` four-element subsets of `Fin 8`). -/
theorem vamosMatroid_card_basisSet : Nat.card vamosMatroid.BasisSet = 65 := by
  let BFin : Finset (Finset (Fin 8)) :=
    (Finset.univ : Finset (Fin 8)).powersetCard 4 \ vamosCircuitHyperplanes
  have hsub : vamosCircuitHyperplanes ⊆ (Finset.univ : Finset (Fin 8)).powersetCard 4 :=
    fun H hH ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ H, card_eq_four_of_mem_vamosCircuitHyperplanes H hH⟩
  have hcard : BFin.card = 65 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, vamosCircuitHyperplanes_def]; decide
  let e : vamosMatroid.BasisSet ≃ ↥BFin :=
    { toFun := fun S ↦ ⟨S.toFinset, Finset.mem_sdiff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩,
          (vamosMatroid_isBase_iff_finset.mp (by simpa using S.isBase)).2⟩⟩
      invFun := fun F ↦ Matroid.BasisSet.mk (F.1 : Set (Fin 8)) (vamosMatroid_isBase_iff_finset.mpr
        ⟨(Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp F.2).1).2,
          (Finset.mem_sdiff.mp F.2).2⟩)
      left_inv := fun S ↦ by ext x; simp
      right_inv := fun F ↦ by apply Subtype.ext; ext x; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

/-- `vamosMatroid` admits adjacent bases in `Matroid.BasisSet.basisExchangeGraph`. -/
theorem vamosMatroid_exists_adj :
    ∃ S T : vamosMatroid.BasisSet,
      (Matroid.BasisSet.basisExchangeGraph vamosMatroid).Adj S T := by
  have hS : vamosMatroid.IsBase (({0, 1, 2, 4} : Finset (Fin 8)) : Set (Fin 8)) := by
    rw [vamosMatroid_isBase_iff_finset, mem_vamosCircuitHyperplanes_iff]; decide
  have hT : vamosMatroid.IsBase (({0, 1, 2, 5} : Finset (Fin 8)) : Set (Fin 8)) := by
    rw [vamosMatroid_isBase_iff_finset, mem_vamosCircuitHyperplanes_iff]; decide
  refine ⟨Matroid.BasisSet.mk _ hS, Matroid.BasisSet.mk _ hT, ?_⟩
  have hsdiff : ({0, 1, 2, 4} : Finset (Fin 8)) \ {0, 1, 2, 5} = {4} := by decide
  rw [Matroid.BasisSet.basisExchangeGraph_adj_iff, Matroid.BasisSet.val_mk,
    Matroid.BasisSet.val_mk, ← Finset.coe_sdiff, hsdiff, Finset.coe_singleton,
    Set.encard_singleton]

/-- For any basis `B` of `vamosMatroid` and `u ∈ B`, `(vamosMatroid.upNeighbors B u).ncard` is
either `4` or `5`. -/
theorem vamosMatroid_ncard_upNeighbors_eq_four_or_five {B : Set (Fin 8)}
    (hB : vamosMatroid.IsBase B) {u : Fin 8} (hu : u ∈ B) :
    (vamosMatroid.upNeighbors B u).ncard = 4 ∨ (vamosMatroid.upNeighbors B u).ncard = 5 := by
  let FB : Finset (Fin 8) := (Set.toFinite B).toFinset
  have hFB : (FB : Set (Fin 8)) = B := (Set.toFinite B).coe_toFinset
  have huFB : u ∈ FB := by rwa [Set.Finite.mem_toFinset]
  have hU3 : (FB.erase u).card = 3 := by
    rw [Finset.card_erase_of_mem huFB, (vamosMatroid_isBase_iff_finset.mp (hFB.symm ▸ hB)).1]
  let C : Finset (Fin 8) := Finset.univ \ FB.erase u
  have hC5 : C.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU3]
  let FN : Finset (Fin 8) := vamosMatroid.upNeighborsFinset B u
  have hsub : FN ⊆ C := fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxmem ↦ by
    have hxnot : x ∉ B \ {u} := Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff hB hu)
      ((vamosMatroid.mem_upNeighborsFinset B u x).mp hx)
    rw [← hFB] at hxnot
    exact hxnot ⟨(Finset.mem_erase.mp hxmem).2, (Finset.mem_erase.mp hxmem).1⟩⟩
  have hdiff_le1 : (C \ FN).card ≤ 1 := by
    by_contra! hge2
    obtain ⟨x, hx, hxnot⟩ := exists_insert_notMem_vamosCircuitHyperplanes hU3
      (Finset.sdiff_disjoint.mono_left Finset.sdiff_subset) hge2
    have hxU : x ∉ FB.erase u := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
    have hxBase : vamosMatroid.IsBase (insert x (B \ {u})) := by
      have heq : ((insert x (FB.erase u) : Finset (Fin 8)) : Set (Fin 8)) = insert x (B \ {u}) := by
        simp [hFB]
      rw [← heq, vamosMatroid_isBase_iff_finset]
      exact ⟨by rw [Finset.card_insert_of_notMem hxU, hU3], hxnot⟩
    exact (Finset.mem_sdiff.mp hx).2 ((vamosMatroid.mem_upNeighborsFinset B u x).mpr
      ((vamosMatroid.mem_upNeighbors_iff B u x).mpr hxBase))
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  have hFN : FN.card = (vamosMatroid.upNeighbors B u).ncard :=
    vamosMatroid.card_upNeighborsFinset B u
  omega

/-- For any basis `B` of `vamosMatroid` and `u ∈ B`, `4 ≤ (vamosMatroid.upNeighbors B u).ncard`. -/
theorem vamosMatroid_four_le_ncard_upNeighbors {B : Set (Fin 8)}
    (hB : vamosMatroid.IsBase B) {u : Fin 8} (hu : u ∈ B) :
    4 ≤ (vamosMatroid.upNeighbors B u).ncard := by
  rcases vamosMatroid_ncard_upNeighbors_eq_four_or_five hB hu with h4 | h5 <;> omega

/-- For any basis `B` of `vamosMatroid` and `u ∈ B`, `(vamosMatroid.upNeighbors B u).ncard ≤ 5`. -/
theorem vamosMatroid_ncard_upNeighbors_le_five {B : Set (Fin 8)}
    (hB : vamosMatroid.IsBase B) {u : Fin 8} (hu : u ∈ B) :
    (vamosMatroid.upNeighbors B u).ncard ≤ 5 := by
  rcases vamosMatroid_ncard_upNeighbors_eq_four_or_five hB hu with h4 | h5 <;> omega

/-- For any adjacent bases `S, T` of `vamosMatroid` and `u ∈ S ∩ T`, the common up-neighborhood
`N(S - u) ∩ N(T - u)` has cardinality at least `2`. -/
theorem vamosMatroid_two_le_ncard_inter_upNeighbors (S T : vamosMatroid.BasisSet)
    (hadj : (Matroid.BasisSet.basisExchangeGraph vamosMatroid).Adj S T) {u : Fin 8}
    (hu : u ∈ S.val ∩ T.val) :
    2 ≤ (vamosMatroid.upNeighbors S.val u ∩ vamosMatroid.upNeighbors T.val u).ncard := by
  have hsdiff1 : (S.toFinset \ T.toFinset).card = 1 := by
    rw [← Set.ncard_coe_finset, Finset.coe_sdiff, S.coe_toFinset, T.coe_toFinset]
    exact (Matroid.BasisSet.basisExchangeGraph_adj_iff_ncard vamosMatroid S T).mp hadj
  have hS4 : S.toFinset.card = 4 := by rw [S.card_toFinset, vamosMatroid_rank]
  have hinter3 : (S.toFinset ∩ T.toFinset).card = 3 := by
    have h := Finset.card_sdiff_add_card_inter S.toFinset T.toFinset; omega
  let U : Finset (Fin 8) := (S.toFinset ∩ T.toFinset).erase u
  have hU2 : U.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨S.mem_toFinset.mpr hu.1,
      T.mem_toFinset.mpr hu.2⟩), hinter3]
  let NS := vamosMatroid.upNeighborsFinset S.val u
  let NT := vamosMatroid.upNeighborsFinset T.val u
  have hsub : NS ∪ NT ⊆ Finset.univ \ U := Finset.union_subset
    (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU ↦
      Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff S.isBase hu.1)
        ((vamosMatroid.mem_upNeighborsFinset S.val u x).mp hx)
        ⟨S.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hxU).2).1,
          (Finset.mem_erase.mp hxU).1⟩⟩)
    (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU ↦
      Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff T.isBase hu.2)
        ((vamosMatroid.mem_upNeighborsFinset T.val u x).mp hx)
        ⟨T.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hxU).2).2,
          (Finset.mem_erase.mp hxU).1⟩⟩)
  have hunion_le : (NS ∪ NT).card ≤ 6 := by
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
      Fintype.card_fin, hU2] at hle
  have hci := Finset.card_union_add_card_inter NS NT
  have h1 : 4 ≤ NS.card :=
    (vamosMatroid.card_upNeighborsFinset S.val u).symm ▸
      vamosMatroid_four_le_ncard_upNeighbors S.isBase hu.1
  have h2 : 4 ≤ NT.card :=
    (vamosMatroid.card_upNeighborsFinset T.val u).symm ▸
      vamosMatroid_four_le_ncard_upNeighbors T.isBase hu.2
  have hint : (NS ∩ NT).card =
      (vamosMatroid.upNeighbors S.val u ∩ vamosMatroid.upNeighbors T.val u).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_inter, vamosMatroid.coe_upNeighborsFinset,
      vamosMatroid.coe_upNeighborsFinset]
  omega

private lemma vamos_linearIndependent_four_iff {K : Type*} [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] {v : Fin 8 → V}
    (hv : ∀ I : Finset (Fin 8), (I.card ≤ 4 ∧ I ∉ vamosCircuitHyperplanes) ↔
      LinearIndependent K (fun x : ↥(I : Set (Fin 8)) ↦ v x.1))
    {f : Fin 4 → Fin 8} (hf : Function.Injective f) :
    LinearIndependent K (v ∘ f) ↔ Finset.univ.image f ∉ vamosCircuitHyperplanes := by
  let I : Finset (Fin 8) := Finset.univ.image f
  have hcard : I.card = 4 := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let g : Fin 4 ≃ ↥(I : Set (Fin 8)) :=
    Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_coe.mpr (Finset.mem_image_of_mem f
      (Finset.mem_univ i))⟩) ⟨fun i j h ↦ hf (Subtype.mk.inj h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact ⟨i, rfl⟩⟩
  have hcomp : v ∘ f = (fun x : ↥(I : Set (Fin 8)) ↦ v x.1) ∘ g := rfl
  rw [hcomp, linearIndependent_equiv g, ← hv I, hcard, and_iff_right (le_refl 4)]

private lemma vamos_hinge_mem_pair_span {K : Type*} [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] {v : Fin 8 → V}
    (a₀ a₁ : Fin 8) (h23 : ¬ LinearIndependent K (v ∘ ![a₀, a₁, 2, 3]))
    (h45 : ¬ LinearIndependent K (v ∘ ![a₀, a₁, 4, 5]))
    (h24 : LinearIndependent K (v ∘ ![a₀, a₁, 2, 4]))
    {p : Fin 4 → K} (hp : p 0 • v 2 + p 1 • v 3 + p 2 • v 4 + p 3 • v 5 = 0) :
    ∃ x₀ x₁ : K, p 0 • v 2 + p 1 • v 3 = x₀ • v a₀ + x₁ • v a₁ := by
  rw [Fintype.linearIndependent_iff] at h23 h45 h24; push Not at h23 h45
  obtain ⟨c, hc_sum, ic, hic⟩ := h23; obtain ⟨d, hd_sum, id, hid⟩ := h45
  have hc : c 0 • v a₀ + c 1 • v a₁ + c 2 • v 2 + c 3 • v 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc_sum
  have hd : d 0 • v a₀ + d 1 • v a₁ + d 2 • v 4 + d 3 • v 5 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hd_sum
  have hc3 : c 3 ≠ 0 := fun hz ↦ by
    have h0 : ∑ j : Fin 4, ![c 0, c 1, c 2, 0] j • (v ∘ ![a₀, a₁, 2, 4]) j = 0 := by
      simpa [Fin.sum_univ_four, hz, add_assoc] using hc
    fin_cases ic; exacts [hic (h24 _ h0 0), hic (h24 _ h0 1), hic (h24 _ h0 2), hic hz]
  have hd3 : d 3 ≠ 0 := fun hz ↦ by
    have h0 : ∑ j : Fin 4, ![d 0, d 1, 0, d 2] j • (v ∘ ![a₀, a₁, 2, 4]) j = 0 := by
      simpa [Fin.sum_univ_four, hz, add_assoc] using hd
    fin_cases id; exacts [hid (h24 _ h0 0), hid (h24 _ h0 1), hid (h24 _ h0 3), hid hz]
  let α₀ : K := -(c 3)⁻¹ * c 0; let α₁ : K := -(c 3)⁻¹ * c 1; let β₂ : K := -(c 3)⁻¹ * c 2
  have hv3 : v 3 = α₀ • v a₀ + α₁ • v a₁ + β₂ • v 2 := by
    have hmul := congrArg (fun w ↦ (c 3)⁻¹ • w) hc
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc3, one_smul, smul_zero] at hmul
    rw [eq_neg_of_add_eq_zero_right hmul]; simp only [α₀, α₁, β₂, neg_mul, mul_smul, neg_smul]; abel
  let γ₀ : K := -(d 3)⁻¹ * d 0; let γ₁ : K := -(d 3)⁻¹ * d 1; let δ₄ : K := -(d 3)⁻¹ * d 2
  have hv5 : v 5 = γ₀ • v a₀ + γ₁ • v a₁ + δ₄ • v 4 := by
    have hmul := congrArg (fun w ↦ (d 3)⁻¹ • w) hd
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hd3, one_smul, smul_zero] at hmul
    rw [eq_neg_of_add_eq_zero_right hmul]; simp only [γ₀, γ₁, δ₄, neg_mul, mul_smul, neg_smul]; abel
  have hrel : ∑ j : Fin 4, ![p 1 * α₀ + p 3 * γ₀, p 1 * α₁ + p 3 * γ₁,
      p 0 + p 1 * β₂, p 2 + p 3 * δ₄] j • (v ∘ ![a₀, a₁, 2, 4]) j = 0 := by
    rw [Fin.sum_univ_four]
    dsimp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hp' := hp; rw [hv3, hv5] at hp'
    simp only [add_smul, smul_add, mul_smul] at hp' ⊢; rw [← hp']; abel
  have hp0_eq : p 0 = -(p 1 * β₂) := eq_neg_of_add_eq_zero_left (h24 _ hrel 2)
  refine ⟨p 1 * α₀, p 1 * α₁, ?_⟩
  rw [hp0_eq, hv3]; simp only [smul_add, mul_smul, neg_smul]; abel

private lemma not_exists_vamos_rep {K : Type*} [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] (v : Fin 8 → V)
    (hv : ∀ I : Finset (Fin 8), (I.card ≤ 4 ∧ I ∉ vamosCircuitHyperplanes) ↔
      LinearIndependent K (fun x : ↥(I : Set (Fin 8)) ↦ v x.1)) : False := by
  have hinj : ∀ f : Fin 4 → Fin 8, (∀ i j : Fin 4, i ≠ j → f i ≠ f j) → Function.Injective f :=
    fun f h i j hij ↦ by_contra fun hne ↦ h i j hne hij
  have hli := fun f (hf : ∀ i j : Fin 4, i ≠ j → f i ≠ f j) ↦
    vamos_linearIndependent_four_iff hv (hinj f hf)
  have hdep2345 : ¬ LinearIndependent K (v ∘ ![2, 3, 4, 5]) := by
    rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide
  rw [Fintype.linearIndependent_iff] at hdep2345; push Not at hdep2345
  obtain ⟨p, hp_sum, ip, hip⟩ := hdep2345
  have hp : p 0 • v 2 + p 1 • v 3 + p 2 • v 4 + p 3 • v 5 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hp_sum
  obtain ⟨x₀, x₁, hx⟩ := vamos_hinge_mem_pair_span 0 1
    (by rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide)
    (by rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide)
    (by rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide) hp
  obtain ⟨y₆, y₇, hy⟩ := vamos_hinge_mem_pair_span 6 7
    (by rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide)
    (by rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide)
    (by rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide) hp
  have hind0167 : LinearIndependent K (v ∘ ![0, 1, 6, 7]) := by
    rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide
  have hxy : ∑ j : Fin 4, ![x₀, x₁, -y₆, -y₇] j • (v ∘ ![0, 1, 6, 7]) j = 0 := by
    rw [Fin.sum_univ_four]
    dsimp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsub := sub_eq_zero.mpr (hx.symm.trans hy)
    simp only [neg_smul] at hsub ⊢; rw [← hsub]; abel
  rw [Fintype.linearIndependent_iff] at hind0167
  have hx₀ : x₀ = 0 := hind0167 _ hxy 0; have hx₁ : x₁ = 0 := hind0167 _ hxy 1
  have hu0 : p 0 • v 2 + p 1 • v 3 = 0 := by rw [hx, hx₀, hx₁, zero_smul, zero_smul, add_zero]
  have hv45 : p 2 • v 4 + p 3 • v 5 = 0 := by simpa [hu0] using hp
  have hind0236 : LinearIndependent K (v ∘ ![0, 2, 3, 6]) := by
    rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide
  have hind0456 : LinearIndependent K (v ∘ ![0, 4, 5, 6]) := by
    rw [hli _ (by decide), mem_vamosCircuitHyperplanes_iff]; decide
  rw [Fintype.linearIndependent_iff] at hind0236 hind0456
  have hp23_sum : ∑ j : Fin 4, ![0, p 0, p 1, 0] j • (v ∘ ![0, 2, 3, 6]) j = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hu0
  have hp45_sum : ∑ j : Fin 4, ![0, p 2, p 3, 0] j • (v ∘ ![0, 4, 5, 6]) j = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hv45
  fin_cases ip; exacts [hip (hind0236 _ hp23_sum 1), hip (hind0236 _ hp23_sum 2),
    hip (hind0456 _ hp45_sum 1), hip (hind0456 _ hp45_sum 2)]

/-- `vamosMatroid` is not linearly representable over any division ring `K`. -/
theorem vamosMatroid_not_isRepresentableOver (K : Type*) [DivisionRing K] :
    ¬ vamosMatroid.IsRepresentableOver K := by
  intro hrep
  obtain ⟨v, hv_eq⟩ := (Matroid.isRepresentableOver_def K vamosMatroid).mp hrep
  exact not_exists_vamos_rep v fun I ↦ by
    have hsubE : (I : Set (Fin 8)) ⊆ vamosMatroid.E := by
      rw [vamosMatroid_ground]; exact Set.subset_univ _
    rw [← vamosMatroid_indep_iff_finset]
    conv_lhs => rw [hv_eq]
    rw [Matroid.vectorMatroid_indep_iff, and_iff_right hsubE]

end VamosMatroid

/-! ### 3. The 14-Element Negatively Curved Rank-3 ℝ-Linear Matroid -/

section NegCurvRankThree

/-- Vector family `negCurvRankThreeVec : Fin 14 → (Fin 3 → ℝ)` realizing the `14`-element rank-`3`
matroid with negatively curved basis exchange walk. -/
def negCurvRankThreeVec (i : Fin 14) : Fin 3 → ℝ :=
  if i = 0 then ![1, 0, 0] else if i = 1 then ![0, 1, 0] else if i = 2 then ![0, 0, 1]
  else if i = 3 then ![1, 1, 1] else if i.val ≤ 8 then ![0, 1, 0] else ![1, 0, 0]

/-- Definitional formula for `negCurvRankThreeVec`. -/
theorem negCurvRankThreeVec_def : negCurvRankThreeVec = fun i : Fin 14 ↦
    if i = 0 then ![1, 0, 0] else if i = 1 then ![0, 1, 0] else if i = 2 then ![0, 0, 1]
    else if i = 3 then ![1, 1, 1] else if i.val ≤ 8 then ![0, 1, 0] else ![1, 0, 0] := by rfl

/-- Evaluation formula for `negCurvRankThreeVec`. -/
@[simp] theorem negCurvRankThreeVec_apply (i : Fin 14) :
    negCurvRankThreeVec i =
      if i = 0 then ![1, 0, 0] else if i = 1 then ![0, 1, 0] else if i = 2 then ![0, 0, 1]
      else if i = 3 then ![1, 1, 1] else if i.val ≤ 8 then ![0, 1, 0] else ![1, 0, 0] := by rfl

/-- Parallel-class index in `Fin 4` (`0` for `s, w₁..w₅`, `1` for `t, v₁..v₅`, `2` for `u`, `3` for
`u'`) for `negCurvRankThreeVec`. -/
def negCurvClass (i : Fin 14) : Fin 4 :=
  if i = 0 ∨ 9 ≤ i.val then 0 else if i = 1 ∨ (4 ≤ i.val ∧ i.val ≤ 8) then 1
  else if i = 2 then 2 else 3

/-- Definitional formula for `negCurvClass`. -/
theorem negCurvClass_def : negCurvClass = fun i : Fin 14 ↦
    if i = 0 ∨ 9 ≤ i.val then 0 else if i = 1 ∨ (4 ≤ i.val ∧ i.val ≤ 8) then 1
    else if i = 2 then 2 else 3 := by rfl

/-- Evaluation formula for `negCurvClass`. -/
@[simp] theorem negCurvClass_apply (i : Fin 14) :
    negCurvClass i =
      if i = 0 ∨ 9 ≤ i.val then 0 else if i = 1 ∨ (4 ≤ i.val ∧ i.val ≤ 8) then 1
      else if i = 2 then 2 else 3 := by rfl

private def negCurvProtoVec : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 1]

private lemma negCurvRankThreeVec_eq_proto (i : Fin 14) :
    negCurvRankThreeVec i = negCurvProtoVec (negCurvClass i) := by fin_cases i <;> rfl

private lemma negCurvProtoVec_injective : Function.Injective negCurvProtoVec := by
  intro a b hab
  have h0 := congr_fun hab 0; have h1 := congr_fun hab 1; have h2 := congr_fun hab 2
  fin_cases a <;> fin_cases b <;> simp [negCurvProtoVec] at h0 h1 h2 <;> rfl

/-- Two elements of `Fin 14` map to the same vector under `negCurvRankThreeVec` iff they lie in
the same `negCurvClass`. -/
theorem negCurvRankThreeVec_eq_iff (x y : Fin 14) :
    negCurvRankThreeVec x = negCurvRankThreeVec y ↔ negCurvClass x = negCurvClass y := by
  rw [negCurvRankThreeVec_eq_proto x, negCurvRankThreeVec_eq_proto y]
  exact negCurvProtoVec_injective.eq_iff

private lemma linearIndependent_negCurvProtoVec_erase (k : Fin 4) :
    LinearIndependent ℝ
      (fun x : ↥(Finset.univ.erase k : Finset (Fin 4)) ↦ negCurvProtoVec x.1) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hsum x
  let c' : Fin 4 → ℝ := fun j ↦
    if hj : j ∈ (Finset.univ.erase k : Finset (Fin 4)) then c ⟨j, hj⟩ else 0
  have hc'k : c' k = 0 := by simp [c']
  have hc'x : c' x.1 = c x := by simp [c', (Finset.mem_erase.mp x.2).1]
  have hsum_erase : (∑ j ∈ Finset.univ.erase k, c' j • negCurvProtoVec j) = 0 := by
    rw [← Finset.sum_coe_sort (Finset.univ.erase k) (fun j ↦ c' j • negCurvProtoVec j), ← hsum]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [c', (Finset.mem_erase.mp y.2).1]
  have hsum' : ∑ j : Fin 4, c' j • negCurvProtoVec j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c' j • negCurvProtoVec j)
      (Finset.mem_univ k), hsum_erase, hc'k, zero_smul, zero_add]
  have h0 : c' 0 + c' 3 = 0 := by simpa [Fin.sum_univ_four, negCurvProtoVec] using congr_fun hsum' 0
  have h1 : c' 1 + c' 3 = 0 := by simpa [Fin.sum_univ_four, negCurvProtoVec] using congr_fun hsum' 1
  have h2 : c' 2 + c' 3 = 0 := by simpa [Fin.sum_univ_four, negCurvProtoVec] using congr_fun hsum' 2
  rw [← hc'x]
  fin_cases k
  · have hk : c' 0 = 0 := hc'k; fin_cases x <;> dsimp <;> linarith
  · have hk : c' 1 = 0 := hc'k; fin_cases x <;> dsimp <;> linarith
  · have hk : c' 2 = 0 := hc'k; fin_cases x <;> dsimp <;> linarith
  · have hk : c' 3 = 0 := hc'k; fin_cases x <;> dsimp <;> linarith

private lemma not_linearIndependent_negCurvProtoVec :
    ¬ LinearIndependent ℝ negCurvProtoVec := by
  rw [Fintype.linearIndependent_iff]; push Not
  refine ⟨![1, 1, 1, -1], ?_, 0, by simp⟩
  ext i; fin_cases i <;> simp [Fin.sum_univ_four, negCurvProtoVec]

/-- The `14`-element rank-`3` vector matroid over `ℝ` realizing the negatively curved basis
exchange walk example. -/
noncomputable def negCurvRankThreeMatroid : Matroid (Fin 14) :=
  Matroid.vectorMatroid ℝ negCurvRankThreeVec Set.univ

/-- Definitional formula for `negCurvRankThreeMatroid`. -/
theorem negCurvRankThreeMatroid_def :
    negCurvRankThreeMatroid = Matroid.vectorMatroid ℝ negCurvRankThreeVec Set.univ := by rfl

/-- The ground set of `negCurvRankThreeMatroid` is `Set.univ : Set (Fin 14)`. -/
@[simp, grind =] theorem negCurvRankThreeMatroid_ground :
    negCurvRankThreeMatroid.E = Set.univ := by rfl

/-- `negCurvRankThreeMatroid` has finite ground set. -/
instance instFiniteNegCurvRankThreeMatroid : negCurvRankThreeMatroid.Finite := ⟨Set.finite_univ⟩

/-- `negCurvRankThreeMatroid` is linearly representable over `ℝ`. -/
theorem negCurvRankThreeMatroid_isRepresentableOver_real :
    negCurvRankThreeMatroid.IsRepresentableOver ℝ := by
  rw [negCurvRankThreeMatroid_def]
  exact Matroid.vectorMatroid_isRepresentableOver ℝ negCurvRankThreeVec Set.univ

/-- `Finset` characterization of independence in `negCurvRankThreeMatroid`. -/
theorem negCurvRankThreeMatroid_indep_iff_finset {I : Finset (Fin 14)} :
    negCurvRankThreeMatroid.Indep (I : Set (Fin 14)) ↔
      I.card ≤ 3 ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → negCurvClass x ≠ negCurvClass y := by
  rw [negCurvRankThreeMatroid_def, Matroid.vectorMatroid_indep_iff,
    and_iff_right (Set.subset_univ _)]
  refine ⟨fun hli ↦ ?_, fun ⟨hcard, hinj⟩ ↦ ?_⟩
  · have hinj : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → negCurvClass x ≠ negCurvClass y :=
      fun x hx y hy hne h ↦ by
        have hvec : (fun z : ↥(I : Set (Fin 14)) ↦ negCurvRankThreeVec z.1) ⟨x, hx⟩ =
            (fun z : ↥(I : Set (Fin 14)) ↦ negCurvRankThreeVec z.1) ⟨y, hy⟩ :=
          (negCurvRankThreeVec_eq_iff x y).mpr h
        exact hne (Subtype.mk.inj (hli.injective hvec))
    refine ⟨?_, hinj⟩; by_contra! hge4
    have himg_card : (I.image negCurvClass).card = I.card :=
      Finset.card_image_of_injOn fun x hx y hy hxy ↦
        by_contra fun hne ↦ hinj x hx y hy hne hxy
    have himg_le4 : (I.image negCurvClass).card ≤ 4 := by
      simpa using Finset.card_le_univ (I.image negCurvClass)
    have himg_univ : I.image negCurvClass = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    choose f hfI hfcls using fun j : Fin 4 ↦ Finset.mem_image.mp (himg_univ ▸ Finset.mem_univ j)
    have hcomp : (fun z : ↥(I : Set (Fin 14)) ↦ negCurvRankThreeVec z.1) ∘
        (fun j : Fin 4 ↦ (⟨f j, hfI j⟩ : ↥(I : Set (Fin 14)))) = negCurvProtoVec := by
      ext j i; rw [Function.comp_apply, negCurvRankThreeVec_eq_proto, hfcls j]
    exact not_linearIndependent_negCurvProtoVec (hcomp ▸ hli.comp _ fun a b hab ↦ by
      have h := Subtype.mk.inj hab; rw [← hfcls a, ← hfcls b, h])
  · have himg_lt : (I.image negCurvClass).card < (Finset.univ : Finset (Fin 4)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact (Finset.card_image_le).trans_lt (by omega)
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ∉ I.image negCurvClass := by
      by_contra! hall; exact (lt_irrefl _) ((Finset.eq_univ_iff_forall.mpr hall) ▸ himg_lt)
    let f : ↥(I : Set (Fin 14)) → ↥(Finset.univ.erase k : Finset (Fin 4)) := fun x ↦
      ⟨negCurvClass x.1, Finset.mem_erase.mpr
        ⟨fun heq ↦ hk (heq ▸ Finset.mem_image_of_mem _ x.2), Finset.mem_univ _⟩⟩
    have hcomp : (fun x : ↥(I : Set (Fin 14)) ↦ negCurvRankThreeVec x.1) =
        (fun y : ↥(Finset.univ.erase k : Finset (Fin 4)) ↦ negCurvProtoVec y.1) ∘ f := by
      ext x i; exact congr_fun (negCurvRankThreeVec_eq_proto x.1) i
    rw [hcomp]; exact (linearIndependent_negCurvProtoVec_erase k).comp f fun x y hxy ↦
      by_contra fun hne ↦ hinj x.1 x.2 y.1 y.2 (fun h ↦ hne (Subtype.ext h)) (Subtype.mk.inj hxy)

/-- The distinguished basis `S = {s, u, u'} = {0, 2, 3}` in `negCurvRankThreeMatroid`. -/
def negCurvBaseS : Finset (Fin 14) := {0, 2, 3}
/-- Definitional formula for `negCurvBaseS`. -/
theorem negCurvBaseS_def : negCurvBaseS = ({0, 2, 3} : Finset (Fin 14)) := by rfl
/-- Membership characterization for `negCurvBaseS`. -/
@[simp] theorem mem_negCurvBaseS_iff {x : Fin 14} :
    x ∈ negCurvBaseS ↔ x = 0 ∨ x = 2 ∨ x = 3 := by simp [negCurvBaseS_def]

/-- The distinguished adjacent basis `T = {t, u, u'} = {1, 2, 3}` in `negCurvRankThreeMatroid`. -/
def negCurvBaseT : Finset (Fin 14) := {1, 2, 3}
/-- Definitional formula for `negCurvBaseT`. -/
theorem negCurvBaseT_def : negCurvBaseT = ({1, 2, 3} : Finset (Fin 14)) := by rfl
/-- Membership characterization for `negCurvBaseT`. -/
@[simp] theorem mem_negCurvBaseT_iff {x : Fin 14} :
    x ∈ negCurvBaseT ↔ x = 1 ∨ x = 2 ∨ x = 3 := by simp [negCurvBaseT_def]

/-- `negCurvBaseS = {0, 2, 3}` is a basis of `negCurvRankThreeMatroid`. -/
theorem negCurvBaseS_isBase : negCurvRankThreeMatroid.IsBase (negCurvBaseS : Set (Fin 14)) := by
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨negCurvRankThreeMatroid_indep_iff_finset.mpr (by decide), fun J hJ hSJ ↦ ?_⟩
  have hJ3 : J.ncard ≤ 3 := by
    let FJ : Finset (Fin 14) := (Set.toFinite J).toFinset
    have hFJ : (FJ : Set (Fin 14)) = J := (Set.toFinite J).coe_toFinset
    rw [← hFJ] at hJ ⊢; rw [Set.ncard_coe_finset]
    exact (negCurvRankThreeMatroid_indep_iff_finset.mp hJ).1
  have hS3 : (negCurvBaseS : Set (Fin 14)).ncard = 3 := by
    rw [Set.ncard_coe_finset, negCurvBaseS_def]; decide
  exact (Set.eq_of_subset_of_ncard_le hSJ (by omega) (Set.toFinite J)).symm.subset

/-- The rank of `negCurvRankThreeMatroid` is `3`. -/
@[simp, grind =] theorem negCurvRankThreeMatroid_rank : negCurvRankThreeMatroid.rank = 3 := by
  rw [← negCurvBaseS_isBase.ncard_eq_rank, Set.ncard_coe_finset, negCurvBaseS_def]; decide

/-- `negCurvRankThreeMatroid` has positive rank (`0 < negCurvRankThreeMatroid.rank`). -/
theorem negCurvRankThreeMatroid_rank_pos : 0 < negCurvRankThreeMatroid.rank := by
  rw [negCurvRankThreeMatroid_rank]; omega

/-- `Finset` characterization of bases in `negCurvRankThreeMatroid`. -/
theorem negCurvRankThreeMatroid_isBase_iff_finset {B : Finset (Fin 14)} :
    negCurvRankThreeMatroid.IsBase (B : Set (Fin 14)) ↔
      B.card = 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → negCurvClass x ≠ negCurvClass y := by
  refine ⟨fun hB ↦ ⟨?_, (negCurvRankThreeMatroid_indep_iff_finset.mp hB.indep).2⟩,
    fun ⟨hcard, hinj⟩ ↦ ?_⟩
  · have h := hB.ncard_eq_rank; rwa [Set.ncard_coe_finset, negCurvRankThreeMatroid_rank] at h
  · have hI := negCurvRankThreeMatroid_indep_iff_finset.mpr ⟨by omega, hinj⟩
    refine hI.isBase_of_eRk_ge (Finset.finite_toSet B) ?_
    rw [hI.eRk_eq_encard, ← (Finset.finite_toSet B).cast_ncard_eq, Set.ncard_coe_finset, hcard,
      ← Matroid.cast_rank_eq, negCurvRankThreeMatroid_rank]

private lemma negCurv_card_three_and_inj {x y z : Fin 14}
    (hxy : negCurvClass x ≠ negCurvClass y) (hxz : negCurvClass x ≠ negCurvClass z)
    (hyz : negCurvClass y ≠ negCurvClass z) :
    ({x, y, z} : Finset (Fin 14)).card = 3 ∧
      ∀ a ∈ ({x, y, z} : Finset (Fin 14)), ∀ b ∈ ({x, y, z} : Finset (Fin 14)),
        a ≠ b → negCurvClass a ≠ negCurvClass b := by
  have hxy' : x ≠ y := fun h ↦ hxy (h ▸ rfl)
  have hxz' : x ≠ z := fun h ↦ hxz (h ▸ rfl)
  have hyz' : y ≠ z := fun h ↦ hyz (h ▸ rfl)
  refine ⟨by rw [Finset.card_insert_of_notMem (by simp [hxy', hxz']),
      Finset.card_insert_of_notMem (by simp [hyz']), Finset.card_singleton], ?_⟩
  rintro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  exacts [absurd rfl hab, hxy, hxz, hxy.symm, absurd rfl hab, hyz, hxz.symm, hyz.symm,
    absurd rfl hab]

/-- Equivalence between bases of `negCurvRankThreeMatroid` and the seven explicit `3`-element
basis families `{s,u,u'}`, `{t,u,u'}`, `{s,t,u}/{s,t,u'}`, `{s,u,v_i}/{s,u',v_i}`,
`{t,u,w_i}/{t,u',w_i}`, `{u,u',v_i}/{u,u',w_i}`, and `{u,v_i,w_j}/{u',v_i,w_j}`. -/
theorem negCurvRankThreeMatroid_isBase_iff_seven_families {B : Finset (Fin 14)} :
    negCurvRankThreeMatroid.IsBase (B : Set (Fin 14)) ↔
      B = {0, 2, 3} ∨ B = {1, 2, 3} ∨ (B = {0, 1, 2} ∨ B = {0, 1, 3}) ∨
      (∃ v : Fin 14, 4 ≤ v.val ∧ v.val ≤ 8 ∧ (B = {0, 2, v} ∨ B = {0, 3, v})) ∨
      (∃ w : Fin 14, 9 ≤ w.val ∧ (B = {1, 2, w} ∨ B = {1, 3, w})) ∨
      (∃ z : Fin 14, 4 ≤ z.val ∧ B = {2, 3, z}) ∨
      (∃ v w : Fin 14, 4 ≤ v.val ∧ v.val ≤ 8 ∧ 9 ≤ w.val ∧ (B = {2, v, w} ∨ B = {3, v, w})) := by
  rw [negCurvRankThreeMatroid_isBase_iff_finset]; refine ⟨fun ⟨hcard, hinj⟩ ↦ ?_, ?_⟩
  · have hcard_img : (B.image negCurvClass).card = 3 := by
      rw [Finset.card_image_of_injOn (fun x hx y hy hxy ↦
        by_contra fun hne ↦ hinj x hx y hy hne hxy), hcard]
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ∉ B.image negCurvClass := by
      by_contra! hall; have heq := Finset.eq_univ_iff_forall.mpr hall
      rw [heq, Finset.card_univ, Fintype.card_fin] at hcard_img; omega
    have himg_eq : B.image negCurvClass = Finset.univ.erase k :=
      Finset.eq_of_subset_of_card_le
        (fun j hj ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hk (heq ▸ hj), Finset.mem_univ j⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          hcard_img])
    have hmem : ∀ c : Fin 4, c ≠ k → ∃ x ∈ B, negCurvClass x = c := fun c hck ↦
      Finset.mem_image.mp (himg_eq ▸ Finset.mem_erase.mpr ⟨hck, Finset.mem_univ c⟩)
    have hcls2 : ∀ x : Fin 14, negCurvClass x = 2 → x = 2 := by
      intro x hx; fin_cases x <;> first | rfl | cases hx
    have hcls3 : ∀ x : Fin 14, negCurvClass x = 3 → x = 3 := by
      intro x hx; fin_cases x <;> first | rfl | cases hx
    have hcls0 : ∀ x : Fin 14, negCurvClass x = 0 → x = 0 ∨ 9 ≤ x.val := by
      intro x hx; fin_cases x <;> first | exact Or.inl rfl | (right; decide) | cases hx
    have hcls1 : ∀ x : Fin 14, negCurvClass x = 1 → x = 1 ∨ (4 ≤ x.val ∧ x.val ≤ 8) := by
      intro x hx; fin_cases x <;> first | exact Or.inl rfl | (right; decide) | cases hx
    have hBeq : ∀ x y z : Fin 14, x ∈ B → y ∈ B → z ∈ B →
        negCurvClass x ≠ negCurvClass y → negCurvClass x ≠ negCurvClass z →
        negCurvClass y ≠ negCurvClass z → B = {x, y, z} := fun x y z hx hy hz hxy hxz hyz ↦ by
      have hxy' : x ≠ y := fun h ↦ hxy (h ▸ rfl)
      have hxz' : x ≠ z := fun h ↦ hxz (h ▸ rfl)
      have hyz' : y ≠ z := fun h ↦ hyz (h ▸ rfl)
      exact (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz)))
        (by rw [hcard, Finset.card_insert_of_notMem (by simp [hxy', hxz']),
          Finset.card_insert_of_notMem (by simp [hyz']), Finset.card_singleton])).symm
    fin_cases k
    · obtain ⟨v, hvB, hv1⟩ := hmem 1 (by decide)
      obtain ⟨u, huB, hu2⟩ := hmem 2 (by decide); obtain ⟨u', hu'B, hu'3⟩ := hmem 3 (by decide)
      have hB := hcls3 u' hu'3 ▸ hcls2 u hu2 ▸ hBeq u u' v huB hu'B hvB
        (by rw [hu2, hu'3]; decide) (by rw [hu2, hv1]; decide) (by rw [hu'3, hv1]; decide)
      rcases hcls1 v hv1 with rfl | ⟨hv4, _⟩
      · exact Or.inr (Or.inl (by rw [hB]; decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv4, hB⟩)))))
    · obtain ⟨w, hwB, hw0⟩ := hmem 0 (by decide)
      obtain ⟨u, huB, hu2⟩ := hmem 2 (by decide); obtain ⟨u', hu'B, hu'3⟩ := hmem 3 (by decide)
      have hB := hcls3 u' hu'3 ▸ hcls2 u hu2 ▸ hBeq u u' w huB hu'B hwB
        (by rw [hu2, hu'3]; decide) (by rw [hu2, hw0]; decide) (by rw [hu'3, hw0]; decide)
      rcases hcls0 w hw0 with rfl | hw9
      · exact Or.inl (by rw [hB]; decide)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, by omega, hB⟩)))))
    · obtain ⟨w, hwB, hw0⟩ := hmem 0 (by decide); obtain ⟨v, hvB, hv1⟩ := hmem 1 (by decide)
      obtain ⟨u', hu'B, hu'3⟩ := hmem 3 (by decide)
      have hB := hcls3 u' hu'3 ▸ hBeq w u' v hwB hu'B hvB
        (by rw [hw0, hu'3]; decide) (by rw [hw0, hv1]; decide) (by rw [hu'3, hv1]; decide)
      rcases hcls0 w hw0 with rfl | hw9 <;> rcases hcls1 v hv1 with rfl | ⟨hv4, hv8⟩
      · exact Or.inr (Or.inr (Or.inl (Or.inr (by rw [hB]; decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv4, hv8, Or.inr hB⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨w, hw9, Or.inr (by rw [hB]; ext a; simp; tauto)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨v, w, hv4, hv8, hw9, Or.inr (by rw [hB]; ext a; simp; tauto)⟩)))))
    · obtain ⟨w, hwB, hw0⟩ := hmem 0 (by decide); obtain ⟨v, hvB, hv1⟩ := hmem 1 (by decide)
      obtain ⟨u, huB, hu2⟩ := hmem 2 (by decide)
      have hB := hcls2 u hu2 ▸ hBeq w u v hwB huB hvB
        (by rw [hw0, hu2]; decide) (by rw [hw0, hv1]; decide) (by rw [hu2, hv1]; decide)
      rcases hcls0 w hw0 with rfl | hw9 <;> rcases hcls1 v hv1 with rfl | ⟨hv4, hv8⟩
      · exact Or.inr (Or.inr (Or.inl (Or.inl (by rw [hB]; decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv4, hv8, Or.inl hB⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨w, hw9, Or.inl (by rw [hB]; ext a; simp; tauto)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨v, w, hv4, hv8, hw9, Or.inl (by rw [hB]; ext a; simp; tauto)⟩)))))
  · have hcv : ∀ v : Fin 14, 4 ≤ v.val → v.val ≤ 8 → negCurvClass v = 1 := fun v h4 h8 ↦ by
      fin_cases v <;> (simp only at h4 h8; first | omega | decide)
    have hcw : ∀ w : Fin 14, 9 ≤ w.val → negCurvClass w = 0 := fun w h9 ↦ by
      fin_cases w <;> (simp only at h9; first | omega | decide)
    have hcz : ∀ z : Fin 14, 4 ≤ z.val → negCurvClass z = 0 ∨ negCurvClass z = 1 := fun z h4 ↦ by
      fin_cases z <;> (simp only at h4; first | omega | decide)
    rintro (rfl | rfl | (rfl | rfl) | ⟨v, hv4, hv8, hB⟩ | ⟨w, hw9, hB⟩ | ⟨z, hz4, rfl⟩ |
      ⟨v, w, hv4, hv8, hw9, hB⟩)
    · decide
    · decide
    · decide
    · decide
    · rcases hB with rfl | rfl <;> exact negCurv_card_three_and_inj (by decide)
        (by rw [hcv v hv4 hv8]; decide) (by rw [hcv v hv4 hv8]; decide)
    · rcases hB with rfl | rfl <;> exact negCurv_card_three_and_inj (by decide)
        (by rw [hcw w hw9]; decide) (by rw [hcw w hw9]; decide)
    · rcases hcz z hz4 with hz | hz <;>
        exact negCurv_card_three_and_inj (by decide) (by rw [hz]; decide) (by rw [hz]; decide)
    · rcases hB with rfl | rfl <;> exact negCurv_card_three_and_inj (by rw [hcv v hv4 hv8]; decide)
        (by rw [hcw w hw9]; decide) (by rw [hcv v hv4 hv8, hcw w hw9]; decide)

/-- `negCurvBaseT = {1, 2, 3}` is a basis of `negCurvRankThreeMatroid`. -/
theorem negCurvBaseT_isBase : negCurvRankThreeMatroid.IsBase (negCurvBaseT : Set (Fin 14)) :=
  negCurvRankThreeMatroid_isBase_iff_finset.mpr (by decide)

/-- Canonical `BasisSet` element `S = {0, 2, 3}` of `negCurvRankThreeMatroid`. -/
noncomputable def negCurvBasisS : negCurvRankThreeMatroid.BasisSet :=
  Matroid.BasisSet.mk (negCurvBaseS : Set (Fin 14)) negCurvBaseS_isBase
/-- Definitional formula for `negCurvBasisS`. -/
theorem negCurvBasisS_def :
    negCurvBasisS = Matroid.BasisSet.mk (negCurvBaseS : Set (Fin 14)) negCurvBaseS_isBase := by rfl
/-- Underlying set of `negCurvBasisS`. -/
@[simp] theorem val_negCurvBasisS : negCurvBasisS.val = (negCurvBaseS : Set (Fin 14)) := by
  rw [negCurvBasisS_def, Matroid.BasisSet.val_mk]
/-- `toFinset` view of `negCurvBasisS` recovers `negCurvBaseS`. -/
@[simp] theorem toFinset_negCurvBasisS : negCurvBasisS.toFinset = negCurvBaseS := by ext x; simp

/-- Canonical `BasisSet` element `T = {1, 2, 3}` of `negCurvRankThreeMatroid`. -/
noncomputable def negCurvBasisT : negCurvRankThreeMatroid.BasisSet :=
  Matroid.BasisSet.mk (negCurvBaseT : Set (Fin 14)) negCurvBaseT_isBase
/-- Definitional formula for `negCurvBasisT`. -/
theorem negCurvBasisT_def :
    negCurvBasisT = Matroid.BasisSet.mk (negCurvBaseT : Set (Fin 14)) negCurvBaseT_isBase := by rfl
/-- Underlying set of `negCurvBasisT`. -/
@[simp] theorem val_negCurvBasisT : negCurvBasisT.val = (negCurvBaseT : Set (Fin 14)) := by
  rw [negCurvBasisT_def, Matroid.BasisSet.val_mk]
/-- `toFinset` view of `negCurvBasisT` recovers `negCurvBaseT`. -/
@[simp] theorem toFinset_negCurvBasisT : negCurvBasisT.toFinset = negCurvBaseT := by ext x; simp

/-- Set difference `negCurvBasisS \ negCurvBasisT = {0}`. -/
theorem negCurvBasis_sdiff_left : negCurvBasisS.val \ negCurvBasisT.val = {0} := by
  have h : negCurvBaseS \ negCurvBaseT = {0} := by decide
  rw [val_negCurvBasisS, val_negCurvBasisT, ← Finset.coe_sdiff, h, Finset.coe_singleton]

/-- Set difference `negCurvBasisT \ negCurvBasisS = {1}`. -/
theorem negCurvBasis_sdiff_right : negCurvBasisT.val \ negCurvBasisS.val = {1} := by
  have h : negCurvBaseT \ negCurvBaseS = {1} := by decide
  rw [val_negCurvBasisT, val_negCurvBasisS, ← Finset.coe_sdiff, h, Finset.coe_singleton]

/-- `negCurvBasisS` and `negCurvBasisT` are adjacent in `basisExchangeGraph`. -/
theorem negCurvBasis_adj :
    (Matroid.BasisSet.basisExchangeGraph negCurvRankThreeMatroid).Adj
      negCurvBasisS negCurvBasisT := by
  rw [Matroid.BasisSet.basisExchangeGraph_adj_iff, negCurvBasis_sdiff_left, Set.encard_singleton]

end NegCurvRankThree

/-! ### 4. Outer-Cycle Edge Labeling and Spanning Trees on $K_6$ -/

section K6SpanningTrees

/-- Outer-cycle edge `1` of `K₆`, joining vertices `0` and `1`. -/
def k6Edge1 : Sym2 (Fin 6) := s(0, 1)
/-- Definitional formula for `k6Edge1`. -/
theorem k6Edge1_def : k6Edge1 = (s(0, 1) : Sym2 (Fin 6)) := by rfl
/-- Outer-cycle edge `2` of `K₆`, joining vertices `1` and `2`. -/
def k6Edge2 : Sym2 (Fin 6) := s(1, 2)
/-- Definitional formula for `k6Edge2`. -/
theorem k6Edge2_def : k6Edge2 = (s(1, 2) : Sym2 (Fin 6)) := by rfl
/-- Outer-cycle edge `t` of `K₆`, joining vertices `2` and `3`. -/
def k6EdgeT : Sym2 (Fin 6) := s(2, 3)
/-- Definitional formula for `k6EdgeT`. -/
theorem k6EdgeT_def : k6EdgeT = (s(2, 3) : Sym2 (Fin 6)) := by rfl
/-- Outer-cycle edge `3` of `K₆`, joining vertices `3` and `4`. -/
def k6Edge3 : Sym2 (Fin 6) := s(3, 4)
/-- Definitional formula for `k6Edge3`. -/
theorem k6Edge3_def : k6Edge3 = (s(3, 4) : Sym2 (Fin 6)) := by rfl
/-- Outer-cycle edge `4` of `K₆`, joining vertices `4` and `5`. -/
def k6Edge4 : Sym2 (Fin 6) := s(4, 5)
/-- Definitional formula for `k6Edge4`. -/
theorem k6Edge4_def : k6Edge4 = (s(4, 5) : Sym2 (Fin 6)) := by rfl
/-- Outer-cycle edge `s` of `K₆`, joining vertices `5` and `0`. -/
def k6EdgeS : Sym2 (Fin 6) := s(5, 0)
/-- Definitional formula for `k6EdgeS`. -/
theorem k6EdgeS_def : k6EdgeS = (s(5, 0) : Sym2 (Fin 6)) := by rfl

/-- The outer-cycle spanning tree `S = {s, 1, 2, 3, 4}` of `K₆` omitting `t = s(2, 3)`. -/
def k6TreeS : Finset (Sym2 (Fin 6)) := {k6EdgeS, k6Edge1, k6Edge2, k6Edge3, k6Edge4}
/-- Definitional formula for `k6TreeS`. -/
theorem k6TreeS_def :
    k6TreeS = ({k6EdgeS, k6Edge1, k6Edge2, k6Edge3, k6Edge4} : Finset (Sym2 (Fin 6))) := by rfl
/-- Membership characterization for `k6TreeS`. -/
@[simp] theorem mem_k6TreeS_iff {e : Sym2 (Fin 6)} :
    e ∈ k6TreeS ↔ e = k6EdgeS ∨ e = k6Edge1 ∨ e = k6Edge2 ∨ e = k6Edge3 ∨ e = k6Edge4 := by
  simp [k6TreeS_def]

/-- The outer-cycle spanning tree `T = {t, 1, 2, 3, 4}` of `K₆` omitting `s = s(5, 0)`. -/
def k6TreeT : Finset (Sym2 (Fin 6)) := {k6EdgeT, k6Edge1, k6Edge2, k6Edge3, k6Edge4}
/-- Definitional formula for `k6TreeT`. -/
theorem k6TreeT_def :
    k6TreeT = ({k6EdgeT, k6Edge1, k6Edge2, k6Edge3, k6Edge4} : Finset (Sym2 (Fin 6))) := by rfl
/-- Membership characterization for `k6TreeT`. -/
@[simp] theorem mem_k6TreeT_iff {e : Sym2 (Fin 6)} :
    e ∈ k6TreeT ↔ e = k6EdgeT ∨ e = k6Edge1 ∨ e = k6Edge2 ∨ e = k6Edge3 ∨ e = k6Edge4 := by
  simp [k6TreeT_def]

private lemma isSpanningTree_top_fin_six_of_connected {T : Finset (Sym2 (Fin 6))}
    (hcard : T.card = 5) (hloopless : ∀ e ∈ T, ¬ e.IsDiag)
    (hconn : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).Connected) :
    (⊤ : SimpleGraph (Fin 6)).IsSpanningTree (T : Set (Sym2 (Fin 6))) := by
  have hsub : (T : Set (Sym2 (Fin 6))) ⊆ (⊤ : SimpleGraph (Fin 6)).edgeSet := fun e he ↦ by
    induction e using Sym2.inductionOn with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact mt Sym2.mk_isDiag_iff.mp (hloopless s(u, v) (Finset.mem_coe.mp he))
  have hdj : Disjoint (T : Set (Sym2 (Fin 6))) Sym2.diagSet :=
    Set.disjoint_left.mpr fun e he hdiag ↦ hloopless e (Finset.mem_coe.mp he) hdiag
  refine SimpleGraph.isSpanningTree_iff.mpr ⟨hsub,
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma reachable_fromEdgeSet_of_mem {T : Finset (Sym2 (Fin 6))} {u v : Fin 6}
    (hmem : s(u, v) ∈ T) (hne : u ≠ v) :
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).Reachable u v := by
  refine SimpleGraph.Adj.reachable ?_
  rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Finset.mem_coe.mpr hmem, hne⟩

/-- `k6TreeS` is a spanning tree of `⊤ : SimpleGraph (Fin 6)`. -/
theorem k6TreeS_isSpanningTree :
    (⊤ : SimpleGraph (Fin 6)).IsSpanningTree (k6TreeS : Set (Sym2 (Fin 6))) := by
  refine isSpanningTree_top_fin_six_of_connected (by decide) (by decide) ⟨fun u v ↦ ?_⟩
  have h01 := reachable_fromEdgeSet_of_mem (T := k6TreeS) (u := 0) (v := 1) (by decide) (by decide)
  have h02 := h01.trans (reachable_fromEdgeSet_of_mem (u := 1) (v := 2) (by decide) (by decide))
  have h05 := reachable_fromEdgeSet_of_mem (T := k6TreeS) (u := 0) (v := 5) (by decide) (by decide)
  have h04 := h05.trans (reachable_fromEdgeSet_of_mem (u := 5) (v := 4) (by decide) (by decide))
  have h03 := h04.trans (reachable_fromEdgeSet_of_mem (u := 4) (v := 3) (by decide) (by decide))
  have h0 : ∀ w : Fin 6, (SimpleGraph.fromEdgeSet (k6TreeS : Set (Sym2 (Fin 6)))).Reachable 0 w :=
    fun w ↦ by fin_cases w; exacts [.refl 0, h01, h02, h03, h04, h05]
  exact (h0 u).symm.trans (h0 v)

/-- `k6TreeT` is a spanning tree of `⊤ : SimpleGraph (Fin 6)`. -/
theorem k6TreeT_isSpanningTree :
    (⊤ : SimpleGraph (Fin 6)).IsSpanningTree (k6TreeT : Set (Sym2 (Fin 6))) := by
  refine isSpanningTree_top_fin_six_of_connected (by decide) (by decide) ⟨fun u v ↦ ?_⟩
  have h01 := reachable_fromEdgeSet_of_mem (T := k6TreeT) (u := 0) (v := 1) (by decide) (by decide)
  have h02 := h01.trans (reachable_fromEdgeSet_of_mem (u := 1) (v := 2) (by decide) (by decide))
  have h03 := h02.trans (reachable_fromEdgeSet_of_mem (u := 2) (v := 3) (by decide) (by decide))
  have h04 := h03.trans (reachable_fromEdgeSet_of_mem (u := 3) (v := 4) (by decide) (by decide))
  have h05 := h04.trans (reachable_fromEdgeSet_of_mem (u := 4) (v := 5) (by decide) (by decide))
  have h0 : ∀ w : Fin 6, (SimpleGraph.fromEdgeSet (k6TreeT : Set (Sym2 (Fin 6)))).Reachable 0 w :=
    fun w ↦ by fin_cases w; exacts [.refl 0, h01, h02, h03, h04, h05]
  exact (h0 u).symm.trans (h0 v)

/-- `k6TreeS` is a basis of `(⊤ : SimpleGraph (Fin 6)).graphicMatroid`. -/
theorem k6TreeS_isBase :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.IsBase (k6TreeS : Set (Sym2 (Fin 6))) :=
  SimpleGraph.connected_top.graphicMatroid_isBase_iff_isSpanningTree.mpr k6TreeS_isSpanningTree

/-- `k6TreeT` is a basis of `(⊤ : SimpleGraph (Fin 6)).graphicMatroid`. -/
theorem k6TreeT_isBase :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.IsBase (k6TreeT : Set (Sym2 (Fin 6))) :=
  SimpleGraph.connected_top.graphicMatroid_isBase_iff_isSpanningTree.mpr k6TreeT_isSpanningTree

/-- The rank of `(⊤ : SimpleGraph (Fin 6)).graphicMatroid` is `5`. -/
theorem k6GraphicMatroid_rank :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.rank = 5 := by
  rw [← k6TreeS_isBase.ncard_eq_rank, Set.ncard_coe_finset, k6TreeS_def, k6EdgeS_def, k6Edge1_def,
    k6Edge2_def, k6Edge3_def, k6Edge4_def]; decide

/-- `(⊤ : SimpleGraph (Fin 6)).graphicMatroid` has positive rank (`0 < rank`). -/
theorem k6GraphicMatroid_rank_pos : 0 < (⊤ : SimpleGraph (Fin 6)).graphicMatroid.rank := by
  rw [k6GraphicMatroid_rank]; omega

/-- Canonical `BasisSet` element `S = {s, 1, 2, 3, 4}` of the `K₆` graphic matroid. -/
noncomputable def k6BasisS : (⊤ : SimpleGraph (Fin 6)).graphicMatroid.BasisSet :=
  Matroid.BasisSet.mk (k6TreeS : Set (Sym2 (Fin 6))) k6TreeS_isBase
/-- Definitional formula for `k6BasisS`. -/
theorem k6BasisS_def :
    k6BasisS = Matroid.BasisSet.mk (k6TreeS : Set (Sym2 (Fin 6))) k6TreeS_isBase := by rfl
/-- Underlying set of `k6BasisS`. -/
@[simp] theorem val_k6BasisS : k6BasisS.val = (k6TreeS : Set (Sym2 (Fin 6))) := by
  rw [k6BasisS_def, Matroid.BasisSet.val_mk]
/-- `toFinset` view of `k6BasisS` recovers `k6TreeS`. -/
@[simp] theorem toFinset_k6BasisS : k6BasisS.toFinset = k6TreeS := by ext e; simp

/-- Canonical `BasisSet` element `T = {t, 1, 2, 3, 4}` of the `K₆` graphic matroid. -/
noncomputable def k6BasisT : (⊤ : SimpleGraph (Fin 6)).graphicMatroid.BasisSet :=
  Matroid.BasisSet.mk (k6TreeT : Set (Sym2 (Fin 6))) k6TreeT_isBase
/-- Definitional formula for `k6BasisT`. -/
theorem k6BasisT_def :
    k6BasisT = Matroid.BasisSet.mk (k6TreeT : Set (Sym2 (Fin 6))) k6TreeT_isBase := by rfl
/-- Underlying set of `k6BasisT`. -/
@[simp] theorem val_k6BasisT : k6BasisT.val = (k6TreeT : Set (Sym2 (Fin 6))) := by
  rw [k6BasisT_def, Matroid.BasisSet.val_mk]
/-- `toFinset` view of `k6BasisT` recovers `k6TreeT`. -/
@[simp] theorem toFinset_k6BasisT : k6BasisT.toFinset = k6TreeT := by ext e; simp

/-- Set difference `k6BasisS \ k6BasisT = {k6EdgeS}`. -/
theorem k6Basis_sdiff_left : k6BasisS.val \ k6BasisT.val = {k6EdgeS} := by
  have h : k6TreeS \ k6TreeT = {k6EdgeS} := by decide
  rw [val_k6BasisS, val_k6BasisT, ← Finset.coe_sdiff, h, Finset.coe_singleton]

/-- Set difference `k6BasisT \ k6BasisS = {k6EdgeT}`. -/
theorem k6Basis_sdiff_right : k6BasisT.val \ k6BasisS.val = {k6EdgeT} := by
  have h : k6TreeT \ k6TreeS = {k6EdgeT} := by decide
  rw [val_k6BasisT, val_k6BasisS, ← Finset.coe_sdiff, h, Finset.coe_singleton]

/-- `k6BasisS` and `k6BasisT` are adjacent in `basisExchangeGraph`. -/
theorem k6Basis_adj :
    (Matroid.BasisSet.basisExchangeGraph (⊤ : SimpleGraph (Fin 6)).graphicMatroid).Adj
      k6BasisS k6BasisT := by
  rw [Matroid.BasisSet.basisExchangeGraph_adj_iff, k6Basis_sdiff_left, Set.encard_singleton]

end K6SpanningTrees

end Papers.arxiv_2509_18510

end
