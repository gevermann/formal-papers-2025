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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Nagamochi–Ibaraki `k`-Forest Decompositions

This module formalizes the `k`-forest decomposition preliminaries of Section 2
(`main.tex`, line 249), originally due to Nagamochi and Ibaraki
(Algorithmica 1992).

## Main results

* `IsKForestDecomposition.pairwiseDisjoint`: the `k` constituent forests are pairwise
  edge-disjoint.
* `IsKForestDecomposition.card_forestUnion_le`: the union `H = F₁ ∪ ... ∪ F_k` has at most
  `k * (n - 1)` edges.
* `IsKForestDecomposition.mem_forestUnion_of_cutWeight_le`: every edge crossing a vertex cut of
  weight at most `k` belongs to `H = F₁ ∪ ... ∪ F_k`.
* `IsKForestDecomposition.cutWeight_forestUnion_eq_of_le`: `H` preserves the exact weight of
  every vertex cut of weight at most `k`.
* `IsKForestDecomposition.min_cutWeight_eq`: `min k (cutWeight H S) = min k (cutWeight G S)` for
  every vertex set `S`.
* `IsKForestDecomposition.joins_sdiff_iff_of_card_lt`: deleting any edge set `C` with `|C| < k`
  preserves connectivity identically in `(V, E_all)` and `(V, forestUnion F)` (hence `C` is a cut
  of `G` iff `C` is a cut of `H`).
* `exists_kForestDecomposition`: every finite multigraph admits a `k`-forest decomposition.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.WeightedCut

section BasicProperties

variable {V E : Type*} [DecidableEq E]

/-- Each forest `F i` in a `k`-forest decomposition is a subset of `E_all`. -/
theorem IsKForestDecomposition.subset_all {ends : E → Sym2 V} {E_all : Finset E} {k : ℕ}
    {F : Fin k → Finset E} (hF : IsKForestDecomposition ends E_all k F) (i : Fin k) :
    F i ⊆ E_all :=
  (hF.spanning i).subset.trans sdiff_subset

/-- The union of a `k`-forest decomposition is a subset of `E_all`. -/
theorem IsKForestDecomposition.forestUnion_subset {ends : E → Sym2 V} {E_all : Finset E} {k : ℕ}
    {F : Fin k → Finset E} (hF : IsKForestDecomposition ends E_all k F) :
    forestUnion F ⊆ E_all := by
  intro e he
  obtain ⟨i, hi⟩ := mem_forestUnion_iff.mp he
  exact hF.subset_all i hi

/-- Distinct forests in a `k`-forest decomposition are pairwise edge-disjoint. -/
theorem IsKForestDecomposition.pairwiseDisjoint {ends : E → Sym2 V} {E_all : Finset E} {k : ℕ}
    {F : Fin k → Finset E} (hF : IsKForestDecomposition ends E_all k F) :
    (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint F := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro e hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hmem := (hF.spanning j).subset hj
    rw [mem_sdiff] at hmem
    exact hmem.2 (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hlt⟩, hi⟩)
  · have hmem := (hF.spanning i).subset hi
    rw [mem_sdiff] at hmem
    exact hmem.2 (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hgt⟩, hj⟩)

/-- Every `k`-forest decomposition of a multigraph on `n` vertices has at most `k * (n - 1)`
edges (Section 2, line 249). -/
theorem IsKForestDecomposition.card_forestUnion_le [Fintype V] {ends : E → Sym2 V}
    {E_all : Finset E} {k : ℕ} {F : Fin k → Finset E}
    (hF : IsKForestDecomposition ends E_all k F) :
    (forestUnion F).card ≤ k * (Fintype.card V - 1) := by
  rw [forestUnion_eq_biUnion, Finset.card_biUnion hF.pairwiseDisjoint]
  calc ∑ i : Fin k, (F i).card
      ≤ ∑ _i : Fin k, (Fintype.card V - 1) := by
        refine sum_le_sum fun i _ => ?_
        have hcard :=
          (hF.spanning i).isAcyclic.card_le (X := Finset.univ) (fun _ _ _ _ => mem_univ _)
        simpa using hcard
    _ = k * (Fintype.card V - 1) := by simp

/-- Deleting any edge set `C` with `|C| < k` preserves connectivity identically in `(V, E_all)`
and in `(V, forestUnion F)` (Section 2, line 249: every edge set `C` with `|C| < k` is a cut of
`G` iff `C` is a cut of `H`). -/
theorem IsKForestDecomposition.joins_sdiff_iff_of_card_lt {ends : E → Sym2 V}
    {E_all : Finset E} {k : ℕ} {F : Fin k → Finset E}
    (hF : IsKForestDecomposition ends E_all k F) {C : Finset E} (hC : C.card < k) (u v : V) :
    Joins ends ((E_all \ C : Finset E) : Set E) u v ↔
      Joins ends ((forestUnion F \ C : Finset E) : Set E) u v := by
  constructor
  · intro hj
    induction hj with
    | refl => exact Joins.refl _
    | @tail a b _ hstep ih =>
      refine ih.trans ?_
      obtain ⟨e, he, hab⟩ := hstep
      have heAll : e ∈ E_all := (mem_sdiff.mp (mem_coe.mp he)).1
      have heNotC : e ∉ C := (mem_sdiff.mp (mem_coe.mp he)).2
      by_cases heH : e ∈ forestUnion F
      · exact Joins.of_mem (mem_coe.mpr (mem_sdiff.mpr ⟨heH, heNotC⟩)) hab
      · have hex_i : ∃ i : Fin k, Disjoint (F i) C := by
          by_contra hall
          push Not at hall
          have hpick : ∀ i : Fin k, ∃ g, g ∈ F i ∧ g ∈ C := fun i =>
            Finset.not_disjoint_iff.mp (hall i)
          classical
          choose g hgF hgC using hpick
          have hginj : Function.Injective g := by
            intro i j hij
            by_contra hne
            have hd := hF.pairwiseDisjoint (mem_univ i) (mem_univ j) hne
            exact Finset.disjoint_left.mp hd (hgF i) (hij ▸ hgF j)
          have hle : k ≤ C.card := by
            calc k = (Finset.univ.image g).card := by
                  rw [Finset.card_image_of_injective _ hginj, Finset.card_fin]
              _ ≤ C.card := card_le_card (fun x hx => by
                  obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hgC i)
          omega
        obtain ⟨i, hdisj⟩ := hex_i
        have he_rem : e ∈ E_all \ (Finset.univ.filter (· < i)).biUnion F := by
          refine mem_sdiff.mpr ⟨heAll, fun hmem => heH ?_⟩
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp hmem
          exact mem_forestUnion_iff.mpr ⟨j, hj⟩
        have hji : Joins ends (F i : Set E) a b := (hF.spanning i).joins e he_rem a b hab
        refine hji.mono fun x hx => ?_
        have hxF : x ∈ F i := mem_coe.mp hx
        exact mem_coe.mpr (mem_sdiff.mpr
          ⟨mem_forestUnion_iff.mpr ⟨i, hxF⟩, Finset.disjoint_left.mp hdisj hxF⟩)
  · intro hj
    exact hj.mono fun x hx => by
      obtain ⟨hxH, hxC⟩ := mem_sdiff.mp (mem_coe.mp hx)
      exact mem_coe.mpr (mem_sdiff.mpr ⟨hF.forestUnion_subset hxH, hxC⟩)

end BasicProperties

section CutPreservation

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- If an edge `e ∈ E_all \ forestUnion F` crosses a cut `S`, then each of the `k` disjoint
forests `F i` contains an edge crossing `S`. -/
private theorem exists_crossing_in_each_forest {ends : E → Sym2 V} {E_all : Finset E} {k : ℕ}
    {F : Fin k → Finset E} (hF : IsKForestDecomposition ends E_all k F) {S : Finset V}
    {e : E} (he : e ∈ E_all) (hnot : e ∉ forestUnion F) {u v : V} (huv : ends e = s(u, v))
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ f : Fin k → E, Function.Injective f ∧
      (∀ i, f i ∈ F i ∧ ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends (f i) = s(a, b)) := by
  classical
  have he_rem : ∀ i : Fin k, e ∈ E_all \ (Finset.univ.filter (· < i)).biUnion F := by
    intro i
    rw [mem_sdiff]
    refine ⟨he, fun hmem => hnot ?_⟩
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hmem
    exact mem_forestUnion_iff.mpr ⟨j, hj⟩
  have hex : ∀ i : Fin k, ∃ g ∈ F i, ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends g = s(a, b) := by
    intro i
    have hjoin : Joins ends (F i : Set E) u v := (hF.spanning i).joins e (he_rem i) u v huv
    obtain ⟨g, hgF, hcutg⟩ := hjoin.exists_mem_edgeCut (P := (S : Set V)) hu hv
    obtain ⟨a, b, hab, ha, hb⟩ := Graph.mem_edgeCut_iff.mp hcutg
    have hend : ends g = s(a, b) := (toGraph_isLink (ends := ends)).mp hab
    exact ⟨g, hgF, a, ha, b, mem_sdiff.mpr ⟨mem_univ b, hb⟩, hend⟩
  choose f hfF hfcross using hex
  refine ⟨f, fun i j hij => ?_, fun i => ⟨hfF i, hfcross i⟩⟩
  by_contra hne
  have hdisj := hF.pairwiseDisjoint (mem_univ i) (mem_univ j) hne
  exact Finset.disjoint_left.mp hdisj (hfF i) (hij ▸ hfF j)

/-- If an edge `e ∈ E_all` crosses a cut `S` of total weight at most `k`, then `e` must belong
to `forestUnion F`. -/
theorem IsKForestDecomposition.mem_forestUnion_of_cutWeight_le {ends : E → Sym2 V}
    {E_all : Finset E} {k : ℕ} {F : Fin k → Finset E}
    (hF : IsKForestDecomposition ends E_all k F) {S : Finset V}
    (hcut : cutWeight (multigraphWeight ends E_all) S ≤ k)
    {e : E} (he : e ∈ E_all) {u v : V} (huv : ends e = s(u, v))
    (hu : u ∈ S) (hv : v ∉ S) :
    e ∈ forestUnion F := by
  classical
  by_contra hnot
  obtain ⟨f, hfinj, hfprop⟩ := exists_crossing_in_each_forest hF he hnot huv hu hv
  have hcard_eq :
      cutWeight (multigraphWeight ends E_all) S =
        (E_all.filter fun g => ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends g = s(a, b)).card :=
    cutWeight_multigraphWeight ends E_all S
  have he_not_img : e ∉ Finset.univ.image f := by
    intro hmem
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem
    exact hnot (mem_forestUnion_iff.mpr ⟨i, hi ▸ (hfprop i).1⟩)
  have hsub :
      insert e (Finset.univ.image f) ⊆
        E_all.filter fun g => ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends g = s(a, b) := by
    intro g hg
    simp only [mem_filter]
    rcases mem_insert.mp hg with rfl | hmem
    · exact ⟨he, u, hu, v, mem_sdiff.mpr ⟨mem_univ v, hv⟩, huv⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      exact ⟨hF.subset_all i (hfprop i).1, (hfprop i).2⟩
  have hle : k + 1 ≤
      (E_all.filter fun g => ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends g = s(a, b)).card := by
    calc k + 1 = (Finset.univ.image f).card + 1 := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      _ = (insert e (Finset.univ.image f)).card := (card_insert_of_notMem he_not_img).symm
      _ ≤ _ := card_le_card hsub
  omega

/-- A `k`-forest decomposition preserves the exact weight of every vertex cut of weight `≤ k`. -/
theorem IsKForestDecomposition.cutWeight_forestUnion_eq_of_le {ends : E → Sym2 V}
    {E_all : Finset E} {k : ℕ} {F : Fin k → Finset E}
    (hF : IsKForestDecomposition ends E_all k F) {S : Finset V}
    (hcut : cutWeight (multigraphWeight ends E_all) S ≤ k) :
    cutWeight (multigraphWeight ends (forestUnion F)) S =
      cutWeight (multigraphWeight ends E_all) S := by
  rw [cutWeight_multigraphWeight, cutWeight_multigraphWeight]
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨heH, hcross⟩
    exact ⟨hF.forestUnion_subset heH, hcross⟩
  · rintro ⟨heAll, u, hu, v, hv, huv⟩
    exact ⟨hF.mem_forestUnion_of_cutWeight_le hcut heAll huv hu (mem_sdiff.mp hv).2,
      u, hu, v, hv, huv⟩

/-- Every `k`-forest decomposition preserves `min k (cutWeight · S)` for all vertex sets `S`. -/
theorem IsKForestDecomposition.min_cutWeight_eq {ends : E → Sym2 V}
    {E_all : Finset E} {k : ℕ} {F : Fin k → Finset E}
    (hF : IsKForestDecomposition ends E_all k F) (S : Finset V) :
    min k (cutWeight (multigraphWeight ends (forestUnion F)) S) =
      min k (cutWeight (multigraphWeight ends E_all) S) := by
  classical
  by_cases hle : cutWeight (multigraphWeight ends E_all) S ≤ k
  · rw [hF.cutWeight_forestUnion_eq_of_le hle]
  · push Not at hle
    have hge : k ≤ cutWeight (multigraphWeight ends (forestUnion F)) S := by
      rw [cutWeight_multigraphWeight]
      by_cases hsub :
          (E_all.filter fun g => ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends g = s(a, b)) ⊆
            forestUnion F
      · have hle' :
            (E_all.filter fun g => ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends g = s(a, b)).card ≤
              ((forestUnion F).filter fun g =>
                ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends g = s(a, b)).card := by
          refine card_le_card fun g hg => ?_
          simp only [mem_filter] at hg ⊢
          exact ⟨hsub (by simp only [mem_filter]; exact hg), hg.2⟩
        have hcard : cutWeight (multigraphWeight ends E_all) S =
            (E_all.filter fun g => ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends g = s(a, b)).card :=
          cutWeight_multigraphWeight ends E_all S
        omega
      · obtain ⟨e, heAll, heNot⟩ := Finset.not_subset.mp hsub
        simp only [mem_filter] at heAll
        obtain ⟨heE, u, hu, v, hv, huv⟩ := heAll
        obtain ⟨f, hfinj, hfprop⟩ :=
          exists_crossing_in_each_forest hF heE heNot huv hu (mem_sdiff.mp hv).2
        have himg :
            Finset.univ.image f ⊆
              (forestUnion F).filter fun g =>
                ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, ends g = s(a, b) := by
          intro g hg
          obtain ⟨i, _, rfl⟩ := mem_image.mp hg
          simp only [mem_filter]
          exact ⟨mem_forestUnion_iff.mpr ⟨i, (hfprop i).1⟩, (hfprop i).2⟩
        calc k = (Finset.univ.image f).card := by
              rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
          _ ≤ _ := card_le_card himg
    rw [min_eq_left hge, min_eq_left hle.le]

end CutPreservation

section Existence

variable {V E : Type*} [DecidableEq E]

/-- Helper constructing the `k` disjoint spanning forests of `E_all` greedily via
`Cslib.Multigraph.msf` with an injective edge ordering `w : E → ℕ`. -/
private noncomputable def buildKForests (ends : E → Sym2 V) (E_all : Finset E)
    (w : E → ℕ) : (k : ℕ) → Fin k → Finset E
  | 0, i => Fin.elim0 i
  | k + 1, i =>
    let prev := buildKForests ends E_all w k
    Fin.lastCases
      (msf ends w (E_all \ (Finset.univ.biUnion prev)))
      prev i

private theorem buildKForests_isKForestDecomposition (ends : E → Sym2 V) (E_all : Finset E)
    {w : E → ℕ} (hw : Function.Injective w) :
    ∀ k : ℕ, IsKForestDecomposition ends E_all k (buildKForests ends E_all w k)
  | 0 => isKForestDecomposition_iff.mpr fun i => Fin.elim0 i
  | k + 1 => by
    have ih := buildKForests_isKForestDecomposition ends E_all hw k
    rw [isKForestDecomposition_iff]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [buildKForests, Fin.lastCases_last]
      have hbi : (Finset.univ.filter (· < Fin.last k)).biUnion
          (Fin.lastCases (msf ends w (E_all \ Finset.univ.biUnion (buildKForests ends E_all w k)))
            (buildKForests ends E_all w k)) =
          Finset.univ.biUnion (buildKForests ends E_all w k) := by
        ext e
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hmem⟩
          have hj' : j.val < k := by simpa [Fin.lt_def] using hj
          let j₀ : Fin k := ⟨j.val, hj'⟩
          have hcast : j₀.castSucc = j := Fin.ext rfl
          rw [← hcast, Fin.lastCases_castSucc] at hmem
          exact ⟨j₀, hmem⟩
        · rintro ⟨j₀, hmem⟩
          refine ⟨j₀.castSucc, Fin.castSucc_lt_last j₀, ?_⟩
          simpa only [Fin.lastCases_castSucc] using hmem
      rw [hbi]
      exact isSpanningForest_msf w hw
    · intro j
      simp only [buildKForests, Fin.lastCases_castSucc]
      have hbi : (Finset.univ.filter (· < j.castSucc)).biUnion
          (Fin.lastCases (msf ends w (E_all \ Finset.univ.biUnion (buildKForests ends E_all w k)))
            (buildKForests ends E_all w k)) =
          (Finset.univ.filter (· < j)).biUnion (buildKForests ends E_all w k) := by
        ext e
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨l, hl, hmem⟩
          have hl' : l.val < k := lt_trans hl j.isLt
          let l₀ : Fin k := ⟨l.val, hl'⟩
          have hcast : l₀.castSucc = l := Fin.ext rfl
          rw [← hcast, Fin.lastCases_castSucc] at hmem
          exact ⟨l₀, hl, hmem⟩
        · rintro ⟨l₀, hl, hmem⟩
          refine ⟨l₀.castSucc, hl, ?_⟩
          simpa only [Fin.lastCases_castSucc] using hmem
      rw [hbi]
      exact ih.spanning j

/-- Every finite multigraph admits a `k`-forest decomposition (Section 2, line 249). -/
theorem exists_kForestDecomposition [Finite E] (ends : E → Sym2 V) (E_all : Finset E) (k : ℕ) :
    ∃ F : Fin k → Finset E, IsKForestDecomposition ends E_all k F := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let eFin : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let w : E → ℕ := fun e => (eFin e).val
  have hw : Function.Injective w := fun a b hab =>
    eFin.injective (Fin.ext hab)
  exact ⟨buildKForests ends E_all w k,
    buildKForests_isKForestDecomposition ends E_all hw k⟩

end Existence

end Papers.arxiv_2509_05157
