module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Flores, Elisenda Molina, Juan
   Tejada, "Measuring leadership and productivity in an organisational structure",
   arXiv:2508.00181, https://arxiv.org/abs/2508.00181v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00181.Defs

/-!
# Organisational Productivity, Superadditive Bounds, and Quasi-Strong Connectivity

This module develops the theory of organisational productivity for finite acyclic reporting
structures and superadditive cooperative TU games:

1. **Sum identity for the Average Forest measure**:
   `sum_averageForest_eq_productivity` and `OrgSituation.sum_averageForest_eq_productivity`,
   showing that the total AF payoff assigned across all agents equals organisational productivity.
2. **Superadditive upper bounds and equality characterization**:
   `sum_sourceFinset_le_univ_of_isOutForest`, `OrgSituation.sum_sourceFinset_game_le_univ`,
   `OrgSituation.sum_wcc_game_le_univ`, `productivity_le_univ`, `OrgSituation.productivity_le_univ`,
   `productivity_eq_univ_iff_forall_forest`, and
   `OrgSituation.productivity_eq_univ_iff_forall_forest`.
3. **Arborescence characterizations of quasi-strong connectivity**:
   `isQuasiStronglyConnected_iff_forall_mem_maximalSpanningOutForestFinset_isRootedTree` and
   `isQuasiStronglyConnected_iff_exists_mem_maximalSpanningOutForestFinset_isRootedTree`.
4. **Maximum productivity characterizations and additive remark**:
   `productivity_eq_univ_of_isQuasiStronglyConnected`,
   `OrgSituation.productivity_eq_univ_of_isQuasiStronglyConnected`,
   `productivity_eq_univ_of_isAdditive`, `OrgSituation.productivity_eq_univ_of_isAdditive`,
   `isQuasiStronglyConnected_of_productivity_eq_univ_of_isStrictlySuperadditive`,
   `OrgSituation` strict-superadditivity necessity and equivalence theorems.
5. **Worked examples**:
   4-vertex comparison (`exampleGammaOne`, `exampleGammaTwo`) and 6-vertex non-arborescence
   maximum-productivity structure (`exampleMaxProd`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2508_00181`:

- `sum_averageForest_eq_productivity`, `OrgSituation.sum_averageForest_eq_productivity`
- `sum_sourceFinset_le_univ_of_isOutForest`, `OrgSituation.sum_sourceFinset_game_le_univ`,
  `OrgSituation.sum_wcc_game_le_univ`, `productivity_le_univ`, `OrgSituation.productivity_le_univ`,
  `productivity_eq_univ_iff_forall_forest`, `OrgSituation.productivity_eq_univ_iff_forall_forest`
- `isQuasiStronglyConnected_iff_forall_mem_maximalSpanningOutForestFinset_isRootedTree`
- `isQuasiStronglyConnected_iff_exists_mem_maximalSpanningOutForestFinset_isRootedTree`
- `sum_sourceFinset_eq_univ_of_isRootedTree`,
  `productivity_eq_univ_of_isQuasiStronglyConnected`,
  `OrgSituation.productivity_eq_univ_of_isQuasiStronglyConnected`,
  `productivity_eq_univ_of_isAdditive`, `OrgSituation.productivity_eq_univ_of_isAdditive`,
  `isQuasiStronglyConnected_of_productivity_eq_univ_of_isStrictlySuperadditive`
- `OrgSituation.isQuasiStronglyConnected_of_productivity_eq_univ_of_isStrictlySuperadditive`
- `OrgSituation.productivity_eq_univ_iff_isQuasiStronglyConnected_of_isStrictlySuperadditive`
- `exampleGammaOne`, `exampleGammaTwo`, `exampleMaxProd`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`, Section 4):

- `\label{sumAVF-productivity}` (L534–538): `sum_averageForest_eq_productivity`,
  `OrgSituation.sum_averageForest_eq_productivity`.
- L523, L577: `sum_sourceFinset_le_univ_of_isOutForest`,
  `OrgSituation.sum_sourceFinset_game_le_univ`, `OrgSituation.sum_wcc_game_le_univ`,
  `productivity_le_univ`, `OrgSituation.productivity_le_univ`,
  `productivity_eq_univ_iff_forall_forest`, `OrgSituation.productivity_eq_univ_iff_forall_forest`.
- `\label{productivity-example1}` (L543–580): `exampleGammaOne`, `exampleGammaTwo`,
  `productivity_exampleGammaOne_eq`, `productivity_exampleGammaOne_le_univ`,
  `productivity_exampleGammaTwo_eq_univ`, `productivity_exampleGammaOne_lt_exampleGammaTwo`.
- `\label{rootarbo}` (L585–593):
  `isQuasiStronglyConnected_iff_forall_mem_maximalSpanningOutForestFinset_isRootedTree`,
  `isQuasiStronglyConnected_iff_exists_mem_maximalSpanningOutForestFinset_isRootedTree`.
- `\label{th:2}` and Remark (L597–615): `productivity_eq_univ_of_isQuasiStronglyConnected`,
  `OrgSituation.productivity_eq_univ_of_isQuasiStronglyConnected`,
  `productivity_eq_univ_of_isAdditive`, `OrgSituation.productivity_eq_univ_of_isAdditive`,
  `isQuasiStronglyConnected_of_productivity_eq_univ_of_isStrictlySuperadditive`,
  `OrgSituation.isQuasiStronglyConnected_of_productivity_eq_univ_of_isStrictlySuperadditive`,
  `OrgSituation.productivity_eq_univ_iff_isQuasiStronglyConnected_of_isStrictlySuperadditive`.
- `\label{productivity-example-max}` (L619–650): `exampleMaxProd`,
  `productivity_exampleMaxProd_eq_univ`, `not_isRootedTree_exampleMaxProd`.

## Formalization Notes

1. **Necessity of quasi-strong connectivity (`\label{th:2}`, L598)**: the converse states that
   quasi-strong connectivity is necessary for maximum productivity
   `productivity D v = v Finset.univ` whenever `v` is "non-additive, up to component additivity".
   This fails under mere non-additivity even on weakly connected acyclic digraphs paired with
   non-additive convex games (a counterexample is formalized in `Errata.lean`), and additionally
   requires `N` to be nonempty since on an empty vertex type `productivity D v = 0 = v Finset.univ`
   while quasi-strong connectivity fails for lack of a root. Here necessity is cleanly
   established under `TuGame.IsStrictlySuperadditive` and `[Nonempty N]`.
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section SharedHelpers

private lemma avg_eq_of_forall_eq {N : Type*} [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {f : Digraph N → ℝ} {c : ℝ}
    (hf : ∀ F ∈ D.maximalSpanningOutForestFinset, f F = c) :
    (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, f F = c := by
  have hcard_pos : (0 : ℝ) < D.maximalSpanningOutForestFinset.card :=
    Nat.cast_pos.mpr hD.nonempty_maximalSpanningOutForestFinset.card_pos
  have hsum : ∑ F ∈ D.maximalSpanningOutForestFinset, f F =
      (D.maximalSpanningOutForestFinset.card : ℝ) * c := by
    calc
      ∑ F ∈ D.maximalSpanningOutForestFinset, f F
          = ∑ _F ∈ D.maximalSpanningOutForestFinset, c := Finset.sum_congr rfl hf
      _ = (D.maximalSpanningOutForestFinset.card : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

private lemma avg_le_of_forall_le {N : Type*} [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {f : Digraph N → ℝ} {c : ℝ}
    (hf : ∀ F ∈ D.maximalSpanningOutForestFinset, f F ≤ c) :
    (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, f F ≤ c := by
  have hcard_pos : (0 : ℝ) < D.maximalSpanningOutForestFinset.card :=
    Nat.cast_pos.mpr hD.nonempty_maximalSpanningOutForestFinset.card_pos
  have hsum : ∑ F ∈ D.maximalSpanningOutForestFinset, f F ≤
      (D.maximalSpanningOutForestFinset.card : ℝ) * c := by
    calc
      ∑ F ∈ D.maximalSpanningOutForestFinset, f F
          ≤ ∑ _F ∈ D.maximalSpanningOutForestFinset, c := Finset.sum_le_sum hf
      _ = (D.maximalSpanningOutForestFinset.card : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, f F
        ≤ (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
            ((D.maximalSpanningOutForestFinset.card : ℝ) * c) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
    _ = c := by rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

private lemma avg_lt_of_forall_lt {N : Type*} [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {f : Digraph N → ℝ} {c : ℝ}
    (hf : ∀ F ∈ D.maximalSpanningOutForestFinset, f F < c) :
    (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, f F < c := by
  have hne := hD.nonempty_maximalSpanningOutForestFinset
  have hcard_pos : (0 : ℝ) < D.maximalSpanningOutForestFinset.card :=
    Nat.cast_pos.mpr hne.card_pos
  have hsum : ∑ F ∈ D.maximalSpanningOutForestFinset, f F <
      (D.maximalSpanningOutForestFinset.card : ℝ) * c := by
    calc
      ∑ F ∈ D.maximalSpanningOutForestFinset, f F
          < ∑ _F ∈ D.maximalSpanningOutForestFinset, c := Finset.sum_lt_sum_of_nonempty hne hf
      _ = (D.maximalSpanningOutForestFinset.card : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, f F
        < (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
            ((D.maximalSpanningOutForestFinset.card : ℝ) * c) :=
          mul_lt_mul_of_pos_left hsum (inv_pos.mpr hcard_pos)
    _ = c := by rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

end SharedHelpers

section SumIdentity

variable {N : Type*} [Fintype N]

/-- The sum of the Average Forest leadership measures across all agents equals the organisational
productivity. -/
theorem sum_averageForest_eq_productivity (D : Digraph N) (v : TuGame N ℝ) :
    ∑ i : N, averageForest D v i = productivity D v := by
  calc
    ∑ i : N, averageForest D v i
        = ∑ i : N, (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
            ∑ F ∈ D.maximalSpanningOutForestFinset, marginalContribVec F v i := by
          simp_rw [averageForest_def]
    _ = (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
          ∑ i : N, ∑ F ∈ D.maximalSpanningOutForestFinset, marginalContribVec F v i := by
          rw [← Finset.mul_sum]
    _ = (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
          ∑ F ∈ D.maximalSpanningOutForestFinset, ∑ i : N, marginalContribVec F v i := by
          rw [Finset.sum_comm]
    _ = (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
          ∑ F ∈ D.maximalSpanningOutForestFinset,
            ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) := by
          congr 1
          refine Finset.sum_congr rfl fun F hF ↦ ?_
          exact sum_marginalContribVec_eq_sum_sourceFinset
            (mem_maximalSpanningOutForestFinset.mp hF).isOutForest v
    _ = productivity D v := (productivity_eq_avg_sum_sourceFinset D v).symm

/-- For any organisational situation `S`, the sum of `S.averageForest i` over all agents `i : N`
equals `S.productivity`. -/
theorem OrgSituation.sum_averageForest_eq_productivity (S : OrgSituation N) :
    ∑ i : N, S.averageForest i = S.productivity := by
  simp_rw [OrgSituation.averageForest_def]
  rw [OrgSituation.productivity_def]
  exact Papers.arxiv_2508_00181.sum_averageForest_eq_productivity S.digraph S.game

end SumIdentity

section SuperadditiveBounds

variable {N : Type*} [Fintype N]

/-- In a finite out-forest `F` paired with a superadditive TU game `v`, the sum of `v` over the
maximal subtree coalitions `F.closedSuccessorsFinset r` (`r ∈ F.sourceFinset`) is at most
`v Finset.univ`. -/
theorem sum_sourceFinset_le_univ_of_isOutForest [DecidableEq N] {F : Digraph N}
    (hF : F.IsOutForest) {v : TuGame N ℝ} (hv : v.IsSuperadditive) :
    ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) ≤ v Finset.univ := by
  have hle := hv.sum_image_le_eval_biUnion hF.pairwiseDisjoint_closedSuccessorsFinset_sourceFinset
  rwa [hF.biUnion_closedSuccessorsFinset_sourceFinset] at hle

/-- In any maximal spanning out-forest `F` of an organisational situation `S`, summing `S.game`
over the source-rooted component coalitions `F.closedSuccessorsFinset r` is at most
`S.game Finset.univ`. -/
theorem OrgSituation.sum_sourceFinset_game_le_univ (S : OrgSituation N) {F : Digraph N}
    (hF : F ∈ S.digraph.maximalSpanningOutForestFinset) :
    ∑ r ∈ F.sourceFinset, S.game (F.closedSuccessorsFinset r) ≤ S.game Finset.univ := by
  classical
  exact sum_sourceFinset_le_univ_of_isOutForest
    (mem_maximalSpanningOutForestFinset.mp hF).isOutForest S.isSuperadditive

/-- In any maximal spanning out-forest `F` of an organisational situation `S`, summing `S.game`
over all weakly connected components `W : F.WCC` is at most `S.game Finset.univ`. -/
theorem OrgSituation.sum_wcc_game_le_univ (S : OrgSituation N) {F : Digraph N}
    (hF : F ∈ S.digraph.maximalSpanningOutForestFinset) [Fintype F.WCC] :
    ∑ W : F.WCC, S.game W.finset ≤ S.game Finset.univ := by
  have hout := (mem_maximalSpanningOutForestFinset.mp hF).isOutForest
  rw [hout.sum_wcc_finset_eq_sum_sourceFinset S.game]
  exact S.sum_sourceFinset_game_le_univ hF

/-- For any acyclic digraph `D` and superadditive TU game `v`, `productivity D v ≤ v Finset.univ`.
-/
theorem productivity_le_univ [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {v : TuGame N ℝ}
    (hv : v.IsSuperadditive) : productivity D v ≤ v Finset.univ := by
  rw [productivity_eq_avg_sum_sourceFinset D v]
  exact avg_le_of_forall_le hD fun F hF ↦
    sum_sourceFinset_le_univ_of_isOutForest
      (mem_maximalSpanningOutForestFinset.mp hF).isOutForest hv

/-- For any organisational situation `S`, `S.productivity ≤ S.game Finset.univ`. -/
theorem OrgSituation.productivity_le_univ (S : OrgSituation N) :
    S.productivity ≤ S.game Finset.univ := by
  classical
  rw [OrgSituation.productivity_def]
  exact Papers.arxiv_2508_00181.productivity_le_univ S.acyclic S.isSuperadditive

/-- For an acyclic digraph `D` and superadditive TU game `v`, productivity reaches `v Finset.univ`
if and only if every maximal spanning out-forest achieves `v Finset.univ` across its source-rooted
components. -/
theorem productivity_eq_univ_iff_forall_forest [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic)
    {v : TuGame N ℝ} (hv : v.IsSuperadditive) :
    productivity D v = v Finset.univ ↔
      ∀ F ∈ D.maximalSpanningOutForestFinset,
        ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) = v Finset.univ := by
  rw [productivity_eq_avg_sum_sourceFinset D v]
  have hcard_pos : (0 : ℝ) < D.maximalSpanningOutForestFinset.card :=
    Nat.cast_pos.mpr hD.nonempty_maximalSpanningOutForestFinset.card_pos
  have hmul :
      ((D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
          ∑ F ∈ D.maximalSpanningOutForestFinset,
            ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) = v Finset.univ) ↔
        ∑ F ∈ D.maximalSpanningOutForestFinset,
            ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) =
          ∑ _F ∈ D.maximalSpanningOutForestFinset, v Finset.univ := by
    rw [Finset.sum_const, nsmul_eq_mul, inv_mul_eq_iff_eq_mul₀ hcard_pos.ne']
  rw [hmul]
  exact Finset.sum_eq_sum_iff_of_le fun F hF ↦
    sum_sourceFinset_le_univ_of_isOutForest
      (mem_maximalSpanningOutForestFinset.mp hF).isOutForest hv

/-- An organisational situation `S` attains maximum productivity `S.game Finset.univ` if and only
if every maximal spanning out-forest `F` attains `S.game Finset.univ` across its source-rooted
components. -/
theorem OrgSituation.productivity_eq_univ_iff_forall_forest (S : OrgSituation N) :
    S.productivity = S.game Finset.univ ↔
      ∀ F ∈ S.digraph.maximalSpanningOutForestFinset,
        ∑ r ∈ F.sourceFinset, S.game (F.closedSuccessorsFinset r) = S.game Finset.univ := by
  classical
  rw [OrgSituation.productivity_def]
  exact Papers.arxiv_2508_00181.productivity_eq_univ_iff_forall_forest
    S.acyclic S.isSuperadditive

end SuperadditiveBounds

section QuasiStrongConnectivityAndEfficiency

/-- A finite acyclic digraph `D` is quasi-strongly connected if and only if every maximal spanning
out-forest in `D.maximalSpanningOutForestFinset` is a rooted tree (arborescence). -/
theorem isQuasiStronglyConnected_iff_forall_mem_maximalSpanningOutForestFinset_isRootedTree
    {N : Type*} [Finite N] {D : Digraph N} (hD : D.IsAcyclic) :
    D.IsQuasiStronglyConnected ↔ ∀ F ∈ D.maximalSpanningOutForestFinset, F.IsRootedTree := by
  rw [hD.isQuasiStronglyConnected_iff_forall_isMaximalSpanningOutForest_isRootedTree]
  simp_rw [mem_maximalSpanningOutForestFinset]

/-- A finite acyclic digraph `D` is quasi-strongly connected if and only if at least one maximal
spanning out-forest in `D.maximalSpanningOutForestFinset` is a rooted tree (arborescence). -/
theorem isQuasiStronglyConnected_iff_exists_mem_maximalSpanningOutForestFinset_isRootedTree
    {N : Type*} [Finite N] {D : Digraph N} (hD : D.IsAcyclic) :
    D.IsQuasiStronglyConnected ↔ ∃ F ∈ D.maximalSpanningOutForestFinset, F.IsRootedTree := by
  rw [hD.isQuasiStronglyConnected_iff_exists_isMaximalSpanningOutForest_isRootedTree]
  simp_rw [mem_maximalSpanningOutForestFinset]

variable {N : Type*} [Fintype N]

/-- In any finite rooted tree `F`, summing a TU game `v` over `F.sourceFinset` evaluates to
`v Finset.univ`. -/
theorem sum_sourceFinset_eq_univ_of_isRootedTree {F : Digraph N} (hF : F.IsRootedTree)
    (v : TuGame N ℝ) :
    ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) = v Finset.univ := by
  obtain ⟨hout, hqsc⟩ := isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected.mp hF
  obtain ⟨r, hr⟩ := isQuasiStronglyConnected_iff.mp hqsc
  obtain ⟨hr_src, huniq⟩ := hout.isAcyclic.isSource_root_of_forall_reflTransGen hr
  have hsrc : F.sourceFinset = {r} := by
    ext s
    simp only [mem_sourceFinset, Finset.mem_singleton]
    exact ⟨huniq s, fun hs ↦ hs ▸ hr_src⟩
  have hclosed : F.closedSuccessorsFinset r = Finset.univ := by
    ext x
    simp only [mem_closedSuccessorsFinset, Finset.mem_univ, iff_true]
    exact hr x
  rw [hsrc, Finset.sum_singleton, hclosed]

/-- If a finite acyclic digraph `D` is quasi-strongly connected, then `productivity D v =
v Finset.univ` for every TU game `v`. -/
theorem productivity_eq_univ_of_isQuasiStronglyConnected {D : Digraph N} (hD : D.IsAcyclic)
    (hqsc : D.IsQuasiStronglyConnected) (v : TuGame N ℝ) :
    productivity D v = v Finset.univ := by
  rw [productivity_eq_avg_sum_sourceFinset D v]
  refine avg_eq_of_forall_eq hD fun F hF ↦ ?_
  have htree : F.IsRootedTree :=
    (isQuasiStronglyConnected_iff_forall_mem_maximalSpanningOutForestFinset_isRootedTree hD).mp
      hqsc F hF
  exact sum_sourceFinset_eq_univ_of_isRootedTree htree v

/-- If the underlying reporting digraph of an organisational situation `S` is quasi-strongly
connected, then `S.productivity = S.game Finset.univ`. -/
theorem OrgSituation.productivity_eq_univ_of_isQuasiStronglyConnected (S : OrgSituation N)
    (hqsc : S.digraph.IsQuasiStronglyConnected) :
    S.productivity = S.game Finset.univ := by
  rw [OrgSituation.productivity_def]
  exact Papers.arxiv_2508_00181.productivity_eq_univ_of_isQuasiStronglyConnected
    S.acyclic hqsc S.game

/-- For any finite acyclic digraph `D` and additive TU game `v`, `productivity D v = v Finset.univ`
regardless of whether `D` is quasi-strongly connected. -/
theorem productivity_eq_univ_of_isAdditive [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic)
    {v : TuGame N ℝ} (hv : v.IsAdditive) :
    productivity D v = v Finset.univ := by
  rw [productivity_eq_avg_sum_sourceFinset D v]
  refine avg_eq_of_forall_eq hD fun F hF ↦ ?_
  have hout := (mem_maximalSpanningOutForestFinset.mp hF).isOutForest
  calc
    ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r)
        = ∑ r ∈ F.sourceFinset, ∑ i ∈ F.closedSuccessorsFinset r, v {i} := by
          refine Finset.sum_congr rfl fun r _ ↦ hv.eval_eq_sum _
    _ = ∑ i ∈ F.sourceFinset.biUnion F.closedSuccessorsFinset, v {i} :=
          (Finset.sum_biUnion hout.pairwiseDisjoint_closedSuccessorsFinset_sourceFinset).symm
    _ = ∑ i ∈ Finset.univ, v {i} := by rw [hout.biUnion_closedSuccessorsFinset_sourceFinset]
    _ = v Finset.univ := (hv.eval_eq_sum Finset.univ).symm

/-- If the TU game of an organisational situation `S` is additive, then `S.productivity =
S.game Finset.univ`. -/
theorem OrgSituation.productivity_eq_univ_of_isAdditive [DecidableEq N] (S : OrgSituation N)
    (hv : S.game.IsAdditive) : S.productivity = S.game Finset.univ := by
  rw [OrgSituation.productivity_def]
  exact Papers.arxiv_2508_00181.productivity_eq_univ_of_isAdditive S.acyclic hv

private lemma qsc_of_prod_eq_univ_strict [DecidableEq N] [Nonempty N]
    {D : Digraph N} (hD : D.IsAcyclic) {v : TuGame N ℝ} (hv : v.IsStrictlySuperadditive)
    (hprod : productivity D v = v Finset.univ) : D.IsQuasiStronglyConnected := by
  by_contra hnqsc
  obtain ⟨v₀⟩ := ‹Nonempty N›
  obtain ⟨s₀, hs₀, -⟩ := hD.exists_isSource_reflTransGen v₀
  have hcard_pos : 0 < D.sourceFinset.card := Finset.card_pos.mpr ⟨s₀, mem_sourceFinset.mpr hs₀⟩
  have hcard_ne_one : D.sourceFinset.card ≠ 1 :=
    fun h1 ↦ hnqsc (hD.isQuasiStronglyConnected_iff_card_sources_eq_one.mpr h1)
  have hcard_gt_one : 1 < D.sourceFinset.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_gt_one
  have hlt_all : ∀ F ∈ D.maximalSpanningOutForestFinset,
      ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) < v Finset.univ := by
    intro F hF
    have hF_max := mem_maximalSpanningOutForestFinset.mp hF
    have hF_out := hF_max.isOutForest
    have hF_src : F.sourceFinset = D.sourceFinset := by
      ext x
      simp only [mem_sourceFinset]
      exact hF_max.isSource_iff hD x
    have haF : a ∈ F.sourceFinset := hF_src ▸ ha
    have hbF : b ∈ F.sourceFinset := hF_src ▸ hb
    have hlt := hv.sum_lt_eval_biUnion hF_out.pairwiseDisjoint_closedSuccessorsFinset_sourceFinset
      haF hbF hab ⟨a, self_mem_closedSuccessorsFinset F a⟩
      ⟨b, self_mem_closedSuccessorsFinset F b⟩
    rwa [hF_out.biUnion_closedSuccessorsFinset_sourceFinset] at hlt
  have hprod_lt : productivity D v < v Finset.univ := by
    rw [productivity_eq_avg_sum_sourceFinset D v]
    exact avg_lt_of_forall_lt hD hlt_all
  linarith

/-- On a finite nonempty agent set, if `D` is acyclic, `v` is strictly superadditive, and
`productivity D v = v Finset.univ`, then `D` is quasi-strongly connected. -/
theorem isQuasiStronglyConnected_of_productivity_eq_univ_of_isStrictlySuperadditive
    [DecidableEq N] [Nonempty N] {D : Digraph N} (hD : D.IsAcyclic) {v : TuGame N ℝ}
    (hv : v.IsStrictlySuperadditive) (hprod : productivity D v = v Finset.univ) :
    D.IsQuasiStronglyConnected :=
  qsc_of_prod_eq_univ_strict hD hv hprod

/-- On a finite nonempty agent set, if an organisational situation `S` has strictly superadditive
game `S.game` and achieves maximum productivity `S.productivity = S.game Finset.univ`, then
`S.digraph` is quasi-strongly connected. -/
theorem OrgSituation.isQuasiStronglyConnected_of_productivity_eq_univ_of_isStrictlySuperadditive
    [DecidableEq N] [Nonempty N] (S : OrgSituation N)
    (hstrict : S.game.IsStrictlySuperadditive) (hprod : S.productivity = S.game Finset.univ) :
    S.digraph.IsQuasiStronglyConnected := by
  rw [OrgSituation.productivity_def] at hprod
  exact qsc_of_prod_eq_univ_strict S.acyclic hstrict hprod

/-- Characterization of maximum productivity for an organisational situation `S` on a finite
nonempty agent set with a strictly superadditive TU game: `S.productivity = S.game Finset.univ` if
and only if `S.digraph` is quasi-strongly connected. -/
theorem OrgSituation.productivity_eq_univ_iff_isQuasiStronglyConnected_of_isStrictlySuperadditive
    [DecidableEq N] [Nonempty N] (S : OrgSituation N)
    (hstrict : S.game.IsStrictlySuperadditive) :
    S.productivity = S.game Finset.univ ↔ S.digraph.IsQuasiStronglyConnected :=
  ⟨S.isQuasiStronglyConnected_of_productivity_eq_univ_of_isStrictlySuperadditive hstrict,
    S.productivity_eq_univ_of_isQuasiStronglyConnected⟩

end QuasiStrongConnectivityAndEfficiency

section Examples

/-- The first 4-vertex digraph `Γ¹` with arcs `0 → 1`, `2 → 1`, and `1 → 3`. -/
def exampleGammaOne : Digraph (Fin 4) := ofArcSet {(0, 1), (2, 1), (1, 3)}

/-- Definitional unfolding of `exampleGammaOne`. -/
theorem exampleGammaOne_def :
    exampleGammaOne = ofArcSet {(0, 1), (2, 1), (1, 3)} := rfl

/-- Adjacency characterization for `exampleGammaOne`. -/
@[simp, grind =] theorem exampleGammaOne_adj (u v : Fin 4) :
    exampleGammaOne.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by
  simp [exampleGammaOne_def]

private lemma isAcyclic_of_rank_lt {n : ℕ} {D : Digraph (Fin n)} (ord : Fin n → ℕ)
    (hord : ∀ ⦃u v : Fin n⦄, D.Adj u v → ord u < ord v) : D.IsAcyclic := by
  have htr : ∀ ⦃u v : Fin n⦄, TransGen D.Adj u v → ord u < ord v := by
    intro u v huv
    induction huv with
    | single h => exact hord h
    | tail _ h ih => exact lt_trans ih (hord h)
  exact fun v hv ↦ Nat.lt_irrefl _ (htr hv)

/-- `exampleGammaOne` is directed acyclic. -/
theorem isAcyclic_exampleGammaOne : exampleGammaOne.IsAcyclic := by
  refine isAcyclic_of_rank_lt (![0, 2, 1, 3] : Fin 4 → ℕ) fun u v huv ↦ ?_
  rw [exampleGammaOne_adj] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma isSource_exampleGammaOne_iff (v : Fin 4) :
    exampleGammaOne.IsSource v ↔ v = 0 ∨ v = 2 := by
  rw [isSource_iff]
  fin_cases v
  · simp
  · constructor
    · intro h
      exact absurd (h 0 (by simp)) (by simp)
    · rintro (h | h) <;> simp at h
  · simp
  · constructor
    · intro h
      exact absurd (h 1 (by simp)) (by simp)
    · rintro (h | h) <;> simp at h

/-- `exampleGammaOne` is not quasi-strongly connected (it has two sources `0` and `2`). -/
theorem not_isQuasiStronglyConnected_exampleGammaOne :
    ¬ exampleGammaOne.IsQuasiStronglyConnected := by
  rw [isAcyclic_exampleGammaOne.isQuasiStronglyConnected_iff_card_sources_eq_one]
  have hsrc : exampleGammaOne.sourceFinset = {0, 2} := by
    ext v
    simp [mem_sourceFinset, isSource_exampleGammaOne_iff]
  rw [hsrc, Finset.card_pair (by decide)]
  norm_num

private noncomputable def gammaOneBranch (p : Fin 4) : Digraph (Fin 4) :=
  ofArcSet {(p, 1), (1, 3)}

private lemma gammaOneBranch_adj (p u v : Fin 4) :
    (gammaOneBranch p).Adj u v ↔ (u = p ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by
  simp [gammaOneBranch]

private lemma gammaOneBranch_mem {p : Fin 4} (hp : p = 0 ∨ p = 2) :
    gammaOneBranch p ∈ exampleGammaOne.maximalSpanningOutForestFinset := by
  rw [mem_maximalSpanningOutForestFinset,
    isAcyclic_exampleGammaOne.isMaximalSpanningOutForest_iff]
  have hle : gammaOneBranch p ≤ exampleGammaOne := by
    intro u v huv
    rw [gammaOneBranch_adj] at huv
    rw [exampleGammaOne_adj]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hp with rfl | rfl <;> simp
    · simp
  refine ⟨hle, ⟨isAcyclic_exampleGammaOne.anti hle, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩, fun v hv hs ↦ ?_⟩
  · rw [gammaOneBranch_adj] at h₁ h₂
    rcases h₁ with ⟨rfl, h1v⟩ | ⟨rfl, h1v⟩ <;> rcases h₂ with ⟨rfl, h2v⟩ | ⟨rfl, h2v⟩
    · rfl
    · subst h1v; simp at h2v
    · subst h1v; simp at h2v
    · rfl
  · have hv02 : ¬ (v = 0 ∨ v = 2) := fun h ↦ hv ((isSource_exampleGammaOne_iff v).mpr h)
    fin_cases v
    · exact absurd (.inl rfl) hv02
    · exact hs p ((gammaOneBranch_adj p p 1).mpr (.inl ⟨rfl, rfl⟩))
    · exact absurd (.inr rfl) hv02
    · exact hs 1 ((gammaOneBranch_adj p 1 3).mpr (.inr ⟨rfl, rfl⟩))

private lemma gammaOneBranch_sourceFinset {p : Fin 4} (hp : p = 0 ∨ p = 2) :
    (gammaOneBranch p).sourceFinset = {0, 2} := by
  have hmax := mem_maximalSpanningOutForestFinset.mp (gammaOneBranch_mem hp)
  ext v
  rw [mem_sourceFinset, hmax.isSource_iff isAcyclic_exampleGammaOne v, isSource_exampleGammaOne_iff]
  simp

private lemma gammaOneBranch_closedSuccessors_iso {p q : Fin 4}
    (hq : q = 0 ∨ q = 2) (hpq : q ≠ p) :
    (gammaOneBranch p).closedSuccessorsFinset q = {q} := by
  ext x
  rw [mem_closedSuccessorsFinset, Finset.mem_singleton]
  constructor
  · intro hqx
    have hsink : (gammaOneBranch p).IsSink q := by
      intro w hqw
      rw [gammaOneBranch_adj] at hqw
      rcases hqw with ⟨rfl, _⟩ | ⟨hq1, _⟩
      · exact hpq rfl
      · rcases hq with rfl | rfl <;> simp at hq1
    exact hsink.eq_of_reflTransGen hqx
  · rintro rfl
    exact .refl

private lemma gammaOneBranch_closedSuccessors_root {p q : Fin 4} (hp : p = 0 ∨ p = 2)
    (hq : q = 0 ∨ q = 2) (hpq : p ≠ q) :
    (gammaOneBranch p).closedSuccessorsFinset p = {p, 1, 3} := by
  have hmax := mem_maximalSpanningOutForestFinset.mp (gammaOneBranch_mem hp)
  have hq_src : (gammaOneBranch p).IsSource q :=
    (hmax.isSource_iff isAcyclic_exampleGammaOne q).mpr ((isSource_exampleGammaOne_iff q).mpr hq)
  ext x
  simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hpx
    by_contra hx
    have hx_eq : x = q := by
      fin_cases x <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        simp_all
    rw [hx_eq] at hpx
    exact hpq (hq_src.eq_of_reflTransGen hpx)
  · intro hx
    have hp1 : (gammaOneBranch p).Adj p 1 := (gammaOneBranch_adj p p 1).mpr (.inl ⟨rfl, rfl⟩)
    have h13 : (gammaOneBranch p).Adj 1 3 := (gammaOneBranch_adj p 1 3).mpr (.inr ⟨rfl, rfl⟩)
    rcases hx with rfl | rfl | rfl
    · exact .refl
    · exact .single hp1
    · exact (ReflTransGen.single hp1).tail h13

/-- Exact productivity formula for `exampleGammaOne`. -/
theorem productivity_exampleGammaOne_eq (v : TuGame (Fin 4) ℝ) :
    productivity exampleGammaOne v =
      (1 / 2 : ℝ) * (v {0} + v {1, 2, 3}) + (1 / 2 : ℝ) * (v {2} + v {0, 1, 3}) := by
  classical
  have hcard : exampleGammaOne.maximalSpanningOutForestFinset.card = 2 := by
    rw [isAcyclic_exampleGammaOne.card_maximalSpanningOutForestFinset]
    have hns : exampleGammaOne.nonSourceFinset = {1, 3} := by
      ext x
      simp only [mem_nonSourceFinset, isSource_exampleGammaOne_iff, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases x <;> decide
    have hd1 : exampleGammaOne.inDegree 1 = 2 := by
      rw [← card_inNeighborsFinset]
      have hin1 : exampleGammaOne.inNeighborsFinset 1 = {0, 2} := by
        ext u
        fin_cases u <;> simp [mem_inNeighborsFinset]
      rw [hin1, Finset.card_pair (by decide)]
    have hd3 : exampleGammaOne.inDegree 3 = 1 := by
      rw [← card_inNeighborsFinset]
      have hin3 : exampleGammaOne.inNeighborsFinset 3 = {1} := by
        ext u
        fin_cases u <;> simp [mem_inNeighborsFinset]
      rw [hin3, Finset.card_singleton]
    rw [hns, Finset.prod_pair (by decide), hd1, hd3]
    norm_num
  have hne : gammaOneBranch 2 ≠ gammaOneBranch 0 := by
    intro h
    have hadj : (gammaOneBranch 2).Adj 2 1 := (gammaOneBranch_adj 2 2 1).mpr (.inl ⟨rfl, rfl⟩)
    rw [h, gammaOneBranch_adj] at hadj
    simp at hadj
  have hset : exampleGammaOne.maximalSpanningOutForestFinset =
      {gammaOneBranch 2, gammaOneBranch 0} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro F hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact gammaOneBranch_mem (.inr rfl)
      · exact gammaOneBranch_mem (.inl rfl)
    · rw [Finset.card_pair hne, hcard]
  have hs2 : ∑ r ∈ (gammaOneBranch 2).sourceFinset,
      v ((gammaOneBranch 2).closedSuccessorsFinset r) = v {0} + v {1, 2, 3} := by
    rw [gammaOneBranch_sourceFinset (.inr rfl), Finset.sum_pair (by decide),
      gammaOneBranch_closedSuccessors_iso (.inl rfl) (by decide),
      gammaOneBranch_closedSuccessors_root (.inr rfl) (.inl rfl) (by decide)]
    have h213 : ({2, 1, 3} : Finset (Fin 4)) = {1, 2, 3} := by ext x; fin_cases x <;> simp
    rw [h213]
  have hs0 : ∑ r ∈ (gammaOneBranch 0).sourceFinset,
      v ((gammaOneBranch 0).closedSuccessorsFinset r) = v {2} + v {0, 1, 3} := by
    rw [gammaOneBranch_sourceFinset (.inl rfl), Finset.sum_pair (by decide),
      gammaOneBranch_closedSuccessors_iso (.inr rfl) (by decide),
      gammaOneBranch_closedSuccessors_root (.inl rfl) (.inr rfl) (by decide)]
    rw [add_comm]
  rw [productivity_eq_avg_sum_sourceFinset exampleGammaOne v, hcard, hset,
    Finset.sum_pair hne, hs2, hs0]
  ring

/-- For every superadditive game `v`, `productivity exampleGammaOne v ≤ v Finset.univ`. -/
theorem productivity_exampleGammaOne_le_univ {v : TuGame (Fin 4) ℝ} (hv : v.IsSuperadditive) :
    productivity exampleGammaOne v ≤ v Finset.univ :=
  productivity_le_univ isAcyclic_exampleGammaOne hv

/-- The second 4-vertex digraph `Γ²` with arcs `0 → 1`, `1 → 2`, and `1 → 3`. -/
def exampleGammaTwo : Digraph (Fin 4) := ofArcSet {(0, 1), (1, 2), (1, 3)}

/-- Definitional unfolding of `exampleGammaTwo`. -/
theorem exampleGammaTwo_def :
    exampleGammaTwo = ofArcSet {(0, 1), (1, 2), (1, 3)} := rfl

/-- Adjacency characterization for `exampleGammaTwo`. -/
@[simp, grind =] theorem exampleGammaTwo_adj (u v : Fin 4) :
    exampleGammaTwo.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) := by
  simp [exampleGammaTwo_def]

/-- `exampleGammaTwo` is directed acyclic. -/
theorem isAcyclic_exampleGammaTwo : exampleGammaTwo.IsAcyclic := by
  refine isAcyclic_of_rank_lt (fun x : Fin 4 ↦ x.val) fun u v huv ↦ ?_
  rw [exampleGammaTwo_adj] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `exampleGammaTwo` is quasi-strongly connected with root `0`. -/
theorem isQuasiStronglyConnected_exampleGammaTwo :
    exampleGammaTwo.IsQuasiStronglyConnected := by
  refine isQuasiStronglyConnected_iff.mpr ⟨0, fun v ↦ ?_⟩
  have h01 : exampleGammaTwo.Adj 0 1 := (exampleGammaTwo_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)
  have h12 : exampleGammaTwo.Adj 1 2 := (exampleGammaTwo_adj 1 2).mpr (.inr (.inl ⟨rfl, rfl⟩))
  have h13 : exampleGammaTwo.Adj 1 3 := (exampleGammaTwo_adj 1 3).mpr (.inr (.inr ⟨rfl, rfl⟩))
  fin_cases v
  · exact .refl
  · exact .single h01
  · exact (ReflTransGen.single h01).tail h12
  · exact (ReflTransGen.single h01).tail h13

/-- `exampleGammaTwo` is a rooted tree (arborescence). -/
theorem isRootedTree_exampleGammaTwo : exampleGammaTwo.IsRootedTree := by
  rw [isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected]
  refine ⟨⟨isAcyclic_exampleGammaTwo, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩,
    isQuasiStronglyConnected_exampleGammaTwo⟩
  rw [exampleGammaTwo_adj] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all

/-- For every TU game `v` on `Fin 4`, `productivity exampleGammaTwo v = v Finset.univ`. -/
theorem productivity_exampleGammaTwo_eq_univ (v : TuGame (Fin 4) ℝ) :
    productivity exampleGammaTwo v = v Finset.univ :=
  productivity_eq_univ_of_isQuasiStronglyConnected
    isAcyclic_exampleGammaTwo isQuasiStronglyConnected_exampleGammaTwo v

/-- For every strictly superadditive TU game `v`, `exampleGammaTwo` achieves strictly greater
productivity than `exampleGammaOne`. -/
theorem productivity_exampleGammaOne_lt_exampleGammaTwo {v : TuGame (Fin 4) ℝ}
    (hv : v.IsStrictlySuperadditive) :
    productivity exampleGammaOne v < productivity exampleGammaTwo v := by
  rw [productivity_exampleGammaTwo_eq_univ]
  have hle := productivity_exampleGammaOne_le_univ hv.isSuperadditive
  refine lt_of_le_of_ne hle fun heq ↦ not_isQuasiStronglyConnected_exampleGammaOne ?_
  exact isQuasiStronglyConnected_of_productivity_eq_univ_of_isStrictlySuperadditive
    isAcyclic_exampleGammaOne hv heq

/-- The 6-vertex acyclic digraph reaching maximum productivity without being an arborescence. -/
def exampleMaxProd : Digraph (Fin 6) :=
  ofArcSet {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4), (3, 5)}

/-- Definitional unfolding of `exampleMaxProd`. -/
theorem exampleMaxProd_def :
    exampleMaxProd = ofArcSet {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4), (3, 5)} := rfl

/-- Adjacency characterization for `exampleMaxProd`. -/
@[simp, grind =] theorem exampleMaxProd_adj (u v : Fin 6) :
    exampleMaxProd.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
        (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 5) := by
  simp [exampleMaxProd_def]

/-- `exampleMaxProd` is directed acyclic. -/
theorem isAcyclic_exampleMaxProd : exampleMaxProd.IsAcyclic := by
  refine isAcyclic_of_rank_lt (fun x : Fin 6 ↦ x.val) fun u v huv ↦ ?_
  rw [exampleMaxProd_adj] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `exampleMaxProd` is quasi-strongly connected with root `0`. -/
theorem isQuasiStronglyConnected_exampleMaxProd : exampleMaxProd.IsQuasiStronglyConnected := by
  refine isQuasiStronglyConnected_iff.mpr ⟨0, fun v ↦ ?_⟩
  have h01 : exampleMaxProd.Adj 0 1 := by simp
  have h02 : exampleMaxProd.Adj 0 2 := by simp
  have h13 : exampleMaxProd.Adj 1 3 := by simp
  have h34 : exampleMaxProd.Adj 3 4 := by simp
  have h35 : exampleMaxProd.Adj 3 5 := by simp
  fin_cases v
  · exact .refl
  · exact .single h01
  · exact .single h02
  · exact (ReflTransGen.single h01).tail h13
  · exact ((ReflTransGen.single h01).tail h13).tail h34
  · exact ((ReflTransGen.single h01).tail h13).tail h35

/-- `exampleMaxProd` is not a rooted tree (arborescence), since vertex `2` has two parents `0`
and `1`. -/
theorem not_isRootedTree_exampleMaxProd : ¬ exampleMaxProd.IsRootedTree := by
  intro htree
  have hout := (isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected.mp htree).1
  have h02 : exampleMaxProd.Adj 0 2 := by simp
  have h12 : exampleMaxProd.Adj 1 2 := by simp
  have h01 : (0 : Fin 6) = 1 := hout.eq_of_adj_right h02 h12
  exact absurd h01 (by decide)

/-- Despite not being an arborescence, `exampleMaxProd` attains maximum productivity `v Finset.univ`
for every TU game `v` on `Fin 6`. -/
theorem productivity_exampleMaxProd_eq_univ (v : TuGame (Fin 6) ℝ) :
    productivity exampleMaxProd v = v Finset.univ :=
  productivity_eq_univ_of_isQuasiStronglyConnected
    isAcyclic_exampleMaxProd isQuasiStronglyConnected_exampleMaxProd v

end Examples

end Papers.arxiv_2508_00181
