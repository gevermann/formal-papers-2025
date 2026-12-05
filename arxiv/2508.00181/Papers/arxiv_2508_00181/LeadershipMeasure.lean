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
# Average Forest Leadership Measure and Axiomatic Properties

This module establishes the foundational mathematical and axiomatic properties of the Average
Forest (`averageForest`) leadership measure on organisational situations:

1. **Singleton lower bound and conditional nonnegativity**: in any organisational situation `S`,
   `S.game {i} ≤ S.marginalContribVec F i` for every maximal spanning out-forest `F`, yielding
   `S.game {i} ≤ S.averageForest i` and nonnegativity whenever `0 ≤ S.game {i}` (or when
   `S.game` is monotonic).
2. **Forest coincidence**: when the underlying digraph of `S` is already an out-forest,
   `S.averageForest i = S.marginalContribVec S.digraph i`.
3. **Linearity**: `averageForest` satisfies `IsLinearMeasure` and preserves linear combinations
   across organisational situations sharing the same digraph.
4. **Organisational-situation dummy players**: `averageForest` satisfies `IsOrgDummyProperty`;
   every sink is an organisational dummy player; any player all of whose closed successors are
   game-theoretic dummy (or null) players is an organisational dummy player; and finite witnesses
   on `Fin 3` and `Fin 2` separate `TuGame.IsDummyPlayer` from `IsOrgDummyPlayer`.
5. **Component feasibility and failure of component efficiency**: `∑ i ∈ C.finset,
   S.marginalContribVec F i ≤ S.game C.finset` on every weakly connected component `C`, yielding
   `IsComponentFeasible averageForest`, while `Fin 3` with `{0 → 2, 1 → 2}` and
   `TuGame.attachment` refutes `IsComponentEfficient`.
6. **Monotonicity properties**: `averageForest` satisfies `IsCoalitionallyMonotonic` and
   `IsIndividuallyMonotonic`, while failing `IsStronglyMonotonic` whenever `3 ≤ Fintype.card N`
   (and in particular on `Fin 3`).

## Main declarations

- `Papers.arxiv_2508_00181.singleton_le_marginalContribVec`,
  `Papers.arxiv_2508_00181.singleton_le_averageForest`,
  `Papers.arxiv_2508_00181.averageForest_nonneg_of_singleton_nonneg`,
  `Papers.arxiv_2508_00181.averageForest_nonneg_of_isMonotonic`
- `Papers.arxiv_2508_00181.OrgSituation.averageForest_of_isOutForest`
- `Papers.arxiv_2508_00181.isLinearMeasure_averageForest`,
  `Papers.arxiv_2508_00181.averageForest_linear_orgSituation`,
  `Papers.arxiv_2508_00181.averageForest_nonneg_linear_orgSituation`
- `Papers.arxiv_2508_00181.isOrgDummyProperty_averageForest`,
  `Papers.arxiv_2508_00181.isOrgDummyPlayer_of_isSink`,
  `Papers.arxiv_2508_00181.isOrgDummyPlayer_of_forall_closedSuccessors_isDummyPlayer`,
  `Papers.arxiv_2508_00181.isOrgDummyPlayer_of_forall_closedSuccessors_isNullPlayer`,
  `Papers.arxiv_2508_00181.exists_finThree_isDummyPlayer_not_isOrgDummyPlayer`,
  `Papers.arxiv_2508_00181.exists_finTwo_isOrgDummyPlayer_not_isDummyPlayer`
- `Papers.arxiv_2508_00181.sum_wcc_marginalContribVec_le`,
  `Papers.arxiv_2508_00181.isComponentFeasible_averageForest`,
  `Papers.arxiv_2508_00181.not_isComponentEfficient_averageForest_finThree`
- `Papers.arxiv_2508_00181.isCoalitionallyMonotonic_averageForest`,
  `Papers.arxiv_2508_00181.isIndividuallyMonotonic_averageForest`,
  `Papers.arxiv_2508_00181.not_isStronglyMonotonic_averageForest_of_three_le_card`,
  `Papers.arxiv_2508_00181.not_isStronglyMonotonic_averageForest_finThree`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`,
Section 3.1, L366–519):

- L403: `singleton_le_marginalContribVec`, `singleton_le_averageForest`,
  `averageForest_nonneg_of_singleton_nonneg`, `averageForest_nonneg_of_isMonotonic`.
- L414: `OrgSituation.averageForest_of_isOutForest`.
- L437–441, L476: `isLinearMeasure_averageForest`, `averageForest_linear_orgSituation`,
  `averageForest_nonneg_linear_orgSituation`.
- L446–476: `isOrgDummyProperty_averageForest`, `isOrgDummyPlayer_of_isSink`,
  `isOrgDummyPlayer_of_forall_closedSuccessors_isDummyPlayer`,
  `isOrgDummyPlayer_of_forall_closedSuccessors_isNullPlayer`,
  `exists_finThree_isDummyPlayer_not_isOrgDummyPlayer`,
  `exists_finTwo_isOrgDummyPlayer_not_isDummyPlayer`.
- `\label{efficiency-rationality}` (L479–508): `sum_wcc_marginalContribVec_le`,
  `isComponentFeasible_averageForest`, `not_isComponentEfficient_averageForest_finThree`.
- L510–519: `isCoalitionallyMonotonic_averageForest`, `isIndividuallyMonotonic_averageForest`,
  `not_isStronglyMonotonic_averageForest_of_three_le_card`,
  `not_isStronglyMonotonic_averageForest_finThree`.

## Formalization Notes

1. **Nonnegativity under superadditivity (L403)**: superadditivity of `v` alone does not imply
   `0 ≤ averageForest D v i` when singleton worths `v {i}` are negative. The exact conclusion from
   superadditivity is `v {i} ≤ averageForest D v i`, so nonnegativity holds under the additional
   hypothesis `0 ≤ v {i}` (or when `v` is monotonic).
2. **Linearity domain (L437–441)**: linearity is stated for `(N, v, Γ), (N, w, Γ) ∈ 𝒢^N` and
   all `a, b ∈ ℝ`, though negative scalars need not preserve superadditivity; both
   `isLinearMeasure_averageForest` (for arbitrary `v, w`) and `averageForest_linear_orgSituation`
   (when `a • S₁.game + b • S₂.game` forms an `OrgSituation`, e.g. for `0 ≤ a, 0 ≤ b`) are
   established.
3. **Subscript typo in proof of component feasibility (L497, L503)**: the sum over `i ∈ N_k` is
   written as `v(N_ℓ)` rather than `v(N_k)`.
4. **Individual monotonicity syntax (L516)**: the text omits `(N, ·, Γ)` in `ξ_i(v) ≤ ξ_i(w)`
   and includes an unmatched closing parenthesis in the hypothesis.
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section Helpers

private lemma notMem_closedSuccessorsFinset_of_adj {N : Type*} [Fintype N] {F : Digraph N}
    (hF : F.IsAcyclic) {i j : N} (hij : F.Adj i j) : i ∉ F.closedSuccessorsFinset j := by
  intro hi
  rw [mem_closedSuccessorsFinset] at hi
  exact hF i (TransGen.head' hij hi)

private lemma isAcyclic_of_val_lt {n : ℕ} {D : Digraph (Fin n)}
    (hlt : ∀ ⦃a b : Fin n⦄, D.Adj a b → a.val < b.val) : D.IsAcyclic := by
  intro v hv
  have htr : ∀ ⦃a b : Fin n⦄, TransGen D.Adj a b → a.val < b.val := by
    intro a b hab
    induction hab with
    | single h => exact hlt h
    | tail _ h ih => exact lt_trans ih (hlt h)
  exact Nat.lt_irrefl _ (htr hv)

private lemma closedSuccessorsFinset_of_isSink {N : Type*} [Fintype N] {D : Digraph N} {v : N}
    (hv : D.IsSink v) : D.closedSuccessorsFinset v = {v} := by
  ext x
  simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
  exact ⟨fun h ↦ hv.eq_of_reflTransGen h, fun hx ↦ hx ▸ .refl⟩

private lemma closedSuccessorsFinset_pair_of_adj_sink {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {u v : N} (huv : D.Adj u v) (hu : ∀ w, D.Adj u w → w = v)
    (hv : D.IsSink v) : D.closedSuccessorsFinset u = {u, v} := by
  ext x
  simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hux
    rcases reflTransGen_iff_eq_or_transGen.mp hux with rfl | htr
    · exact .inl rfl
    · obtain ⟨w, huw, hwx⟩ := TransGen.head'_iff.mp htr
      rw [hu w huw] at hwx
      exact .inr (hv.eq_of_reflTransGen hwx)
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single huv

end Helpers

section LowerBoundAndNonnegativity

variable {N : Type*} [Fintype N]

/-- In any organisational situation `S`, every agent `i`'s marginal contribution in any maximal
spanning out-forest `F` is at least the singleton worth `S.game {i}`. -/
theorem singleton_le_marginalContribVec (S : OrgSituation N) {F : Digraph N}
    (hF : F ∈ S.digraph.maximalSpanningOutForestFinset) (i : N) :
    S.game {i} ≤ S.marginalContribVec F i := by
  classical
  have hF_out : F.IsOutForest := (mem_maximalSpanningOutForestFinset.mp hF).isOutForest
  have hF_acyc : F.IsAcyclic := hF_out.isAcyclic
  have hi : i ∈ F.closedSuccessorsFinset i := self_mem_closedSuccessorsFinset F i
  have hdisj : Set.PairwiseDisjoint (F.outNeighborsFinset i : Set N) F.closedSuccessorsFinset :=
    hF_out.pairwiseDisjoint_closedSuccessorsFinset_outNeighborsFinset i
  have hunion :
      (F.outNeighborsFinset i).biUnion F.closedSuccessorsFinset =
        (F.closedSuccessorsFinset i).erase i := by
    rw [hF_out.biUnion_closedSuccessorsFinset_outNeighborsFinset i,
      hF_acyc.strictSuccessorsFinset_eq_erase i]
  rw [OrgSituation.marginalContribVec_def, marginalContribVec_def]
  exact S.isSuperadditive.eval_singleton_le_sub_of_indexed_partition hi hdisj hunion

/-- In any organisational situation `S`, the Average Forest measure at `i` is bounded below by
the singleton worth `S.game {i}`. -/
theorem singleton_le_averageForest (S : OrgSituation N) (i : N) :
    S.game {i} ≤ S.averageForest i := by
  rw [OrgSituation.averageForest_def, averageForest_def]
  have hpos : (0 : ℝ) < (S.digraph.maximalSpanningOutForestFinset.card : ℝ) :=
    Nat.cast_pos.mpr S.card_maximalSpanningOutForestFinset_pos
  have hsum :
      ∑ _F ∈ S.digraph.maximalSpanningOutForestFinset, S.game {i} ≤
        ∑ F ∈ S.digraph.maximalSpanningOutForestFinset, marginalContribVec F S.game i :=
    Finset.sum_le_sum fun F hF ↦ by
      simpa only [OrgSituation.marginalContribVec_def] using
        singleton_le_marginalContribVec S hF i
  have hmul :
      (S.digraph.maximalSpanningOutForestFinset.card : ℝ) * S.game {i} ≤
        ∑ F ∈ S.digraph.maximalSpanningOutForestFinset, marginalContribVec F S.game i := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  calc
    S.game {i} =
        (S.digraph.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
          ((S.digraph.maximalSpanningOutForestFinset.card : ℝ) * S.game {i}) := by
      rw [inv_mul_cancel_left₀ hpos.ne']
    _ ≤ (S.digraph.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
          ∑ F ∈ S.digraph.maximalSpanningOutForestFinset, marginalContribVec F S.game i :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)

/-- Conditional nonnegativity of `averageForest`: when `0 ≤ S.game {i}`, we have
`0 ≤ S.averageForest i`. -/
theorem averageForest_nonneg_of_singleton_nonneg (S : OrgSituation N) {i : N}
    (hi : 0 ≤ S.game {i}) : 0 ≤ S.averageForest i :=
  hi.trans (singleton_le_averageForest S i)

/-- For any organisational situation whose game is monotonic, `S.averageForest` is everywhere
nonnegative. -/
theorem averageForest_nonneg_of_isMonotonic (S : OrgSituation N) (hmono : S.game.IsMonotonic)
    (i : N) : 0 ≤ S.averageForest i :=
  averageForest_nonneg_of_singleton_nonneg S (hmono.nonneg {i})

end LowerBoundAndNonnegativity

section ForestCoincidenceAndLinearity

variable {N : Type*} [Fintype N]

/-- When the reporting digraph of `S` is already an out-forest, `S.averageForest` coincides
with `S.marginalContribVec S.digraph`. -/
theorem OrgSituation.averageForest_of_isOutForest (S : OrgSituation N)
    (hF : S.digraph.IsOutForest) (i : N) :
    S.averageForest i = S.marginalContribVec S.digraph i := by
  rw [OrgSituation.averageForest_def, OrgSituation.marginalContribVec_def,
    Papers.arxiv_2508_00181.averageForest_of_isOutForest hF]

/-- The Average Forest leadership measure is linear on every finite agent type `N`. -/
theorem isLinearMeasure_averageForest : IsLinearMeasure (averageForest (N := N)) := by
  rw [isLinearMeasure_iff]
  intro D _ v w a b i
  exact averageForest_smul_add_smul D a b v w i

/-- Linearity of `OrgSituation.averageForest` across organisational situations sharing the same
reporting digraph. -/
theorem averageForest_linear_orgSituation {S₁ S₂ S₁₂ : OrgSituation N}
    (hD₁₂ : S₁.digraph = S₂.digraph) (hD : S₁₂.digraph = S₁.digraph) (a b : ℝ)
    (hv : S₁₂.game = a • S₁.game + b • S₂.game) (i : N) :
    S₁₂.averageForest i = a * S₁.averageForest i + b * S₂.averageForest i := by
  rw [OrgSituation.averageForest_def, OrgSituation.averageForest_def,
    OrgSituation.averageForest_def, hD, hv, averageForest_smul_add_smul, ← hD₁₂]

/-- Nonnegative cone linearity of `OrgSituation.averageForest`: for `0 ≤ a` and `0 ≤ b`,
`a • S₁.game + b • S₂.game` forms an organisational situation whose `averageForest` value is
`a * S₁.averageForest i + b * S₂.averageForest i`. -/
theorem averageForest_nonneg_linear_orgSituation {S₁ S₂ : OrgSituation N}
    (hD : S₁.digraph = S₂.digraph) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : N) :
    let _ := Classical.decEq N
    (OrgSituation.ofDecidable S₁.digraph (a • S₁.game + b • S₂.game) S₁.acyclic
      ((S₁.isSuperadditive.smul ha).add (S₂.isSuperadditive.smul hb))).averageForest i =
      a * S₁.averageForest i + b * S₂.averageForest i := by
  let _ := Classical.decEq N
  let S₁₂ := OrgSituation.ofDecidable S₁.digraph (a • S₁.game + b • S₂.game) S₁.acyclic
    ((S₁.isSuperadditive.smul ha).add (S₂.isSuperadditive.smul hb))
  exact averageForest_linear_orgSituation (S₁₂ := S₁₂) hD rfl a b rfl i

end ForestCoincidenceAndLinearity

section OrgDummyPlayers

variable {N : Type*} [Fintype N]

/-- The Average Forest measure satisfies the organisational-situation dummy-player property. -/
theorem isOrgDummyProperty_averageForest : IsOrgDummyProperty (averageForest (N := N)) := by
  rw [isOrgDummyProperty_iff]
  intro S i hi
  rw [isOrgDummyPlayer_iff] at hi
  have hne : (S.digraph.maximalSpanningOutForestFinset.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr S.card_maximalSpanningOutForestFinset_pos).ne'
  rw [averageForest_eq_sum_div, Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hne]

/-- Every sink vertex `i` of `D` is an organisational-situation dummy player in `(D, v)`. -/
theorem isOrgDummyPlayer_of_isSink {D : Digraph N} (v : TuGame N ℝ) {i : N} (hi : D.IsSink i) :
    IsOrgDummyPlayer D v i := by
  rw [isOrgDummyPlayer_iff]
  intro F hF
  exact marginalContribVec_of_isSink v (hi.anti (mem_maximalSpanningOutForestFinset.mp hF).le)

/-- If agent `i` and all of `i`'s closed successors in `D` are dummy players in `v`, then `i` is
an organisational-situation dummy player for `(D, v)`. -/
theorem isOrgDummyPlayer_of_forall_closedSuccessors_isDummyPlayer [DecidableEq N]
    {D : Digraph N} {v : TuGame N ℝ} {i : N}
    (h : ∀ j ∈ D.closedSuccessorsFinset i, v.IsDummyPlayer j) :
    IsOrgDummyPlayer D v i := by
  rw [isOrgDummyPlayer_iff]
  intro F hF
  have hF_max := mem_maximalSpanningOutForestFinset.mp hF
  have hF_out : F.IsOutForest := hF_max.isOutForest
  have hF_le : F ≤ D := hF_max.le
  have hsub_i : F.closedSuccessorsFinset i ⊆ D.closedSuccessorsFinset i := by
    intro x hx
    rw [mem_closedSuccessorsFinset] at hx ⊢
    exact ReflTransGen.mono hF_le _ _ hx
  have hdummy_F : ∀ x ∈ F.closedSuccessorsFinset i, v.IsDummyPlayer x :=
    fun x hx ↦ h x (hsub_i hx)
  have heval_i : v (F.closedSuccessorsFinset i) = ∑ x ∈ F.closedSuccessorsFinset i, v {x} :=
    TuGame.IsDummyPlayer.eval_subset_eq_sum hdummy_F
  have heval_c : ∀ c ∈ F.outNeighborsFinset i,
      v (F.closedSuccessorsFinset c) = ∑ x ∈ F.closedSuccessorsFinset c, v {x} := by
    intro c hc
    refine TuGame.IsDummyPlayer.eval_subset_eq_sum fun x hx ↦ hdummy_F x ?_
    rw [mem_closedSuccessorsFinset] at hx ⊢
    exact .head (mem_outNeighborsFinset.mp hc) hx
  have hdisj : Set.PairwiseDisjoint (F.outNeighborsFinset i : Set N) F.closedSuccessorsFinset :=
    hF_out.pairwiseDisjoint_closedSuccessorsFinset_outNeighborsFinset i
  have hsum_out :
      ∑ c ∈ F.outNeighborsFinset i, v (F.closedSuccessorsFinset c) =
        ∑ x ∈ (F.closedSuccessorsFinset i).erase i, v {x} := by
    rw [Finset.sum_congr rfl heval_c, ← Finset.sum_biUnion hdisj,
      hF_out.biUnion_closedSuccessorsFinset_outNeighborsFinset i,
      hF_out.isAcyclic.strictSuccessorsFinset_eq_erase i]
  have hsplit :
      v {i} + ∑ x ∈ (F.closedSuccessorsFinset i).erase i, v {x} =
        ∑ x ∈ F.closedSuccessorsFinset i, v {x} :=
    Finset.add_sum_erase (F.closedSuccessorsFinset i) (fun x ↦ v {x})
      (self_mem_closedSuccessorsFinset F i)
  rw [marginalContribVec_def, heval_i, hsum_out, ← hsplit, add_sub_cancel_right]

/-- If agent `i` and all of `i`'s closed successors in `D` are null players in `v`, then `i` is
an organisational-situation dummy player for `(D, v)`. -/
theorem isOrgDummyPlayer_of_forall_closedSuccessors_isNullPlayer [DecidableEq N]
    {D : Digraph N} {v : TuGame N ℝ} {i : N}
    (h : ∀ j ∈ D.closedSuccessorsFinset i, v.IsNullPlayer j) :
    IsOrgDummyPlayer D v i :=
  isOrgDummyPlayer_of_forall_closedSuccessors_isDummyPlayer fun j hj ↦ (h j hj).isDummyPlayer

/-- Separation witness: on `Fin 3` with `{0 → 1, 0 → 2}` and `TuGame.unanimity {1, 2}`, player
`0` is a game-theoretic dummy player (indeed a null player) who is not an
organisational-situation dummy player. -/
theorem exists_finThree_isDummyPlayer_not_isOrgDummyPlayer :
    ∃ (S : OrgSituation (Fin 3)) (i : Fin 3),
      S.game.IsDummyPlayer i ∧ ¬ IsOrgDummyPlayer S.digraph S.game i := by
  let D : Digraph (Fin 3) := ofArcSet {(0, 1), (0, 2)}
  have hD_adj : ∀ a b : Fin 3, D.Adj a b ↔ a = 0 ∧ (b = 1 ∨ b = 2) := by
    intro a b
    simp only [D, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  have hD_acyc : D.IsAcyclic := isAcyclic_of_val_lt fun a b hab ↦ by
    obtain ⟨rfl, rfl | rfl⟩ := (hD_adj a b).mp hab <;> decide
  have hD_out : D.IsOutForest := ⟨hD_acyc, fun u₁ u₂ v h₁ h₂ ↦
    ((hD_adj u₁ v).mp h₁).1.trans ((hD_adj u₂ v).mp h₂).1.symm⟩
  let T : Finset (Fin 3) := {1, 2}
  have hT : T.Nonempty := ⟨1, by simp [T]⟩
  let v : TuGame (Fin 3) ℝ := TuGame.unanimity T hT
  let S : OrgSituation (Fin 3) :=
    OrgSituation.ofDecidable D v hD_acyc (TuGame.isSuperadditive_unanimity T hT)
  refine ⟨S, 0, ?_, ?_⟩
  · have hnull : v.IsNullPlayer 0 := TuGame.isNullPlayer_unanimity_of_notMem hT (by decide)
    exact hnull.isDummyPlayer
  · intro horg
    rw [isOrgDummyPlayer_iff] at horg
    have hD_mem : D ∈ D.maximalSpanningOutForestFinset := by
      rw [hD_out.maximalSpanningOutForestFinset_eq_singleton]
      exact Finset.mem_singleton_self D
    have heq := horg D hD_mem
    have hc0 : D.closedSuccessorsFinset 0 = Finset.univ := by
      ext x
      simp only [mem_closedSuccessorsFinset, Finset.mem_univ, iff_true]
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl
      · exact .refl
      · exact .single ((hD_adj 0 1).mpr ⟨rfl, .inl rfl⟩)
      · exact .single ((hD_adj 0 2).mpr ⟨rfl, .inr rfl⟩)
    have hout0 : D.outNeighborsFinset 0 = {1, 2} := by
      ext x
      simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton, hD_adj, true_and]
    have hs1 : D.IsSink 1 := fun w hw ↦ by
      have h10 := ((hD_adj 1 w).mp hw).1
      exact absurd h10 (by decide)
    have hs2 : D.IsSink 2 := fun w hw ↦ by
      have h20 := ((hD_adj 2 w).mp hw).1
      exact absurd h20 (by decide)
    have hc1 : D.closedSuccessorsFinset 1 = {1} := closedSuccessorsFinset_of_isSink hs1
    have hc2 : D.closedSuccessorsFinset 2 = {2} := closedSuccessorsFinset_of_isSink hs2
    have hv0 : v {0} = 0 := TuGame.unanimity_of_not_subset hT (by decide)
    have hvu : v Finset.univ = 1 := TuGame.unanimity_of_subset hT (Finset.subset_univ T)
    have hv1 : v {1} = 0 := TuGame.unanimity_of_not_subset hT (by decide)
    have hv2 : v {2} = 0 := TuGame.unanimity_of_not_subset hT (by decide)
    simp only [S, OrgSituation.ofDecidable_game] at heq
    rw [marginalContribVec_def, hc0, hout0, Finset.sum_pair (by decide), hc1, hc2, hvu, hv1, hv2,
      hv0] at heq
    norm_num at heq

/-- Separation witness: on `Fin 2` with `{0 → 1}` and `TuGame.unanimity {0, 1}`, player `1` is
an organisational-situation dummy player who is not a game-theoretic dummy player. -/
theorem exists_finTwo_isOrgDummyPlayer_not_isDummyPlayer :
    ∃ (S : OrgSituation (Fin 2)) (i : Fin 2),
      IsOrgDummyPlayer S.digraph S.game i ∧ ¬ S.game.IsDummyPlayer i := by
  let D : Digraph (Fin 2) := ofArcSet {(0, 1)}
  have hD_adj : ∀ a b : Fin 2, D.Adj a b ↔ a = 0 ∧ b = 1 := by
    intro a b
    simp only [D, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
  have hD_acyc : D.IsAcyclic := isAcyclic_of_val_lt fun a b hab ↦ by
    obtain ⟨rfl, rfl⟩ := (hD_adj a b).mp hab; decide
  let T : Finset (Fin 2) := {0, 1}
  have hT : T.Nonempty := ⟨0, by simp [T]⟩
  let v : TuGame (Fin 2) ℝ := TuGame.unanimity T hT
  let S : OrgSituation (Fin 2) :=
    OrgSituation.ofDecidable D v hD_acyc (TuGame.isSuperadditive_unanimity T hT)
  refine ⟨S, 1, ?_, ?_⟩
  · have hs1 : D.IsSink 1 := fun w hw ↦ by
      have h10 := ((hD_adj 1 w).mp hw).1
      exact absurd h10 (by decide)
    exact isOrgDummyPlayer_of_isSink v hs1
  · intro hdummy
    have heq := hdummy {0} (by decide)
    have h01 : insert (1 : Fin 2) {0} = T := by decide
    have hvT : v T = 1 := TuGame.unanimity_of_subset hT Finset.Subset.rfl
    have hv0 : v {0} = 0 := TuGame.unanimity_of_not_subset hT (by decide)
    have hv1 : v {1} = 0 := TuGame.unanimity_of_not_subset hT (by decide)
    simp only [S, OrgSituation.ofDecidable_game] at heq
    rw [h01, hvT, hv0, hv1] at heq
    norm_num at heq

end OrgDummyPlayers

section ComponentFeasibility

variable {N : Type*} [Fintype N]

/-- In any organisational situation `S`, every maximal spanning out-forest `F` yields a component
feasible marginal contribution vector: `∑ i ∈ C.finset, S.marginalContribVec F i ≤ S.game
C.finset` for every weakly connected component `C : S.digraph.WCC`. -/
theorem sum_wcc_marginalContribVec_le (S : OrgSituation N) {F : Digraph N}
    (hF : F ∈ S.digraph.maximalSpanningOutForestFinset) (C : S.digraph.WCC) :
    ∑ i ∈ C.finset, S.marginalContribVec F i ≤ S.game C.finset := by
  classical
  have hF_max := mem_maximalSpanningOutForestFinset.mp hF
  have hF_out : F.IsOutForest := hF_max.isOutForest
  have hF_le : F ≤ S.digraph := hF_max.le
  have hdisj :
      ((F.sourceFinset ∩ C.finset : Finset N) : Set N).PairwiseDisjoint
        F.closedSuccessorsFinset :=
    hF_out.pairwiseDisjoint_closedSuccessorsFinset_sourceFinset.subset
      (Finset.coe_subset.mpr Finset.inter_subset_left)
  calc
    ∑ i ∈ C.finset, S.marginalContribVec F i
        = ∑ i ∈ (F.sourceFinset ∩ C.finset).biUnion F.closedSuccessorsFinset,
            S.marginalContribVec F i := by
          rw [hF_out.biUnion_closedSuccessorsFinset_inter_wcc hF_le C]
    _ = ∑ r ∈ F.sourceFinset ∩ C.finset,
          ∑ i ∈ F.closedSuccessorsFinset r, S.marginalContribVec F i :=
          Finset.sum_biUnion hdisj
    _ = ∑ r ∈ F.sourceFinset ∩ C.finset, S.game (F.closedSuccessorsFinset r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simpa only [OrgSituation.marginalContribVec_def] using
            sum_closedSuccessorsFinset_marginalContribVec hF_out S.game r
    _ ≤ S.game ((F.sourceFinset ∩ C.finset).biUnion F.closedSuccessorsFinset) :=
          S.isSuperadditive.sum_image_le_eval_biUnion hdisj
    _ = S.game C.finset := by
          rw [hF_out.biUnion_closedSuccessorsFinset_inter_wcc hF_le C]

/-- The Average Forest leadership measure is component feasible. -/
theorem isComponentFeasible_averageForest : IsComponentFeasible (averageForest (N := N)) := by
  rw [isComponentFeasible_iff]
  intro S C
  have hpos : (0 : ℝ) < (S.digraph.maximalSpanningOutForestFinset.card : ℝ) :=
    Nat.cast_pos.mpr S.card_maximalSpanningOutForestFinset_pos
  have hsum_le :
      ∑ F ∈ S.digraph.maximalSpanningOutForestFinset,
          ∑ i ∈ C.finset, marginalContribVec F S.game i ≤
        ∑ _F ∈ S.digraph.maximalSpanningOutForestFinset, S.game C.finset :=
    Finset.sum_le_sum fun F hF ↦ by
      simpa only [OrgSituation.marginalContribVec_def] using sum_wcc_marginalContribVec_le S hF C
  calc
    ∑ i ∈ C.finset, averageForest S.digraph S.game i
        = ∑ i ∈ C.finset, (S.digraph.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
            ∑ F ∈ S.digraph.maximalSpanningOutForestFinset, marginalContribVec F S.game i := by
          refine Finset.sum_congr rfl fun i _ ↦ averageForest_def S.digraph S.game i
    _ = (S.digraph.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
          ∑ i ∈ C.finset, ∑ F ∈ S.digraph.maximalSpanningOutForestFinset,
            marginalContribVec F S.game i := by
          rw [Finset.mul_sum]
    _ = (S.digraph.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
          ∑ F ∈ S.digraph.maximalSpanningOutForestFinset,
            ∑ i ∈ C.finset, marginalContribVec F S.game i := by
          rw [Finset.sum_comm]
    _ ≤ (S.digraph.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
          ∑ _F ∈ S.digraph.maximalSpanningOutForestFinset, S.game C.finset :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)
    _ = S.game C.finset := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

/-- Failure of component efficiency for `averageForest`: on `Fin 3` with `{0 → 2, 1 → 2}` and
`TuGame.attachment`, the unique weak component `{0, 1, 2}` has `AF` sum `1 < 2 = v {0, 1, 2}`. -/
theorem not_isComponentEfficient_averageForest_finThree :
    ¬ IsComponentEfficient (averageForest (N := Fin 3)) := by
  classical
  rw [isComponentEfficient_iff]
  intro hce
  let D : Digraph (Fin 3) := ofArcSet {(0, 2), (1, 2)}
  have hD_adj : ∀ a b : Fin 3, D.Adj a b ↔ (a = 0 ∨ a = 1) ∧ b = 2 := by
    intro a b
    simp only [D, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  have hD_acyc : D.IsAcyclic := isAcyclic_of_val_lt fun a b hab ↦ by
    obtain ⟨rfl | rfl, rfl⟩ := (hD_adj a b).mp hab <;> decide
  let v : TuGame (Fin 3) ℝ := TuGame.attachment
  let S : OrgSituation (Fin 3) :=
    OrgSituation.ofDecidable D v hD_acyc TuGame.isSuperadditive_attachment
  let F₀ : Digraph (Fin 3) := ofArcSet {(0, 2)}
  let F₁ : Digraph (Fin 3) := ofArcSet {(1, 2)}
  have hF₀_adj : ∀ a b : Fin 3, F₀.Adj a b ↔ a = 0 ∧ b = 2 := by
    intro a b; simp only [F₀, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
  have hF₁_adj : ∀ a b : Fin 3, F₁.Adj a b ↔ a = 1 ∧ b = 2 := by
    intro a b; simp only [F₁, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
  have hF₀_out : F₀.IsOutForest := ⟨isAcyclic_of_val_lt fun a b hab ↦ by
    obtain ⟨rfl, rfl⟩ := (hF₀_adj a b).mp hab; decide, fun u₁ u₂ w h₁ h₂ ↦
    ((hF₀_adj u₁ w).mp h₁).1.trans ((hF₀_adj u₂ w).mp h₂).1.symm⟩
  have hF₁_out : F₁.IsOutForest := ⟨isAcyclic_of_val_lt fun a b hab ↦ by
    obtain ⟨rfl, rfl⟩ := (hF₁_adj a b).mp hab; decide, fun u₁ u₂ w h₁ h₂ ↦
    ((hF₁_adj u₁ w).mp h₁).1.trans ((hF₁_adj u₂ w).mp h₂).1.symm⟩
  have hF₀_mem : F₀ ∈ D.maximalSpanningOutForestFinset := by
    rw [mem_maximalSpanningOutForestFinset, hD_acyc.isMaximalSpanningOutForest_iff]
    refine ⟨fun a b hab ↦ (hD_adj a b).mpr ⟨.inl ((hF₀_adj a b).mp hab).1,
      ((hF₀_adj a b).mp hab).2⟩, hF₀_out, fun w hwD hwF ↦ ?_⟩
    rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl
    · exact hwD fun a ha ↦ absurd ((hD_adj a 0).mp ha).2 (by decide)
    · exact hwD fun a ha ↦ absurd ((hD_adj a 1).mp ha).2 (by decide)
    · exact hwF 0 ((hF₀_adj 0 2).mpr ⟨rfl, rfl⟩)
  have hF₁_mem : F₁ ∈ D.maximalSpanningOutForestFinset := by
    rw [mem_maximalSpanningOutForestFinset, hD_acyc.isMaximalSpanningOutForest_iff]
    refine ⟨fun a b hab ↦ (hD_adj a b).mpr ⟨.inr ((hF₁_adj a b).mp hab).1,
      ((hF₁_adj a b).mp hab).2⟩, hF₁_out, fun w hwD hwF ↦ ?_⟩
    rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl
    · exact hwD fun a ha ↦ absurd ((hD_adj a 0).mp ha).2 (by decide)
    · exact hwD fun a ha ↦ absurd ((hD_adj a 1).mp ha).2 (by decide)
    · exact hwF 1 ((hF₁_adj 1 2).mpr ⟨rfl, rfl⟩)
  have hforests : D.maximalSpanningOutForestFinset = {F₀, F₁} := by
    ext F
    rw [mem_maximalSpanningOutForestFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hF
      rw [hD_acyc.isMaximalSpanningOutForest_iff] at hF
      rcases hF with ⟨hF_le, hF_out, hF_ns⟩
      have h2_nsD : ¬ D.IsSource 2 := fun hs ↦ hs 0 ((hD_adj 0 2).mpr ⟨.inl rfl, rfl⟩)
      have h2_nsF : ¬ F.IsSource 2 := hF_ns 2 h2_nsD
      have hex2 : ∃ u : Fin 3, F.Adj u 2 := by
        by_contra hnone; push Not at hnone; exact h2_nsF hnone
      obtain ⟨u, hu2⟩ := hex2
      have hu2D : D.Adj u 2 := hF_le hu2
      obtain ⟨rfl | rfl, -⟩ := (hD_adj u 2).mp hu2D
      · left
        ext a b
        constructor
        · intro hab
          obtain ⟨ha0 | ha1, rfl⟩ := (hD_adj a b).mp (hF_le hab)
          · exact (hF₀_adj a 2).mpr ⟨ha0, rfl⟩
          · have h10 : (1 : Fin 3) = 0 := hF_out.eq_of_adj_right (ha1 ▸ hab) hu2
            exact absurd h10 (by decide)
        · intro hab
          obtain ⟨rfl, rfl⟩ := (hF₀_adj a b).mp hab
          exact hu2
      · right
        ext a b
        constructor
        · intro hab
          obtain ⟨ha0 | ha1, rfl⟩ := (hD_adj a b).mp (hF_le hab)
          · have h01 : (0 : Fin 3) = 1 := hF_out.eq_of_adj_right (ha0 ▸ hab) hu2
            exact absurd h01 (by decide)
          · exact (hF₁_adj a 2).mpr ⟨ha1, rfl⟩
        · intro hab
          obtain ⟨rfl, rfl⟩ := (hF₁_adj a b).mp hab
          exact hu2
    · rintro (rfl | rfl)
      · exact mem_maximalSpanningOutForestFinset.mp hF₀_mem
      · exact mem_maximalSpanningOutForestFinset.mp hF₁_mem
  have hF_ne : F₀ ≠ F₁ := by
    intro h
    have h02 : F₀.Adj 0 2 := (hF₀_adj 0 2).mpr ⟨rfl, rfl⟩
    rw [h] at h02
    exact absurd ((hF₁_adj 0 2).mp h02).1 (by decide)
  let C : D.WCC := D.toWCC 0
  have hC_univ : C.finset = Finset.univ := by
    ext x
    simp only [C, WCC.mem_finset, Finset.mem_univ, iff_true]
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl
    · rfl
    · exact (toWCC_eq_of_adj ((hD_adj 1 2).mpr ⟨.inr rfl, rfl⟩)).trans
        (toWCC_eq_of_adj ((hD_adj 0 2).mpr ⟨.inl rfl, rfl⟩)).symm
    · exact (toWCC_eq_of_adj ((hD_adj 0 2).mpr ⟨.inl rfl, rfl⟩)).symm
  have hs_F0_2 : F₀.IsSink 2 := fun w hw ↦ absurd ((hF₀_adj 2 w).mp hw).1 (by decide)
  have hs_F0_1 : F₀.IsSink 1 := fun w hw ↦ absurd ((hF₀_adj 1 w).mp hw).1 (by decide)
  have hs_F1_2 : F₁.IsSink 2 := fun w hw ↦ absurd ((hF₁_adj 2 w).mp hw).1 (by decide)
  have hs_F1_0 : F₁.IsSink 0 := fun w hw ↦ absurd ((hF₁_adj 0 w).mp hw).1 (by decide)
  have hm0_0 : marginalContribVec F₀ v 0 = 1 := by
    have hc0 : F₀.closedSuccessorsFinset 0 = {0, 2} :=
      closedSuccessorsFinset_pair_of_adj_sink ((hF₀_adj 0 2).mpr ⟨rfl, rfl⟩)
        (fun w hw ↦ ((hF₀_adj 0 w).mp hw).2) hs_F0_2
    have hout0 : F₀.outNeighborsFinset 0 = {2} := by
      ext x; simp only [mem_outNeighborsFinset, Finset.mem_singleton, hF₀_adj, true_and]
    have hc2 : F₀.closedSuccessorsFinset 2 = {2} := closedSuccessorsFinset_of_isSink hs_F0_2
    rw [marginalContribVec_def, hc0, hout0, Finset.sum_singleton, hc2]
    norm_num [v, TuGame.attachment_apply]
  have hm0_1 : marginalContribVec F₁ v 0 = 0 := by
    rw [marginalContribVec_of_isSink v hs_F1_0, TuGame.attachment_singleton]
  have hm1_0 : marginalContribVec F₀ v 1 = 0 := by
    rw [marginalContribVec_of_isSink v hs_F0_1, TuGame.attachment_singleton]
  have hm1_1 : marginalContribVec F₁ v 1 = 1 := by
    have hc1 : F₁.closedSuccessorsFinset 1 = {1, 2} :=
      closedSuccessorsFinset_pair_of_adj_sink ((hF₁_adj 1 2).mpr ⟨rfl, rfl⟩)
        (fun w hw ↦ ((hF₁_adj 1 w).mp hw).2) hs_F1_2
    have hout1 : F₁.outNeighborsFinset 1 = {2} := by
      ext x; simp only [mem_outNeighborsFinset, Finset.mem_singleton, hF₁_adj, true_and]
    have hc2 : F₁.closedSuccessorsFinset 2 = {2} := closedSuccessorsFinset_of_isSink hs_F1_2
    rw [marginalContribVec_def, hc1, hout1, Finset.sum_singleton, hc2]
    norm_num [v, TuGame.attachment_apply]
  have hm2_0 : marginalContribVec F₀ v 2 = 0 := by
    rw [marginalContribVec_of_isSink v hs_F0_2, TuGame.attachment_singleton]
  have hm2_1 : marginalContribVec F₁ v 2 = 0 := by
    rw [marginalContribVec_of_isSink v hs_F1_2, TuGame.attachment_singleton]
  have heq := hce S C
  simp only [S, OrgSituation.ofDecidable_digraph, OrgSituation.ofDecidable_game] at heq
  rw [hC_univ, Fin.sum_univ_three] at heq
  simp only [averageForest_def, hforests, Finset.card_pair hF_ne, Finset.sum_pair hF_ne,
    hm0_0, hm0_1, hm1_0, hm1_1, hm2_0, hm2_1] at heq
  have hv_univ : v Finset.univ = 2 := by
    have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    rw [TuGame.attachment_apply, ite_eq_left hne, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hv_univ] at heq
  norm_num at heq

end ComponentFeasibility

section Monotonicity

variable {N : Type*}

/-- The Average Forest leadership measure is coalitionally monotonic (CM). -/
theorem isCoalitionallyMonotonic_averageForest [Fintype N] :
    IsCoalitionallyMonotonic (averageForest (N := N)) := by
  rw [isCoalitionallyMonotonic_iff]
  intro S₁ S₂ hD T i hiT hne hlt
  rw [← hD]
  simp only [averageForest_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F hF ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hF_acyc : F.IsAcyclic := (mem_maximalSpanningOutForestFinset.mp hF).isOutForest.isAcyclic
  rw [marginalContribVec_def, marginalContribVec_def]
  have hhead : S₁.game (F.closedSuccessorsFinset i) ≤ S₂.game (F.closedSuccessorsFinset i) := by
    by_cases heq : F.closedSuccessorsFinset i = T
    · rw [heq]; exact le_of_lt hlt
    · rw [hne _ heq]
  have htail :
      ∑ j ∈ F.outNeighborsFinset i, S₁.game (F.closedSuccessorsFinset j) =
        ∑ j ∈ F.outNeighborsFinset i, S₂.game (F.closedSuccessorsFinset j) := by
    refine Finset.sum_congr rfl fun j hj ↦ hne _ fun heq ↦ ?_
    exact notMem_closedSuccessorsFinset_of_adj hF_acyc (mem_outNeighborsFinset.mp hj) (heq ▸ hiT)
  exact sub_le_sub hhead htail.ge

/-- The Average Forest leadership measure is individually monotonic (IM). -/
theorem isIndividuallyMonotonic_averageForest [Fintype N] :
    IsIndividuallyMonotonic (averageForest (N := N)) := by
  classical
  rw [isIndividuallyMonotonic_iff_of_decidableEq]
  intro S₁ S₂ hD i heq hle
  rw [← hD]
  simp only [averageForest_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F hF ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hF_acyc : F.IsAcyclic := (mem_maximalSpanningOutForestFinset.mp hF).isOutForest.isAcyclic
  rw [marginalContribVec_def, marginalContribVec_def]
  have hhead : S₁.game (F.closedSuccessorsFinset i) ≤ S₂.game (F.closedSuccessorsFinset i) := by
    have hsub := hle ((F.closedSuccessorsFinset i).erase i) (Finset.notMem_erase i _)
    rwa [Finset.insert_erase (self_mem_closedSuccessorsFinset F i)] at hsub
  have htail :
      ∑ j ∈ F.outNeighborsFinset i, S₁.game (F.closedSuccessorsFinset j) =
        ∑ j ∈ F.outNeighborsFinset i, S₂.game (F.closedSuccessorsFinset j) := by
    refine Finset.sum_congr rfl fun j hj ↦ heq _ ?_
    exact notMem_closedSuccessorsFinset_of_adj hF_acyc (mem_outNeighborsFinset.mp hj)
  exact sub_le_sub hhead htail.ge

/-- Failure of strong monotonicity (SM) for `averageForest` whenever `3 ≤ Fintype.card N`:
choosing three distinct agents `a, b, c : N`, `D = ofArcSet {(a, b), (a, c)}`,
`v₁ = TuGame.unanimity {b, c}`, and `v₂ = 0`, agent `a` has identical zero marginal
contributions in `v₁` and `v₂` while `averageForest D v₁ a = 1 > 0 = averageForest D v₂ a`. -/
theorem not_isStronglyMonotonic_averageForest_of_three_le_card [Fintype N]
    (hcard : 3 ≤ Fintype.card N) : ¬ IsStronglyMonotonic (averageForest (N := N)) := by
  classical
  rw [isStronglyMonotonic_iff_of_decidableEq]
  intro hsm
  have hpos : 0 < (Finset.univ : Finset N).card := by rw [Finset.card_univ]; omega
  obtain ⟨a, -⟩ := Finset.card_pos.mp hpos
  have hcard1 : 0 < ((Finset.univ : Finset N).erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard1
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hcard2 : 0 < (((Finset.univ : Finset N).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard2
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  let D : Digraph N := ofArcSet {(a, b), (a, c)}
  have hD_adj : ∀ x y : N, D.Adj x y ↔ x = a ∧ (y = b ∨ y = c) := by
    intro x y
    simp only [D, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  have hD_acyc : D.IsAcyclic := by
    intro x hx
    have htr : ∀ ⦃u w : N⦄, TransGen D.Adj u w → u = a ∧ (w = b ∨ w = c) := by
      intro u w huw
      induction huw with
      | single h => exact (hD_adj _ _).mp h
      | @tail y z _ hyz ih =>
        obtain ⟨hua, hy⟩ := ih
        obtain ⟨hy', _⟩ := (hD_adj y z).mp hyz
        rcases hy with hyb | hyc
        · exact absurd (hyb.symm.trans hy') hba
        · exact absurd (hyc.symm.trans hy') hca
    obtain ⟨hxa, hxbc⟩ := htr hx
    rcases hxbc with hxb | hxc
    · exact hba (hxb.symm.trans hxa)
    · exact hca (hxc.symm.trans hxa)
  have hD_out : D.IsOutForest := ⟨hD_acyc, fun u₁ u₂ v h₁ h₂ ↦
    ((hD_adj u₁ v).mp h₁).1.trans ((hD_adj u₂ v).mp h₂).1.symm⟩
  let T : Finset N := {b, c}
  have hT : T.Nonempty := ⟨b, Finset.mem_insert_self b {c}⟩
  let v₁ : TuGame N ℝ := TuGame.unanimity T hT
  let v₂ : TuGame N ℝ := 0
  let S₁ : OrgSituation N :=
    OrgSituation.ofDecidable D v₁ hD_acyc (TuGame.isSuperadditive_unanimity T hT)
  let S₂ : OrgSituation N :=
    OrgSituation.ofDecidable D v₂ hD_acyc TuGame.isSuperadditive_zero
  have ha_not_T : a ∉ T := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hba.symm, hca.symm⟩
  have hmarg :
      ∀ Q : Finset N, a ∉ Q → S₁.game.marginalContrib a Q ≤ S₂.game.marginalContrib a Q := by
    intro Q _
    have hnull : v₁.IsNullPlayer a := TuGame.isNullPlayer_unanimity_of_notMem hT ha_not_T
    simp only [S₁, S₂, OrgSituation.ofDecidable_game, v₂]
    rw [hnull.marginalContrib_eq_zero Q, TuGame.marginalContrib_zero]
  have hle := hsm S₁ S₂ rfl a hmarg
  simp only [S₁, S₂, OrgSituation.ofDecidable_digraph, OrgSituation.ofDecidable_game, v₂] at hle
  rw [averageForest_zero, averageForest_of_isOutForest hD_out] at hle
  have hsink_b : D.IsSink b := fun z hbz ↦ hba ((hD_adj b z).mp hbz).1
  have hsink_c : D.IsSink c := fun z hcz ↦ hca ((hD_adj c z).mp hcz).1
  have hca_eq : D.closedSuccessorsFinset a = {a, b, c} := by
    ext x
    simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hax
      rcases reflTransGen_iff_eq_or_transGen.mp hax with rfl | htr
      · exact .inl rfl
      · obtain ⟨w, haw, hwx⟩ := TransGen.head'_iff.mp htr
        rcases ((hD_adj a w).mp haw).2 with hwb | hwc
        · rw [hwb] at hwx
          exact .inr (.inl (hsink_b.eq_of_reflTransGen hwx))
        · rw [hwc] at hwx
          exact .inr (.inr (hsink_c.eq_of_reflTransGen hwx))
    · rintro (hxa | hxb | hxc)
      · rw [hxa]
      · rw [hxb]; exact .single ((hD_adj a b).mpr ⟨rfl, .inl rfl⟩)
      · rw [hxc]; exact .single ((hD_adj a c).mpr ⟨rfl, .inr rfl⟩)
  have hout_a : D.outNeighborsFinset a = {b, c} := by
    ext x
    simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton, hD_adj, true_and]
  have hcb_eq : D.closedSuccessorsFinset b = {b} := closedSuccessorsFinset_of_isSink hsink_b
  have hcc_eq : D.closedSuccessorsFinset c = {c} := closedSuccessorsFinset_of_isSink hsink_c
  have hv_abc : v₁ {a, b, c} = 1 := TuGame.unanimity_of_subset hT (by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxb | hxc
    · rw [hxb]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})
    · rw [Finset.mem_singleton.mp hxc]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
  have hv_b : v₁ {b} = 0 := TuGame.unanimity_of_not_subset hT fun hsub ↦
    hcb (Finset.mem_singleton.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))))
  have hv_c : v₁ {c} = 0 := TuGame.unanimity_of_not_subset hT fun hsub ↦
    hcb.symm (Finset.mem_singleton.mp (hsub (Finset.mem_insert_self b {c})))
  rw [marginalContribVec_def, hca_eq, hout_a, Finset.sum_pair hcb.symm, hcb_eq, hcc_eq, hv_abc,
    hv_b, hv_c] at hle
  norm_num at hle

/-- Specialization of `not_isStronglyMonotonic_averageForest_of_three_le_card` to `Fin 3`. -/
theorem not_isStronglyMonotonic_averageForest_finThree :
    ¬ IsStronglyMonotonic (averageForest (N := Fin 3)) :=
  not_isStronglyMonotonic_averageForest_of_three_le_card (by simp)

end Monotonicity

end Papers.arxiv_2508_00181
