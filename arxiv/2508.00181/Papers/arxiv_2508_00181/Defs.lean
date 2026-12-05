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

public import PaperLib.Combinatorics.Digraph.SpanningOutForest
public import PaperLib.Optimization.GameTheory.CoalitionalGame

/-!
# Organisational Situations, Average Forest Measure, and Productivity

This module introduces the core mathematical definitions and structural/algebraic APIs for
evaluating leadership and productivity in hierarchical organisational structures:

- **Organisational situations (`OrgSituation`)**: pairs `(D, v)` of an acyclic directed reporting
  graph `D : Digraph N` and a superadditive cooperative TU game `v : TuGame N ℝ`, together with
  nonemptiness and positive cardinality of `D.maximalSpanningOutForestFinset`.
- **Marginal contribution vector (`marginalContribVec`)**: for any digraph `F` and TU game `v`,
  `marginalContribVec F v i = v (F.closedSuccessorsFinset i) - ∑ j ∈ F.outNeighborsFinset i,
  v (F.closedSuccessorsFinset j)`, together with linearity/algebraic rules, sink evaluation,
  locality under agreeing closed-successor neighborhoods, weak-component sum equivalence, and
  out-forest telescoping identities.
- **Average Forest leadership measure (`averageForest`)**: the uniform average of
  `marginalContribVec F v i` over all maximal spanning out-forests `F ∈
  D.maximalSpanningOutForestFinset`, with algebraic identities and singleton-forest evaluation.
- **Organisational productivity (`productivity`)**: the uniform average over maximal spanning
  out-forests `F` of the sum of `v W.finset` across all weakly connected components `W : F.WCC`,
  together with its source-sum formula and algebraic properties.
- **Organisational dummy players and leadership-measure axioms**: `IsOrgDummyPlayer`,
  `IsLinearMeasure`, `IsOrgDummyProperty`, `IsComponentEfficient`, `IsComponentFeasible`,
  `IsCoalitionallyMonotonic`, `IsStronglyMonotonic`, and `IsIndividuallyMonotonic`.

## Main declarations

- `Papers.arxiv_2508_00181.OrgSituation`,
  `Papers.arxiv_2508_00181.OrgSituation.isSuperadditive`,
  `Papers.arxiv_2508_00181.OrgSituation.ofDecidable`,
  `Papers.arxiv_2508_00181.OrgSituation.nonempty_maximalSpanningOutForestFinset`,
  `Papers.arxiv_2508_00181.OrgSituation.card_maximalSpanningOutForestFinset_pos`
- `Papers.arxiv_2508_00181.marginalContribVec`,
  `Papers.arxiv_2508_00181.OrgSituation.marginalContribVec`,
  `Papers.arxiv_2508_00181.marginalContribVec_of_isSink`,
  `Papers.arxiv_2508_00181.marginalContribVec_eq_of_eq_closedSuccessors`,
  `Papers.arxiv_2508_00181.marginalContribVec_eq_of_eq_adj_on_closedSuccessors`,
  `Papers.arxiv_2508_00181.marginalContribVec_eq_sub_sum_wcc`,
  `Papers.arxiv_2508_00181.sum_closedSuccessorsFinset_marginalContribVec`,
  `Papers.arxiv_2508_00181.sum_marginalContribVec_eq_sum_sourceFinset`
- `Papers.arxiv_2508_00181.averageForest`,
  `Papers.arxiv_2508_00181.OrgSituation.averageForest`,
  `Papers.arxiv_2508_00181.averageForest_eq_sum_div`,
  `Papers.arxiv_2508_00181.averageForest_smul_add_smul`,
  `Papers.arxiv_2508_00181.averageForest_of_isOutForest`
- `Papers.arxiv_2508_00181.productivity`,
  `Papers.arxiv_2508_00181.OrgSituation.productivity`,
  `Papers.arxiv_2508_00181.productivity_eq_avg_sum_sourceFinset`,
  `Papers.arxiv_2508_00181.productivity_add`,
  `Papers.arxiv_2508_00181.productivity_smul`
- `Papers.arxiv_2508_00181.IsOrgDummyPlayer`,
  `Papers.arxiv_2508_00181.IsLinearMeasure`,
  `Papers.arxiv_2508_00181.IsOrgDummyProperty`,
  `Papers.arxiv_2508_00181.IsComponentEfficient`,
  `Papers.arxiv_2508_00181.IsComponentFeasible`,
  `Papers.arxiv_2508_00181.IsCoalitionallyMonotonic`,
  `Papers.arxiv_2508_00181.IsStronglyMonotonic`,
  `Papers.arxiv_2508_00181.IsIndividuallyMonotonic`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`):

- `\label{AF section}` (L328–363): `OrgSituation`.
- `\label{mc-tv}`, `\label{mcv}` (L377–387): `marginalContribVec`,
  `marginalContribVec_eq_sub_sum_wcc`, `sum_closedSuccessorsFinset_marginalContribVec`,
  `sum_marginalContribVec_eq_sum_sourceFinset`.
- `\label{AFV-definition}` (L393–401): `averageForest`, `OrgSituation.averageForest`.
- L437–441: `IsLinearMeasure`.
- L454–469: `IsOrgDummyPlayer`, `IsOrgDummyProperty`.
- L479–480: `IsComponentEfficient`, `IsComponentFeasible`.
- L512–516: `IsCoalitionallyMonotonic`, `IsStronglyMonotonic`, `IsIndividuallyMonotonic`.
- `\label{secprod}`, `\label{sumAVF-productivity}` (L521–538): `productivity`,
  `OrgSituation.productivity`, `productivity_eq_avg_sum_sourceFinset`.

## Formalization Notes

1. **Dummy player quantification (L208)**: the preliminaries write
   $v(S \cup \{i\}) = v(S) + v(\{i\})$ for all $S \subseteq N$, which for $i \in S$ forces
   $v(\{i\}) = 0$ (a null player). The standard dummy-player condition quantifies over
   $S \subseteq N \setminus \{i\}$ (`TuGame.IsDummyPlayer`).
2. **Non-negativity of leadership measures under superadditivity (L362, L403)**: leadership
   measures are introduced as real non-negative functions on $\mathcal{G}^N$, and superadditivity
   is cited for non-negativity of the AF measure. Superadditive games with negative singleton
   worths (such as constant weight $-1$) can yield negative AF values; non-negativity requires
   additionally $v(\{i\}) \ge 0$ for all singletons.
3. **Linearity domain (L437–441)**: linearity is stated for $(N, v, \Gamma), (N, w, \Gamma) \in
   \mathcal{G}^N$ and arbitrary $a, b \in \mathbb{R}$, although $av + bw$ need not preserve
   superadditivity when $a < 0$ or $b < 0$. Here `IsLinearMeasure` is stated over all acyclic
   digraphs `D` and arbitrary `v, w : TuGame N ℝ`, `a, b : ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section OrganisationalSituations

/-- An organisational situation `(N, v, Γ)` pairing an acyclic reporting digraph `Γ` on agent
type `N` with a superadditive cooperative TU game `v : TuGame N ℝ`. -/
@[ext] structure OrgSituation (N : Type*) where
  /-- Underlying directed reporting structure. -/
  digraph : Digraph N
  /-- Underlying cooperative TU game with transferable utility. -/
  game : TuGame N ℝ
  /-- Directed acyclicity of the reporting structure. -/
  acyclic : digraph.IsAcyclic
  /-- Superadditivity of the cooperative game. -/
  superadditive : let _ := Classical.decEq N; game.IsSuperadditive

namespace OrgSituation

variable {N : Type*}

/-- Extract superadditivity of `S.game` with respect to any `[DecidableEq N]` instance. -/
theorem isSuperadditive [DecidableEq N] (S : OrgSituation N) : S.game.IsSuperadditive := by
  convert S.superadditive

/-- Construct an `OrgSituation` using an arbitrary `[DecidableEq N]` instance for
superadditivity. -/
def ofDecidable [DecidableEq N] (D : Digraph N) (v : TuGame N ℝ) (hD : D.IsAcyclic)
    (hv : v.IsSuperadditive) : OrgSituation N where
  digraph := D
  game := v
  acyclic := hD
  superadditive := by convert hv

/-- The underlying digraph of `OrgSituation.ofDecidable D v hD hv` is `D`. -/
@[simp] theorem ofDecidable_digraph [DecidableEq N] (D : Digraph N) (v : TuGame N ℝ)
    (hD : D.IsAcyclic) (hv : v.IsSuperadditive) :
    (ofDecidable D v hD hv).digraph = D :=
  rfl

/-- The underlying TU game of `OrgSituation.ofDecidable D v hD hv` is `v`. -/
@[simp] theorem ofDecidable_game [DecidableEq N] (D : Digraph N) (v : TuGame N ℝ)
    (hD : D.IsAcyclic) (hv : v.IsSuperadditive) :
    (ofDecidable D v hD hv).game = v :=
  rfl

/-- On a finite agent type, the finset of maximal spanning out-forests of an organisational
situation is nonempty. -/
theorem nonempty_maximalSpanningOutForestFinset [Finite N] (S : OrgSituation N) :
    S.digraph.maximalSpanningOutForestFinset.Nonempty :=
  S.acyclic.nonempty_maximalSpanningOutForestFinset

/-- On a finite agent type, an organisational situation has at least one maximal spanning
out-forest. -/
theorem card_maximalSpanningOutForestFinset_pos [Finite N] (S : OrgSituation N) :
    0 < S.digraph.maximalSpanningOutForestFinset.card :=
  S.nonempty_maximalSpanningOutForestFinset.card_pos

end OrgSituation

end OrganisationalSituations

section MarginalContribVec

variable {N : Type*} [Fintype N]

/-- Marginal contribution of agent `i` in a digraph `F` with respect to TU game `v`: the worth
of `i`'s closed successor team minus the worths of the teams of `i`'s immediate out-neighbors. -/
noncomputable def marginalContribVec (F : Digraph N) (v : TuGame N ℝ) (i : N) : ℝ :=
  v (F.closedSuccessorsFinset i) - ∑ j ∈ F.outNeighborsFinset i, v (F.closedSuccessorsFinset j)

/-- Definitional unfolding of `marginalContribVec`. -/
theorem marginalContribVec_def (F : Digraph N) (v : TuGame N ℝ) (i : N) :
    marginalContribVec F v i =
      v (F.closedSuccessorsFinset i) -
        ∑ j ∈ F.outNeighborsFinset i, v (F.closedSuccessorsFinset j) :=
  rfl

/-- Marginal contribution vector of an organisational situation `S` at spanning out-forest `F`. -/
noncomputable def OrgSituation.marginalContribVec (S : OrgSituation N) (F : Digraph N) (i : N) :
    ℝ :=
  Papers.arxiv_2508_00181.marginalContribVec F S.game i

/-- Definitional unfolding of `OrgSituation.marginalContribVec`. -/
theorem OrgSituation.marginalContribVec_def (S : OrgSituation N) (F : Digraph N) (i : N) :
    S.marginalContribVec F i = Papers.arxiv_2508_00181.marginalContribVec F S.game i :=
  rfl

/-- The marginal contribution vector vanishes for the zero TU game. -/
@[simp] theorem marginalContribVec_zero (F : Digraph N) (i : N) :
    marginalContribVec F (0 : TuGame N ℝ) i = 0 := by
  simp [marginalContribVec_def]

/-- The marginal contribution vector distributes over addition of TU games. -/
@[simp] theorem marginalContribVec_add (F : Digraph N) (v w : TuGame N ℝ) (i : N) :
    marginalContribVec F (v + w) i = marginalContribVec F v i + marginalContribVec F w i := by
  simp only [marginalContribVec_def, TuGame.add_apply, Finset.sum_add_distrib]
  ring

/-- The marginal contribution vector commutes with negation of TU games. -/
@[simp] theorem marginalContribVec_neg (F : Digraph N) (v : TuGame N ℝ) (i : N) :
    marginalContribVec F (-v) i = -marginalContribVec F v i := by
  simp only [marginalContribVec_def, TuGame.neg_apply, Finset.sum_neg_distrib]
  ring

/-- The marginal contribution vector distributes over subtraction of TU games. -/
@[simp] theorem marginalContribVec_sub (F : Digraph N) (v w : TuGame N ℝ) (i : N) :
    marginalContribVec F (v - w) i = marginalContribVec F v i - marginalContribVec F w i := by
  simp only [marginalContribVec_def, TuGame.sub_apply, Finset.sum_sub_distrib]
  ring

/-- The marginal contribution vector commutes with scalar multiplication of TU games. -/
@[simp] theorem marginalContribVec_smul (F : Digraph N) (a : ℝ) (v : TuGame N ℝ) (i : N) :
    marginalContribVec F (a • v) i = a * marginalContribVec F v i := by
  simp only [marginalContribVec_def, TuGame.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- At any sink vertex `i` of `F`, the marginal contribution equals the singleton worth `v {i}`. -/
theorem marginalContribVec_of_isSink {F : Digraph N} (v : TuGame N ℝ) {i : N} (hi : F.IsSink i) :
    marginalContribVec F v i = v {i} := by
  have hout : F.outNeighborsFinset i = ∅ := by
    ext w
    simp only [mem_outNeighborsFinset, Finset.notMem_empty, iff_false]
    exact hi.not_adj w
  have hclosed : F.closedSuccessorsFinset i = {i} := by
    ext w
    simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ hi.eq_of_reflTransGen h, fun hw ↦ hw ▸ .refl⟩
  simp [marginalContribVec_def, hout, hclosed]

/-- Marginal contribution at `i` depends only on `F.outNeighborsFinset i` and the closed-successor
finsets of the immediate out-neighbors of `i`. -/
theorem marginalContribVec_eq_of_eq_closedSuccessors {F₁ F₂ : Digraph N} (v : TuGame N ℝ) {i : N}
    (hout : F₁.outNeighborsFinset i = F₂.outNeighborsFinset i)
    (hclosed : ∀ j ∈ F₁.outNeighborsFinset i,
      F₁.closedSuccessorsFinset j = F₂.closedSuccessorsFinset j) :
    marginalContribVec F₁ v i = marginalContribVec F₂ v i := by
  have hi_eq : F₁.closedSuccessorsFinset i = F₂.closedSuccessorsFinset i := by
    ext x
    simp only [mem_closedSuccessorsFinset]
    constructor
    · intro hix
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hix with rfl | htr
      · exact .refl
      · obtain ⟨j, hij, hjx⟩ := Relation.TransGen.head'_iff.mp htr
        have hj₁ : j ∈ F₁.outNeighborsFinset i := mem_outNeighborsFinset.mpr hij
        have hj₂ : F₂.Adj i j := mem_outNeighborsFinset.mp (hout ▸ hj₁)
        have hjx₂ : x ∈ F₂.closedSuccessorsFinset j :=
          (hclosed j hj₁) ▸ mem_closedSuccessorsFinset.mpr hjx
        exact .head hj₂ (mem_closedSuccessorsFinset.mp hjx₂)
    · intro hix
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hix with rfl | htr
      · exact .refl
      · obtain ⟨j, hij, hjx⟩ := Relation.TransGen.head'_iff.mp htr
        have hj₁ : j ∈ F₁.outNeighborsFinset i := hout.symm ▸ mem_outNeighborsFinset.mpr hij
        have hjx₁ : x ∈ F₁.closedSuccessorsFinset j :=
          (hclosed j hj₁).symm ▸ mem_closedSuccessorsFinset.mpr hjx
        exact .head (mem_outNeighborsFinset.mp hj₁) (mem_closedSuccessorsFinset.mp hjx₁)
  rw [marginalContribVec_def, marginalContribVec_def, hi_eq]
  congr 1
  rw [← hout]
  exact Finset.sum_congr rfl fun j hj ↦ congrArg v (hclosed j hj)

/-- If `F₁` and `F₂` have identical outgoing arcs on all vertices reachable from `i`, then
their marginal contributions at `i` coincide. -/
theorem marginalContribVec_eq_of_eq_adj_on_closedSuccessors {F₁ F₂ : Digraph N} (v : TuGame N ℝ)
    {i : N} (hadj : ∀ x y : N, ReflTransGen F₁.Adj i x → (F₁.Adj x y ↔ F₂.Adj x y)) :
    marginalContribVec F₁ v i = marginalContribVec F₂ v i := by
  have hreach : ∀ {k x : N}, ReflTransGen F₁.Adj i k →
      (ReflTransGen F₁.Adj k x ↔ ReflTransGen F₂.Adj k x) := by
    intro k x hik
    constructor
    · intro hkx
      induction hkx with
      | refl => exact .refl
      | @tail a b hka hab ih =>
        exact ih.tail ((hadj a b (hik.trans hka)).mp hab)
    · intro hkx
      induction hkx with
      | refl => exact .refl
      | @tail a b hka hab ih =>
        exact ih.tail ((hadj a b (hik.trans ih)).mpr hab)
  refine marginalContribVec_eq_of_eq_closedSuccessors v ?_ ?_
  · ext j
    simp only [mem_outNeighborsFinset]
    exact hadj i j .refl
  · intro j hj
    ext x
    simp only [mem_closedSuccessorsFinset]
    exact hreach (.single (mem_outNeighborsFinset.mp hj))

/-- In an out-forest `F`, `marginalContribVec F v i` equals `v (F.closedSuccessorsFinset i)`
minus the sum of `v` over the weakly connected components of `F` induced on strict successors of
`i`. -/
theorem marginalContribVec_eq_sub_sum_wcc {F : Digraph N} (hF : F.IsOutForest) (v : TuGame N ℝ)
    (i : N) [Fintype (F.induce (F.strictSuccessorsFinset i : Set N)).WCC] :
    marginalContribVec F v i =
      v (F.closedSuccessorsFinset i) -
        ∑ W : (F.induce (F.strictSuccessorsFinset i : Set N)).WCC,
          v (W.finset.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [marginalContribVec_def, ← Finset.sum_coe_sort (F.outNeighborsFinset i)]
  congr 1
  refine Fintype.sum_equiv (hF.outNeighborEquivStrictSuccessorsWCC i) _ _ fun c ↦ ?_
  rw [hF.map_wcc_finset_outNeighborEquivStrictSuccessorsWCC i c]

/-- Summing `marginalContribVec F v u` over the closed successors of `r` in an out-forest `F`
telescopes to `v (F.closedSuccessorsFinset r)`. -/
theorem sum_closedSuccessorsFinset_marginalContribVec {F : Digraph N} (hF : F.IsOutForest)
    (v : TuGame N ℝ) (r : N) :
    ∑ u ∈ F.closedSuccessorsFinset r, marginalContribVec F v u =
      v (F.closedSuccessorsFinset r) := by
  simpa only [marginalContribVec_def] using
    hF.sum_sub_sum_outNeighbor_eq (fun u ↦ v (F.closedSuccessorsFinset u)) r

/-- Summing `marginalContribVec F v i` over all agents `i : N` in an out-forest `F` equals the
sum of `v (F.closedSuccessorsFinset r)` over all sources `r ∈ F.sourceFinset`. -/
theorem sum_marginalContribVec_eq_sum_sourceFinset {F : Digraph N} (hF : F.IsOutForest)
    (v : TuGame N ℝ) :
    ∑ i : N, marginalContribVec F v i =
      ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) := by
  simpa only [marginalContribVec_def] using
    hF.sum_sub_sum_outNeighbor_univ_eq (fun u ↦ v (F.closedSuccessorsFinset u))

end MarginalContribVec

section AverageForest

variable {N : Type*} [Fintype N]

/-- The Average Forest (AF) leadership measure of agent `i` in digraph `D` and TU game `v`: the
uniform average of `marginalContribVec F v i` over all maximal spanning out-forests `F` of `D`. -/
noncomputable def averageForest (D : Digraph N) (v : TuGame N ℝ) (i : N) : ℝ :=
  (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
    ∑ F ∈ D.maximalSpanningOutForestFinset, marginalContribVec F v i

/-- Definitional unfolding of `averageForest`. -/
theorem averageForest_def (D : Digraph N) (v : TuGame N ℝ) (i : N) :
    averageForest D v i =
      (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, marginalContribVec F v i :=
  rfl

/-- Average Forest leadership measure of an organisational situation `S` at agent `i`. -/
noncomputable def OrgSituation.averageForest (S : OrgSituation N) (i : N) : ℝ :=
  Papers.arxiv_2508_00181.averageForest S.digraph S.game i

/-- Definitional unfolding of `OrgSituation.averageForest`. -/
theorem OrgSituation.averageForest_def (S : OrgSituation N) (i : N) :
    S.averageForest i = Papers.arxiv_2508_00181.averageForest S.digraph S.game i :=
  rfl

/-- Division form of `averageForest`. -/
theorem averageForest_eq_sum_div (D : Digraph N) (v : TuGame N ℝ) (i : N) :
    averageForest D v i =
      (∑ F ∈ D.maximalSpanningOutForestFinset, marginalContribVec F v i) /
        D.maximalSpanningOutForestFinset.card := by
  rw [averageForest_def, inv_mul_eq_div]

/-- The Average Forest measure vanishes for the zero TU game. -/
@[simp] theorem averageForest_zero (D : Digraph N) (i : N) :
    averageForest D (0 : TuGame N ℝ) i = 0 := by
  simp [averageForest_def]

/-- The Average Forest measure distributes over addition of TU games. -/
@[simp] theorem averageForest_add (D : Digraph N) (v w : TuGame N ℝ) (i : N) :
    averageForest D (v + w) i = averageForest D v i + averageForest D w i := by
  simp [averageForest_def, Finset.sum_add_distrib, mul_add]

/-- The Average Forest measure commutes with negation of TU games. -/
@[simp] theorem averageForest_neg (D : Digraph N) (v : TuGame N ℝ) (i : N) :
    averageForest D (-v) i = -averageForest D v i := by
  simp [averageForest_def, Finset.sum_neg_distrib]

/-- The Average Forest measure distributes over subtraction of TU games. -/
@[simp] theorem averageForest_sub (D : Digraph N) (v w : TuGame N ℝ) (i : N) :
    averageForest D (v - w) i = averageForest D v i - averageForest D w i := by
  simp [averageForest_def, Finset.sum_sub_distrib, mul_sub]

/-- The Average Forest measure commutes with scalar multiplication of TU games. -/
@[simp] theorem averageForest_smul (D : Digraph N) (a : ℝ) (v : TuGame N ℝ) (i : N) :
    averageForest D (a • v) i = a * averageForest D v i := by
  simp only [averageForest_def, marginalContribVec_smul, ← Finset.mul_sum]
  ring

/-- Linearity of `averageForest` under arbitrary real linear combinations `a • v + b • w`. -/
theorem averageForest_smul_add_smul (D : Digraph N) (a b : ℝ) (v w : TuGame N ℝ) (i : N) :
    averageForest D (a • v + b • w) i =
      a * averageForest D v i + b * averageForest D w i := by
  simp

/-- When `F` is itself an out-forest, `averageForest F v i` coincides with
`marginalContribVec F v i`. -/
theorem averageForest_of_isOutForest {F : Digraph N} (hF : F.IsOutForest) (v : TuGame N ℝ)
    (i : N) :
    averageForest F v i = marginalContribVec F v i := by
  rw [averageForest_def, hF.maximalSpanningOutForestFinset_eq_singleton,
    Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]

end AverageForest

section Productivity

variable {N : Type*} [Fintype N]

/-- Organisational productivity of a digraph `D` under TU game `v`: the uniform average over all
maximal spanning out-forests `F ∈ D.maximalSpanningOutForestFinset` of the sum of component
worths `∑ W : F.WCC, v W.finset`. -/
noncomputable def productivity (D : Digraph N) (v : TuGame N ℝ) : ℝ :=
  let _ : ∀ F : Digraph N, Fintype F.WCC := fun _ ↦ Fintype.ofFinite _
  (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
    ∑ F ∈ D.maximalSpanningOutForestFinset, ∑ W : F.WCC, v W.finset

/-- Definitional unfolding of `productivity`. -/
theorem productivity_def (D : Digraph N) (v : TuGame N ℝ) :
    productivity D v =
      let _ : ∀ F : Digraph N, Fintype F.WCC := fun _ ↦ Fintype.ofFinite _
      (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, ∑ W : F.WCC, v W.finset :=
  rfl

/-- Productivity of an organisational situation `S`. -/
noncomputable def OrgSituation.productivity (S : OrgSituation N) : ℝ :=
  Papers.arxiv_2508_00181.productivity S.digraph S.game

/-- Definitional unfolding of `OrgSituation.productivity`. -/
theorem OrgSituation.productivity_def (S : OrgSituation N) :
    S.productivity = Papers.arxiv_2508_00181.productivity S.digraph S.game :=
  rfl

/-- Source-sum expression for `productivity` on a finite digraph `D`: each maximal spanning
out-forest's component sum equals the sum over its source vertices `r ∈ F.sourceFinset` of
`v (F.closedSuccessorsFinset r)`. -/
theorem productivity_eq_avg_sum_sourceFinset (D : Digraph N) (v : TuGame N ℝ) :
    productivity D v =
      (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset,
          ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) := by
  rw [productivity_def]
  exact congrArg ((D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun F hF ↦ by
      let _ : Fintype F.WCC := Fintype.ofFinite _
      have hout := (mem_maximalSpanningOutForestFinset.mp hF).isOutForest
      exact hout.sum_wcc_finset_eq_sum_sourceFinset v)

/-- Productivity vanishes for the zero TU game. -/
@[simp] theorem productivity_zero (D : Digraph N) :
    productivity D (0 : TuGame N ℝ) = 0 := by
  simp [productivity_def]

/-- Productivity is additive in the TU game. -/
theorem productivity_add (D : Digraph N) (v w : TuGame N ℝ) :
    productivity D (v + w) = productivity D v + productivity D w := by
  simp [productivity_def, TuGame.add_apply, Finset.sum_add_distrib, mul_add]

/-- Productivity commutes with negation of the TU game. -/
theorem productivity_neg (D : Digraph N) (v : TuGame N ℝ) :
    productivity D (-v) = -productivity D v := by
  simp [productivity_def, TuGame.neg_apply, Finset.sum_neg_distrib]

/-- Productivity distributes over subtraction of TU games. -/
theorem productivity_sub (D : Digraph N) (v w : TuGame N ℝ) :
    productivity D (v - w) = productivity D v - productivity D w := by
  simp [productivity_def, TuGame.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Productivity commutes with scalar multiplication of the TU game. -/
theorem productivity_smul (D : Digraph N) (a : ℝ) (v : TuGame N ℝ) :
    productivity D (a • v) = a * productivity D v := by
  simp only [productivity_def, TuGame.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

end Productivity

section MeasurePredicates

section GeneralPredicates

variable {N : Type*}

/-- A leadership measure `ξ` is linear if for every acyclic digraph `D`, every pair of TU games
`v, w`, and all scalars `a, b : ℝ`, `ξ D (a • v + b • w) i = a * ξ D v i + b * ξ D w i`. -/
def IsLinearMeasure (ξ : Digraph N → TuGame N ℝ → N → ℝ) : Prop :=
  ∀ D : Digraph N, D.IsAcyclic →
    ∀ (v w : TuGame N ℝ) (a b : ℝ) (i : N),
      ξ D (a • v + b • w) i = a * ξ D v i + b * ξ D w i

/-- Definitional unfolding of `IsLinearMeasure`. -/
theorem isLinearMeasure_def (ξ : Digraph N → TuGame N ℝ → N → ℝ) :
    IsLinearMeasure ξ =
      (∀ D : Digraph N, D.IsAcyclic →
        ∀ (v w : TuGame N ℝ) (a b : ℝ) (i : N),
          ξ D (a • v + b • w) i = a * ξ D v i + b * ξ D w i) :=
  rfl

/-- Logical characterization of `IsLinearMeasure`. -/
@[grind =] theorem isLinearMeasure_iff {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsLinearMeasure ξ ↔
      ∀ D : Digraph N, D.IsAcyclic →
        ∀ (v w : TuGame N ℝ) (a b : ℝ) (i : N),
          ξ D (a • v + b • w) i = a * ξ D v i + b * ξ D w i :=
  .rfl

/-- A leadership measure `ξ` is coalitionally monotonic (CM) if increasing the worth of a single
coalition `T` (keeping all other coalitions fixed) does not decrease the payoff of any `i ∈ T`. -/
def IsCoalitionallyMonotonic (ξ : Digraph N → TuGame N ℝ → N → ℝ) : Prop :=
  ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
    ∀ (T : Finset N) (i : N), i ∈ T →
      (∀ Q : Finset N, Q ≠ T → S₁.game Q = S₂.game Q) →
      S₁.game T < S₂.game T →
      ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i

/-- Definitional unfolding of `IsCoalitionallyMonotonic`. -/
theorem isCoalitionallyMonotonic_def (ξ : Digraph N → TuGame N ℝ → N → ℝ) :
    IsCoalitionallyMonotonic ξ =
      (∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
        ∀ (T : Finset N) (i : N), i ∈ T →
          (∀ Q : Finset N, Q ≠ T → S₁.game Q = S₂.game Q) →
          S₁.game T < S₂.game T →
          ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i) :=
  rfl

/-- Logical characterization of `IsCoalitionallyMonotonic`. -/
@[grind =] theorem isCoalitionallyMonotonic_iff {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsCoalitionallyMonotonic ξ ↔
      ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
        ∀ (T : Finset N) (i : N), i ∈ T →
          (∀ Q : Finset N, Q ≠ T → S₁.game Q = S₂.game Q) →
          S₁.game T < S₂.game T →
          ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i :=
  .rfl

/-- A leadership measure `ξ` is strongly monotonic (SM) if whenever agent `i`'s marginal
contributions weakly increase from `S₁.game` to `S₂.game` on all coalitions excluding `i` (with
the same digraph), `ξ` weakly increases at `i`. -/
def IsStronglyMonotonic (ξ : Digraph N → TuGame N ℝ → N → ℝ) : Prop :=
  let _ := Classical.decEq N
  ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
    ∀ i : N,
      (∀ T : Finset N, i ∉ T → S₁.game.marginalContrib i T ≤ S₂.game.marginalContrib i T) →
      ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i

/-- Definitional unfolding of `IsStronglyMonotonic`. -/
theorem isStronglyMonotonic_def (ξ : Digraph N → TuGame N ℝ → N → ℝ) :
    IsStronglyMonotonic ξ =
      (let _ := Classical.decEq N
      ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
        ∀ i : N,
          (∀ T : Finset N, i ∉ T → S₁.game.marginalContrib i T ≤ S₂.game.marginalContrib i T) →
          ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i) :=
  rfl

/-- Logical characterization of `IsStronglyMonotonic`. -/
@[grind =] theorem isStronglyMonotonic_iff {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsStronglyMonotonic ξ ↔
      let _ := Classical.decEq N
      ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
        ∀ i : N,
          (∀ T : Finset N, i ∉ T → S₁.game.marginalContrib i T ≤ S₂.game.marginalContrib i T) →
          ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i :=
  .rfl

/-- Characterization of `IsStronglyMonotonic` with respect to an arbitrary `[DecidableEq N]`. -/
theorem isStronglyMonotonic_iff_of_decidableEq [DecidableEq N]
    {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsStronglyMonotonic ξ ↔
      ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
        ∀ i : N,
          (∀ T : Finset N, i ∉ T → S₁.game.marginalContrib i T ≤ S₂.game.marginalContrib i T) →
          ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i := by
  rw [isStronglyMonotonic_iff]
  dsimp only
  constructor
  · intro h S₁ S₂ hD i hi
    refine h S₁ S₂ hD i fun T hT ↦ ?_
    convert hi T hT
  · intro h S₁ S₂ hD i hi
    refine h S₁ S₂ hD i fun T hT ↦ ?_
    convert hi T hT

/-- A leadership measure `ξ` is individually monotonic (IM) if whenever `S₁.game` and `S₂.game`
agree on all coalitions excluding `i` and `S₁.game (insert i T) ≤ S₂.game (insert i T)` for all
`T` excluding `i` (with the same digraph), `ξ` weakly increases at `i`. -/
def IsIndividuallyMonotonic (ξ : Digraph N → TuGame N ℝ → N → ℝ) : Prop :=
  let _ := Classical.decEq N
  ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
    ∀ i : N,
      (∀ T : Finset N, i ∉ T → S₁.game T = S₂.game T) →
      (∀ T : Finset N, i ∉ T → S₁.game (insert i T) ≤ S₂.game (insert i T)) →
      ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i

/-- Definitional unfolding of `IsIndividuallyMonotonic`. -/
theorem isIndividuallyMonotonic_def (ξ : Digraph N → TuGame N ℝ → N → ℝ) :
    IsIndividuallyMonotonic ξ =
      (let _ := Classical.decEq N
      ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
        ∀ i : N,
          (∀ T : Finset N, i ∉ T → S₁.game T = S₂.game T) →
          (∀ T : Finset N, i ∉ T → S₁.game (insert i T) ≤ S₂.game (insert i T)) →
          ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i) :=
  rfl

/-- Logical characterization of `IsIndividuallyMonotonic`. -/
@[grind =] theorem isIndividuallyMonotonic_iff {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsIndividuallyMonotonic ξ ↔
      let _ := Classical.decEq N
      ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
        ∀ i : N,
          (∀ T : Finset N, i ∉ T → S₁.game T = S₂.game T) →
          (∀ T : Finset N, i ∉ T → S₁.game (insert i T) ≤ S₂.game (insert i T)) →
          ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i :=
  .rfl

/-- Characterization of `IsIndividuallyMonotonic` with respect to an arbitrary
`[DecidableEq N]`. -/
theorem isIndividuallyMonotonic_iff_of_decidableEq [DecidableEq N]
    {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsIndividuallyMonotonic ξ ↔
      ∀ (S₁ S₂ : OrgSituation N), S₁.digraph = S₂.digraph →
        ∀ i : N,
          (∀ T : Finset N, i ∉ T → S₁.game T = S₂.game T) →
          (∀ T : Finset N, i ∉ T → S₁.game (insert i T) ≤ S₂.game (insert i T)) →
          ξ S₁.digraph S₁.game i ≤ ξ S₂.digraph S₂.game i := by
  rw [isIndividuallyMonotonic_iff]
  dsimp only
  constructor
  · intro h S₁ S₂ hD i heq hle
    refine h S₁ S₂ hD i (fun T hT ↦ heq T hT) fun T hT ↦ ?_
    convert hle T hT
  · intro h S₁ S₂ hD i heq hle
    refine h S₁ S₂ hD i (fun T hT ↦ heq T hT) fun T hT ↦ ?_
    convert hle T hT

end GeneralPredicates

section FinitePredicates

variable {N : Type*} [Fintype N]

/-- Agent `i` is an organisational-situation dummy player for `(D, v)` if `i`'s marginal
contribution equals `v {i}` in every maximal spanning out-forest of `D`. -/
def IsOrgDummyPlayer (D : Digraph N) (v : TuGame N ℝ) (i : N) : Prop :=
  ∀ F ∈ D.maximalSpanningOutForestFinset, marginalContribVec F v i = v {i}

/-- Definitional unfolding of `IsOrgDummyPlayer`. -/
theorem isOrgDummyPlayer_def (D : Digraph N) (v : TuGame N ℝ) (i : N) :
    IsOrgDummyPlayer D v i =
      (∀ F ∈ D.maximalSpanningOutForestFinset, marginalContribVec F v i = v {i}) :=
  rfl

/-- Logical characterization of `IsOrgDummyPlayer`. -/
@[grind =] theorem isOrgDummyPlayer_iff {D : Digraph N} {v : TuGame N ℝ} {i : N} :
    IsOrgDummyPlayer D v i ↔
      ∀ F ∈ D.maximalSpanningOutForestFinset, marginalContribVec F v i = v {i} :=
  .rfl

/-- A leadership measure `ξ` satisfies the organisational-situation dummy-player property if it
assigns `S.game {i}` to every organisational-situation dummy player `i` in `S`. -/
def IsOrgDummyProperty (ξ : Digraph N → TuGame N ℝ → N → ℝ) : Prop :=
  ∀ (S : OrgSituation N) (i : N),
    IsOrgDummyPlayer S.digraph S.game i → ξ S.digraph S.game i = S.game {i}

/-- Definitional unfolding of `IsOrgDummyProperty`. -/
theorem isOrgDummyProperty_def (ξ : Digraph N → TuGame N ℝ → N → ℝ) :
    IsOrgDummyProperty ξ =
      (∀ (S : OrgSituation N) (i : N),
        IsOrgDummyPlayer S.digraph S.game i → ξ S.digraph S.game i = S.game {i}) :=
  rfl

/-- Logical characterization of `IsOrgDummyProperty`. -/
@[grind =] theorem isOrgDummyProperty_iff {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsOrgDummyProperty ξ ↔
      ∀ (S : OrgSituation N) (i : N),
        IsOrgDummyPlayer S.digraph S.game i → ξ S.digraph S.game i = S.game {i} :=
  .rfl

/-- A leadership measure `ξ` is component efficient (CE) if for every organisational situation
`S` and every weakly connected component `C : S.digraph.WCC`, `∑ i ∈ C.finset, ξ S.digraph S.game i
= S.game C.finset`. -/
def IsComponentEfficient (ξ : Digraph N → TuGame N ℝ → N → ℝ) : Prop :=
  ∀ (S : OrgSituation N) (C : S.digraph.WCC),
    ∑ i ∈ C.finset, ξ S.digraph S.game i = S.game C.finset

/-- Definitional unfolding of `IsComponentEfficient`. -/
theorem isComponentEfficient_def (ξ : Digraph N → TuGame N ℝ → N → ℝ) :
    IsComponentEfficient ξ =
      (∀ (S : OrgSituation N) (C : S.digraph.WCC),
        ∑ i ∈ C.finset, ξ S.digraph S.game i = S.game C.finset) :=
  rfl

/-- Logical characterization of `IsComponentEfficient`. -/
@[grind =] theorem isComponentEfficient_iff {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsComponentEfficient ξ ↔
      ∀ (S : OrgSituation N) (C : S.digraph.WCC),
        ∑ i ∈ C.finset, ξ S.digraph S.game i = S.game C.finset :=
  .rfl

/-- A leadership measure `ξ` is component feasible if for every organisational situation `S` and
every weakly connected component `C : S.digraph.WCC`, `∑ i ∈ C.finset, ξ S.digraph S.game i ≤
S.game C.finset`. -/
def IsComponentFeasible (ξ : Digraph N → TuGame N ℝ → N → ℝ) : Prop :=
  ∀ (S : OrgSituation N) (C : S.digraph.WCC),
    ∑ i ∈ C.finset, ξ S.digraph S.game i ≤ S.game C.finset

/-- Definitional unfolding of `IsComponentFeasible`. -/
theorem isComponentFeasible_def (ξ : Digraph N → TuGame N ℝ → N → ℝ) :
    IsComponentFeasible ξ =
      (∀ (S : OrgSituation N) (C : S.digraph.WCC),
        ∑ i ∈ C.finset, ξ S.digraph S.game i ≤ S.game C.finset) :=
  rfl

/-- Logical characterization of `IsComponentFeasible`. -/
@[grind =] theorem isComponentFeasible_iff {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsComponentFeasible ξ ↔
      ∀ (S : OrgSituation N) (C : S.digraph.WCC),
        ∑ i ∈ C.finset, ξ S.digraph S.game i ≤ S.game C.finset :=
  .rfl

end FinitePredicates

end MeasurePredicates

end Papers.arxiv_2508_00181
