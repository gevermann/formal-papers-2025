module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, V. Lalitha, "On
   the Service Rate Region of Reed-Muller Codes", arXiv:2501.13105,
   https://arxiv.org/abs/2501.13105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ServiceRate.Region
public import Papers.arxiv_2501_13105.Ordering

/-!
# Service Rate Region, Recovery Hypergraphs, and Linear Programming Bounds

Formalization of Section II (Problem Statement) and the running $\mathrm{RM}(1, 2)$ recovery
hypergraph example of `RM-TIT.tex`, together with induced-subgraph LP duality bounds and
strict-inequality witnesses showing $\nu^*(\Gamma_{\mathbf{G}}) \ne \tau^*(\Gamma')$ in general.

## Main declarations

* `Papers.arxiv_2501_13105.instNeZeroRmDimProblem`: `NeZero (rmDim r m)` instance enabling
  canonical numeral indexing into `Fin (rmDim r m)`.
* `Papers.arxiv_2501_13105.serviceRateRegion_isPolytopeProperties`: nonemptiness, convexity,
  closedness, boundedness, and coordinatewise nonnegativity of `serviceRateRegion G μ` for
  nonnegative capacities `μ`.
* `Papers.arxiv_2501_13105.serviceRateRegion_allRecovery_equiv`,
  `Papers.arxiv_2501_13105.mem_serviceRateRegion_iff_isFracMatching`: equivalence between arbitrary
  and minimal recovery-set allocations, and characterization of the unit-capacity service rate
  region via fractional matchings of `recoveryHypergraph G`.
* `Papers.arxiv_2501_13105.serviceRateRegion_sum_le_matchingNumber`,
  `Papers.arxiv_2501_13105.sum_subset_le_inducedVertexCoverNumber_le_matchingNumber`: global and
  induced-subgraph fractional-matching / fractional-vertex-cover sum bounds for
  `serviceRateRegion G (fun _ ↦ 1)`.
* `Papers.arxiv_2501_13105.rmOneTwo_isMinimalRecoverySet_iff`,
  `Papers.arxiv_2501_13105.rmOneTwoInducedTwoCover`,
  `Papers.arxiv_2501_13105.rmOneTwoInducedTwoCover_isFracVertexCover`,
  `Papers.arxiv_2501_13105.rmOneTwo_coord_le_two`,
  `Papers.arxiv_2501_13105.rmOneTwo_matchingNumber_eq_two`,
  `Papers.arxiv_2501_13105.rmOneTwo_vertexCoverNumber_eq_two`,
  `Papers.arxiv_2501_13105.rmOneTwo_mem_serviceRateRegion_iff`: complete minimal-recovery
  classification, `{2}`-induced fractional vertex cover `![1, 0, 1, 0]`, coordinate bounds,
  matching/cover number `2`, and exact service rate region
  $\{(d_0, d_1, d_2) \ge 0 \mid d_0 + d_1 + d_2 \le 2\}$ for $\mathrm{RM}(1, 2)$.
* `Papers.arxiv_2501_13105.erratum_prop_sum_bound_matchingNumber_ne_inducedVertexCoverNumber`,
  `Papers.arxiv_2501_13105.rmOneThree_inducedZero_vertexCoverNumber_le`,
  `Papers.arxiv_2501_13105.rmOneThree_four_le_matchingNumber`,
  `Papers.arxiv_2501_13105.erratum_prop_sum_bound_nonempty_ne`: empty and nonempty witnesses
  showing $\nu^*(\Gamma_{\mathbf{G}}) \ne \tau^*(\Gamma')$ in general for $I$-induced
  subhypergraphs, on `RM(1, 2)` (`I = ∅`) and `RM(1, 3)` (`I = {0}`), consistent with
  Proposition 2's $\nu^*(\Gamma') = \tau^*(\Gamma')$.

## Source correspondence

* `RM-TIT.tex`:
  - Lemma 1 (Section II): `Papers.arxiv_2501_13105.serviceRateRegion_isPolytopeProperties`.
  - Proposition 1 (Section II): `Papers.arxiv_2501_13105.serviceRateRegion_allRecovery_equiv`,
    `Papers.arxiv_2501_13105.mem_serviceRateRegion_iff_isFracMatching`.
  - Proposition 2 (Section II): `Papers.arxiv_2501_13105.serviceRateRegion_sum_le_matchingNumber`
    and `Papers.arxiv_2501_13105.sum_subset_le_inducedVertexCoverNumber_le_matchingNumber`.
  - Example 1 (Section III) and Figure 4 (Section V):
    `Papers.arxiv_2501_13105.rmOneTwo_isMinimalRecoverySet_iff`,
    `Papers.arxiv_2501_13105.rmOneTwoInducedTwoCover`,
    `Papers.arxiv_2501_13105.rmOneTwoInducedTwoCover_isFracVertexCover`,
    `Papers.arxiv_2501_13105.rmOneTwo_coord_le_two`,
    `Papers.arxiv_2501_13105.rmOneTwo_matchingNumber_eq_two`,
    `Papers.arxiv_2501_13105.rmOneTwo_vertexCoverNumber_eq_two`,
    `Papers.arxiv_2501_13105.rmOneTwo_mem_serviceRateRegion_iff`.
-/

@[expose] public section

open Finset Matrix TauCeti

namespace Papers.arxiv_2501_13105

/-- Positivity-derived `NeZero` instance for `rmDim r m`, enabling numeral indexing into
`Fin (rmDim r m)`. -/
instance instNeZeroRmDimProblem (r m : ℕ) : NeZero (rmDim r m) := ⟨(rmDim_pos r m).ne'⟩

/-! ### 1. Service rate region polytope properties and LP duality bounds -/

section ServiceRateGeneral

variable {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]

/-- The service rate region `serviceRateRegion G μ` is nonempty, convex over `ℝ`, closed,
bounded, and contained in the nonnegative orthant `{d | ∀ j, 0 ≤ d j}` whenever server
capacities satisfy `∀ l, 0 ≤ μ l`. -/
theorem serviceRateRegion_isPolytopeProperties (G : Matrix κ ι F) {μ : ι → ℝ}
    (hμ : ∀ l, 0 ≤ μ l) :
    (serviceRateRegion G μ).Nonempty ∧
      Convex ℝ (serviceRateRegion G μ) ∧
      IsClosed (serviceRateRegion G μ) ∧
      Bornology.IsBounded (serviceRateRegion G μ) ∧
      serviceRateRegion G μ ⊆ {d | ∀ j, 0 ≤ d j} :=
  ⟨nonempty_serviceRateRegion G hμ, convex_serviceRateRegion G μ, isClosed_serviceRateRegion G μ,
    isBounded_serviceRateRegion G μ, fun _ hd j ↦ nonneg_of_mem_serviceRateRegion hd j⟩

/-- Restricting rate allocations to minimal recovery sets leaves the service rate region
unchanged: `allRecoveryServiceRateRegion G μ = serviceRateRegion G μ`. -/
theorem serviceRateRegion_allRecovery_equiv (G : Matrix κ ι F) (μ : ι → ℝ) :
    allRecoveryServiceRateRegion G μ = serviceRateRegion G μ :=
  allRecoveryServiceRateRegion_eq_serviceRateRegion G μ

/-- Under unit server capacities `fun _ ↦ 1`, a demand vector `d : κ → ℝ` lies in
`serviceRateRegion G (fun _ ↦ 1)` if and only if `d = serviceRateVec G w` for a fractional
matching `w` of `recoveryHypergraph G`. -/
theorem mem_serviceRateRegion_iff_isFracMatching {G : Matrix κ ι F} {d : κ → ℝ} :
    d ∈ serviceRateRegion G (fun _ ↦ 1) ↔
      ∃ w : RecoveryEdge G → ℝ,
        (recoveryHypergraph G).IsFracMatching w ∧ serviceRateVec G w = d :=
  mem_serviceRateRegion_one_iff_exists_isFracMatching

/-- Every feasible demand vector `d ∈ serviceRateRegion G (fun _ ↦ 1)` has total sum rate at
most `(recoveryHypergraph G).matchingNumber`, which equals
`(recoveryHypergraph G).vertexCoverNumber` by LP strong duality. -/
theorem serviceRateRegion_sum_le_matchingNumber {G : Matrix κ ι F} {d : κ → ℝ}
    (hd : d ∈ serviceRateRegion G (fun _ ↦ 1)) :
    ∑ j : κ, d j ≤ (recoveryHypergraph G).matchingNumber ∧
      (recoveryHypergraph G).matchingNumber = (recoveryHypergraph G).vertexCoverNumber :=
  ⟨sum_le_matchingNumber_of_mem_serviceRateRegion hd,
    MultiHypergraph.matchingNumber_eq_vertexCoverNumber (recoveryHypergraph_inc_nonempty G)⟩

/-- Induced-subgraph LP bound (Proposition 2): for any symbol subset `I : Finset κ` and any
`d ∈ serviceRateRegion G (fun _ ↦ 1)`, the `I`-restricted sum rate `∑ j ∈ I, d j` is at most
`(inducedRecoveryHypergraph G I).matchingNumber`, which equals
`(inducedRecoveryHypergraph G I).vertexCoverNumber` and is at most
`(recoveryHypergraph G).matchingNumber`. -/
theorem sum_subset_le_inducedVertexCoverNumber_le_matchingNumber {G : Matrix κ ι F} (I : Finset κ)
    {d : κ → ℝ} (hd : d ∈ serviceRateRegion G (fun _ ↦ 1)) :
    ∑ j ∈ I, d j ≤ (inducedRecoveryHypergraph G I).matchingNumber ∧
      (inducedRecoveryHypergraph G I).matchingNumber =
        (inducedRecoveryHypergraph G I).vertexCoverNumber ∧
      (inducedRecoveryHypergraph G I).vertexCoverNumber ≤
        (recoveryHypergraph G).matchingNumber :=
  ⟨sum_subset_le_inducedMatchingNumber_of_mem_serviceRateRegion I hd,
    matchingNumber_inducedRecoveryHypergraph_eq_vertexCoverNumber G I,
    (matchingNumber_inducedRecoveryHypergraph_eq_vertexCoverNumber G I).symm ▸
      matchingNumber_inducedRecoveryHypergraph_le G I⟩

end ServiceRateGeneral

/-! ### 2. Concrete recovery hypergraph and exact SRR of `RM(1, 2)` -/

section RMOneTwoExample

private lemma isMinimalRecoverySet_zmod_two_iff {κ ι : Type*} [DecidableEq κ] [DecidableEq ι]
    {G : Matrix κ ι (ZMod 2)} {j : κ} {R : Finset ι} :
    IsMinimalRecoverySet G j R ↔
      ∑ p ∈ R, G.col p = Pi.single j (1 : ZMod 2) ∧
        ∀ R' ∈ R.ssubsets, ∑ p ∈ R', G.col p ≠ Pi.single j (1 : ZMod 2) := by
  simp only [Finset.mem_ssubsets]
  refine ⟨fun h ↦ ⟨h.sum_col_eq, fun R' hss hsum ↦
      h.not_isRecoverySet_ssubset hss (isRecoverySet_of_sum_col_eq hsum)⟩,
    fun ⟨hsum, hmin⟩ ↦ ⟨isRecoverySet_of_sum_col_eq hsum, fun R' hss hR' ↦ ?_⟩⟩
  obtain ⟨R'', hsub, hsum''⟩ := isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two.mp hR'
  exact hmin R'' (hsub.trans_ssubset hss) hsum''

private lemma rmGenMatrix_one_two_col_eq (p : Fin (2 ^ 2)) :
    (rmGenMatrix 1 2).col p =
      fun j : Fin (rmDim 1 2) ↦
        (Matrix.of ![ ![1, 1, 1, 1], ![0, 0, 1, 1], ![0, 1, 0, 1] ] :
          Matrix (Fin 3) (Fin 4) (ZMod 2)) (Fin.cast rmDim_one_two j) p := by
  ext j
  have h := congrFun (congrFun rmGenMatrix_one_two (Fin.cast rmDim_one_two j)) p
  simpa [Matrix.submatrix_apply] using h

/-- Complete classification of all minimal recovery sets of `rmGenMatrix 1 2`:
`{0}` and `{1, 2, 3}` for symbol `0`; `{0, 2}` and `{1, 3}` for symbol `1`; `{0, 1}` and
`{2, 3}` for symbol `2`. -/
theorem rmOneTwo_isMinimalRecoverySet_iff (j : Fin (rmDim 1 2)) (R : Finset (Fin (2 ^ 2))) :
    IsMinimalRecoverySet (rmGenMatrix 1 2) j R ↔
      (j = 0 ∧ (R = {0} ∨ R = {1, 2, 3})) ∨
        (j = 1 ∧ (R = {0, 2} ∨ R = {1, 3})) ∨
        (j = 2 ∧ (R = {0, 1} ∨ R = {2, 3})) := by
  rw [isMinimalRecoverySet_zmod_two_iff]
  simp only [rmGenMatrix_one_two_col_eq]
  have hall : ∀ (j : Fin (rmDim 1 2)) (R : Finset (Fin 4)),
      (∑ p ∈ R, (fun j : Fin (rmDim 1 2) ↦
          (Matrix.of ![ ![1, 1, 1, 1], ![0, 0, 1, 1], ![0, 1, 0, 1] ] :
            Matrix (Fin 3) (Fin 4) (ZMod 2)) (Fin.cast rmDim_one_two j) p) =
          Pi.single j 1 ∧
        ∀ R' ∈ R.ssubsets,
          ∑ p ∈ R', (fun j : Fin (rmDim 1 2) ↦
            (Matrix.of ![ ![1, 1, 1, 1], ![0, 0, 1, 1], ![0, 1, 0, 1] ] :
              Matrix (Fin 3) (Fin 4) (ZMod 2)) (Fin.cast rmDim_one_two j) p) ≠
            Pi.single j 1) ↔
        (j = 0 ∧ (R = {0} ∨ R = {1, 2, 3})) ∨
          (j = 1 ∧ (R = {0, 2} ∨ R = {1, 3})) ∨
          (j = 2 ∧ (R = {0, 1} ∨ R = {2, 3})) := by decide
  exact hall j R

private def rmOneTwoE0a : RecoveryEdge (rmGenMatrix 1 2) :=
  ⟨(0, {0}), (rmOneTwo_isMinimalRecoverySet_iff 0 {0}).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩

private def rmOneTwoE0b : RecoveryEdge (rmGenMatrix 1 2) :=
  ⟨(0, {1, 2, 3}), (rmOneTwo_isMinimalRecoverySet_iff 0 {1, 2, 3}).mpr
    (Or.inl ⟨rfl, Or.inr rfl⟩)⟩

private def rmOneTwoE1a : RecoveryEdge (rmGenMatrix 1 2) :=
  ⟨(1, {0, 2}), (rmOneTwo_isMinimalRecoverySet_iff 1 {0, 2}).mpr
    (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩

private def rmOneTwoE1b : RecoveryEdge (rmGenMatrix 1 2) :=
  ⟨(1, {1, 3}), (rmOneTwo_isMinimalRecoverySet_iff 1 {1, 3}).mpr
    (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩

private def rmOneTwoE2a : RecoveryEdge (rmGenMatrix 1 2) :=
  ⟨(2, {0, 1}), (rmOneTwo_isMinimalRecoverySet_iff 2 {0, 1}).mpr
    (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))⟩

private def rmOneTwoE2b : RecoveryEdge (rmGenMatrix 1 2) :=
  ⟨(2, {2, 3}), (rmOneTwo_isMinimalRecoverySet_iff 2 {2, 3}).mpr
    (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))⟩

private lemma rmOneTwo_edge_cases (e : RecoveryEdge (rmGenMatrix 1 2)) :
    e = rmOneTwoE0a ∨ e = rmOneTwoE0b ∨ e = rmOneTwoE1a ∨
      e = rmOneTwoE1b ∨ e = rmOneTwoE2a ∨ e = rmOneTwoE2b := by
  have h := (rmOneTwo_isMinimalRecoverySet_iff e.1.1 e.1.2).mp e.2
  rcases h with ⟨hj, hR | hR⟩ | ⟨hj, hR | hR⟩ | ⟨hj, hR | hR⟩
  · left; exact Subtype.ext (Prod.ext hj hR)
  · right; left; exact Subtype.ext (Prod.ext hj hR)
  · right; right; left; exact Subtype.ext (Prod.ext hj hR)
  · right; right; right; left; exact Subtype.ext (Prod.ext hj hR)
  · right; right; right; right; left; exact Subtype.ext (Prod.ext hj hR)
  · right; right; right; right; right; exact Subtype.ext (Prod.ext hj hR)

private def rmOneTwoEdgeFun : Fin 6 → RecoveryEdge (rmGenMatrix 1 2)
  | ⟨0, _⟩ => rmOneTwoE0a
  | ⟨1, _⟩ => rmOneTwoE0b
  | ⟨2, _⟩ => rmOneTwoE1a
  | ⟨3, _⟩ => rmOneTwoE1b
  | ⟨4, _⟩ => rmOneTwoE2a
  | ⟨5, _⟩ => rmOneTwoE2b

private lemma rmOneTwoEdgeFun_inj : Function.Injective rmOneTwoEdgeFun := by
  intro a b hab
  have hpair : (rmOneTwoEdgeFun a).1 = (rmOneTwoEdgeFun b).1 := congrArg Subtype.val hab
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hpair; decide)

private lemma rmOneTwoEdgeFun_surj : Function.Surjective rmOneTwoEdgeFun := fun e ↦ by
  rcases rmOneTwo_edge_cases e with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

private lemma rmOneTwo_sum_filter_edges (P : RecoveryEdge (rmGenMatrix 1 2) → Prop)
    [dP : DecidablePred P] (w : RecoveryEdge (rmGenMatrix 1 2) → ℝ) :
    ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix 1 2)) P dP
        (recoveryHypergraph (rmGenMatrix 1 2)).edges, w e =
      (if P rmOneTwoE0a then w rmOneTwoE0a else 0) +
        (if P rmOneTwoE0b then w rmOneTwoE0b else 0) +
        (if P rmOneTwoE1a then w rmOneTwoE1a else 0) +
        (if P rmOneTwoE1b then w rmOneTwoE1b else 0) +
        (if P rmOneTwoE2a then w rmOneTwoE2a else 0) +
        (if P rmOneTwoE2b then w rmOneTwoE2b else 0) := by
  have hL :
      ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix 1 2)) P dP
          (recoveryHypergraph (rmGenMatrix 1 2)).edges, w e =
        ∑ e ∈ (recoveryHypergraph (rmGenMatrix 1 2)).edges, if P e then w e else 0 := by
    rw [Finset.sum_filter]
  classical
  have hedges : (recoveryHypergraph (rmGenMatrix 1 2)).edges =
      Finset.univ.image rmOneTwoEdgeFun := by
    ext e
    simp only [mem_recoveryHypergraph_edges, Finset.mem_image, Finset.mem_univ, true_and, true_iff]
    exact rmOneTwoEdgeFun_surj e
  rw [hL, hedges, Finset.sum_image (fun x _ y _ h ↦ rmOneTwoEdgeFun_inj h), Fin.sum_univ_six]
  rfl

/-- Explicit fractional vertex cover `![1, 0, 1, 0]` (`w₀ = w₂ = 1`, `w₁ = w₃ = 0`) for the
`{2}`-induced recovery subhypergraph of `rmGenMatrix 1 2`. -/
def rmOneTwoInducedTwoCover : Fin 4 → ℝ := ![1, 0, 1, 0]

/-- Definitional formula for `Papers.arxiv_2501_13105.rmOneTwoInducedTwoCover`. -/
theorem rmOneTwoInducedTwoCover_def : rmOneTwoInducedTwoCover = ![1, 0, 1, 0] := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2501_13105.rmOneTwoInducedTwoCover`. -/
@[simp, grind =] theorem rmOneTwoInducedTwoCover_apply (v : Fin 4) :
    rmOneTwoInducedTwoCover v = (![1, 0, 1, 0] : Fin 4 → ℝ) v := rfl

private lemma rmOneTwo_inducedSingleton_isFracVertexCover (j : Fin (rmDim 1 2))
    (y : Fin 4 → ℝ) (hy0 : ∀ v, 0 ≤ y v)
    (hy_cover : ∀ R : Finset (Fin (2 ^ 2)),
      IsMinimalRecoverySet (rmGenMatrix 1 2) j R → 1 ≤ ∑ v ∈ R, y v) :
    (inducedRecoveryHypergraph (rmGenMatrix 1 2) {j}).IsFracVertexCover y ∧
      (inducedRecoveryHypergraph (rmGenMatrix 1 2) {j}).vertexCoverSize y ≤
        ∑ v : Fin 4, y v := by
  refine ⟨⟨fun v _ ↦ hy0 v, fun e he ↦ ?_⟩, ?_⟩
  · have he_j : e.1.1 = j := by simpa using mem_inducedRecoveryHypergraph_edges_iff.mp he
    rw [inducedRecoveryHypergraph_def,
      MultiHypergraph.induceEdges_inc_of_mem (by rwa [← inducedRecoveryHypergraph_def]),
      recoveryHypergraph_inc]
    exact hy_cover e.1.2 (he_j ▸ e.2)
  · rw [MultiHypergraph.vertexCoverSize_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((recoveryHypergraph (rmGenMatrix 1 2)).isSubhypergraph_induceEdges _).1
      fun v _ _ ↦ hy0 v

/-- `rmOneTwoInducedTwoCover` is a valid fractional vertex cover of
`inducedRecoveryHypergraph (rmGenMatrix 1 2) {2}` with vertex cover size `2`. -/
theorem rmOneTwoInducedTwoCover_isFracVertexCover :
    (inducedRecoveryHypergraph (rmGenMatrix 1 2) {2}).IsFracVertexCover
        rmOneTwoInducedTwoCover ∧
      (inducedRecoveryHypergraph (rmGenMatrix 1 2) {2}).vertexCoverSize
        rmOneTwoInducedTwoCover = 2 := by
  have hy0 : ∀ v : Fin 4, 0 ≤ rmOneTwoInducedTwoCover v := fun v ↦ by
    fin_cases v <;> norm_num [rmOneTwoInducedTwoCover]
  have hcov : ∀ R : Finset (Fin (2 ^ 2)),
      IsMinimalRecoverySet (rmGenMatrix 1 2) 2 R → 1 ≤ ∑ v ∈ R, rmOneTwoInducedTwoCover v := by
    intro R hR
    rw [rmOneTwo_isMinimalRecoverySet_iff] at hR
    rcases hR with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hR2⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · rcases hR2 with rfl | rfl <;> norm_num [rmOneTwoInducedTwoCover]
  have hres := rmOneTwo_inducedSingleton_isFracVertexCover 2 rmOneTwoInducedTwoCover hy0 hcov
  refine ⟨hres.1, le_antisymm ?_ ?_⟩
  · calc (inducedRecoveryHypergraph (rmGenMatrix 1 2) {2}).vertexCoverSize
          rmOneTwoInducedTwoCover
        ≤ ∑ v : Fin 4, rmOneTwoInducedTwoCover v := hres.2
      _ = 2 := by rw [rmOneTwoInducedTwoCover_def, Fin.sum_univ_four]; norm_num
  · have hverts : (inducedRecoveryHypergraph (rmGenMatrix 1 2) {2}).verts = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun v ↦ ?_
      rw [inducedRecoveryHypergraph_def, MultiHypergraph.mem_induceEdges_verts_iff]
      fin_cases v
      · exact ⟨rmOneTwoE2a, mem_recoveryHypergraph_edges _ _, by simp [rmOneTwoE2a],
          by simp [rmOneTwoE2a]⟩
      · exact ⟨rmOneTwoE2a, mem_recoveryHypergraph_edges _ _, by simp [rmOneTwoE2a],
          by simp [rmOneTwoE2a]⟩
      · exact ⟨rmOneTwoE2b, mem_recoveryHypergraph_edges _ _, by simp [rmOneTwoE2b],
          by simp [rmOneTwoE2b]⟩
      · exact ⟨rmOneTwoE2b, mem_recoveryHypergraph_edges _ _, by simp [rmOneTwoE2b],
          by simp [rmOneTwoE2b]⟩
    rw [MultiHypergraph.vertexCoverSize_def, hverts,
      show (∑ v ∈ (Finset.univ : Finset (Fin (2 ^ 2))), rmOneTwoInducedTwoCover v) =
          ∑ v : Fin 4, rmOneTwoInducedTwoCover v from rfl,
      rmOneTwoInducedTwoCover_def, Fin.sum_univ_four]
    norm_num

/-- Coordinate upper bounds `d 2 ≤ 2`, `d 0 ≤ 2`, and `d 1 ≤ 2` for every demand vector
`d ∈ serviceRateRegion (rmGenMatrix 1 2) (fun _ ↦ 1)`, deduced from `{j}`-induced vertex covers.
-/
theorem rmOneTwo_coord_le_two {d : Fin (rmDim 1 2) → ℝ}
    (hd : d ∈ serviceRateRegion (rmGenMatrix 1 2) (fun _ ↦ 1)) :
    d 2 ≤ 2 ∧ d 0 ≤ 2 ∧ d 1 ≤ 2 := by
  have hd2 : d 2 ≤ 2 := by
    have hsum := sum_subset_le_inducedVertexCoverNumber_of_mem_serviceRateRegion {2} hd
    rw [Finset.sum_singleton] at hsum
    exact hsum.trans ((MultiHypergraph.vertexCoverNumber_le_vertexCoverSize
      rmOneTwoInducedTwoCover_isFracVertexCover.1).trans_eq
      rmOneTwoInducedTwoCover_isFracVertexCover.2)
  have hd0 : d 0 ≤ 2 := by
    have hy0 := rmOneTwo_inducedSingleton_isFracVertexCover 0 rmOneTwoInducedTwoCover
      (fun v ↦ by fin_cases v <;> norm_num [rmOneTwoInducedTwoCover]) fun R hR ↦ by
      rw [rmOneTwo_isMinimalRecoverySet_iff] at hR
      rcases hR with ⟨_, hR0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
      · rcases hR0 with rfl | rfl
        · norm_num [rmOneTwoInducedTwoCover]
        · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          norm_num [rmOneTwoInducedTwoCover]
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    have hsum := sum_subset_le_inducedVertexCoverNumber_of_mem_serviceRateRegion {0} hd
    rw [Finset.sum_singleton] at hsum
    exact hsum.trans ((MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy0.1).trans
      (hy0.2.trans_eq (by rw [rmOneTwoInducedTwoCover_def, Fin.sum_univ_four]; norm_num)))
  have hd1 : d 1 ≤ 2 := by
    let y₁ : Fin 4 → ℝ := ![1, 1, 0, 0]
    have hy1 := rmOneTwo_inducedSingleton_isFracVertexCover 1 y₁
      (fun v ↦ by fin_cases v <;> norm_num [y₁]) fun R hR ↦ by
      rw [rmOneTwo_isMinimalRecoverySet_iff] at hR
      rcases hR with ⟨h0, _⟩ | ⟨_, hR1⟩ | ⟨h2, _⟩
      · exact absurd h0 (by decide)
      · rcases hR1 with rfl | rfl <;> norm_num [y₁]
      · exact absurd h2 (by decide)
    have hsum := sum_subset_le_inducedVertexCoverNumber_of_mem_serviceRateRegion {1} hd
    rw [Finset.sum_singleton] at hsum
    exact hsum.trans ((MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy1.1).trans
      (hy1.2.trans_eq (by rw [Fin.sum_univ_four]; norm_num [y₁])))
  exact ⟨hd2, hd0, hd1⟩

/-- The recovery hypergraph of `rmGenMatrix 1 2` has fractional matching number `2`. -/
theorem rmOneTwo_matchingNumber_eq_two :
    (recoveryHypergraph (rmGenMatrix 1 2)).matchingNumber = 2 := by
  classical
  let w : RecoveryEdge (rmGenMatrix 1 2) → ℝ := fun e ↦
    if e = rmOneTwoE0a ∨ e = rmOneTwoE0b then 1 else 0
  have h01 : (0 : Fin (rmDim 1 2)) ≠ 1 := by decide
  have h02 : (0 : Fin (rmDim 1 2)) ≠ 2 := by decide
  have hne_0a : ∀ e ∈ ({rmOneTwoE1a, rmOneTwoE1b, rmOneTwoE2a, rmOneTwoE2b} :
      Finset (RecoveryEdge (rmGenMatrix 1 2))), e ≠ rmOneTwoE0a := by
    intro e he h
    have heq := congrArg (fun x : RecoveryEdge (rmGenMatrix 1 2) ↦ x.1.1) h
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact h01.symm heq
    · exact h01.symm heq
    · exact h02.symm heq
    · exact h02.symm heq
  have hne_0b : ∀ e ∈ ({rmOneTwoE1a, rmOneTwoE1b, rmOneTwoE2a, rmOneTwoE2b} :
      Finset (RecoveryEdge (rmGenMatrix 1 2))), e ≠ rmOneTwoE0b := by
    intro e he h
    have heq := congrArg (fun x : RecoveryEdge (rmGenMatrix 1 2) ↦ x.1.1) h
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact h01.symm heq
    · exact h01.symm heq
    · exact h02.symm heq
    · exact h02.symm heq
  have hw0a : w rmOneTwoE0a = 1 := by simp [w]
  have hw0b : w rmOneTwoE0b = 1 := by simp [w]
  have hw1a : w rmOneTwoE1a = 0 := by simp [w, hne_0a, hne_0b]
  have hw1b : w rmOneTwoE1b = 0 := by simp [w, hne_0a, hne_0b]
  have hw2a : w rmOneTwoE2a = 0 := by simp [w, hne_0a, hne_0b]
  have hw2b : w rmOneTwoE2b = 0 := by simp [w, hne_0a, hne_0b]
  have hw_match : (recoveryHypergraph (rmGenMatrix 1 2)).IsFracMatching w := by
    refine ⟨fun e _ ↦ by dsimp [w]; split_ifs <;> norm_num, fun v _ ↦ ?_⟩
    have hinc : (recoveryHypergraph (rmGenMatrix 1 2)).incEdges v =
        @Finset.filter (RecoveryEdge (rmGenMatrix 1 2)) (fun e ↦ v ∈ e.1.2) (Classical.decPred _)
          (recoveryHypergraph (rmGenMatrix 1 2)).edges := by
      ext e; simp [MultiHypergraph.mem_incEdges_iff, mem_recoveryHypergraph_edges]
    rw [hinc, rmOneTwo_sum_filter_edges, hw0a, hw0b, hw1a, hw1b, hw2a, hw2b]
    fin_cases v <;> simp [rmOneTwoE0a, rmOneTwoE0b, rmOneTwoE1a, rmOneTwoE1b,
      rmOneTwoE2a, rmOneTwoE2b]
  have hw_sz : (recoveryHypergraph (rmGenMatrix 1 2)).matchingSize w = 2 := by
    rw [MultiHypergraph.matchingSize_def]
    have hfilt : (recoveryHypergraph (rmGenMatrix 1 2)).edges =
        @Finset.filter (RecoveryEdge (rmGenMatrix 1 2)) (fun _ ↦ True) (Classical.decPred _)
          (recoveryHypergraph (rmGenMatrix 1 2)).edges := by
      ext e; simp
    rw [hfilt, rmOneTwo_sum_filter_edges, hw0a, hw0b, hw1a, hw1b, hw2a, hw2b]
    norm_num
  have hge : 2 ≤ (recoveryHypergraph (rmGenMatrix 1 2)).matchingNumber :=
    hw_sz ▸ MultiHypergraph.matchingSize_le_matchingNumber (recoveryHypergraph_inc_nonempty _)
      hw_match
  let y : Fin 4 → ℝ := ![1, 0, 0, 1]
  have hy_cover : (recoveryHypergraph (rmGenMatrix 1 2)).IsFracVertexCover y := by
    refine ⟨fun v _ ↦ by fin_cases v <;> norm_num [y], fun e _ ↦ ?_⟩
    rw [recoveryHypergraph_inc]
    rcases rmOneTwo_edge_cases e with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [rmOneTwoE0a, y]
    · simp only [rmOneTwoE0b]
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [y]
    · norm_num [rmOneTwoE1a, y]
    · norm_num [rmOneTwoE1b, y]
    · norm_num [rmOneTwoE2a, y]
    · norm_num [rmOneTwoE2b, y]
  have hy_sz : (recoveryHypergraph (rmGenMatrix 1 2)).vertexCoverSize y = 2 := by
    rw [MultiHypergraph.vertexCoverSize_def, recoveryHypergraph_verts,
      show (∑ v ∈ (Finset.univ : Finset (Fin (2 ^ 2))), y v) = ∑ v : Fin 4, y v from rfl,
      Fin.sum_univ_four]
    norm_num [y]
  have hle : (recoveryHypergraph (rmGenMatrix 1 2)).matchingNumber ≤ 2 := by
    rw [MultiHypergraph.matchingNumber_eq_vertexCoverNumber (recoveryHypergraph_inc_nonempty _),
      ← hy_sz]
    exact MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy_cover
  exact le_antisymm hle hge

/-- The recovery hypergraph of `rmGenMatrix 1 2` has fractional vertex cover number `2`. -/
theorem rmOneTwo_vertexCoverNumber_eq_two :
    (recoveryHypergraph (rmGenMatrix 1 2)).vertexCoverNumber = 2 := by
  rw [← MultiHypergraph.matchingNumber_eq_vertexCoverNumber (recoveryHypergraph_inc_nonempty _)]
  exact rmOneTwo_matchingNumber_eq_two

/-- Exact service rate region of $\mathrm{RM}(1, 2)$ under unit server capacities:
`d ∈ serviceRateRegion (rmGenMatrix 1 2) (fun _ ↦ 1)` if and only if every demand `d j` is
nonnegative and `∑ j, d j ≤ 2`. -/
theorem rmOneTwo_mem_serviceRateRegion_iff {d : Fin (rmDim 1 2) → ℝ} :
    d ∈ serviceRateRegion (rmGenMatrix 1 2) (fun _ ↦ 1) ↔
      (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ 2 := by
  classical
  constructor
  · intro hd
    exact ⟨nonneg_of_mem_serviceRateRegion hd,
      (sum_le_matchingNumber_of_mem_serviceRateRegion hd).trans_eq
        rmOneTwo_matchingNumber_eq_two⟩
  · rintro ⟨hd0, hsum⟩
    let w : RecoveryEdge (rmGenMatrix 1 2) → ℝ := fun e ↦ d e.1.1 / 2
    have h01 : (0 : Fin (rmDim 1 2)) ≠ 1 := by decide
    have h02 : (0 : Fin (rmDim 1 2)) ≠ 2 := by decide
    have h12 : (1 : Fin (rmDim 1 2)) ≠ 2 := by decide
    refine ⟨w, fun e ↦ div_nonneg (hd0 e.1.1) (by norm_num), ?_, fun l ↦ ?_⟩
    · ext j
      rw [serviceRateVec_apply, rmOneTwo_sum_filter_edges]
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      rcases hj_cases with rfl | rfl | rfl <;>
        simp [w, rmOneTwoE0a, rmOneTwoE0b, rmOneTwoE1a, rmOneTwoE1b, rmOneTwoE2a, rmOneTwoE2b,
          h01, h01.symm, h02, h02.symm, h12, h12.symm]
    · have hsum3 : d 0 + d 1 + d 2 ≤ 2 := by
        have huniv : (Finset.univ : Finset (Fin (rmDim 1 2))) = {0, 1, 2} := by decide
        rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hsum
        linarith
      rw [rmOneTwo_sum_filter_edges]
      have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> decide
      rcases hl_cases with rfl | rfl | rfl | rfl <;>
        · simp [w, rmOneTwoE0a, rmOneTwoE0b, rmOneTwoE1a, rmOneTwoE1b, rmOneTwoE2a, rmOneTwoE2b]
          linarith

end RMOneTwoExample

/-! ### 3. Strict-inequality witnesses for the induced-subgraph LP bound -/

section SumBoundWitnesses

private lemma rmGenMatrix_zero_row (r m : ℕ) (p : Fin (2 ^ m)) :
    rmGenMatrix r m ⟨0, rmDim_pos r m⟩ p = 1 := by
  rw [rmGenMatrix_apply_prod, rmRowSubset_zero r m, Finset.prod_empty]

private lemma rmGenMatrix_col_zero (r m : ℕ) :
    (rmGenMatrix r m).col 0 = Pi.single (⟨0, rmDim_pos r m⟩ : Fin (rmDim r m)) (1 : ZMod 2) := by
  ext i
  rw [Matrix.col_apply, rmGenMatrix_apply_prod]
  by_cases hi : i = ⟨0, rmDim_pos r m⟩
  · subst hi
    rw [rmRowSubset_zero r m, Finset.prod_empty, Pi.single_eq_same]
  · have hne : (rmRowSubset r m i).1 ≠ ∅ := fun hemp ↦ hi <|
      (rmRowSubset r m).injective (Subtype.ext (hemp.trans (rmRowSubset_zero r m).symm))
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [Finset.prod_eq_zero hk (by simp), Pi.single_eq_of_ne hi]

/-- Empty-subset witness that `ν*(Γ_G) ≠ τ*(Γ')` in general (explaining why Proposition 2 uses
`ν*(Γ') = τ*(Γ')`): on `RM(1, 2)` with `I = ∅`,
`(recoveryHypergraph (rmGenMatrix 1 2)).matchingNumber = 2` while
`(inducedRecoveryHypergraph (rmGenMatrix 1 2) ∅).vertexCoverNumber = 0`. -/
theorem erratum_prop_sum_bound_matchingNumber_ne_inducedVertexCoverNumber :
    (recoveryHypergraph (rmGenMatrix 1 2)).matchingNumber ≠
      (inducedRecoveryHypergraph (rmGenMatrix 1 2) ∅).vertexCoverNumber := by
  have hcov : (inducedRecoveryHypergraph (rmGenMatrix 1 2) ∅).IsFracVertexCover 0 :=
    ⟨fun _ _ ↦ le_rfl, fun e he ↦ by
      simp only [mem_inducedRecoveryHypergraph_edges_iff, Finset.notMem_empty] at he⟩
  have hsz : (inducedRecoveryHypergraph (rmGenMatrix 1 2) ∅).vertexCoverSize 0 = 0 := by
    simp [MultiHypergraph.vertexCoverSize_def]
  have hvc0 : (inducedRecoveryHypergraph (rmGenMatrix 1 2) ∅).vertexCoverNumber = 0 :=
    le_antisymm (hsz ▸ MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hcov)
      (MultiHypergraph.vertexCoverNumber_nonneg _)
  rw [rmOneTwo_matchingNumber_eq_two, hvc0]
  norm_num

/-- On `RM(1, 3)`, every minimal recovery set for message symbol `0` either contains column `0` or
has cardinality at least `3` (because `{0} ∪ R` supports a nonzero codeword in the dual code
`RM(1, 3)` of minimum weight `4`), giving fractional vertex cover size at most `10 / 3` on
`inducedRecoveryHypergraph (rmGenMatrix 1 3) {0}`. -/
theorem rmOneThree_inducedZero_vertexCoverNumber_le :
    (inducedRecoveryHypergraph (rmGenMatrix 1 3) {0}).vertexCoverNumber ≤ 10 / 3 := by
  classical
  let H' := inducedRecoveryHypergraph (rmGenMatrix 1 3) {0}
  let w : Fin (2 ^ 3) → ℝ := fun p ↦ if p = 0 then 1 else 1 / 3
  have hw_nonneg : ∀ p : Fin (2 ^ 3), 0 ≤ w p := fun p ↦ by
    dsimp [w]; split_ifs <;> norm_num
  have hw_cover : H'.IsFracVertexCover w := by
    refine ⟨fun p _ ↦ hw_nonneg p, fun e he ↦ ?_⟩
    have he' : e ∈ (inducedRecoveryHypergraph (rmGenMatrix 1 3) {0}).edges := he
    dsimp only [H']
    rw [inducedRecoveryHypergraph_def, MultiHypergraph.induceEdges_inc_of_mem
      (by rwa [← inducedRecoveryHypergraph_def]), recoveryHypergraph_inc]
    have he0 : e.1.1 = 0 := by simpa using mem_inducedRecoveryHypergraph_edges_iff.mp he'
    let R : Finset (Fin (2 ^ 3)) := e.1.2
    have hR : IsMinimalRecoverySet (rmGenMatrix 1 3) 0 R := he0 ▸ e.2
    by_cases h0 : (0 : Fin (2 ^ 3)) ∈ R
    · calc (1 : ℝ) = w 0 := by simp [w]
        _ ≤ ∑ p ∈ R, w p := Finset.single_le_sum (fun p _ ↦ hw_nonneg p) h0
    · have hdisj : Disjoint ({0} : Finset (Fin (2 ^ 3))) R :=
        Finset.disjoint_singleton_left.mpr h0
      have heq : ∑ p ∈ ({0} : Finset (Fin (2 ^ 3))), (rmGenMatrix 1 3).col p =
          ∑ p ∈ R, (rmGenMatrix 1 3).col p := by
        rw [Finset.sum_singleton, rmGenMatrix_col_zero, hR.sum_col_eq]
        rfl
      have hmem := union_mem_dual_of_sum_col_eq (r := 1) (m := 3) (by omega) hdisj heq
      have hmem1 : flatIndicator (ZMod 2)
          (rmPointEquiv 3 '' (({0} ∪ R : Finset (Fin (2 ^ 3))) : Set (Fin (2 ^ 3)))) ∈
          reedMullerCode (ZMod 2) (1 : ℤ) 3 := by
        simpa using hmem
      have hne0 : flatIndicator (ZMod 2)
          (rmPointEquiv 3 '' (({0} ∪ R : Finset (Fin (2 ^ 3))) : Set (Fin (2 ^ 3)))) ≠ 0 := by
        intro hz
        have hval := congrFun hz (rmPointEquiv 3 0)
        have hmem_im : rmPointEquiv 3 0 ∈
            rmPointEquiv 3 '' (({0} ∪ R : Finset (Fin (2 ^ 3))) : Set (Fin (2 ^ 3))) :=
          ⟨0, by simp, rfl⟩
        rw [flatIndicator_of_mem hmem_im] at hval
        exact one_ne_zero hval
      have hwt := le_hammingNorm_of_mem_reedMullerCode_zmod_two (r := 1) (m := 3) (by omega)
        hmem1 hne0
      have hnorm : hammingNorm (flatIndicator (ZMod 2)
          (rmPointEquiv 3 '' (({0} ∪ R : Finset (Fin (2 ^ 3))) : Set (Fin (2 ^ 3))))) =
          1 + #R := by
        rw [hammingNorm_flatIndicator, (rmPointEquiv 3).injective.injOn.ncard_image,
          Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      rw [hnorm] at hwt
      have hcardR : 3 ≤ #R := by norm_num at hwt; omega
      have hsumR : ∑ p ∈ R, w p = (#R : ℝ) * (1 / 3) := by
        have hcongr : ∑ p ∈ R, w p = ∑ _p ∈ R, (1 / 3 : ℝ) :=
          Finset.sum_congr rfl fun p hp ↦ by
            have hne : p ≠ 0 := fun h ↦ h0 (h ▸ hp)
            simp [w, hne]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hsumR]
      have hcardR' : (3 : ℝ) ≤ #R := by exact_mod_cast hcardR
      linarith
  have hsz : H'.vertexCoverSize w ≤ 10 / 3 := by
    rw [MultiHypergraph.vertexCoverSize_def]
    calc ∑ p ∈ H'.verts, w p
        ≤ ∑ p ∈ Finset.univ, w p :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((recoveryHypergraph (rmGenMatrix 1 3)).isSubhypergraph_induceEdges _).1
            fun p _ _ ↦ hw_nonneg p
      _ = 10 / 3 := by
        rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ 0)]
        have htail : ∑ p ∈ Finset.univ.erase (0 : Fin (2 ^ 3)), w p =
            ∑ _p ∈ Finset.univ.erase (0 : Fin (2 ^ 3)), (1 / 3 : ℝ) :=
          Finset.sum_congr rfl fun p hp ↦ by simp [w, (Finset.mem_erase.mp hp).1]
        rw [htail, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, Fintype.card_fin]
        norm_num [w]
  exact (MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hw_cover).trans hsz

/-- On `RM(1, 3)`, the four disjoint pairs `{2t, 2t + 1}` (`t ∈ Fin 4`) are minimal recovery sets
for symbol `3`, giving a fractional matching of size `4` in `recoveryHypergraph (rmGenMatrix 1 3)`.
-/
theorem rmOneThree_four_le_matchingNumber :
    (4 : ℝ) ≤ (recoveryHypergraph (rmGenMatrix 1 3)).matchingNumber := by
  classical
  have hdim : rmDim 1 3 = 4 := by decide
  let j₃ : Fin (rmDim 1 3) := ⟨3, by rw [hdim]; omega⟩
  have hj₃_sub : (rmRowSubset 1 3 j₃).1 = {0} := by
    have h := rmRowSubset_last_of_le (r := 1) (m := 3) (ℓ := 1) (by omega) (by omega)
    have hend : rmOrderEnd 3 1 - 1 = 3 := by decide
    have hj_eq : j₃ = ⟨rmOrderEnd 3 1 - 1, Nat.lt_of_lt_of_le
        (Nat.sub_lt (rmOrderEnd_pos 3 1) Nat.one_pos) (rmOrderEnd_le_rmDim (by omega))⟩ :=
      Fin.ext hend.symm
    have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ k.1 < 1) = {0} := by decide
    rw [hj_eq, h, hfilt]
  let a : Fin 4 → Fin (2 ^ 3) := fun t ↦ ⟨2 * t.1, by omega⟩
  let b : Fin 4 → Fin (2 ^ 3) := fun t ↦ ⟨2 * t.1 + 1, by omega⟩
  have hab_ne : ∀ t : Fin 4, a t ≠ b t := fun t h ↦ by
    have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hsum_col : ∀ t : Fin 4,
      ∑ p ∈ ({a t, b t} : Finset (Fin (2 ^ 3))), (rmGenMatrix 1 3).col p = Pi.single j₃ 1 := by
    intro t
    rw [Finset.sum_pair (hab_ne t)]
    ext i
    rw [Pi.add_apply, Matrix.col_apply, Matrix.col_apply, rmGenMatrix_apply_prod,
      rmGenMatrix_apply_prod]
    by_cases hi0 : i = ⟨0, rmDim_pos 1 3⟩
    · subst hi0
      rw [rmRowSubset_zero 1 3, Finset.prod_empty, Pi.single_eq_of_ne]
      · exact CharTwo.add_self_eq_zero 1
      · intro h; simp [Fin.ext_iff, j₃] at h
    · by_cases hi3 : i = j₃
      · subst hi3
        rw [hj₃_sub, Finset.prod_singleton, Finset.prod_singleton, Pi.single_eq_same,
          rmPointEquiv_apply, rmPointEquiv_apply]
        dsimp [a, b]
        simp only [Nat.div_one]
        have ha0 : (((2 * t.1) % 2 : ℕ) : ZMod 2) = 0 := by simp [Nat.mul_mod_right]
        have hb0 : (((2 * t.1 + 1) % 2 : ℕ) : ZMod 2) = 1 := by
          rw [show (2 * t.1 + 1) % 2 = 1 by omega]; rfl
        rw [ha0, hb0, zero_add]
      · have hne0 : (rmRowSubset 1 3 i).1 ≠ ∅ := fun hemp ↦ hi0 <|
          (rmRowSubset 1 3).injective (Subtype.ext (hemp.trans (rmRowSubset_zero 1 3).symm))
        have hle1 : #(rmRowSubset 1 3 i).1 ≤ 1 := rmRowSubset_card_le i
        have hpos1 : 0 < #(rmRowSubset 1 3 i).1 :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (le_antisymm hle1 hpos1)
        have hk0 : k ≠ 0 := fun hk0 ↦ hi3 <|
          (rmRowSubset 1 3).injective (Subtype.ext (hk.trans (by rw [hk0, hj₃_sub])))
        have hk_pos : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hdiv : (a t).1 / 2 ^ k.1 = (b t).1 / 2 ^ k.1 := by
          dsimp [a, b]
          obtain ⟨k', hk'⟩ : ∃ k', k.1 = k' + 1 := ⟨k.1 - 1, by omega⟩
          rw [hk', pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            show (2 * t.1) / 2 = t.1 by omega, show (2 * t.1 + 1) / 2 = t.1 by omega]
        rw [hk, Finset.prod_singleton, Finset.prod_singleton, rmPointEquiv_apply,
          rmPointEquiv_apply, hdiv, Pi.single_eq_of_ne hi3]
        exact CharTwo.add_self_eq_zero _
  have hmin : ∀ t : Fin 4, IsMinimalRecoverySet (rmGenMatrix 1 3) j₃ {a t, b t} := by
    intro t
    refine ⟨isRecoverySet_of_sum_col_eq (hsum_col t), fun R' hss hR' ↦ ?_⟩
    obtain ⟨p, hp⟩ := hR'.nonempty
    have hcard_lt : #R' < 2 := by
      simpa [Finset.card_pair (hab_ne t)] using Finset.card_lt_card hss
    have hcard_pos : 0 < #R' := Finset.card_pos.mpr ⟨p, hp⟩
    have hcard_eq : #R' = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard_eq
    have hsub_sing : R' ⊆ {p} := by
      rw [hq] at hp ⊢
      simp [Finset.mem_singleton.mp hp]
    obtain ⟨c, hc⟩ := isRecoverySet_iff_exists_sum_smul.mp (hR'.mono hsub_sing)
    rw [Finset.sum_singleton] at hc
    have h0 := congrFun hc ⟨0, rmDim_pos 1 3⟩
    have h3 := congrFun hc j₃
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, rmGenMatrix_zero_row, mul_one,
      Pi.single_eq_of_ne (show (⟨0, rmDim_pos 1 3⟩ : Fin (rmDim 1 3)) ≠ j₃ from
        fun h ↦ by simp [Fin.ext_iff, j₃] at h)] at h0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, h0, zero_mul,
      Pi.single_eq_same] at h3
    exact zero_ne_one h3
  let edge : Fin 4 → RecoveryEdge (rmGenMatrix 1 3) := fun t ↦ ⟨(j₃, {a t, b t}), hmin t⟩
  have hedge_inj : Function.Injective edge := fun t₁ t₂ h ↦ by
    have hset : ({a t₁, b t₁} : Finset (Fin (2 ^ 3))) = {a t₂, b t₂} :=
      congrArg (fun e : RecoveryEdge (rmGenMatrix 1 3) ↦ e.1.2) h
    have ha1 : a t₁ ∈ ({a t₂, b t₂} : Finset (Fin (2 ^ 3))) := hset ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha1
    dsimp [a, b] at ha1
    ext; omega
  let S : Finset (RecoveryEdge (rmGenMatrix 1 3)) := Finset.univ.image edge
  let w : RecoveryEdge (rmGenMatrix 1 3) → ℝ := fun e ↦ if e ∈ S then 1 else 0
  have hw_match : (recoveryHypergraph (rmGenMatrix 1 3)).IsFracMatching w := by
    refine ⟨fun e _ ↦ by dsimp [w]; split_ifs <;> norm_num, fun v _ ↦ ?_⟩
    have hsub : (recoveryHypergraph (rmGenMatrix 1 3)).incEdges v ∩ S ⊆
        {edge ⟨v.1 / 2, by omega⟩} := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨hev, heS⟩
      rw [MultiHypergraph.mem_incEdges_iff, recoveryHypergraph_inc] at hev
      rcases Finset.mem_image.mp heS with ⟨t, _, rfl⟩
      have hvt : v ∈ ({a t, b t} : Finset (Fin (2 ^ 3))) := hev.2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hvt
      dsimp [a, b] at hvt
      rw [Finset.mem_singleton]
      congr 1; ext; dsimp; omega
    calc ∑ e ∈ (recoveryHypergraph (rmGenMatrix 1 3)).incEdges v, w e
        = ∑ e ∈ ((recoveryHypergraph (rmGenMatrix 1 3)).incEdges v).filter (· ∈ S), w e +
            ∑ e ∈ ((recoveryHypergraph (rmGenMatrix 1 3)).incEdges v).filter (· ∉ S), w e :=
          (Finset.sum_filter_add_sum_filter_not _ (· ∈ S) w).symm
      _ = ∑ _e ∈ (recoveryHypergraph (rmGenMatrix 1 3)).incEdges v ∩ S, (1 : ℝ) := by
          have hfilt : ((recoveryHypergraph (rmGenMatrix 1 3)).incEdges v).filter (· ∈ S) =
              (recoveryHypergraph (rmGenMatrix 1 3)).incEdges v ∩ S := by ext e; simp
          have hzero : ∑ e ∈ ((recoveryHypergraph (rmGenMatrix 1 3)).incEdges v).filter (· ∉ S),
              w e = 0 := Finset.sum_eq_zero fun e he ↦ by
            simp [w, (Finset.mem_filter.mp he).2]
          rw [hzero, add_zero, hfilt]
          exact Finset.sum_congr rfl fun e he ↦ by simp [w, (Finset.mem_inter.mp he).2]
      _ ≤ ∑ _e ∈ ({edge ⟨v.1 / 2, by omega⟩} : Finset _), (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one
      _ = 1 := by simp
  have hw_sz : (recoveryHypergraph (rmGenMatrix 1 3)).matchingSize w = 4 := by
    rw [MultiHypergraph.matchingSize_def, recoveryHypergraph_edges]
    have hcongr : ∑ e : RecoveryEdge (rmGenMatrix 1 3), w e = ∑ _e ∈ S, (1 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      have h1 : Finset.univ.filter (· ∈ S) = S := by ext e; simp
      have h2 : ∑ e ∈ Finset.univ.filter (· ∉ S), w e = 0 :=
        Finset.sum_eq_zero fun e he ↦ by simp [w, (Finset.mem_filter.mp he).2]
      rw [h1, h2, add_zero]
      exact Finset.sum_congr rfl fun e he ↦ by simp [w, he]
    rw [hcongr, Finset.sum_const, Finset.card_image_of_injective _ hedge_inj,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  exact hw_sz ▸ MultiHypergraph.matchingSize_le_matchingNumber (recoveryHypergraph_inc_nonempty _)
    hw_match

/-- Nonempty-subset witness that `ν*(Γ_G) ≠ τ*(Γ')` in general (consistent with Proposition 2's
`ν*(Γ') = τ*(Γ')`): on `RM(1, 3)` with nonempty `I = {0}`,
`(inducedRecoveryHypergraph (rmGenMatrix 1 3) {0}).vertexCoverNumber ≤ 10 / 3` while
`4 ≤ (recoveryHypergraph (rmGenMatrix 1 3)).matchingNumber`. -/
theorem erratum_prop_sum_bound_nonempty_ne :
    (recoveryHypergraph (rmGenMatrix 1 3)).matchingNumber ≠
      (inducedRecoveryHypergraph (rmGenMatrix 1 3) {0}).vertexCoverNumber := by
  have hle := rmOneThree_inducedZero_vertexCoverNumber_le
  have hge := rmOneThree_four_le_matchingNumber
  linarith

end SumBoundWitnesses

end Papers.arxiv_2501_13105
