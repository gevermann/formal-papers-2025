module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Qin, Ye Xue, Qi Yan, Shutao Zhang,
   Bingsheng Peng, Tsung-Hui Chang, "A Measurement Report Data-Driven Framework for Localized
   Statistical Channel Modeling", arXiv:2509.19342 (v1), https://arxiv.org/abs/2509.19342v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2509_19342.ProblemAndGrid

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# HGNN-Based Semi-Supervised MR Localization

This module formalizes Section IV-A of Qin et al. (`arXiv:2509.19342v1`): `{0, 1}` hypergraph
incidence matrices on canonical edge-indexed multi-hypergraphs (`MultiHypergraph`), multi-cell and
multi-beam RSRP concatenation, missing-beam floor imputation, hybrid Euclidean-cosine beam-space
distance, distance-aware multi-modal hypergraph modeling combining `k`-nearest beam neighbors with
CallID-timestamp neighborhoods as a disjoint-union multiset of hyperedges with block-concatenated
incidence matrix `H = [H₁, H₂]`, four-stage hypergraph convolution and its incidence-matrix operator
expansion, the three-layer HGNN-Loc predictor, and the semi-supervised localization MSE loss.

## Main declarations

- `Papers.arxiv_2509_19342.hypergraphIncidenceMatrix`,
  `Papers.arxiv_2509_19342.sum_edges_hypergraphIncidenceMatrix`,
  `Papers.arxiv_2509_19342.sum_verts_hypergraphIncidenceMatrix`: binary incidence matrix of a
  `MultiHypergraph` and its vertex-degree and hyperedge-cardinality marginals.
- `Papers.arxiv_2509_19342.multiCellBeamVector`,
  `Papers.arxiv_2509_19342.imputeMissingBeams`,
  `Papers.arxiv_2509_19342.beamSpaceDistance`,
  `Papers.arxiv_2509_19342.beamSpaceDistance_comm`,
  `Papers.arxiv_2509_19342.beamSpaceDistance_self`,
  `Papers.arxiv_2509_19342.beamSpaceDistance_nonneg`: serving-and-neighboring cell beam
  concatenation, minimum-floor missing-beam imputation, and weighted Euclidean-cosine distance.
- `Papers.arxiv_2509_19342.IsKNearestBeamEdge`,
  `Papers.arxiv_2509_19342.exists_isKNearestBeamEdge`,
  `Papers.arxiv_2509_19342.mem_self_of_isKNearestBeamEdge`,
  `Papers.arxiv_2509_19342.timeCallHyperedge`,
  `Papers.arxiv_2509_19342.modalityEdgeSet`,
  `Papers.arxiv_2509_19342.singleModalityHypergraph`,
  `Papers.arxiv_2509_19342.mrDistanceHypergraph`,
  `Papers.arxiv_2509_19342.card_edges_mrDistanceHypergraph`,
  `Papers.arxiv_2509_19342.hypergraphIncidenceMatrix_mrDistanceHypergraph_eq_fromCols`:
  multi-modal beam-space and CallID-timestamp hyperedge sets, within-modality set deduplication,
  cross-modality multiset disjoint union, and concatenated `Matrix.fromCols` incidence structure.
- `Papers.arxiv_2509_19342.modalityEdgeWeight`, `Papers.arxiv_2509_19342.hyperedgeMessage`,
  `Papers.arxiv_2509_19342.hyperedgeFeature`, `Papers.arxiv_2509_19342.vertexMessage`,
  `Papers.arxiv_2509_19342.hypergraphConvLayer`,
  `Papers.arxiv_2509_19342.vertexMessage_apply_eq_incidence_sum`,
  `Papers.arxiv_2509_19342.hgnnLocPredict`: learnable `Real.sigmoid` modality weights on general
  `E₁ ⊕ E₂`, four-stage hypergraph convolution, incidence-matrix operator representation, and
  three-layer HGNN-Loc map.
- `Papers.arxiv_2509_19342.semiSupervisedLoss`,
  `Papers.arxiv_2509_19342.hgnnLocLossSolutionSet`,
  `Papers.arxiv_2509_19342.meanDistanceError_sq_le_semiSupervisedLoss`,
  `Papers.arxiv_2509_19342.card_edges_and_degree_fin3Hypergraph`,
  `Papers.arxiv_2509_19342.hypergraphConvLayer_depends_on_unlabeled`,
  `Papers.arxiv_2509_19342.hgnnLocPredict_depends_on_unlabeled`: semi-supervised MSE loss,
  Cauchy-Schwarz bound over `meanDistanceError`, and `Fin 3` within-modality deduplication and
  unlabeled propagation verification.

## Source correspondence

- `main.tex` (`arXiv:2509.19342v1`), Section IV-A
  (`\label{subsec:local}`, lines 212–290):
  - Preliminaries (`\label{eq:consH}`, lines 227–233): `hypergraphIncidenceMatrix`,
    `sum_edges_hypergraphIncidenceMatrix`, `sum_verts_hypergraphIncidenceMatrix`.
  - Distance-aware hypergraph modeling (lines 235–256): `multiCellBeamVector` and
    `imputeMissingBeams` (line 246 & fn. 3), `beamSpaceDistance` (line 244), `IsKNearestBeamEdge`
    (lines 239–242), `timeCallHyperedge` (lines 248–253), `modalityEdgeSet`,
    `singleModalityHypergraph`, `mrDistanceHypergraph`, `card_edges_mrDistanceHypergraph`, and
    `hypergraphIncidenceMatrix_mrDistanceHypergraph_eq_fromCols` (lines 239–256).
  - Hypergraph convolution (`\label{eq:HGNN}`, lines 257–283): `modalityEdgeWeight` (lines 275–280),
    `hyperedgeMessage`, `hyperedgeFeature`, `vertexMessage`, `hypergraphConvLayer`,
    `vertexMessage_apply_eq_incidence_sum`.
  - Semi-supervised learning (lines 285–290): `hgnnLocPredict`, `semiSupervisedLoss`,
    `hgnnLocLossSolutionSet`, `semiSupervisedLoss_congr_on_labeled`,
    `meanDistanceError_sq_le_semiSupervisedLoss`, `card_edges_and_degree_fin3Hypergraph`,
    `hypergraphConvLayer_depends_on_unlabeled`, `hgnnLocPredict_depends_on_unlabeled`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19342

open scoped BigOperators RealInnerProductSpace

/-! ### Hypergraph Incidence Matrix and Degree Marginals -/

/-- Binary `{0, 1}` incidence matrix `H(v, e)` of an edge-indexed `MultiHypergraph V E`, equal to
`1` when `e ∈ H.edges ∧ v ∈ H.inc e` and `0` otherwise. -/
noncomputable def hypergraphIncidenceMatrix {V E : Type*} (H : MultiHypergraph V E) :
    Matrix V E ℝ := by
  classical
  exact fun v e ↦ if e ∈ H.edges ∧ v ∈ H.inc e then 1 else 0

/-- An entry `H(v, e)` equals `1` whenever `v ∈ H.inc e`. -/
theorem hypergraphIncidenceMatrix_apply_of_mem {V E : Type*} {H : MultiHypergraph V E}
    {v : V} {e : E} (hv : v ∈ H.inc e) :
    hypergraphIncidenceMatrix H v e = 1 := by
  classical
  dsimp [hypergraphIncidenceMatrix]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨H.mem_edges_of_mem_inc hv, hv⟩)

/-- An entry `H(v, e)` equals `0` whenever `v ∉ H.inc e`. -/
theorem hypergraphIncidenceMatrix_apply_of_notMem {V E : Type*} {H : MultiHypergraph V E}
    {v : V} {e : E} (hv : v ∉ H.inc e) :
    hypergraphIncidenceMatrix H v e = 0 := by
  classical
  dsimp [hypergraphIncidenceMatrix]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hv h.2)

/-- Every entry of `hypergraphIncidenceMatrix H` lies in `{0, 1}`. -/
theorem hypergraphIncidenceMatrix_apply_eq_zero_or_one {V E : Type*}
    (H : MultiHypergraph V E) (v : V) (e : E) :
    hypergraphIncidenceMatrix H v e = 0 ∨ hypergraphIncidenceMatrix H v e = 1 := by
  by_cases hv : v ∈ H.inc e
  · exact Or.inr (hypergraphIncidenceMatrix_apply_of_mem hv)
  · exact Or.inl (hypergraphIncidenceMatrix_apply_of_notMem hv)

/-- Summing row `v` of `hypergraphIncidenceMatrix H` over `H.edges` recovers `(H.degree v : ℝ)`. -/
theorem sum_edges_hypergraphIncidenceMatrix {V E : Type*} (H : MultiHypergraph V E) (v : V) :
    ∑ e ∈ H.edges, hypergraphIncidenceMatrix H v e = (H.degree v : ℝ) := by
  classical
  have hcongr : ∀ e ∈ H.edges,
      hypergraphIncidenceMatrix H v e = if v ∈ H.inc e then (1 : ℝ) else 0 := fun e _ ↦ by
    by_cases hv : v ∈ H.inc e
    · simp [hypergraphIncidenceMatrix_apply_of_mem hv, hv]
    · simp [hypergraphIncidenceMatrix_apply_of_notMem hv, hv]
  have hfilt : H.edges.filter (fun e ↦ v ∈ H.inc e) = H.incEdges v := by
    ext e
    simp [MultiHypergraph.mem_incEdges_iff]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_boole, hfilt, MultiHypergraph.degree_def]

/-- Summing column `e` of `hypergraphIncidenceMatrix H` over `H.verts` recovers
`((H.inc e).card : ℝ)`. -/
theorem sum_verts_hypergraphIncidenceMatrix {V E : Type*} (H : MultiHypergraph V E) (e : E) :
    ∑ v ∈ H.verts, hypergraphIncidenceMatrix H v e = ((H.inc e).card : ℝ) := by
  classical
  by_cases he : e ∈ H.edges
  · have hcongr : ∀ v ∈ H.verts,
        hypergraphIncidenceMatrix H v e = if v ∈ H.inc e then (1 : ℝ) else 0 := fun v _ ↦ by
      by_cases hv : v ∈ H.inc e
      · simp [hypergraphIncidenceMatrix_apply_of_mem hv, hv]
      · simp [hypergraphIncidenceMatrix_apply_of_notMem hv, hv]
    have hfilt : H.verts.filter (fun v ↦ v ∈ H.inc e) = H.inc e := by
      ext v
      exact ⟨fun hv ↦ (Finset.mem_filter.mp hv).2,
        fun hv ↦ Finset.mem_filter.mpr ⟨H.inc_subset_verts he hv, hv⟩⟩
    rw [Finset.sum_congr rfl hcongr, Finset.sum_boole, hfilt]
  · have hzero : ∀ v ∈ H.verts, hypergraphIncidenceMatrix H v e = 0 := fun v _ ↦ by
      dsimp [hypergraphIncidenceMatrix]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (he h.1)
    rw [Finset.sum_eq_zero hzero, H.inc_eq_empty_of_notMem he, Finset.card_empty, Nat.cast_zero]

/-! ### Multi-Cell Beam Concatenation, Missing-Beam Imputation, and Beam-Space Distance -/

/-- Concatenated multi-cell and multi-beam RSRP vector `r_i = [y_i; y_i^1; …; y_i^Q]` combining the
serving-cell RSRP `yServe` with `Q` neighboring-cell RSRP vectors `yNeigh` (Section IV-A, line 246).
-/
noncomputable def multiCellBeamVector {M Q : ℕ}
    (yServe : EuclideanSpace ℝ (Fin M)) (yNeigh : Fin Q → EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M ⊕ (Fin Q × Fin M)) :=
  WithLp.toLp 2 (Sum.elim (fun m ↦ yServe m) (fun p ↦ yNeigh p.1 p.2))

@[simp]
lemma multiCellBeamVector_inl {M Q : ℕ}
    (yServe : EuclideanSpace ℝ (Fin M)) (yNeigh : Fin Q → EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    multiCellBeamVector yServe yNeigh (Sum.inl m) = yServe m := by
  rfl

@[simp]
lemma multiCellBeamVector_inr {M Q : ℕ}
    (yServe : EuclideanSpace ℝ (Fin M)) (yNeigh : Fin Q → EuclideanSpace ℝ (Fin M))
    (q : Fin Q) (m : Fin M) :
    multiCellBeamVector yServe yNeigh (Sum.inr (q, m)) = yNeigh q m := by
  rfl

/-- Minimum-floor imputation of missing multi-beam RSRP measurements, replacing missing entries
(`valid j = false`) with `rFloor` (e.g., `-140` dBm; Section IV-A, line 246 fn. 3). -/
noncomputable def imputeMissingBeams {ρ : Type*} (rFloor : ℝ) (valid : ρ → Bool) (raw : ρ → ℝ) :
    EuclideanSpace ℝ ρ :=
  WithLp.toLp 2 fun j ↦ if valid j then raw j else rFloor

lemma imputeMissingBeams_def {ρ : Type*} (rFloor : ℝ) (valid : ρ → Bool) (raw : ρ → ℝ) :
    imputeMissingBeams rFloor valid raw =
      WithLp.toLp 2 fun j ↦ if valid j then raw j else rFloor := by
  rfl

@[simp]
lemma imputeMissingBeams_apply {ρ : Type*} (rFloor : ℝ) (valid : ρ → Bool) (raw : ρ → ℝ) (j : ρ) :
    imputeMissingBeams rFloor valid raw j = if valid j then raw j else rFloor := by
  rfl

/-- Weighted Euclidean and cosine beam-space distance
`γ ‖r₁ - r₂‖₂ + (1 - γ) (1 - ⟪r₁, r₂⟫ / (‖r₁‖₂ ‖r₂‖₂))` (Section IV-A, line 244). -/
noncomputable def beamSpaceDistance {ρ : Type*} [Fintype ρ]
    (γ : ℝ) (r₁ r₂ : EuclideanSpace ℝ ρ) : ℝ :=
  γ * ‖r₁ - r₂‖ + (1 - γ) * (1 - ⟪r₁, r₂⟫ / (‖r₁‖ * ‖r₂‖))

lemma beamSpaceDistance_def {ρ : Type*} [Fintype ρ] (γ : ℝ) (r₁ r₂ : EuclideanSpace ℝ ρ) :
    beamSpaceDistance γ r₁ r₂ = γ * ‖r₁ - r₂‖ + (1 - γ) * (1 - ⟪r₁, r₂⟫ / (‖r₁‖ * ‖r₂‖)) := by
  rfl

/-- `beamSpaceDistance` is symmetric in its two beam-vector arguments. -/
theorem beamSpaceDistance_comm {ρ : Type*} [Fintype ρ] (γ : ℝ) (r₁ r₂ : EuclideanSpace ℝ ρ) :
    beamSpaceDistance γ r₁ r₂ = beamSpaceDistance γ r₂ r₁ := by
  rw [beamSpaceDistance_def, beamSpaceDistance_def, norm_sub_rev r₁ r₂, real_inner_comm r₂ r₁,
    mul_comm ‖r₁‖ ‖r₂‖]

/-- For every nonzero beam vector `r ≠ 0`, the self-distance `beamSpaceDistance γ r r` vanishes. -/
theorem beamSpaceDistance_self {ρ : Type*} [Fintype ρ] (γ : ℝ) {r : EuclideanSpace ℝ ρ}
    (hr : r ≠ 0) : beamSpaceDistance γ r r = 0 := by
  have hnorm : ‖r‖ * ‖r‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hr) (norm_ne_zero_iff.mpr hr)
  rw [beamSpaceDistance_def, sub_self, norm_zero, mul_zero, zero_add,
    real_inner_self_eq_norm_mul_norm, div_self hnorm, sub_self, mul_zero]

/-- Sharpness of `r ≠ 0` in `beamSpaceDistance_self`: at `r = 0`, division totalization yields
`beamSpaceDistance γ 0 0 = 1 - γ`. -/
theorem beamSpaceDistance_zero_self {ρ : Type*} [Fintype ρ] (γ : ℝ) :
    beamSpaceDistance γ (0 : EuclideanSpace ℝ ρ) 0 = 1 - γ := by
  simp [beamSpaceDistance_def]

private lemma cosine_term_nonneg {ρ : Type*} [Fintype ρ] (r₁ r₂ : EuclideanSpace ℝ ρ) :
    0 ≤ 1 - ⟪r₁, r₂⟫ / (‖r₁‖ * ‖r₂‖) := by
  linarith [div_le_one_of_le₀ (real_inner_le_norm r₁ r₂)
    (mul_nonneg (norm_nonneg r₁) (norm_nonneg r₂))]

/-- For weights `0 ≤ γ ≤ 1`, `beamSpaceDistance γ r₁ r₂` is nonnegative for all `r₁, r₂`. -/
theorem beamSpaceDistance_nonneg {ρ : Type*} [Fintype ρ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (r₁ r₂ : EuclideanSpace ℝ ρ) :
    0 ≤ beamSpaceDistance γ r₁ r₂ := by
  rw [beamSpaceDistance_def]
  exact add_nonneg (mul_nonneg hγ₀ (norm_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hγ₁) (cosine_term_nonneg r₁ r₂))

/-- When `0 < γ ≤ 1`, distinct beam vectors have strictly positive `beamSpaceDistance`. -/
theorem beamSpaceDistance_pos_of_ne {ρ : Type*} [Fintype ρ]
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {r₁ r₂ : EuclideanSpace ℝ ρ} (hne : r₁ ≠ r₂) :
    0 < beamSpaceDistance γ r₁ r₂ := by
  rw [beamSpaceDistance_def]
  linarith [mul_pos hγ₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
    mul_nonneg (sub_nonneg.mpr hγ₁) (cosine_term_nonneg r₁ r₂)]

/-! ### Distance-Aware Multi-Modal Hypergraph Construction -/

/-- Predicate characterizing `S` as a `k`-nearest-neighbor hyperedge around centroid vertex `v`
under `beamSpaceDistance γ`: `|S| = min(k, |V|)` and every `u ∈ S` is at least as close to `v` as
every `w ∉ S`. -/
def IsKNearestBeamEdge {V ρ : Type*} [Fintype V] [Fintype ρ]
    (γ : ℝ) (r : V → EuclideanSpace ℝ ρ) (k : ℕ) (v : V) (S : Finset V) : Prop :=
  S.card = min k (Fintype.card V) ∧
    ∀ u ∈ S, ∀ w, w ∉ S → beamSpaceDistance γ (r v) (r u) ≤ beamSpaceDistance γ (r v) (r w)

@[simp]
lemma isKNearestBeamEdge_iff {V ρ : Type*} [Fintype V] [Fintype ρ]
    {γ : ℝ} {r : V → EuclideanSpace ℝ ρ} {k : ℕ} {v : V} {S : Finset V} :
    IsKNearestBeamEdge γ r k v S ↔
      S.card = min k (Fintype.card V) ∧
        ∀ u ∈ S, ∀ w, w ∉ S →
          beamSpaceDistance γ (r v) (r u) ≤ beamSpaceDistance γ (r v) (r w) := by
  rfl

private lemma exists_finset_card_le_outside {V : Type*} [Fintype V] (d : V → ℝ) :
    ∀ m ≤ Fintype.card V, ∃ S : Finset V, S.card = m ∧ ∀ u ∈ S, ∀ w, w ∉ S → d u ≤ d w
  | 0, _ => ⟨∅, Finset.card_empty, fun _ hu ↦ False.elim (Finset.notMem_empty _ hu)⟩
  | m + 1, hm => by
    classical
    obtain ⟨S, hcard, hord⟩ := exists_finset_card_le_outside d m (Nat.le_of_succ_le hm)
    have hne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle : Fintype.card V ≤ S.card :=
        Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image (Finset.univ \ S) d hne
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hxS, hcard], fun u hu w hw ↦ ?_⟩
    have hwS : w ∉ S := fun hw' ↦ hw (Finset.mem_insert_of_mem hw')
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact hxmin w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩)
    · exact hord u huS w hwS

/-- Every centroid vertex `v` admits a `k`-nearest-neighbor beam-space hyperedge. -/
theorem exists_isKNearestBeamEdge {V ρ : Type*} [Fintype V] [Fintype ρ]
    (γ : ℝ) (r : V → EuclideanSpace ℝ ρ) (k : ℕ) (v : V) :
    ∃ S : Finset V, IsKNearestBeamEdge γ r k v S := by
  obtain ⟨S, hcard, hord⟩ := exists_finset_card_le_outside (fun u ↦ beamSpaceDistance γ (r v) (r u))
    (min k (Fintype.card V)) (min_le_right k (Fintype.card V))
  exact ⟨S, isKNearestBeamEdge_iff.mpr ⟨hcard, hord⟩⟩

/-- When `1 ≤ k`, `r v ≠ 0`, and every other vertex has strictly positive beam-space distance from
`v`, any `k`-nearest-neighbor beam hyperedge around `v` contains the centroid `v` itself. -/
theorem mem_self_of_isKNearestBeamEdge {V ρ : Type*} [Fintype V] [Fintype ρ]
    {γ : ℝ} {r : V → EuclideanSpace ℝ ρ} {k : ℕ} {v : V} {S : Finset V}
    (hk : 1 ≤ k) (hrv : r v ≠ 0)
    (hpos : ∀ u, u ≠ v → 0 < beamSpaceDistance γ (r v) (r u))
    (hS : IsKNearestBeamEdge γ r k v S) : v ∈ S := by
  rw [isKNearestBeamEdge_iff] at hS
  have hv_card : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  by_contra hv
  have hle := hS.2 u hu v hv
  rw [beamSpaceDistance_self γ hrv] at hle
  linarith [hpos u fun h ↦ hv (h ▸ hu)]

/-- Temporal and device-identity hyperedge `N_{time_τ}(v)` grouping MR samples sharing `callId v`
within timestamp interval `τ` (Section IV-A, lines 250–253). -/
noncomputable def timeCallHyperedge {V α : Type*} [Fintype V]
    (callId : V → α) (timestamp : V → ℝ) (τ : ℝ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ callId u = callId v ∧ |timestamp u - timestamp v| ≤ τ

@[simp]
theorem mem_timeCallHyperedge_iff {V α : Type*} [Fintype V]
    {callId : V → α} {timestamp : V → ℝ} {τ : ℝ} {v u : V} :
    u ∈ timeCallHyperedge callId timestamp τ v ↔
      callId u = callId v ∧ |timestamp u - timestamp v| ≤ τ := by
  classical
  dsimp [timeCallHyperedge]
  simp

/-- For `0 ≤ τ`, every vertex `v` belongs to its own `timeCallHyperedge`. -/
theorem mem_timeCallHyperedge_self {V α : Type*} [Fintype V]
    (callId : V → α) (timestamp : V → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (v : V) :
    v ∈ timeCallHyperedge callId timestamp τ v := by
  simp [hτ]

/-- For `0 ≤ τ`, `timeCallHyperedge callId timestamp τ v` is nonempty. -/
theorem nonempty_timeCallHyperedge {V α : Type*} [Fintype V]
    (callId : V → α) (timestamp : V → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (v : V) :
    (timeCallHyperedge callId timestamp τ v).Nonempty :=
  ⟨v, mem_timeCallHyperedge_self callId timestamp hτ v⟩

/-- Deduplicated hyperedge set `{edge v | v ∈ V}` for a single modality (Section IV-A, Eqs. (8) and
(10), lines 239–241 and 250–252). -/
noncomputable def modalityEdgeSet {V : Type*} [Fintype V] (edge : V → Finset V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.image edge

@[simp]
theorem mem_modalityEdgeSet_iff {V : Type*} [Fintype V]
    {edge : V → Finset V} {S : Finset V} :
    S ∈ modalityEdgeSet edge ↔ ∃ u : V, edge u = S := by
  classical
  dsimp [modalityEdgeSet]
  simp

/-- Every centroid vertex's neighborhood `edge u` belongs to the deduplicated set
`modalityEdgeSet edge`. -/
theorem edge_mem_modalityEdgeSet {V : Type*} [Fintype V]
    (edge : V → Finset V) (u : V) : edge u ∈ modalityEdgeSet edge :=
  mem_modalityEdgeSet_iff.mpr ⟨u, rfl⟩

/-- Single-modality hypergraph `(V, E_m)` indexed by the deduplicated hyperedge set
`↥(modalityEdgeSet edge)`, so `hypergraphIncidenceMatrix` has exact column set `E_m` of size
`|E_m|` (Section IV-A, line 255). -/
noncomputable def singleModalityHypergraph {V : Type*} [Fintype V] (edge : V → Finset V) :
    MultiHypergraph V ↥(modalityEdgeSet edge) where
  verts := Finset.univ
  edges := (modalityEdgeSet edge).attach
  inc e := e.1
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_attach _ e))

/-- Distance-aware multi-modal MR hypergraph `(V, E₁ ⊎ E₂)` indexed by
`↥(modalityEdgeSet beamEdge) ⊕ ↥(modalityEdgeSet timeEdge)`, deduplicating identical hyperedges
within each modality while keeping beam-space (`Sum.inl b`) and CallID-timestamp (`Sum.inr t`)
hyperedges as distinct multiset elements even when `b.1 = t.1` (Section IV-A, line 255). -/
noncomputable def mrDistanceHypergraph {V : Type*} [Fintype V] (beamEdge timeEdge : V → Finset V) :
    MultiHypergraph V (↥(modalityEdgeSet beamEdge) ⊕ ↥(modalityEdgeSet timeEdge)) where
  verts := Finset.univ
  edges := ((modalityEdgeSet beamEdge).attach).disjSum ((modalityEdgeSet timeEdge).attach)
  inc := Sum.elim Subtype.val Subtype.val
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := by
    cases e with
    | inl b =>
        exact False.elim (he (Finset.mem_disjSum.mpr (Or.inl ⟨b, Finset.mem_attach _ b, rfl⟩)))
    | inr t =>
        exact False.elim (he (Finset.mem_disjSum.mpr (Or.inr ⟨t, Finset.mem_attach _ t, rfl⟩)))

@[simp]
lemma mrDistanceHypergraph_verts {V : Type*} [Fintype V] (beamEdge timeEdge : V → Finset V) :
    (mrDistanceHypergraph beamEdge timeEdge).verts = Finset.univ := by
  rfl

@[simp]
lemma mrDistanceHypergraph_edges {V : Type*} [Fintype V] (beamEdge timeEdge : V → Finset V) :
    (mrDistanceHypergraph beamEdge timeEdge).edges =
      ((modalityEdgeSet beamEdge).attach).disjSum ((modalityEdgeSet timeEdge).attach) := by
  rfl

@[simp]
lemma mrDistanceHypergraph_inc_inl {V : Type*} [Fintype V]
    (beamEdge timeEdge : V → Finset V) (b : ↥(modalityEdgeSet beamEdge)) :
    (mrDistanceHypergraph beamEdge timeEdge).inc (Sum.inl b) = b.1 := by
  rfl

@[simp]
lemma mrDistanceHypergraph_inc_inr {V : Type*} [Fintype V]
    (beamEdge timeEdge : V → Finset V) (t : ↥(modalityEdgeSet timeEdge)) :
    (mrDistanceHypergraph beamEdge timeEdge).inc (Sum.inr t) = t.1 := by
  rfl

/-- Exact multiset hyperedge cardinality `|E| = |E₁| + |E₂|` of `mrDistanceHypergraph`
(Section IV-A, line 255). -/
theorem card_edges_mrDistanceHypergraph {V : Type*} [Fintype V]
    (beamEdge timeEdge : V → Finset V) :
    (mrDistanceHypergraph beamEdge timeEdge).edges.card =
      (modalityEdgeSet beamEdge).card + (modalityEdgeSet timeEdge).card := by
  rw [mrDistanceHypergraph_edges, Finset.card_disjSum, Finset.card_attach, Finset.card_attach]

/-- Block-concatenated incidence matrix identity `H = [H₁, H₂]` (`Matrix.fromCols`, Section IV-A,
line 255) for `mrDistanceHypergraph` of size `|V| × (|E₁| + |E₂|)`. -/
theorem hypergraphIncidenceMatrix_mrDistanceHypergraph_eq_fromCols {V : Type*} [Fintype V]
    (beamEdge timeEdge : V → Finset V) :
    hypergraphIncidenceMatrix (mrDistanceHypergraph beamEdge timeEdge) =
      Matrix.fromCols (hypergraphIncidenceMatrix (singleModalityHypergraph beamEdge))
        (hypergraphIncidenceMatrix (singleModalityHypergraph timeEdge)) := by
  ext v e
  cases e with
  | inl b =>
      by_cases hv : v ∈ b.1
      · rw [hypergraphIncidenceMatrix_apply_of_mem hv, Matrix.fromCols_apply_inl,
          hypergraphIncidenceMatrix_apply_of_mem hv]
      · rw [hypergraphIncidenceMatrix_apply_of_notMem hv, Matrix.fromCols_apply_inl,
          hypergraphIncidenceMatrix_apply_of_notMem hv]
  | inr t =>
      by_cases hv : v ∈ t.1
      · rw [hypergraphIncidenceMatrix_apply_of_mem hv, Matrix.fromCols_apply_inr,
          hypergraphIncidenceMatrix_apply_of_mem hv]
      · rw [hypergraphIncidenceMatrix_apply_of_notMem hv, Matrix.fromCols_apply_inr,
          hypergraphIncidenceMatrix_apply_of_notMem hv]

/-- Multiset distinctness across modalities: `Sum.inl ⟨beamEdge u, _⟩` and
`Sum.inr ⟨timeEdge u', _⟩` are distinct incident hyperedges in `mrDistanceHypergraph`
(contributing at least `2` to `degree v`) even when `beamEdge u = timeEdge u'`. -/
theorem two_le_degree_mrDistanceHypergraph_of_mem_both {V : Type*} [Fintype V]
    {beamEdge timeEdge : V → Finset V} {v u u' : V}
    (hb : v ∈ beamEdge u) (ht : v ∈ timeEdge u') :
    let e₁ : ↥(modalityEdgeSet beamEdge) ⊕ ↥(modalityEdgeSet timeEdge) :=
      Sum.inl ⟨beamEdge u, edge_mem_modalityEdgeSet beamEdge u⟩
    let e₂ : ↥(modalityEdgeSet beamEdge) ⊕ ↥(modalityEdgeSet timeEdge) :=
      Sum.inr ⟨timeEdge u', edge_mem_modalityEdgeSet timeEdge u'⟩
    e₁ ≠ e₂ ∧ 2 ≤ (mrDistanceHypergraph beamEdge timeEdge).degree v := by
  classical
  dsimp only
  set e₁ : ↥(modalityEdgeSet beamEdge) ⊕ ↥(modalityEdgeSet timeEdge) :=
    Sum.inl ⟨beamEdge u, edge_mem_modalityEdgeSet beamEdge u⟩
  set e₂ : ↥(modalityEdgeSet beamEdge) ⊕ ↥(modalityEdgeSet timeEdge) :=
    Sum.inr ⟨timeEdge u', edge_mem_modalityEdgeSet timeEdge u'⟩
  refine ⟨Sum.inl_ne_inr, ?_⟩
  rw [MultiHypergraph.degree_def]
  have he₁ : e₁ ∈ (mrDistanceHypergraph beamEdge timeEdge).edges :=
    Finset.mem_disjSum.mpr (Or.inl ⟨_, Finset.mem_attach _ _, rfl⟩)
  have he₂ : e₂ ∈ (mrDistanceHypergraph beamEdge timeEdge).edges :=
    Finset.mem_disjSum.mpr (Or.inr ⟨_, Finset.mem_attach _ _, rfl⟩)
  have hsub : ({e₁, e₂} : Finset _) ⊆
      (mrDistanceHypergraph beamEdge timeEdge).incEdges v := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact MultiHypergraph.mem_incEdges_iff.mpr ⟨he₁, hb⟩
    · rw [Finset.mem_singleton.mp he']
      exact MultiHypergraph.mem_incEdges_iff.mpr ⟨he₂, ht⟩
  calc
    2 = ({e₁, e₂} : Finset _).card := by simp [e₁, e₂]
    _ ≤ ((mrDistanceHypergraph beamEdge timeEdge).incEdges v).card := Finset.card_le_card hsub

/-! ### Hypergraph Convolution and Three-Layer HGNN-Loc Predictor -/

/-- Modality-dependent hyperedge weight `w_e`, equal to `Real.sigmoid w₁` on `E₁` hyperedges
(`Sum.inl b`) and `Real.sigmoid w₂` on `E₂` hyperedges (`Sum.inr t`)
(Section IV-A, lines 275–280). -/
noncomputable def modalityEdgeWeight {E₁ E₂ : Type*} (w₁ w₂ : ℝ) : E₁ ⊕ E₂ → ℝ :=
  Sum.elim (fun _ ↦ Real.sigmoid w₁) (fun _ ↦ Real.sigmoid w₂)

lemma modalityEdgeWeight_def {E₁ E₂ : Type*} (w₁ w₂ : ℝ) :
    (modalityEdgeWeight w₁ w₂ : E₁ ⊕ E₂ → ℝ) =
      Sum.elim (fun _ ↦ Real.sigmoid w₁) (fun _ ↦ Real.sigmoid w₂) := by
  rfl

@[simp]
lemma modalityEdgeWeight_inl {E₁ E₂ : Type*} (w₁ w₂ : ℝ) (b : E₁) :
    modalityEdgeWeight w₁ w₂ (Sum.inl b : E₁ ⊕ E₂) = Real.sigmoid w₁ := by
  rfl

@[simp]
lemma modalityEdgeWeight_inr {E₁ E₂ : Type*} (w₁ w₂ : ℝ) (t : E₂) :
    modalityEdgeWeight w₁ w₂ (Sum.inr t : E₁ ⊕ E₂) = Real.sigmoid w₂ := by
  rfl

/-- Every modality hyperedge weight is strictly positive. -/
theorem modalityEdgeWeight_pos {E₁ E₂ : Type*} (w₁ w₂ : ℝ) (e : E₁ ⊕ E₂) :
    0 < modalityEdgeWeight w₁ w₂ e := by
  cases e <;> simp [Real.sigmoid_pos]

/-- Every modality hyperedge weight is strictly less than `1`. -/
theorem modalityEdgeWeight_lt_one {E₁ E₂ : Type*} (w₁ w₂ : ℝ) (e : E₁ ⊕ E₂) :
    modalityEdgeWeight w₁ w₂ e < 1 := by
  cases e <;> simp [Real.sigmoid_lt_one]

/-- Vertex-to-hyperedge message `m_e = |N_v(e)|⁻¹ ∑_{v ∈ N_v(e)} f_v`. -/
noncomputable def hyperedgeMessage {V E : Type*} {d : ℕ}
    (H : MultiHypergraph V E) (f : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    EuclideanSpace ℝ (Fin d) :=
  ((H.inc e).card : ℝ)⁻¹ • ∑ v ∈ H.inc e, f v

lemma hyperedgeMessage_def {V E : Type*} {d : ℕ}
    (H : MultiHypergraph V E) (f : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    hyperedgeMessage H f e = ((H.inc e).card : ℝ)⁻¹ • ∑ v ∈ H.inc e, f v := by
  rfl

/-- Weighted hyperedge feature `f_e = w_e • m_e`. -/
noncomputable def hyperedgeFeature {V E : Type*} {d : ℕ}
    (H : MultiHypergraph V E) (w : E → ℝ) (f : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    EuclideanSpace ℝ (Fin d) :=
  w e • hyperedgeMessage H f e

lemma hyperedgeFeature_def {V E : Type*} {d : ℕ}
    (H : MultiHypergraph V E) (w : E → ℝ) (f : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    hyperedgeFeature H w f e = w e • hyperedgeMessage H f e := by
  rfl

/-- Hyperedge-to-vertex aggregated message `m_v = |N_e(v)|⁻¹ ∑_{e ∈ N_e(v)} f_e`. -/
noncomputable def vertexMessage {V E : Type*} {d : ℕ}
    (H : MultiHypergraph V E) (w : E → ℝ) (f : V → EuclideanSpace ℝ (Fin d)) (v : V) :
    EuclideanSpace ℝ (Fin d) :=
  ((H.incEdges v).card : ℝ)⁻¹ • ∑ e ∈ H.incEdges v, hyperedgeFeature H w f e

lemma vertexMessage_def {V E : Type*} {d : ℕ}
    (H : MultiHypergraph V E) (w : E → ℝ) (f : V → EuclideanSpace ℝ (Fin d)) (v : V) :
    vertexMessage H w f v =
      ((H.incEdges v).card : ℝ)⁻¹ • ∑ e ∈ H.incEdges v, hyperedgeFeature H w f e := by
  rfl

/-- Single hypergraph convolution layer `f_v^{ℓ+1} = σ(Θ^ℓ m_v^ℓ)`. -/
noncomputable def hypergraphConvLayer {V E : Type*} {dIn dOut : ℕ}
    (H : MultiHypergraph V E) (w : E → ℝ) (Θ : Matrix (Fin dOut) (Fin dIn) ℝ) (σ : ℝ → ℝ)
    (f : V → EuclideanSpace ℝ (Fin dIn)) (v : V) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 fun j ↦ σ (Θ.toEuclideanLin (vertexMessage H w f v) j)

lemma hypergraphConvLayer_def {V E : Type*} {dIn dOut : ℕ}
    (H : MultiHypergraph V E) (w : E → ℝ) (Θ : Matrix (Fin dOut) (Fin dIn) ℝ) (σ : ℝ → ℝ)
    (f : V → EuclideanSpace ℝ (Fin dIn)) (v : V) :
    hypergraphConvLayer H w Θ σ f v =
      WithLp.toLp 2 fun j ↦ σ (Θ.toEuclideanLin (vertexMessage H w f v) j) := by
  rfl

@[simp]
lemma hypergraphConvLayer_apply {V E : Type*} {dIn dOut : ℕ}
    (H : MultiHypergraph V E) (w : E → ℝ) (Θ : Matrix (Fin dOut) (Fin dIn) ℝ) (σ : ℝ → ℝ)
    (f : V → EuclideanSpace ℝ (Fin dIn)) (v : V) (j : Fin dOut) :
    hypergraphConvLayer H w Θ σ f v j = σ (Θ.toEuclideanLin (vertexMessage H w f v) j) := by
  rfl

private lemma euclidean_smul_sum_apply {α : Type*} {d : ℕ} (c : ℝ) (s : Finset α)
    (g : α → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (c • ∑ a ∈ s, g a) j = c * ∑ a ∈ s, g a j := by
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

/-- Incidence-matrix operator representation `D_v⁻¹ H W D_e⁻¹ Hᵀ F` of `vertexMessage`. -/
theorem vertexMessage_apply_eq_incidence_sum {V E : Type*} {d : ℕ}
    (H : MultiHypergraph V E) (w : E → ℝ)
    (f : V → EuclideanSpace ℝ (Fin d)) (v : V) (j : Fin d) :
    vertexMessage H w f v j =
      (H.degree v : ℝ)⁻¹ * ∑ e ∈ H.edges,
        hypergraphIncidenceMatrix H v e * w e * ((H.inc e).card : ℝ)⁻¹ *
          ∑ u ∈ H.verts, hypergraphIncidenceMatrix H u e * f u j := by
  classical
  have hinner : ∀ e ∈ H.edges,
      ∑ u ∈ H.verts, hypergraphIncidenceMatrix H u e * f u j = ∑ u ∈ H.inc e, f u j := by
    intro e he
    have hcongr : ∀ u ∈ H.verts,
        hypergraphIncidenceMatrix H u e * f u j = if u ∈ H.inc e then f u j else 0 := fun u _ ↦ by
      by_cases hu : u ∈ H.inc e
      · simp [hypergraphIncidenceMatrix_apply_of_mem hu, hu]
      · simp [hypergraphIncidenceMatrix_apply_of_notMem hu, hu]
    have hfilt : H.verts.filter (fun u ↦ u ∈ H.inc e) = H.inc e := by
      ext u
      exact ⟨fun hu ↦ (Finset.mem_filter.mp hu).2,
        fun hu ↦ Finset.mem_filter.mpr ⟨H.inc_subset_verts he hu, hu⟩⟩
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, hfilt]
  rw [vertexMessage_def, ← MultiHypergraph.degree_def, euclidean_smul_sum_apply]
  congr 1
  have hfe : ∀ e, hyperedgeFeature H w f e j =
      w e * (((H.inc e).card : ℝ)⁻¹ * ∑ u ∈ H.inc e, f u j) := fun e ↦ by
    rw [hyperedgeFeature_def, PiLp.smul_apply, smul_eq_mul, hyperedgeMessage_def,
      euclidean_smul_sum_apply]
  have houter : ∀ e ∈ H.edges,
      hypergraphIncidenceMatrix H v e * w e * ((H.inc e).card : ℝ)⁻¹ *
          (∑ u ∈ H.verts, hypergraphIncidenceMatrix H u e * f u j) =
        if v ∈ H.inc e then hyperedgeFeature H w f e j else 0 := by
    intro e he
    rw [hinner e he, hfe e]
    by_cases hv : v ∈ H.inc e
    · simp [hypergraphIncidenceMatrix_apply_of_mem hv, hv, mul_assoc]
    · simp [hypergraphIncidenceMatrix_apply_of_notMem hv, hv]
  have hfilt : H.edges.filter (fun e ↦ v ∈ H.inc e) = H.incEdges v := by
    ext e
    simp [MultiHypergraph.mem_incEdges_iff]
  rw [Finset.sum_congr rfl houter, ← Finset.sum_filter, hfilt]

/-- Three-layer HGNN-Loc predictor (`L = 4` feature levels `d₀ → d₁ → d₂ → 2`) mapping RSRP
features `r` to predicted 2D coordinates under trainable parameters `(Θ₁, Θ₂, Θ₃, w₁, w₂)` on any
two-modality hypergraph `MultiHypergraph V (E₁ ⊕ E₂)` (Section IV-A, lines 285–286). -/
noncomputable def hgnnLocPredict {V E₁ E₂ : Type*} {d₀ d₁ d₂ : ℕ}
    (H : MultiHypergraph V (E₁ ⊕ E₂)) (Θ₁ : Matrix (Fin d₁) (Fin d₀) ℝ)
    (Θ₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (Θ₃ : Matrix (Fin 2) (Fin d₂) ℝ)
    (w₁ w₂ : ℝ) (σ : ℝ → ℝ) (r : V → EuclideanSpace ℝ (Fin d₀)) :
    V → EuclideanSpace ℝ (Fin 2) :=
  hypergraphConvLayer H (modalityEdgeWeight w₁ w₂) Θ₃ σ
    (hypergraphConvLayer H (modalityEdgeWeight w₁ w₂) Θ₂ σ
      (hypergraphConvLayer H (modalityEdgeWeight w₁ w₂) Θ₁ σ r))

lemma hgnnLocPredict_def {V E₁ E₂ : Type*} {d₀ d₁ d₂ : ℕ}
    (H : MultiHypergraph V (E₁ ⊕ E₂)) (Θ₁ : Matrix (Fin d₁) (Fin d₀) ℝ)
    (Θ₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (Θ₃ : Matrix (Fin 2) (Fin d₂) ℝ)
    (w₁ w₂ : ℝ) (σ : ℝ → ℝ) (r : V → EuclideanSpace ℝ (Fin d₀)) :
    hgnnLocPredict H Θ₁ Θ₂ Θ₃ w₁ w₂ σ r =
      hypergraphConvLayer H (modalityEdgeWeight w₁ w₂) Θ₃ σ
        (hypergraphConvLayer H (modalityEdgeWeight w₁ w₂) Θ₂ σ
          (hypergraphConvLayer H (modalityEdgeWeight w₁ w₂) Θ₁ σ r)) := by
  rfl

/-! ### Semi-Supervised Localization Loss and Unlabeled Message-Passing Verification -/

/-- Semi-supervised localization MSE loss `(1 / |P|) ∑_{i ∈ P} ‖pHat_i - pTrue_i‖₂²` evaluated on
the subset `P` of MR samples with available location labels (Section IV-A, line 287). -/
noncomputable def semiSupervisedLoss {V : Type*} (P : Finset V)
    (pHat pTrue : V → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (P.card : ℝ)⁻¹ * ∑ i ∈ P, ‖pHat i - pTrue i‖ ^ 2

lemma semiSupervisedLoss_def {V : Type*} (P : Finset V)
    (pHat pTrue : V → EuclideanSpace ℝ (Fin 2)) :
    semiSupervisedLoss P pHat pTrue = (P.card : ℝ)⁻¹ * ∑ i ∈ P, ‖pHat i - pTrue i‖ ^ 2 := by
  rfl

/-- Parameter minimizer set for `LOSS(Ξ)` over `(Θ₁, Θ₂, Θ₃, w₁, w₂)` in HGNN-Loc
(Section IV-A, lines 286–289). -/
def hgnnLocLossSolutionSet {V E₁ E₂ : Type*} {d₀ d₁ d₂ : ℕ}
    (H : MultiHypergraph V (E₁ ⊕ E₂)) (σ : ℝ → ℝ)
    (r : V → EuclideanSpace ℝ (Fin d₀)) (P : Finset V)
    (pTrue : V → EuclideanSpace ℝ (Fin 2)) :
    Set (Matrix (Fin d₁) (Fin d₀) ℝ × Matrix (Fin d₂) (Fin d₁) ℝ ×
      Matrix (Fin 2) (Fin d₂) ℝ × ℝ × ℝ) :=
  {ξ | IsMinOn
    (fun q ↦ semiSupervisedLoss P
      (hgnnLocPredict H q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 σ r) pTrue)
    Set.univ ξ}

/-- `semiSupervisedLoss` is always nonnegative. -/
theorem semiSupervisedLoss_nonneg {V : Type*} (P : Finset V)
    (pHat pTrue : V → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ semiSupervisedLoss P pHat pTrue := by
  rw [semiSupervisedLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On a nonempty labeled set `P`, `semiSupervisedLoss` vanishes iff predictions match on `P`. -/
theorem semiSupervisedLoss_eq_zero_iff {V : Type*} {P : Finset V} (hP : P.Nonempty)
    {pHat pTrue : V → EuclideanSpace ℝ (Fin 2)} :
    semiSupervisedLoss P pHat pTrue = 0 ↔ ∀ i ∈ P, pHat i = pTrue i := by
  rw [semiSupervisedLoss_def, mul_eq_zero]
  have hcard : (P.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hP.card_pos.ne')
  simp only [hcard, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- `semiSupervisedLoss P pHat pTrue` depends directly only on predictions `pHat i` at `i ∈ P`. -/
theorem semiSupervisedLoss_congr_on_labeled {V : Type*} {P : Finset V}
    {pHat₁ pHat₂ pTrue : V → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ i ∈ P, pHat₁ i = pHat₂ i) :
    semiSupervisedLoss P pHat₁ pTrue = semiSupervisedLoss P pHat₂ pTrue := by
  rw [semiSupervisedLoss_def, semiSupervisedLoss_def]
  exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by rw [hP i hi])

/-- Cauchy-Schwarz inequality bounding squared `meanDistanceError` by `semiSupervisedLoss`. -/
theorem meanDistanceError_sq_le_semiSupervisedLoss {V : Type*} (P : Finset V)
    (pHat pTrue : V → EuclideanSpace ℝ (Fin 2)) :
    (meanDistanceError P pHat pTrue) ^ 2 ≤ semiSupervisedLoss P pHat pTrue := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [meanDistanceError_def, semiSupervisedLoss_def]
  · rw [meanDistanceError_def, semiSupervisedLoss_def, mul_pow]
    have hcard : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖pHat i - pTrue i‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    calc
      ((P.card : ℝ)⁻¹) ^ 2 * (∑ i ∈ P, ‖pHat i - pTrue i‖) ^ 2
        ≤ ((P.card : ℝ)⁻¹) ^ 2 * ((P.card : ℝ) * ∑ i ∈ P, ‖pHat i - pTrue i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (P.card : ℝ)⁻¹ * ∑ i ∈ P, ‖pHat i - pTrue i‖ ^ 2 := by
          rw [sq, mul_assoc, inv_mul_cancel_left₀ hcard]

private lemma hypergraphConvLayer_zero_of_map_zero {V E : Type*} {dIn dOut : ℕ}
    (H : MultiHypergraph V E) (w : E → ℝ) (Θ : Matrix (Fin dOut) (Fin dIn) ℝ)
    {σ : ℝ → ℝ} (hσ : σ 0 = 0) : hypergraphConvLayer H w Θ σ 0 = 0 := by
  ext v j
  have hvm : vertexMessage H w (0 : V → EuclideanSpace ℝ (Fin dIn)) v = 0 := by
    simp [vertexMessage_def, hyperedgeFeature_def, hyperedgeMessage_def]
  simp [hvm, hσ]

private lemma vertexMessage_pos_of_exists_mem {V E : Type*}
    {H : MultiHypergraph V E} {w : E → ℝ} (hw : ∀ e, 0 < w e)
    {f : V → EuclideanSpace ℝ (Fin 1)} (hf : ∀ u, 0 ≤ f u 0)
    {v u₀ : V} {e₀ : E} (he₀ : e₀ ∈ H.incEdges v) (hu₀ : u₀ ∈ H.inc e₀) (hpos : 0 < f u₀ 0) :
    0 < vertexMessage H w f v 0 := by
  rw [vertexMessage_def, euclidean_smul_sum_apply]
  have hfe : ∀ e, hyperedgeFeature H w f e 0 =
      w e * (((H.inc e).card : ℝ)⁻¹ * ∑ u ∈ H.inc e, f u 0) := fun e ↦ by
    rw [hyperedgeFeature_def, PiLp.smul_apply, smul_eq_mul, hyperedgeMessage_def,
      euclidean_smul_sum_apply]
  simp_rw [hfe]
  have hcard_inc : 0 < ((H.inc e₀).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u₀, hu₀⟩)
  have hcard_edg : 0 < ((H.incEdges v).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e₀, he₀⟩)
  refine mul_pos (inv_pos.mpr hcard_edg) (Finset.sum_pos' (fun e _ ↦ ?_) ⟨e₀, he₀, ?_⟩)
  · exact mul_nonneg (hw e).le
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun u _ ↦ hf u))
  · exact mul_pos (hw e₀) (mul_pos (inv_pos.mpr hcard_inc)
      (Finset.sum_pos' (fun u _ ↦ hf u) ⟨u₀, hu₀, hpos⟩))

private lemma toEuclideanLin_one_fin1 (x : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x 0 = x 0 := by
  change (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x 0 = x 0
  simp

private lemma toEuclideanLin_ones_fin2_fin1 (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 2) :
    (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)).toEuclideanLin x j = x 0 := by
  change (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)).mulVec x j = x 0
  simp [Matrix.mulVec, dotProduct]

/-- Beam-space neighborhood map on `Fin 3` (`{0, 1}` around `0` and `1`, `{1, 2}` around `2`). -/
def fin3BeamEdge (v : Fin 3) : Finset (Fin 3) :=
  if v = 2 then {1, 2} else {0, 1}

/-- Same-CallID temporal neighborhood map on `Fin 3` within `τ = 2`. -/
noncomputable def fin3TimeEdge : Fin 3 → Finset (Fin 3) :=
  timeCallHyperedge (fun _ : Fin 3 ↦ (0 : ℕ)) (fun v : Fin 3 ↦ (v.1 : ℝ)) 2

/-- Concrete `Fin 3` multi-modal hypergraph with `2` deduplicated beam hyperedges (`{0, 1}` and
`{1, 2}`) and `1` deduplicated temporal hyperedge (`{0, 1, 2}`). -/
noncomputable def fin3Hypergraph :
    MultiHypergraph (Fin 3) (↥(modalityEdgeSet fin3BeamEdge) ⊕ ↥(modalityEdgeSet fin3TimeEdge)) :=
  mrDistanceHypergraph fin3BeamEdge fin3TimeEdge

private lemma fin3TimeEdge_eq_univ (u : Fin 3) : fin3TimeEdge u = Finset.univ := by
  ext w
  simp only [fin3TimeEdge, mem_timeCallHyperedge_iff, Finset.mem_univ, iff_true, true_and]
  fin_cases u <;> fin_cases w <;> norm_num

private lemma modalityEdgeSet_fin3BeamEdge :
    modalityEdgeSet fin3BeamEdge = {({0, 1} : Finset (Fin 3)), {1, 2}} := by
  ext S
  rw [mem_modalityEdgeSet_iff]
  constructor
  · rintro ⟨u, rfl⟩
    fin_cases u <;> simp [fin3BeamEdge]
  · intro hS
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · exact ⟨0, by simp [fin3BeamEdge]⟩
    · rw [Finset.mem_singleton.mp hS']
      exact ⟨2, by simp [fin3BeamEdge]⟩

private lemma modalityEdgeSet_fin3TimeEdge :
    modalityEdgeSet fin3TimeEdge = {Finset.univ} := by
  ext S
  rw [mem_modalityEdgeSet_iff, Finset.mem_singleton]
  exact ⟨fun ⟨u, hu⟩ ↦ hu.symm.trans (fin3TimeEdge_eq_univ u),
    fun hS ↦ ⟨0, (fin3TimeEdge_eq_univ 0).trans hS.symm⟩⟩

/-- Within-modality set deduplication on `fin3Hypergraph`: `|E₁| = 2`, `|E₂| = 1`, total hyperedge
count `|E| = 3`, and vertex `0` has exact incident degree `2`. -/
theorem card_edges_and_degree_fin3Hypergraph :
    fin3Hypergraph.edges.card = 3 ∧ fin3Hypergraph.degree 0 = 2 := by
  have hcard_beam : (modalityEdgeSet fin3BeamEdge).card = 2 := by
    rw [modalityEdgeSet_fin3BeamEdge]
    decide
  have hcard_time : (modalityEdgeSet fin3TimeEdge).card = 1 := by
    rw [modalityEdgeSet_fin3TimeEdge]
    decide
  refine ⟨by rw [fin3Hypergraph, card_edges_mrDistanceHypergraph, hcard_beam, hcard_time], ?_⟩
  classical
  let eB : ↥(modalityEdgeSet fin3BeamEdge) ⊕ ↥(modalityEdgeSet fin3TimeEdge) :=
    Sum.inl ⟨fin3BeamEdge 0, edge_mem_modalityEdgeSet fin3BeamEdge 0⟩
  let eT : ↥(modalityEdgeSet fin3BeamEdge) ⊕ ↥(modalityEdgeSet fin3TimeEdge) :=
    Sum.inr ⟨fin3TimeEdge 0, edge_mem_modalityEdgeSet fin3TimeEdge 0⟩
  have hinc : fin3Hypergraph.incEdges 0 = {eB, eT} := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    cases e with
    | inl b =>
        have hb_mem : b.1 ∈ ({({0, 1} : Finset (Fin 3)), {1, 2}} : Finset _) := by
          rw [← modalityEdgeSet_fin3BeamEdge]; exact b.2
        constructor
        · rintro ⟨_, h0⟩
          change (0 : Fin 3) ∈ b.1 at h0
          left
          apply congrArg Sum.inl (Subtype.ext ?_)
          rcases Finset.mem_insert.mp hb_mem with hb01 | hb12
          · exact hb01
          · rw [Finset.mem_singleton.mp hb12] at h0
            exact absurd h0 (by decide)
        · rintro (hbeq | hcontra)
          · rw [hbeq]
            exact ⟨Finset.mem_disjSum.mpr (Or.inl ⟨_, Finset.mem_attach _ _, rfl⟩),
              by decide⟩
          · exact False.elim (Sum.inl_ne_inr hcontra)
    | inr t =>
        have ht_univ : t.1 = Finset.univ :=
          Finset.mem_singleton.mp (by rw [← modalityEdgeSet_fin3TimeEdge]; exact t.2)
        constructor
        · intro _
          right
          exact congrArg Sum.inr (Subtype.ext (ht_univ.trans (fin3TimeEdge_eq_univ 0).symm))
        · rintro (hcontra | hteq)
          · exact False.elim (Sum.inr_ne_inl hcontra)
          · rw [hteq]
            exact ⟨Finset.mem_disjSum.mpr (Or.inr ⟨_, Finset.mem_attach _ _, rfl⟩),
              by simp [fin3Hypergraph, eT, fin3TimeEdge_eq_univ]⟩
  rw [MultiHypergraph.degree_def, hinc, Finset.card_pair Sum.inl_ne_inr]

/-- Input RSRP feature on `Fin 3` nonzero only at the unlabeled vertex `2`. -/
noncomputable def unlabeledOnlyFeature : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  fun v ↦ if v = 2 then WithLp.toLp 2 (fun _ ↦ 1) else 0

/-- Sanity check on `Fin 3`: although vertex `0` has identical input feature in `0` and
`unlabeledOnlyFeature`, `hypergraphConvLayer` differs at `0` via unlabeled message passing. -/
theorem hypergraphConvLayer_depends_on_unlabeled :
    let Θ₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    (0 : Fin 3 → EuclideanSpace ℝ (Fin 1)) 0 = unlabeledOnlyFeature 0 ∧
      hypergraphConvLayer fin3Hypergraph (modalityEdgeWeight 0 0) Θ₁ id 0 0 ≠
        hypergraphConvLayer fin3Hypergraph (modalityEdgeWeight 0 0) Θ₁ id
          unlabeledOnlyFeature 0 := by
  dsimp only
  set Θ₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  refine ⟨by simp [unlabeledOnlyFeature], fun heq ↦ ?_⟩
  have hzero : hypergraphConvLayer fin3Hypergraph (modalityEdgeWeight 0 0) Θ₁ id 0 0 0 = 0 := by
    rw [hypergraphConvLayer_zero_of_map_zero _ _ _ rfl]
    rfl
  let e₀ : ↥(modalityEdgeSet fin3BeamEdge) ⊕ ↥(modalityEdgeSet fin3TimeEdge) :=
    Sum.inr ⟨fin3TimeEdge 0, edge_mem_modalityEdgeSet fin3TimeEdge 0⟩
  have he₀ : e₀ ∈ fin3Hypergraph.incEdges 0 :=
    MultiHypergraph.mem_incEdges_iff.mpr
      ⟨Finset.mem_disjSum.mpr (Or.inr ⟨_, Finset.mem_attach _ _, rfl⟩),
        by simp [fin3Hypergraph, e₀, fin3TimeEdge_eq_univ]⟩
  have hu₀ : (2 : Fin 3) ∈ fin3Hypergraph.inc e₀ := by
    simp [fin3Hypergraph, e₀, fin3TimeEdge_eq_univ]
  have hpos : 0 < vertexMessage fin3Hypergraph (modalityEdgeWeight 0 0) unlabeledOnlyFeature 0 0 :=
    vertexMessage_pos_of_exists_mem (modalityEdgeWeight_pos 0 0)
      (fun u ↦ by by_cases h : u = 2 <;> simp [unlabeledOnlyFeature, h]) he₀ hu₀
      (by simp [unlabeledOnlyFeature])
  have hlhs : hypergraphConvLayer fin3Hypergraph (modalityEdgeWeight 0 0) Θ₁ id
      unlabeledOnlyFeature 0 0 =
        vertexMessage fin3Hypergraph (modalityEdgeWeight 0 0) unlabeledOnlyFeature 0 0 := by
    rw [hypergraphConvLayer_apply, id_eq, toEuclideanLin_one_fin1]
  linarith [congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq]

/-- End-to-end `Fin 3` semi-supervised verification: perturbing only the unlabeled vertex `2 ∉ {0}`
changes both `hgnnLocPredict` at labeled vertex `0` and `semiSupervisedLoss {0}`. -/
theorem hgnnLocPredict_depends_on_unlabeled :
    let Θ₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Θ₃ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let p₀ := hgnnLocPredict fin3Hypergraph Θ₁ Θ₁ Θ₃ 0 0 id 0
    let p₁ := hgnnLocPredict fin3Hypergraph Θ₁ Θ₁ Θ₃ 0 0 id unlabeledOnlyFeature
    (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) ∧ p₀ 0 ≠ p₁ 0 ∧
      semiSupervisedLoss {0} p₀ 0 ≠ semiSupervisedLoss {0} p₁ 0 := by
  dsimp only
  set Θ₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set Θ₃ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hp₀_zero : hgnnLocPredict fin3Hypergraph Θ₁ Θ₁ Θ₃ 0 0 id 0 0 = 0 := by
    rw [hgnnLocPredict_def, hypergraphConvLayer_zero_of_map_zero _ _ _ rfl,
      hypergraphConvLayer_zero_of_map_zero _ _ _ rfl,
      hypergraphConvLayer_zero_of_map_zero _ _ _ rfl]
    rfl
  let e₀ : ↥(modalityEdgeSet fin3BeamEdge) ⊕ ↥(modalityEdgeSet fin3TimeEdge) :=
    Sum.inr ⟨fin3TimeEdge 0, edge_mem_modalityEdgeSet fin3TimeEdge 0⟩
  have he_v : ∀ v : Fin 3, e₀ ∈ fin3Hypergraph.incEdges v := fun v ↦
    MultiHypergraph.mem_incEdges_iff.mpr
      ⟨Finset.mem_disjSum.mpr (Or.inr ⟨_, Finset.mem_attach _ _, rfl⟩),
        by simp [fin3Hypergraph, e₀, fin3TimeEdge_eq_univ]⟩
  have hu₂ : (2 : Fin 3) ∈ fin3Hypergraph.inc e₀ :=
    (MultiHypergraph.mem_incEdges_iff.mp (he_v 2)).2
  set f₁ := hypergraphConvLayer fin3Hypergraph (modalityEdgeWeight 0 0) Θ₁ id unlabeledOnlyFeature
  have hf₁ : ∀ v : Fin 3, 0 < f₁ v 0 := fun v ↦ by
    change 0 <
      hypergraphConvLayer fin3Hypergraph (modalityEdgeWeight 0 0) Θ₁ id unlabeledOnlyFeature v 0
    rw [hypergraphConvLayer_apply, id_eq, toEuclideanLin_one_fin1]
    exact vertexMessage_pos_of_exists_mem (modalityEdgeWeight_pos 0 0)
      (fun u ↦ by by_cases h : u = 2 <;> simp [unlabeledOnlyFeature, h]) (he_v v) hu₂
      (by simp [unlabeledOnlyFeature])
  set f₂ := hypergraphConvLayer fin3Hypergraph (modalityEdgeWeight 0 0) Θ₁ id f₁
  have hf₂ : ∀ v : Fin 3, 0 < f₂ v 0 := fun v ↦ by
    change 0 < hypergraphConvLayer fin3Hypergraph (modalityEdgeWeight 0 0) Θ₁ id f₁ v 0
    rw [hypergraphConvLayer_apply, id_eq, toEuclideanLin_one_fin1]
    exact vertexMessage_pos_of_exists_mem (modalityEdgeWeight_pos 0 0) (fun u ↦ (hf₁ u).le)
      (he_v v) hu₂ (hf₁ 2)
  have hp₁_pos : 0 < hgnnLocPredict fin3Hypergraph Θ₁ Θ₁ Θ₃ 0 0 id unlabeledOnlyFeature 0 0 := by
    rw [hgnnLocPredict_def, hypergraphConvLayer_apply, id_eq, toEuclideanLin_ones_fin2_fin1]
    exact vertexMessage_pos_of_exists_mem (modalityEdgeWeight_pos 0 0) (fun u ↦ (hf₂ u).le)
      (he_v 0) hu₂ (hf₂ 2)
  have hp_ne : hgnnLocPredict fin3Hypergraph Θ₁ Θ₁ Θ₃ 0 0 id 0 0 ≠
      hgnnLocPredict fin3Hypergraph Θ₁ Θ₁ Θ₃ 0 0 id unlabeledOnlyFeature 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (hp₀_zero.symm.trans h)
    simp only [PiLp.zero_apply] at h0
    linarith
  refine ⟨by decide, hp_ne, fun hloss ↦ ?_⟩
  have hloss₀ : semiSupervisedLoss {0} (hgnnLocPredict fin3Hypergraph Θ₁ Θ₁ Θ₃ 0 0 id 0) 0 = 0 := by
    simp [semiSupervisedLoss_def, hp₀_zero]
  have heq0 := (semiSupervisedLoss_eq_zero_iff (Finset.singleton_nonempty 0)).mp
    (hloss.symm.trans hloss₀) 0 (Finset.mem_singleton_self 0)
  exact hp_ne (hp₀_zero.trans heq0.symm)

end Papers.arxiv_2509_19342
