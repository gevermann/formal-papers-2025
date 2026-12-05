module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beers, Gillian Grindstaff, "Intrinsic
   Bottleneck Distance for Merge Trees", arXiv:2509.02755, https://arxiv.org/abs/2509.02755.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2509_02755.Background
public import Papers.arxiv_2509_02755.LocalEquality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Sections 4–6: Intrinsic Bottleneck Equality, Existence of Geodesics, and Conjectures

This module formalizes Sections 4–6 of `arXiv:2509.02755` on canonical merge tree carriers (`MT`,
`MT.subspace`, `MT.bottleneckPseudoMetric`, `MergeTree`, `LabeledMergeTree`, `Metric.pathLength`,
`Metric.intrinsicDist`, `Metric.IsIntrinsicGeodesic`, and `TauCeti.IsLengthSpace`), proved under
standard Lean axioms:

1. **Section 4**: subordinate partitions on `[0, 1]` along any continuous path in `MT` on which
   consecutive `d_B`- and `d_I`-distances agree, path-length equality `L_{d_I}(γ) = L_{d_B}(γ)`,
   intrinsic equality `d̂_B = d̂_I = d_I`, and length-space isometry `(MT, d̂_B) ≃ᵢ (MT, d_I)`.
2. **Section 5**: simultaneous `d_B`- and `d_I`-geodesics in `MT_{n + m}` between merge trees with
   `n` and `m` leaves via optimal `δ`-interleavings, `δ`-good maps, and `(n + m)`-labeled paths.
3. **Section 6**: restricted intrinsic distances `(d_B)^_n = (d_I)^_n ≥ d_I` on `MT_n` (equal at
   `n = 1`), conditional corollaries of the open leaf-bound and restricted-gap conjectures,
   one-leaf sharpness obstructions, and three-leaf Curry merge trees with `d_B = 0` and `d̂_B > 0`.

## Main declarations

- `Papers.arxiv_2509_02755.exists_subordinate_partition_bottleneck_eq_interleaving`,
  `Papers.arxiv_2509_02755.cor_pathssame`, `Papers.arxiv_2509_02755.thm_conjecture`,
  `Papers.arxiv_2509_02755.cor_pathssame_continuousMap`,
  `Papers.arxiv_2509_02755.intrinsicBottleneck_eq_intrinsicInterleaving`,
  `Papers.arxiv_2509_02755.intrinsicBottleneck_eq_interleaving`,
  `Papers.arxiv_2509_02755.intrinsicBottleneck_toReal_eq_interleaving`,
  `Papers.arxiv_2509_02755.isIntrinsicGeodesic_bottleneck_iff_interleaving`,
  `Papers.arxiv_2509_02755.isLengthSpace_MT`, `Papers.arxiv_2509_02755.IntrinsicBottleneckMT`,
  `Papers.arxiv_2509_02755.intrinsicBottleneckIsometryEquiv`.
- `Papers.arxiv_2509_02755.exists_geodesic_in_subspace`,
  `Papers.arxiv_2509_02755.mem_subspace_add_left`,
  `Papers.arxiv_2509_02755.mem_subspace_add_right`, `Papers.arxiv_2509_02755.thm_geodesics`.
- `Papers.arxiv_2509_02755.restrictedBottleneckIntrinsicDist`,
  `Papers.arxiv_2509_02755.restrictedInterleavingIntrinsicDist`,
  `Papers.arxiv_2509_02755.restrictedBottleneckIntrinsicDist_eq`,
  `Papers.arxiv_2509_02755.interleaving_le_restrictedInterleavingIntrinsicDist`,
  `Papers.arxiv_2509_02755.restrictedInterleavingIntrinsicDist_one_eq`,
  `Papers.arxiv_2509_02755.restrictedBottleneckIntrinsicDist_one_eq`,
  `Papers.arxiv_2509_02755.exists_opt_geodesic_of_conjecture`,
  `Papers.arxiv_2509_02755.exists_no_geodesic_sub_two_of_conjecture`,
  `Papers.arxiv_2509_02755.exists_mt_numLeaves`,
  `Papers.arxiv_2509_02755.optgeo_lower_bound_one_leaf`,
  `Papers.arxiv_2509_02755.not_forall_nat_optgeo_second_clause`,
  `Papers.arxiv_2509_02755.exists_restricted_bottleneck_gap_of_conjecture`.
- `Papers.arxiv_2509_02755.curryTree₁_leaves_card`,
  `Papers.arxiv_2509_02755.curryTree₂_leaves_card`,
  `Papers.arxiv_2509_02755.curryTrees_strict_pos_intrinsicBottleneck`,
  `Papers.arxiv_2509_02755.exists_three_leaf_bottleneck_zero_pos_intrinsicBottleneck`.

## Source correspondence

- David Beers and Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  `arXiv:2509.02755` (`main.tex`, lines 40, 55–61, and 711–816):
  - Section 4 `\label{sec:intrinicint}` (lines 711–753): `\label{thm:conjecture}`, line 60, and
    `\label{eqn:subordinatedist}`.
  - Section 5 `\label{sec:geodesics}` (lines 754–783): `\label{thm:geodesics}` and lines 772–782.
  - Section 6 (lines 788–816): `\label{conj:optgeo}` (lines 793–802), one-leaf remark (lines
    804–805), restricted intrinsic metrics and gap conjecture (lines 806–813), plus Abstract /
    Figure 3 separation (`curryTrees_strict_pos_intrinsicBottleneck`).

## Formalization Notes

- In `\label{conj:optgeo}` (`main.tex`, line 801,
  `arXiv:2509.02755`), the second clause writes `n, m ≥ 0`, whereas every merge tree has at least
  one leaf (`MT.one_le_numLeaves`), so no merge tree in `MT` has `0` leaves
  (`not_forall_nat_optgeo_second_clause`); the leaf-count domain in that clause is accordingly
  `1 ≤ n` and `1 ≤ m` (`MT.OptimalGeodesicLeafBoundConjecture`,
  `exists_no_geodesic_sub_two_of_conjecture`).
-/

public section

namespace Papers.arxiv_2509_02755

open AlgebraicTopology Filter
open scoped ENNReal Topology unitInterval

/-! ### 1. Subordinate Partitions, Path-Length Equality, and Intrinsic Metric Equality -/

section IntrinsicEquality

/-- Given any continuous path `γ : Path x y` in `MT` and any monotone partition
`0 = t 0 ≤ ⋯ ≤ t l = 1` of `I`, there exists a subordinate monotone partition
`0 = s 0 ≤ ⋯ ≤ s m = 1` containing every `t j` on whose consecutive subintervals the bottleneck
pseudometric and interleaving metric agree termwise and in total sum. -/
theorem exists_subordinate_partition_bottleneck_eq_interleaving {x y : MT} (γ : Path x y)
    {l : ℕ} (t : Fin (l + 1) → I) (ht_mono : Monotone t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last l) = 1) :
    ∃ (m : ℕ) (s : Fin (m + 1) → I), Monotone s ∧ s 0 = 0 ∧ s (Fin.last m) = 1 ∧
      (∀ j : Fin (l + 1), ∃ k : Fin (m + 1), s k = t j) ∧
      (∀ i : Fin m, MT.bottleneckPseudoMetric.dist (γ (s i.castSucc)) (γ (s i.succ)) =
        Dist.dist (γ (s i.castSucc)) (γ (s i.succ))) ∧
      ∑ i : Fin m, MT.bottleneckPseudoMetric.dist (γ (s i.castSucc)) (γ (s i.succ)) =
        ∑ i : Fin m, Dist.dist (γ (s i.castSucc)) (γ (s i.succ)) := by
  have hloc : ∀ u : I, ∃ U ∈ 𝓝 u, ∀ v ∈ U, MT.bottleneckPseudoMetric.dist (γ u) (γ v) =
      instMetricSpaceMT.toPseudoMetricSpace.dist (γ u) (γ v) := fun u ↦
    let ⟨W, hW, hWeq⟩ := thm_localeq (γ u)
    ⟨γ ⁻¹' W, γ.continuous.continuousAt.preimage_mem_nhds hW, fun v hv ↦ hWeq (γ v) hv⟩
  obtain ⟨m, s, hs_mono, hs0, hs1, hcov, heq⟩ :=
    Metric.exists_subordinate_partition_dist_eq MT.bottleneckPseudoMetric
      instMetricSpaceMT.toPseudoMetricSpace γ hloc t ht_mono ht0 ht1
  exact ⟨m, s, hs_mono, hs0, hs1, hcov, heq, Finset.sum_congr rfl fun i _ ↦ heq i⟩

/-- Every continuous path `γ : Path x y` in `MT` has equal interleaving path length and bottleneck
path length (`L_{d_I}(γ) = L_{d_B}(γ)`). -/
theorem cor_pathssame {x y : MT} (γ : Path x y) :
    Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ =
      Metric.pathLength MT.bottleneckPseudoMetric γ :=
  (Metric.pathLength_eq_of_local_eq MT.bottleneckPseudoMetric instMetricSpaceMT.toPseudoMetricSpace
    thm_bottle_le_interleaving γ (fun t ↦ thm_localeq (γ t))).symm
/-- Unbundled continuous-map form of path-length equality on `MT` for arbitrary `γ : C(I, MT)`. -/
theorem cor_pathssame_continuousMap (γ : C(I, MT)) :
    Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace ⟨γ, rfl, rfl⟩ =
      Metric.pathLength MT.bottleneckPseudoMetric ⟨γ, rfl, rfl⟩ := cor_pathssame ⟨γ, rfl, rfl⟩

/-- On the merge tree moduli space `MT`, the intrinsic bottleneck distance coincides with both the
intrinsic interleaving distance and the interleaving distance (`d̂_B = d̂_I = d_I`). -/
theorem thm_conjecture (x y : MT) :
    Metric.intrinsicDist MT.bottleneckPseudoMetric x y =
        Metric.intrinsicDist instMetricSpaceMT.toPseudoMetricSpace x y ∧
      Metric.intrinsicDist MT.bottleneckPseudoMetric x y = ENNReal.ofReal (Dist.dist x y) := by
  have heq := Metric.intrinsicDist_eq_of_local_eq MT.bottleneckPseudoMetric
    instMetricSpaceMT.toPseudoMetricSpace thm_bottle_le_interleaving thm_localeq x y
  exact ⟨heq, heq.trans (thm_intrinsic_interleaving_eq x y)⟩

/-- Equality of the intrinsic bottleneck distance and intrinsic interleaving distance on `MT`. -/
theorem intrinsicBottleneck_eq_intrinsicInterleaving (x y : MT) :
    Metric.intrinsicDist MT.bottleneckPseudoMetric x y =
      Metric.intrinsicDist instMetricSpaceMT.toPseudoMetricSpace x y := (thm_conjecture x y).1
/-- On `MT`, the extended intrinsic bottleneck distance equals `ENNReal.ofReal (Dist.dist x y)`. -/
@[simp, grind =] theorem intrinsicBottleneck_eq_interleaving (x y : MT) :
    Metric.intrinsicDist MT.bottleneckPseudoMetric x y = ENNReal.ofReal (Dist.dist x y) :=
  (thm_conjecture x y).2
/-- Real-valued equality `(Metric.intrinsicDist MT.bottleneckPseudoMetric x y).toReal = dist x y`
on `MT`. -/
theorem intrinsicBottleneck_toReal_eq_interleaving (x y : MT) :
    (Metric.intrinsicDist MT.bottleneckPseudoMetric x y).toReal = Dist.dist x y := by
  rw [intrinsicBottleneck_eq_interleaving, ENNReal.toReal_ofReal dist_nonneg]

/-- A continuous path `γ : Path x y` in `MT` is an intrinsic geodesic for the bottleneck
pseudometric if and only if it is an intrinsic geodesic for the interleaving metric. -/
theorem isIntrinsicGeodesic_bottleneck_iff_interleaving {x y : MT} (γ : Path x y) :
    Metric.IsIntrinsicGeodesic MT.bottleneckPseudoMetric γ ↔
      Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ := by
  rw [Metric.isIntrinsicGeodesic_iff, Metric.isIntrinsicGeodesic_iff, cor_pathssame γ,
    intrinsicBottleneck_eq_intrinsicInterleaving x y]

/-- The merge tree moduli space `MT` equipped with the interleaving metric is a length space. -/
theorem isLengthSpace_MT : TauCeti.IsLengthSpace MT :=
  TauCeti.isLengthSpace_iff_edist_eq_intrinsicEDist.mpr fun x y ↦ by
    rw [edist_dist, ← Metric.intrinsicDist_eq_tauCeti_intrinsicEDist,
      thm_intrinsic_interleaving_eq]

/-- Type copy of `MT` equipped with the real-valued intrinsic bottleneck metric
`(x, y) ↦ (Metric.intrinsicDist MT.bottleneckPseudoMetric x y).toReal`. -/
@[ext] structure IntrinsicBottleneckMT where
  /-- Wrap a merge tree isomorphism class in `MT`. -/
  ofMT ::
  /-- Underlying merge tree isomorphism class in `MT`. -/
  toMT : MT

/-- Metric space structure on `IntrinsicBottleneckMT` whose distance is the real-valued intrinsic
bottleneck distance `(Metric.intrinsicDist MT.bottleneckPseudoMetric a.toMT b.toMT).toReal`. -/
noncomputable instance instMetricSpaceIntrinsicBottleneckMT :
    MetricSpace IntrinsicBottleneckMT where
  dist a b := (Metric.intrinsicDist MT.bottleneckPseudoMetric a.toMT b.toMT).toReal
  dist_self a := by simp
  dist_comm a b := by rw [Metric.intrinsicDist_comm]
  dist_triangle a b c := by
    simp only [intrinsicBottleneck_toReal_eq_interleaving]
    exact dist_triangle a.toMT b.toMT c.toMT
  eq_of_dist_eq_zero {a b} h := by
    rw [intrinsicBottleneck_toReal_eq_interleaving] at h
    exact IntrinsicBottleneckMT.ext (eq_of_dist_eq_zero h)
/-- Distance formula on `IntrinsicBottleneckMT` in terms of `Metric.intrinsicDist`. -/
theorem IntrinsicBottleneckMT.dist_eq (a b : IntrinsicBottleneckMT) :
    Dist.dist a b = (Metric.intrinsicDist MT.bottleneckPseudoMetric a.toMT b.toMT).toReal := by rfl
/-- Distance on `IntrinsicBottleneckMT` agrees with interleaving distance on `MT`. -/
@[simp, grind =] theorem IntrinsicBottleneckMT.dist_toMT (a b : IntrinsicBottleneckMT) :
    Dist.dist a b = Dist.dist a.toMT b.toMT :=
  intrinsicBottleneck_toReal_eq_interleaving a.toMT b.toMT

/-- Isometric equivalence `(MT, d̂_B) ≃ᵢ (MT, d_I)` between the intrinsic bottleneck length space
and the interleaving metric space of merge trees. -/
noncomputable def intrinsicBottleneckIsometryEquiv : IntrinsicBottleneckMT ≃ᵢ MT where
  toFun := IntrinsicBottleneckMT.toMT
  invFun := IntrinsicBottleneckMT.ofMT
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ (IntrinsicBottleneckMT.dist_toMT a b).symm
/-- Definitional unfolding of `intrinsicBottleneckIsometryEquiv`. -/
theorem intrinsicBottleneckIsometryEquiv_def :
    intrinsicBottleneckIsometryEquiv =
      { toFun := IntrinsicBottleneckMT.toMT, invFun := IntrinsicBottleneckMT.ofMT
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun a b ↦
          (IntrinsicBottleneckMT.dist_toMT a b).symm } := by rfl
/-- Forward application of `intrinsicBottleneckIsometryEquiv`. -/
@[simp, grind =] theorem intrinsicBottleneckIsometryEquiv_apply (a : IntrinsicBottleneckMT) :
    intrinsicBottleneckIsometryEquiv a = a.toMT := by rfl
/-- Inverse application of `intrinsicBottleneckIsometryEquiv`. -/
@[simp, grind =] theorem intrinsicBottleneckIsometryEquiv_symm_apply (x : MT) :
    intrinsicBottleneckIsometryEquiv.symm x = IntrinsicBottleneckMT.ofMT x := by rfl

/-- `IntrinsicBottleneckMT` is a length space under its induced intrinsic bottleneck metric. -/
instance instIsLengthSpaceIntrinsicBottleneckMT : TauCeti.IsLengthSpace IntrinsicBottleneckMT :=
  TauCeti.isLengthSpace_iff_edist_eq_intrinsicEDist.mpr fun a b ↦ by
    refine le_antisymm (TauCeti.edist_le_intrinsicEDist a b) ?_
    rw [← Metric.intrinsicDist_eq_tauCeti_intrinsicEDist, edist_dist,
      IntrinsicBottleneckMT.dist_toMT, ← thm_intrinsic_interleaving_eq]
    have hle := Metric.intrinsicDist_map_le_of_dist_le (inferInstance : PseudoMetricSpace MT)
      (inferInstance : PseudoMetricSpace IntrinsicBottleneckMT)
      intrinsicBottleneckIsometryEquiv.symm.continuous one_pos
      (fun u v ↦ by simp [IntrinsicBottleneckMT.dist_toMT]) a.toMT b.toMT
    simpa [intrinsicBottleneckIsometryEquiv_symm_apply] using hle

end IntrinsicEquality

/-! ### 2. Simultaneous Bottleneck and Interleaving Geodesics in `MT_{n + m}` -/

section Geodesics

private lemma exists_rep_MT (x : MT) : ∃ (k : ℕ) (T : MergeTree (Fin k)), T.toMT = x :=
  Quotient.ind (s := mtSetoid)
    (motive := fun q : Quotient mtSetoid ↦ ∃ (k : ℕ) (T : MergeTree (Fin k)), T.toMT = q)
    (fun ⟨k, T⟩ ↦ ⟨k, T, by
      rw [MergeTree.toMT_def]
      exact Quotient.sound ⟨(MergeTree.isoReindex (Fintype.equivFin (Fin k)) T).symm⟩⟩) x

/-- Every pair of merge trees `x, y : MT` is joined by a continuous path lying inside
`MT.subspace (x.numLeaves + y.numLeaves)` whose bottleneck and interleaving path lengths both
equal `ENNReal.ofReal (Dist.dist x y)`, realizing a simultaneous intrinsic geodesic for both
`MT.bottleneckPseudoMetric` and the interleaving metric. -/
theorem exists_geodesic_in_subspace (x y : MT) :
    ∃ γ : Path x y, (∀ t : I, γ t ∈ MT.subspace (x.numLeaves + y.numLeaves)) ∧
      Metric.pathLength MT.bottleneckPseudoMetric γ = ENNReal.ofReal (Dist.dist x y) ∧
      Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ = ENNReal.ofReal (Dist.dist x y) ∧
      Metric.IsIntrinsicGeodesic MT.bottleneckPseudoMetric γ ∧
      Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ := by
  obtain ⟨k₁, T, rfl⟩ := exists_rep_MT x; obtain ⟨k₂, T', rfl⟩ := exists_rep_MT y
  let δ : ℝ := T.interleavingDist T'
  obtain ⟨α, β, hInt⟩ := lem_infint T T' (rfl : T.interleavingDist T' = δ)
  obtain ⟨L₁, L₂, hT₁, hT₂, hL_le⟩ :=
    MergeTree.exists_labeled_of_isGoodMap T T' (goodMap_of_interleaving hInt)
  have hL_eq : L₁.labeledInterleavingDist L₂ = δ := le_antisymm hL_le
    (by simpa only [hT₁, hT₂, δ] using interleaving_le_labeledInterleaving L₁ L₂)
  obtain ⟨γ₀, _, hsub₀, hlen₀⟩ := L₁.exists_lip_path_toMT_subspace_of_labeled L₂
  let γ : Path T.toMT T'.toMT := γ₀.cast (by rw [hT₁]) (by rw [hT₂])
  have hsub : ∀ t : I, γ t ∈ MT.subspace (T.toMT.numLeaves + T'.toMT.numLeaves) := fun t ↦ by
    rw [show γ t = γ₀ t from rfl, toMT_numLeaves, toMT_numLeaves]; exact hsub₀ t
  have hlenI : Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ =
      ENNReal.ofReal (Dist.dist T.toMT T'.toMT) :=
    le_antisymm (by rw [Metric.pathLength_cast, toMT_dist_eq]
                    exact hlen₀.trans_eq (congrArg ENNReal.ofReal hL_eq))
      (Metric.edist_le_pathLength instMetricSpaceMT.toPseudoMetricSpace γ)
  have hlenB : Metric.pathLength MT.bottleneckPseudoMetric γ =
      ENNReal.ofReal (Dist.dist T.toMT T'.toMT) := (cor_pathssame γ).symm.trans hlenI
  have hgeoI : Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ := by
    rw [Metric.isIntrinsicGeodesic_iff, thm_intrinsic_interleaving_eq]; exact hlenI
  exact ⟨γ, hsub, hlenB, hlenI,
    (isIntrinsicGeodesic_bottleneck_iff_interleaving γ).mpr hgeoI, hgeoI⟩

/-- A merge tree `x : MT` with `n` leaves belongs to `MT.subspace (n + m)` for every `m : ℕ`. -/
theorem mem_subspace_add_left {x : MT} {n m : ℕ} (hn : x.numLeaves = n) :
    x ∈ MT.subspace (n + m) := by rw [MT.mem_subspace_iff, hn]; exact Nat.le_add_right n m
/-- A merge tree `y : MT` with `m` leaves belongs to `MT.subspace (n + m)` for every `n : ℕ`. -/
theorem mem_subspace_add_right {y : MT} {n m : ℕ} (hm : y.numLeaves = m) :
    y ∈ MT.subspace (n + m) := by rw [MT.mem_subspace_iff, hm]; exact Nat.le_add_left m n

/-- If `x : MT` has `n` leaves and `y : MT` has `m` leaves, there exists a path `γ` in
`MT.subspace (n + m)` from `x` to `y` whose ambient and subspace bottleneck and interleaving path
lengths all equal `ENNReal.ofReal (Dist.dist x y)`. -/
theorem thm_geodesics {x y : MT} {n m : ℕ} (hn : x.numLeaves = n) (hm : y.numLeaves = m) :
    ∃ γ : Path (⟨x, mem_subspace_add_left hn⟩ : MT.subspace (n + m))
        ⟨y, mem_subspace_add_right hm⟩,
      Metric.pathLength MT.bottleneckPseudoMetric (γ.map continuous_subtype_val) =
        ENNReal.ofReal (Dist.dist x y) ∧
      Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace (γ.map continuous_subtype_val) =
        ENNReal.ofReal (Dist.dist x y) ∧
      Metric.pathLength (MT.bottleneckPseudoMetric.induced Subtype.val) γ =
        ENNReal.ofReal (Dist.dist x y) ∧
      Metric.pathLength (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) γ =
        ENNReal.ofReal (Dist.dist x y) := by
  obtain ⟨γ₀, hsub₀, hlenB, hlenI, _, _⟩ := exists_geodesic_in_subspace x y
  have hsub : ∀ t : I, γ₀ t ∈ MT.subspace (n + m) := fun t ↦ by simpa only [hn, hm] using hsub₀ t
  let γ : Path (⟨x, mem_subspace_add_left hn⟩ : MT.subspace (n + m))
      ⟨y, mem_subspace_add_right hm⟩ :=
    ⟨⟨fun t ↦ ⟨γ₀ t, hsub t⟩, γ₀.continuous.subtype_mk hsub⟩,
      Subtype.ext γ₀.source, Subtype.ext γ₀.target⟩
  have hmap : γ.map continuous_subtype_val = γ₀ := by ext t; rfl
  refine ⟨γ, by rwa [hmap], by rwa [hmap], ?_, ?_⟩
  · rwa [← Metric.pathLength_map_induced MT.bottleneckPseudoMetric continuous_subtype_val γ, hmap]
  · rwa [← Metric.pathLength_map_induced instMetricSpaceMT.toPseudoMetricSpace
      continuous_subtype_val γ, hmap]

end Geodesics

/-! ### 3. Restricted Intrinsic Metrics, Open Conjectures, and Leaf-Bound Sharpness -/

section RestrictedAndConjectures

/-- Intrinsic extended bottleneck distance `(d_B)^_n` induced by restricting continuous paths to
the leaf-bounded stratum `MT.subspace n`. -/
noncomputable def restrictedBottleneckIntrinsicDist (n : ℕ) (x y : MT.subspace n) : ℝ≥0∞ :=
  Metric.intrinsicDist (MT.bottleneckPseudoMetric.induced Subtype.val) x y
/-- Definitional unfolding of `restrictedBottleneckIntrinsicDist`. -/
theorem restrictedBottleneckIntrinsicDist_def (n : ℕ) (x y : MT.subspace n) :
    restrictedBottleneckIntrinsicDist n x y =
      Metric.intrinsicDist (MT.bottleneckPseudoMetric.induced Subtype.val) x y := by rfl
/-- Self-distance vanishes for `restrictedBottleneckIntrinsicDist`. -/
@[simp, grind =] theorem restrictedBottleneckIntrinsicDist_self (n : ℕ) (x : MT.subspace n) :
    restrictedBottleneckIntrinsicDist n x x = 0 := by
  rw [restrictedBottleneckIntrinsicDist_def, Metric.intrinsicDist_self]
/-- Symmetry of `restrictedBottleneckIntrinsicDist`. -/
theorem restrictedBottleneckIntrinsicDist_comm (n : ℕ) (x y : MT.subspace n) :
    restrictedBottleneckIntrinsicDist n x y = restrictedBottleneckIntrinsicDist n y x := by
  rw [restrictedBottleneckIntrinsicDist_def, restrictedBottleneckIntrinsicDist_def,
    Metric.intrinsicDist_comm]

/-- Intrinsic extended interleaving distance `(d_I)^_n` induced by restricting continuous paths to
the leaf-bounded stratum `MT.subspace n`. -/
noncomputable def restrictedInterleavingIntrinsicDist (n : ℕ) (x y : MT.subspace n) : ℝ≥0∞ :=
  Metric.intrinsicDist (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) x y
/-- Definitional unfolding of `restrictedInterleavingIntrinsicDist`. -/
theorem restrictedInterleavingIntrinsicDist_def (n : ℕ) (x y : MT.subspace n) :
    restrictedInterleavingIntrinsicDist n x y =
      Metric.intrinsicDist (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) x y := by
  rfl
/-- Self-distance vanishes for `restrictedInterleavingIntrinsicDist`. -/
@[simp, grind =] theorem restrictedInterleavingIntrinsicDist_self (n : ℕ) (x : MT.subspace n) :
    restrictedInterleavingIntrinsicDist n x x = 0 := by
  rw [restrictedInterleavingIntrinsicDist_def, Metric.intrinsicDist_self]
/-- Symmetry of `restrictedInterleavingIntrinsicDist`. -/
theorem restrictedInterleavingIntrinsicDist_comm (n : ℕ) (x y : MT.subspace n) :
    restrictedInterleavingIntrinsicDist n x y = restrictedInterleavingIntrinsicDist n y x := by
  rw [restrictedInterleavingIntrinsicDist_def, restrictedInterleavingIntrinsicDist_def,
    Metric.intrinsicDist_comm]

/-- On every leaf-bounded stratum `MT.subspace n`, the restricted intrinsic bottleneck distance
equals the restricted intrinsic interleaving distance (`(d_B)^_n = (d_I)^_n`). -/
theorem restrictedBottleneckIntrinsicDist_eq (n : ℕ) (x y : MT.subspace n) :
    restrictedBottleneckIntrinsicDist n x y = restrictedInterleavingIntrinsicDist n x y := by
  rw [restrictedBottleneckIntrinsicDist_def, restrictedInterleavingIntrinsicDist_def,
    Metric.intrinsicDist_induced_eq_of_local_eq MT.bottleneckPseudoMetric
      instMetricSpaceMT.toPseudoMetricSpace thm_bottle_le_interleaving thm_localeq (MT.subspace n)]

/-- Because `MT.subspace n ⊆ MT`, the restricted intrinsic interleaving distance on `MT.subspace n`
dominates the ambient interleaving distance (`d_I ≤ (d_I)^_n`). -/
theorem interleaving_le_restrictedInterleavingIntrinsicDist (n : ℕ) (x y : MT.subspace n) :
    ENNReal.ofReal (Dist.dist x.1 y.1) ≤ restrictedInterleavingIntrinsicDist n x y := by
  rw [restrictedInterleavingIntrinsicDist_def, ← thm_intrinsic_interleaving_eq]
  exact Metric.intrinsicDist_le_subspace instMetricSpaceMT.toPseudoMetricSpace (MT.subspace n) x y
/-- The restricted intrinsic bottleneck distance on `MT.subspace n` dominates the ambient
interleaving distance (`d_I ≤ (d_B)^_n`). -/
theorem interleaving_le_restrictedBottleneckIntrinsicDist (n : ℕ) (x y : MT.subspace n) :
    ENNReal.ofReal (Dist.dist x.1 y.1) ≤ restrictedBottleneckIntrinsicDist n x y :=
  (interleaving_le_restrictedInterleavingIntrinsicDist n x y).trans_eq
    (restrictedBottleneckIntrinsicDist_eq n x y).symm

/-- On `MT.subspace 1`, the restricted intrinsic interleaving distance equals `d_I`. -/
@[simp, grind =] theorem restrictedInterleavingIntrinsicDist_one_eq (x y : MT.subspace 1) :
    restrictedInterleavingIntrinsicDist 1 x y = ENNReal.ofReal (Dist.dist x.1 y.1) := by
  rw [restrictedInterleavingIntrinsicDist_def]; exact MT.subspace_one_intrinsicDist_eq x y
/-- On `MT.subspace 1`, the restricted intrinsic bottleneck distance equals `d_I`. -/
@[simp, grind =] theorem restrictedBottleneckIntrinsicDist_one_eq (x y : MT.subspace 1) :
    restrictedBottleneckIntrinsicDist 1 x y = ENNReal.ofReal (Dist.dist x.1 y.1) :=
  (restrictedBottleneckIntrinsicDist_eq 1 x y).trans
    (restrictedInterleavingIntrinsicDist_one_eq x y)

/-- Conditional consequence of `MT.OptimalGeodesicLeafBoundConjecture`: any merge trees `x, y : MT`
with `n` and `m` leaves are joined by a simultaneous bottleneck and interleaving geodesic confined
to `MT.subspace (n + m - 1)`. -/
theorem exists_opt_geodesic_of_conjecture (h : MT.OptimalGeodesicLeafBoundConjecture)
    {x y : MT} {n m : ℕ} (hn : x.numLeaves = n) (hm : y.numLeaves = m) :
    ∃ γ : Path x y, (∀ t : I, γ t ∈ MT.subspace (n + m - 1)) ∧
      Metric.pathLength MT.bottleneckPseudoMetric γ = ENNReal.ofReal (Dist.dist x y) ∧
      Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ = ENNReal.ofReal (Dist.dist x y) ∧
      Metric.IsIntrinsicGeodesic MT.bottleneckPseudoMetric γ ∧
      Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ := by
  obtain ⟨γ, hsub, hlenB, hlenI⟩ := (MT.optimalGeodesicLeafBoundConjecture_iff.mp h).1 x y
  have hgeoI : Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ := by
    rw [Metric.isIntrinsicGeodesic_iff, thm_intrinsic_interleaving_eq]; exact hlenI
  exact ⟨γ, fun t ↦ by simpa only [hn, hm] using hsub t, hlenB, hlenI,
    (isIntrinsicGeodesic_bottleneck_iff_interleaving γ).mpr hgeoI, hgeoI⟩

/-- Conditional consequence of `MT.OptimalGeodesicLeafBoundConjecture`: for `1 ≤ n` and `1 ≤ m`,
there exist `x, y : MT` with `n` and `m` leaves admitting neither an interleaving geodesic nor a
bottleneck geodesic inside `MT.subspace (n + m - 2)`. -/
theorem exists_no_geodesic_sub_two_of_conjecture (h : MT.OptimalGeodesicLeafBoundConjecture)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ x y : MT, x.numLeaves = n ∧ y.numLeaves = m ∧
      (¬ ∃ γ : Path x y, (∀ t : I, γ t ∈ MT.subspace (n + m - 2)) ∧
        Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ) ∧
      (¬ ∃ γ : Path x y, (∀ t : I, γ t ∈ MT.subspace (n + m - 2)) ∧
        Metric.IsIntrinsicGeodesic MT.bottleneckPseudoMetric γ) := by
  obtain ⟨x, y, hx, hy, hnoI⟩ := (MT.optimalGeodesicLeafBoundConjecture_iff.mp h).2 n m hn hm
  exact ⟨x, y, hx, hy, hnoI, fun ⟨γ, hsub, hgeoB⟩ ↦
    hnoI ⟨γ, hsub, (isIntrinsicGeodesic_bottleneck_iff_interleaving γ).mp hgeoB⟩⟩

private theorem leaves_card_eq_of_strictDiag {W : Type*} [Fintype W] {n : ℕ}
    (L : LabeledMergeTree W n)
    (hstrict : ∀ a b : Fin n, a ≠ b → L.copheneticMatrix a a < L.copheneticMatrix a b) :
    L.tree.leaves.card = n := by
  classical
  have hmem : ∀ a : Fin n, L.label a ∈ L.tree.leaves := fun a ↦ by
    obtain ⟨l, hl_mem, hl_le⟩ := L.tree.exists_leaf_le (L.label a)
    obtain ⟨b, hb⟩ := L.leaves_subset l hl_mem
    have hab : a = b := by
      by_contra hne
      have hlca : L.tree.lca (L.label a) (L.label b) = L.label a := by
        rw [L.tree.lca_comm, L.tree.lca_eq_self_of_le (hb ▸ hl_le)]
      exact (hstrict a b hne).ne
        (by rw [L.copheneticMatrix_apply, hlca, L.copheneticMatrix_diag] :
          L.copheneticMatrix a b = L.copheneticMatrix a a).symm
    exact hab ▸ hb ▸ hl_mem
  have hinj : Function.Injective L.label := fun a b h ↦ by
    by_contra hne
    exact (hstrict a b hne).ne
      (by rw [L.copheneticMatrix_apply, h, L.tree.lca_eq_self_of_le le_rfl, ← h,
        L.copheneticMatrix_diag] : L.copheneticMatrix a b = L.copheneticMatrix a a).symm
  refine le_antisymm L.leaves_card_le ?_
  have hcard := Finset.card_le_card
    (Finset.image_subset_iff.mpr fun a (_ : a ∈ Finset.univ) ↦ hmem a)
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
private def unitStarMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1
private theorem unitStarMatrix_isCopheneticMatrix (n : ℕ) :
    (unitStarMatrix n).IsCopheneticMatrix where
  symm := by ext i j; simp only [unitStarMatrix, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  diag_le i j := by simp only [unitStarMatrix, Matrix.of_apply, ↓reduceIte]; split_ifs <;> norm_num
  ultra i j k := by
    simp only [unitStarMatrix, Matrix.of_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact le_max_of_le_left (by split_ifs <;> norm_num)
    · have hik_or : i ≠ k ∨ k ≠ j := by by_contra h; push Not at h; exact hij (h.1.trans h.2)
      rcases hik_or with hik | hkj
      · simp only [hij, hik, ↓reduceIte]; exact le_max_left 1 _
      · simp only [hij, hkj, ↓reduceIte]; exact le_max_right _ 1

/-- For every `1 ≤ n`, there exists a merge tree isomorphism class `x : MT` with `n` leaves. -/
theorem exists_mt_numLeaves {n : ℕ} (hn : 1 ≤ n) : ∃ x : MT, x.numLeaves = n := by
  let L := labeledOfCopheneticMatrix (unitStarMatrix n) hn (unitStarMatrix_isCopheneticMatrix n)
  have hM : L.copheneticMatrix = unitStarMatrix n :=
    copheneticMatrix_labeledOfCopheneticMatrix _ _ _
  refine ⟨L.tree.toMT, (toMT_numLeaves L.tree).trans
    (leaves_card_eq_of_strictDiag L fun a b h ↦ ?_)⟩
  rw [hM]; simp only [unitStarMatrix, Matrix.of_apply, ↓reduceIte, h]; norm_num

/-- Unconditional one-leaf sharpness of the `(n + m - 1)` leaf bound: for every `1 ≤ n`, there
exist merge trees `x, y : MT` with `n` and `1` leaves (`y = trivialOneLeafTree.toMT`) such that no
continuous path between `x` and `y` in either direction can remain in `MT.subspace (n + 1 - 2)`. -/
theorem optgeo_lower_bound_one_leaf (n : ℕ) (hn : 1 ≤ n) :
    ∃ x y : MT, x.numLeaves = n ∧ y.numLeaves = 1 ∧
      (¬ ∃ γ : Path x y, ∀ t : I, γ t ∈ MT.subspace (n + 1 - 2)) ∧
      (¬ ∃ γ : Path y x, ∀ t : I, γ t ∈ MT.subspace (1 + n - 2)) := by
  obtain ⟨x, hx⟩ := exists_mt_numLeaves hn; let y : MT := trivialOneLeafTree.toMT
  have hy : y.numLeaves = 1 := by rw [toMT_numLeaves, trivialOneLeafTree_leaves_card]
  refine ⟨x, y, hx, hy, ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
  · have hno := MT.not_exists_path_subspace_of_numLeaves_one_right (x := x) hy
    rwa [hx, hy] at hno
  · have h1 := hγ 1; rw [γ.target, MT.mem_subspace_iff, hx] at h1; omega

/-- Disproof of the literal `n, m ≥ 0` indexing in the second clause of the optimal geodesic
leaf-bound conjecture: at `n = 0, m = 0`, no merge tree in `MT` has `0` leaves. -/
theorem not_forall_nat_optgeo_second_clause :
    ¬ ∀ n m : ℕ, ∃ x y : MT, x.numLeaves = n ∧ y.numLeaves = m ∧
      ¬ ∃ γ : Path x y, (∀ t : I, γ t ∈ MT.subspace (n + m - 2)) ∧
        Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ := fun h ↦
  let ⟨x, _, hx, _, _⟩ := h 0 0; MT.not_exists_numLeaves_zero ⟨x, hx⟩

/-- Conditional consequence of `MT.RestrictedIntrinsicGapConjecture`: for `1 < n`, there exist
`x, y : MT.subspace n` whose restricted intrinsic bottleneck distance strictly exceeds `d_I`. -/
theorem exists_restricted_bottleneck_gap_of_conjecture
    (h : MT.RestrictedIntrinsicGapConjecture) {n : ℕ} (hn : 1 < n) :
    ∃ x y : MT.subspace n,
      ENNReal.ofReal (Dist.dist x.1 y.1) < restrictedBottleneckIntrinsicDist n x y := by
  obtain ⟨x, y, hlt⟩ := MT.restrictedIntrinsicGapConjecture_iff.mp h n hn
  refine ⟨x, y, ?_⟩
  rwa [restrictedBottleneckIntrinsicDist_eq, restrictedInterleavingIntrinsicDist_def]

end RestrictedAndConjectures

/-! ### 4. Concrete Three-Leaf Non-Vacuity Witnesses (`curryTree₁` and `curryTree₂`) -/

section ConcreteWitnesses

/-- The first standalone Curry merge tree `curryTree₁ ε hx hε` has `3` leaves. -/
@[simp, grind =] theorem curryTree₁_leaves_card {ε hx : ℝ} (hε : 0 < ε) :
    (curryTree₁ ε hx hε).leaves.card = 3 := by
  let L := labeledOfCopheneticMatrix (curryMat₁ ε hx) (by decide)
    (curryMat₁_isCopheneticMatrix hε.le)
  rw [curryTree₁_def, ← labeledOfCopheneticMatrix_tree]
  refine leaves_card_eq_of_strictDiag L fun a b hab ↦ ?_
  rw [copheneticMatrix_labeledOfCopheneticMatrix]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith
/-- The second standalone Curry merge tree `curryTree₂ ε hx hε` has `3` leaves. -/
@[simp, grind =] theorem curryTree₂_leaves_card {ε hx : ℝ} (hε : 0 < ε) :
    (curryTree₂ ε hx hε).leaves.card = 3 := by
  let L := labeledOfCopheneticMatrix (curryMat₂ ε hx) (by decide)
    (curryMat₂_isCopheneticMatrix hε.le)
  rw [curryTree₂_def, ← labeledOfCopheneticMatrix_tree]
  refine leaves_card_eq_of_strictDiag L fun a b hab ↦ ?_
  rw [copheneticMatrix_labeledOfCopheneticMatrix]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith

/-- Concrete three-leaf separation witness: `x = (curryTree₁ 1 2 zero_lt_one).toMT` and
`y = (curryTree₂ 1 2 zero_lt_one).toMT` satisfy `d_B(x, y) = 0` while having strictly positive
interleaving distance and strictly positive intrinsic bottleneck distance `d̂_B(x, y) = d_I(x, y)`.
-/
theorem curryTrees_strict_pos_intrinsicBottleneck :
    let x := (curryTree₁ 1 2 zero_lt_one).toMT; let y := (curryTree₂ 1 2 zero_lt_one).toMT
    MT.bottleneckPseudoMetric.dist x y = 0 ∧ 0 < Dist.dist x y ∧
      Metric.intrinsicDist MT.bottleneckPseudoMetric x y = ENNReal.ofReal (Dist.dist x y) ∧
      0 < Metric.intrinsicDist MT.bottleneckPseudoMetric x y := by
  dsimp only; have hd_pos := curryTree₁_dist_pos (hx := 2) zero_lt_one
  have hint := intrinsicBottleneck_eq_interleaving
    (curryTree₁ 1 2 zero_lt_one).toMT (curryTree₂ 1 2 zero_lt_one).toMT
  exact ⟨curryTree₁_bottleneckDist_eq_zero zero_lt_one, hd_pos, hint,
    hint.symm ▸ ENNReal.ofReal_pos.mpr hd_pos⟩
/-- Existential three-leaf witness in `MT` with `d_B = 0` and `0 < d̂_B = d_I`. -/
theorem exists_three_leaf_bottleneck_zero_pos_intrinsicBottleneck :
    ∃ x y : MT, x.numLeaves = 3 ∧ y.numLeaves = 3 ∧ MT.bottleneckPseudoMetric.dist x y = 0 ∧
      0 < Dist.dist x y ∧
      Metric.intrinsicDist MT.bottleneckPseudoMetric x y = ENNReal.ofReal (Dist.dist x y) ∧
      0 < Metric.intrinsicDist MT.bottleneckPseudoMetric x y := by
  obtain ⟨hdB, hdI, hint, hpos⟩ := curryTrees_strict_pos_intrinsicBottleneck
  exact ⟨(curryTree₁ 1 2 zero_lt_one).toMT, (curryTree₂ 1 2 zero_lt_one).toMT,
    by simp, by simp, hdB, hdI, hint, hpos⟩
end ConcreteWitnesses

end Papers.arxiv_2509_02755
