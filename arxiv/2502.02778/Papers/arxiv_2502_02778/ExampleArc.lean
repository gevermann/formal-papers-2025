module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Martínez-Montejano, Héctor Méndez,
   Yajaida N. Velázquez-Inzunza, "The hyperspace {\omega}(f) when f is a transitive dendrite
   mapping", arXiv:2502.02778, https://arxiv.org/abs/2502.02778v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.Hausdorff
public import Papers.arxiv_2502_02778.Defs
public import Papers.arxiv_2502_02778.ExampleMixing

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Arc $\{D_r : r \in [0, 1]\} \subseteq \omega(f)$ and Non-Total Disconnectedness

This module formalizes the concluding construction and Proposition~4.3 (plus item~(iii) of the
Abstract) of Section~4 of `arXiv:2502.02778` (`main.tex:528-575`):

1. **Hyperspace arc $\varphi([0, 1]) = \{D_r : r \in [0, 1]\}$** (`main.tex:528-532`):
   `Papers.arxiv_2502_02778.arcDrSet`, `Papers.arxiv_2502_02778.arcDr`, exact Hausdorff
   isometry `Papers.arxiv_2502_02778.hausdorffEDist_arcDr`, embedding
   `Papers.arxiv_2502_02778.isEmbedding_arcDr`, and arc-betweenness
   `Papers.arxiv_2502_02778.isArcBetween_arcDr`.
2. **Realizing every $D_r$ in $\omega(f)$** (`main.tex:539-575`):
   for $r = 0$, $D_0 = \{\mathbf{0}\} = \omega(\mathbf{0}, f)$; for $r \in (0, 1]$,
   `Papers.arxiv_2502_02778.seedPoint` with itinerary $(0, b_1, 0, b_2, \dots)$ satisfies
   `Papers.arxiv_2502_02778.discreteOmegaLimit_fMap_seedPoint :
   discreteOmegaLimit fMap (seedPoint r) = arcDrSet r`.
3. **Proposition 4.3 & Abstract (iii)** (`main.tex:110, 534-575`):
   `Papers.arxiv_2502_02778.range_arcDr_subset_omegaHyperspace`,
   `Papers.arxiv_2502_02778.not_totallyDisconnectedSpace_omegaHyperspace_fMap`,
   `Papers.arxiv_2502_02778.not_totallySeparatedSpace_omegaHyperspace_fMap`, and
   `Papers.arxiv_2502_02778.exists_dendrite_transitive_not_totallyDisconnected_omegaHyperspace`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Arc $\varphi(r) = D_r$ (`main.tex:528-532`): `Papers.arxiv_2502_02778.arcDrSet`,
  `Papers.arxiv_2502_02778.arcDr`, `Papers.arxiv_2502_02778.hausdorffEDist_arcDr`,
  `Papers.arxiv_2502_02778.isEmbedding_arcDr`, `Papers.arxiv_2502_02778.isArcBetween_arcDr`.
- Proposition 4.3 (`main.tex:534-575`): `Papers.arxiv_2502_02778.seedPoint`,
  `Papers.arxiv_2502_02778.discreteOmegaLimit_fMap_seedPoint`,
  `Papers.arxiv_2502_02778.arcDr_mem_omegaHyperspace`,
  `Papers.arxiv_2502_02778.not_totallyDisconnectedSpace_omegaHyperspace_fMap`,
  `Papers.arxiv_2502_02778.not_totallySeparatedSpace_omegaHyperspace_fMap`.
- Abstract (iii) (`main.tex:110`):
  `Papers.arxiv_2502_02778.exists_dendrite_transitive_not_totallyDisconnected_omegaHyperspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace Dynamics PaperLib.Dynamics

section HyperspaceArcDr

/-- The compact subset $D_r = \bigcup_{j=0}^\infty [\mathbf{0}, u_j] \subseteq D_\infty$ with
$u_j \sim (j, r)$ ($D_0 = \{\mathbf{0}\}$), from `main.tex:528`. -/
noncomputable def arcDrSet (r : unitInterval) : Set DInfty :=
  {x : DInfty | ∃ j : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) r.1, x.1 = (beamAt [] j).point t}

lemma arcDrSet_def (r : unitInterval) :
    arcDrSet r =
      {x : DInfty | ∃ j : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) r.1, x.1 = (beamAt [] j).point t} :=
  (rfl)

@[simp, grind =]
lemma mem_arcDrSet_iff {r : unitInterval} {x : DInfty} :
    x ∈ arcDrSet r ↔ ∃ j : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) r.1, x.1 = (beamAt [] j).point t :=
  Iff.rfl

lemma originPt_mem_arcDrSet (r : unitInterval) : originPt ∈ arcDrSet r :=
  ⟨0, 0, ⟨le_rfl, r.2.1⟩,
    by rw [originPt_coe, (beamAt [] 0).point_zero, beamAt_base_eq_starCenter, starCenter_nil]⟩

lemma arcDrSet_zero : arcDrSet 0 = {originPt} := by
  ext x
  rw [mem_arcDrSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, t, ht, htx⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, (beamAt [] j).point_zero, beamAt_base_eq_starCenter, starCenter_nil] at htx
    exact Subtype.ext (htx.trans originPt_coe.symm)
  · rintro rfl
    exact originPt_mem_arcDrSet 0

lemma arcDrSet_mono {r₁ r₂ : unitInterval} (h : r₁ ≤ r₂) : arcDrSet r₁ ⊆ arcDrSet r₂ := by
  rintro x ⟨j, t, ⟨ht0, ht1⟩, htx⟩
  exact ⟨j, t, ⟨ht0, ht1.trans h⟩, htx⟩

lemma isClosed_arcDrSet (r : unitInterval) : IsClosed (arcDrSet r) := by
  let K : ℕ → Set Plane := fun j ↦ (beamAt [] j).point '' Set.Icc (0 : ℝ) r.1
  have hK_closed : ∀ j : ℕ, IsClosed (K j) := fun j ↦
    (isCompact_Icc.image (beamAt [] j).continuous_point).isClosed
  have hr : Tendsto (fun j : ℕ ↦ 2 * (1 / 2 : ℝ) ^ j) atTop (nhds 0) := by
    have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hpow
  have hU_closed : IsClosed (({0} : Set Plane) ∪ ⋃ j : ℕ, K j) := by
    refine isClosed_union_of_dist_tendsto isClosed_singleton hK_closed hr fun j z hz ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hz
    refine ⟨0, rfl, ?_⟩
    rw [← starCenter_nil, ← beamAt_base_eq_starCenter [] j, (beamAt [] j).dist_point_base ht.1]
    have ht1 : t ≤ 1 := ht.2.trans r.2.2
    have hlen : (beamAt [] j).len ≤ 2 * (1 / 2 : ℝ) ^ j := by
      rw [beamAt_nil]
      exact rootBeam_len_le j
    exact (mul_le_of_le_one_left (beamAt [] j).len_pos.le ht1).trans hlen
  have hpre : arcDrSet r = Subtype.val ⁻¹' (({0} : Set Plane) ∪ ⋃ j : ℕ, K j) := by
    ext x
    simp only [mem_arcDrSet_iff, mem_preimage, mem_union, mem_singleton_iff, mem_iUnion,
      mem_image, K]
    constructor
    · rintro ⟨j, t, ht, htx⟩
      exact Or.inr ⟨j, t, ht, htx.symm⟩
    · rintro (hx0 | ⟨j, t, ht, htx⟩)
      · exact hx0 ▸ ⟨0, 0, ⟨le_rfl, r.2.1⟩,
          by rw [(beamAt [] 0).point_zero, beamAt_base_eq_starCenter, starCenter_nil]⟩
      · exact ⟨j, t, ht, htx.symm⟩
  rw [hpre]
  exact hU_closed.preimage continuous_subtype_val

lemma isCompact_arcDrSet (r : unitInterval) : IsCompact (arcDrSet r) :=
  (isClosed_arcDrSet r).isCompact

/-- The hyperspace arc map $\varphi : [0, 1] \to \mathcal{K}(D_\infty)$, $\varphi(r) = D_r$
(`main.tex:530`). -/
noncomputable def arcDr (r : unitInterval) : NonemptyCompacts DInfty :=
  ⟨⟨arcDrSet r, isCompact_arcDrSet r⟩, ⟨originPt, originPt_mem_arcDrSet r⟩⟩

lemma arcDr_def (r : unitInterval) :
    arcDr r = ⟨⟨arcDrSet r, isCompact_arcDrSet r⟩, ⟨originPt, originPt_mem_arcDrSet r⟩⟩ :=
  (rfl)

@[simp, grind =]
lemma coe_arcDr (r : unitInterval) : (arcDr r : Set DInfty) = arcDrSet r :=
  (rfl)

private lemma neg_le_coord_zero_of_mem_arcDrSet {r : unitInterval} {y : DInfty}
    (hy : y ∈ arcDrSet r) : -r.1 ≤ y.1 0 := by
  obtain ⟨j, t, ht, hty⟩ := hy
  rcases j with _ | _ | k
  · rw [hty, beamAt_nil, rootBeam_zero_point, vec2_zero]
    linarith [ht.2]
  · rw [hty, beamAt_nil, rootBeam_one_point, vec2_zero]
    linarith [r.2.1]
  · rw [beamAt_nil] at hty
    have hseg : y.1 ∈ (rootBeam (k + 2)).segment :=
      hty ▸ (rootBeam (k + 2)).point_mem_segment ⟨ht.1, ht.2.trans r.2.2⟩
    have hq := (rootBeam_ge_two_mem_quadrant k hseg).1
    linarith [r.2.1]

private lemma excess_arcDrSet_le {r₁ r₂ : unitInterval} (h : r₁ ≤ r₂) :
    Metric.excess (arcDrSet r₂) (arcDrSet r₁) ≤ edist r₁ r₂ := by
  rw [Metric.excess_le_iff]
  rintro x ⟨j, t, ht, htx⟩
  let t' : ℝ := min t r₁.1
  have ht'0 : 0 ≤ t' := le_min ht.1 r₁.2.1
  have ht'1 : t' ≤ r₁.1 := min_le_right t r₁.1
  have ht'_one : t' ≤ 1 := ht'1.trans r₁.2.2
  let y : DInfty := ⟨(beamAt [] j).point t', DUnionSet_subset_DInftySet
    (beamAt_segment_subset_DUnionSet [] j ((beamAt [] j).point_mem_segment ⟨ht'0, ht'_one⟩))⟩
  have hy : y ∈ arcDrSet r₁ := ⟨j, t', ⟨ht'0, ht'1⟩, rfl⟩
  have hr : (r₁ : ℝ) ≤ (r₂ : ℝ) := h
  have hdist : dist x y ≤ dist r₁ r₂ := by
    rw [Subtype.dist_eq, htx]
    change dist ((beamAt [] j).point t) ((beamAt [] j).point t') ≤ dist r₁ r₂
    rw [(beamAt [] j).dist_point_point]
    have hlen : (beamAt [] j).len ≤ 1 := beamAt_nil j ▸ rootBeam_len_le_one j
    have hdiff : |t - t'| ≤ r₂.1 - r₁.1 := by
      rcases le_total t r₁.1 with hle | hge
      · have heq : t' = t := min_eq_left hle
        rw [heq, sub_self, abs_zero]
        exact sub_nonneg.mpr hr
      · have heq : t' = r₁.1 := min_eq_right hge
        rw [heq, abs_of_nonneg (sub_nonneg.mpr hge)]
        linarith [ht.2]
    have hmul : |t - t'| * (beamAt [] j).len ≤ r₂.1 - r₁.1 :=
      (mul_le_of_le_one_right (abs_nonneg _) hlen).trans hdiff
    have hr_dist : dist r₁ r₂ = r₂.1 - r₁.1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]
    exact hmul.trans_eq hr_dist.symm
  exact (Metric.infEDist_le_edist_of_mem hy).trans (by
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal hdist)

private lemma le_excess_arcDrSet {r₁ r₂ : unitInterval} (h : r₁ ≤ r₂) :
    edist r₁ r₂ ≤ Metric.excess (arcDrSet r₂) (arcDrSet r₁) := by
  let x₀ : DInfty := ⟨(beamAt [] 0).point r₂.1, DUnionSet_subset_DInftySet
    (beamAt_segment_subset_DUnionSet [] 0 ((beamAt [] 0).point_mem_segment r₂.2))⟩
  have hx₀ : x₀ ∈ arcDrSet r₂ := ⟨0, r₂.1, ⟨r₂.2.1, le_rfl⟩, rfl⟩
  have hx₀_coord : x₀.1 0 = -r₂.1 := by
    change (beamAt [] 0).point r₂.1 0 = -r₂.1
    rw [beamAt_nil, rootBeam_zero_point, vec2_zero]
  refine le_trans ?_ (Metric.infEDist_le_excess hx₀)
  refine Metric.le_infEDist.mpr fun y hy ↦ ?_
  have hy0 := neg_le_coord_zero_of_mem_arcDrSet hy
  have hdiff_le : r₂.1 - r₁.1 ≤ y.1 0 - x₀.1 0 := by linarith
  have hr : (r₁ : ℝ) ≤ (r₂ : ℝ) := h
  have hsq : (r₂.1 - r₁.1) ^ 2 ≤ dist x₀ y ^ 2 := by
    have hnonneg : 0 ≤ r₂.1 - r₁.1 := sub_nonneg.mpr hr
    have h1 : (r₂.1 - r₁.1) ^ 2 ≤ (y.1 0 - x₀.1 0) ^ 2 := by nlinarith
    have hnorm : (y.1 0 - x₀.1 0) ^ 2 ≤ ‖y.1 - x₀.1‖ ^ 2 := by
      have hn := plane_norm_sq (y.1 - x₀.1)
      have hsub0 : (y.1 - x₀.1) 0 = y.1 0 - x₀.1 0 := rfl
      rw [hsub0] at hn
      linarith [sq_nonneg ((y.1 - x₀.1) 1)]
    have hdist_eq : ‖y.1 - x₀.1‖ = dist x₀ y := by
      rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
    rw [hdist_eq] at hnorm
    exact h1.trans hnorm
  have hdist : dist r₁ r₂ ≤ dist x₀ y := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]
    nlinarith [dist_nonneg (x := x₀) (y := y), sub_nonneg.mpr hr]
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal hdist

/-- Exact Hausdorff edistance isometry for $\varphi(r) = D_r$:
$d_H(D_{r_1}, D_{r_2}) = |r_1 - r_2|$. -/
theorem hausdorffEDist_arcDr (r₁ r₂ : unitInterval) :
    Metric.hausdorffEDist (arcDr r₁ : Set DInfty) (arcDr r₂ : Set DInfty) = edist r₁ r₂ := by
  wlog h : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [Metric.hausdorffEDist_comm, edist_comm]
    exact this r₂ r₁ (le_of_not_ge h)
  rw [coe_arcDr, coe_arcDr, Metric.hausdorffEDist_eq_max_excess]
  have hex1 : Metric.excess (arcDrSet r₁) (arcDrSet r₂) = 0 :=
    Metric.excess_eq_zero_iff.mpr ((arcDrSet_mono h).trans subset_closure)
  have hex2 : Metric.excess (arcDrSet r₂) (arcDrSet r₁) = edist r₁ r₂ :=
    le_antisymm (excess_arcDrSet_le h) (le_excess_arcDrSet h)
  rw [hex1, hex2]
  exact max_eq_right bot_le

/-- Injectivity of $\varphi : [0, 1] \to \mathcal{K}(D_\infty)$. -/
theorem arcDr_injective : Function.Injective arcDr := fun r₁ r₂ heq ↦ by
  rw [← edist_eq_zero, ← hausdorffEDist_arcDr, heq, Metric.hausdorffEDist_self]

/-- The map $\varphi : [0, 1] \to \mathcal{K}(D_\infty)$ (`arcDr`) is a topological embedding into
the Vietoris/Hausdorff hyperspace (`main.tex:530`). -/
theorem isEmbedding_arcDr : Topology.IsEmbedding arcDr := by
  have hind : (inferInstance : TopologicalSpace unitInterval) =
      @TopologicalSpace.induced _ _ arcDr NonemptyCompacts.topology := by
    rw [← NonemptyCompacts.hausdorff_eq_vietoris (X := DInfty)]
    refine TopologicalSpace.ext_nhds fun r₁ ↦ ?_
    rw [@nhds_induced _ _ (NonemptyCompacts.hausdorff DInfty) arcDr r₁]
    refine Filter.ext fun U ↦ ?_
    rw [EMetric.mem_nhds_iff, Filter.mem_comap]
    constructor
    · rintro ⟨ε, hε, hU⟩
      refine ⟨{L : NonemptyCompacts DInfty |
          Metric.hausdorffEDist (arcDr r₁ : Set DInfty) L < ε},
        NonemptyCompacts.mem_nhds_hausdorff_iff.mpr ⟨ε, hε, fun _ h ↦ h⟩,
        fun r₂ hr₂ ↦ hU (Metric.mem_eball.mpr ?_)⟩
      change Metric.hausdorffEDist (arcDr r₁ : Set DInfty) (arcDr r₂ : Set DInfty) < ε at hr₂
      rwa [hausdorffEDist_arcDr, edist_comm] at hr₂
    · rintro ⟨N, hN, hNU⟩
      obtain ⟨ε, hε, hL⟩ := NonemptyCompacts.mem_nhds_hausdorff_iff.mp hN
      refine ⟨ε, hε, fun r₂ hr₂ ↦ hNU (hL (arcDr r₂) ?_)⟩
      rw [hausdorffEDist_arcDr, edist_comm]
      exact Metric.mem_eball.mp hr₂
  exact ⟨⟨hind⟩, arcDr_injective⟩

/-- $\varphi([0, 1]) = \{D_r : r \in [0, 1]\}$ is an arc in $\mathcal{K}(D_\infty)$ joining
$D_0 = \{\mathbf{0}\}$ and $D_1 = \bigcup_{j=0}^\infty B_j$ (`main.tex:532`). -/
theorem isArcBetween_arcDr : IsArcBetween (Set.range arcDr) (arcDr 0) (arcDr 1) :=
  ⟨arcDr, isEmbedding_arcDr, rfl, rfl, rfl⟩

/-- $\varphi([0, 1])$ is an arc subset of `NonemptyCompacts DInfty`. -/
theorem isArcSubset_range_arcDr : IsArcSubset (Set.range arcDr) :=
  isArcBetween_arcDr.isArcSubset

end HyperspaceArcDr

section SeedPointAndProposition43

/-- Shifted dyadic subsequence coordinate stream `k ↦ (0, n_{k + t})` for `main.tex:547`. -/
noncomputable def stepSeq (r : ℝ) (k t : ℕ) : ℕ × ℕ := (0, dyadicSubseqIdx r (k + t))

/-- Seed point $x_r \sim (0, b_1, 0, b_2, \dots) \in D_\infty$ realizing $D_r$ (`main.tex:547`). -/
noncomputable def seedPoint (r : unitInterval) : DInfty :=
  itinEquiv (.inf (stepSeq r.1 0))

lemma seedPoint_def (r : unitInterval) :
    seedPoint r = itinEquiv (.inf (stepSeq r.1 0)) :=
  (rfl)

/-- Wait times $m_k$ along the forward orbit of `seedPoint r` (`main.tex:552-565`). -/
noncomputable def orbitTime (r : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orbitTime r k + (dyadicExp (dyadicSubseqIdx r k) + 1)

private def tailDrop (σ : ℕ → ℕ × ℕ) (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n, (σ 0).2)
  | t + 1 => σ (t + 1)

private lemma strictMono_orbitTime (r : ℝ) : StrictMono (orbitTime r) :=
  strictMono_nat_of_lt_succ fun k ↦ by dsimp [orbitTime]; omega

private lemma fInfSeq_tailDrop_succ (σ : ℕ → ℕ × ℕ) (d : ℕ) :
    fInfSeq (tailDrop σ (d + 1)) = tailDrop σ d := by
  funext t
  cases t with
  | zero => exact fInfSeq_zero_of_succ rfl
  | succ t' => exact fInfSeq_succ_of_succ rfl t'

private lemma iterate_fInfSeq_tailDrop (σ : ℕ → ℕ × ℕ) :
    ∀ {d n : ℕ}, d ≤ n → fInfSeq^[d] (tailDrop σ n) = tailDrop σ (n - d)
  | 0, n, _ => by simp
  | d + 1, n, hdn => by
    rw [Function.iterate_succ_apply', iterate_fInfSeq_tailDrop σ (by omega : d ≤ n),
      show n - d = (n - (d + 1)) + 1 by omega, fInfSeq_tailDrop_succ]

private lemma fInfSeq_stepSeq (r : ℝ) (k : ℕ) :
    fInfSeq (stepSeq r k) = tailDrop (stepSeq r (k + 1)) (dyadicExp (dyadicSubseqIdx r k)) := by
  funext t
  have h0 : (stepSeq r k 0).1 = 0 := rfl
  cases t with
  | zero =>
    rw [fInfSeq_zero_of_zero h0]
    simp [stepSeq, tailDrop]
  | succ t' =>
    rw [fInfSeq_succ_of_zero h0]
    simp only [stepSeq, tailDrop]
    congr 2
    omega

private lemma iterate_fInfSeq_stepSeq_le (r : ℝ) (k d : ℕ)
    (hd : d ≤ dyadicExp (dyadicSubseqIdx r k)) :
    fInfSeq^[d + 1] (stepSeq r k) =
      tailDrop (stepSeq r (k + 1)) (dyadicExp (dyadicSubseqIdx r k) - d) := by
  rw [Function.iterate_succ_apply, fInfSeq_stepSeq, iterate_fInfSeq_tailDrop _ hd]

private lemma iterate_fInfSeq_stepSeq_full (r : ℝ) (k : ℕ) :
    fInfSeq^[dyadicExp (dyadicSubseqIdx r k) + 1] (stepSeq r k) = stepSeq r (k + 1) := by
  rw [iterate_fInfSeq_stepSeq_le r k (dyadicExp (dyadicSubseqIdx r k)) le_rfl, Nat.sub_self]
  funext t
  cases t <;> rfl

private lemma iterate_fMap_itinEquiv (n : ℕ) (ι : DendriteItin) :
    fMap^[n] (itinEquiv ι) = itinEquiv (fItin^[n] ι) := by
  induction n generalizing ι with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, fMap_itinEquiv, ih, Function.iterate_succ_apply]

private lemma iterate_fItin_inf (n : ℕ) (σ : ℕ → ℕ × ℕ) :
    fItin^[n] (.inf σ) = .inf (fInfSeq^[n] σ) := by
  induction n generalizing σ with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, fItin_inf, ih, Function.iterate_succ_apply]

/-- At wait time $m_k$, `fMap^[m_k] (seedPoint r)` has shifted itinerary
`(0, b_{k+1}, 0, b_{k+2}, ...)` (`main.tex:563-566`). -/
lemma iterate_fMap_seedPoint_orbitTime (r : unitInterval) (k : ℕ) :
    fMap^[orbitTime r.1 k] (seedPoint r) = itinEquiv (.inf (stepSeq r.1 k)) := by
  rw [seedPoint_def, iterate_fMap_itinEquiv, iterate_fItin_inf]
  congr 2
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orbitTime, Nat.add_comm (orbitTime r.1 k), Function.iterate_add_apply, ih,
      iterate_fInfSeq_stepSeq_full]

private lemma exists_orbitTime_interval (r : ℝ) :
    ∀ m : ℕ, ∃ k : ℕ, orbitTime r k ≤ m ∧ m < orbitTime r (k + 1)
  | 0 => ⟨0, le_rfl, by simp [orbitTime]⟩
  | m + 1 => by
    obtain ⟨k, hk_lo, hk_hi⟩ := exists_orbitTime_interval r m
    by_cases hlt : m + 1 < orbitTime r (k + 1)
    · exact ⟨k, by omega, hlt⟩
    · have heq : m + 1 = orbitTime r (k + 1) := by omega
      have hlt' : orbitTime r (k + 1) < orbitTime r (k + 2) :=
        strictMono_orbitTime r (Nat.lt_succ_self (k + 1))
      exact ⟨k + 1, heq.ge, heq ▸ hlt'⟩

private lemma orbit_dichotomy (r : unitInterval) (m : ℕ) :
    (∃ k : ℕ, m = orbitTime r.1 k ∧
        fMap^[m] (seedPoint r) ∈ subDendriteEa (dyadicSubseqIdx r.1 k)) ∨
      (∃ n : ℕ, 1 ≤ n ∧ fMap^[m] (seedPoint r) ∈ branchE n) := by
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_orbitTime_interval r.1 m
  rcases eq_or_lt_of_le hk_lo with rfl | hlt
  · refine Or.inl ⟨k, rfl, ?_⟩
    rw [iterate_fMap_seedPoint_orbitTime, subDendriteEa_eq_starCone, mem_preimage,
      mem_starCone_itin_iff]
    refine Or.inr (Or.inr ⟨stepSeq r.1 k, ?_, rfl⟩)
    rw [List.length_singleton, prefixOf_succ, prefixOf_zero, List.nil_append]
    rfl
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hd_lt : d < dyadicExp (dyadicSubseqIdx r.1 k) := by
      dsimp [orbitTime] at hk_hi
      omega
    let n : ℕ := dyadicExp (dyadicSubseqIdx r.1 k) - d
    have hn : 1 ≤ n := by omega
    refine Or.inr ⟨n, hn, ?_⟩
    have hm_eq : m = (d + 1) + orbitTime r.1 k := by omega
    rw [hm_eq, Function.iterate_add_apply, iterate_fMap_seedPoint_orbitTime,
      iterate_fMap_itinEquiv, iterate_fItin_inf,
      iterate_fInfSeq_stepSeq_le r.1 k d hd_lt.le]
    rw [mem_branchE_iff, mem_beamCone_itin_iff]
    refine Or.inr (Or.inr (Or.inr ⟨tailDrop (stepSeq r.1 (k + 1)) n, ?_, rfl⟩))
    rw [List.length_nil, Nat.zero_add, prefixOf_succ, prefixOf_zero, List.nil_append,
      List.nil_append]
    rfl

private lemma branchC_zero_eq_compl_iUnion_branchE_ge :
    (⋃ (n : ℕ), ⋃ (_ : 1 ≤ n), branchE n : Set DInfty) = (branchC 0)ᶜ := by
  ext y
  simp only [mem_iUnion, exists_prop, mem_compl_iff]
  constructor
  · rintro ⟨n, hn, hyn⟩ hy0
    have hy0_e : y ∈ branchE 0 := mem_branchE_iff.mpr (mem_branchC_iff.mp hy0).1
    have hy_sing : y ∈ ({originPt} : Set DInfty) :=
      branchE_inter_eq (by omega : 0 ≠ n) ▸ ⟨hy0_e, hyn⟩
    exact originPt_notMem_branchC 0 (mem_singleton_iff.mp hy_sing ▸ hy0)
  · intro hy0
    by_cases hy_orig : y = originPt
    · exact ⟨1, le_rfl, hy_orig ▸ originPt_mem_branchE 1⟩
    · have hy_compl : y ∈ ({originPt}ᶜ : Set DInfty) := hy_orig
      rw [← iUnion_branchC_eq_compl, mem_iUnion] at hy_compl
      obtain ⟨n, hyn⟩ := hy_compl
      have hn : n ≠ 0 := fun h ↦ hy0 (h ▸ hyn)
      exact ⟨n, by omega, mem_branchE_iff.mpr (mem_branchC_iff.mp hyn).1⟩

private lemma branchE_zero_inter_omega_subset (r : unitInterval) (hr0 : 0 < r.1) :
    discreteOmegaLimit fMap (seedPoint r) ∩ branchE 0 ⊆
      {x : DInfty | ∃ t ∈ Set.Icc (0 : ℝ) r.1, x.1 = (beamAt [] 0).point t} := by
  let B₀_r : Set DInfty :=
    {x : DInfty | ∃ t ∈ Set.Icc (0 : ℝ) r.1, x.1 = (beamAt [] 0).point t}
  have hB₀_closed : IsClosed B₀_r := by
    have hpre : B₀_r = Subtype.val ⁻¹' ((beamAt [] 0).point '' Set.Icc (0 : ℝ) r.1) := by
      ext x
      simp only [B₀_r, mem_ofPred_eq, mem_preimage, mem_image]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
    rw [hpre]
    exact (isCompact_Icc.image (beamAt [] 0).continuous_point).isClosed.preimage
      continuous_subtype_val
  intro x₀ ⟨hx_omega, hx_E₀⟩
  by_contra hx_not
  have hx_C₀ : x₀ ∈ branchC 0 := by
    refine mem_branchC_iff.mpr ⟨mem_branchE_iff.mp hx_E₀, fun h0 ↦ hx_not ?_⟩
    exact ⟨0, ⟨le_rfl, r.2.1⟩,
      by rw [h0, (beamAt [] 0).point_zero, beamAt_base_eq_starCenter, starCenter_nil]⟩
  let W : Set DInfty := branchC 0 ∩ B₀_rᶜ
  have hW_open : IsOpen W := (isOpen_branchC 0).inter hB₀_closed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open x₀ ⟨hx_C₀, hx_not⟩
  have htend_idx : Tendsto (dyadicSubseqIdx r.1) atTop atTop :=
    (strictMono_dyadicSubseqIdx hr0).tendsto_atTop
  have htend_diam : Tendsto (fun k : ℕ ↦ Metric.diam (subDendriteEa (dyadicSubseqIdx r.1 k)))
      atTop (nhds 0) :=
    tendsto_diam_subDendriteEa.comp htend_idx
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_diam.eventually (gt_mem_nhds (half_pos hε)))
  have hU_nhds : Metric.ball x₀ (ε / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hε)
  obtain ⟨m, hm_ge, hm_ball⟩ :=
    mem_discreteOmegaLimit_iff_frequently_one_le.mp hx_omega _ hU_nhds
      (max 1 (orbitTime r.1 K)) (le_max_left 1 (orbitTime r.1 K))
  rcases orbit_dichotomy r m with ⟨k, rfl, hm_Ea⟩ | ⟨n, hn1, hm_En⟩
  · have hk_ge : K ≤ k := (strictMono_orbitTime r.1).le_iff_le.mp
      (le_trans (le_max_right 1 (orbitTime r.1 K)) hm_ge)
    let e_k : DInfty := dyadicPointB0 (dyadicSubseqIdx r.1 k)
    have he_k_Ea : e_k ∈ subDendriteEa (dyadicSubseqIdx r.1 k) := by
      rw [subDendriteEa_eq_starCone, mem_preimage, dyadicPointB0_eq_starCenter]
      exact starCenter_mem_starCone _
    have he_k_B0 : e_k ∈ B₀_r :=
      ⟨dyadicSubseq r.1 k, ⟨(dyadicSubseq_pos r.1 k).le, dyadicSubseq_le hr0 k⟩,
        (dyadicPointB0_coe _).trans (by rw [dyadicSubseq_def])⟩
    have hdist_ek : dist (fMap^[orbitTime r.1 k] (seedPoint r)) e_k < ε / 2 := by
      have hdiam_eq : Metric.diam (subDendriteEa (dyadicSubseqIdx r.1 k)) ≥
          dist (fMap^[orbitTime r.1 k] (seedPoint r)) e_k := by
        refine Metric.dist_le_diam_of_mem ?_ hm_Ea he_k_Ea
        rw [subDendriteEa_eq_starCone]
        exact ((starCone_isClosed _).preimage continuous_subtype_val).isCompact.isBounded
      exact hdiam_eq.trans_lt (hK k hk_ge)
    have hdist_x0_ek : ε ≤ dist x₀ e_k := by
      by_contra hlt
      rw [not_le] at hlt
      exact (hball (Metric.mem_ball'.mpr hlt)).2 he_k_B0
    have htri := dist_triangle x₀ (fMap^[orbitTime r.1 k] (seedPoint r)) e_k
    rw [Metric.mem_ball'] at hm_ball
    linarith
  · have hm_not_C0 : fMap^[m] (seedPoint r) ∉ branchC 0 := by
      have hm_union : fMap^[m] (seedPoint r) ∈
          (⋃ (n : ℕ), ⋃ (_ : 1 ≤ n), branchE n : Set DInfty) :=
        mem_iUnion₂.mpr ⟨n, hn1, hm_En⟩
      rw [branchC_zero_eq_compl_iUnion_branchE_ge, mem_compl_iff] at hm_union
      exact hm_union
    have hm_W : fMap^[m] (seedPoint r) ∈ W :=
      hball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hm_ball).trans (half_lt_self hε)))
    exact hm_not_C0 hm_W.1

private lemma beam0_arc_subset_omega (r : unitInterval) (hr0 : 0 < r.1) :
    {x : DInfty | ∃ t ∈ Set.Icc (0 : ℝ) r.1, x.1 = (beamAt [] 0).point t} ⊆
      discreteOmegaLimit fMap (seedPoint r) := by
  rintro x ⟨t, ht, htx⟩
  have ht_lim : t ∈ seqOmegaLimit (dyadicSubseq r.1) := by
    rw [seqOmegaLimit_dyadicSubseq hr0 r.2.2]
    exact ht
  obtain ⟨_, φ, hφ_mono, hφ_lim⟩ := mem_seqOmegaLimit_iff.mp ht_lim
  let seqTime : ℕ → ℕ := fun j ↦ orbitTime r.1 (φ j)
  have hseq_mono : StrictMono seqTime := (strictMono_orbitTime r.1).comp hφ_mono
  have hidx_lim : Tendsto (fun j ↦ dyadicSubseqIdx r.1 (φ j)) atTop atTop :=
    ((strictMono_dyadicSubseqIdx hr0).comp hφ_mono).tendsto_atTop
  have hdiam_lim : Tendsto (fun j ↦ Metric.diam (subDendriteEa (dyadicSubseqIdx r.1 (φ j))))
      atTop (nhds 0) :=
    tendsto_diam_subDendriteEa.comp hidx_lim
  have hpt_lim : Tendsto (fun j ↦ dist (dyadicPointB0 (dyadicSubseqIdx r.1 (φ j))) x)
      atTop (nhds 0) := by
    have hsub : Tendsto (fun j ↦ |dyadicSubseq r.1 (φ j) - t|) atTop (nhds 0) := by
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hφ_lim
    have hmul : Tendsto (fun j ↦ |dyadicSubseq r.1 (φ j) - t| * (beamAt [] 0).len)
        atTop (nhds (0 * (beamAt [] 0).len)) :=
      hsub.mul tendsto_const_nhds
    rw [zero_mul] at hmul
    refine hmul.congr fun j ↦ ?_
    rw [Subtype.dist_eq, dyadicPointB0_coe, htx, (beamAt [] 0).dist_point_point,
      dyadicSubseq_def]
  have hdist_lim : Tendsto (fun j ↦ dist (fMap^[seqTime j] (seedPoint r)) x) atTop (nhds 0) := by
    have hsum : Tendsto (fun j ↦
        Metric.diam (subDendriteEa (dyadicSubseqIdx r.1 (φ j))) +
          dist (dyadicPointB0 (dyadicSubseqIdx r.1 (φ j))) x) atTop (nhds 0) := by
      simpa using hdiam_lim.add hpt_lim
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hsum
    have h1 : fMap^[seqTime j] (seedPoint r) ∈ subDendriteEa (dyadicSubseqIdx r.1 (φ j)) := by
      dsimp [seqTime]
      rw [iterate_fMap_seedPoint_orbitTime, subDendriteEa_eq_starCone, mem_preimage,
        mem_starCone_itin_iff]
      refine Or.inr (Or.inr ⟨stepSeq r.1 (φ j), ?_, rfl⟩)
      rw [List.length_singleton, prefixOf_succ, prefixOf_zero, List.nil_append]
      rfl
    have h2 : dyadicPointB0 (dyadicSubseqIdx r.1 (φ j)) ∈
        subDendriteEa (dyadicSubseqIdx r.1 (φ j)) := by
      rw [subDendriteEa_eq_starCone, mem_preimage, dyadicPointB0_eq_starCenter]
      exact starCenter_mem_starCone _
    have hbd : Bornology.IsBounded (subDendriteEa (dyadicSubseqIdx r.1 (φ j))) := by
      rw [subDendriteEa_eq_starCone]
      exact ((starCone_isClosed _).preimage continuous_subtype_val).isCompact.isBounded
    have hd1 := Metric.dist_le_diam_of_mem hbd h1 h2
    exact (dist_triangle _ (dyadicPointB0 (dyadicSubseqIdx r.1 (φ j))) x).trans
      (add_le_add hd1 le_rfl)
  have hlim_x : Tendsto (fun j ↦ fMap^[seqTime j] (seedPoint r)) atTop (nhds x) :=
    tendsto_iff_dist_tendsto_zero.mpr hdist_lim
  rw [mem_discreteOmegaLimit_iff_frequently_one_le]
  intro U hU N _
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim_x.eventually hU)
  refine ⟨seqTime (max J N), (le_max_right J N).trans (hseq_mono.id_le _),
    hJ _ (le_max_left J N)⟩

private lemma arcDrSet_subset_omega (r : unitInterval) (hr0 : 0 < r.1) :
    arcDrSet r ⊆ discreteOmegaLimit fMap (seedPoint r) := by
  have hrec : ∀ s : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) r.1,
      ∀ x : DInfty, x.1 = (beamAt [] s).point t → x ∈ discreteOmegaLimit fMap (seedPoint r) := by
    intro s
    induction s with
    | zero =>
      intro t ht x htx
      exact beam0_arc_subset_omega r hr0 ⟨t, ht, htx⟩
    | succ s ih =>
      intro t ht x htx
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · have hx0 : x = originPt := Subtype.ext <| by
          rw [htx, (beamAt [] (s + 1)).point_zero, beamAt_base_eq_starCenter, starCenter_nil,
            originPt_coe]
        rw [hx0]
        exact ih 0 ⟨le_rfl, r.2.1⟩ originPt (by
          rw [originPt_coe, (beamAt [] s).point_zero, beamAt_base_eq_starCenter, starCenter_nil])
      · let y : DInfty := ⟨(beamAt [] s).point t, DUnionSet_subset_DInftySet
          (beamAt_segment_subset_DUnionSet [] s ((beamAt [] s).point_mem_segment
            ⟨ht0.le, ht.2.trans r.2.2⟩))⟩
        have hy_omega : y ∈ discreteOmegaLimit fMap (seedPoint r) := ih t ht y rfl
        have hy_img : y ∈ fMap '' discreteOmegaLimit fMap (seedPoint r) := by
          rwa [image_discreteOmegaLimit_eq continuous_fMap]
        obtain ⟨z, hz_omega, hfz⟩ := hy_img
        have hy_ne0 : y ≠ originPt := fun h0 ↦ by
          have hp : (beamAt [] s).point t = (beamAt [] s).point 0 := by
            calc (beamAt [] s).point t = y.1 := rfl
              _ = originPt.1 := congrArg Subtype.val h0
              _ = 0 := originPt_coe
              _ = (beamAt [] s).point 0 := by
                rw [(beamAt [] s).point_zero, beamAt_base_eq_starCenter, starCenter_nil]
          exact ht0.ne' ((beamAt [] s).point_injective hp)
        have hz_not_E0 : z ∉ branchE 0 := fun hz_E0 ↦ by
          have hz_B0 := branchE_zero_inter_omega_subset r hr0 ⟨hz_omega, hz_E0⟩
          obtain ⟨t', ht', htz⟩ := hz_B0
          have hz_seg : z ∈ (Subtype.val ⁻¹' (beamAt [] 0).segment : Set DInfty) := by
            rw [mem_preimage, htz]
            exact (beamAt [] 0).point_mem_segment ⟨ht'.1, ht'.2.trans r.2.2⟩
          have hf_eq0 : fMap z ∈ ({originPt} : Set DInfty) :=
            fMap_image_B0 ▸ mem_image_of_mem fMap hz_seg
          exact hy_ne0 (hfz.symm.trans (mem_singleton_iff.mp hf_eq0))
        obtain ⟨n, hzn⟩ := mem_iUnion_branchE_eq_univ z
        have hn0 : n ≠ 0 := fun h ↦ hz_not_E0 (h ▸ hzn)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        obtain ⟨hfz_Em, hshift_z⟩ := fMap_mem_branchE_of_succ hzn
        rw [hfz] at hfz_Em hshift_z
        have hy_Es : y ∈ branchE s :=
          beamSegment_subset_branchE s ((beamAt [] s).point_mem_segment ⟨ht0.le, ht.2.trans r.2.2⟩)
        have hms : m = s := by
          by_contra hne
          exact hy_ne0 (mem_singleton_iff.mp (branchE_inter_eq hne ▸ ⟨hfz_Em, hy_Es⟩))
        subst hms
        have hy_itin : y = itinEquiv (.fin [] m ⟨t, ht0, ht.2.trans r.2.2⟩) :=
          Subtype.ext (by rw [coe_itinEquiv, evalItin_fin])
        have hx_itin : x = itinEquiv (.fin [] (m + 1) ⟨t, ht0, ht.2.trans r.2.2⟩) :=
          Subtype.ext (by rw [coe_itinEquiv, evalItin_fin, htx])
        have hshift_y : shiftOne y = x := by
          rw [hy_itin, shiftOne_itinEquiv, shiftOneItin_fin_nil, ← hx_itin]
        rw [← hshift_z, hshift_y] at hz_omega
        exact hz_omega
  rintro x ⟨s, t, ht, htx⟩
  exact hrec s t ht x htx

private lemma iterate_shiftOne_itin_fin_nil (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    shiftOne^[n] (itinEquiv (.fin [] 0 r)) = itinEquiv (.fin [] n r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, shiftOne_itinEquiv, shiftOneItin_fin_nil]

private lemma iterate_shiftOne_originPt (n : ℕ) : shiftOne^[n] originPt = originPt := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, shiftOne_originPt]

/-- **Claim inside Proposition 4.3** (`main.tex:550-574`): for every $r \in (0, 1]$,
$\omega(x_r, f) = D_r$. -/
theorem discreteOmegaLimit_fMap_seedPoint {r : unitInterval} (hr0 : 0 < r.1) :
    discreteOmegaLimit fMap (seedPoint r) = arcDrSet r := by
  refine Subset.antisymm ?_ (arcDrSet_subset_omega r hr0)
  intro y hy_omega
  obtain ⟨n, hyn⟩ := mem_iUnion_branchE_eq_univ y
  obtain ⟨hf_E0, hshift⟩ := iterate_fMap_mem_iUnion_branchE n n y le_rfl hyn
  rw [Nat.sub_self] at hf_E0
  have hf_omega : fMap^[n] y ∈ discreteOmegaLimit fMap (seedPoint r) := by
    rw [← iterate_image_discreteOmegaLimit_eq continuous_fMap (seedPoint r) n]
    exact mem_image_of_mem _ hy_omega
  obtain ⟨t, ht, hft⟩ := branchE_zero_inter_omega_subset r hr0 ⟨hf_omega, hf_E0⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hf0 : fMap^[n] y = originPt := Subtype.ext <| by
      rw [hft, (beamAt [] 0).point_zero, beamAt_base_eq_starCenter, starCenter_nil, originPt_coe]
    rw [hf0, iterate_shiftOne_originPt] at hshift
    rw [← hshift]
    exact originPt_mem_arcDrSet r
  · have hfitin : fMap^[n] y = itinEquiv (.fin [] 0 ⟨t, ht0, ht.2.trans r.2.2⟩) :=
      Subtype.ext (by rw [coe_itinEquiv, evalItin_fin, hft])
    rw [hfitin, iterate_shiftOne_itin_fin_nil] at hshift
    refine ⟨n, t, ht, ?_⟩
    rw [← hshift, coe_itinEquiv, evalItin_fin]

/-- For every $r \in [0, 1]$, $D_r \in \omega(f)$. -/
theorem arcDr_mem_omegaHyperspace (r : unitInterval) : arcDr r ∈ omegaHyperspace fMap := by
  rw [mem_omegaHyperspace_iff]
  rcases eq_or_lt_of_le r.2.1 with hr0 | hr0
  · have hr_zero : r = 0 := Subtype.ext hr0.symm
    subst hr_zero
    refine ⟨originPt, ?_⟩
    rw [coe_arcDr, arcDrSet_zero, discreteOmegaLimit_fMap_eq_origin_of_mem_DLevel 0
      (originPt_coe.symm ▸ zero_mem_DLevel 0)]
  · exact ⟨seedPoint r, (discreteOmegaLimit_fMap_seedPoint hr0).symm⟩

/-- Every element of the arc $\varphi([0, 1]) = \{D_r : r \in [0, 1]\}$ belongs to $\omega(f)$. -/
theorem range_arcDr_subset_omegaHyperspace : Set.range arcDr ⊆ omegaHyperspace fMap := by
  rintro _ ⟨r, rfl⟩
  exact arcDr_mem_omegaHyperspace r

private lemma omegaArc_connected :
    IsConnected (Set.range fun r : unitInterval ↦
      (⟨arcDr r, arcDr_mem_omegaHyperspace r⟩ : omegaHyperspace fMap)) := by
  have hcont : Continuous fun r : unitInterval ↦
      (⟨arcDr r, arcDr_mem_omegaHyperspace r⟩ : omegaHyperspace fMap) :=
    isEmbedding_arcDr.continuous.subtype_mk _
  exact isConnected_range hcont

private lemma omegaArc_nontrivial :
    (Set.range fun r : unitInterval ↦
      (⟨arcDr r, arcDr_mem_omegaHyperspace r⟩ : omegaHyperspace fMap)).Nontrivial := by
  refine ⟨⟨arcDr 0, arcDr_mem_omegaHyperspace 0⟩, mem_range_self 0,
    ⟨arcDr 1, arcDr_mem_omegaHyperspace 1⟩, mem_range_self 1, fun h ↦ ?_⟩
  exact arcDr_injective.ne zero_ne_one (congrArg Subtype.val h)

/-- **Proposition 4.3** (`main.tex:534-575`): the hyperspace $\omega(f)$ of the transitive dendrite
map `fMap : DInfty → DInfty` is not totally disconnected. -/
theorem not_totallyDisconnectedSpace_omegaHyperspace_fMap :
    ¬ TotallyDisconnectedSpace (omegaHyperspace fMap) := by
  intro hTD
  have hsub : (Set.range fun r : unitInterval ↦
      (⟨arcDr r, arcDr_mem_omegaHyperspace r⟩ : omegaHyperspace fMap)).Subsingleton :=
    hTD.isTotallyDisconnected_univ _ (subset_univ _) omegaArc_connected.isPreconnected
  obtain ⟨x, _, y, _, hne⟩ := omegaArc_nontrivial
  exact hne (hsub (by assumption) (by assumption))

/-- **Proposition 4.3** (separation formulation, `main.tex:130-133, 534-575`): the hyperspace
$\omega(f)$ is not totally separated. -/
theorem not_totallySeparatedSpace_omegaHyperspace_fMap :
    ¬ TotallySeparatedSpace (omegaHyperspace fMap) := by
  intro hTS
  exact not_totallyDisconnectedSpace_omegaHyperspace_fMap
    (@TotallySeparatedSpace.totallyDisconnectedSpace _ _ hTS)

/-- **Abstract (iii) & Proposition 4.3** (`main.tex:110, 534-575`): there exists a dendrite $D$
(namely Ważewski's universal dendrite $D_\infty$) and a continuous, mixing, and positively
topologically transitive map $f : D \to D$ such that $\omega(f)$ contains an arc and is neither
totally disconnected nor totally separated. -/
theorem exists_dendrite_transitive_not_totallyDisconnected_omegaHyperspace :
    ∃ (D : Type) (_ : TopologicalSpace D) (f : D → D),
      IsDendrite D ∧ Continuous f ∧ IsTopologicallyMixing f ∧
        IsPosTopologicallyTransitive f ∧ IsTopologicallyTransitive f ∧
        (∃ (A : Set (NonemptyCompacts D)) (a b : NonemptyCompacts D),
          A ⊆ omegaHyperspace f ∧ IsArcBetween A a b) ∧
        ¬ TotallyDisconnectedSpace (omegaHyperspace f) ∧
        ¬ TotallySeparatedSpace (omegaHyperspace f) :=
  ⟨DInfty, inferInstance, fMap, isDendrite_DInfty, continuous_fMap,
    isTopologicallyMixing_fMap, isPosTopologicallyTransitive_fMap, isTopologicallyTransitive_fMap,
    ⟨Set.range arcDr, arcDr 0, arcDr 1, range_arcDr_subset_omegaHyperspace, isArcBetween_arcDr⟩,
    not_totallyDisconnectedSpace_omegaHyperspace_fMap,
    not_totallySeparatedSpace_omegaHyperspace_fMap⟩

end SeedPointAndProposition43

end Papers.arxiv_2502_02778
