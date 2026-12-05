module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "General
   Perturbation Resilient Dynamic String-Averaging for Inconsistent Problems with
   Superiorization", arXiv:2507.00717, https://arxiv.org/abs/2507.00717. Original paper
   copyright (c) 2025 Kay Barshad, Yair Censor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Paracontraction
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Bounded Regularity and Approximately Shrinking Operators

Formalization of Section 3 of Kay Barshad and Yair Censor, *"General Perturbation Resilient
Dynamic String-Averaging for Inconsistent Problems with Superiorization"* (`arXiv:2507.00717`),
developing bounded regularity for families of closed convex subsets of a real Hilbert space and
approximate shrinking for quasi-nonexpansive operators under standard Lean axioms.

## Main declarations

- `IsBoundedlyRegular`, `isBoundedlyRegular_def`, `isBoundedlyRegular_iff`,
  `IsBoundedlyRegular.tendsto_infDist_iInter`, `isBoundedlyRegular_of_subsingleton`,
  `isBoundedlyRegular_singleton`: bounded regularity of an indexed family of subsets.
- `isCompact_closedBall_inter_of_locallyCompactSpace_convex`,
  `locallyCompactSpace_of_forall_isCompact_closedBall_inter`,
  `locallyCompactSpace_iff_forall_isCompact_closedBall_inter`: equivalence of local compactness
  and bounded compactness for closed convex subsets of a real normed space.
- `IsBoundedlyRegular.of_exists_locallyCompactSpace`,
  `IsBoundedlyRegular.of_finiteDimensional`: sufficient conditions for bounded regularity of a
  family of nonempty closed convex sets with nonempty intersection via weak sequential
  compactness, metric projection, and bounded compactness.
- `IsApproximatelyShrinking`, `isApproximatelyShrinking_def`, `isApproximatelyShrinking_iff`,
  `IsApproximatelyShrinking.isQuasiNonexpansive`,
  `IsApproximatelyShrinking.tendsto_infDist_fixedPoints`: approximately shrinking
  quasi-nonexpansive operators.

## Source correspondence

Anchored to `GDSA_revised-JOTA-150625.tex`, Section 3 (lines 927–1097):
- Definition 3.1: `IsBoundedlyRegular`, `isBoundedlyRegular_def`, `isBoundedlyRegular_iff`.
- Proposition 3.2(i)–(ii): `IsBoundedlyRegular.of_exists_locallyCompactSpace`,
  `IsBoundedlyRegular.of_finiteDimensional`.
- Remark 3.3 (local and bounded compactness, lines 1031–1036):
  `isCompact_closedBall_inter_of_locallyCompactSpace_convex`,
  `locallyCompactSpace_of_forall_isCompact_closedBall_inter`,
  `locallyCompactSpace_iff_forall_isCompact_closedBall_inter`.
- Definition 3.5 (approximate shrinking, lines 1078–1085): `IsApproximatelyShrinking`,
  `isApproximatelyShrinking_def`, `isApproximatelyShrinking_iff`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2507_00717

/-! ### Bounded Regularity -/

section BoundedRegularity

/-- A family `(C i)_{i \in \iota}` of subsets of `H` with nonempty index set `ι` and nonempty
intersection `\bigcap_i C_i` is *boundedly regular* if for every bounded sequence `(x_k)` in `H`
satisfying `d(x_k, C_i) \to 0` for each `i`, the distance to the intersection satisfies
`d(x_k, \bigcap_i C_i) \to 0`. -/
def IsBoundedlyRegular {H : Type*} [PseudoMetricSpace H] {ι : Type*} (C : ι → Set H) : Prop :=
  Nonempty ι ∧ (⋂ i, C i).Nonempty ∧
    ∀ x : ℕ → H, Bornology.IsBounded (range x) →
      (∀ i : ι, Tendsto (fun k ↦ Metric.infDist (x k) (C i)) atTop (𝓝 0)) →
      Tendsto (fun k ↦ Metric.infDist (x k) (⋂ i, C i)) atTop (𝓝 0)

/-- Definitional equality for `IsBoundedlyRegular`. -/
theorem isBoundedlyRegular_def {H : Type*} [PseudoMetricSpace H] {ι : Type*} (C : ι → Set H) :
    IsBoundedlyRegular C =
      (Nonempty ι ∧ (⋂ i, C i).Nonempty ∧
        ∀ x : ℕ → H, Bornology.IsBounded (range x) →
          (∀ i : ι, Tendsto (fun k ↦ Metric.infDist (x k) (C i)) atTop (𝓝 0)) →
          Tendsto (fun k ↦ Metric.infDist (x k) (⋂ i, C i)) atTop (𝓝 0)) :=
  rfl

/-- Sequential distance characterization of `IsBoundedlyRegular`. -/
@[simp, grind =]
theorem isBoundedlyRegular_iff {H : Type*} [PseudoMetricSpace H] {ι : Type*}
    {C : ι → Set H} :
    IsBoundedlyRegular C ↔
      Nonempty ι ∧ (⋂ i, C i).Nonempty ∧
        ∀ x : ℕ → H, Bornology.IsBounded (range x) →
          (∀ i : ι, Tendsto (fun k ↦ Metric.infDist (x k) (C i)) atTop (𝓝 0)) →
          Tendsto (fun k ↦ Metric.infDist (x k) (⋂ i, C i)) atTop (𝓝 0) :=
  Iff.rfl

/-- Applying bounded regularity to a bounded sequence approaching each member of the family. -/
theorem IsBoundedlyRegular.tendsto_infDist_iInter {H : Type*} [PseudoMetricSpace H]
    {ι : Type*} {C : ι → Set H} (hC : IsBoundedlyRegular C) {x : ℕ → H}
    (hx_bdd : Bornology.IsBounded (range x))
    (hx_dist : ∀ i : ι, Tendsto (fun k ↦ Metric.infDist (x k) (C i)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Metric.infDist (x k) (⋂ i, C i)) atTop (𝓝 0) :=
  hC.2.2 x hx_bdd hx_dist

/-- Any nonempty subsingleton-indexed family of nonempty sets is boundedly regular. -/
theorem isBoundedlyRegular_of_subsingleton {H : Type*} [PseudoMetricSpace H] {ι : Type*}
    [Nonempty ι] [Subsingleton ι] {C : ι → Set H} (hC_ne : ∀ i, (C i).Nonempty) :
    IsBoundedlyRegular C := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinter : (⋂ i : ι, C i) = C i₀ := by
    ext y
    simp only [mem_iInter]
    exact ⟨fun hy ↦ hy i₀, fun hy i ↦ Subsingleton.elim i i₀ ▸ hy⟩
  refine ⟨⟨i₀⟩, hinter ▸ hC_ne i₀, fun x _ hx_dist ↦ ?_⟩
  simpa only [hinter] using hx_dist i₀

/-- A single nonempty set forms a boundedly regular family. -/
theorem isBoundedlyRegular_singleton {H : Type*} [PseudoMetricSpace H] {S : Set H}
    (hS : S.Nonempty) : IsBoundedlyRegular (fun _ : Unit ↦ S) :=
  isBoundedlyRegular_of_subsingleton fun _ ↦ hS

end BoundedRegularity

/-! ### Equivalence of Local Compactness and Bounded Compactness -/

section BoundedCompactness

/-- For a closed convex subset `C` of a real normed space, local compactness of `C` (with the
subspace topology) implies bounded compactness: every intersection `closedBall z₀ R ∩ C` is
compact. -/
theorem isCompact_closedBall_inter_of_locallyCompactSpace_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_lc : LocallyCompactSpace C) (z₀ : E) (R : ℝ) :
    IsCompact (Metric.closedBall z₀ R ∩ C) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp only [inter_empty, isCompact_empty]
  · obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (⟨c, hc⟩ : C)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hK_nhds
    have hcr_sub : IsCompact (Metric.closedBall (⟨c, hc⟩ : C) r) :=
      hK_comp.of_isClosed_subset Metric.isClosed_closedBall hr_sub
    have hcr : IsCompact (Metric.closedBall c r ∩ C) := by
      have himg : Subtype.val '' Metric.closedBall (⟨c, hc⟩ : C) r =
          Metric.closedBall c r ∩ C := by
        ext y
        simp only [mem_image, Metric.mem_closedBall, Subtype.dist_eq, mem_inter_iff]
        exact ⟨fun ⟨a, hdist, ha⟩ ↦ ⟨ha ▸ hdist, ha ▸ a.2⟩,
          fun ⟨hdist, hy⟩ ↦ ⟨⟨y, hy⟩, hdist, rfl⟩⟩
      rw [← himg]
      exact hcr_sub.image continuous_subtype_val
    have hforall : ∀ R' : ℝ, 0 < R' → IsCompact (Metric.closedBall c R' ∩ C) := by
      intro R' hR'
      let t : ℝ := min 1 (r / R')
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hr_pos hR')
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have ht_mul : t * R' ≤ r :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hR'.le).trans_eq (div_mul_cancel₀ r hR'.ne')
      let e : E ≃ₜ E :=
        { toFun := fun y ↦ (1 - t) • c + t • y
          invFun := fun w ↦ (1 - t⁻¹) • c + t⁻¹ • w
          left_inv := fun y ↦ by
            simp only [smul_add, smul_smul]
            have h1 : (1 - t⁻¹) + t⁻¹ * (1 - t) = 0 := by field_simp [ht_ne]; ring
            have h2 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht_ne
            rw [← add_assoc, ← add_smul, h1, zero_smul, zero_add, h2, one_smul]
          right_inv := fun w ↦ by
            simp only [smul_add, smul_smul]
            have h1 : (1 - t) + t * (1 - t⁻¹) = 0 := by field_simp [ht_ne]; ring
            have h2 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_ne
            rw [← add_assoc, ← add_smul, h1, zero_smul, zero_add, h2, one_smul]
          continuous_toFun := continuous_const.add (continuous_const_smul t)
          continuous_invFun := continuous_const.add (continuous_const_smul t⁻¹) }
      have himg_sub : e '' (Metric.closedBall c R' ∩ C) ⊆ Metric.closedBall c r ∩ C := by
        rintro _ ⟨y, ⟨hy_ball, hyC⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm] at hy_ball ⊢
          have hdiff : e y - c = t • (y - c) := by
            change (1 - t) • c + t • y - c = t • (y - c)
            rw [sub_smul, one_smul, smul_sub]
            abel
          rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
          exact (mul_le_mul_of_nonneg_left hy_ball ht_pos.le).trans ht_mul
        · exact hC_conv hc hyC (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
      have himg_closed : IsClosed (e '' (Metric.closedBall c R' ∩ C)) :=
        e.isClosed_image.mpr (Metric.isClosed_closedBall.inter hC_closed)
      have himg_comp : IsCompact (e '' (Metric.closedBall c R' ∩ C)) :=
        hcr.of_isClosed_subset himg_closed himg_sub
      have heq : Metric.closedBall c R' ∩ C = e.symm '' (e '' (Metric.closedBall c R' ∩ C)) :=
        (e.symm_image_image _).symm
      rw [heq]
      exact himg_comp.image e.symm.continuous
    rcases le_or_gt R 0 with _ | hR
    · have h1 : IsCompact (Metric.closedBall z₀ 1 ∩ C) :=
        isCompact_closedBall_inter_of_forall hforall z₀ zero_lt_one
      exact h1.of_isClosed_subset (Metric.isClosed_closedBall.inter hC_closed)
        (inter_subset_inter_left C (Metric.closedBall_subset_closedBall (by linarith)))
    · exact isCompact_closedBall_inter_of_forall hforall z₀ hR

/-- Conversely, if every closed ball intersected with `C` is compact in a pseudometric space,
then `C` is locally compact with the subspace topology. -/
theorem locallyCompactSpace_of_forall_isCompact_closedBall_inter {E : Type*}
    [PseudoMetricSpace E] {C : Set E}
    (h : ∀ z₀ : E, ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall z₀ R ∩ C)) :
    LocallyCompactSpace C := by
  refine LocallyCompactSpace.of_hasBasis (fun _ : C ↦ Metric.nhds_basis_closedBall) ?_
  intro x r hr
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' Metric.closedBall x r = Metric.closedBall x.1 r ∩ C := by
    ext y
    simp only [mem_image, Metric.mem_closedBall, Subtype.dist_eq, mem_inter_iff]
    exact ⟨fun ⟨a, hdist, ha⟩ ↦ ⟨ha ▸ hdist, ha ▸ a.2⟩,
      fun ⟨hdist, hy⟩ ↦ ⟨⟨y, hy⟩, hdist, rfl⟩⟩
  rw [himg]
  exact h x.1 r hr

/-- For a closed convex subset `C` of a real normed space, local compactness is equivalent to
bounded compactness. -/
theorem locallyCompactSpace_iff_forall_isCompact_closedBall_inter {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) :
    LocallyCompactSpace C ↔
      ∀ z₀ : E, ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall z₀ R ∩ C) :=
  ⟨fun hlc z₀ R _ ↦
      isCompact_closedBall_inter_of_locallyCompactSpace_convex hC_closed hC_conv hlc z₀ R,
    locallyCompactSpace_of_forall_isCompact_closedBall_inter⟩

end BoundedCompactness

/-! ### Sufficient Conditions for Bounded Regularity -/

section SufficientConditions

private lemma norm_sub_metricProj_eq_infDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} (hne : Ω.Nonempty)
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) (x : H) :
    ‖x - Optimization.metricProj Ω x‖ = Metric.infDist x Ω := by
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    rw [Optimization.metricProj_eq_hilbertProjection hne hclosed hconv,
      GameTheory.norm_sub_hilbertProjection_eq_iInf, dist_eq_norm]
    have hbdd : BddBelow (range fun w : ↥Ω ↦ ‖x - w.1‖) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hbdd ⟨y, hy⟩
  · simpa only [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (Optimization.metricProj_mem hne hclosed hconv x)

/-- If `(C i)_{i \in \iota}` is a family of nonempty, closed, and convex subsets of a real
Hilbert space `H` with nonempty intersection and at least one locally compact member `C i₀`,
then the family is boundedly regular. -/
theorem IsBoundedlyRegular.of_exists_locallyCompactSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} {C : ι → Set H}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (h_inter : (⋂ i, C i).Nonempty)
    (h_lc : ∃ i₀ : ι, LocallyCompactSpace (C i₀)) :
    IsBoundedlyRegular C := by
  obtain ⟨i₀, hi₀_lc⟩ := h_lc
  refine ⟨⟨i₀⟩, h_inter, fun x hx_bdd hx_dist ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, ε₀ ≤ Metric.infDist (x k) (⋂ i, C i) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨k, hkN, hk_ge⟩ := hfreq N
    refine ⟨k, hkN, ?_⟩
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hk_ge
  obtain ⟨φ, hφ, hε₀_sub⟩ := extraction_of_frequently_atTop hfreq'
  let y : ℕ → H := fun k ↦ x (φ k)
  have hy_bdd : Bornology.IsBounded (range y) :=
    hx_bdd.subset (by rintro _ ⟨k, rfl⟩; exact mem_range_self (φ k))
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range y)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hy_bdd
  obtain ⟨x_star, ψ, hψ, hlim_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun k ↦ mem_range_self k
  let z : ℕ → H := fun k ↦ y (ψ k)
  have hz_dist : ∀ i : ι, Tendsto (fun k ↦ Metric.infDist (z k) (C i)) atTop (𝓝 0) :=
    fun i ↦ (hx_dist i).comp (hφ.comp hψ).tendsto_atTop
  let p : ℕ → H := fun k ↦ Optimization.metricProj (C i₀) (z k)
  have hp_diff_norm : Tendsto (fun k ↦ ‖z k - p k‖) atTop (𝓝 0) := by
    refine (hz_dist i₀).congr fun k ↦ ?_
    exact (norm_sub_metricProj_eq_infDist (hC_ne i₀) (hC_closed i₀) (hC_conv i₀) (z k)).symm
  have hp_diff : Tendsto (fun k ↦ z k - p k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hp_diff_norm
  have hp_diff_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k - p k)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hp_diff
  have hp_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (p k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
    have hsub := hlim_weak.sub hp_diff_weak
    simp only [map_zero, sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [← map_sub, sub_sub_cancel]
  have hp_bdd : Bornology.IsBounded (range p) := hp_weak.isBounded_range_of_toWeakSpace
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hp_bdd
  let K : Set H := Metric.closedBall 0 R ∩ C i₀
  have hK_comp : IsCompact K :=
    isCompact_closedBall_inter_of_locallyCompactSpace_convex
      (hC_closed i₀) (hC_conv i₀) hi₀_lc 0 R
  have hp_mem : ∀ k, p k ∈ K := fun k ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hR (p k) (mem_range_self k),
      Optimization.metricProj_mem (hC_ne i₀) (hC_closed i₀) (hC_conv i₀) (z k)⟩
  have hp_strong : Tendsto p atTop (𝓝 x_star) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK_comp
      (Eventually.of_forall hp_mem) hp_weak
  have hz_strong : Tendsto z atTop (𝓝 x_star) := by
    have hadd := hp_diff.add hp_strong
    rw [zero_add] at hadd
    refine hadd.congr fun k ↦ ?_
    exact sub_add_cancel (z k) (p k)
  have hx_star_mem : x_star ∈ ⋂ i, C i := by
    refine mem_iInter.mpr fun i ↦ ?_
    have hcont :
        Tendsto (fun k ↦ Metric.infDist (z k) (C i)) atTop (𝓝 (Metric.infDist x_star (C i))) :=
      ((Metric.continuous_infDist_pt (C i)).tendsto x_star).comp hz_strong
    have hzero : Metric.infDist x_star (C i) = 0 := tendsto_nhds_unique hcont (hz_dist i)
    exact ((hC_closed i).mem_iff_infDist_zero (hC_ne i)).mpr hzero
  have hzero_inter : Metric.infDist x_star (⋂ i, C i) = 0 :=
    ((isClosed_iInter hC_closed).mem_iff_infDist_zero h_inter).mp hx_star_mem
  have hcont_inter :
      Tendsto (fun k ↦ Metric.infDist (z k) (⋂ i, C i)) atTop (𝓝 0) := by
    rw [← hzero_inter]
    exact ((Metric.continuous_infDist_pt (⋂ i, C i)).tendsto x_star).comp hz_strong
  have hle0 : ε₀ ≤ 0 := ge_of_tendsto hcont_inter (Eventually.of_forall fun k ↦ hε₀_sub (ψ k))
  linarith

/-- Every family of nonempty, closed, and convex subsets with nonempty intersection in a
finite-dimensional real Hilbert space is boundedly regular. -/
theorem IsBoundedlyRegular.of_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {ι : Type*} [Nonempty ι] {C : ι → Set H}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (h_inter : (⋂ i, C i).Nonempty) :
    IsBoundedlyRegular C := by
  let i₀ : ι := Classical.arbitrary ι
  exact IsBoundedlyRegular.of_exists_locallyCompactSpace hC_ne hC_closed hC_conv h_inter
    ⟨i₀, (hC_closed i₀).locallyCompactSpace⟩

end SufficientConditions

/-! ### Approximately Shrinking Operators -/

section ApproximatelyShrinking

/-- An operator `T : H → H` is *approximately shrinking* if it is quasi-nonexpansive with
nonempty fixed-point set `\mathrm{Fix}(T)` and for every bounded sequence `(x_k)` in `H`
satisfying `‖T(x_k) - x_k‖ \to 0`, we have `d(x_k, \mathrm{Fix}(T)) \to 0`. -/
def IsApproximatelyShrinking {H : Type*} [SeminormedAddCommGroup H] (T : H → H) : Prop :=
  MonotoneOperator.IsQuasiNonexpansive T ∧ (Function.fixedPoints T).Nonempty ∧
    ∀ x : ℕ → H, Bornology.IsBounded (range x) →
      Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
      Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0)

/-- Definitional equality for `IsApproximatelyShrinking`. -/
theorem isApproximatelyShrinking_def {H : Type*} [SeminormedAddCommGroup H] (T : H → H) :
    IsApproximatelyShrinking T =
      (MonotoneOperator.IsQuasiNonexpansive T ∧ (Function.fixedPoints T).Nonempty ∧
        ∀ x : ℕ → H, Bornology.IsBounded (range x) →
          Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
          Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0)) :=
  rfl

/-- Sequential residual-to-distance characterization of `IsApproximatelyShrinking`. -/
@[simp, grind =]
theorem isApproximatelyShrinking_iff {H : Type*} [SeminormedAddCommGroup H] {T : H → H} :
    IsApproximatelyShrinking T ↔
      MonotoneOperator.IsQuasiNonexpansive T ∧ (Function.fixedPoints T).Nonempty ∧
        ∀ x : ℕ → H, Bornology.IsBounded (range x) →
          Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
          Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0) :=
  Iff.rfl

/-- Every approximately shrinking operator is quasi-nonexpansive. -/
theorem IsApproximatelyShrinking.isQuasiNonexpansive {H : Type*} [SeminormedAddCommGroup H]
    {T : H → H} (hT : IsApproximatelyShrinking T) :
    MonotoneOperator.IsQuasiNonexpansive T :=
  hT.1

/-- An approximately shrinking operator drives `d(x_k, \mathrm{Fix}(T))` to `0` along every
bounded sequence with vanishing residuals `‖T(x_k) - x_k‖ \to 0`. -/
theorem IsApproximatelyShrinking.tendsto_infDist_fixedPoints {H : Type*}
    [SeminormedAddCommGroup H] {T : H → H} (hT : IsApproximatelyShrinking T) {x : ℕ → H}
    (hx_bdd : Bornology.IsBounded (range x))
    (hx_res : Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0) :=
  hT.2.2 x hx_bdd hx_res

/-- The identity operator is approximately shrinking on any seminormed additive commutative
group. -/
theorem isApproximatelyShrinking_id {H : Type*} [SeminormedAddCommGroup H] :
    IsApproximatelyShrinking (id : H → H) := by
  refine ⟨MonotoneOperator.isQuasiNonexpansive_id, ⟨0, rfl⟩, fun x _ _ ↦ ?_⟩
  have hfix : Function.fixedPoints (id : H → H) = univ := by
    ext y
    simp
  have h0 : (fun k ↦ Metric.infDist (x k) univ) = fun _ ↦ 0 :=
    funext fun k ↦ Metric.infDist_zero_of_mem (mem_univ (x k))
  rw [hfix, h0]
  exact tendsto_const_nhds

end ApproximatelyShrinking

end Papers.arxiv_2507_00717
