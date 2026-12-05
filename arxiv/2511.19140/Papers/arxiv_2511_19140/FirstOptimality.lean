module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import Papers.arxiv_2511_19140.FirstInteriorDiffeo
public import Papers.arxiv_2511_19140.GeneralLeftInvariant

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Existence and Optimality of Extremals and General Left-Invariant Maximizers

Formalization of Sections 2.4, 2.7, 2.8, and 3.7 (part 1) of Yu. Sachkov,
*Families of Lorentzian problems on the Heisenberg group* (`arXiv:2511.19140`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Zero length on the boundary**: `firstLength_eq_zero_of_mem_boundarySurface`, proving that every
  admissible trajectory from `q₀ = (0, 0, 0)` ending on `firstBoundarySurface ε` (`∂D = ∂𝒜`) is
  lightlike a.e. and has `firstLength T u = 0`.
- **Global optimality of extremals and Theorem 5 (`th:exist`)**:
  - `isFirstOptimal_firstCartExp`, `isFirstOptimal_firstExp`, `isFirstOptimal_firstFlatExtremal`,
    and `isFirstOptimal_of_mem_boundarySurface`: every normal extremal trajectory and every
    lightlike boundary trajectory from `q₀` is globally length-maximizing.
  - `isFirstOptimal_local_of_h3_ne_zero`: **Corollary 1**, local diffeomorphism and optimality for
    curved normal extremals `h₃ ≠ 0`.
  - `exists_firstOptimal` (`exists_firstOptimal_iff`): **Theorem 5 (`th:exist`)**, existence of an
    optimal trajectory to every attainable point `q₁ ∈ firstAttainableSet ε`.
- **Theorem 13 (1)**: `generalLorentz_exists_maximizer_of_disjoint_commutant`, proving via the
  Heisenberg automorphism reduction `exists_heisenberg_automorphism_to_firstForm` that every
  general left-invariant Lorentzian structure on `M` with `C̃ ∩ ℝ X₃(q₀) = {0}` admits
  length-maximizing future-causal curves between any causally connected points `q₀, q₁ ∈ M`.

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`):
  - Section 2.4, Corollary 1: `isFirstOptimal_local_of_h3_ne_zero`.
  - Section 2.7, Theorem 5: `exists_firstOptimal`.
  - Section 2.8, unnumbered Theorem ("Any extremal trajectory is optimal"):
    `isFirstOptimal_firstCartExp`, `isFirstOptimal_firstExp`, `isFirstOptimal_firstFlatExtremal`,
    `isFirstOptimal_of_mem_boundarySurface`.
  - Section 3.7, Theorem 13 (1): `generalLorentz_exists_maximizer_of_disjoint_commutant`.

## Formalization Notes

- In `lor_heis2.tex` (Section 2.8, line 569), the proof invokes `z ↦ -z` alone rather than the
  true control-system symmetry `(y, z) ↦ (-y, -z)`, `(u₂, u₃) ↦ (-u₂, -u₃)`. Our direct proof via
  `firstInteriorTime` and `firstCartExp` covers all of `interior D` uniformly without requiring a
  separate `z ↦ -z` reduction.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### 1. Integrable-Control Invariance and Gauss Lemma

To prove Theorem 13(1) for `IsGeneralCausalTrajectory` (whose velocity components are
`IntervalIntegrable` without assuming an `L∞` bound on `[0, T]`), we establish the invariant-domain
theorem, boundary zero-length theorem, and Gauss Lemma for integrable-control trajectories and
recover the `IsAdmissibleTrajectory` statements as immediate corollaries. -/

private structure IsIntegrableFirstTrajectory (ε T : ℝ) (q u : ℝ → HeisVec) : Prop where
  nonneg_time : 0 ≤ T
  continuousOn_q : ContinuousOn q (Icc 0 T)
  integrable_u1 : IntervalIntegrable (fun t ↦ (u t).1) volume 0 T
  integrable_u2 : IntervalIntegrable (fun t ↦ (u t).2.1) volume 0 T
  integrable_u3 : IntervalIntegrable (fun t ↦ (u t).2.2) volume 0 T
  integrable_z_vel :
    IntervalIntegrable (fun t ↦ -((q t).2.1 / 2) * (u t).1 + ((q t).1 / 2) * (u t).2.1 +
      ε * (u t).2.2) volume 0 T
  integral_x : ∀ t ∈ Icc 0 T, (q t).1 = (q 0).1 + ∫ s in (0 : ℝ)..t, (u s).1
  integral_y : ∀ t ∈ Icc 0 T, (q t).2.1 = (q 0).2.1 + ∫ s in (0 : ℝ)..t, (u s).2.1
  integral_z : ∀ t ∈ Icc 0 T, (q t).2.2 = (q 0).2.2 +
    ∫ s in (0 : ℝ)..t, (-((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2)
  ae_mem_U : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t ∈ firstControlSet

private lemma IsAdmissibleTrajectory.toIntegrable {ε T : ℝ} {q u : ℝ → HeisVec}
    (h : IsAdmissibleTrajectory ε firstControlSet T q u) :
    IsIntegrableFirstTrajectory ε T q u where
  nonneg_time := h.nonneg_time
  continuousOn_q := h.continuousOn_q
  integrable_u1 := h.integrable_u1
  integrable_u2 := h.integrable_u2
  integrable_u3 := h.integrable_u3
  integrable_z_vel := h.integrable_z_vel
  integral_x := h.integral_x
  integral_y := h.integral_y
  integral_z := h.integral_z
  ae_mem_U := h.ae_mem_U

private lemma IsIntegrableFirstTrajectory.reflect_yz {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsIntegrableFirstTrajectory ε T q u) :
    IsIntegrableFirstTrajectory ε T
      (fun t ↦ ((q t).1, -(q t).2.1, -(q t).2.2))
      (fun t ↦ ((u t).1, -(u t).2.1, -(u t).2.2)) where
  nonneg_time := hadm.nonneg_time
  continuousOn_q :=
    hadm.continuousOn_q.fst.prodMk
      (hadm.continuousOn_q.snd.fst.neg.prodMk hadm.continuousOn_q.snd.snd.neg)
  integrable_u1 := hadm.integrable_u1
  integrable_u2 := hadm.integrable_u2.neg
  integrable_u3 := hadm.integrable_u3.neg
  integrable_z_vel := by
    have heq : (fun t ↦ -(-(q t).2.1 / 2) * (u t).1 + (q t).1 / 2 * -(u t).2.1 +
        ε * -(u t).2.2) =
        fun t ↦ -(-((q t).2.1 / 2) * (u t).1 + (q t).1 / 2 * (u t).2.1 + ε * (u t).2.2) := by
      funext t; ring
    rw [heq]; exact hadm.integrable_z_vel.neg
  integral_x := hadm.integral_x
  integral_y := fun t ht ↦ by
    simp only [intervalIntegral.integral_neg]; linarith [hadm.integral_y t ht]
  integral_z := fun t ht ↦ by
    have heq : (fun s ↦ -(-(q s).2.1 / 2) * (u s).1 + (q s).1 / 2 * -(u s).2.1 +
        ε * -(u s).2.2) =
        fun s ↦ -(-((q s).2.1 / 2) * (u s).1 + (q s).1 / 2 * (u s).2.1 + ε * (u s).2.2) := by
      funext s; ring
    rw [heq, intervalIntegral.integral_neg, hadm.integral_z t ht]; ring
  ae_mem_U := by
    filter_upwards [hadm.ae_mem_U] with s hs
    rw [mem_firstControlSet_iff] at hs ⊢; simpa [neg_sq] using hs

private lemma IsIntegrableFirstTrajectory.mul_left {ε T : ℝ} {q u : ℝ → HeisVec}
    (h : IsIntegrableFirstTrajectory ε T q u) (p : HeisVec) :
    IsIntegrableFirstTrajectory ε T (fun t ↦ heisMul p (q t)) u where
  nonneg_time := h.nonneg_time
  continuousOn_q := by
    have hcont : Continuous (fun r : HeisVec ↦ heisMul p r) := by simp only [heisMul_def]; fun_prop
    exact hcont.comp_continuousOn h.continuousOn_q
  integrable_u1 := h.integrable_u1
  integrable_u2 := h.integrable_u2
  integrable_u3 := h.integrable_u3
  integrable_z_vel := by
    have heq :
        (fun t ↦ -((heisMul p (q t)).2.1 / 2) * (u t).1 +
          ((heisMul p (q t)).1 / 2) * (u t).2.1 + ε * (u t).2.2) =
        (fun t ↦ (-((q t).2.1 / 2) * (u t).1 + ((q t).1 / 2) * (u t).2.1 + ε * (u t).2.2) +
          ((p.1 / 2) * (u t).2.1 - (p.2.1 / 2) * (u t).1)) := by
      funext t; simp only [heisMul_fst, heisMul_snd_fst]; ring
    rw [heq]
    exact h.integrable_z_vel.add
      ((h.integrable_u2.const_mul (p.1 / 2)).sub (h.integrable_u1.const_mul (p.2.1 / 2)))
  integral_x := fun t ht ↦ by simp only [heisMul_fst]; rw [h.integral_x t ht]; ring
  integral_y := fun t ht ↦ by simp only [heisMul_snd_fst]; rw [h.integral_y t ht]; ring
  integral_z := fun t ht ↦ by
    have ht' : t ∈ uIcc 0 T := (uIcc_of_le h.nonneg_time).symm ▸ ht
    have hu1_t := h.integrable_u1.mono_set (uIcc_subset_uIcc_left ht')
    have hu2_t := h.integrable_u2.mono_set (uIcc_subset_uIcc_left ht')
    have hz_t := h.integrable_z_vel.mono_set (uIcc_subset_uIcc_left ht')
    have heq :
        (fun s ↦ -((heisMul p (q s)).2.1 / 2) * (u s).1 +
          ((heisMul p (q s)).1 / 2) * (u s).2.1 + ε * (u s).2.2) =
        (fun s ↦ (-((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2) +
          ((p.1 / 2) * (u s).2.1 - (p.2.1 / 2) * (u s).1)) := by
      funext s; simp only [heisMul_fst, heisMul_snd_fst]; ring
    simp only [heisMul_snd_snd]
    rw [heq, intervalIntegral.integral_add hz_t
      ((hu2_t.const_mul (p.1 / 2)).sub (hu1_t.const_mul (p.2.1 / 2))),
      intervalIntegral.integral_sub (hu2_t.const_mul (p.1 / 2)) (hu1_t.const_mul (p.2.1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h.integral_x t ht, h.integral_y t ht, h.integral_z t ht]
    ring
  ae_mem_U := h.ae_mem_U

private lemma IsIntegrableFirstTrajectory.cone_sub_mono {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsIntegrableFirstTrajectory ε T q u) :
    MonotoneOn (fun t ↦ (q t).1 - (q t).2.1) (Icc 0 T) := by
  intro a ha b hb hab
  have ha' : a ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ ha
  have hb' : b ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ hb
  have hu1_ab := hadm.integrable_u1.mono_set (uIcc_subset_uIcc ha' hb')
  have hu2_ab := hadm.integrable_u2.mono_set (uIcc_subset_uIcc ha' hb')
  have hdiff : ((q b).1 - (q b).2.1) - ((q a).1 - (q a).2.1) =
      ∫ s in a..b, ((u s).1 - (u s).2.1) := by
    rw [hadm.integral_x b hb, hadm.integral_x a ha, hadm.integral_y b hb, hadm.integral_y a ha,
      intervalIntegral.integral_sub hu1_ab hu2_ab]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hadm.integrable_u1.mono_set (uIcc_subset_uIcc_left ha')) hu1_ab
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hadm.integrable_u2.mono_set (uIcc_subset_uIcc_left ha')) hu2_ab
    linarith
  have hnonneg : 0 ≤ ∫ s in a..b, ((u s).1 - (u s).2.1) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha.1 hb.2) le_rfl)
      hadm.ae_mem_U] with s hs
    have habs := (firstControlSet_nonneg_and_abs_le hs).2
    change (0 : ℝ) ≤ (u s).1 - (u s).2.1; linarith [(abs_le.mp habs).2]
  linarith

private lemma IsIntegrableFirstTrajectory.cone_sub_add_mono {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsIntegrableFirstTrajectory ε T q u) :
    MonotoneOn (fun t ↦ (q t).1 - (q t).2.1) (Icc 0 T) ∧
      MonotoneOn (fun t ↦ (q t).1 + (q t).2.1) (Icc 0 T) := by
  refine ⟨hadm.cone_sub_mono, ?_⟩
  have hrefl := hadm.reflect_yz.cone_sub_mono
  intro a ha b hb hab
  have h1 := hrefl ha hb hab; dsimp only at h1; linarith

private lemma IsIntegrableFirstTrajectory.cone_invariant {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsIntegrableFirstTrajectory ε T q u) (hq0 : |(q 0).2.1| ≤ (q 0).1) :
    ∀ t ∈ Icc 0 T, |(q t).2.1| ≤ (q t).1 := by
  intro t ht
  have ⟨hsub_mono, hadd_mono⟩ := hadm.cone_sub_add_mono
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hadm.nonneg_time⟩
  have hsub := (sub_nonneg.mpr (abs_le.mp hq0).2).trans (hsub_mono h0 ht ht.1)
  have hadd := (by linarith [(abs_le.mp hq0).1] : 0 ≤ (q 0).1 + (q 0).2.1).trans
    (hadd_mono h0 ht ht.1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma IsIntegrableFirstTrajectory.radial_diff_mono {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsIntegrableFirstTrajectory ε T q u) (hq0 : |(q 0).2.1| ≤ (q 0).1) :
    MonotoneOn (fun t ↦ (q t).1 ^ 2 - (q t).2.1 ^ 2) (Icc 0 T) := by
  have ⟨hsub_mono, hadd_mono⟩ := hadm.cone_sub_add_mono
  have hcone := hadm.cone_invariant hq0
  intro a ha b hb hab
  dsimp only
  have ha_sub : 0 ≤ (q a).1 - (q a).2.1 := sub_nonneg.mpr (abs_le.mp (hcone a ha)).2
  have ha_add : 0 ≤ (q a).1 + (q a).2.1 := by linarith [(abs_le.mp (hcone a ha)).1]
  linarith [mul_le_mul (hsub_mono ha hb hab) (hadd_mono ha hb hab) ha_add
    (ha_sub.trans (hsub_mono ha hb hab)),
    show (q a).1 ^ 2 - (q a).2.1 ^ 2 = ((q a).1 - (q a).2.1) * ((q a).1 + (q a).2.1) by ring,
    show (q b).1 ^ 2 - (q b).2.1 ^ 2 = ((q b).1 - (q b).2.1) * ((q b).1 + (q b).2.1) by ring]

private lemma IsIntegrableFirstTrajectory.null_edge_pos_branch {ε T : ℝ}
    {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (hq0_cone : |(q 0).2.1| ≤ (q 0).1) (hz0 : (q 0).2.2 = 0) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 T) (hxy_t₁ : (q t₁).1 = (q t₁).2.1) :
    (q t₁).2.2 = 0 ∧ (∀ t ∈ Icc 0 t₁, (q t).1 = (q t).2.1) ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 t₁), (u s).1 = (u s).2.1 ∧ (u s).2.2 = 0) := by
  have hcone := hadm.cone_invariant hq0_cone
  have hq_eq : ∀ t ∈ Icc 0 t₁, (q t).1 = (q t).2.1 := fun t ht ↦ by
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ht₁.2⟩
    have hge : 0 ≤ (q t).1 - (q t).2.1 := sub_nonneg.mpr (abs_le.mp (hcone t htT)).2
    have hle : (q t).1 - (q t).2.1 ≤ (q t₁).1 - (q t₁).2.1 := hadm.cone_sub_mono htT ht₁ ht.2
    linarith
  have ht₁' : t₁ ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ ht₁
  have hu1_t₁ := hadm.integrable_u1.mono_set (uIcc_subset_uIcc_left ht₁')
  have hu2_t₁ := hadm.integrable_u2.mono_set (uIcc_subset_uIcc_left ht₁')
  have hae_U_t₁ := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht₁.2) le_rfl)
    hadm.ae_mem_U
  have hu_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t₁), (u s).1 = (u s).2.1 ∧ (u s).2.2 = 0 := by
    have hint0 : ∫ s in (0 : ℝ)..t₁, ((u s).1 - (u s).2.1) = 0 := by
      rw [intervalIntegral.integral_sub hu1_t₁ hu2_t₁]
      linarith [hadm.integral_x t₁ ht₁, hadm.integral_y t₁ ht₁, hq_eq 0 ⟨le_rfl, ht₁.1⟩]
    have hnonneg_ae :
        0 ≤ᵐ[volume.restrict (Ioc 0 t₁ ∪ Ioc t₁ 0)] fun s ↦ (u s).1 - (u s).2.1 := by
      rw [Ioc_eq_empty_of_le ht₁.1, union_empty]
      filter_upwards [hae_U_t₁] with s hs
      have hle := (abs_le.mp (firstControlSet_nonneg_and_abs_le hs).2).2
      change (0 : ℝ) ≤ (u s).1 - (u s).2.1; linarith
    have hae0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnonneg_ae
      (hu1_t₁.sub hu2_t₁)).mp hint0
    rw [Ioc_eq_empty_of_le ht₁.1, union_empty] at hae0
    filter_upwards [hae0, hae_U_t₁] with s hs0 hsU
    have hu12 : (u s).1 = (u s).2.1 := sub_eq_zero.mp hs0
    rw [mem_firstControlSet_iff, hu12] at hsU
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (u s).2.1) (sq_nonneg (u s).2.2))
    have hle : (u s).2.1 ^ 2 + (u s).2.2 ^ 2 ≤ (u s).2.1 ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((u s).2.1 ^ 2 + (u s).2.2 ^ 2)]
    exact ⟨hu12, sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u s).2.2])⟩
  have hzt₁ : (q t₁).2.2 = 0 := by
    rw [hadm.integral_z t₁ ht₁, hz0, zero_add, intervalIntegral.integral_of_le ht₁.1]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioc] with s ⟨hu12, hu3⟩ hsIoc
    rw [hq_eq s ⟨hsIoc.1.le, hsIoc.2⟩, hu12, hu3]; ring
  exact ⟨hzt₁, hq_eq, hu_ae⟩

private lemma IsIntegrableFirstTrajectory.null_edge_properties {ε T : ℝ} (_hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (hq0 : q 0 ∈ firstInvariantDomain ε) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T)
    (hedge : (q t₁).1 = |(q t₁).2.1|) :
    (q t₁).2.2 = 0 ∧
      (((∀ t ∈ Icc 0 t₁, (q t).1 = (q t).2.1) ∧
          (∀ᵐ s ∂volume.restrict (Ioc 0 t₁), (u s).1 = (u s).2.1 ∧ (u s).2.2 = 0)) ∨
        ((∀ t ∈ Icc 0 t₁, (q t).1 = -(q t).2.1) ∧
          (∀ᵐ s ∂volume.restrict (Ioc 0 t₁), (u s).1 = -(u s).2.1 ∧ (u s).2.2 = 0))) := by
  rw [mem_firstInvariantDomain_iff] at hq0
  have hrad_mono := hadm.radial_diff_mono hq0.1
  have hrad_t₁ : (q t₁).1 ^ 2 - (q t₁).2.1 ^ 2 = 0 := by rw [hedge, sq_abs, sub_self]
  have hrad_0 : (q 0).1 ^ 2 - (q 0).2.1 ^ 2 = 0 := by
    have hle := hrad_mono ⟨le_rfl, hadm.nonneg_time⟩ ht₁ ht₁.1
    have hge : 0 ≤ (q 0).1 ^ 2 - (q 0).2.1 ^ 2 := by
      have := hq0.1; rw [← sq_abs (q 0).2.1]; nlinarith [abs_nonneg (q 0).2.1]
    linarith
  have hq0_edge : (q 0).1 = |(q 0).2.1| := by
    have hsq : (q 0).1 ^ 2 = |(q 0).2.1| ^ 2 := by rw [sq_abs]; linarith
    have hx0 : 0 ≤ (q 0).1 := (abs_nonneg _).trans hq0.1
    nlinarith [abs_nonneg (q 0).2.1]
  have hz0 : (q 0).2.2 = 0 := by
    have hz_le := hq0.2
    rw [hq0_edge, firstBoundaryProfile_self_eq_zero] at hz_le
    exact abs_nonpos_iff.mp hz_le
  rcases le_total 0 (q t₁).2.1 with hy_nonneg | hy_nonpos
  · obtain ⟨hzt₁, hq_eq, hu_ae⟩ :=
      hadm.null_edge_pos_branch hq0.1 hz0 ht₁ (by rwa [abs_of_nonneg hy_nonneg] at hedge)
    exact ⟨hzt₁, Or.inl ⟨hq_eq, hu_ae⟩⟩
  · have hq0_cone' : |(-(q 0).2.1)| ≤ (q 0).1 := by simpa [abs_neg] using hq0.1
    obtain ⟨hzt₁, hq_eq, hu_ae⟩ := hadm.reflect_yz.null_edge_pos_branch hq0_cone'
      (by simp [hz0]) ht₁ (by dsimp only; rwa [abs_of_nonpos hy_nonpos] at hedge)
    refine ⟨by dsimp only at hzt₁; linarith, Or.inr ⟨fun t ht ↦ hq_eq t ht, ?_⟩⟩
    filter_upwards [hu_ae] with s ⟨hu12, hu3⟩
    exact ⟨by linarith, by linarith⟩

private lemma IsIntegrableFirstTrajectory.intervalIntegrable_normal_dot {ε T a b : ℝ} (hε : 0 < ε)
    (hab : a ≤ b) {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hcone : ∀ t ∈ Icc a b, |(q t).2.1| < (q t).1) :
    IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) *
      ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have ha' : a ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ ha
  have hb' : b ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ hb
  have hq_cont : ContinuousOn q (Icc a b) :=
    hadm.continuousOn_q.mono fun t ht ↦ ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  have hsl_cont : ContinuousOn (fun s ↦ firstBoundarySlope ε (q s).1 (q s).2.1) (Icc a b) := by
    have hsl_plane : ContinuousOn (fun p : ℝ × ℝ ↦ firstBoundarySlope ε p.1 p.2)
        {p : ℝ × ℝ | |p.2| < p.1} :=
      fun p hp ↦ (hasFDerivAt_firstBoundarySlope hε hp).continuousAt.continuousWithinAt
    exact hsl_plane.comp (hq_cont.fst.prodMk hq_cont.snd.fst) fun t ht ↦ hcone t ht
  have hbnd_prod : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc a b) → IntegrableOn g (Ioc a b) →
      IntegrableOn (fun s ↦ f s * g s) (Ioc a b) := fun {f g} hf hg ↦ by
    have hbnd : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖f s‖ ≤ sSup ((fun s ↦ ‖f s‖) '' Icc a b) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact le_csSup (isCompact_Icc.bddAbove_image hf.norm) ⟨s, Ioc_subset_Icc_self hs, rfl⟩
    exact hg.bdd_mul ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) hbnd
  have heq : (fun s ↦ (1 / 2 : ℝ) *
      ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) =
      fun s ↦ ((1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).1) * (u s).1 -
        ((1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).2.1) * (u s).2.1 -
        ε * (u s).2.2 := by
    funext s; simp only [firstNormalVec_fst, firstNormalVec_snd_fst, firstNormalVec_snd_snd]; ring
  rw [heq]
  have hf1 : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).1)
      (Icc a b) := by
    rw [show (fun s ↦ (1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).1) =
        fun s ↦ (1 / 2 : ℝ) * (firstBoundarySlope ε (q s).1 (q s).2.1 * (q s).1 + (q s).2.1) by
      funext s; simp only [firstNormalVec_fst]]
    exact continuousOn_const.mul ((hsl_cont.mul hq_cont.fst).add hq_cont.snd.fst)
  have hf2 : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).2.1)
      (Icc a b) := by
    rw [show (fun s ↦ (1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).2.1) =
        fun s ↦ (1 / 2 : ℝ) * (firstBoundarySlope ε (q s).1 (q s).2.1 * (q s).2.1 + (q s).1) by
      funext s; simp only [firstNormalVec_snd_fst]]
    exact continuousOn_const.mul ((hsl_cont.mul hq_cont.snd.fst).add hq_cont.fst)
  exact ((hbnd_prod hf1 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        (hadm.integrable_u1.mono_set (uIcc_subset_uIcc ha' hb')))).sub
    (hbnd_prod hf2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        (hadm.integrable_u2.mono_set (uIcc_subset_uIcc ha' hb'))))).sub
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hadm.integrable_u3.mono_set (uIcc_subset_uIcc ha' hb'))).const_mul ε)

private lemma IsIntegrableFirstTrajectory.profile_sub_z_identity {ε T a b : ℝ} (hε : 0 < ε)
    (hab : a ≤ b) {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hcone : ∀ t ∈ Icc a b, |(q t).2.1| < (q t).1) :
    (firstBoundaryProfile ε (q b).1 (q b).2.1 - (q b).2.2) -
      (firstBoundaryProfile ε (q a).1 (q a).2.1 - (q a).2.2) =
      ∫ s in a..b, ((1 / 2 : ℝ) *
        ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) := by
  have ha' : a ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ ha
  have hb' : b ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ hb
  have hvx_int := hadm.integrable_u1.mono_set (uIcc_subset_uIcc ha' hb')
  have hvy_int := hadm.integrable_u2.mono_set (uIcc_subset_uIcc ha' hb')
  have hvz_int := hadm.integrable_z_vel.mono_set (uIcc_subset_uIcc ha' hb')
  have hcont_slope : ContinuousOn (fun p : ℝ × ℝ ↦ firstBoundarySlope ε p.1 p.2)
      {p : ℝ × ℝ | |p.2| < p.1} :=
    fun p hp ↦ (hasFDerivAt_firstBoundarySlope hε hp).continuousAt.continuousWithinAt
  have hφ_sub := integral_comp_c1_cone_eq_sub hab
    (x := fun t ↦ (q t).1) (y := fun t ↦ (q t).2.1)
    (vx := fun t ↦ (u t).1) (vy := fun t ↦ (u t).2.1)
    (F := fun p ↦ firstBoundaryProfile ε p.1 p.2)
    (Fx := fun p ↦ firstBoundarySlope ε p.1 p.2 * p.1 / 2)
    (Fy := fun p ↦ -(firstBoundarySlope ε p.1 p.2 * p.2 / 2))
    (fun t ht ↦ by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hadm.integrable_u1.mono_set (uIcc_subset_uIcc_left ha'))
        (hvx_int.mono_set (uIcc_subset_uIcc_left ((uIcc_of_le hab).symm ▸ ht)))
      linarith [hadm.integral_x t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, hadm.integral_x a ha])
    (fun t ht ↦ by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hadm.integrable_u2.mono_set (uIcc_subset_uIcc_left ha'))
        (hvy_int.mono_set (uIcc_subset_uIcc_left ((uIcc_of_le hab).symm ▸ ht)))
      linarith [hadm.integral_y t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, hadm.integral_y a ha])
    hvx_int hvy_int (fun p hp ↦ hasFDerivAt_firstBoundaryProfile hε hp)
    ((hcont_slope.mul continuousOn_fst).div_const 2)
    (((hcont_slope.mul continuousOn_snd).div_const 2).neg) hcone
  have hz_sub : (q b).2.2 - (q a).2.2 =
      ∫ s in a..b, (-((q s).2.1 / 2) * (u s).1 + (q s).1 / 2 * (u s).2.1 + ε * (u s).2.2) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hadm.integrable_z_vel.mono_set (uIcc_subset_uIcc_left ha')) hvz_int
    linarith [hadm.integral_z b hb, hadm.integral_z a ha]
  have h_norm_int := hadm.intervalIntegrable_normal_dot hε hab ha hb hcone
  have h_congr :
      (fun s ↦ firstBoundarySlope ε (q s).1 (q s).2.1 * (q s).1 / 2 * (u s).1 +
        -(firstBoundarySlope ε (q s).1 (q s).2.1 * (q s).2.1 / 2) * (u s).2.1) =
      fun s ↦ (-((q s).2.1 / 2) * (u s).1 + (q s).1 / 2 * (u s).2.1 + ε * (u s).2.2) +
        (1 / 2 : ℝ) * ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2) := by
    funext s; simp only [firstNormalVec_fst, firstNormalVec_snd_fst, firstNormalVec_snd_snd]; ring
  rw [h_congr, intervalIntegral.integral_add hvz_int h_norm_int] at hφ_sub
  linarith

private lemma IsIntegrableFirstTrajectory.z_le_profile {ε T : ℝ} (hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (hq0 : q 0 ∈ firstInvariantDomain ε) :
    ∀ t ∈ Icc 0 T, (q t).2.2 ≤ firstBoundaryProfile ε (q t).1 (q t).2.1 := by
  intro t₁ ht₁
  have hq0_mem := mem_firstInvariantDomain_iff.mp hq0
  have hcone := hadm.cone_invariant hq0_mem.1
  rcases (hcone t₁ ht₁).eq_or_lt with hedge | _
  · rw [(hadm.null_edge_properties hε hq0 ht₁ hedge.symm).1, ← hedge,
      firstBoundaryProfile_self_eq_zero]
  · set Z₀ : Set ℝ := {t ∈ Icc 0 t₁ | (q t).1 ^ 2 - (q t).2.1 ^ 2 = 0}
    obtain ⟨t₀, ht₀, hle_t₀, hne_after⟩ : ∃ t₀ ∈ Icc 0 t₁,
        (q t₀).2.2 ≤ firstBoundaryProfile ε (q t₀).1 (q t₀).2.1 ∧
        ∀ t ∈ Ioc t₀ t₁, (q t).1 ^ 2 - (q t).2.1 ^ 2 ≠ 0 := by
      by_cases hZ₀ : Z₀.Nonempty
      · have hZ₀_closed : IsClosed Z₀ :=
          (hadm.continuousOn_q.mono (Icc_subset_Icc le_rfl ht₁.2)).preimage_isClosed_of_isClosed
            isClosed_Icc (isClosed_eq ((continuous_fst.pow 2).sub
              ((continuous_fst.comp continuous_snd).pow 2)) continuous_const)
        have hZ₀_bdd : BddAbove Z₀ := ⟨t₁, fun _ ht ↦ ht.1.2⟩
        set t₀ := sSup Z₀
        have ht₀_mem : t₀ ∈ Z₀ := hZ₀_closed.csSup_mem hZ₀ hZ₀_bdd
        have ht₀_T : t₀ ∈ Icc 0 T := ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁.2⟩
        have ht₀_edge : (q t₀).1 = |(q t₀).2.1| := by
          have hsq : (q t₀).1 ^ 2 = |(q t₀).2.1| ^ 2 := by rw [sq_abs]; linarith [ht₀_mem.2]
          have hx0 : 0 ≤ (q t₀).1 := (abs_nonneg _).trans (hcone t₀ ht₀_T)
          nlinarith [abs_nonneg (q t₀).2.1]
        have hzt₀ : (q t₀).2.2 = 0 := (hadm.null_edge_properties hε hq0 ht₀_T ht₀_edge).1
        exact ⟨t₀, ht₀_mem.1, by rw [hzt₀, ht₀_edge, firstBoundaryProfile_self_eq_zero],
          fun t ht heq0 ↦
            not_lt_of_ge (le_csSup hZ₀_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, heq0⟩) ht.1⟩
      · rw [not_nonempty_iff_eq_empty] at hZ₀
        refine ⟨0, ⟨le_rfl, ht₁.1⟩, (abs_le.mp hq0_mem.2).2, fun t ht heq0 ↦ ?_⟩
        have hmemZ : t ∈ Z₀ := ⟨⟨ht.1.le, ht.2⟩, heq0⟩
        rw [hZ₀] at hmemZ; exact hmemZ
    have hstrict_after : ∀ t ∈ Ioc t₀ t₁, |(q t).2.1| < (q t).1 := fun t ht ↦ by
      have htT : t ∈ Icc 0 T := ⟨ht₀.1.trans ht.1.le, ht.2.trans ht₁.2⟩
      have hge : 0 ≤ (q t).1 ^ 2 - (q t).2.1 ^ 2 := by
        have := hcone t htT; rw [← sq_abs (q t).2.1]; nlinarith [abs_nonneg (q t).2.1]
      have hpos := lt_of_le_of_ne hge (Ne.symm (hne_after t ht))
      rw [← sq_abs (q t).2.1] at hpos
      have hx0 : 0 ≤ (q t).1 := (abs_nonneg _).trans (hcone t htT)
      nlinarith [abs_nonneg (q t).2.1]
    have h_sub_all : ∀ a ∈ Ioo t₀ t₁, (q t₁).2.2 - (q a).2.2 ≤
        firstBoundaryProfile ε (q t₁).1 (q t₁).2.1 - firstBoundaryProfile ε (q a).1 (q a).2.1 := by
      intro a ha
      have hid := hadm.profile_sub_z_identity hε ha.2.le
        ⟨ht₀.1.trans ha.1.le, ha.2.le.trans ht₁.2⟩ ht₁
        (fun t ht ↦ hstrict_after t ⟨ha.1.trans_le ht.1, ht.2⟩)
      have hnonneg : 0 ≤ ∫ s in a..t₁, ((1 / 2 : ℝ) *
          ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict ha.2.le ?_
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        have hae_U_sub := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc
          (ht₀.1.trans ha.1.le) ht₁.2) le_rfl) hadm.ae_mem_U
        filter_upwards [hae_U_sub, ae_restrict_mem measurableSet_Ioc] with s hsU hsIoc
        exact mul_nonneg (by positivity)
          (firstNormalVec_dot_nonneg hε (hstrict_after s ⟨ha.1.trans hsIoc.1, hsIoc.2⟩) hsU)
      linarith
    rcases ht₀.2.eq_or_lt with heq | ht₀_lt
    · exact heq ▸ hle_t₀
    · have hq_sub : ContinuousOn q (Icc t₀ t₁) :=
        hadm.continuousOn_q.mono fun t ht ↦ ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩
      have hcont_Δ := ((continuousOn_firstBoundaryProfile_heisVec ε).comp hq_sub
        (fun t ht ↦ hcone t ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩)).sub hq_sub.snd.snd
      have hclosed : IsClosed {t ∈ Icc t₀ t₁ |
          firstBoundaryProfile ε (q t).1 (q t).2.1 - (q t).2.2 ≤
            firstBoundaryProfile ε (q t₁).1 (q t₁).2.1 - (q t₁).2.2} :=
        hcont_Δ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub_Ioo : Ioo t₀ t₁ ⊆ {t ∈ Icc t₀ t₁ | firstBoundaryProfile ε (q t).1 (q t).2.1 -
          (q t).2.2 ≤ firstBoundaryProfile ε (q t₁).1 (q t₁).2.1 - (q t₁).2.2} := fun a ha ↦
        ⟨Ioo_subset_Icc_self ha, by linarith [h_sub_all a ha]⟩
      have ht₀_cl : t₀ ∈ closure (Ioo t₀ t₁) := by
        rw [closure_Ioo ht₀_lt.ne]; exact left_mem_Icc.mpr ht₀_lt.le
      have hlim := (hclosed.closure_subset_iff.mpr hsub_Ioo ht₀_cl).2
      linarith

private lemma isInvariant_firstInvariantDomain_integrable {ε T : ℝ} (hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (hq0 : q 0 ∈ firstInvariantDomain ε) :
    ∀ t ∈ Icc 0 T, q t ∈ firstInvariantDomain ε := by
  intro t ht
  have hq0_mem := mem_firstInvariantDomain_iff.mp hq0
  rw [mem_firstInvariantDomain_iff]
  refine ⟨hadm.cone_invariant hq0_mem.1 t ht, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hq0_neg : ((q 0).1, -(q 0).2.1, -(q 0).2.2) ∈ firstInvariantDomain ε := by
      rw [mem_firstInvariantDomain_iff]; simpa [abs_neg] using hq0_mem
    have hneg := hadm.reflect_yz.z_le_profile hε hq0_neg t ht
    dsimp only at hneg
    rw [firstBoundaryProfile_neg_right] at hneg
    linarith
  · exact hadm.z_le_profile hε hq0 t ht

private lemma IsIntegrableFirstTrajectory.integrable_length {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsIntegrableFirstTrajectory ε T q u) :
    IntervalIntegrable (fun s ↦ √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2)) volume 0 T := by
  have hT := hadm.nonneg_time
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hdom : IntegrableOn (fun s ↦ (u s).1) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hadm.integrable_u1
  have hu1 := hdom.aestronglyMeasurable
  have hu2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    hadm.integrable_u2).aestronglyMeasurable
  have hu3 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    hadm.integrable_u3).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun s ↦ √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2))
      (volume.restrict (Ioc 0 T)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (((hu1.pow 2).sub (hu2.pow 2)).sub (hu3.pow 2))
  refine hdom.mono' hmeas ?_
  filter_upwards [hadm.ae_mem_U] with s hs
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hu1_nn := (firstControlSet_nonneg_and_abs_le hs).1
  calc √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2)
      ≤ √((u s).1 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (u s).2.1, sq_nonneg (u s).2.2])
    _ = (u s).1 := Real.sqrt_sq hu1_nn

private lemma cart_adj_sq_identity (ε h₂₀ h₃ t : ℝ) :
    let h₁₀ := -√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)
    let adjH₁ := h₁₀ * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t)
    let adjH₂ := h₂₀ * Real.cosh (h₃ * t) - h₁₀ * Real.sinh (h₃ * t)
    adjH₁ ^ 2 - adjH₂ ^ 2 = 1 + ε ^ 2 * h₃ ^ 2 := by
  dsimp only
  have hrad : √(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2) ^ 2 = 1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hcs := Real.cosh_sq_sub_sinh_sq (h₃ * t)
  have h1 :
      (-√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2) * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t)) ^ 2 -
        (h₂₀ * Real.cosh (h₃ * t) -
          -√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2) * Real.sinh (h₃ * t)) ^ 2 =
      (√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2) ^ 2 - h₂₀ ^ 2) *
        (Real.cosh (h₃ * t) ^ 2 - Real.sinh (h₃ * t) ^ 2) := by ring
  rw [h1, hrad, hcs, mul_one]; ring

private lemma neg_cart_adjH₁_pos (ε h₂₀ h₃ t : ℝ) :
    let h₁₀ := -√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)
    0 < -(h₁₀ * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t)) := by
  dsimp only
  set r := √(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)
  have hp1_lt : |h₂₀| < r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg h₂₀) (by linarith [sq_nonneg (ε * h₃)])
  have habs_sh : |Real.sinh (h₃ * t)| ≤ Real.cosh (h₃ * t) := by
    rw [abs_le, Real.sinh_eq, Real.cosh_eq]
    have h1 := Real.exp_pos (h₃ * t)
    have h2 := Real.exp_pos (-(h₃ * t))
    constructor <;> linarith
  have hprod : |h₂₀ * Real.sinh (h₃ * t)| < r * Real.cosh (h₃ * t) := by
    rw [abs_mul]
    calc |h₂₀| * |Real.sinh (h₃ * t)|
        ≤ |h₂₀| * Real.cosh (h₃ * t) := mul_le_mul_of_nonneg_left habs_sh (abs_nonneg h₂₀)
      _ < r * Real.cosh (h₃ * t) := mul_lt_mul_of_pos_right hp1_lt (Real.cosh_pos _)
  linarith [(abs_lt.mp hprod).1]

private lemma cauchy_schwarz_3d_le' (A B C D E : ℝ) :
    A * C + B * D + E ≤ √(A ^ 2 + B ^ 2 + 1) * √(C ^ 2 + D ^ 2 + E ^ 2) := by
  rcases le_total (A * C + B * D + E) 0 with hneg | hpos
  · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · rw [← Real.sqrt_sq hpos, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hdiff : (A ^ 2 + B ^ 2 + 1) * (C ^ 2 + D ^ 2 + E ^ 2) - (A * C + B * D + E) ^ 2 =
        (A * D - B * C) ^ 2 + (A * E - C) ^ 2 + (B * E - D) ^ 2 := by ring
    nlinarith [sq_nonneg (A * D - B * C), sq_nonneg (A * E - C), sq_nonneg (B * E - D)]

private lemma firstLength_le_shifted_interiorTime_integrable {ε T δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (hq0 : q 0 = heisOne) :
    firstLength T u ≤ firstInteriorTime ε (heisMul (δ, 0, 0) (q T)) - δ := by
  have hT := hadm.nonneg_time
  let qδ : ℝ → HeisVec := fun s ↦ heisMul (δ, 0, 0) (q s)
  have hadmδ : IsIntegrableFirstTrajectory ε T qδ u := hadm.mul_left (δ, 0, 0)
  have hqδ_int : ∀ s ∈ Icc 0 T, qδ s ∈ interior (firstInvariantDomain ε) := fun s hs ↦
    heisMul_delta_mem_interior hε hδ
      (isInvariant_firstInvariantDomain_integrable hε hadm
        (hq0 ▸ heisOne_mem_firstInvariantDomain ε) s hs)
  have hqδ0 : firstInteriorTime ε (qδ 0) = δ := by
    have h0 : qδ 0 = firstCartExp ε 0 0 δ := by simp [qδ, hq0, firstCartExp_h3_zero]
    rw [h0]
    exact firstInteriorTime_firstCartExp hε hδ
  have mk_ac : ∀ {f vf : ℝ → ℝ}, (∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in (0 : ℝ)..t, vf s) →
      IntervalIntegrable vf volume 0 T → AbsolutelyContinuousOnInterval f 0 T := fun hf hvf ↦
    ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hvf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)).congr
      fun t ht ↦ (hf t ((uIcc_of_le hT).symm ▸ ht)).symm
  have hqδ_ac : AbsolutelyContinuousOnInterval qδ 0 T :=
    (mk_ac hadmδ.integral_x hadmδ.integrable_u1).prodMk
      ((mk_ac hadmδ.integral_y hadmδ.integrable_u2).prodMk
        (mk_ac hadmδ.integral_z hadmδ.integrable_z_vel))
  have hcomp_ac : AbsolutelyContinuousOnInterval ((firstInteriorTime ε) ∘ qδ) 0 T :=
    hqδ_ac.comp_of_contDiffAt fun x ⟨s, hs, hxs⟩ ↦ by
      rw [← hxs]
      exact ((contDiffOn_firstInteriorTime hε).contDiffAt
        (isOpen_interior.mem_nhds (hqδ_int s ((uIcc_of_le hT).symm ▸ hs)))).of_le le_top
  let V : ℝ → ℝ := fun s ↦
    fderiv ℝ (firstInteriorTime ε) (qδ s) (heisControlField ε (qδ s) (u s))
  have hne_T : ∀ᵐ s : ℝ ∂volume, s ≠ T := ae_iff.mpr (by simp)
  have hqδ_ae : ∀ᵐ s ∂volume, s ∈ uIoc 0 T →
      HasDerivAt qδ (heisControlField ε (qδ s) (u s)) s := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hadmδ.integrable_u1,
      IntervalIntegrable.ae_hasDerivAt_integral hadmδ.integrable_u2,
      IntervalIntegrable.ae_hasDerivAt_integral hadmδ.integrable_z_vel,
      hne_T] with s hs1 hs2 hs3 hsT hs_uIoc
    rw [uIoc_of_le hT] at hs_uIoc
    have hs_icc : s ∈ uIcc 0 T := (uIcc_of_le hT).symm ▸ Ioc_subset_Icc_self hs_uIoc
    have hIoo : Ioo 0 T ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hsT⟩
    rw [heisControlField_eq]
    exact (((hs1 hs_icc 0 left_mem_uIcc).const_add (qδ 0).1).congr_of_eventuallyEq
        (Filter.Eventually.mono hIoo fun t ht ↦ hadmδ.integral_x t (Ioo_subset_Icc_self ht))).prodMk
      ((((hs2 hs_icc 0 left_mem_uIcc).const_add (qδ 0).2.1).congr_of_eventuallyEq
        (Filter.Eventually.mono hIoo fun t ht ↦ hadmδ.integral_y t (Ioo_subset_Icc_self ht))).prodMk
        (((hs3 hs_icc 0 left_mem_uIcc).const_add (qδ 0).2.2).congr_of_eventuallyEq
          (Filter.Eventually.mono hIoo fun t ht ↦ hadmδ.integral_z t (Ioo_subset_Icc_self ht))))
  have hcomp_ae : ∀ᵐ s ∂volume, s ∈ uIoc 0 T →
      HasDerivAt ((firstInteriorTime ε) ∘ qδ) (V s) s := by
    filter_upwards [hqδ_ae] with s hs hs_uIoc
    have hs_icc : s ∈ Icc 0 T := (uIcc_of_le hT).symm ▸ uIoc_subset_uIcc hs_uIoc
    have hdiff_T : DifferentiableAt ℝ (firstInteriorTime ε) (qδ s) :=
      ((contDiffOn_firstInteriorTime hε).contDiffAt
        (isOpen_interior.mem_nhds (hqδ_int s hs_icc))).differentiableAt (by simp)
    exact hdiff_T.hasFDerivAt.comp_hasDerivAt s (hs hs_uIoc)
  have hV_int : IntervalIntegrable V volume 0 T :=
    hcomp_ac.intervalIntegrable_of_ae_hasDerivAt hcomp_ae
  have hftc : ∫ s in (0 : ℝ)..T, V s = firstInteriorTime ε (qδ T) - δ := by
    rw [← hqδ0]
    exact hcomp_ac.integral_eq_sub_of_ae_hasDerivAt hcomp_ae
  have hpointwise : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2) ≤ V s := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hadm.ae_mem_U, ae_restrict_mem measurableSet_Ioc] with s hsU hsIoc
    let p := firstInteriorParam ε (qδ s)
    obtain ⟨hp_pos, hp_eq⟩ := firstInteriorParam_spec hε (hqδ_int s (Ioc_subset_Icc_self hsIoc))
    have hfd : fderiv ℝ (firstInteriorTime ε) (qδ s) =
        firstInteriorTimeFDeriv ε p.1 p.2.1 p.2.2 := by
      rw [← hp_eq]; exact (hasFDerivAt_firstInteriorTime hε hp_pos).fderiv
    let h₁₀ := -√(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2)
    let adjH₁ := h₁₀ * Real.cosh (p.2.1 * p.2.2) - p.1 * Real.sinh (p.2.1 * p.2.2)
    let adjH₂ := p.1 * Real.cosh (p.2.1 * p.2.2) - h₁₀ * Real.sinh (p.2.1 * p.2.2)
    have hV_eq : V s = (-adjH₁) * (u s).1 - adjH₂ * (u s).2.1 - (ε * p.2.1) * (u s).2.2 := by
      dsimp only [V]
      rw [hfd, firstInteriorTimeFDeriv_apply, hp_eq, heisControlField_eq]
      dsimp only [adjH₁, adjH₂, h₁₀]
      ring
    rw [hV_eq]
    rw [mem_firstControlSet_iff] at hsU
    have hu1_nonneg : 0 ≤ (u s).1 := (Real.sqrt_nonneg _).trans hsU
    have hsub_nonneg : 0 ≤ (u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2 := by
      have hsq : (u s).2.1 ^ 2 + (u s).2.2 ^ 2 ≤ (u s).1 ^ 2 := by
        calc (u s).2.1 ^ 2 + (u s).2.2 ^ 2 = (√((u s).2.1 ^ 2 + (u s).2.2 ^ 2)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
          _ ≤ (u s).1 ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg ((u s).2.1 ^ 2 + (u s).2.2 ^ 2)]) hsU
      linarith
    have hcs := cauchy_schwarz_3d_le' adjH₂ (ε * p.2.1) (u s).2.1 (u s).2.2
      √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2)
    have hleft_rad : √(adjH₂ ^ 2 + (ε * p.2.1) ^ 2 + 1) = -adjH₁ := by
      have hsq : adjH₂ ^ 2 + (ε * p.2.1) ^ 2 + 1 = (-adjH₁) ^ 2 := by
        linarith [cart_adj_sq_identity ε p.1 p.2.1 p.2.2]
      rw [hsq, Real.sqrt_sq (neg_cart_adjH₁_pos ε p.1 p.2.1 p.2.2).le]
    have hright_rad : √((u s).2.1 ^ 2 + (u s).2.2 ^ 2 +
        (√((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2)) ^ 2) = (u s).1 := by
      rw [Real.sq_sqrt hsub_nonneg]
      have hsq : (u s).2.1 ^ 2 + (u s).2.2 ^ 2 + ((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2) =
          (u s).1 ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hu1_nonneg]
    rw [hleft_rad, hright_rad] at hcs
    linarith
  rw [firstLength_def, ← hftc]
  exact intervalIntegral.integral_mono_ae_restrict hT hadm.integrable_length hV_int hpointwise

private lemma firstLength_le_firstInteriorTime_integrable {ε T : ℝ} (hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (hq0 : q 0 = heisOne) (hqT : q T ∈ interior (firstInvariantDomain ε)) :
    firstLength T u ≤ firstInteriorTime ε (q T) := by
  have hcont_T : ContinuousAt (firstInteriorTime ε) (q T) :=
    ((contDiffOn_firstInteriorTime hε).contDiffAt
      (isOpen_interior.mem_nhds hqT)).continuousAt
  have htend_mul : Tendsto (fun δ : ℝ ↦ heisMul (δ, 0, 0) (q T)) (𝓝[>] 0) (𝓝 (q T)) := by
    have hcont : Continuous (fun δ : ℝ ↦ heisMul (δ, 0, 0) (q T)) := by
      simp only [heisMul_def]; fun_prop
    have h0 : heisMul ((0 : ℝ), 0, 0) (q T) = q T := by rw [← heisOne_def, one_heisMul]
    have ht0 : Tendsto (fun δ : ℝ ↦ heisMul (δ, 0, 0) (q T)) (𝓝[>] (0 : ℝ))
        (𝓝 (heisMul ((0 : ℝ), 0, 0) (q T))) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at ht0
  have htend : Tendsto (fun δ : ℝ ↦ firstInteriorTime ε (heisMul (δ, 0, 0) (q T)) - δ)
      (𝓝[>] 0) (𝓝 (firstInteriorTime ε (q T))) := by
    simpa only [Function.comp_def, id_eq, sub_zero] using
      (hcont_T.tendsto.comp htend_mul).sub
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto htend (eventually_of_mem (U := Set.Ioi (0 : ℝ)) self_mem_nhdsWithin
    fun δ hδ ↦ firstLength_le_shifted_interiorTime_integrable hε (Set.mem_Ioi.mp hδ) hadm hq0)

/-! ### 2. Zero Length on the Boundary Surface `∂D = ∂𝒜` -/

/-- Nonnegativity of `firstLength T u` whenever `0 ≤ T`. -/
theorem firstLength_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ → HeisVec) :
    0 ≤ firstLength T u := by
  rw [firstLength_def]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ Real.sqrt_nonneg _

private lemma firstLength_eq_zero_of_mem_boundarySurface_pos_z {ε T : ℝ} (hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (hq0 : q 0 = heisOne) (hxyT : |(q T).2.1| < (q T).1)
    (hzT : (q T).2.2 = firstBoundaryProfile ε (q T).1 (q T).2.1) :
    firstLength T u = 0 := by
  have hT := hadm.nonneg_time
  have hq0_dom : q 0 ∈ firstInvariantDomain ε := hq0 ▸ heisOne_mem_firstInvariantDomain ε
  have hinv : ∀ t ∈ Icc 0 T, q t ∈ firstInvariantDomain ε :=
    isInvariant_firstInvariantDomain_integrable hε hadm hq0_dom
  set Z₀ : Set ℝ := {t ∈ Icc 0 T | (q t).1 ^ 2 - (q t).2.1 ^ 2 = 0}
  have h0_mem : (0 : ℝ) ∈ Z₀ := ⟨⟨le_rfl, hT⟩, by simp [hq0]⟩
  have hZ₀_closed : IsClosed Z₀ :=
    hadm.continuousOn_q.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_eq ((continuous_fst.pow 2).sub
        ((continuous_fst.comp continuous_snd).pow 2)) continuous_const)
  have hZ₀_bdd : BddAbove Z₀ := ⟨T, fun _ ht ↦ ht.1.2⟩
  set t₀ := sSup Z₀
  have ht₀_mem : t₀ ∈ Z₀ := hZ₀_closed.csSup_mem ⟨0, h0_mem⟩ hZ₀_bdd
  have ht₀_T : t₀ ∈ Icc 0 T := ht₀_mem.1
  have ht₀_edge : (q t₀).1 = |(q t₀).2.1| := by
    have hcone0 := (mem_firstInvariantDomain_iff.mp (hinv t₀ ht₀_T)).1
    have hsq : (q t₀).1 ^ 2 = |(q t₀).2.1| ^ 2 := by rw [sq_abs]; linarith [ht₀_mem.2]
    have hx0 : 0 ≤ (q t₀).1 := (abs_nonneg _).trans hcone0
    nlinarith [abs_nonneg (q t₀).2.1]
  have hT_not_mem : T ∉ Z₀ := fun hmem ↦ by
    have h1 : (q T).1 ^ 2 = |(q T).2.1| ^ 2 := by rw [sq_abs]; linarith [hmem.2]
    have hxT : 0 ≤ (q T).1 := (abs_nonneg _).trans hxyT.le
    nlinarith [abs_nonneg (q T).2.1]
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_T.2 fun heq ↦ hT_not_mem (heq ▸ ht₀_mem)
  have hlen_left : ∫ s in (0 : ℝ)..t₀, √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2) = 0 := by
    rw [intervalIntegral.integral_of_le ht₀_T.1]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    rcases (hadm.null_edge_properties hε hq0_dom ht₀_T ht₀_edge).2 with ⟨_, hpos⟩ | ⟨_, hneg⟩
    · filter_upwards [hpos] with s ⟨h1, h3⟩; simp [h1, h3]
    · filter_upwards [hneg] with s ⟨h1, h3⟩; simp [h1, h3]
  have hstrict_after : ∀ t ∈ Ioc t₀ T, |(q t).2.1| < (q t).1 := fun t ht ↦ by
    have htT : t ∈ Icc 0 T := ⟨ht₀_T.1.trans ht.1.le, ht.2⟩
    have hcone := (mem_firstInvariantDomain_iff.mp (hinv t htT)).1
    have hne : (q t).1 ^ 2 - (q t).2.1 ^ 2 ≠ 0 := fun heq ↦
      not_lt_of_ge (le_csSup hZ₀_bdd ⟨htT, heq⟩) ht.1
    have hge : 0 ≤ (q t).1 ^ 2 - (q t).2.1 ^ 2 := by
      rw [← sq_abs (q t).2.1]; nlinarith [abs_nonneg (q t).2.1]
    have hpos := lt_of_le_of_ne hge (Ne.symm hne)
    rw [← sq_abs (q t).2.1] at hpos
    have hx0 : 0 ≤ (q t).1 := (abs_nonneg _).trans hcone
    nlinarith [abs_nonneg (q t).2.1]
  have hnull_Ioo : ∀ a ∈ Ioo t₀ T, ∀ᵐ s ∂volume, s ∈ Ioc a T →
      √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2) = 0 := by
    intro a ha
    have haT : a ∈ Icc 0 T := ⟨ht₀_T.1.trans ha.1.le, ha.2.le⟩
    have hT_icc : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    have hcone_aT : ∀ t ∈ Icc a T, |(q t).2.1| < (q t).1 :=
      fun t ht ↦ hstrict_after t ⟨ha.1.trans_le ht.1, ht.2⟩
    have hid := hadm.profile_sub_z_identity hε ha.2.le haT hT_icc hcone_aT
    have ha_inv := (mem_firstInvariantDomain_iff.mp (hinv a haT)).2
    have hza_le : (q a).2.2 ≤ firstBoundaryProfile ε (q a).1 (q a).2.1 := (abs_le.mp ha_inv).2
    have hdot_int := hadm.intervalIntegrable_normal_dot hε ha.2.le haT hT_icc hcone_aT
    have hae_U_sub := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc haT.1 le_rfl) le_rfl)
      hadm.ae_mem_U
    have hdot_nonneg :
        0 ≤ᵐ[volume.restrict (Ioc a T ∪ Ioc T a)] fun s ↦ (1 / 2 : ℝ) *
          ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2) := by
      rw [Ioc_eq_empty_of_le ha.2.le, union_empty]
      filter_upwards [hae_U_sub, ae_restrict_mem measurableSet_Ioc] with s hsU hsIoc
      exact mul_nonneg (by positivity)
        (firstNormalVec_dot_nonneg hε (hstrict_after s ⟨ha.1.trans hsIoc.1, hsIoc.2⟩) hsU)
    have hdot_int_nonneg : 0 ≤ ∫ s in a..T, ((1 / 2 : ℝ) *
        ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) := by
      rw [intervalIntegral.integral_of_le ha.2.le]
      refine integral_nonneg_of_ae ?_
      rw [Ioc_eq_empty_of_le ha.2.le, union_empty] at hdot_nonneg
      exact hdot_nonneg
    have hdot_zero : ∫ s in a..T, ((1 / 2 : ℝ) *
        ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) = 0 := by linarith
    have hae0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hdot_nonneg hdot_int).mp
      hdot_zero
    rw [Ioc_eq_empty_of_le ha.2.le, union_empty] at hae0
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae0, hae_U_sub, ae_restrict_mem measurableSet_Ioc] with s hs0 hsU hsIoc
    have hs_cone := hstrict_after s ⟨ha.1.trans hsIoc.1, hsIoc.2⟩
    have hs0' : (firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2 = 0 := by
      simp only [Pi.zero_apply] at hs0
      linarith
    obtain ⟨c, _, hc_eq⟩ := firstNormalVec_dot_eq_zero_implies_proportional hε hs_cone hsU hs0'
    have hsq := firstNormalVec_sq_identity hε hs_cone
    have hdiff0 : (u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2 = 0 := by
      rw [hc_eq]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination c ^ 2 * hsq
    rw [hdiff0, Real.sqrt_zero]
  let a : ℕ → ℝ := fun n ↦ t₀ + (T - t₀) / ((n : ℝ) + 2)
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo t₀ T := fun n ↦ by
    have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < (T - t₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
    have hdiv_lt : (T - t₀) / ((n : ℝ) + 2) < T - t₀ :=
      div_lt_self (by linarith) hn1
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hlen_right : ∫ s in t₀..T, √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2) = 0 := by
    rw [intervalIntegral.integral_of_le ht₀_lt.le]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun n ↦ hnull_Ioo (a n) (ha_mem n)),
      ae_restrict_mem measurableSet_Ioc] with s hs_all hsIoc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hsIoc.1) (sub_pos.mpr ht₀_lt))
    have hgt : a n < s := by
      have h1 : (T - t₀) / ((n : ℝ) + 1) < s - t₀ := by
        have h1' := (lt_div_iff₀ (sub_pos.mpr ht₀_lt)).mp (by simpa [one_div] using hn)
        rwa [mul_comm, ← div_eq_mul_inv] at h1'
      have h2 : (T - t₀) / ((n : ℝ) + 2) ≤ (T - t₀) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr ht₀_lt.le)
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
      dsimp [a]; linarith
    exact hs_all n ⟨hgt, hsIoc.2⟩
  have ht₀_uIcc : t₀ ∈ uIcc 0 T := (uIcc_of_le hT).symm ▸ ht₀_T
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hadm.integrable_length.mono_set (uIcc_subset_uIcc_left ht₀_uIcc))
    (hadm.integrable_length.mono_set (uIcc_subset_uIcc_right ht₀_uIcc))
  rw [firstLength_def, ← hsplit, hlen_left, hlen_right, zero_add]

private lemma firstLength_eq_zero_of_mem_boundarySurface_integrable {ε T : ℝ} (hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsIntegrableFirstTrajectory ε T q u)
    (hq0 : q 0 = heisOne) (hqT : q T ∈ firstBoundarySurface ε) :
    firstLength T u = 0 := by
  rw [mem_firstBoundarySurface_iff] at hqT
  rcases hqT.1.eq_or_lt with hedge | hstrict
  · rw [firstLength_def, intervalIntegral.integral_of_le hadm.nonneg_time]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    have hnull := (hadm.null_edge_properties hε (hq0 ▸ heisOne_mem_firstInvariantDomain ε)
      ⟨hadm.nonneg_time, le_rfl⟩ hedge.symm).2
    rcases hnull with ⟨_, hpos⟩ | ⟨_, hneg⟩
    · filter_upwards [hpos] with s ⟨h1, h3⟩; simp [h1, h3]
    · filter_upwards [hneg] with s ⟨h1, h3⟩; simp [h1, h3]
  · rcases abs_eq (firstBoundaryProfile_nonneg ε hstrict.le) |>.mp hqT.2 with hz_pos | hz_neg
    · exact firstLength_eq_zero_of_mem_boundarySurface_pos_z hε hadm hq0 hstrict hz_pos
    · have hlen_refl :
          firstLength T u = firstLength T fun t ↦ ((u t).1, -(u t).2.1, -(u t).2.2) := by
        simp only [firstLength_def, neg_sq]
      rw [hlen_refl]
      exact firstLength_eq_zero_of_mem_boundarySurface_pos_z hε hadm.reflect_yz
        (by ext <;> simp [hq0]) (by simpa [abs_neg] using hstrict)
        (by dsimp only; rw [firstBoundaryProfile_neg_right]; linarith)

/-- Any admissible trajectory `(q, u)` from `q₀ = (0, 0, 0)` reaching the boundary surface
`firstBoundarySurface ε` (`∂D = ∂𝒜`) has zero Lorentzian length `firstLength T u = 0` (and is
therefore lightlike almost everywhere). -/
theorem firstLength_eq_zero_of_mem_boundarySurface {ε T : ℝ} (hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0 : q 0 = heisOne) (hqT : q T ∈ firstBoundarySurface ε) :
    firstLength T u = 0 :=
  firstLength_eq_zero_of_mem_boundarySurface_integrable hε hadm.toIntegrable hq0 hqT

/-! ### 3. Optimality of Extremals, Theorem 5 (`th:exist`), and Corollary 1 -/

private lemma firstCartExp_polar {ε : ℝ} (hε : 0 < ε) (θ φ t : ℝ) :
    firstCartExp ε (Real.sinh θ * Real.cos φ) (Real.sinh θ * Real.sin φ / ε) t =
      firstExp ε θ φ t := by
  have hrad : √(1 + (Real.sinh θ * Real.cos φ) ^ 2 +
      ε ^ 2 * (Real.sinh θ * Real.sin φ / ε) ^ 2) = Real.cosh θ := by
    have hid : 1 + (Real.sinh θ * Real.cos φ) ^ 2 +
        ε ^ 2 * (Real.sinh θ * Real.sin φ / ε) ^ 2 = Real.cosh θ ^ 2 := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')]
      linear_combination -Real.cosh_sq_sub_sinh_sq θ +
        Real.sinh θ ^ 2 * Real.sin_sq_add_cos_sq φ
    rw [hid, Real.sqrt_sq (Real.cosh_pos θ).le]
  by_cases hb : Real.sinh θ * Real.sin φ ≠ 0
  · rw [firstCartExp_of_h3_ne_zero (div_ne_zero hb hε.ne'), firstExp_of_mul_ne_zero hb, hrad]
  · have hb0 : Real.sinh θ * Real.sin φ = 0 := not_ne_iff.mp hb
    have hh₃ : Real.sinh θ * Real.sin φ / ε = 0 := by simp [hb0]
    rw [hh₃, firstCartExp_h3_zero, firstExp_of_mul_eq_zero hb0, firstFlatExtremal_def]
    have hrad0 : √(1 + (Real.sinh θ * Real.cos φ) ^ 2) = Real.cosh θ := by
      simpa [hb0] using hrad
    rw [hrad0]
    ext <;> dsimp only <;> ring

/-- **Global optimality of Cartesian normal extremals (Section 2.8)**: for `0 < ε`, every
Cartesian normal extremal `t ↦ firstCartExp ε h₂₀ h₃ t` on `[0, T]` (`0 ≤ T`) is globally
optimal in `firstAttainableSet ε`. -/
theorem isFirstOptimal_firstCartExp {ε : ℝ} (hε : 0 < ε) (h₂₀ h₃ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u, IsFirstOptimal ε (firstCartExp ε h₂₀ h₃ T) T (fun t ↦ firstCartExp ε h₂₀ h₃ t) u ∧
      firstLength T u = T := by
  obtain ⟨u, hadm, hq0, hlen⟩ := exists_admissible_firstCartExp hε h₂₀ h₃ hT
  refine ⟨u, ⟨hadm, hq0, rfl, fun T' q' u' hadm' hq0' hqT' ↦ ?_⟩, hlen⟩
  rw [hlen]
  rcases hT.eq_or_lt with rfl | hT_pos
  · rw [firstCartExp_zero] at hqT'
    rw [firstLength_eq_zero_of_mem_boundarySurface hε hadm' hq0'
      (hqT' ▸ heisOne_mem_firstBoundarySurface ε)]
  · have hqT_int : firstCartExp ε h₂₀ h₃ T ∈ interior (firstInvariantDomain ε) :=
      (firstCartExp_bijOn hε).mapsTo (x := (h₂₀, h₃, T)) ⟨trivial, trivial, hT_pos⟩
    calc firstLength T' u'
        ≤ firstInteriorTime ε (firstCartExp ε h₂₀ h₃ T) :=
          (firstLength_le_firstInteriorTime hε hadm' hq0' (hqT'.symm ▸ hqT_int)).trans_eq
            (congrArg (firstInteriorTime ε) hqT')
      _ = T := firstInteriorTime_firstCartExp hε hT_pos

/-- **Global optimality of normal extremals (Section 2.8)**: for `0 < ε` and `0 ≤ T`, every
exponential normal extremal ray `t ↦ firstExp ε θ φ t` is globally optimal. -/
theorem isFirstOptimal_firstExp {ε : ℝ} (hε : 0 < ε) (θ φ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u, IsFirstOptimal ε (firstExp ε θ φ T) T (fun t ↦ firstExp ε θ φ t) u ∧
      firstLength T u = T := by
  obtain ⟨u, hadm, hq0, hlen⟩ := exists_admissible_firstExp hε θ φ hT
  obtain ⟨_, hopt_cart, hlen_cart⟩ :=
    isFirstOptimal_firstCartExp hε (Real.sinh θ * Real.cos φ) (Real.sinh θ * Real.sin φ / ε) hT
  refine ⟨u, ⟨hadm, hq0, rfl, fun T' q' u' hadm' hq0' hqT' ↦ ?_⟩, hlen⟩
  rw [hlen, ← hlen_cart]
  apply hopt_cart.2.2.2 T' q' u' hadm' hq0'
  rwa [firstCartExp_polar hε]

/-- **Global optimality of flat extremals (Section 2.8)**: for `0 < ε`, `s ^ 2 = 1`, and
`0 ≤ T`, every flat extremal `t ↦ firstFlatExtremal (-cosh θ) (s * sinh θ) t` with constant
control `(cosh θ, s * sinh θ, 0)` is globally optimal. -/
theorem isFirstOptimal_firstFlatExtremal {ε : ℝ} (hε : 0 < ε) (θ s : ℝ) {T : ℝ}
    (hs : s ^ 2 = 1) (hT : 0 ≤ T) :
    let q := fun t ↦ firstFlatExtremal (-Real.cosh θ) (s * Real.sinh θ) t
    let u : ℝ → HeisVec := fun _ ↦ (Real.cosh θ, s * Real.sinh θ, 0)
    IsFirstOptimal ε (q T) T q u ∧ firstLength T u = T := by
  intro q u
  obtain ⟨hadm, hq0, hlen⟩ := isAdmissibleTrajectory_firstFlatExtremal ε θ s T hs hT
  obtain ⟨_, hopt_cart, hlen_cart⟩ := isFirstOptimal_firstCartExp hε (s * Real.sinh θ) 0 hT
  have hflat_eq : firstCartExp ε (s * Real.sinh θ) 0 T = q T := by
    rw [firstCartExp_h3_zero]
    have hrad : √(1 + (s * Real.sinh θ) ^ 2) = Real.cosh θ := by
      have hid : 1 + (s * Real.sinh θ) ^ 2 = Real.cosh θ ^ 2 := by
        calc 1 + (s * Real.sinh θ) ^ 2 = 1 + s ^ 2 * Real.sinh θ ^ 2 := by ring
          _ = 1 + Real.sinh θ ^ 2 := by rw [hs, one_mul]
          _ = Real.cosh θ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
      rw [hid, Real.sqrt_sq (Real.cosh_pos θ).le]
    rw [hrad]
    dsimp only [q]
    rw [firstFlatExtremal_def]
    ext <;> dsimp only <;> ring
  refine ⟨⟨hadm, hq0, rfl, fun T' q' u' hadm' hq0' hqT' ↦ ?_⟩, hlen⟩
  rw [hlen, ← hlen_cart]
  exact hopt_cart.2.2.2 T' q' u' hadm' hq0' (hqT'.trans hflat_eq.symm)

/-- **Optimality of boundary lightlike trajectories (Section 2.8)**: for `0 < ε`, any admissible
trajectory `(q, u)` from `heisOne` ending on `firstBoundarySurface ε` has `firstLength T u = 0`
and is globally optimal. -/
theorem isFirstOptimal_of_mem_boundarySurface {ε T : ℝ} (hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0 : q 0 = heisOne) (hqT : q T ∈ firstBoundarySurface ε) :
    IsFirstOptimal ε (q T) T q u ∧ firstLength T u = 0 := by
  have hlen : firstLength T u = 0 := firstLength_eq_zero_of_mem_boundarySurface hε hadm hq0 hqT
  refine ⟨⟨hadm, hq0, rfl, fun T' q' u' hadm' hq0' hqT' ↦ ?_⟩, hlen⟩
  rw [hlen, firstLength_eq_zero_of_mem_boundarySurface hε hadm' hq0' (hqT'.symm ▸ hqT)]

/-- **Corollary 1 (`lor_heis2.tex`, Section 2.4)**: for `0 < ε`, `sinh θ * sin φ ≠ 0`, and
`0 < t`, the curved normal extremal `firstExp ε θ φ` defines a local real-analytic diffeomorphism
near `(t, θ, φ)` whose image rays are globally (hence locally) optimal. -/
theorem isFirstOptimal_local_of_h3_ne_zero {ε θ φ t : ℝ} (hε : 0 < ε)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) (ht : 0 < t) :
    ∃ e : OpenPartialHomeomorph HeisVec HeisVec,
      (t, θ, φ) ∈ e.source ∧
      (∀ p ∈ e.source, e p = firstExp ε p.2.1 p.2.2 p.1) ∧
      ContDiffOn ℝ ω e e.source ∧
      ContDiffOn ℝ ω e.symm e.target ∧
      (∀ p ∈ e.source, 0 ≤ p.1 →
        ∃ u, IsFirstOptimal ε (e p) p.1 (fun s ↦ firstExp ε p.2.1 p.2.2 s) u ∧
          firstLength p.1 u = p.1) := by
  obtain ⟨e, hsrc, heq, hcd, hcd_symm⟩ := firstExp_localDiffeo_of_h3_ne_zero hε hb ht
  refine ⟨e, hsrc, heq, hcd, hcd_symm, fun p hp hp1 ↦ ?_⟩
  rw [heq p hp]
  exact isFirstOptimal_firstExp hε p.2.1 p.2.2 hp1

/-- **Theorem 5 (`th:exist`)**: for `0 < ε`, every point `q₁ ∈ firstAttainableSet ε` is joined
from `q₀ = (0, 0, 0)` by a globally length-maximizing admissible trajectory. -/
theorem exists_firstOptimal {ε : ℝ} (hε : 0 < ε) {q₁ : HeisVec}
    (hq₁ : q₁ ∈ firstAttainableSet ε) :
    ∃ T q u, IsFirstOptimal ε q₁ T q u := by
  by_cases hsurf : q₁ ∈ firstBoundarySurface ε
  · obtain ⟨T, q, u, hadm, hq0, hqT⟩ := hq₁
    exact ⟨T, q, u, hqT ▸ (isFirstOptimal_of_mem_boundarySurface hε hadm hq0 (hqT.symm ▸ hsurf)).1⟩
  · have hq₁_dom : q₁ ∈ firstInvariantDomain ε := firstAttainableSet_subset_domain hε hq₁
    have hq₁_int : q₁ ∈ interior (firstInvariantDomain ε) := by
      by_contra hnot
      exact hsurf (by
        rw [← frontier_firstInvariantDomain_eq hε, (isClosed_firstInvariantDomain ε).frontier_eq]
        exact ⟨hq₁_dom, hnot⟩)
    obtain ⟨p', hp', hp'_eq⟩ := (firstCartExp_bijOn hε).surjOn hq₁_int
    obtain ⟨u', hopt', _⟩ := isFirstOptimal_firstCartExp hε p'.1 p'.2.1 (T := p'.2.2)
      (le_of_lt hp'.2.2)
    exact ⟨p'.2.2, fun t ↦ firstCartExp ε p'.1 p'.2.1 t, u', hp'_eq ▸ hopt'⟩

/-- Equivalence characterization of Theorem 5 (`th:exist`): an optimal trajectory to `q₁`
exists if and only if `q₁ ∈ firstAttainableSet ε`. -/
theorem exists_firstOptimal_iff {ε : ℝ} (hε : 0 < ε) {q₁ : HeisVec} :
    (∃ T q u, IsFirstOptimal ε q₁ T q u) ↔ q₁ ∈ firstAttainableSet ε :=
  ⟨fun ⟨T, q, u, hadm, hq0, hqT, _⟩ ↦ ⟨T, q, u, hadm, hq0, hqT⟩, exists_firstOptimal hε⟩

/-! ### 4. Theorem 13 (1): General Left-Invariant Lorentzian Length Maximizers -/

private lemma heisLeftDeriv_eq (p v : HeisVec) :
    heisLeftDeriv p v = (v.1, v.2.1, v.2.2 + (p.1 * v.2.1 - v.1 * p.2.1) / 2) := rfl

private lemma heisLeftDeriv_eq_bracket (p w : HeisVec) :
    heisLeftDeriv p w = w + (1 / 2 : ℝ) • heisBracket p w := by
  ext <;> simp [heisLeftDeriv_eq]; ring

private lemma heisLeftDerivInv_eq_bracket (p v : HeisVec) :
    heisLeftDerivInv p v = v - (1 / 2 : ℝ) • heisBracket p v := by
  ext <;> simp [heisLeftDerivInv_apply]; ring

private lemma linear_map_integral_components (A : HeisVec →ₗ[ℝ] HeisVec) {T : ℝ} (hT : 0 ≤ T)
    {q v : ℝ → HeisVec}
    (hi1 : IntervalIntegrable (fun s ↦ (v s).1) volume 0 T)
    (hi2 : IntervalIntegrable (fun s ↦ (v s).2.1) volume 0 T)
    (hi3 : IntervalIntegrable (fun s ↦ (v s).2.2) volume 0 T)
    (hx : ∀ t ∈ Icc 0 T, (q t).1 = (q 0).1 + ∫ s in (0 : ℝ)..t, (v s).1)
    (hy : ∀ t ∈ Icc 0 T, (q t).2.1 = (q 0).2.1 + ∫ s in (0 : ℝ)..t, (v s).2.1)
    (hz : ∀ t ∈ Icc 0 T, (q t).2.2 = (q 0).2.2 + ∫ s in (0 : ℝ)..t, (v s).2.2) :
    IntervalIntegrable (fun s ↦ (A (v s)).1) volume 0 T ∧
    IntervalIntegrable (fun s ↦ (A (v s)).2.1) volume 0 T ∧
    IntervalIntegrable (fun s ↦ (A (v s)).2.2) volume 0 T ∧
    (∀ t ∈ Icc 0 T, (A (q t)).1 = (A (q 0)).1 + ∫ s in (0 : ℝ)..t, (A (v s)).1) ∧
    (∀ t ∈ Icc 0 T, (A (q t)).2.1 = (A (q 0)).2.1 + ∫ s in (0 : ℝ)..t, (A (v s)).2.1) ∧
    (∀ t ∈ Icc 0 T, (A (q t)).2.2 = (A (q 0)).2.2 + ∫ s in (0 : ℝ)..t, (A (v s)).2.2) := by
  let e₁ : HeisVec := (1, 0, 0)
  let e₂ : HeisVec := (0, 1, 0)
  let e₃ : HeisVec := (0, 0, 1)
  have hcomp : ∀ x : HeisVec,
      A x = x.1 • A e₁ + x.2.1 • A e₂ + x.2.2 • A e₃ := fun x ↦ by
    have hx_eq : x = x.1 • e₁ + x.2.1 • e₂ + x.2.2 • e₃ := by ext <;> simp [e₁, e₂, e₃]
    conv_lhs => rw [hx_eq]
    simp only [map_add, map_smul]
  have h1_eq : ∀ x : HeisVec, (A x).1 =
      (A e₁).1 * x.1 + (A e₂).1 * x.2.1 + (A e₃).1 * x.2.2 := fun x ↦ by
    (conv_lhs => rw [hcomp x]); simp [smul_eq_mul]; ring
  have h2_eq : ∀ x : HeisVec, (A x).2.1 =
      (A e₁).2.1 * x.1 + (A e₂).2.1 * x.2.1 + (A e₃).2.1 * x.2.2 := fun x ↦ by
    (conv_lhs => rw [hcomp x]); simp [smul_eq_mul]; ring
  have h3_eq : ∀ x : HeisVec, (A x).2.2 =
      (A e₁).2.2 * x.1 + (A e₂).2.2 * x.2.1 + (A e₃).2.2 * x.2.2 := fun x ↦ by
    (conv_lhs => rw [hcomp x]); simp [smul_eq_mul]; ring
  have hint_proj : ∀ (c₁ c₂ c₃ : ℝ),
      IntervalIntegrable (fun s ↦ c₁ * (v s).1 + c₂ * (v s).2.1 + c₃ * (v s).2.2) volume 0 T ∧
      ∀ t ∈ Icc 0 T,
        c₁ * (q t).1 + c₂ * (q t).2.1 + c₃ * (q t).2.2 =
          (c₁ * (q 0).1 + c₂ * (q 0).2.1 + c₃ * (q 0).2.2) +
            ∫ s in (0 : ℝ)..t, (c₁ * (v s).1 + c₂ * (v s).2.1 + c₃ * (v s).2.2) := by
    intro c₁ c₂ c₃
    refine ⟨((hi1.const_mul c₁).add (hi2.const_mul c₂)).add (hi3.const_mul c₃), fun t ht ↦ ?_⟩
    have ht' : t ∈ uIcc 0 T := (uIcc_of_le hT).symm ▸ ht
    have h1t := (hi1.mono_set (uIcc_subset_uIcc_left ht')).const_mul c₁
    have h2t := (hi2.mono_set (uIcc_subset_uIcc_left ht')).const_mul c₂
    have h3t := (hi3.mono_set (uIcc_subset_uIcc_left ht')).const_mul c₃
    rw [intervalIntegral.integral_add (h1t.add h2t) h3t, intervalIntegral.integral_add h1t h2t,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hx t ht, hy t ht, hz t ht]
    ring
  obtain ⟨hI1, hEq1⟩ := hint_proj (A e₁).1 (A e₂).1 (A e₃).1
  obtain ⟨hI2, hEq2⟩ := hint_proj (A e₁).2.1 (A e₂).2.1 (A e₃).2.1
  obtain ⟨hI3, hEq3⟩ := hint_proj (A e₁).2.2 (A e₂).2.2 (A e₃).2.2
  simp_rw [← h1_eq] at hI1 hEq1
  simp_rw [← h2_eq] at hI2 hEq2
  simp_rw [← h3_eq] at hI3 hEq3
  exact ⟨hI1, hI2, hI3, hEq1, hEq2, hEq3⟩

private def heisLeftDeriv_left_mul_eq (p : HeisVec) :
    HeisVec →ₗ[ℝ] HeisVec where
  toFun := heisLeftDeriv p
  map_add' u v := by ext <;> simp [heisLeftDeriv_eq]; ring
  map_smul' c v := by ext <;> simp [heisLeftDeriv_eq]; ring

@[simp] private lemma heisLeftDeriv_left_mul_eq_apply (p v : HeisVec) :
    heisLeftDeriv_left_mul_eq p v = heisLeftDeriv p v := rfl

/-- **Theorem 13 (1)**: For any general left-invariant Lorentzian structure `(B, e₀)` on the
Heisenberg group (`IsLorentzBilinear B`, `B e₀ e₀ < 0`) whose future cone meets the commutant
`ℝ X₃(q₀)` trivially (`generalFutureCone B e₀ ∩ {v | v.1 = 0 ∧ v.2.1 = 0} = {(0, 0, 0)}`), any
pair of points `q₀, q₁ ∈ M` joined by a future-causal trajectory admits a length-maximizing
future-causal trajectory. -/
theorem generalLorentz_exists_maximizer_of_disjoint_commutant
    {B : HeisVec →ₗ[ℝ] HeisVec →ₗ[ℝ] ℝ} (hB : IsLorentzBilinear B)
    {e₀ : HeisVec} (he₀ : B e₀ e₀ < 0)
    (hcomm : generalFutureCone B e₀ ∩ {v : HeisVec | v.1 = 0 ∧ v.2.1 = 0} = {(0, 0, 0)})
    {q₀ q₁ : HeisVec}
    (hreach : ∃ T₀ q₀_cur v₀, IsGeneralCausalTrajectory B e₀ T₀ q₀_cur v₀ ∧
      q₀_cur 0 = q₀ ∧ q₀_cur T₀ = q₁) :
    ∃ T_star q_star v_star,
      IsGeneralCausalTrajectory B e₀ T_star q_star v_star ∧
      q_star 0 = q₀ ∧ q_star T_star = q₁ ∧
      ∀ T q v, IsGeneralCausalTrajectory B e₀ T q v →
        q 0 = q₀ → q T = q₁ →
        generalLorentzLength B T q v ≤ generalLorentzLength B T_star q_star v_star := by
  obtain ⟨ε', L, hε', hL_brack, hL_mul, hL_form, hL_cone⟩ :=
    exists_heisenberg_automorphism_to_firstForm hB he₀ hcomm
  have hL_symm_brack : ∀ u v,
      L.symm (heisBracket u v) = heisBracket (L.symm u) (L.symm v) := by
    intro u v
    apply L.injective
    rw [L.apply_symm_apply, hL_brack, L.apply_symm_apply, L.apply_symm_apply]
  have hL_symm_mul : ∀ p q, L.symm (heisMul p q) = heisMul (L.symm p) (L.symm q) := by
    intro p q
    apply L.injective
    rw [L.apply_symm_apply, hL_mul, L.apply_symm_apply, L.apply_symm_apply]
  have hL_derivInv : ∀ p v, L (heisLeftDerivInv p v) = heisLeftDerivInv (L p) (L v) := by
    intro p v
    rw [heisLeftDerivInv_eq_bracket, heisLeftDerivInv_eq_bracket, map_sub, map_smul, hL_brack]
  have hL_deriv : ∀ p w, L (heisLeftDeriv p w) = heisLeftDeriv (L p) (L w) := by
    intro p w
    rw [heisLeftDeriv_eq_bracket, heisLeftDeriv_eq_bracket, map_add, map_smul, hL_brack]
  have hL_cont : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  have hL_symm_cont : Continuous L.symm := L.symm.toLinearMap.continuous_of_finiteDimensional
  let pull : ∀ {T : ℝ} {q v : ℝ → HeisVec},
      IsGeneralCausalTrajectory B e₀ T q v → q 0 = q₀ → q T = q₁ →
      ∃ q' u', IsIntegrableFirstTrajectory ε' T q' u' ∧
        q' 0 = heisOne ∧ q' T = L.symm (heisMul (heisInv q₀) q₁) ∧
        generalLorentzLength B T q v = firstLength T u' := by
    intro T q v htraj hq_0 hq_T
    rcases (isGeneralCausalTrajectory_iff B e₀ T q v).mp htraj with
      ⟨hT, hcont, hi1, hi2, hi3, hx, hy, hz, hae⟩
    let q_tilde : ℝ → HeisVec := fun t ↦ heisMul (heisInv q₀) (q t)
    let v_tilde : ℝ → HeisVec := fun t ↦ heisLeftDeriv (heisInv q₀) (v t)
    let A := L.symm.toLinearMap.comp (heisLeftDeriv_left_mul_eq (heisInv q₀))
    let q' : ℝ → HeisVec := fun t ↦ L.symm (q_tilde t)
    let v' : ℝ → HeisVec := fun t ↦ A (v t)
    have hq_tilde_int :
        (∀ t ∈ Icc 0 T, (q_tilde t).1 = (q_tilde 0).1 + ∫ s in (0 : ℝ)..t, (v_tilde s).1) ∧
        (∀ t ∈ Icc 0 T, (q_tilde t).2.1 = (q_tilde 0).2.1 +
          ∫ s in (0 : ℝ)..t, (v_tilde s).2.1) ∧
        (∀ t ∈ Icc 0 T,
          (q_tilde t).2.2 = (q_tilde 0).2.2 + ∫ s in (0 : ℝ)..t, (v_tilde s).2.2) := by
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · simp only [q_tilde, v_tilde, heisMul_fst, heisLeftDeriv_eq]; rw [hx t ht]; ring
      · simp only [q_tilde, v_tilde, heisMul_snd_fst, heisLeftDeriv_eq]; rw [hy t ht]; ring
      · have ht' : t ∈ uIcc 0 T := (uIcc_of_le hT).symm ▸ ht
        have h1t := (hi1.mono_set (uIcc_subset_uIcc_left ht')).const_mul ((heisInv q₀).2.1 / 2)
        have h2t := (hi2.mono_set (uIcc_subset_uIcc_left ht')).const_mul ((heisInv q₀).1 / 2)
        have h3t := hi3.mono_set (uIcc_subset_uIcc_left ht')
        have heq_fn : (fun s ↦ (v_tilde s).2.2) =
            fun s ↦ (v s).2.2 + (((heisInv q₀).1 / 2) * (v s).2.1 -
              ((heisInv q₀).2.1 / 2) * (v s).1) := by
          funext s; simp [v_tilde, heisLeftDeriv_eq]; ring
        rw [heq_fn, intervalIntegral.integral_add h3t (h2t.sub h1t),
          intervalIntegral.integral_sub h2t h1t, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        simp only [q_tilde, heisMul_snd_snd]
        rw [hx t ht, hy t ht, hz t ht]; ring
    obtain ⟨hi1_t, hi2_t, hi3_t, hx_t, hy_t, hz_t⟩ := linear_map_integral_components
      (heisLeftDeriv_left_mul_eq (heisInv q₀)) hT hi1 hi2 hi3 hx hy hz
    obtain ⟨hi1', hi2', hi3', hx', hy', hz'⟩ := linear_map_integral_components
      L.symm.toLinearMap hT hi1_t hi2_t hi3_t hq_tilde_int.1 hq_tilde_int.2.1 hq_tilde_int.2.2
    simp only [LinearEquiv.coe_coe] at hi1' hi2' hi3' hx' hy' hz'
    let w : ℝ → HeisVec := fun t ↦ heisLeftDerivInv (q' t) (v' t)
    let u' : ℝ → HeisVec := fun t ↦ ((w t).1, (w t).2.1, (w t).2.2 / ε')
    have hq'_cont : ContinuousOn q' (Icc 0 T) := by
      have hmul_cont : Continuous (fun r : HeisVec ↦ heisMul (heisInv q₀) r) := by
        simp only [heisMul_def]; fun_prop
      exact (hL_symm_cont.comp hmul_cont).comp_continuousOn hcont
    have hw_mc : ∀ t, L (w t) = heisLeftDerivInv (q t) (v t) := fun t ↦ by
      dsimp only [w, q', v', A, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [heisLeftDeriv_left_mul_eq_apply, hL_derivInv, L.apply_symm_apply, L.apply_symm_apply]
      have hinv : heisLeftDerivInv (heisMul (heisInv q₀) (q t))
          (heisLeftDeriv (heisInv q₀) (v t)) = heisLeftDerivInv (q t) (v t) := by
        ext <;> simp [heisMul_def, heisLeftDeriv_eq]; ring
      exact hinv
    have h_ctrl_eq : ∀ t, heisControlField ε' heisOne (u' t) = w t := fun t ↦ by
      ext
      · simp only [heisControlField_eq, u']
      · simp only [heisControlField_eq, u']
      · simp only [heisControlField_eq, heisOne_snd_fst, zero_div, neg_zero, zero_mul,
          heisOne_fst, add_zero, zero_add, u']
        exact mul_div_cancel₀ _ hε'.ne'
    have hz_vel_eq : ∀ t, -((q' t).2.1 / 2) * (u' t).1 + ((q' t).1 / 2) * (u' t).2.1 +
        ε' * (u' t).2.2 = (v' t).2.2 := fun t ↦ by
      dsimp only [u', w]; rw [heisLeftDerivInv_apply]; field_simp [hε'.ne']; ring
    have hw1_eq : ∀ t, (w t).1 = (v' t).1 := fun t ↦ by
      simp only [w, heisLeftDerivInv_apply]
    have hw2_eq : ∀ t, (w t).2.1 = (v' t).2.1 := fun t ↦ by
      simp only [w, heisLeftDerivInv_apply]
    have hv'_eq : ∀ t, L.symm (heisLeftDeriv_left_mul_eq (heisInv q₀) (v t)) = v' t :=
      fun _ ↦ rfl
    have hq'_eq : ∀ t, L.symm (q_tilde t) = q' t := fun _ ↦ rfl
    simp_rw [hv'_eq, hq'_eq] at hi1' hi2' hi3' hx' hy' hz'
    have hq'1_cont : ContinuousOn (fun t ↦ (q' t).1) (uIcc 0 T) :=
      (uIcc_of_le hT).symm ▸ hq'_cont.fst
    have hq'2_cont : ContinuousOn (fun t ↦ (q' t).2.1) (uIcc 0 T) :=
      (uIcc_of_le hT).symm ▸ hq'_cont.snd.fst
    have hw3_int : IntervalIntegrable (fun t ↦ (w t).2.2) volume 0 T := by
      have heq : (fun t ↦ (w t).2.2) = fun t ↦
          (v' t).2.2 - ((1 / 2 : ℝ) * ((q' t).1 * (v' t).2.1) -
            (1 / 2 : ℝ) * ((q' t).2.1 * (v' t).1)) := by
        funext t; simp only [w, heisLeftDerivInv_apply]; ring
      rw [heq]
      exact hi3'.sub (((hi2'.continuousOn_mul hq'1_cont).const_mul (1 / 2)).sub
        ((hi1'.continuousOn_mul hq'2_cont).const_mul (1 / 2)))
    have hadm' : IsIntegrableFirstTrajectory ε' T q' u' :=
      { nonneg_time := hT
        continuousOn_q := hq'_cont
        integrable_u1 := by simpa only [u', hw1_eq] using hi1'
        integrable_u2 := by simpa only [u', hw2_eq] using hi2'
        integrable_u3 := hw3_int.div_const ε'
        integrable_z_vel := by simpa only [hz_vel_eq] using hi3'
        integral_x := fun t ht ↦ by simpa only [u', hw1_eq] using hx' t ht
        integral_y := fun t ht ↦ by simpa only [u', hw2_eq] using hy' t ht
        integral_z := fun t ht ↦ by simpa only [hz_vel_eq] using hz' t ht
        ae_mem_U := by
          filter_upwards [hae] with t ht
          rw [← hL_cone (u' t), h_ctrl_eq t, hw_mc t]
          exact ht }
    refine ⟨q', u', hadm', ?_, ?_, ?_⟩
    · dsimp only [q', q_tilde]
      rw [hq_0, heisInv_heisMul]
      exact map_zero L.symm
    · simp only [q', q_tilde, hq_T]
    · simp only [generalLorentzLength_def, firstLength_def]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s _ ↦ ?_)
      have hquad : leftInvariantForm B (q s) (v s) =
          -(u' s).1 ^ 2 + (u' s).2.1 ^ 2 + (u' s).2.2 ^ 2 := by
        rw [leftInvariantForm_def, ← hw_mc s, hL_form, ← h_ctrl_eq s]
        exact firstLorentzForm_frame hε'.ne' heisOne (u' s)
      rw [hquad]
      congr 1; ring
  rcases hreach with ⟨T₀, q₀_cur, v₀, hadm₀, hq0_0, hq0_T⟩
  obtain ⟨q₀', u₀', hadm₀', hq₀'_0, hq₀'_T, _⟩ := pull hadm₀ hq0_0 hq0_T
  set q₁' := L.symm (heisMul (heisInv q₀) q₁)
  have hq₁'_dom : q₁' ∈ firstInvariantDomain ε' := by
    rw [← hq₀'_T]
    exact isInvariant_firstInvariantDomain_integrable hε' hadm₀'
      (hq₀'_0 ▸ heisOne_mem_firstInvariantDomain ε') T₀ ⟨hadm₀'.nonneg_time, le_rfl⟩
  have hq₁'_att : q₁' ∈ firstAttainableSet ε' := by
    rw [firstAttainableSet_eq_domain hε']
    exact hq₁'_dom
  obtain ⟨T_star, q_first_star, u_first_star, hopt_first⟩ := exists_firstOptimal hε' hq₁'_att
  let B_push := (heisLeftDeriv_left_mul_eq q₀).comp L.toLinearMap
  let q_star : ℝ → HeisVec := fun t ↦ heisMul q₀ (L (q_first_star t))
  let v_star : ℝ → HeisVec := fun t ↦
    B_push (heisControlField ε' (q_first_star t) (u_first_star t))
  obtain ⟨hadm_s, hq_s0, hq_sT, hopt_s⟩ := hopt_first
  have hq_star_cont : ContinuousOn q_star (Icc 0 T_star) := by
    have hmul_cont : Continuous (fun r : HeisVec ↦ heisMul q₀ r) := by
      simp only [heisMul_def]; fun_prop
    exact (hmul_cont.comp hL_cont).comp_continuousOn hadm_s.continuousOn_q
  let f_ctrl : ℝ → HeisVec := fun t ↦ heisControlField ε' (q_first_star t) (u_first_star t)
  have h_ctrl_int1 : IntervalIntegrable (fun t ↦ (f_ctrl t).1) volume 0 T_star := by
    simpa only [f_ctrl, heisControlField_eq] using hadm_s.integrable_u1
  have h_ctrl_int2 : IntervalIntegrable (fun t ↦ (f_ctrl t).2.1) volume 0 T_star := by
    simpa only [f_ctrl, heisControlField_eq] using hadm_s.integrable_u2
  have h_ctrl_int3 : IntervalIntegrable (fun t ↦ (f_ctrl t).2.2) volume 0 T_star := by
    simpa only [f_ctrl, heisControlField_eq] using hadm_s.integrable_z_vel
  obtain ⟨hi1_L, hi2_L, hi3_L, hx_L, hy_L, hz_L⟩ := linear_map_integral_components
    L.toLinearMap hadm_s.nonneg_time h_ctrl_int1 h_ctrl_int2 h_ctrl_int3
    (fun t ht ↦ by simpa only [f_ctrl, heisControlField_eq] using hadm_s.integral_x t ht)
    (fun t ht ↦ by simpa only [f_ctrl, heisControlField_eq] using hadm_s.integral_y t ht)
    (fun t ht ↦ by simpa only [f_ctrl, heisControlField_eq] using hadm_s.integral_z t ht)
  simp only [LinearEquiv.coe_coe] at hi1_L hi2_L hi3_L hx_L hy_L hz_L
  obtain ⟨hi1_p, hi2_p, hi3_p, _, _, _⟩ := linear_map_integral_components
    B_push hadm_s.nonneg_time h_ctrl_int1 h_ctrl_int2 h_ctrl_int3
    (fun t ht ↦ by simpa only [f_ctrl, heisControlField_eq] using hadm_s.integral_x t ht)
    (fun t ht ↦ by simpa only [f_ctrl, heisControlField_eq] using hadm_s.integral_y t ht)
    (fun t ht ↦ by simpa only [f_ctrl, heisControlField_eq] using hadm_s.integral_z t ht)
  have hmc_star : ∀ t, heisLeftDerivInv (q_star t) (v_star t) =
      L (heisControlField ε' heisOne (u_first_star t)) := fun t ↦ by
    dsimp only [q_star, v_star, B_push, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [heisLeftDeriv_left_mul_eq_apply]
    have hinv : heisLeftDerivInv (heisMul q₀ (L (q_first_star t)))
        (heisLeftDeriv q₀ (L (heisControlField ε' (q_first_star t) (u_first_star t)))) =
        heisLeftDerivInv (L (q_first_star t))
          (L (heisControlField ε' (q_first_star t) (u_first_star t))) := by
      ext <;> simp [heisMul_def, heisLeftDeriv_eq]; ring
    have hctrl : heisControlField ε' (q_first_star t) (u_first_star t) =
        heisLeftDeriv (q_first_star t) (heisControlField ε' heisOne (u_first_star t)) := by
      rw [heisLeftDeriv_heisControlField, heisMul_one]
    rw [hinv, ← hL_derivInv, hctrl, heisLeftDerivInv_heisLeftDeriv]
  have hstar_adm : IsGeneralCausalTrajectory B e₀ T_star q_star v_star := by
    rw [isGeneralCausalTrajectory_iff]
    refine ⟨hadm_s.nonneg_time, hq_star_cont, hi1_p, hi2_p, hi3_p, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hx' := hx_L t ht
      dsimp only [f_ctrl] at hx'
      simp only [q_star, v_star, B_push, LinearMap.comp_apply, LinearEquiv.coe_coe,
        heisLeftDeriv_left_mul_eq_apply, heisMul_fst, heisLeftDeriv_eq]
      rw [hx']; ring
    · intro t ht
      have hy' := hy_L t ht
      dsimp only [f_ctrl] at hy'
      simp only [q_star, v_star, B_push, LinearMap.comp_apply, LinearEquiv.coe_coe,
        heisLeftDeriv_left_mul_eq_apply, heisMul_snd_fst, heisLeftDeriv_eq]
      rw [hy']; ring
    · intro t ht
      have ht' : t ∈ uIcc 0 T_star := (uIcc_of_le hadm_s.nonneg_time).symm ▸ ht
      have h1t := (hi1_L.mono_set (uIcc_subset_uIcc_left ht')).const_mul (q₀.2.1 / 2)
      have h2t := (hi2_L.mono_set (uIcc_subset_uIcc_left ht')).const_mul (q₀.1 / 2)
      have h3t := hi3_L.mono_set (uIcc_subset_uIcc_left ht')
      have heq_fn : (fun s ↦ (v_star s).2.2) =
          fun s ↦ (L (f_ctrl s)).2.2 + ((q₀.1 / 2) * (L (f_ctrl s)).2.1 -
            (q₀.2.1 / 2) * (L (f_ctrl s)).1) := by
        funext s; simp only [v_star, f_ctrl, B_push, LinearMap.comp_apply, LinearEquiv.coe_coe,
          heisLeftDeriv_left_mul_eq_apply, heisLeftDeriv_eq]; ring
      rw [heq_fn, intervalIntegral.integral_add h3t (h2t.sub h1t),
        intervalIntegral.integral_sub h2t h1t, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp only [q_star, heisMul_snd_snd]
      rw [hx_L t ht, hy_L t ht, hz_L t ht]; ring
    · filter_upwards [hadm_s.ae_mem_U] with t ht
      rw [hmc_star t, hL_cone]
      exact ht
  have hstar_len :
      generalLorentzLength B T_star q_star v_star = firstLength T_star u_first_star := by
    simp only [generalLorentzLength_def, firstLength_def]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s _ ↦ ?_)
    have hquad : leftInvariantForm B (q_star s) (v_star s) =
        -(u_first_star s).1 ^ 2 + (u_first_star s).2.1 ^ 2 + (u_first_star s).2.2 ^ 2 := by
      rw [leftInvariantForm_def, hmc_star s, hL_form]
      exact firstLorentzForm_frame hε'.ne' heisOne (u_first_star s)
    rw [hquad]
    congr 1; ring
  refine ⟨T_star, q_star, v_star, hstar_adm, ?_, ?_, fun T q v hadm hq_0 hq_T ↦ ?_⟩
  · dsimp only [q_star]
    rw [hq_s0, show L heisOne = heisOne from map_zero L, heisMul_one]
  · simp only [q_star, hq_sT, q₁', L.apply_symm_apply, ← heisMul_assoc, heisMul_heisInv,
      one_heisMul]
  · obtain ⟨q', u', hadm', hq'_0, hq'_T, hlen_eq⟩ := pull hadm hq_0 hq_T
    rw [hlen_eq, hstar_len]
    by_cases hsurf : q₁' ∈ firstBoundarySurface ε'
    · rw [firstLength_eq_zero_of_mem_boundarySurface_integrable hε' hadm' hq'_0 (hq'_T ▸ hsurf)]
      exact firstLength_nonneg hadm_s.nonneg_time u_first_star
    · have hq₁'_int : q₁' ∈ interior (firstInvariantDomain ε') := by
        by_contra hnot
        exact hsurf (by
          rw [← frontier_firstInvariantDomain_eq hε',
            (isClosed_firstInvariantDomain ε').frontier_eq]
          exact ⟨hq₁'_dom, hnot⟩)
      obtain ⟨p, hp, hp_eq⟩ := (firstCartExp_bijOn hε').surjOn hq₁'_int
      have hp_pos : 0 < p.2.2 := hp.2.2
      obtain ⟨u_cart, hopt_cart, hlen_cart⟩ :=
        isFirstOptimal_firstCartExp hε' p.1 p.2.1 hp_pos.le
      have hT_cart : firstLength p.2.2 u_cart = firstInteriorTime ε' q₁' := by
        rw [hlen_cart, ← hp_eq]
        exact (firstInteriorTime_firstCartExp hε' hp_pos).symm
      have hopt_bound : firstLength T_star u_first_star = firstInteriorTime ε' q₁' := by
        have h1 := hopt_s p.2.2 (fun t ↦ firstCartExp ε' p.1 p.2.1 t) u_cart
          hopt_cart.1 hopt_cart.2.1 (hp_eq ▸ hopt_cart.2.2.1)
        have h2 := hopt_cart.2.2.2 T_star q_first_star u_first_star
          hadm_s hq_s0 (hq_sT.trans hp_eq.symm)
        linarith [hT_cart]
      rw [hopt_bound]
      exact (firstLength_le_firstInteriorTime_integrable hε' hadm' hq'_0
        (hq'_T ▸ hq₁'_int)).trans_eq (congrArg (firstInteriorTime ε') hq'_T)

private def witnessFirstLorentzBilinear : HeisVec →ₗ[ℝ] HeisVec →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ -u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
      map_add' := fun v w ↦ by simp; ring
      map_smul' := fun c v ↦ by simp; ring }
  map_add' u w := LinearMap.ext fun v ↦ by simp; ring
  map_smul' c u := LinearMap.ext fun v ↦ by simp; ring

@[simp] private lemma witnessFirstLorentzBilinear_apply (u v : HeisVec) :
    witnessFirstLorentzBilinear u v = -u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 := rfl

/-- Non-vacuity joint-hypothesis witness for
`generalLorentz_exists_maximizer_of_disjoint_commutant`: the standard `ε = 1` first-family
Lorentzian bilinear form `-u₁ v₁ + u₂ v₂ + u₃ v₃` with `e₀ = (1, 0, 0)`, `q₀ = (0, 0, 0)`, and
`q₁ = (1, 0, 0)` jointly satisfies `IsLorentzBilinear B`, `B e₀ e₀ < 0`,
`C̃ ∩ ℝ X₃(q₀) = {0}`, and future-causal reachability from `q₀` to `q₁`. -/
theorem witness_generalLorentz_exists_maximizer_hyps :
    ∃ (B : HeisVec →ₗ[ℝ] HeisVec →ₗ[ℝ] ℝ) (e₀ q₀ q₁ : HeisVec),
      IsLorentzBilinear B ∧
      B e₀ e₀ < 0 ∧
      generalFutureCone B e₀ ∩ {v : HeisVec | v.1 = 0 ∧ v.2.1 = 0} = {(0, 0, 0)} ∧
      (∃ T₀ q₀_cur v₀, IsGeneralCausalTrajectory B e₀ T₀ q₀_cur v₀ ∧
        q₀_cur 0 = q₀ ∧ q₀_cur T₀ = q₁) := by
  refine ⟨witnessFirstLorentzBilinear, (1, 0, 0), (0, 0, 0), (1, 0, 0), ?_, by norm_num, ?_, ?_⟩
  · refine ⟨fun u v ↦ by simp; ring, ⟨(1, 0, 0), (0, 1, 0), (0, 0, 1), ?_⟩⟩
    norm_num
  · ext v
    simp only [mem_inter_iff, mem_generalFutureCone_iff, witnessFirstLorentzBilinear_apply,
      mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hvv, _⟩, hv1, hv2⟩
      rw [hv1, hv2] at hvv
      have hv3_sq : v.2.2 ^ 2 ≤ 0 := by linarith
      have hv3 : v.2.2 = 0 := sq_eq_zero_iff.mp (le_antisymm hv3_sq (sq_nonneg v.2.2))
      ext <;> simp [hv1, hv2, hv3]
    · rintro rfl
      norm_num
  · refine ⟨1, (fun t ↦ (t, 0, 0)), (fun _ ↦ (1, 0, 0)), ?_, rfl, rfl⟩
    rw [isGeneralCausalTrajectory_iff]
    refine ⟨zero_le_one, ?_, intervalIntegrable_const, intervalIntegrable_const,
      intervalIntegrable_const, ?_, ?_, ?_, ?_⟩
    · exact (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
    · intro t _; simp
    · intro t _; simp
    · intro t _; simp
    · refine ae_of_all _ fun t ↦ ?_
      rw [mem_generalFutureCone_iff]
      have hderiv : heisLeftDerivInv (t, 0, 0) (1, 0, 0) = (1, 0, 0) := by
        ext <;> simp
      rw [hderiv]
      norm_num

end Papers.arxiv_2511_19140
