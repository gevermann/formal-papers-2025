/-
Copyright (c) 2025 Jacob Kewarth (source paper, CC BY 4.0).
Adapted from "On the Rigidity of the Roots of Power Series with Constrained Coefficients"
(https://arxiv.org/abs/2505.18317), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
Modifications: Formalized in Lean 4; provided without warranties of any kind;
no endorsement by the original author is implied.
-/

module

public import PaperLib.Analysis.Complex.ConstrainedSeries.Connectedness
public import Papers.arxiv_2505_18317.Recursion

/-!
# Connectedness Dichotomy for Constrained Power Series Root Sets

Connectedness and local connectedness of `unitSigmaSet (Complex.ofReal '' S)` and
`sigmaSet (Complex.ofReal '' S)` for normalized symmetric integer coefficient sets `S`
(Section 5 of `Sigma_Sets.tex`, `arXiv:2505.18317v1`).

## Source correspondence

Corresponds to Section 5 (`lines 720–892`) of `Sigma_Sets.tex`
(`arXiv:2505.18317v1`):
* Theorem 5.1 (`\label{conn-crit}`, lines 724–731): `sigmaSet_connectedness_criterion`.
* Proposition 5.2 (lines 761–777): `exists_not_mem_sigmaSet_Ioo_inv`,
  `not_isPreconnected_sigmaSet_inter_pos_real`, `not_isPreconnected_unitSigmaSet_inter_pos_real`.
* Corollary 5.3 (lines 779–787): `not_isPreconnected_sigmaSet_of_three_le_totalGap`,
  `not_isPreconnected_unitSigmaSet_of_three_le_totalGap`.
* Proposition 5.4 (lines 822–830): `connected_nakajimaGraph_of_totalGap_le_two`,
  `isConnected_unitSigmaSet_of_totalGap_le_two`,
  `locallyConnectedSpace_unitSigmaSet_of_totalGap_le_two`.
* Theorem 5.5 (lines 835–842): `unitSigmaSet_connectedness_dichotomy`.
* Proposition 5.6 (lines 849–870): `annulus_inv_sqrt_half_subset_unitSigmaSet`.
* Corollary 5.7 (lines 874–880): `unitSigmaSet_eq_sigmaSet_of_totalGap_le_two`.

For statement notes and counterexamples, see `Papers/arxiv-2505.18317/README.md` (`##
Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_18317

open Complex Filter Metric Set Topology ConstrainedPowerSeries
open scoped Pointwise

section PrivateHelpers

private lemma not_isPreconnected_of_exists_lt_gt_ne_norm {A : Set ℂ} {x : ℝ}
    (hz₁ : ∃ z₁ ∈ A, ‖z₁‖ < x) (hz₂ : ∃ z₂ ∈ A, x < ‖z₂‖)
    (hne : ∀ z ∈ A, ‖z‖ ≠ x) : ¬ IsPreconnected A := by
  intro hpre
  rw [isPreconnected_iff_subset_of_disjoint] at hpre
  have hsub : A ⊆ Metric.ball (0 : ℂ) x ∪ (Metric.closedBall (0 : ℂ) x)ᶜ := by
    intro z hz
    rw [Set.mem_union, Set.mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
    exact lt_or_gt_of_ne (hne z hz)
  have hdisj : A ∩ (Metric.ball (0 : ℂ) x ∩ (Metric.closedBall (0 : ℂ) x)ᶜ) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      not_le, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hlt hgt
    linarith
  rcases hpre (Metric.ball (0 : ℂ) x) (Metric.closedBall (0 : ℂ) x)ᶜ Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl hsub hdisj with h1 | h2
  · obtain ⟨z₂, hz₂A, hz₂_gt⟩ := hz₂
    have hz₂_lt : ‖z₂‖ < x := mem_ball_zero_iff.mp (h1 hz₂A)
    linarith
  · obtain ⟨z₁, hz₁A, hz₁_lt⟩ := hz₁
    have hz₁_gt : x < ‖z₁‖ := by
      have h := h2 hz₁A
      rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at h
      exact h
    linarith

private lemma inv_sqrt_div_add_one_le_norm_of_tsum_eq_zero {S : Set ℝ}
    (hS : Bornology.IsBounded S) {p : ℕ → ℝ} (hp : ∀ j, p j ∈ S) (hp0 : p 0 ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (him : z.im ≠ 0) (hroot : ∑' j, (p j : ℂ) * z ^ j = 0) :
    (Real.sqrt (maxAbsCoeff S / |p 0|) + 1)⁻¹ ≤ ‖z‖ := by
  let c : ℝ := (p 0)⁻¹
  let S' : Set ℝ := (c * ·) '' S
  let p' : ℕ → ℝ := fun j ↦ c * p j
  have hS'_bdd : Bornology.IsBounded S' := by
    obtain ⟨B, hB⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hS
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨|c| * max B 0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mem_closedBall_zero_iff.mp (hB hs)).trans (le_max_left B 0)) (abs_nonneg c)
  have hp' : ∀ j, p' j ∈ S' := fun j ↦ ⟨p j, hp j, rfl⟩
  have hroot' : ∑' j, (p' j : ℂ) * z ^ j = 0 := by
    have hfun : (fun j ↦ (p' j : ℂ) * z ^ j) = fun j ↦ (c : ℂ) * ((p j : ℂ) * z ^ j) := by
      ext j
      dsimp only [p']
      push_cast
      ring
    rw [hfun, tsum_mul_left, hroot, mul_zero]
  have htwo := abs_twoStepSeq_le_twoStepThreshold_of_tsum_eq_zero hS'_bdd hp' hz him hroot' 0
  have hq0 : |twoStepSeq p' (2 * (z⁻¹).re) (‖z‖⁻¹ ^ 2) 0| = 1 := by
    rw [twoStepSeq_zero]
    dsimp only [p', c]
    rw [inv_mul_cancel₀ hp0, abs_one]
  rw [hq0, twoStepThreshold_def] at htwo
  have hM'_le : maxAbsCoeff S' ≤ maxAbsCoeff S / |p 0| := by
    have hnonneg : 0 ≤ maxAbsCoeff S / |p 0| :=
      div_nonneg (maxAbsCoeff_nonneg S) (abs_nonneg _)
    refine (maxAbsCoeff_le_iff hS'_bdd hnonneg).mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Real.norm_eq_abs, abs_mul, div_eq_inv_mul, abs_inv]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff hS hs)
      (inv_nonneg.mpr (abs_nonneg _))
  have hz0 : z ≠ 0 := fun h0 ↦ him (by simp [h0])
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hinv_sub_pos : 0 < ‖z‖⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hznorm_pos).mpr hzlt)
  have hle_div : 1 ≤ (maxAbsCoeff S / |p 0|) / (‖z‖⁻¹ - 1) ^ 2 :=
    htwo.trans (div_le_div_of_nonneg_right hM'_le (sq_nonneg _))
  have hsq_le : (‖z‖⁻¹ - 1) ^ 2 ≤ maxAbsCoeff S / |p 0| :=
    (one_le_div (sq_pos_of_pos hinv_sub_pos)).mp hle_div
  have hsub_le : ‖z‖⁻¹ - 1 ≤ Real.sqrt (maxAbsCoeff S / |p 0|) := by
    calc ‖z‖⁻¹ - 1 ≤ Real.sqrt ((‖z‖⁻¹ - 1) ^ 2) :=
          (Real.sqrt_sq hinv_sub_pos.le).symm.le
      _ ≤ Real.sqrt (maxAbsCoeff S / |p 0|) := Real.sqrt_le_sqrt hsq_le
  have hinv_le : ‖z‖⁻¹ ≤ Real.sqrt (maxAbsCoeff S / |p 0|) + 1 := by linarith
  have hpos_rhs : 0 < Real.sqrt (maxAbsCoeff S / |p 0|) + 1 := by positivity
  calc (Real.sqrt (maxAbsCoeff S / |p 0|) + 1)⁻¹ ≤ (‖z‖⁻¹)⁻¹ :=
        (inv_le_inv₀ hpos_rhs (inv_pos.mpr hznorm_pos)).mpr hinv_le
    _ = ‖z‖ := inv_inv ‖z‖

private lemma exists_pos_consec_sub_ge_three {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (hsym : IsSymmetricCoeffSet S) (hgap : 3 ≤ totalGap S) :
    ∃ s s' : ℝ, IsConsecutiveIn S s s' ∧ 1 ≤ s ∧ 3 ≤ s' - s ∧ 4 ≤ maxAbsCoeff S := by
  have htwo : ∃ a ∈ S, ∃ b ∈ S, a < b :=
    ⟨-1, hS.neg_one_mem hsym, 1, hS.one_mem, by norm_num⟩
  obtain ⟨a, b, hab, hrel⟩ := exists_isConsecutiveIn_eq_totalGap hS.finite htwo
  rw [relativeGap_eq_abs_sub_of_isNormalizedCoeffSet hS, abs_sub_comm,
    abs_of_pos (sub_pos.mpr hab.2.2.1)] at hrel
  have hba : 3 ≤ b - a := hrel.symm ▸ hgap
  have ha_ge_one_or : 1 ≤ a ∨ b ≤ -1 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha_lt, hb_gt⟩
    have ha_ge : -1 ≤ a := by
      by_contra hlt
      exact hab.2.2.2 (-1) (hS.neg_one_mem hsym) ⟨lt_of_not_ge hlt, by linarith⟩
    have hb_le : b ≤ 1 := by
      by_contra hgt
      exact hab.2.2.2 1 hS.one_mem ⟨by linarith, lt_of_not_ge hgt⟩
    linarith
  rcases ha_ge_one_or with ha1 | hb1
  · have h4 : 4 ≤ b := by linarith
    have hbM : b ≤ maxAbsCoeff S :=
      (le_abs_self b).trans
        (by simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hab.2.1)
    exact ⟨a, b, hab, ha1, hba, h4.trans hbM⟩
  · have hconsec_neg : IsConsecutiveIn S (-b) (-a) := by
      refine ⟨neg_mem_of_isSymmetricCoeffSet hsym hab.2.1,
        neg_mem_of_isSymmetricCoeffSet hsym hab.1, by linarith [hab.2.2.1], ?_⟩
      intro x hx ⟨hbx, hxa⟩
      exact hab.2.2.2 (-x) (neg_mem_of_isSymmetricCoeffSet hsym hx) ⟨by linarith, by linarith⟩
    have h4 : 4 ≤ -a := by linarith
    have haM : -a ≤ maxAbsCoeff S :=
      (le_abs_self (-a)).trans
        (by simpa [Real.norm_eq_abs] using
          norm_le_maxAbsCoeff_of_finite hS.finite (neg_mem_of_isSymmetricCoeffSet hsym hab.1))
    exact ⟨-b, -a, hconsec_neg, by linarith, by linarith, h4.trans haM⟩

private lemma isConnected_pos_real_of_eq_Ico {A : Set ℂ} {a : ℝ} (ha : a < 1)
    (hA : A ∩ (Complex.ofReal '' Set.Ioi 0) = Complex.ofReal '' Set.Ico a 1) :
    IsConnected (A ∩ (Complex.ofReal '' Set.Ioi 0)) := by
  rw [hA]
  exact (isConnected_Ico ha).image Complex.ofReal Complex.continuous_ofReal.continuousOn

private lemma maxAbsCoeff_eq_of_finite_mem {S : Set ℝ} (hS : S.Finite) {M : ℝ}
    (hM0 : 0 ≤ M) (hM_mem : M ∈ S) (hle : ∀ s ∈ S, |s| ≤ M) : maxAbsCoeff S = M := by
  apply le_antisymm
  · exact (maxAbsCoeff_le_iff hS.isBounded hM0).mpr fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hle s hs
  · have h := norm_le_maxAbsCoeff_of_finite hS hM_mem
    rwa [Real.norm_eq_abs, abs_of_nonneg hM0] at h

private lemma totalGap_eq_of_isConsecutiveIn {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {a b : ℝ} (hab : IsConsecutiveIn S a b)
    (hle : ∀ x y : ℝ, IsConsecutiveIn S x y → y - x ≤ b - a) : totalGap S = b - a := by
  apply le_antisymm
  · rw [totalGap_def]
    refine csSup_le ⟨b - a, a, b, hab, ?_⟩ ?_
    · rw [relativeGap_eq_abs_sub_of_isNormalizedCoeffSet hS, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hab.2.2.1)]
    · rintro g ⟨x, y, hxy, rfl⟩
      rw [relativeGap_eq_abs_sub_of_isNormalizedCoeffSet hS, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hxy.2.2.1)]
      exact hle x y hxy
  · have hrel := relativeGap_le_totalGap_of_isConsecutiveIn hS.finite hab
    rwa [relativeGap_eq_abs_sub_of_isNormalizedCoeffSet hS, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hab.2.2.1)] at hrel

private lemma pos_real_eq_Ico_and_isConnected {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (hico : Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 ⊆
      unitSigmaSet (Complex.ofReal '' S)) :
    unitSigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0) =
      Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 ∧
    sigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0) =
      Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 ∧
    IsConnected (unitSigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0)) ∧
    IsConnected (sigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0)) := by
  have hM1 : 1 ≤ maxAbsCoeff S := by
    simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hS.one_mem
  have hsub_pos : Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 ⊆
      unitSigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0) := by
    intro z hz
    refine ⟨hico hz, ?_⟩
    obtain ⟨x, ⟨hx_lo, _⟩, rfl⟩ := hz
    exact ⟨x, lt_of_lt_of_le (inv_pos.mpr (by linarith)) hx_lo, rfl⟩
  have hsub_sigma : sigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0) ⊆
      Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 := by
    rintro z ⟨hz_sigma, x, hx0, rfl⟩
    have hann := sigmaSet_image_ofReal_subset_annulus_maxAbsCoeff hS hz_sigma
    have hnorm_x : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact ⟨x, ⟨hnorm_x ▸ hann.1, hnorm_x ▸ hann.2⟩, rfl⟩
  have heq_unit : unitSigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0) =
      Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 :=
    Subset.antisymm
      ((Set.inter_subset_inter_left _ (unitSigmaSet_subset_sigmaSet _)).trans hsub_sigma)
      hsub_pos
  have heq_sigma : sigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0) =
      Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 :=
    Subset.antisymm hsub_sigma
      (hsub_pos.trans (Set.inter_subset_inter_left _ (unitSigmaSet_subset_sigmaSet _)))
  have ha_lt1 : (maxAbsCoeff S + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact ⟨heq_unit, heq_sigma,
    isConnected_pos_real_of_eq_Ico ha_lt1 heq_unit,
    isConnected_pos_real_of_eq_Ico ha_lt1 heq_sigma⟩

private lemma mem_unitSigmaSet_of_real_annulus {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (hsym : IsSymmetricCoeffSet S) (hgap : totalGap S ≤ 2) {z : ℂ} (him : z.im = 0)
    (hlo : (maxAbsCoeff S + 1)⁻¹ ≤ ‖z‖) (hhi : ‖z‖ < 1) :
    z ∈ unitSigmaSet (Complex.ofReal '' S) := by
  have hneg_M : -maxAbsCoeff S ∈ S :=
    neg_maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
  have hpos_M : maxAbsCoeff S ∈ S :=
    maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
  have hsub := real_Ico_subset_unitSigmaSet_of_totalGap_le_two hS hneg_M hpos_M hgap
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
  have hnorm_eq : ‖z‖ = |z.re| := by
    conv_lhs => rw [hz_eq, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt 0 z.re with hre | hre
  · rw [hz_eq]
    have habs : |z.re| = z.re := abs_of_nonneg hre
    exact hsub ⟨z.re, ⟨by linarith [hnorm_eq, habs], by linarith [hnorm_eq, habs]⟩, rfl⟩
  · have hnz_eq : -z = ((-z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    have habs : |z.re| = -z.re := abs_of_neg hre
    have hnz_mem : -z ∈ unitSigmaSet (Complex.ofReal '' S) := by
      rw [hnz_eq]
      exact hsub ⟨-z.re, ⟨by linarith [hnorm_eq, habs], by linarith [hnorm_eq, habs]⟩, rfl⟩
    exact (neg_mem_unitSigmaSet_image_ofReal_iff hsym).mp hnz_mem

private lemma mem_unitSigmaSet_of_oneStepRec {S : Set ℝ} (hS : Bornology.IsBounded S)
    {x r C : ℝ} (hr1 : 1 < r) (hrx : r = x⁻¹) {p : ℕ → ℝ} (hp : ∀ j, p j ∈ S)
    (hp0 : p 0 = 1) (hq : ∀ j, |oneStepSeq p r j| ≤ C) :
    (x : ℂ) ∈ unitSigmaSet (Complex.ofReal '' S) := by
  have hq_bdd : Bornology.IsBounded (Set.range (oneStepSeq (fun j ↦ (p j : ℂ)) (r : ℂ))) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨C, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hmap : oneStepSeq (fun j ↦ (p j : ℂ)) (r : ℂ) j = ((oneStepSeq p r j : ℝ) : ℂ) :=
      oneStepSeq_map Complex.ofRealHom p r j
    rw [mem_closedBall_zero_iff, hmap, Complex.norm_real, Real.norm_eq_abs]
    exact hq j
  have hr_norm : 1 < ‖(r : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ r)] using hr1
  have hmem := (one_div_mem_unitSigmaSet_iff_exists_isBounded_oneStepSeq
    (isBounded_image_ofReal_iff.mpr hS) hr_norm).mpr
    ⟨fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hp j, rfl⟩, by simp [hp0], hq_bdd⟩
  have hinv_eq : (1 / (r : ℂ)) = (x : ℂ) := by
    rw [hrx, Complex.ofReal_inv, one_div, inv_inv]
  rwa [hinv_eq] at hmem

private lemma tail_norm_le_geom {p : ℕ → ℝ} {z : ℂ} {B ρ : ℝ} (hB : ∀ j, |p j| ≤ B)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hz : ‖z‖ = ρ) (m : ℕ) :
    ‖∑' k : ℕ, (p (k + m) : ℂ) * z ^ (k + m)‖ ≤ B * ρ ^ m / (1 - ρ) := by
  have hgeom : Summable (fun k : ℕ ↦ (B * ρ ^ m) * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hterm : ∀ k : ℕ, ‖(p (k + m) : ℂ) * z ^ (k + m)‖ ≤ (B * ρ ^ m) * ρ ^ k := by
    intro k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hz, pow_add]
    calc |p (k + m)| * (ρ ^ k * ρ ^ m) ≤ B * (ρ ^ k * ρ ^ m) :=
          mul_le_mul_of_nonneg_right (hB _) (by positivity)
      _ = (B * ρ ^ m) * ρ ^ k := by ring
  have hnsum : Summable (fun k : ℕ ↦ ‖(p (k + m) : ℂ) * z ^ (k + m)‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖∑' k : ℕ, (p (k + m) : ℂ) * z ^ (k + m)‖
      ≤ ∑' k : ℕ, ‖(p (k + m) : ℂ) * z ^ (k + m)‖ := norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' k : ℕ, (B * ρ ^ m) * ρ ^ k := hnsum.tsum_le_tsum hterm hgeom
    _ = B * ρ ^ m / (1 - ρ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

end PrivateHelpers

section Proposition52

/-- **Positive-real gap witness for large total gap:** If `S : Set ℝ` is normalized, symmetric,
integer-valued, and satisfies `3 ≤ totalGap S`, then there exists
`x ∈ ((maxAbsCoeff S + 1)⁻¹, (maxAbsCoeff S)⁻¹)` with `(x : ℂ) ∉ sigmaSet (Complex.ofReal '' S)`. -/
theorem exists_not_mem_sigmaSet_Ioo_inv {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S) (hgap : 3 ≤ totalGap S) :
    ∃ x ∈ Set.Ioo (maxAbsCoeff S + 1)⁻¹ (maxAbsCoeff S)⁻¹,
      (x : ℂ) ∉ sigmaSet (Complex.ofReal '' S) := by
  obtain ⟨s, s', hs_consec, hs1, hss', hM4⟩ := exists_pos_consec_sub_ge_three hS hsym hgap
  let M : ℝ := maxAbsCoeff S
  have hs'_le_M : s' ≤ M :=
    (le_abs_self s').trans
      (by simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hs_consec.2.1)
  let D : ℝ := M ^ 2 + 4 * s + 6
  have hD_lo : M ^ 2 < D := by dsimp only [D]; linarith
  have hD_hi : D < (M + 2) ^ 2 := by
    dsimp only [D]
    have h1 : (M + 2) ^ 2 = M ^ 2 + 4 * M + 4 := by ring
    linarith
  have hsqrt_lo : M < Real.sqrt D := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ M)]
    exact Real.sqrt_lt_sqrt (sq_nonneg M) hD_lo
  have hsqrt_hi : Real.sqrt D < M + 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ M + 2)]
    exact Real.sqrt_lt_sqrt (by positivity) hD_hi
  let r : ℝ := (-M + Real.sqrt D) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hquad : (M + r) * r = s + 3 / 2 := by
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by dsimp only [D]; positivity)
    calc (M + r) * r = (Real.sqrt D ^ 2 - M ^ 2) / 4 := by dsimp only [r]; ring
      _ = (D - M ^ 2) / 4 := by rw [hsqD]
      _ = s + 3 / 2 := by dsimp only [D]; ring
  let x : ℝ := (M + r)⁻¹
  have hx_mem : x ∈ Set.Ioo (M + 1)⁻¹ M⁻¹ := by
    refine ⟨?_, ?_⟩
    · exact (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)
    · exact (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)
  refine ⟨x, hx_mem, ?_⟩
  intro hx_sigma
  rw [mem_sigmaSet_image_ofReal_iff hS.finite.isBounded] at hx_sigma
  obtain ⟨_, p, hp, hp0, hroot⟩ := hx_sigma
  have hE1_lt : oneStepThreshold (Complex.ofReal '' S) (x : ℂ) < 3 / 2 := by
    have hx_pos : 0 < x := inv_pos.mpr (by linarith)
    have hx_norm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    rw [oneStepThreshold_def, maxAbsCoeff_image_ofReal, hx_norm]
    have hinv_x : x⁻¹ = M + r := inv_inv (M + r)
    rw [hinv_x]
    change M / (M + r - 1) < 3 / 2
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hnot : ∀ p' : ℕ → ℝ, (∀ j, p' j ∈ S) → 1 ≤ p' 0 →
      ∑' j, (p' j : ℂ) * (x : ℂ) ^ j = 0 → False := by
    intro p' hp' hp'0 hroot'
    have hq_le : ∀ j, |oneStepSeq p' (M + r) j| ≤
        oneStepThreshold (Complex.ofReal '' S) (x : ℂ) := by
      intro j
      have hmap : oneStepSeq (fun k ↦ (p' k : ℂ)) (x : ℂ)⁻¹ j =
          ((oneStepSeq p' (M + r) j : ℝ) : ℂ) := by
        have hinv : (x : ℂ)⁻¹ = ((M + r : ℝ) : ℂ) := by
          dsimp only [x]
          push_cast
          exact inv_inv ((M : ℂ) + (r : ℂ))
        rw [hinv]
        exact oneStepSeq_map Complex.ofRealHom p' (M + r) j
      have hnorm := norm_oneStepSeq_le_oneStepThreshold_of_tsum_eq_zero
        (isBounded_image_ofReal_iff.mpr hS.finite.isBounded) (fun k ↦ ⟨p' k, hp' k, rfl⟩)
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (by linarith)))
        (by rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr (by linarith)).le]
            exact inv_lt_one_of_one_lt₀ (by linarith)) hroot' j
      rwa [hmap, Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hq_lt : ∀ j, |oneStepSeq p' (M + r) j| < 3 / 2 := fun j ↦ (hq_le j).trans_lt hE1_lt
    by_cases hp'2 : 2 ≤ p' 0
    · have hp1_lb : -M ≤ p' 1 :=
        (abs_le.mp (by simpa [Real.norm_eq_abs] using
          norm_le_maxAbsCoeff_of_finite hS.finite (hp' 1))).1
      have hq1_val : oneStepSeq p' (M + r) 1 = p' 1 + (M + r) * p' 0 := by simp
      have hq1_ge : 4 < oneStepSeq p' (M + r) 1 := by nlinarith
      linarith [(abs_lt.mp (hq_lt 1)).2]
    · obtain ⟨k0, hk0⟩ := hInt (p' 0) (hp' 0)
      have hk0_eq : k0 = 1 := by
        have h1 : (1 : ℤ) ≤ k0 := by exact_mod_cast (hk0.symm ▸ hp'0)
        have h2 : k0 < 2 := by exact_mod_cast (hk0.symm ▸ lt_of_not_ge hp'2)
        omega
      have hp'0_eq : p' 0 = 1 := by rw [← hk0, hk0_eq]; norm_num
      have hp1_abs : |p' 1| ≤ M := by
        simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite (hp' 1)
      by_cases hp1_eq : p' 1 = -M
      · have hq1_val : oneStepSeq p' (M + r) 1 = r := by
          simp [oneStepSeq_succ, oneStepSeq_zero, hp'0_eq, hp1_eq]
        have hq2_val : oneStepSeq p' (M + r) 2 = p' 2 + s + 3 / 2 := by
          rw [oneStepSeq_succ, hq1_val, hquad]
          ring
        have hneg_p2 : -p' 2 ∈ S := neg_mem_of_isSymmetricCoeffSet hsym (hp' 2)
        have hnot_betw := hs_consec.2.2.2 (-p' 2) hneg_p2
        rcases le_or_gt (-p' 2) s with hle | hgt
        · have hge : 3 / 2 ≤ oneStepSeq p' (M + r) 2 := by linarith
          linarith [(abs_lt.mp (hq_lt 2)).2]
        · have hge_s' : s' ≤ -p' 2 := by
            by_contra hlt_s'
            exact hnot_betw ⟨hgt, lt_of_not_ge hlt_s'⟩
          have hle_neg : oneStepSeq p' (M + r) 2 ≤ -3 / 2 := by linarith
          linarith [(abs_lt.mp (hq_lt 2)).1]
      · obtain ⟨k1, hk1⟩ := hInt (p' 1) (hp' 1)
        obtain ⟨kM, hkM⟩ :=
          hInt M (maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym)
        have hk_ge : -kM + 1 ≤ k1 := by
          have h1 : -kM ≤ k1 := by
            have : -(kM : ℝ) ≤ (k1 : ℝ) := by rw [hkM, hk1]; exact (abs_le.mp hp1_abs).1
            exact_mod_cast this
          have hne : k1 ≠ -kM := fun heq ↦ hp1_eq (by rw [← hk1, heq, Int.cast_neg, hkM])
          omega
        have hp1_ge : -M + 1 ≤ p' 1 := by
          have hreal : ((-kM + 1 : ℤ) : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hk_ge
          push_cast at hreal
          linarith [hkM, hk1]
        have hq1_ge : 1 + r ≤ oneStepSeq p' (M + r) 1 := by
          simp only [oneStepSeq_succ, oneStepSeq_zero, hp'0_eq, mul_one]
          linarith
        have hq2_ge : 3 / 2 + r ≤ oneStepSeq p' (M + r) 2 := by
          rw [oneStepSeq_succ]
          have hp2_lb : -M ≤ p' 2 :=
            (abs_le.mp (by simpa [Real.norm_eq_abs] using
              norm_le_maxAbsCoeff_of_finite hS.finite (hp' 2))).1
          have hmul : (M + r) * (1 + r) ≤ (M + r) * oneStepSeq p' (M + r) 1 :=
            mul_le_mul_of_nonneg_left hq1_ge (by linarith)
          have hcalc : -M + (M + r) * (1 + r) = s + 3 / 2 + r := by linear_combination hquad
          linarith
        linarith [(abs_lt.mp (hq_lt 2)).2]
  rcases lt_or_gt_of_ne hp0 with hp0_neg | hp0_pos
  · have hp0_le : 1 ≤ -p 0 := by
      have h := hS.one_le_abs (hp 0) hp0
      rwa [abs_of_neg hp0_neg] at h
    have hfun : (fun j ↦ ((-p j : ℝ) : ℂ) * (x : ℂ) ^ j) =
        fun j ↦ -((p j : ℂ) * (x : ℂ) ^ j) := by
      ext j; push_cast; ring
    exact hnot (fun j ↦ -p j) (fun j ↦ neg_mem_of_isSymmetricCoeffSet hsym (hp j)) hp0_le
      (by rw [hfun, tsum_neg, hroot, neg_zero])
  · have hp0_ge : 1 ≤ p 0 := by
      have h := hS.one_le_abs (hp 0) hp0
      rwa [abs_of_pos hp0_pos] at h
    exact hnot p hp hp0_ge hroot

private lemma not_isPreconnected_of_subset_sigmaSet {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S) (hgap : 3 ≤ totalGap S)
    {A : Set ℂ} (hA_sub : A ⊆ sigmaSet (Complex.ofReal '' S))
    (h1 : (((maxAbsCoeff S + 1)⁻¹ : ℝ) : ℂ) ∈ A)
    (h2 : (((maxAbsCoeff S)⁻¹ : ℝ) : ℂ) ∈ A) : ¬ IsPreconnected A := by
  obtain ⟨_, _, _, _, _, hM4⟩ := exists_pos_consec_sub_ge_three hS hsym hgap
  obtain ⟨x, ⟨hx_lo, hx_hi⟩, hx_not⟩ :=
    exists_not_mem_sigmaSet_Ioo_inv hS hsym hInt hgap
  let M : ℝ := maxAbsCoeff S
  have hinv_lt_sqrt : M⁻¹ < (Real.sqrt M + 1)⁻¹ := by
    have hsqrt_lt : Real.sqrt M < M - 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ M - 1)]
      exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
    exact (inv_lt_inv₀ (by linarith) (by positivity)).mpr (by linarith)
  have hnorm1 : ‖(((M + 1)⁻¹ : ℝ) : ℂ)‖ = (M + 1)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr (by linarith)).le]
  have hnorm2 : ‖((M⁻¹ : ℝ) : ℂ)‖ = M⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr (by linarith)).le]
  refine not_isPreconnected_of_exists_lt_gt_ne_norm
    ⟨_, h1, hnorm1.symm ▸ hx_lo⟩ ⟨_, h2, hnorm2.symm ▸ hx_hi⟩ ?_
  intro z hzA hnorm
  have hz := hA_sub hzA
  by_cases him : z.im = 0
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
    have hnorm_re : ‖z‖ = |z.re| := by
      conv_lhs => rw [hz_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_re] at hnorm
    have hx_nonneg : 0 ≤ x := le_trans (inv_pos.mpr (by linarith)).le hx_lo.le
    rcases abs_eq hx_nonneg |>.mp hnorm with hre | hre
    · exact hx_not (by rwa [← hre, ← hz_eq])
    · have hz_neg : -z = (x : ℂ) := by
        rw [hz_eq, hre]
        push_cast
        ring
      exact hx_not (hz_neg ▸ (neg_mem_sigmaSet_image_ofReal_iff hsym).mpr hz)
  · obtain ⟨hz_lt, p, hp, hp0, hroot⟩ := (mem_sigmaSet_image_ofReal_iff hS.finite.isBounded).mp hz
    have hlow := inv_sqrt_div_add_one_le_norm_of_tsum_eq_zero hS.finite.isBounded hp hp0
      (mem_ball_zero_iff.mpr hz_lt) him hroot
    have hp0_ge : 1 ≤ |p 0| := hS.one_le_abs (hp 0) hp0
    have hdiv_le : M / |p 0| ≤ M := div_le_self (by linarith) hp0_ge
    have hsqrt_le : (Real.sqrt M + 1)⁻¹ ≤ (Real.sqrt (M / |p 0|) + 1)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (by linarith [Real.sqrt_le_sqrt hdiv_le])
    have hlt_norm : x < ‖z‖ := hx_hi.trans (hinv_lt_sqrt.trans_le (hsqrt_le.trans hlow))
    linarith

/-- **Disconnectedness of the positive real trace of `sigmaSet`:** Under the hypotheses of
`exists_not_mem_sigmaSet_Ioo_inv`, `sigmaSet (Complex.ofReal '' S) ∩ ℝ₊` is not preconnected. -/
theorem not_isPreconnected_sigmaSet_inter_pos_real {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S) (hgap : 3 ≤ totalGap S) :
    ¬ IsPreconnected (sigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0)) := by
  obtain ⟨_, _, _, _, _, hM4⟩ := exists_pos_consec_sub_ge_three hS hsym hgap
  refine not_isPreconnected_of_subset_sigmaSet hS hsym hInt hgap Set.inter_subset_left
    ⟨unitSigmaSet_subset_sigmaSet _
        (by simpa using inv_maxAbsCoeff_add_one_mem_unitSigmaSet hS hsym),
      (maxAbsCoeff S + 1)⁻¹, inv_pos.mpr (by linarith), rfl⟩
    ⟨unitSigmaSet_subset_sigmaSet _ (by simpa only [one_div, Complex.ofReal_inv] using
        inv_maxAbsCoeff_mem_unitSigmaSet hS hsym (by linarith)),
      (maxAbsCoeff S)⁻¹, inv_pos.mpr (by linarith), rfl⟩

/-- **Disconnectedness of the positive real trace of `unitSigmaSet`:** Under the hypotheses of
`exists_not_mem_sigmaSet_Ioo_inv`, `unitSigmaSet (Complex.ofReal '' S) ∩ ℝ₊` is not preconnected. -/
theorem not_isPreconnected_unitSigmaSet_inter_pos_real {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (hgap : 3 ≤ totalGap S) :
    ¬ IsPreconnected (unitSigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0)) := by
  obtain ⟨_, _, _, _, _, hM4⟩ := exists_pos_consec_sub_ge_three hS hsym hgap
  refine not_isPreconnected_of_subset_sigmaSet hS hsym hInt hgap
    (Set.inter_subset_left.trans (unitSigmaSet_subset_sigmaSet _))
    ⟨by simpa using inv_maxAbsCoeff_add_one_mem_unitSigmaSet hS hsym,
      (maxAbsCoeff S + 1)⁻¹, inv_pos.mpr (by linarith), rfl⟩
    ⟨by simpa only [one_div, Complex.ofReal_inv] using
        inv_maxAbsCoeff_mem_unitSigmaSet hS hsym (by linarith),
      (maxAbsCoeff S)⁻¹, inv_pos.mpr (by linarith), rfl⟩

/-- **Counterexample without normalization for the positive-real gap property:**
`S = {-8, -2, 2, 8}` is finite, nonempty, symmetric, has `totalGap S = 3` and `maxAbsCoeff S = 8`,
yet neither `(1 / 8 : ℂ)` nor `(1 / 9 : ℂ)` lies in `sigmaSet (Complex.ofReal '' S)` and
`unitSigmaSet (Complex.ofReal '' S) = ∅`. -/
theorem counterexample_prop52_unnormalized :
    let S : Set ℝ := {-8, -2, 2, 8}
    S.Finite ∧ S.Nonempty ∧ IsSymmetricCoeffSet S ∧ totalGap S = 3 ∧ maxAbsCoeff S = 8 ∧
      ((maxAbsCoeff S)⁻¹ : ℂ) ∉ sigmaSet (Complex.ofReal '' S) ∧
      ((maxAbsCoeff S + 1)⁻¹ : ℂ) ∉ sigmaSet (Complex.ofReal '' S) ∧
      unitSigmaSet (Complex.ofReal '' S) = ∅ := by
  let S : Set ℝ := {-8, -2, 2, 8}
  have hfin : S.Finite := (((Set.finite_singleton (8 : ℝ)).insert 2).insert (-2)).insert (-8)
  have hne : S.Nonempty := ⟨2, by simp [S]⟩
  have hsym : IsSymmetricCoeffSet S := by
    rw [isSymmetricCoeffSet_iff]; intro x
    have haux : ∀ y ∈ S, -y ∈ S := fun y hy ↦ by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨haux x, fun h ↦ by simpa using haux (-x) h⟩
  have hmin : minPosNorm S = 2 := by
    apply le_antisymm
    · simpa only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
        minPosNorm_le_norm (by simp [S] : (2 : ℝ) ∈ S) (by norm_num)
    · rw [minPosNorm_def]
      refine le_csInf ⟨‖(2 : ℝ)‖, 2, ⟨by simp [S], by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨s, ⟨hs, _⟩, rfl⟩
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  have hmax : maxAbsCoeff S = 8 :=
    maxAbsCoeff_eq_of_finite_mem hfin (by norm_num) (by simp [S]) fun s hs ↦ by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  have h28 : IsConsecutiveIn S 2 8 := by
    refine ⟨by simp [S], by simp [S], by norm_num, fun x hx ⟨h1, h2⟩ ↦ ?_⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> linarith
  have hgap : totalGap S = 3 := by
    apply le_antisymm
    · rw [totalGap_def]
      refine csSup_le ⟨3, 2, 8, h28, by rw [relativeGap_def, hmin]; norm_num⟩ ?_
      rintro g ⟨a, b, ⟨ha, hb, hab_lt, hno⟩, rfl⟩
      rw [relativeGap_def, hmin]
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [abs_of_neg (by linarith)]; by_contra hgt
        exact hno (-2) (by simp [S]) ⟨by norm_num, by linarith⟩
      · rw [abs_of_neg (by linarith)]; by_contra hgt
        exact hno 2 (by simp [S]) ⟨by norm_num, by linarith⟩
      · rw [abs_of_neg (by linarith)]; by_contra hgt
        exact hno 8 (by simp [S]) ⟨by norm_num, by linarith⟩
      · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> linarith
    · have hrel := relativeGap_le_totalGap_of_isConsecutiveIn hfin h28
      rw [relativeGap_def, hmin] at hrel; norm_num at hrel; exact hrel
  let S₀ : Set ℝ := {-4, -1, 1, 4}
  have hS₀_norm : IsNormalizedCoeffSet S₀ := by
    refine ⟨(((Set.finite_singleton (4 : ℝ)).insert 1).insert (-1)).insert (-4),
      ⟨1, by simp [S₀]⟩, by simp [S₀], fun s hs _ ↦ ?_⟩
    simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  have hS₀_max : maxAbsCoeff S₀ = 4 :=
    maxAbsCoeff_eq_of_finite_mem hS₀_norm.finite (by norm_num) (by simp [S₀]) fun s hs ↦ by
      simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  have hS_scale : S = (2 * ·) '' S₀ := by
    ext x; simp only [S, S₀, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, by rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num⟩
    rintro (rfl | rfl | rfl | rfl) <;>
      [exact ⟨-4, Or.inl rfl, by norm_num⟩; exact ⟨-1, Or.inr (Or.inl rfl), by norm_num⟩;
       exact ⟨1, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩;
       exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), by norm_num⟩]
  have hsub : sigmaSet (Complex.ofReal '' S) ⊆ {z : ℂ | (5 : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1} := by
    rw [hS_scale, sigmaSet_image_ofReal_image_mul_eq S₀ (by norm_num)]
    have h := sigmaSet_image_ofReal_subset_annulus_maxAbsCoeff hS₀_norm
    rw [hS₀_max] at h; simpa only [show (4 + 1 : ℝ) = 5 by norm_num] using h
  have hnot8 : ((maxAbsCoeff S)⁻¹ : ℂ) ∉ sigmaSet (Complex.ofReal '' S) := fun hmem ↦ by
    have h1 := (hsub hmem).1; rw [hmax, show ‖((8 : ℝ) : ℂ)⁻¹‖ = 8⁻¹ by norm_num] at h1
    norm_num at h1
  have hnot9 : ((maxAbsCoeff S + 1)⁻¹ : ℂ) ∉ sigmaSet (Complex.ofReal '' S) := fun hmem ↦ by
    have h1 := (hsub hmem).1; rw [hmax, show ‖(((8 : ℝ) : ℂ) + 1)⁻¹‖ = 9⁻¹ by norm_num] at h1
    norm_num at h1
  have hunit : unitSigmaSet (Complex.ofReal '' S) = ∅ := by
    ext z; simp only [mem_unitSigmaSet, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, p, hp, hp0, _, _⟩; obtain ⟨s, hs, hs1⟩ := hp0 ▸ hp 0
    have hs_eq : s = 1 := Complex.ofReal_injective (by simpa using hs1)
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, hs_eq] at hs; norm_num at hs
  exact ⟨hfin, hne, hsym, hgap, hmax, hnot8, hnot9, hunit⟩

/-- **Counterexample showing integrality cannot be omitted for positive-real disconnectedness:**
`S = {0, -1, 1} ∪ {k / 2 | 8 ≤ |k| ≤ 24}` is normalized, symmetric, has `totalGap S = 3` and
`maxAbsCoeff S = 12`, yet `Complex.ofReal '' Set.Ico (13⁻¹ : ℝ) 1` is contained in
`unitSigmaSet (Complex.ofReal '' S)`, so both positive real traces are connected. -/
theorem counterexample_prop52_nonint :
    let S : Set ℝ :=
      {0, -1, 1} ∪ ((fun k : ℤ ↦ (k : ℝ) / 2) '' {k : ℤ | 8 ≤ |k| ∧ |k| ≤ 24})
    IsNormalizedCoeffSet S ∧ IsSymmetricCoeffSet S ∧ totalGap S = 3 ∧ maxAbsCoeff S = 12 ∧
      Complex.ofReal '' Set.Ico (13⁻¹ : ℝ) 1 ⊆ unitSigmaSet (Complex.ofReal '' S) ∧
      unitSigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0) =
        Complex.ofReal '' Set.Ico (13⁻¹ : ℝ) 1 ∧
      sigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0) =
        Complex.ofReal '' Set.Ico (13⁻¹ : ℝ) 1 ∧
      IsConnected (unitSigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0)) ∧
      IsConnected (sigmaSet (Complex.ofReal '' S) ∩ (Complex.ofReal '' Set.Ioi 0)) := by
  let B : Set ℤ := {k : ℤ | 8 ≤ |k| ∧ |k| ≤ 24}
  let S : Set ℝ := {0, -1, 1} ∪ ((fun k : ℤ ↦ (k : ℝ) / 2) '' B)
  have hBfin : B.Finite := by
    refine (Finset.Icc (-24 : ℤ) 24).finite_toSet.subset fun k hk ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact abs_le.mp hk.2
  have hfin : S.Finite :=
    (((Set.finite_singleton (1 : ℝ)).insert (-1)).insert 0).union (hBfin.image _)
  have hnorm : IsNormalizedCoeffSet S := by
    refine ⟨hfin, ⟨1, Or.inl (by simp)⟩, Or.inl (by simp), fun s hs hs0 ↦ ?_⟩
    rcases hs with hs | ⟨k, hk, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact absurd rfl hs0
      · norm_num
      · norm_num
    · have hk8 : (8 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk.1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hsym : IsSymmetricCoeffSet S := by
    rw [isSymmetricCoeffSet_iff]
    intro x
    have haux : ∀ y ∈ S, -y ∈ S := by
      intro y hy
      rcases hy with hy | ⟨k, hk, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl <;> exact Or.inl (by simp)
      · refine Or.inr ⟨-k, ⟨by simpa using hk.1, by simpa using hk.2⟩, ?_⟩
        push_cast
        ring
    exact ⟨haux x, fun h ↦ by simpa using haux (-x) h⟩
  have hmax : maxAbsCoeff S = 12 :=
    maxAbsCoeff_eq_of_finite_mem hfin (by norm_num)
      (Or.inr ⟨24, ⟨by norm_num, by norm_num⟩, by norm_num⟩) fun s hs ↦ by
        rcases hs with hs | ⟨k, hk, rfl⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl | rfl <;> norm_num
        · have hk24 : |(k : ℝ)| ≤ 24 := by exact_mod_cast hk.2
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
  have hconsec_le : ∀ a b : ℝ, IsConsecutiveIn S a b → b - a ≤ 3 := by
    intro a b ⟨ha, hb, hab, hno⟩
    by_contra hgt
    have h3 : 3 < b - a := lt_of_not_ge hgt
    rcases ha with ha | ⟨k, hk, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · exact hno 1 (Or.inl (by simp)) ⟨by norm_num, by linarith⟩
      · exact hno 0 (Or.inl (by simp)) ⟨by norm_num, by linarith⟩
      · exact hno 4 (Or.inr ⟨8, ⟨by norm_num, by norm_num⟩, by norm_num⟩)
          ⟨by norm_num, by linarith⟩
    · have hk_bounds : (-24 ≤ k ∧ k ≤ -8) ∨ (8 ≤ k ∧ k ≤ 24) := by
        rcases abs_le.mp hk.2 with ⟨hlo, hhi⟩
        rcases le_abs.mp hk.1 with h1 | h2 <;> omega
      rcases hk_bounds with ⟨hk_lo, hk_hi⟩ | ⟨hk_lo, hk_hi⟩
      · by_cases hk8 : k = -8
        · subst hk8
          exact hno (-1) (Or.inl (by simp)) ⟨by norm_num, by linarith⟩
        · have hmem : ((k + 1 : ℤ) : ℝ) / 2 ∈ S := by
            refine Or.inr ⟨k + 1, ⟨?_, ?_⟩, rfl⟩
            · rw [abs_of_neg (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
          apply hno (((k + 1 : ℤ) : ℝ) / 2) hmem
          push_cast
          constructor <;> linarith
      · have hb_abs : |b| ≤ 12 := by
          simpa only [Real.norm_eq_abs, hmax] using norm_le_maxAbsCoeff_of_finite hfin hb
        have hb_le : b ≤ 12 := (abs_le.mp hb_abs).2
        have hk_lt18 : k < 18 := by
          have : (k : ℝ) < 18 := by linarith
          exact_mod_cast this
        have hmem : ((k + 1 : ℤ) : ℝ) / 2 ∈ S := by
          refine Or.inr ⟨k + 1, ⟨?_, ?_⟩, rfl⟩
          · rw [abs_of_nonneg (by omega)]; omega
          · rw [abs_of_nonneg (by omega)]; omega
        apply hno (((k + 1 : ℤ) : ℝ) / 2) hmem
        push_cast
        constructor <;> linarith
  have h14 : IsConsecutiveIn S 1 4 := by
    refine ⟨Or.inl (by simp), Or.inr ⟨8, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
      by norm_num, fun x hx ⟨h1x, hx4⟩ ↦ ?_⟩
    rcases hx with hx | ⟨k, hk, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> linarith
    · have hk8 : (8 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk.1
      rcases le_or_gt 0 k with hk0 | hk0
      · have h1 : (8 : ℝ) ≤ k := by rw [abs_of_nonneg (by exact_mod_cast hk0)] at hk8; exact hk8
        linarith
      · have h1 : (k : ℝ) ≤ -8 := by rw [abs_of_neg (by exact_mod_cast hk0)] at hk8; linarith
        linarith
  have hgap : totalGap S = 3 := by
    have h := totalGap_eq_of_isConsecutiveIn hnorm h14 fun a b hxy ↦ by
      linarith [hconsec_le a b hxy]
    norm_num at h
    exact h
  have hico_sub : Complex.ofReal '' Set.Ico (13⁻¹ : ℝ) 1 ⊆ unitSigmaSet (Complex.ofReal '' S) := by
    classical
    rintro z ⟨x, ⟨hx_lo, hx_hi⟩, rfl⟩
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_lo
    let r : ℝ := x⁻¹
    have hr1 : 1 < r := (one_lt_inv₀ hx_pos).mpr hx_hi
    have hr_le : r ≤ 13 := by
      have := (inv_le_comm₀ (by norm_num : (0 : ℝ) < 13) hx_pos).mp hx_lo
      linarith
    have hneg12 : (-12 : ℝ) ∈ S := Or.inr ⟨-24, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    have hpos12 : (12 : ℝ) ∈ S := Or.inr ⟨24, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    have hq_bdd_ex : ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 = 1 ∧
        ∃ C : ℝ, ∀ j, |oneStepSeq p r j| ≤ C := by
      by_cases hr9 : r ≤ 9
      · let step : ℕ → {pq : ℝ × ℝ // pq.1 ∈ S ∧ |pq.2| ≤ 3 / 2} :=
          Nat.rec ⟨(1, 1), hnorm.one_mem, by norm_num⟩ fun _ prev ↦
            have hrx : |r * prev.1.2| ≤ 27 / 2 := by
              rw [abs_mul, abs_of_pos (by linarith)]
              calc r * |prev.1.2| ≤ 9 * (3 / 2) :=
                    mul_le_mul hr9 prev.2.2 (abs_nonneg _) (by norm_num)
                _ = 27 / 2 := by norm_num
            let hex := exists_mem_Icc_of_consecutive_sub_le hfin hneg12 hpos12 hconsec_le
              (u := -r * prev.1.2 - 3 / 2) (v := -r * prev.1.2 + 3 / 2)
              (by linarith [(abs_le.mp hrx).2]) (by linarith [(abs_le.mp hrx).1]) (by norm_num)
            let s : ℝ := Classical.choose hex
            have hs := Classical.choose_spec hex
            ⟨(s, s + r * prev.1.2), hs.1, abs_le.mpr ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
        let p : ℕ → ℝ := fun j ↦ (step j).1.1
        have hq_eq : ∀ j, oneStepSeq p r j = (step j).1.2 := fun j ↦ by
          induction j with
          | zero => rfl
          | succ j ih =>
              change p (j + 1) + r * oneStepSeq p r j = (step (j + 1)).1.2
              rw [ih]
        exact ⟨p, fun j ↦ (step j).2.1, rfl, 3 / 2, fun j ↦ (hq_eq j) ▸ (step j).2.2⟩
      · have hr_ge9 : 9 ≤ r := (lt_of_not_ge hr9).le
        let step : ℕ → {pq : ℝ × ℝ // pq.1 ∈ S ∧ 1 / 2 ≤ pq.2 ∧ pq.2 ≤ 1} :=
          Nat.rec ⟨(1, 1), hnorm.one_mem, by norm_num, le_rfl⟩ fun _ prev ↦
            let y : ℝ := r * prev.1.2
            have hy_lo : 9 / 2 ≤ y := by nlinarith [prev.2.2.1]
            have hy_hi : y ≤ 13 := by nlinarith [prev.2.2.2]
            let k : ℤ := min 24 (Int.floor (2 * y - 1))
            have hk_ge : 8 ≤ k :=
              le_min (by norm_num) (Int.le_floor.mpr (by push_cast; linarith))
            have hk_le : k ≤ 24 := min_le_left _ _
            have hs_mem : -((k : ℝ) / 2) ∈ S :=
              Or.inr ⟨-k, ⟨by rw [abs_neg, abs_of_nonneg (by omega)]; omega,
                by rw [abs_neg, abs_of_nonneg (by omega)]; omega⟩, by push_cast; ring⟩
            have hq_bounds : 1 / 2 ≤ -((k : ℝ) / 2) + y ∧ -((k : ℝ) / 2) + y ≤ 1 := by
              by_cases hfl24 : Int.floor (2 * y - 1) ≤ 24
              · have hk_eq : k = Int.floor (2 * y - 1) := min_eq_right hfl24
                have hfl1 : (k : ℝ) ≤ 2 * y - 1 := hk_eq ▸ Int.floor_le (2 * y - 1)
                have hfl2 : 2 * y - 1 < (k : ℝ) + 1 := hk_eq ▸ Int.lt_floor_add_one (2 * y - 1)
                constructor <;> linarith
              · have hfl25 : (25 : ℤ) ≤ Int.floor (2 * y - 1) := by omega
                have hy13 : y = 13 := by
                  have hfl_le : ((25 : ℤ) : ℝ) ≤ 2 * y - 1 :=
                    le_trans (by exact_mod_cast hfl25) (Int.floor_le (2 * y - 1))
                  push_cast at hfl_le
                  linarith
                have hk_eq : k = 24 := min_eq_left (by omega)
                rw [hk_eq, hy13]
                norm_num
            ⟨(-((k : ℝ) / 2), -((k : ℝ) / 2) + y), hs_mem, hq_bounds.1, hq_bounds.2⟩
        let p : ℕ → ℝ := fun j ↦ (step j).1.1
        have hq_eq : ∀ j, oneStepSeq p r j = (step j).1.2 := fun j ↦ by
          induction j with
          | zero => rfl
          | succ j ih =>
              change p (j + 1) + r * oneStepSeq p r j = (step (j + 1)).1.2
              rw [ih]
        refine ⟨p, fun j ↦ (step j).2.1, rfl, 1, fun j ↦ ?_⟩
        rw [hq_eq j, abs_le]
        exact ⟨by linarith [(step j).2.2.1], (step j).2.2.2⟩
    obtain ⟨p, hp_mem, hp0, C, hq_le⟩ := hq_bdd_ex
    exact mem_unitSigmaSet_of_oneStepRec hfin.isBounded hr1 rfl hp_mem hp0 hq_le
  have h13 : (maxAbsCoeff S + 1)⁻¹ = (13⁻¹ : ℝ) := by rw [hmax]; norm_num
  have hpos_all := pos_real_eq_Ico_and_isConnected hnorm (by rw [h13]; exact hico_sub)
  rw [h13] at hpos_all
  exact ⟨hnorm, hsym, hgap, hmax, hico_sub, hpos_all⟩

end Proposition52

section Corollary53

/-- **Disconnectedness of `sigmaSet` for `3 ≤ totalGap S`:** If `S : Set ℝ` is normalized,
symmetric, integer-valued, and satisfies `3 ≤ totalGap S`, then `sigmaSet (Complex.ofReal '' S)` is
not preconnected. -/
theorem not_isPreconnected_sigmaSet_of_three_le_totalGap {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (hgap : 3 ≤ totalGap S) :
    ¬ IsPreconnected (sigmaSet (Complex.ofReal '' S)) := by
  obtain ⟨_, _, _, _, _, hM4⟩ := exists_pos_consec_sub_ge_three hS hsym hgap
  exact not_isPreconnected_of_subset_sigmaSet hS hsym hInt hgap Subset.rfl
    (unitSigmaSet_subset_sigmaSet _
      (by simpa using inv_maxAbsCoeff_add_one_mem_unitSigmaSet hS hsym))
    (unitSigmaSet_subset_sigmaSet _
      (by simpa only [one_div, Complex.ofReal_inv] using
        inv_maxAbsCoeff_mem_unitSigmaSet hS hsym (by linarith)))

/-- **Disconnectedness of `unitSigmaSet` for `3 ≤ totalGap S`:** If `S : Set ℝ` is normalized,
symmetric, integer-valued, and satisfies `3 ≤ totalGap S`, then
`unitSigmaSet (Complex.ofReal '' S)` is not preconnected. -/
theorem not_isPreconnected_unitSigmaSet_of_three_le_totalGap {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (hgap : 3 ≤ totalGap S) :
    ¬ IsPreconnected (unitSigmaSet (Complex.ofReal '' S)) := by
  obtain ⟨_, _, _, _, _, hM4⟩ := exists_pos_consec_sub_ge_three hS hsym hgap
  exact not_isPreconnected_of_subset_sigmaSet hS hsym hInt hgap (unitSigmaSet_subset_sigmaSet _)
    (by simpa using inv_maxAbsCoeff_add_one_mem_unitSigmaSet hS hsym)
    (by simpa only [one_div, Complex.ofReal_inv] using
      inv_maxAbsCoeff_mem_unitSigmaSet hS hsym (by linarith))

/-- **Counterexample showing symmetry cannot be omitted for disconnectedness when `totalGap = 3`:**
1. `S₁ = {-2, 1}` is normalized, integer-valued, and has `totalGap S₁ = 3`, yet
   `maxAbsCoeff S₁ = 2 < 4` and `(Real.sqrt 2 + 1)⁻¹ < 1 / 2`.
2. `S₂ = {-4, -3, -2, -1, 0, 1, 4}` is normalized, integer-valued, contains `0`, and has
   `totalGap S₂ = 3` and `maxAbsCoeff S₂ = 4`, yet the entire positive real interval
   `[(5 : ℝ)⁻¹, 1)` lies in `unitSigmaSet (Complex.ofReal '' S₂)`, so both positive real traces
   are connected. -/
theorem counterexample_cor53_asymmetric :
    let S₁ : Set ℝ := {-2, 1}
    let S₂ : Set ℝ := {-4, -3, -2, -1, 0, 1, 4}
    (IsNormalizedCoeffSet S₁ ∧ IsIntCoeffSet S₁ ∧ totalGap S₁ = 3 ∧
      maxAbsCoeff S₁ = 2 ∧ maxAbsCoeff S₁ < 4 ∧
      (Real.sqrt (maxAbsCoeff S₁) + 1)⁻¹ < (maxAbsCoeff S₁)⁻¹) ∧
    (IsNormalizedCoeffSet S₂ ∧ IsIntCoeffSet S₂ ∧ (0 : ℝ) ∈ S₂ ∧ totalGap S₂ = 3 ∧
      maxAbsCoeff S₂ = 4 ∧
      Complex.ofReal '' Set.Ico (maxAbsCoeff S₂ + 1)⁻¹ 1 ⊆ unitSigmaSet (Complex.ofReal '' S₂) ∧
      IsConnected (unitSigmaSet (Complex.ofReal '' S₂) ∩ (Complex.ofReal '' Set.Ioi 0)) ∧
      IsConnected (sigmaSet (Complex.ofReal '' S₂) ∩ (Complex.ofReal '' Set.Ioi 0))) := by
  let S₁ : Set ℝ := {-2, 1}
  have h1_fin : S₁.Finite := (Set.finite_singleton (1 : ℝ)).insert (-2)
  have h1_norm : IsNormalizedCoeffSet S₁ := by
    refine ⟨h1_fin, ⟨1, by simp [S₁]⟩, by simp [S₁], fun s hs _ ↦ ?_⟩
    simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> norm_num
  have h1_int : IsIntCoeffSet S₁ := by
    rintro s hs
    simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> [exact ⟨-2, by norm_num⟩; exact ⟨1, by norm_num⟩]
  have h1_consec : IsConsecutiveIn S₁ (-2) 1 := by
    refine ⟨by simp [S₁], by simp [S₁], by norm_num, fun x hx ⟨h1, h2⟩ ↦ ?_⟩
    simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> linarith
  have h1_gap : totalGap S₁ = 3 := by
    have h := totalGap_eq_of_isConsecutiveIn h1_norm h1_consec fun a b ⟨ha, hb, hab, _⟩ ↦ by
      simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith
    norm_num at h
    exact h
  have h1_max : maxAbsCoeff S₁ = 2 := by
    apply le_antisymm
    · refine (maxAbsCoeff_le_iff h1_fin.isBounded (by norm_num)).mpr fun s hs ↦ ?_
      simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> norm_num
    · have h := norm_le_maxAbsCoeff_of_finite h1_fin (by simp [S₁] : (-2 : ℝ) ∈ S₁)
      norm_num at h; exact h
  have h1_ineq : (Real.sqrt (maxAbsCoeff S₁) + 1)⁻¹ < (maxAbsCoeff S₁)⁻¹ := by
    rw [h1_max]
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr (by linarith)
  let S₂ : Set ℝ := {-4, -3, -2, -1, 0, 1, 4}
  have h2_fin : S₂.Finite :=
    ((((((Set.finite_singleton (4 : ℝ)).insert 1).insert 0).insert (-1)).insert (-2)).insert
      (-3)).insert (-4)
  have h2_norm : IsNormalizedCoeffSet S₂ := by
    refine ⟨h2_fin, ⟨1, by simp [S₂]⟩, by simp [S₂], fun s hs hs0 ↦ ?_⟩
    simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      [norm_num; norm_num; norm_num; norm_num; exact absurd rfl hs0; norm_num; norm_num]
  have h2_int : IsIntCoeffSet S₂ := by
    rintro s hs
    simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨-4, by norm_num⟩; exact ⟨-3, by norm_num⟩; exact ⟨-2, by norm_num⟩;
       exact ⟨-1, by norm_num⟩; exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩;
       exact ⟨4, by norm_num⟩]
  have h2_14 : IsConsecutiveIn S₂ 1 4 := by
    refine ⟨by simp [S₂], by simp [S₂], by norm_num, fun x hx ⟨h1x, hx4⟩ ↦ ?_⟩
    simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have h2_gap : totalGap S₂ = 3 := by
    have h := totalGap_eq_of_isConsecutiveIn h2_norm h2_14 fun a b ⟨ha, hb, hab, hno⟩ ↦ by
      simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · by_contra hgt; exact hno (-3) (by simp [S₂]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno (-2) (by simp [S₂]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno (-1) (by simp [S₂]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno 0 (by simp [S₂]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno 1 (by simp [S₂]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno 4 (by simp [S₂]) ⟨by norm_num, by linarith⟩
      · simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
    norm_num at h
    exact h
  have h2_max : maxAbsCoeff S₂ = 4 :=
    maxAbsCoeff_eq_of_finite_mem h2_fin (by norm_num) (by simp [S₂]) fun s hs ↦ by
      simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h2_ico : Complex.ofReal '' Set.Ico (maxAbsCoeff S₂ + 1)⁻¹ 1 ⊆
      unitSigmaSet (Complex.ofReal '' S₂) := by
    classical
    rintro z ⟨x, ⟨hx_lo, hx_hi⟩, rfl⟩
    rw [h2_max] at hx_lo
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_lo
    let r : ℝ := x⁻¹
    have hr1 : 1 < r := (one_lt_inv₀ hx_pos).mpr hx_hi
    have hr_le : r ≤ 5 := by
      have := (inv_le_comm₀ (by norm_num : (0 : ℝ) < 5) hx_pos).mp (by linarith [hx_lo])
      linarith
    let step : ℕ → {pq : ℝ × ℝ // pq.1 ∈ S₂ ∧ 0 ≤ pq.2 ∧ pq.2 ≤ 1} :=
      Nat.rec ⟨(1, 1), by simp [S₂], zero_le_one, le_rfl⟩ fun _ prev ↦
        let y : ℝ := r * prev.1.2
        have hy0 : 0 ≤ y := mul_nonneg (by linarith) prev.2.2.1
        have hy5 : y ≤ 5 := by nlinarith [prev.2.2.2]
        let k : ℤ := min 4 (Int.floor y)
        have hk0 : 0 ≤ k := le_min (by norm_num) (Int.floor_nonneg.mpr hy0)
        have hk4 : k ≤ 4 := min_le_left _ _
        have hs_mem : -(k : ℝ) ∈ S₂ := by
          have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
          rcases hcases with h | h | h | h | h <;> simp [S₂, h]
        have hq_bounds : 0 ≤ -(k : ℝ) + y ∧ -(k : ℝ) + y ≤ 1 := by
          by_cases hfl4 : Int.floor y ≤ 4
          · have hk_eq : k = Int.floor y := min_eq_right hfl4
            have h1 : (k : ℝ) ≤ y := hk_eq ▸ Int.floor_le y
            have h2 : y < (k : ℝ) + 1 := hk_eq ▸ Int.lt_floor_add_one y
            constructor <;> linarith
          · have hfl5 : (5 : ℤ) ≤ Int.floor y := by omega
            have hy5_eq : y = 5 := by
              have h1 : ((5 : ℤ) : ℝ) ≤ y := le_trans (by exact_mod_cast hfl5) (Int.floor_le y)
              push_cast at h1
              linarith
            have hk_eq : k = 4 := min_eq_left (by omega)
            rw [hk_eq, hy5_eq]
            norm_num
        ⟨(-(k : ℝ), -(k : ℝ) + y), hs_mem, hq_bounds.1, hq_bounds.2⟩
    let p : ℕ → ℝ := fun j ↦ (step j).1.1
    have hq_eq : ∀ j, oneStepSeq p r j = (step j).1.2 := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
          change p (j + 1) + r * oneStepSeq p r j = (step (j + 1)).1.2
          rw [ih]
    exact mem_unitSigmaSet_of_oneStepRec h2_fin.isBounded hr1 rfl
      (fun j ↦ (step j).2.1) rfl fun j ↦ by
        rw [hq_eq j, abs_le]
        exact ⟨by linarith [(step j).2.2.1], (step j).2.2.2⟩
  have h2_pos := pos_real_eq_Ico_and_isConnected h2_norm h2_ico
  exact ⟨⟨h1_norm, h1_int, h1_gap, h1_max, by linarith [h1_max], h1_ineq⟩,
    ⟨h2_norm, h2_int, by simp, h2_gap, h2_max, h2_ico, h2_pos.2.2.1, h2_pos.2.2.2⟩⟩

end Corollary53

section Proposition54AndTheorem55

/-- **Nakajima graph connectedness for `totalGap S ≤ 2`:** If `S : Set ℝ` is normalized,
symmetric, integer-valued, contains `0`, and satisfies `totalGap S ≤ 2`, then
`nakajimaGraph (Complex.ofReal '' S)` is connected. -/
theorem connected_nakajimaGraph_of_totalGap_le_two {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (h0 : (0 : ℝ) ∈ S) (hgap : totalGap S ≤ 2) :
    (nakajimaGraph (Complex.ofReal '' S)).Connected := by
  classical
  let S_c : Set ℂ := Complex.ofReal '' S
  let v0 : S_c := ⟨(0 : ℂ), ⟨0, h0, by simp⟩⟩
  have hadj_diff : ∀ a b : S_c, (a : ℂ) ≠ (b : ℂ) →
      ((a : ℂ) - (b : ℂ) = 1 ∨ (a : ℂ) - (b : ℂ) = -1 ∨
        (a : ℂ) - (b : ℂ) = 2 ∨ (a : ℂ) - (b : ℂ) = -2) →
      (nakajimaGraph S_c).Adj a b := by
    intro a b hne hdiff
    refine nakajimaGraph_adj.mpr ⟨hne, ?_⟩
    rintro s ⟨t, ht, rfl⟩
    rcases hdiff with h | h | h | h
    · rw [h, one_mul]; exact ⟨(t : ℂ), ⟨t, ht, rfl⟩, (0 : ℂ), ⟨0, h0, by simp⟩, by ring⟩
    · rw [h, neg_one_mul]; exact ⟨(0 : ℂ), ⟨0, h0, by simp⟩, (t : ℂ), ⟨t, ht, rfl⟩, by ring⟩
    · rw [h]
      exact ⟨(t : ℂ), ⟨t, ht, rfl⟩, ((-t : ℝ) : ℂ),
        ⟨-t, neg_mem_of_isSymmetricCoeffSet hsym ht, rfl⟩, by push_cast; ring⟩
    · rw [h]
      exact ⟨((-t : ℝ) : ℂ), ⟨-t, neg_mem_of_isSymmetricCoeffSet hsym ht, rfl⟩,
        (t : ℂ), ⟨t, ht, rfl⟩, by push_cast; ring⟩
  have hadj_int : ∀ (m k : ℤ) (hm : ((m : ℝ) : ℂ) ∈ S_c) (hk : ((k : ℝ) : ℂ) ∈ S_c),
      (m - k = 1 ∨ m - k = -1 ∨ m - k = 2 ∨ m - k = -2) →
      (nakajimaGraph S_c).Adj ⟨((m : ℝ) : ℂ), hm⟩ ⟨((k : ℝ) : ℂ), hk⟩ := by
    intro m k hm hk hcases
    refine hadj_diff _ _ (fun h ↦ ?_) ?_
    · have hm_eq_k : m = k := by exact_mod_cast Complex.ofReal_injective h
      omega
    · have hcast : ∀ d : ℤ, m - k = d → ((m : ℝ) : ℂ) - ((k : ℝ) : ℂ) = (d : ℂ) := fun d hd ↦ by
        have hreal : (m : ℝ) - (k : ℝ) = (d : ℝ) := by
          have : ((m - k : ℤ) : ℝ) = (d : ℝ) := by exact_mod_cast hd
          push_cast at this; linarith
        rw [← Complex.ofReal_sub, hreal, Complex.ofReal_intCast]
      rcases hcases with h | h | h | h
      · exact Or.inl (by simpa using hcast 1 h)
      · exact Or.inr (Or.inl (by simpa using hcast (-1) h))
      · exact Or.inr (Or.inr (Or.inl (by simpa using hcast 2 h)))
      · exact Or.inr (Or.inr (Or.inr (by simpa using hcast (-2) h)))
  have hreach_int : ∀ n : ℕ, ∀ k : ℤ, k.natAbs = n →
      ∀ hk : ((k : ℝ) : ℂ) ∈ S_c, (nakajimaGraph S_c).Reachable v0 ⟨((k : ℝ) : ℂ), hk⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro k hkn hk
        have hk_in_S : (k : ℝ) ∈ S := by
          obtain ⟨t, ht, htc⟩ := hk; rwa [Complex.ofReal_injective htc] at ht
        rcases eq_or_ne k 0 with rfl | hk0
        · convert SimpleGraph.Reachable.refl v0 using 2; ext; simp [v0]
        · rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
          · let U : Set ℝ := {x ∈ S | (k : ℝ) < x}
            have hUfin : U.Finite := hS.finite.subset fun _ hx ↦ hx.1
            have hUne : U.Nonempty := ⟨0, h0, by exact_mod_cast hk_neg⟩
            let u : ℝ := hUfin.toFinset.min' (hUfin.toFinset_nonempty.mpr hUne)
            have huU : u ∈ U := hUfin.mem_toFinset.mp (Finset.min'_mem _ _)
            have hu_le0 : u ≤ 0 := Finset.min'_le _ _ (hUfin.mem_toFinset.mpr
              ⟨h0, by exact_mod_cast hk_neg⟩)
            have hconsec : IsConsecutiveIn S (k : ℝ) u :=
              ⟨hk_in_S, huU.1, huU.2, fun x hx ⟨hkx, hxu⟩ ↦
                not_lt_of_ge (Finset.min'_le _ _ (hUfin.mem_toFinset.mpr ⟨hx, hkx⟩)) hxu⟩
            have hdiff_le : u - (k : ℝ) ≤ 2 :=
              (sub_le_totalGap_of_isConsecutiveIn hS hconsec).trans hgap
            obtain ⟨m, hm_eq⟩ := hInt u huU.1
            have hkm : k < m := by exact_mod_cast (hm_eq ▸ huU.2)
            have hm0 : m ≤ 0 := by exact_mod_cast (hm_eq ▸ hu_le0)
            have hm_abs : m.natAbs < n := by omega
            have hm_mem : ((m : ℝ) : ℂ) ∈ S_c := ⟨m, hm_eq ▸ huU.1, rfl⟩
            have hmk_le2 : m - k ≤ 2 := by
              have h2 : ((m - k : ℤ) : ℝ) ≤ 2 := by push_cast; linarith [hm_eq]
              exact_mod_cast h2
            exact (ih m.natAbs hm_abs m rfl hm_mem).trans
              (hadj_int m k hm_mem hk (by omega)).reachable
          · let U : Set ℝ := {x ∈ S | x < (k : ℝ)}
            have hUfin : U.Finite := hS.finite.subset fun _ hx ↦ hx.1
            have hUne : U.Nonempty := ⟨0, h0, by exact_mod_cast hk_pos⟩
            let u : ℝ := hUfin.toFinset.max' (hUfin.toFinset_nonempty.mpr hUne)
            have huU : u ∈ U := hUfin.mem_toFinset.mp (Finset.max'_mem _ _)
            have hu_ge0 : 0 ≤ u := Finset.le_max' _ _ (hUfin.mem_toFinset.mpr
              ⟨h0, by exact_mod_cast hk_pos⟩)
            have hconsec : IsConsecutiveIn S u (k : ℝ) :=
              ⟨huU.1, hk_in_S, huU.2, fun x hx ⟨hux, hxk⟩ ↦
                not_lt_of_ge (Finset.le_max' _ _ (hUfin.mem_toFinset.mpr ⟨hx, hxk⟩)) hux⟩
            have hdiff_le : (k : ℝ) - u ≤ 2 :=
              (sub_le_totalGap_of_isConsecutiveIn hS hconsec).trans hgap
            obtain ⟨m, hm_eq⟩ := hInt u huU.1
            have hmk : m < k := by exact_mod_cast (hm_eq ▸ huU.2)
            have hm0 : 0 ≤ m := by exact_mod_cast (hm_eq ▸ hu_ge0)
            have hm_abs : m.natAbs < n := by omega
            have hm_mem : ((m : ℝ) : ℂ) ∈ S_c := ⟨m, hm_eq ▸ huU.1, rfl⟩
            have hkm_le2 : k - m ≤ 2 := by
              have h2 : ((k - m : ℤ) : ℝ) ≤ 2 := by push_cast; linarith [hm_eq]
              exact_mod_cast h2
            exact (ih m.natAbs hm_abs m rfl hm_mem).trans
              (hadj_int m k hm_mem hk (by omega)).reachable
  have : Nonempty S_c := ⟨v0⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach_v0 : ∀ w : S_c, (nakajimaGraph S_c).Reachable v0 w := by
    rintro ⟨z, s, hs, rfl⟩
    obtain ⟨k, rfl⟩ := hInt s hs
    exact hreach_int k.natAbs k rfl ⟨(k : ℝ), hs, rfl⟩
  exact (hreach_v0 u).symm.trans (hreach_v0 v)

private lemma ternaryAlphabet_subset_image_ofReal {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (hsym : IsSymmetricCoeffSet S) (h0 : (0 : ℝ) ∈ S) :
    ternaryAlphabet ⊆ Complex.ofReal '' S := by
  intro c hc; rw [mem_ternaryAlphabet] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨-1, hS.neg_one_mem hsym, by simp⟩
  · exact ⟨0, h0, by simp⟩
  · exact ⟨1, hS.one_mem, by simp⟩

/-- **Connectedness of `unitSigmaSet` for `totalGap S ∈ {1, 2}`:** If `S : Set ℝ` is normalized,
symmetric, integer-valued, contains `0`, and satisfies `totalGap S = 1 ∨ totalGap S = 2`,
then `unitSigmaSet (Complex.ofReal '' S)` is connected. -/
theorem isConnected_unitSigmaSet_of_totalGap_le_two {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (h0 : (0 : ℝ) ∈ S) (hgap : totalGap S = 1 ∨ totalGap S = 2) :
    IsConnected (unitSigmaSet (Complex.ofReal '' S)) := by
  have hgap_le : totalGap S ≤ 2 := by rcases hgap with h | h <;> linarith
  have hG := connected_nakajimaGraph_of_totalGap_le_two hS hsym hInt h0 hgap_le
  have hfin_c : (Complex.ofReal '' S).Finite := hS.finite.image Complex.ofReal
  have hone_c : (1 : ℂ) ∈ Complex.ofReal '' S := ⟨1, hS.one_mem, by simp⟩
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hL0 : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  have hL1 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
  have hann : {z : ℂ | (Real.sqrt 2)⁻¹ < ‖z‖ ∧ ‖z‖ < 1} ⊆
      unitSigmaSet (Complex.ofReal '' S) := fun z ⟨hzlo, hzhi⟩ ↦
    unitSigmaSet_mono (ternaryAlphabet_subset_image_ofReal hS hsym h0)
      (bousch_ternary_annulus_subset_unitSigmaSet ⟨hzlo.le, hzhi⟩)
  exact isConnected_unitSigmaSet_of_annulus_subset hfin_c hone_c hG hL0 hL1 hann

/-- **Local connectedness of `unitSigmaSet` for `totalGap S ∈ {1, 2}`:** If `S : Set ℝ` is
normalized, symmetric, integer-valued, contains `0`, and satisfies
`totalGap S = 1 ∨ totalGap S = 2`, then `unitSigmaSet (Complex.ofReal '' S)` is locally
connected. -/
theorem locallyConnectedSpace_unitSigmaSet_of_totalGap_le_two {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (h0 : (0 : ℝ) ∈ S) (hgap : totalGap S = 1 ∨ totalGap S = 2) :
    LocallyConnectedSpace (unitSigmaSet (Complex.ofReal '' S)) := by
  have hgap_le : totalGap S ≤ 2 := by rcases hgap with h | h <;> linarith
  exact locallyConnectedSpace_unitSigmaSet (hS.finite.image Complex.ofReal)
    ⟨1, hS.one_mem, by simp⟩
    (connected_nakajimaGraph_of_totalGap_le_two hS hsym hInt h0 hgap_le)

/-- **Counterexample showing symmetry cannot be omitted for `unitSigmaSet` connectedness:**
`S = {-10, -8, -6, -4, -2, -1, 0, 1}` is normalized, integer-valued, contains `0`, and has
`totalGap S = 2`, yet `(1 / 10 : ℂ)` and `(1 / 2 : ℂ)` lie in `unitSigmaSet (Complex.ofReal '' S)`
while no `z` with `‖z‖ = 2 / 19` lies in `unitSigmaSet (Complex.ofReal '' S)`, so
`unitSigmaSet (Complex.ofReal '' S)` is not preconnected. -/
theorem counterexample_prop54_asymmetric :
    let S : Set ℝ := {-10, -8, -6, -4, -2, -1, 0, 1}
    IsNormalizedCoeffSet S ∧ IsIntCoeffSet S ∧ (0 : ℝ) ∈ S ∧ totalGap S = 2 ∧
      (1 / 10 : ℂ) ∈ unitSigmaSet (Complex.ofReal '' S) ∧
      (1 / 2 : ℂ) ∈ unitSigmaSet (Complex.ofReal '' S) ∧
      (∀ z : ℂ, ‖z‖ = 2 / 19 → z ∉ unitSigmaSet (Complex.ofReal '' S)) ∧
      ¬ IsPreconnected (unitSigmaSet (Complex.ofReal '' S)) := by
  let S : Set ℝ := {-10, -8, -6, -4, -2, -1, 0, 1}
  have hfin : S.Finite :=
    (((((((Set.finite_singleton (1 : ℝ)).insert 0).insert (-1)).insert (-2)).insert (-4)).insert
      (-6)).insert (-8)).insert (-10)
  have hnorm : IsNormalizedCoeffSet S := by
    refine ⟨hfin, ⟨1, by simp [S]⟩, by simp [S], fun s hs hs0 ↦ ?_⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      [norm_num; norm_num; norm_num; norm_num; norm_num; norm_num; exact absurd rfl hs0; norm_num]
  have hInt : IsIntCoeffSet S := by
    rintro s hs
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨-10, by norm_num⟩; exact ⟨-8, by norm_num⟩; exact ⟨-6, by norm_num⟩;
       exact ⟨-4, by norm_num⟩; exact ⟨-2, by norm_num⟩; exact ⟨-1, by norm_num⟩;
       exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩]
  have h_42 : IsConsecutiveIn S (-4) (-2) := by
    refine ⟨by simp [S], by simp [S], by norm_num, fun x hx ⟨h1, h2⟩ ↦ ?_⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hgap : totalGap S = 2 := by
    have h := totalGap_eq_of_isConsecutiveIn hnorm h_42 fun a b ⟨ha, hb, hab, hno⟩ ↦ by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · by_contra hgt; exact hno (-8) (by simp [S]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno (-6) (by simp [S]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno (-4) (by simp [S]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno (-2) (by simp [S]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno (-1) (by simp [S]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno 0 (by simp [S]) ⟨by norm_num, by linarith⟩
      · by_contra hgt; exact hno 1 (by simp [S]) ⟨by norm_num, by linarith⟩
      · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
    norm_num at h; exact h
  have h10 : (1 / 10 : ℂ) ∈ unitSigmaSet (Complex.ofReal '' S) := by
    let p : ℕ → ℝ | 0 => 1 | _ => -10
    refine mem_unitSigmaSet_image_ofReal_of_poly (n := 1) (p := p) (by norm_num)
      (fun j hj ↦ by rcases j with _ | _ <;> simp [p, S]) rfl ?_
    simp [Finset.sum_range_succ, p]
  have h2 : (1 / 2 : ℂ) ∈ unitSigmaSet (Complex.ofReal '' S) := by
    let p : ℕ → ℝ | 0 => 1 | _ => -2
    refine mem_unitSigmaSet_image_ofReal_of_poly (n := 1) (p := p) (by norm_num)
      (fun j hj ↦ by rcases j with _ | _ <;> simp [p, S]) rfl ?_
    simp [Finset.sum_range_succ, p]
  have hno_sph : ∀ z : ℂ, ‖z‖ = 2 / 19 → z ∉ unitSigmaSet (Complex.ofReal '' S) := by
    intro z hznorm hzmem
    rw [mem_unitSigmaSet_image_ofReal_iff hfin.isBounded] at hzmem
    obtain ⟨hzlt, p, hp, hp0, hroot⟩ := hzmem
    have hsum : Summable (fun j ↦ (p j : ℂ) * z ^ j) :=
      summable_ofReal_powerSeries_of_isBounded hfin.isBounded hp hzlt
    have hp_abs : ∀ j, |p j| ≤ 10 := fun j ↦ by
      have hj := hp j
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      rcases hj with h | h | h | h | h | h | h | h <;> norm_num [h]
    have hp_le1 : ∀ j, p j ≤ 1 := fun j ↦ by
      have hj := hp j
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      rcases hj with h | h | h | h | h | h | h | h <;> norm_num [h]
    have htail2 : ‖∑' k : ℕ, (p (k + 2) : ℂ) * z ^ (k + 2)‖ ≤ 40 / 323 := by
      have h := tail_norm_le_geom hp_abs (by norm_num) (by norm_num) hznorm 2
      norm_num at h
      exact h
    have hp1_cases : -8 ≤ p 1 ∨ p 1 = -10 := by
      have hp1 := hp 1
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hp1
      rcases hp1 with h | h | h | h | h | h | h | h <;>
        [exact Or.inr h; exact Or.inl (by norm_num [h]); exact Or.inl (by norm_num [h]);
         exact Or.inl (by norm_num [h]); exact Or.inl (by norm_num [h]);
         exact Or.inl (by norm_num [h]); exact Or.inl (by norm_num [h]);
         exact Or.inl (by norm_num [h])]
    have hsplit2 := hsum.sum_add_tsum_nat_add 2
    rw [hroot, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, hp0,
      Complex.ofReal_one] at hsplit2
    rcases hp1_cases with hp1_ge | hp1_eq
    · have hp1_abs : |p 1| ≤ 8 := abs_le.mpr ⟨hp1_ge, by linarith [hp_le1 1]⟩
      have h1_eq : (1 : ℂ) = -((p 1 : ℂ) * z + ∑' k : ℕ, (p (k + 2) : ℂ) * z ^ (k + 2)) :=
        eq_neg_of_add_eq_zero_left (by linear_combination hsplit2)
      have hnorm1 : (1 : ℝ) ≤ ‖(p 1 : ℂ) * z + ∑' k : ℕ, (p (k + 2) : ℂ) * z ^ (k + 2)‖ := by
        have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
        rw [h1_eq, norm_neg] at h1
        exact h1.ge
      have htri : ‖(p 1 : ℂ) * z + ∑' k : ℕ, (p (k + 2) : ℂ) * z ^ (k + 2)‖ ≤
          8 * (2 / 19) + 40 / 323 := by
        calc ‖(p 1 : ℂ) * z + ∑' k : ℕ, (p (k + 2) : ℂ) * z ^ (k + 2)‖
            ≤ ‖(p 1 : ℂ) * z‖ + ‖∑' k : ℕ, (p (k + 2) : ℂ) * z ^ (k + 2)‖ := norm_add_le _ _
          _ ≤ |p 1| * (2 / 19) + 40 / 323 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hznorm]
              exact add_le_add le_rfl htail2
          _ ≤ 8 * (2 / 19) + 40 / 323 := by gcongr
      linarith
    · rw [hp1_eq] at hsplit2
      push_cast at hsplit2
      by_cases hre : z.re ≤ 103 / 1000
      · have hlin_eq : 1 - 10 * z = -∑' k : ℕ, (p (k + 2) : ℂ) * z ^ (k + 2) :=
          eq_neg_of_add_eq_zero_left (by linear_combination hsplit2)
        have hnorm_lin : ‖1 - 10 * z‖ ≤ 40 / 323 := by
          rw [hlin_eq, norm_neg]
          exact htail2
        have hsq_le : ‖1 - 10 * z‖ ^ 2 ≤ (40 / 323 : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (1 - 10 * z)]) hnorm_lin
        have hsq_eq : ‖1 - 10 * z‖ ^ 2 = 1 - 20 * z.re + 100 * ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
            Complex.im_ofNat, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
            add_zero, zero_sub]
          ring
        rw [hsq_eq, hznorm] at hsq_le
        linarith
      · have hre_gt : 103 / 1000 < z.re := lt_of_not_ge hre
        have hsplit3 := hsum.sum_add_tsum_nat_add 3
        rw [hroot, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
          pow_zero, mul_one, pow_one, hp0, hp1_eq, Complex.ofReal_one] at hsplit3
        push_cast at hsplit3
        have htail3 : ‖∑' k : ℕ, (p (k + 3) : ℂ) * z ^ (k + 3)‖ ≤ 80 / 6137 := by
          have h := tail_norm_le_geom hp_abs (by norm_num) (by norm_num) hznorm 3
          norm_num at h
          exact h
        have hre_eq := congrArg Complex.re hsplit3
        simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] at hre_eq
        norm_num at hre_eq
        have hz_normSq : z.re ^ 2 + z.im ^ 2 = (2 / 19 : ℝ) ^ 2 := by
          have hnsq := Complex.normSq_eq_norm_sq z
          rw [Complex.normSq_apply, hznorm, sq] at hnsq
          linarith
        have hz2_re : (z ^ 2).re = 2 * z.re ^ 2 - (2 / 19 : ℝ) ^ 2 := by
          rw [pow_two, Complex.mul_re]
          linarith [hz_normSq]
        have hz2_pos : 0 < (z ^ 2).re := by
          rw [hz2_re]
          nlinarith [hre_gt]
        have hz2_le : (z ^ 2).re ≤ (2 / 19 : ℝ) ^ 2 := by
          rw [hz2_re]
          nlinarith [hz_normSq, sq_nonneg z.im]
        have hp2_term : p 2 * (z ^ 2).re ≤ (2 / 19 : ℝ) ^ 2 := by
          calc p 2 * (z ^ 2).re ≤ 1 * (z ^ 2).re :=
                mul_le_mul_of_nonneg_right (hp_le1 2) hz2_pos.le
            _ ≤ (2 / 19 : ℝ) ^ 2 := by linarith
        have htail_re : (∑' k : ℕ, (p (k + 3) : ℂ) * z ^ (k + 3)).re ≤ 80 / 6137 :=
          (Complex.re_le_norm _).trans htail3
        linarith
  have hnot_pre : ¬ IsPreconnected (unitSigmaSet (Complex.ofReal '' S)) :=
    not_isPreconnected_of_exists_lt_gt_ne_norm
      ⟨1 / 10, h10, by norm_num⟩ ⟨1 / 2, h2, by norm_num⟩ (fun z hz hnorm ↦ hno_sph z hnorm hz)
  exact ⟨hnorm, hInt, by simp, hgap, h10, h2, hno_sph, hnot_pre⟩

/-- **Connectedness dichotomy for `unitSigmaSet`:** Let `S : Set ℝ` be a normalized, symmetric,
integer-valued coefficient set containing `0`. Then:
1. If `totalGap S = 1 ∨ totalGap S = 2`, then `unitSigmaSet (Complex.ofReal '' S)` is connected and
   locally connected.
2. If `3 ≤ totalGap S`, then `unitSigmaSet (Complex.ofReal '' S)` is not preconnected. -/
theorem unitSigmaSet_connectedness_dichotomy {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (h0 : (0 : ℝ) ∈ S) :
    ((totalGap S = 1 ∨ totalGap S = 2) →
      IsConnected (unitSigmaSet (Complex.ofReal '' S)) ∧
        LocallyConnectedSpace (unitSigmaSet (Complex.ofReal '' S))) ∧
    (3 ≤ totalGap S → ¬ IsPreconnected (unitSigmaSet (Complex.ofReal '' S))) :=
  ⟨fun hgap ↦ ⟨isConnected_unitSigmaSet_of_totalGap_le_two hS hsym hInt h0 hgap,
      locallyConnectedSpace_unitSigmaSet_of_totalGap_le_two hS hsym hInt h0 hgap⟩,
    fun hgap ↦ not_isPreconnected_unitSigmaSet_of_three_le_totalGap hS hsym hInt hgap⟩

end Proposition54AndTheorem55

section Proposition56Corollary57AndTheorem51

/-- **Half-maximum annulus containment for `totalGap S ≤ 2`:** If `S : Set ℝ` is normalized,
symmetric, satisfies `totalGap S ≤ 2`, and `40 ≤ maxAbsCoeff S`, then
`unitSigmaSet (Complex.ofReal '' S)` contains `{z : ℂ | (Real.sqrt (maxAbsCoeff S / 2) + 1)⁻¹ ≤
‖z‖ ∧ ‖z‖ < 1}`. -/
theorem annulus_inv_sqrt_half_subset_unitSigmaSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S)
    (hgap : totalGap S ≤ 2) (hM40 : 40 ≤ maxAbsCoeff S) :
    {z : ℂ | (Real.sqrt (maxAbsCoeff S / 2) + 1)⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆
      unitSigmaSet (Complex.ofReal '' S) := by
  classical
  intro z ⟨hzlo, hzhi⟩
  let M : ℝ := maxAbsCoeff S
  have hneg_M : -M ∈ S := neg_maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
  have hpos_M : M ∈ S := maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
  by_cases him : z.im = 0
  · have hsqrt_le : Real.sqrt (M / 2) ≤ M :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hpos : 0 < Real.sqrt (M / 2) + 1 := by positivity
    have hM1 : 0 < M + 1 := by dsimp only [M]; linarith
    have hinv_le : (M + 1)⁻¹ ≤ (Real.sqrt (M / 2) + 1)⁻¹ :=
      (inv_le_inv₀ hM1 hpos).mpr (by linarith [hsqrt_le])
    exact mem_unitSigmaSet_of_real_annulus hS hsym hgap him (hinv_le.trans hzlo) hzhi
  · let r : ℝ := ‖z‖⁻¹
    have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hzlo
    have hr_le : r ≤ Real.sqrt (M / 2) + 1 := (inv_le_comm₀ (by positivity) hnorm_pos).mp hzlo
    let a : ℝ := 2 * (z⁻¹).re
    let b : ℝ := ‖z‖⁻¹ ^ 2
    have ha_abs : |a| ≤ 2 * (Real.sqrt (M / 2) + 1) := by
      dsimp only [a]
      rw [abs_mul, abs_of_pos zero_lt_two, Complex.inv_re, Complex.normSq_eq_norm_sq, abs_div,
        abs_of_pos (sq_pos_of_pos hnorm_pos)]
      have hdiv : |z.re| / ‖z‖ ^ 2 ≤ r := by
        rw [div_le_iff₀ (sq_pos_of_pos hnorm_pos)]
        calc |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
          _ = ‖z‖⁻¹ * ‖z‖ ^ 2 := by
              rw [sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
      calc 2 * (|z.re| / ‖z‖ ^ 2) ≤ 2 * r := mul_le_mul_of_nonneg_left hdiv zero_le_two
        _ ≤ 2 * (Real.sqrt (M / 2) + 1) := mul_le_mul_of_nonneg_left hr_le zero_le_two
    have hb_nonneg : 0 ≤ b := sq_nonneg _
    have hb_le : b ≤ (Real.sqrt (M / 2) + 1) ^ 2 := by
      dsimp only [b, r] at hr_le ⊢
      exact sq_le_sq' (by linarith [inv_pos.mpr hnorm_pos]) hr_le
    have hcomb_bound : 2 * (Real.sqrt (M / 2) + 1) + (Real.sqrt (M / 2) + 1) ^ 2 ≤ M + 1 := by
      have hsq : Real.sqrt (M / 2) ^ 2 = M / 2 := Real.sq_sqrt (by linarith)
      have h4sqrt : 4 * Real.sqrt (M / 2) ≤ M / 2 - 2 := by
        have hsq_le : (4 * Real.sqrt (M / 2)) ^ 2 ≤ (M / 2 - 2) ^ 2 := by
          calc (4 * Real.sqrt (M / 2)) ^ 2 = 16 * (Real.sqrt (M / 2) ^ 2) := by ring
            _ = 8 * M := by rw [hsq]; ring
            _ ≤ (M / 2 - 2) ^ 2 := by nlinarith
        have h4 : Real.sqrt ((4 * Real.sqrt (M / 2)) ^ 2) ≤ Real.sqrt ((M / 2 - 2) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by linarith)] at h4
      have hexp : 2 * (Real.sqrt (M / 2) + 1) + (Real.sqrt (M / 2) + 1) ^ 2 =
          M / 2 + 4 * Real.sqrt (M / 2) + 3 := by
        linear_combination hsq
      linarith
    let step : ℕ → {st : (ℝ × ℝ) × ℝ // st.1.1 ∈ S ∧ |st.1.2| ≤ 1 ∧ |st.2| ≤ 1} :=
      Nat.rec ⟨((1, 1), 0), hS.one_mem, by norm_num, by norm_num⟩ fun _ prev ↦
        let x : ℝ := a * prev.1.1.2 - b * prev.1.2
        have hx_abs : |x| ≤ M + 1 := by
          have h1 : |a * prev.1.1.2| = |a| * |prev.1.1.2| := abs_mul a _
          have h2 : |b * prev.1.2| = b * |prev.1.2| := by rw [abs_mul, abs_of_nonneg hb_nonneg]
          calc |a * prev.1.1.2 - b * prev.1.2|
              ≤ |a * prev.1.1.2| + |b * prev.1.2| := abs_sub _ _
            _ = |a| * |prev.1.1.2| + b * |prev.1.2| := by rw [h1, h2]
            _ ≤ |a| * 1 + b * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left prev.2.2.1 (abs_nonneg a))
                  (mul_le_mul_of_nonneg_left prev.2.2.2 hb_nonneg)
            _ ≤ 2 * (Real.sqrt (M / 2) + 1) + (Real.sqrt (M / 2) + 1) ^ 2 := by
                linarith
            _ ≤ M + 1 := hcomb_bound
        let hchoose := exists_mem_abs_add_le_one_of_totalGap_le_two hS hneg_M hpos_M hgap hx_abs
        let s : ℝ := Classical.choose hchoose
        have hs := Classical.choose_spec hchoose
        ⟨((s, s + x), prev.1.1.2), hs.1, hs.2, prev.2.2.1⟩
    let p : ℕ → ℝ := fun j ↦ (step j).1.1.1
    let q : ℕ → ℝ := fun j ↦ (step j).1.1.2
    have hprev_eq : ∀ j, (step (j + 1)).1.2 = q j := fun _ ↦ rfl
    have hq_eq : ∀ j, twoStepSeq p a b j = q j := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
          match j with
          | 0 => rfl
          | 1 =>
              rw [twoStepSeq_one]
              change p 1 + a * p 0 = p 1 + (a * 1 - b * 0)
              have hp0 : p 0 = 1 := rfl
              rw [hp0]; ring
          | k + 2 =>
              rw [twoStepSeq_succ_succ, ih (k + 1) (by omega), ih k (by omega)]
              change p (k + 2) + a * q (k + 1) - b * q k =
                p (k + 2) + (a * q (k + 1) - b * (step (k + 1)).1.2)
              rw [hprev_eq k]; ring
    have hq_bdd : Bornology.IsBounded (Set.range (twoStepSeq p a b)) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨1, ?_⟩
      rintro _ ⟨j, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, hq_eq j]
      exact (step j).2.2.1
    exact (mem_unitSigmaSet_ofReal_iff_exists_isBounded_twoStepSeq hS.finite.isBounded
      (mem_ball_zero_iff.mpr hzhi) him).mpr
      ⟨p, fun j ↦ (step j).2.1, rfl, hq_bdd⟩

/-- **Equality of `unitSigmaSet` and `sigmaSet` for `totalGap S ≤ 2` and `40 ≤ maxAbsCoeff S`:**
If `S : Set ℝ` is normalized, symmetric, integer-valued, satisfies `totalGap S ≤ 2`, and
`40 ≤ maxAbsCoeff S`, then `unitSigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' S)`. -/
theorem unitSigmaSet_eq_sigmaSet_of_totalGap_le_two {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (hgap : totalGap S ≤ 2) (hM40 : 40 ≤ maxAbsCoeff S) :
    unitSigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' S) := by
  refine Subset.antisymm (unitSigmaSet_subset_sigmaSet _) fun z hz ↦ ?_
  obtain ⟨hzlt, p, hp, hp0, hroot⟩ := (mem_sigmaSet_image_ofReal_iff hS.finite.isBounded).mp hz
  by_cases hp0_lt2 : |p 0| < 2
  · have hp0_cases := hS.eq_one_or_neg_one_of_abs_lt_two hInt (hp 0) hp0 hp0_lt2
    have hneg_img : -(Complex.ofReal '' S) = Complex.ofReal '' S :=
      (isSymmetricCoeffSet_def _).mp (isSymmetricCoeffSet_image_ofReal hsym)
    have hp0_mem : (p 0 : ℂ) ∈ ({-1, 1} : Set ℂ) := by
      rcases hp0_cases with h | h <;> simp [h]
    exact mem_unitSigmaSet_of_lead_pm_one hneg_img (mem_ball_zero_iff.mpr hzlt)
      (fun j ↦ ⟨p j, hp j, rfl⟩) hp0_mem
      (summable_ofReal_powerSeries_of_isBounded hS.finite.isBounded hp hzlt) hroot
  · have hp0_ge2 : 2 ≤ |p 0| := le_of_not_gt hp0_lt2
    by_cases him : z.im = 0
    · have hann := sigmaSet_image_ofReal_subset_annulus_maxAbsCoeff hS hz
      exact mem_unitSigmaSet_of_real_annulus hS hsym hgap him hann.1 hann.2
    · have hlow := inv_sqrt_div_add_one_le_norm_of_tsum_eq_zero hS.finite.isBounded hp hp0
        (mem_ball_zero_iff.mpr hzlt) him hroot
      have hdiv_le : maxAbsCoeff S / |p 0| ≤ maxAbsCoeff S / 2 :=
        div_le_div_of_nonneg_left (by linarith) zero_lt_two hp0_ge2
      have hsqrt_le : (Real.sqrt (maxAbsCoeff S / 2) + 1)⁻¹ ≤
          (Real.sqrt (maxAbsCoeff S / |p 0|) + 1)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith [Real.sqrt_le_sqrt hdiv_le])
      exact annulus_inv_sqrt_half_subset_unitSigmaSet hS hsym hgap hM40 ⟨hsqrt_le.trans hlow, hzlt⟩

/-- **Connectedness criterion for `sigmaSet`:** Let `S : Set ℝ` be a normalized, symmetric,
integer-valued coefficient set containing `0`. Then:
1. If `3 ≤ totalGap S`, then `sigmaSet (Complex.ofReal '' S)` is not preconnected.
2. If `totalGap S = 1 ∨ totalGap S = 2` and `40 ≤ maxAbsCoeff S`, then
   `sigmaSet (Complex.ofReal '' S)` is connected and locally connected. -/
theorem sigmaSet_connectedness_criterion {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (h0 : (0 : ℝ) ∈ S) :
    (3 ≤ totalGap S → ¬ IsPreconnected (sigmaSet (Complex.ofReal '' S))) ∧
    ((totalGap S = 1 ∨ totalGap S = 2) → 40 ≤ maxAbsCoeff S →
      IsConnected (sigmaSet (Complex.ofReal '' S)) ∧
        LocallyConnectedSpace (sigmaSet (Complex.ofReal '' S))) := by
  refine ⟨not_isPreconnected_sigmaSet_of_three_le_totalGap hS hsym hInt, fun hgap hM40 ↦ ?_⟩
  have hgap_le : totalGap S ≤ 2 := by rcases hgap with h | h <;> linarith
  rw [← unitSigmaSet_eq_sigmaSet_of_totalGap_le_two hS hsym hInt hgap_le hM40]
  exact ⟨isConnected_unitSigmaSet_of_totalGap_le_two hS hsym hInt h0 hgap,
    locallyConnectedSpace_unitSigmaSet_of_totalGap_le_two hS hsym hInt h0 hgap⟩

end Proposition56Corollary57AndTheorem51

end Papers.arxiv_2505_18317
