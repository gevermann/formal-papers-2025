module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chen, X. Zhang, "Composition Operators
   on $\bf H^{p,q,s}(B_{n})$ of $\bf \mathbb{C}^{n}$", arXiv:2505.08661,
   https://arxiv.org/abs/2505.08661. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_08661/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2505_08661.Operators
public import Papers.arxiv_2505_08661.Spaces

import PaperLib.Analysis.SeveralComplexVariables.UnitBallHolomorphic
import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
import PaperLib.Topology.UniformSpace.EquicontinuousClosure
import Papers.arxiv_2505_08661.Lemmas
import Papers.arxiv_2505_08661.SpaceNorms

/-!
# Sequential Compactness Criteria on `H^{p,q,s}(B_n)` (`arXiv:2505.08661`)

This module formalizes the Montel-type sequential characterization of compactness of composition
operators `C_φ` used throughout Section 3 of Hongxin Chen and Xuejun Zhang, *Composition
Operators on $H^{p,q,s}(B_n)$ of $\mathbb{C}^n$* (`arXiv:2505.08661`).

## Main declarations

* `isCompactCompOpOnHpqs_of_tendsto`: a bounded composition operator `C_φ` on `H^{p,q,s}(B_n)` is
  compact whenever `‖C_φ h_k‖_{p,q,s} → 0` for every unit-ball-bounded sequence converging
  locally uniformly to `0` on `B_n`.
* `isCompactCompOpOnHpqs_tendsto_zero_of_isCompact`: converse on `H^{p,q,s}(B_n)` (`0 < p`,
  `0 ≤ s`).
* `isCompactCompOpHardyToHpqs_tendsto_zero_of_isCompact`: converse for `C_φ : H^{p'}(B_n) →
  H^{p,q,s}(B_n)`.

## Source correspondence

Corresponds to the compactness characterizations used in `Composition_Operators.tex`, Section 3
(Theorem 3.1(2)–(3), (6) and Theorem 3.2, lines 285–482).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08661

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

section CompactnessCriteria

private lemma one_sub_norm_sq_pos_compact {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hz
  nlinarith [norm_nonneg z]

private lemma smul_sphere_mem_ball_compact {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 := by
  rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1]
  exact hr.2

private lemma lpqsENorm_congr_ball {n : ℕ} {p q s : ℝ}
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, f z = g z) :
    lpqsENorm p q s f = lpqsENorm p q s g := by
  simp only [lpqsENorm_def, lpqsSliceMean_def]
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ iSup_congr fun a ↦ iSup_congr fun _ ↦ ?_
  congr 2
  refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [hfg _ (smul_sphere_mem_ball_compact hr ξ)]

private lemma lpqsNorm_congr_ball {n : ℕ} {p q s : ℝ}
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, f z = g z) :
    lpqsNorm p q s f = lpqsNorm p q s g := by
  simp only [lpqsNorm_def, lpqsENorm_congr_ball hfg]

private lemma tendsto_pointwise_of_tendstoLocallyUniformlyOn {E F : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [UniformSpace F]
    {h : ℕ → E → F} {g : E → F} {U : Set E}
    (hU : IsOpen U) (hconv : TendstoLocallyUniformlyOn h g atTop U) {z : E} (hz : z ∈ U) :
    Tendsto (fun k ↦ h k z) atTop (𝓝 (g z)) := by
  have hunif :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv {z} (singleton_subset_iff.mpr hz)
      isCompact_singleton
  exact hunif.tendsto_at (mem_singleton z)

private lemma tendstoLocallyUniformlyOn_smul_sub_zero {E : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E]
    {h : ℕ → E → ℂ} {g : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hconv : TendstoLocallyUniformlyOn h g atTop U) (c : ℝ) :
    TendstoLocallyUniformlyOn (fun k ↦ (c : ℂ) • (h k - g)) 0 atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hconv ⊢
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases le_or_gt |c| 0 with hc0 | hc_pos
  · have hcz : c = 0 := abs_nonpos_iff.mp hc0
    filter_upwards with k z _
    simp [hcz, hε]
  · have hεc : 0 < ε / |c| := div_pos hε hc_pos
    have hK_unif := Metric.tendstoUniformlyOn_iff.mp (hconv K hKU hK) (ε / |c|) hεc
    filter_upwards [hK_unif] with k hk z hz
    have hdist : dist (h k z) (g z) < ε / |c| := by
      simpa only [dist_comm] using hk z hz
    rw [Pi.zero_apply, dist_zero_left, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
    calc |c| * dist (h k z) (g z) < |c| * (ε / |c|) := mul_lt_mul_of_pos_left hdist hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'

private lemma memHpqsSpace_sub {n : ℕ} {p q s : ℝ} (hp : 0 < p)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemHpqsSpace p q s f) (hg : MemHpqsSpace p q s g) :
    MemHpqsSpace p q s (f - g) := by
  obtain ⟨hf_diff, hf_fin⟩ := memHpqsSpace_iff.mp hf
  obtain ⟨hg_diff, hg_fin⟩ := memHpqsSpace_iff.mp hg
  refine memHpqsSpace_iff.mpr ⟨hf_diff.sub hg_diff, ?_⟩
  rw [sub_eq_add_neg]
  have hneg_fin : lpqsENorm p q s (-g) < ⊤ := by rwa [lpqsENorm_neg]
  by_cases hp1 : 1 ≤ p
  · exact (lpqsENorm_add_le hp1 q s hf_diff.continuousOn hg_diff.continuousOn.neg).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf_fin, hneg_fin⟩)
  · have hp_le : p ≤ 1 := (not_le.mp hp1).le
    have hsum := lpqsENorm_add_rpow_le hp hp_le q s (g := -g) hf_diff.continuousOn
    have hfin_pow : lpqsENorm p q s f ^ p + lpqsENorm p q s (-g) ^ p < ⊤ :=
      ENNReal.add_lt_top.mpr
        ⟨ENNReal.rpow_lt_top_of_nonneg hp.le hf_fin.ne,
          ENNReal.rpow_lt_top_of_nonneg hp.le hneg_fin.ne⟩
    have hrpow : ((lpqsENorm p q s (f + -g)) ^ p) ^ (1 / p) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le (hsum.trans_lt hfin_pow).ne
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hrpow

/-- Sequential compactness criterion on `H^{p,q,s}(B_n)`: if `C_φ` is bounded on `H^{p,q,s}(B_n)`
and maps every norm-bounded sequence converging locally uniformly to `0` on `B_n` to a sequence
converging to `0` in `H^{p,q,s}(B_n)`, then `C_φ` is compact on `H^{p,q,s}(B_n)`. -/
theorem isCompactCompOpOnHpqs_of_tendsto {n : ℕ} [NeZero n] {p q s : ℝ}
    (hp : 0 < p) (hs : 0 ≤ s)
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hbdd : IsBoundedCompOpOnHpqs p q s φ)
    (htend : ∀ h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
      (∀ k, MemHpqsSpace p q s (h k)) →
      (∀ k, lpqsNorm p q s (h k) ≤ 1) →
      TendstoLocallyUniformlyOn h 0 atTop (Metric.ball 0 1) →
      Tendsto (fun k ↦ lpqsNorm p q s (compOp φ (h k))) atTop (𝓝 0)) :
    IsCompactCompOpOnHpqs p q s φ := by
  refine (isCompactCompOpOnHpqs_iff).mpr ⟨hbdd, fun h hh ⟨M, hM⟩ ↦ ?_⟩
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM₀_bd : ∀ k, lpqsNorm p q s (h k) ≤ M₀ := fun k ↦ (hM k).trans (le_max_left M 1)
  obtain ⟨Cpt, hCpt, hpt⟩ := hpqs_pointwise_eval_bound (n := n) (q := q) hp hs
  have hbdd_loc : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℝ,
      0 ≤ K ∧ ∀ k, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r, ‖h k z‖ ≤ K := by
    intro r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    set e : ℝ := (q + (n : ℝ)) / p
    set denom : ℝ := min 1 ((1 - r ^ 2) ^ e)
    have hdenom : 0 < denom := lt_min zero_lt_one (Real.rpow_pos_of_pos h1r e)
    refine ⟨Cpt * M₀ / denom, by positivity, fun k z hz ↦ ?_⟩
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      closedBall_subset_ball hr.2 hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_compact hz_ball
    have h1z_le1 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have h1r_le_1z : 1 - r ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
      have hz_norm : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1]
    have hdenom_le : denom ≤ (1 - ‖z‖ ^ 2) ^ e := by
      by_cases he : 0 ≤ e
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow h1r.le h1r_le_1z he)
      · have h1le : (1 : ℝ) ≤ (1 - ‖z‖ ^ 2) ^ e := by
          have h := Real.rpow_le_rpow_of_nonpos h1z h1z_le1 (le_of_not_ge he)
          simpa using h
        exact (min_le_left _ _).trans h1le
    have hle := hpt (hh k) z hz_ball
    calc ‖h k z‖ ≤ Cpt * lpqsNorm p q s (h k) / (1 - ‖z‖ ^ 2) ^ e := hle
      _ ≤ Cpt * M₀ / (1 - ‖z‖ ^ 2) ^ e := by
          gcongr
          exact hM₀_bd k
      _ ≤ Cpt * M₀ / denom := by
          gcongr
  obtain ⟨σ, g, hσ, hg_diff, hconv⟩ :=
    Complex.montel_unitBall (fun k ↦ (memHpqsSpace_iff.mp (hh k)).1) fun r hr ↦
      let ⟨K, _, hK⟩ := hbdd_loc r hr
      ⟨K, hK⟩
  have hg_enorm : lpqsENorm p q s g ≤ ENNReal.ofReal M₀ := by
    refine lpqsENorm_le_of_forall_slice_le hp hM₀_pos.le hg_diff.continuousOn fun r hr a ha ↦ ?_
    obtain ⟨K, hK0, hK⟩ := hbdd_loc r hr
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      hconv (Metric.closedBall 0 r) (closedBall_subset_ball hr.2) (isCompact_closedBall 0 r)
    have hpt_conv : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        Tendsto (fun k ↦ ‖h (σ k) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
          atTop (𝓝 (‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)) := by
      intro ξ
      have hx_mem : r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ Metric.closedBall 0 r := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
          Real.norm_of_nonneg hr.1]
      have h_lim := hunif.tendsto_at hx_mem
      exact (h_lim.norm.rpow_const (p := p) (Or.inr hp.le)).mul_const _
    have h_meas : ∀ k, AEStronglyMeasurable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ‖h (σ k) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
        (Complex.unitSphereMeasure n) := fun k ↦
      (integrable_hpqs_slice hp s hr ha (memHpqsSpace_iff.mp (hh (σ k))).1.continuousOn).1
    have h_dom : ∀ k, ∀ᵐ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1
        ∂(Complex.unitSphereMeasure n),
        ‖‖h (σ k) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s‖ ≤
        K ^ p := fun k ↦ ae_of_all _ fun ξ ↦ by
      have hx_mem : r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ Metric.closedBall 0 r := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
          Real.norm_of_nonneg hr.1]
      have hx_ball := smul_sphere_mem_ball_compact hr ξ
      have hba_ball := Complex.mapsTo_ballAutomorphism ha hx_ball
      have h1ba_pos :
          0 < 1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2 :=
        one_sub_norm_sq_pos_compact hba_ball
      have h1ba_le1 :
          1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n))))]
      have hs_le1 :
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s ≤ 1 :=
        Real.rpow_le_one h1ba_pos.le h1ba_le1 hs
      have h_nn : 0 ≤ ‖h (σ k) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg h1ba_pos.le _)
      rw [Real.norm_of_nonneg h_nn]
      calc ‖h (σ k) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
          ≤ K ^ p * 1 := mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hK (σ k) _ hx_mem) hp.le)
              hs_le1 (Real.rpow_nonneg h1ba_pos.le _) (Real.rpow_nonneg hK0 _)
        _ = K ^ p := mul_one _
    have h_int_lim := tendsto_integral_of_dominated_convergence
      (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ K ^ p)
      h_meas (integrable_const (K ^ p)) h_dom (ae_of_all _ hpt_conv)
    have h_slice_lim :
        Tendsto (fun k ↦ (1 - r ^ 2) ^ q *
          ∫ ξ, ‖h (σ k) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
            ∂(Complex.unitSphereMeasure n))
          atTop
          (𝓝 ((1 - r ^ 2) ^ q *
            ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
              ∂(Complex.unitSphereMeasure n))) :=
      h_int_lim.const_mul _
    refine le_of_tendsto h_slice_lim (Eventually.of_forall fun k ↦ ?_)
    have h_slice_k := slice_integral_le_lpqsNorm_rpow hp
      (memHpqsSpace_iff.mp (hh (σ k))).1.continuousOn
      (memHpqsSpace_iff.mp (hh (σ k))).2 hr ha
    exact h_slice_k.trans (Real.rpow_le_rpow (lpqsNorm_nonneg p q s _) (hM₀_bd (σ k)) hp.le)
  have hg_mem : MemHpqsSpace p q s g :=
    memHpqsSpace_iff.mpr ⟨hg_diff, hg_enorm.trans_lt ENNReal.ofReal_lt_top⟩
  have hg_norm : lpqsNorm p q s g ≤ M₀ := by
    simpa [lpqsNorm_def, ENNReal.toReal_ofReal hM₀_pos.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_enorm
  set B : ℝ := max 2 (2 ^ (1 / p)) * M₀
  have hB_pos : 0 < B := mul_pos (lt_of_lt_of_le two_pos (le_max_left _ _)) hM₀_pos
  set c : ℝ := B⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hB_pos
  let f : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun k ↦ (c : ℂ) • (h (σ k) - g)
  have hf_mem : ∀ k, MemHpqsSpace p q s (f k) := fun k ↦ by
    have hd := memHpqsSpace_sub hp (hh (σ k)) hg_mem
    obtain ⟨hd_diff, hd_fin⟩ := memHpqsSpace_iff.mp hd
    refine memHpqsSpace_iff.mpr ⟨hd_diff.const_smul (c : ℂ), ?_⟩
    rw [lpqsENorm_smul hp q s (c : ℂ) (h (σ k) - g)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hd_fin
  have hf_norm : ∀ k, lpqsNorm p q s (f k) ≤ 1 := fun k ↦ by
    have hd_mem := memHpqsSpace_sub hp (hh (σ k)) hg_mem
    have hd_diff := (memHpqsSpace_iff.mp hd_mem).1
    have hd_le_B : lpqsNorm p q s (h (σ k) - g) ≤ B := by
      have h_neg_norm : lpqsNorm p q s (-g) = lpqsNorm p q s g := lpqsNorm_neg p q s g
      have h_neg_fin : lpqsENorm p q s (-g) < ⊤ := by
        rw [lpqsENorm_neg]; exact (memHpqsSpace_iff.mp hg_mem).2
      rw [sub_eq_add_neg]
      by_cases hp1 : 1 ≤ p
      · have htri := lpqsNorm_add_le hp1 q s
          (memHpqsSpace_iff.mp (hh (σ k))).1.continuousOn
          hg_diff.continuousOn.neg (memHpqsSpace_iff.mp (hh (σ k))).2 h_neg_fin
        calc lpqsNorm p q s (h (σ k) + -g)
            ≤ lpqsNorm p q s (h (σ k)) + lpqsNorm p q s (-g) := htri
          _ = lpqsNorm p q s (h (σ k)) + lpqsNorm p q s g := by rw [h_neg_norm]
          _ ≤ M₀ + M₀ := add_le_add (hM₀_bd (σ k)) hg_norm
          _ = 2 * M₀ := by ring
          _ ≤ B := mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀_pos.le
      · have hp_le : p ≤ 1 := (not_le.mp hp1).le
        have htri := lpqsNorm_add_rpow_le hp hp_le q s (g := -g)
          (memHpqsSpace_iff.mp (hh (σ k))).1.continuousOn
          (memHpqsSpace_iff.mp (hh (σ k))).2 h_neg_fin
        have hpow_le : lpqsNorm p q s (h (σ k) + -g) ^ p ≤ 2 * M₀ ^ p := by
          calc lpqsNorm p q s (h (σ k) + -g) ^ p
              ≤ lpqsNorm p q s (h (σ k)) ^ p + lpqsNorm p q s (-g) ^ p := htri
            _ = lpqsNorm p q s (h (σ k)) ^ p + lpqsNorm p q s g ^ p := by rw [h_neg_norm]
            _ ≤ M₀ ^ p + M₀ ^ p :=
                add_le_add (Real.rpow_le_rpow (lpqsNorm_nonneg p q s _) (hM₀_bd (σ k)) hp.le)
                  (Real.rpow_le_rpow (lpqsNorm_nonneg p q s _) hg_norm hp.le)
            _ = 2 * M₀ ^ p := by ring
        have h1p : 0 < 1 / p := one_div_pos.mpr hp
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (lpqsNorm_nonneg p q s _) p) hpow_le h1p.le
        rw [← Real.rpow_mul (lpqsNorm_nonneg p q s _), mul_one_div_cancel hp.ne', Real.rpow_one,
          Real.mul_rpow zero_le_two (Real.rpow_nonneg hM₀_pos.le _),
          ← Real.rpow_mul hM₀_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hr
        exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀_pos.le)
    rw [lpqsNorm_smul hp q s (c : ℂ) (h (σ k) - g), Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
    calc c * lpqsNorm p q s (h (σ k) - g) ≤ c * B := mul_le_mul_of_nonneg_left hd_le_B hc_pos.le
      _ = 1 := inv_mul_cancel₀ hB_pos.ne'
  have hf_loc : TendstoLocallyUniformlyOn f 0 atTop (Metric.ball 0 1) :=
    tendstoLocallyUniformlyOn_smul_sub_zero isOpen_ball hconv c
  have hcomp_f := htend f hf_mem hf_norm hf_loc
  obtain ⟨_, _, hbdd_op⟩ := isBoundedCompOpOnHpqs_iff.mp hbdd
  obtain ⟨φg_mem, _⟩ := hbdd_op g hg_mem
  refine ⟨σ, compOp φ g, hσ, φg_mem, ?_⟩
  have hcomp_eq : ∀ k, compOp φ (f k) = (c : ℂ) • (compOp φ (h (σ k)) - compOp φ g) := fun k ↦ by
    ext z; simp [f, compOp_apply]
  have hnorm_eq : ∀ k,
      lpqsNorm p q s (compOp φ (h (σ k)) - compOp φ g) =
        c⁻¹ * lpqsNorm p q s (compOp φ (f k)) := fun k ↦ by
    rw [hcomp_eq k, lpqsNorm_smul hp q s (c : ℂ) (compOp φ (h (σ k)) - compOp φ g),
      Complex.norm_real, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel_left₀ hc_pos.ne']
  simp_rw [hnorm_eq]
  simpa using hcomp_f.const_mul c⁻¹

/-- Converse sequential criterion on `H^{p,q,s}(B_n)` (`0 < p`, `0 ≤ s`): if `C_φ` is compact on
`H^{p,q,s}(B_n)`, then `‖C_φ h_k‖_{p,q,s} → 0` for every norm-bounded sequence converging locally
uniformly to `0` on `B_n`. -/
theorem isCompactCompOpOnHpqs_tendsto_zero_of_isCompact {n : ℕ} [NeZero n] {p q s : ℝ}
    (hp : 0 < p) (hs : 0 ≤ s)
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1))
    (hcomp : IsCompactCompOpOnHpqs p q s φ)
    {h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : ∀ k, MemHpqsSpace p q s (h k))
    (hM : ∃ M : ℝ, ∀ k, lpqsNorm p q s (h k) ≤ M)
    (hloc : TendstoLocallyUniformlyOn h 0 atTop (Metric.ball 0 1)) :
    Tendsto (fun k ↦ lpqsNorm p q s (compOp φ (h k))) atTop (𝓝 0) := by
  refine Filter.tendsto_of_strictMono_subseq_tendsto fun τ hτ ↦ ?_
  obtain ⟨M, hM⟩ := hM
  obtain ⟨_, _, hbdd_op⟩ := isBoundedCompOpOnHpqs_iff.mp hcomp.isBounded
  obtain ⟨ψ, g, hψ, hg_mem, htend⟩ :=
    ((isCompactCompOpOnHpqs_iff).mp hcomp).2 (fun k ↦ h (τ k)) (fun k ↦ hh (τ k))
      ⟨M, fun k ↦ hM (τ k)⟩
  obtain ⟨C, _, hpt⟩ := hpqs_pointwise_eval_bound (n := n) (q := q) hp hs
  have hg_zero : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, g z = 0 := by
    intro z hz
    have h_diff_tend :
        Tendsto (fun k ↦ ‖compOp φ (h (τ (ψ k))) z - g z‖) atTop (𝓝 0) := by
      have h_le : ∀ k, ‖compOp φ (h (τ (ψ k))) z - g z‖ ≤
          C * lpqsNorm p q s (compOp φ (h (τ (ψ k))) - g) /
            (1 - ‖z‖ ^ 2) ^ ((q + (n : ℝ)) / p) := fun k ↦ by
        have hφ_mem : MemHpqsSpace p q s (compOp φ (h (τ (ψ k)))) :=
          (hbdd_op _ (hh (τ (ψ k)))).1
        exact hpt (memHpqsSpace_sub hp hφ_mem hg_mem) z hz
      have h_rhs :
          Tendsto (fun k ↦ C * lpqsNorm p q s (compOp φ (h (τ (ψ k))) - g) /
            (1 - ‖z‖ ^ 2) ^ ((q + (n : ℝ)) / p)) atTop (𝓝 0) := by
        simpa using (htend.const_mul C).div_const ((1 - ‖z‖ ^ 2) ^ ((q + (n : ℝ)) / p))
      exact squeeze_zero (fun _ ↦ norm_nonneg _) h_le h_rhs
    have hφz_tend : Tendsto (fun k ↦ compOp φ (h (τ (ψ k))) z) atTop (𝓝 0) := by
      have hpt_z := tendsto_pointwise_of_tendstoLocallyUniformlyOn isOpen_ball hloc (hmaps hz)
      have hsub := hpt_z.comp (hτ.comp hψ).tendsto_atTop
      simpa only [Function.comp_def, compOp_apply, Pi.zero_apply] using hsub
    have h_lim_diff :
        Tendsto (fun k ↦ compOp φ (h (τ (ψ k))) z - g z) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h_diff_tend
    have h_const_tend : Tendsto (fun _ : ℕ ↦ g z) atTop (𝓝 0) := by
      simpa using hφz_tend.sub h_lim_diff
    exact tendsto_nhds_unique tendsto_const_nhds h_const_tend
  have hnorm_eq : ∀ k, lpqsNorm p q s (compOp φ (h (τ (ψ k))) - g) =
      lpqsNorm p q s (compOp φ (h (τ (ψ k)))) := fun k ↦
    lpqsNorm_congr_ball fun z hz ↦ by simp [hg_zero z hz]
  refine ⟨ψ, hψ, ?_⟩
  simpa [Function.comp_def, hnorm_eq] using htend

/-- Converse sequential criterion for `C_φ : H^{p'}(B_n) → H^{p,q,s}(B_n)` (`0 < p`, `0 ≤ s`): if
`C_φ` is compact from `H^{p'}(B_n)` to `H^{p,q,s}(B_n)`, then `‖C_φ h_k‖_{p,q,s} → 0` for every
`H^{p'}`-bounded sequence converging locally uniformly to `0` on `B_n`. -/
theorem isCompactCompOpHardyToHpqs_tendsto_zero_of_isCompact {n : ℕ} [NeZero n] {p' p q s : ℝ}
    (hp : 0 < p) (hs : 0 ≤ s)
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1))
    (hcomp : IsCompactCompOpHardyToHpqs p' p q s φ)
    {h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : ∀ k, MemHardySpace p' (h k))
    (hM : ∃ M : ℝ, ∀ k, hardyNorm p' (h k) ≤ M)
    (hloc : TendstoLocallyUniformlyOn h 0 atTop (Metric.ball 0 1)) :
    Tendsto (fun k ↦ lpqsNorm p q s (compOp φ (h k))) atTop (𝓝 0) := by
  refine Filter.tendsto_of_strictMono_subseq_tendsto fun τ hτ ↦ ?_
  obtain ⟨M, hM⟩ := hM
  obtain ⟨_, _, hbdd_op⟩ := isBoundedCompOpHardyToHpqs_iff.mp hcomp.isBounded
  obtain ⟨ψ, g, hψ, hg_mem, htend⟩ :=
    ((isCompactCompOpHardyToHpqs_iff).mp hcomp).2 (fun k ↦ h (τ k)) (fun k ↦ hh (τ k))
      ⟨M, fun k ↦ hM (τ k)⟩
  obtain ⟨C, _, hpt⟩ := hpqs_pointwise_eval_bound (n := n) (q := q) hp hs
  have hg_zero : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, g z = 0 := by
    intro z hz
    have h_diff_tend :
        Tendsto (fun k ↦ ‖compOp φ (h (τ (ψ k))) z - g z‖) atTop (𝓝 0) := by
      have h_le : ∀ k, ‖compOp φ (h (τ (ψ k))) z - g z‖ ≤
          C * lpqsNorm p q s (compOp φ (h (τ (ψ k))) - g) /
            (1 - ‖z‖ ^ 2) ^ ((q + (n : ℝ)) / p) := fun k ↦ by
        have hφ_mem : MemHpqsSpace p q s (compOp φ (h (τ (ψ k)))) :=
          (hbdd_op _ (hh (τ (ψ k)))).1
        exact hpt (memHpqsSpace_sub hp hφ_mem hg_mem) z hz
      have h_rhs :
          Tendsto (fun k ↦ C * lpqsNorm p q s (compOp φ (h (τ (ψ k))) - g) /
            (1 - ‖z‖ ^ 2) ^ ((q + (n : ℝ)) / p)) atTop (𝓝 0) := by
        simpa using (htend.const_mul C).div_const ((1 - ‖z‖ ^ 2) ^ ((q + (n : ℝ)) / p))
      exact squeeze_zero (fun _ ↦ norm_nonneg _) h_le h_rhs
    have hφz_tend : Tendsto (fun k ↦ compOp φ (h (τ (ψ k))) z) atTop (𝓝 0) := by
      have hpt_z := tendsto_pointwise_of_tendstoLocallyUniformlyOn isOpen_ball hloc (hmaps hz)
      have hsub := hpt_z.comp (hτ.comp hψ).tendsto_atTop
      simpa only [Function.comp_def, compOp_apply, Pi.zero_apply] using hsub
    have h_lim_diff :
        Tendsto (fun k ↦ compOp φ (h (τ (ψ k))) z - g z) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h_diff_tend
    have h_const_tend : Tendsto (fun _ : ℕ ↦ g z) atTop (𝓝 0) := by
      simpa using hφz_tend.sub h_lim_diff
    exact tendsto_nhds_unique tendsto_const_nhds h_const_tend
  have hnorm_eq : ∀ k, lpqsNorm p q s (compOp φ (h (τ (ψ k))) - g) =
      lpqsNorm p q s (compOp φ (h (τ (ψ k)))) := fun k ↦
    lpqsNorm_congr_ball fun z hz ↦ by simp [hg_zero z hz]
  refine ⟨ψ, hψ, ?_⟩
  simpa [Function.comp_def, hnorm_eq] using htend

end CompactnessCriteria

end Papers.arxiv_2505_08661
