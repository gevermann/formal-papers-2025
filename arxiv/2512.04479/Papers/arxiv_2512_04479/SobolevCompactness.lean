module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2512_04479.RescaledVariational
public import Papers.arxiv_2512_04479.SecondOrderTaylor

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2512_04479.StabilityGluing
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Sobolev Compactness and Weak Lower Semicontinuity for `BarH2`

Rellich–Kondrachov compactness and weak lower semicontinuity of the second variation on
$H^2(0, \lambda)$, proved under standard Lean axioms. Any norm-bounded sequence in `BarH2 lam`
admits a subsequence whose curvature converges weakly in $L^2(0, \lambda)$ and whose deformation
and strain converge uniformly on $[0, \lambda]$ to a limit in `BarH2 lam`.

## Main declarations

* `Papers.arxiv_2512_04479.curvLp`, `Papers.arxiv_2512_04479.curvLp_def`,
  `Papers.arxiv_2512_04479.curvLp_ae_eq_invDefCurv`,
  `Papers.arxiv_2512_04479.norm_curvLp_sq_eq`, `Papers.arxiv_2512_04479.norm_curvLp_le`.
* `Papers.arxiv_2512_04479.tendsto_subseq_barH2_compactness`.
* `Papers.arxiv_2512_04479.secondVariation_le_liminf_of_tendsto_compact`,
  `Papers.arxiv_2512_04479.secondVariation_le_of_tendsto_compact_le`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.3, Theorem 4.2: `H^2(0, \lambda) \hookrightarrow C^1([0, \lambda])`
    compactness and sequential weak lower semicontinuity of $\delta^2 E^*_\varepsilon$ used in
    the proof of Theorem 4.2.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2512_04479

section SobolevCompactness

variable {lam : ℝ}

private local instance instIsFiniteMeasureIooCompact : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Scalar `L²(0, lam)` curvature class `v''` of `v ∈ BarH2 lam`. -/
def curvLp (_hlam : 0 < lam) (v : BarH2 lam) :
    Lp ℝ 2 (volume.restrict (Ioo 0 lam)) :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo 0 lam)))
    (TauCeti.Wkp.iteratedGradientL 1 v)

theorem curvLp_def (hlam : 0 < lam) (v : BarH2 lam) :
    curvLp hlam v =
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo 0 lam)))
        (TauCeti.Wkp.iteratedGradientL 1 v) := by rfl

theorem curvLp_ae_eq_invDefCurv (hlam : 0 < lam) (v : BarH2 lam) :
    (curvLp hlam v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] invDefCurv v := by
  rw [curvLp_def]
  have hcoe : ((((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
      (volume.restrict (Ioo 0 lam))) (TauCeti.Wkp.iteratedGradientL 1 v) :
      Lp ℝ 2 (volume.restrict (Ioo 0 lam))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
        ((TauCeti.Wkp.iteratedGradientL 1 v : ℝ → ℝ →L[ℝ] ℝ) y) :=
    ContinuousLinearMap.coeFn_compLpL
      (μ := volume.restrict ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (TauCeti.Wkp.iteratedGradientL 1 v)
  filter_upwards [hcoe] with y hy
  rw [hy, ContinuousLinearMap.apply_apply, TauCeti.Wkp.iteratedGradientL_apply, invDefCurv_def]

theorem norm_curvLp_sq_eq (hlam : 0 < lam) (v : BarH2 lam) :
    ‖curvLp hlam v‖ ^ 2 = ∫ y in (0 : ℝ)..lam, invDefCurv v y ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (curvLp hlam v),
    intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [curvLp_ae_eq_invDefCurv hlam v] with y hy
  rw [hy, Real.norm_eq_abs, sq_abs]

theorem norm_curvLp_le (hlam : 0 < lam) (v : BarH2 lam) :
    ‖curvLp hlam v‖ ≤ ‖v‖ := by
  rw [curvLp_def]
  have hL : ‖ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    simpa only [ContinuousLinearMap.apply_apply, norm_one, mul_one, one_mul] using
      f.le_opNorm (1 : ℝ)
  calc ‖((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo 0 lam)))
          (TauCeti.Wkp.iteratedGradientL 1 v)‖
      ≤ ‖(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo 0 lam))‖ *
          ‖TauCeti.Wkp.iteratedGradientL 1 v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖TauCeti.Wkp.iteratedGradient 1 v‖ :=
        mul_le_mul ((ContinuousLinearMap.norm_compLpL_le _).trans hL)
          (by rw [TauCeti.Wkp.iteratedGradientL_apply]) (norm_nonneg _) zero_le_one
    _ ≤ ‖v‖ := by rw [one_mul]; exact TauCeti.Wkp.norm_iteratedGradient_le 1 v

private lemma inner_ind_curvLp_eq {hlam : 0 < lam} {y : ℝ} (hy : y ∈ Icc 0 lam)
    (ind_y : Lp ℝ 2 (volume.restrict (Ioo 0 lam)))
    (hind_ae : (ind_y : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
      (Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)))
    (v : BarH2 lam) :
    ⟪ind_y, curvLp hlam v⟫_ℝ = invDefStrain hlam v y - invDefStrain hlam v 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hind_mul : (fun t ↦ ⟪ind_y t, (curvLp hlam v : ℝ → ℝ) t⟫_ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)]
      (Ioo 0 y).indicator (invDefCurv v) := by
    filter_upwards [hind_ae, curvLp_ae_eq_invDefCurv hlam v] with t ht1 ht2
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ht1, ht2]
    by_cases ht : t ∈ Ioo 0 y <;> simp [ht]
  rw [integral_congr_ae hind_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo le_rfl hy.2),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
  exact integral_invDefCurv_eq_sub hlam v (left_mem_Icc.2 hlam.le) hy

private lemma inner_ind_lp_eq {y : ℝ} (hy : y ∈ Icc 0 lam)
    (ind_y : Lp ℝ 2 (volume.restrict (Ioo 0 lam)))
    (hind_ae : (ind_y : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
      (Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)))
    (g₂ : Lp ℝ 2 (volume.restrict (Ioo 0 lam))) :
    ⟪ind_y, g₂⟫_ℝ = ∫ t in (0 : ℝ)..y, (Ioo 0 lam).indicator (g₂ : ℝ → ℝ) t := by
  rw [MeasureTheory.L2.inner_def]
  have hind_mul : (fun t ↦ ⟪ind_y t, (g₂ : ℝ → ℝ) t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
      (Ioo 0 y).indicator ((Ioo 0 lam).indicator (g₂ : ℝ → ℝ)) := by
    filter_upwards [hind_ae, ae_restrict_mem measurableSet_Ioo] with t ht1 htI
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ht1]
    by_cases hty : t ∈ Ioo 0 y <;> simp [hty, htI]
  rw [integral_congr_ae hind_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo le_rfl hy.2),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]

private lemma equicontinuous_invDefStrain (hlam : 0 < lam) (v : BarH2 lam) {a b : ℝ}
    (ha : a ∈ Icc 0 lam) (hb : b ∈ Icc 0 lam) :
    |invDefStrain hlam v b - invDefStrain hlam v a| ≤
      ‖curvLp hlam v‖ * Real.sqrt |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [abs_sub_comm] using this hb ha (le_of_not_ge hab)
  have hsub : invDefStrain hlam v b - invDefStrain hlam v a =
      ∫ t in Ioo a b, invDefCurv v t * (1 : ℝ) := by
    rw [← integral_invDefCurv_eq_sub hlam v ha hb, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_one _).symm)
  have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((memLp_invDefCurv v).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha.1 hb.2) le_rfl))
    (memLp_const (1 : ℝ))
  have hint_sq : ∫ t in Ioo a b, invDefCurv v t ^ 2 ≤ ‖curvLp hlam v‖ ^ 2 := by
    rw [norm_curvLp_sq_eq hlam v, intervalIntegral.integral_of_le hlam.le,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set (memLp_invDefCurv v).integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo ha.1 hb.2))
  have hint_one : ∫ _ in Ioo a b, (1 : ℝ) ^ 2 = |b - a| := by
    simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le hab, abs_of_nonneg (sub_nonneg.2 hab)]
  rw [← hsub, hint_one] at hcs
  have hsq : (invDefStrain hlam v b - invDefStrain hlam v a) ^ 2 ≤
      (‖curvLp hlam v‖ * Real.sqrt |b - a|) ^ 2 := by
    calc (invDefStrain hlam v b - invDefStrain hlam v a) ^ 2
        ≤ (∫ t in Ioo a b, invDefCurv v t ^ 2) * |b - a| := hcs
      _ ≤ ‖curvLp hlam v‖ ^ 2 * |b - a| := mul_le_mul_of_nonneg_right hint_sq (abs_nonneg _)
      _ = (‖curvLp hlam v‖ * Real.sqrt |b - a|) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))] at hsqrt

private lemma tendstoUniformlyOn_of_pointwise_of_equicontinuous (hlam : 0 < lam)
    {f : ℕ → ℝ → ℝ} {f_lim : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_eq : ∀ n a b, a ∈ Icc 0 lam → b ∈ Icc 0 lam → |f n b - f n a| ≤ C * Real.sqrt |b - a|)
    (hf_lim : ∀ y ∈ Icc 0 lam, Tendsto (fun n ↦ f n y) atTop (𝓝 (f_lim y))) :
    TendstoUniformlyOn f f_lim atTop (Icc 0 lam) := by
  have hlim_eq : ∀ a b, a ∈ Icc 0 lam → b ∈ Icc 0 lam →
      |f_lim b - f_lim a| ≤ C * Real.sqrt |b - a| := fun a b ha hb ↦
    le_of_tendsto ((hf_lim b hb).sub (hf_lim a ha)).abs
      (Eventually.of_forall fun n ↦ hf_eq n a b ha hb)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let C₁ : ℝ := C + 1
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (lam * C₁ ^ 2 / (ε / 3) ^ 2)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  let d : ℝ := lam / M
  have hd_pos : 0 < d := div_pos hlam hM_pos
  have hd_bound : C₁ * Real.sqrt d < ε / 3 := by
    have hsq : (C₁ * Real.sqrt d) ^ 2 < (ε / 3) ^ 2 := by
      have hdiv := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 3) ^ 2)).1 hN
      rw [mul_pow, Real.sq_sqrt hd_pos.le]
      dsimp [d]
      rw [mul_div_assoc', div_lt_iff₀ hM_pos]
      dsimp [M]; push_cast
      nlinarith [sq_nonneg (ε / 3)]
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (mul_nonneg hC₁.le (Real.sqrt_nonneg _)),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε / 3)] at hlt
  have hC_bound : C * Real.sqrt d < ε / 3 := by
    have h1 : C * Real.sqrt d ≤ C₁ * Real.sqrt d :=
      mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (Real.sqrt_nonneg _)
    linarith
  let y : ℕ → ℝ := fun j ↦ (j : ℝ) * d
  have hy_mem : ∀ j ∈ Finset.range (M + 1), y j ∈ Icc 0 lam := fun j hj ↦ by
    have hj_le : j ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hd_pos.le, ?_⟩
    calc (j : ℝ) * d ≤ (M : ℝ) * (lam / M) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj_le) hd_pos.le
      _ = lam := mul_div_cancel₀ _ hM_pos.ne'
  have hgrid : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (M + 1), |f n (y j) - f_lim (y j)| < ε / 3 :=
    (Filter.eventually_all_finset (Finset.range (M + 1))).2 fun j hj ↦
      eventually_atTop.2
        (Metric.tendsto_atTop.1 (hf_lim (y j) (hy_mem j hj)) (ε / 3) (by positivity))
  filter_upwards [hgrid] with n hn z hz
  let j : ℕ := Nat.floor (z / d)
  have hj_le_M : j ≤ M := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (div_nonneg hz.1 hd_pos.le)).trans
      ((div_le_iff₀ hd_pos).2 (by dsimp [d]; rw [mul_div_cancel₀ _ hM_pos.ne']; exact hz.2))
  have hj_mem : j ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj_le_M)
  have hzy_le : |z - y j| ≤ d := by
    have hlo : y j ≤ z := (le_div_iff₀ hd_pos).1 (Nat.floor_le (div_nonneg hz.1 hd_pos.le))
    have hhi : z < (j + 1 : ℝ) * d := (div_lt_iff₀ hd_pos).1 (Nat.lt_floor_add_one (z / d))
    rw [abs_of_nonneg (sub_nonneg.2 hlo)]
    dsimp [y] at hlo ⊢; linarith
  have hsqrt_le : Real.sqrt |z - y j| ≤ Real.sqrt d := Real.sqrt_le_sqrt hzy_le
  have h1 := (hlim_eq (y j) z (hy_mem j hj_mem) hz).trans
    (mul_le_mul_of_nonneg_left hsqrt_le hC)
  have h2 := hn j hj_mem
  have h3 := (hf_eq n z (y j) hz (hy_mem j hj_mem)).trans
    (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm] using hsqrt_le) hC)
  rw [Real.dist_eq]
  have htri : |f_lim z - f n z| ≤
      |f_lim z - f_lim (y j)| + |f_lim (y j) - f n (y j)| + |f n (y j) - f n z| := by
    calc |f_lim z - f n z|
        = |(f_lim z - f_lim (y j)) + (f_lim (y j) - f n (y j)) + (f n (y j) - f n z)| := by
          ring_nf
      _ ≤ |(f_lim z - f_lim (y j)) + (f_lim (y j) - f n (y j))| + |f n (y j) - f n z| :=
          abs_add_le _ _
      _ ≤ |f_lim z - f_lim (y j)| + |f_lim (y j) - f n (y j)| + |f n (y j) - f n z| :=
          add_le_add (abs_add_le _ _) le_rfl
  rw [abs_sub_comm (f_lim (y j)) (f n (y j))] at htri
  linarith

/-- **Rellich–Kondrachov compactness on `BarH2 lam`**: every norm-bounded sequence `u` in
`BarH2 lam` has a subsequence `u ∘ φ` whose second derivative converges weakly in `L²(0, lam)` and
whose value and strain converge uniformly on `[0, lam]` to a limit `w ∈ BarH2 lam`. -/
theorem tendsto_subseq_barH2_compactness (hlam : 0 < lam) (u : ℕ → BarH2 lam) {M : ℝ}
    (hu_bdd : ∀ n, ‖u n‖ ≤ M) :
    ∃ (w : BarH2 lam) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (curvLp hlam (u (φ n)))) atTop
        (𝓝 (toWeakSpace ℝ _ (curvLp hlam w))) ∧
      TendstoUniformlyOn (fun n ↦ invDefVal hlam (u (φ n))) (invDefVal hlam w)
        atTop (Icc 0 lam) ∧
      TendstoUniformlyOn (fun n ↦ invDefStrain hlam (u (φ n))) (invDefStrain hlam w)
        atTop (Icc 0 lam) := by
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hcurv_bdd : ∀ n, ‖curvLp hlam (u n)‖ ≤ M₀ := fun n ↦
    ((norm_curvLp_le hlam (u n)).trans (hu_bdd n)).trans (le_max_left M 0)
  have hrange_bdd : IsBounded (range fun n ↦ curvLp hlam (u n)) :=
    isBounded_iff_forall_norm_le.2 ⟨M₀, by rintro _ ⟨n, rfl⟩; exact hcurv_bdd n⟩
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 lam)))) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (by norm_num) (by norm_num)
  obtain ⟨g₂, φ₁, hφ₁, hg₂_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hrange_bdd) (fun n ↦ mem_range_self n)
  let C_val : ℝ := ‖(TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2) 1)‖
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  let R₀ : ℝ := C_val * M₀
  let R₁ : ℝ := C_str * M₀
  let K₀ : Set (ℝ × ℝ) := Icc (-R₀) R₀ ×ˢ Icc (-R₁) R₁
  have hK₀_comp : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
  let p : ℕ → ℝ × ℝ := fun n ↦ (invDefVal hlam (u (φ₁ n)) 0, invDefStrain hlam (u (φ₁ n)) 0)
  have hp_mem : ∀ n, p n ∈ K₀ := fun n ↦ by
    have hMn : ‖u (φ₁ n)‖ ≤ M₀ := (hu_bdd (φ₁ n)).trans (le_max_left M 0)
    have hval : |invDefVal hlam (u (φ₁ n)) 0| ≤ R₀ :=
      (Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam (u (φ₁ n)) 0).trans
        (mul_le_mul_of_nonneg_left hMn (norm_nonneg _))
    have hstr : |invDefStrain hlam (u (φ₁ n)) 0| ≤ R₁ :=
      (Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam (u (φ₁ n)) 0).trans
        (mul_le_mul_of_nonneg_left hMn (norm_nonneg _))
    exact ⟨abs_le.1 hval, abs_le.1 hstr⟩
  obtain ⟨⟨d₀, c₀⟩, -, φ₂, hφ₂, hp_lim⟩ := hK₀_comp.isSeqCompact hp_mem
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁.comp hφ₂
  have hφ_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (curvLp hlam (u (φ n)))) atTop
      (𝓝 (toWeakSpace ℝ _ g₂)) := hg₂_weak.comp hφ₂.tendsto_atTop
  have hd₀_lim : Tendsto (fun n ↦ invDefVal hlam (u (φ n)) 0) atTop (𝓝 d₀) :=
    (continuous_fst.tendsto (d₀, c₀)).comp hp_lim
  have hc₀_lim : Tendsto (fun n ↦ invDefStrain hlam (u (φ n)) 0) atTop (𝓝 c₀) :=
    (continuous_snd.tendsto (d₀, c₀)).comp hp_lim
  let g : ℝ → ℝ := (Ioo 0 lam).indicator (g₂ : ℝ → ℝ)
  have hg_ae : g =ᵐ[volume.restrict (Ioo 0 lam)] (g₂ : ℝ → ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact indicator_of_mem ht _
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 ((Lp.memLp g₂).integrable one_le_two)
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo 0 lam)) :=
    (Lp.memLp g₂).ae_eq hg_ae.symm
  let u₁ : ℝ → ℝ := fun y ↦ c₀ + ∫ t in (0 : ℝ)..y, g t
  let u₀ : ℝ → ℝ := fun y ↦ d₀ + ∫ t in (0 : ℝ)..y, u₁ t
  have hu₁_cont : Continuous u₁ :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable) 0)
  have hu₀_deriv : ∀ y, HasDerivAt u₀ (u₁ y) y := fun y ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hu₁_cont.intervalIntegrable 0 y)
      (hu₁_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hu₁_cont.continuousAt
    simpa [u₀] using h1.const_add d₀
  have hu₀_cont : Continuous u₀ :=
    continuous_iff_continuousAt.2 fun y ↦ (hu₀_deriv y).continuousAt
  have hu₁_pt : ∀ y ∈ Icc 0 lam,
      Tendsto (fun n ↦ invDefStrain hlam (u (φ n)) y) atTop (𝓝 (u₁ y)) := fun y hy ↦ by
    have hind_mem : MemLp ((Ioo 0 y).indicator (fun _ ↦ (1 : ℝ))) 2
        (volume.restrict (Ioo 0 lam)) :=
      (memLp_const (1 : ℝ)).indicator measurableSet_Ioo.nullMeasurableSet
    let ind_y : Lp ℝ 2 (volume.restrict (Ioo 0 lam)) := hind_mem.toLp _
    have hweak_ind := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hφ_weak)
      (innerSL ℝ ind_y)
    have hind_eq : ∀ n, innerSL ℝ ind_y (curvLp hlam (u (φ n))) =
        invDefStrain hlam (u (φ n)) y - invDefStrain hlam (u (φ n)) 0 := fun n ↦
      inner_ind_curvLp_eq hy ind_y hind_mem.coeFn_toLp (u (φ n))
    have hind_lim : innerSL ℝ ind_y g₂ = ∫ t in (0 : ℝ)..y, g t :=
      inner_ind_lp_eq hy ind_y hind_mem.coeFn_toLp g₂
    have hlim_int : Tendsto (fun n ↦ invDefStrain hlam (u (φ n)) y - invDefStrain hlam (u (φ n)) 0)
        atTop (𝓝 (∫ t in (0 : ℝ)..y, g t)) := by
      simpa only [hind_eq, hind_lim] using hweak_ind
    exact (hc₀_lim.add hlim_int).congr fun n ↦ by ring
  have hu₁_unif : TendstoUniformlyOn (fun n ↦ invDefStrain hlam (u (φ n))) u₁ atTop (Icc 0 lam) :=
    tendstoUniformlyOn_of_pointwise_of_equicontinuous hlam hM₀_nn
      (fun n a b ha hb ↦ (equicontinuous_invDefStrain hlam (u (φ n)) ha hb).trans
        (mul_le_mul_of_nonneg_right (hcurv_bdd (φ n)) (Real.sqrt_nonneg _)))
      hu₁_pt
  have hu₀_unif : TendstoUniformlyOn (fun n ↦ invDefVal hlam (u (φ n))) u₀ atTop (Icc 0 lam) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu₁_unif ⊢
    intro ε hε
    have hd₀ : ∀ᶠ n in atTop, dist (invDefVal hlam (u (φ n)) 0) d₀ < ε / 2 :=
      eventually_atTop.2 (Metric.tendsto_atTop.1 hd₀_lim (ε / 2) (half_pos hε))
    have h1 := hu₁_unif (ε / (2 * lam)) (div_pos hε (by positivity))
    filter_upwards [hd₀, h1] with n hn0 hn1 y hy
    have hdiff_eq : u₀ y - invDefVal hlam (u (φ n)) y = (d₀ - invDefVal hlam (u (φ n)) 0) +
        ∫ t in (0 : ℝ)..y, (u₁ t - invDefStrain hlam (u (φ n)) t) := by
      have hftc := integral_invDefStrain_eq_sub hlam (u (φ n)) (left_mem_Icc.2 hlam.le) hy
      have hi1 : IntervalIntegrable u₁ volume 0 y := hu₁_cont.intervalIntegrable 0 y
      have hi2 : IntervalIntegrable (invDefStrain hlam (u (φ n))) volume 0 y :=
        (continuous_invDefStrain hlam (u (φ n))).intervalIntegrable 0 y
      dsimp [u₀]; rw [intervalIntegral.integral_sub hi1 hi2]; linarith
    have hint_bd : |∫ t in (0 : ℝ)..y, (u₁ t - invDefStrain hlam (u (φ n)) t)| ≤
        (ε / (2 * lam)) * y := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ t in (0 : ℝ)..y, (u₁ t - invDefStrain hlam (u (φ n)) t)‖
          ≤ (ε / (2 * lam)) * |y - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
            fun t ht ↦ by
              rw [uIoc_of_le hy.1] at ht
              exact (Real.dist_eq _ _ ▸ hn1 t ⟨ht.1.le, ht.2.trans hy.2⟩).le
        _ = (ε / (2 * lam)) * y := by rw [sub_zero, abs_of_nonneg hy.1]
    have hy_bd : (ε / (2 * lam)) * y ≤ ε / 2 := by
      calc (ε / (2 * lam)) * y ≤ (ε / (2 * lam)) * lam :=
            mul_le_mul_of_nonneg_left hy.2 (by positivity)
        _ = ε / 2 := by field_simp [hlam.ne']
    rw [Real.dist_eq] at hn0 ⊢
    rw [hdiff_eq]
    calc |(d₀ - invDefVal hlam (u (φ n)) 0) +
            ∫ t in (0 : ℝ)..y, (u₁ t - invDefStrain hlam (u (φ n)) t)|
        ≤ |d₀ - invDefVal hlam (u (φ n)) 0| +
            |∫ t in (0 : ℝ)..y, (u₁ t - invDefStrain hlam (u (φ n)) t)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith [abs_sub_comm (invDefVal hlam (u (φ n)) 0) d₀ ▸ hn0]
      _ = ε := add_halves ε
  have hd₂_test : ∀ θ : TestFunction ⟨Ioo 0 lam, isOpen_Ioo⟩ ℝ ⊤,
      (∫ t in (0 : ℝ)..lam, lineDeriv ℝ (θ : ℝ → ℝ) t 1 • u₁ t) =
        -∫ t in (0 : ℝ)..lam, (θ : ℝ → ℝ) t • g t := fun θ ↦ by
    have hθ_smooth : ContDiff ℝ ∞ (θ : ℝ → ℝ) := θ.contDiff
    have hθ_c1 : ContDiff ℝ 1 (θ : ℝ → ℝ) := hθ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hθ_supp := θ.tsupport_subset
    have hdθ_cont : Continuous (deriv (θ : ℝ → ℝ)) := hθ_c1.continuous_deriv le_rfl
    have hld_eq : ∀ t, lineDeriv ℝ (θ : ℝ → ℝ) t 1 = deriv (θ : ℝ → ℝ) t := fun t ↦
      (hθ_c1.differentiable one_ne_zero t).lineDeriv_eq_fderiv
    have hθ_memLp : MemLp (θ : ℝ → ℝ) 2 (volume.restrict (Ioo 0 lam)) :=
      hθ_c1.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2
    let θ_lp : Lp ℝ 2 (volume.restrict (Ioo 0 lam)) := hθ_memLp.toLp (θ : ℝ → ℝ)
    have htest_n : ∀ n, (∫ t in (0 : ℝ)..lam, lineDeriv ℝ (θ : ℝ → ℝ) t 1 •
          invDefStrain hlam (u (φ n)) t) =
        -innerSL ℝ θ_lp (curvLp hlam (u (φ n))) := fun n ↦ by
      let wv := TauCeti.Wkp.derivW1pL 0 lam 2 (u (φ n))
      have hw_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
          (TauCeti.W1p.value wv) (TauCeti.W1p.gradient wv) 1 := by
        simpa using (TauCeti.W1p.hasWeakFDerivOn wv).hasWeakLineDerivOn (1 : ℝ)
      have hweak := (TauCeti.hasWeakLineDerivOn_iff_testFunction.1 hw_line).2.2.2 θ
      have hLHS : (∫ t, lineDeriv ℝ (θ : ℝ → ℝ) t 1 • (TauCeti.W1p.value wv : ℝ → ℝ) t) =
          ∫ t in (0 : ℝ)..lam, lineDeriv ℝ (θ : ℝ → ℝ) t 1 • invDefStrain hlam (u (φ n)) t := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 lam) fun t ht ↦ by
          simp [Function.notMem_support.1 fun hm ↦ ht (hθ_supp (support_deriv_subset hm))],
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlam.le]
        refine intervalIntegral.integral_congr_ae ?_
        have hae : (TauCeti.W1p.value wv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
            invDefStrain hlam (u (φ n)) := by
          dsimp [wv]; rw [TauCeti.Wkp.value_derivW1pL]
          exact gradient_lowerOrder_ae_eq_invDefStrain hlam (u (φ n))
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae,
          Measure.ae_ne volume lam] with t ht hne htIoc
        rw [uIoc_of_le hlam.le] at htIoc
        rw [ht ⟨htIoc.1, lt_of_le_of_ne htIoc.2 hne⟩]
      have hRHS : (∫ t, (θ : ℝ → ℝ) t • (TauCeti.W1p.gradient wv : ℝ → ℝ) t) =
          innerSL ℝ θ_lp (curvLp hlam (u (φ n))) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 lam) fun t ht ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hθ_supp hm)] ]
        change _ = ⟪θ_lp, curvLp hlam (u (φ n))⟫_ℝ
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        have hgrad : (TauCeti.W1p.gradient wv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
            invDefCurv (u (φ n)) := by
          dsimp [wv]; rw [funext (invDefCurv_def (u (φ n)))]
          exact TauCeti.Wkp.gradient_derivW1pL_ae (u (φ n))
        filter_upwards [hgrad, hθ_memLp.coeFn_toLp,
          curvLp_ae_eq_invDefCurv hlam (u (φ n))] with t ht1 ht2 ht3
        rw [ht1, ht2, ht3, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          mul_comm]
      rw [hLHS, hRHS] at hweak
      exact hweak
    have hLHS_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..lam,
        lineDeriv ℝ (θ : ℝ → ℝ) t 1 • invDefStrain hlam (u (φ n)) t) atTop
        (𝓝 (∫ t in (0 : ℝ)..lam, lineDeriv ℝ (θ : ℝ → ℝ) t 1 • u₁ t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
        hdθ_cont.continuousOn
      have hK_pos : 0 < |K| * lam + 1 := by positivity
      rw [Metric.tendstoUniformlyOn_iff] at hu₁_unif
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hu₁_unif (ε / (|K| * lam + 1)) (div_pos hε hK_pos))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hi1 : IntervalIntegrable (fun t ↦ lineDeriv ℝ (θ : ℝ → ℝ) t 1 •
          invDefStrain hlam (u (φ n)) t) volume 0 lam :=
        (by simp only [hld_eq, smul_eq_mul]
            exact (hdθ_cont.mul (continuous_invDefStrain hlam (u (φ n)))).intervalIntegrable 0 lam)
      have hi2 : IntervalIntegrable (fun t ↦ lineDeriv ℝ (θ : ℝ → ℝ) t 1 • u₁ t) volume 0 lam :=
        (by simp only [hld_eq, smul_eq_mul]
            exact (hdθ_cont.mul hu₁_cont).intervalIntegrable 0 lam)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
      have hnorm : ‖∫ t in (0 : ℝ)..lam, (lineDeriv ℝ (θ : ℝ → ℝ) t 1 •
            invDefStrain hlam (u (φ n)) t - lineDeriv ℝ (θ : ℝ → ℝ) t 1 • u₁ t)‖ ≤
          (|K| * (ε / (|K| * lam + 1))) * |lam - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le hlam.le] at ht
        have htIcc : t ∈ Icc 0 lam := Ioc_subset_Icc_self ht
        rw [smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, hld_eq]
        have h1 : ‖deriv (θ : ℝ → ℝ) t‖ ≤ |K| := (hK t htIcc).trans (le_abs_self K)
        have h2 : ‖invDefStrain hlam (u (φ n)) t - u₁ t‖ ≤ ε / (|K| * lam + 1) := by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact (Real.dist_eq _ _ ▸ hN n hn t htIcc).le
        exact mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hlam] at hnorm
      have hlt : |K| * (ε / (|K| * lam + 1)) * lam < ε := by
        calc |K| * (ε / (|K| * lam + 1)) * lam
            = ε * ((|K| * lam) / (|K| * lam + 1)) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one hK_pos).2 (by linarith)) hε
          _ = ε := mul_one _
      linarith
    have hRHS_lim : Tendsto (fun n ↦ -innerSL ℝ θ_lp (curvLp hlam (u (φ n)))) atTop
        (𝓝 (-∫ t in (0 : ℝ)..lam, (θ : ℝ → ℝ) t • g t)) := by
      have hw := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hφ_weak)
        (innerSL ℝ θ_lp)).neg
      have heq_lim : innerSL ℝ θ_lp g₂ = ∫ t in (0 : ℝ)..lam, (θ : ℝ → ℝ) t • g t := by
        change ⟪θ_lp, g₂⟫_ℝ = _
        rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hlam.le,
          integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hθ_memLp.coeFn_toLp, hg_ae] with t ht1 ht2
        rw [ht1, ht2, RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul, mul_comm]
      rwa [heq_lim] at hw
    exact tendsto_nhds_unique (hLHS_lim.congr' (Eventually.of_forall fun n ↦ htest_n n)) hRHS_lim
  obtain ⟨w, hw_val, hw_str, hw_curv⟩ := exists_barH2_of_weakDerivs_Ioo hlam
    hu₀_cont.continuousOn hu₁_cont.continuousOn hg_memLp (fun t _ ↦ hu₀_deriv t) hd₂_test
  have hcurv_eq : curvLp hlam w = g₂ := by
    refine Lp.ext ?_
    exact (curvLp_ae_eq_invDefCurv hlam w).trans (hw_curv.trans hg_ae)
  refine ⟨w, φ, hφ_mono, hcurv_eq ▸ hφ_weak, ?_, ?_⟩
  · exact hu₀_unif.congr_right fun y hy ↦ (hw_val y hy).symm
  · exact hu₁_unif.congr_right fun y hy ↦ (hw_str y hy).symm

private lemma eventually_sub_le_secondVariation {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) (h : BarH2 lam)
    {u : ℕ → BarH2 lam} {w : BarH2 lam}
    (hcurv_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (curvLp hlam (u n))) atTop
      (𝓝 (toWeakSpace ℝ _ (curvLp hlam w))))
    (hstrain_unif : TendstoUniformlyOn (fun n ↦ invDefStrain hlam (u n))
      (invDefStrain hlam w) atTop (Icc 0 lam)) :
    ∀ δ > 0, ∀ᶠ n in atTop,
      secondVariation ε W_star hlam h w - δ ≤ secondVariation ε W_star hlam h (u n) := by
  let a : ℕ → ℝ := fun n ↦ ε ^ 2 * ‖curvLp hlam (u n)‖ ^ 2
  let A : ℝ := ε ^ 2 * ‖curvLp hlam w‖ ^ 2
  let b : ℕ → ℝ := fun n ↦ ∫ y in (0 : ℝ)..lam,
    invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam (u n) y ^ 2
  let B : ℝ := ∫ y in (0 : ℝ)..lam,
    invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam w y ^ 2
  have hsplit : ∀ v : BarH2 lam, secondVariation ε W_star hlam h v =
      ε ^ 2 * ‖curvLp hlam v‖ ^ 2 +
        ∫ y in (0 : ℝ)..lam,
          invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam v y ^ 2 := fun v ↦ by
    have hi1 : IntervalIntegrable (fun y ↦ ε ^ 2 * invDefCurv v y ^ 2) volume 0 lam :=
      (intervalIntegrable_invDefCurv_sq hlam v).const_mul (ε ^ 2)
    have hi2 : IntervalIntegrable
        (fun y ↦ invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam v y ^ 2)
        volume 0 lam :=
      (((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
        ((continuous_invDefStrain hlam v).pow 2)).intervalIntegrable 0 lam
    rw [secondVariation_def, norm_curvLp_sq_eq hlam v, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul]
  have hb_lim : Tendsto b atTop (𝓝 B) := by
    obtain ⟨M_mod, hM_mod⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
      ((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).continuousOn
    obtain ⟨M_w, hM_w⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
      (continuous_invDefStrain hlam w).continuousOn
    let K_b : ℝ := |M_mod| * (2 * |M_w| + 1) * lam + 1
    have hKb_pos : 0 < K_b := by positivity
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rw [Metric.tendstoUniformlyOn_iff] at hstrain_unif
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hstrain_unif (min 1 (δ / K_b))
      (lt_min zero_lt_one (div_pos hδ hKb_pos)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hi_n : IntervalIntegrable (fun y ↦
        invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam (u n) y ^ 2) volume 0 lam :=
      (((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
        ((continuous_invDefStrain hlam (u n)).pow 2)).intervalIntegrable 0 lam
    have hi_w : IntervalIntegrable (fun y ↦
        invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam w y ^ 2) volume 0 lam :=
      (((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
        ((continuous_invDefStrain hlam w).pow 2)).intervalIntegrable 0 lam
    rw [Real.dist_eq, show b n - B = ∫ y in (0 : ℝ)..lam,
        invModulus W_star (invDefStrain hlam h y) *
          (invDefStrain hlam (u n) y ^ 2 - invDefStrain hlam w y ^ 2) by
      dsimp [b, B]; rw [← intervalIntegral.integral_sub hi_n hi_w]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring]
    have hnorm : ‖∫ y in (0 : ℝ)..lam,
        invModulus W_star (invDefStrain hlam h y) *
          (invDefStrain hlam (u n) y ^ 2 - invDefStrain hlam w y ^ 2)‖ ≤
        (|M_mod| * (2 * |M_w| + 1) * (δ / K_b)) * |lam - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le hlam.le] at hy
      have hyIcc : y ∈ Icc 0 lam := Ioc_subset_Icc_self hy
      have hd := Real.dist_eq (invDefStrain hlam w y) (invDefStrain hlam (u n) y) ▸ hN n hn y hyIcc
      have hd1 : |invDefStrain hlam (u n) y - invDefStrain hlam w y| ≤ 1 := by
        rw [abs_sub_comm]; exact hd.le.trans (min_le_left _ _)
      have hd2 : |invDefStrain hlam (u n) y - invDefStrain hlam w y| ≤ δ / K_b := by
        rw [abs_sub_comm]; exact hd.le.trans (min_le_right _ _)
      have hw_le : |invDefStrain hlam w y| ≤ |M_w| := (hM_w y hyIcc).trans (le_abs_self M_w)
      have hsum_le : |invDefStrain hlam (u n) y + invDefStrain hlam w y| ≤ 2 * |M_w| + 1 := by
        calc |invDefStrain hlam (u n) y + invDefStrain hlam w y|
            = |(invDefStrain hlam (u n) y - invDefStrain hlam w y) +
                2 * invDefStrain hlam w y| := by ring_nf
          _ ≤ |invDefStrain hlam (u n) y - invDefStrain hlam w y| +
                |2 * invDefStrain hlam w y| := abs_add_le _ _
          _ ≤ 1 + 2 * |invDefStrain hlam w y| := by
              gcongr; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * |M_w| + 1 := by linarith
      have hm_le : |invModulus W_star (invDefStrain hlam h y)| ≤ |M_mod| :=
        (hM_mod y hyIcc).trans (le_abs_self M_mod)
      rw [Real.norm_eq_abs, abs_mul,
        show invDefStrain hlam (u n) y ^ 2 - invDefStrain hlam w y ^ 2 =
          (invDefStrain hlam (u n) y + invDefStrain hlam w y) *
            (invDefStrain hlam (u n) y - invDefStrain hlam w y) by ring, abs_mul]
      calc |invModulus W_star (invDefStrain hlam h y)| *
            (|invDefStrain hlam (u n) y + invDefStrain hlam w y| *
              |invDefStrain hlam (u n) y - invDefStrain hlam w y|)
          ≤ |M_mod| * ((2 * |M_w| + 1) * (δ / K_b)) :=
            mul_le_mul hm_le (mul_le_mul hsum_le hd2 (abs_nonneg _) (by positivity))
              (by positivity) (abs_nonneg _)
        _ = |M_mod| * (2 * |M_w| + 1) * (δ / K_b) := by ring
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hlam] at hnorm
    have hlt : |M_mod| * (2 * |M_w| + 1) * (δ / K_b) * lam < δ := by
      calc |M_mod| * (2 * |M_w| + 1) * (δ / K_b) * lam
          = δ * ((|M_mod| * (2 * |M_w| + 1) * lam) / K_b) := by ring
        _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hKb_pos).2 (by dsimp [K_b]; linarith)) hδ
        _ = δ := mul_one _
    linarith
  have ha_liminf : ‖curvLp hlam w‖ ^ 2 ≤ liminf (fun n ↦ ‖curvLp hlam (u n)‖ ^ 2) atTop := by
    simpa only [Real.rpow_two] using
      TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (p := 2) (by norm_num) hcurv_weak
  intro δ hδ
  have ha_ev : ∀ᶠ n in atTop, A - δ / 2 ≤ a n := by
    rcases eq_or_ne ε 0 with rfl | hε
    · exact Eventually.of_forall fun n ↦ by dsimp [A, a]; linarith
    · have hε2 : 0 < ε ^ 2 := sq_pos_iff.2 hε
      have hlt : ‖curvLp hlam w‖ ^ 2 - δ / (2 * ε ^ 2) <
          liminf (fun n ↦ ‖curvLp hlam (u n)‖ ^ 2) atTop :=
        (sub_lt_self _ (div_pos hδ (by positivity))).trans_le ha_liminf
      filter_upwards [eventually_lt_of_lt_liminf hlt
        ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ sq_nonneg _)⟩] with n hn
      dsimp [A, a]
      have h1 := mul_le_mul_of_nonneg_left hn.le hε2.le
      rw [mul_sub] at h1
      have hcalc : ε ^ 2 * (δ / (2 * ε ^ 2)) = δ / 2 := by field_simp [hε]
      linarith
  have hb_ev : ∀ᶠ n in atTop, B - δ / 2 ≤ b n := by
    filter_upwards [eventually_atTop.2 (Metric.tendsto_atTop.1 hb_lim (δ / 2) (half_pos hδ))] with
      n hn
    rw [Real.dist_eq, abs_lt] at hn
    linarith
  filter_upwards [ha_ev, hb_ev] with n hna hnb
  rw [hsplit w, hsplit (u n)]
  dsimp [A, a, B, b] at hna hnb ⊢
  linarith

/-- **Sequential weak lower semicontinuity of `secondVariation`**: under weak convergence of
curvatures in `L²(0, lam)` and uniform convergence of strains on `[0, lam]`, `secondVariation` is
lower semicontinuous along the sequence. -/
theorem secondVariation_le_liminf_of_tendsto_compact {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) (h : BarH2 lam)
    {u : ℕ → BarH2 lam} {w : BarH2 lam}
    (hcurv_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (curvLp hlam (u n))) atTop
      (𝓝 (toWeakSpace ℝ _ (curvLp hlam w))))
    (hstrain_unif : TendstoUniformlyOn (fun n ↦ invDefStrain hlam (u n))
      (invDefStrain hlam w) atTop (Icc 0 lam))
    (hbdd : ∃ C, ∀ n, ‖curvLp hlam (u n)‖ ≤ C) :
    secondVariation ε W_star hlam h w ≤
      Filter.liminf (fun n ↦ secondVariation ε W_star hlam h (u n)) atTop := by
  obtain ⟨C, hC⟩ := hbdd
  let C₀ : ℝ := max C 0
  obtain ⟨M_mod, hM_mod⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
    ((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).continuousOn
  obtain ⟨M_w, hM_w⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
    (continuous_invDefStrain hlam w).continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at hstrain_unif
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hstrain_unif 1 zero_lt_one)
  let K_top : ℝ := ε ^ 2 * C₀ ^ 2 + lam * |M_mod| * (|M_w| + 1) ^ 2
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ secondVariation ε W_star hlam h (u n)) := by
    refine Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := K_top) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hi1 : IntervalIntegrable (fun y ↦ ε ^ 2 * invDefCurv (u n) y ^ 2) volume 0 lam :=
      (intervalIntegrable_invDefCurv_sq hlam (u n)).const_mul (ε ^ 2)
    have hi2 : IntervalIntegrable
        (fun y ↦ invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam (u n) y ^ 2)
        volume 0 lam :=
      (((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
        ((continuous_invDefStrain hlam (u n)).pow 2)).intervalIntegrable 0 lam
    rw [secondVariation_def, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, ← norm_curvLp_sq_eq hlam (u n)]
    have h1 : ε ^ 2 * ‖curvLp hlam (u n)‖ ^ 2 ≤ ε ^ 2 * C₀ ^ 2 := by
      gcongr
      exact (hC n).trans (le_max_left C 0)
    have h2 : ∫ y in (0 : ℝ)..lam,
        invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam (u n) y ^ 2 ≤
        lam * |M_mod| * (|M_w| + 1) ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hlam.le hi2
        (intervalIntegrable_const (μ := volume) (c := |M_mod| * (|M_w| + 1) ^ 2)) fun y hy ↦ by
          have hd := Real.dist_eq (invDefStrain hlam w y) (invDefStrain hlam (u n) y) ▸
            hN n hn y hy
          have hun_le : |invDefStrain hlam (u n) y| ≤ |M_w| + 1 := by
            have h1' : |invDefStrain hlam (u n) y - invDefStrain hlam w y| ≤ 1 := by
              rw [abs_sub_comm]; exact hd.le
            have h2' : |invDefStrain hlam w y| ≤ |M_w| := (hM_w y hy).trans (le_abs_self M_w)
            linarith [(abs_sub_abs_le_abs_sub (invDefStrain hlam (u n) y)
              (invDefStrain hlam w y)).trans h1']
          calc invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam (u n) y ^ 2
              ≤ |invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam (u n) y ^ 2| :=
                le_abs_self _
            _ = |invModulus W_star (invDefStrain hlam h y)| *
                  |invDefStrain hlam (u n) y| ^ 2 := by rw [abs_mul, abs_pow]
            _ ≤ |M_mod| * (|M_w| + 1) ^ 2 :=
                mul_le_mul ((hM_mod y hy).trans (le_abs_self M_mod))
                  (pow_le_pow_left₀ (abs_nonneg _) hun_le 2) (sq_nonneg _) (abs_nonneg _)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      exact hm.trans_eq (by ring)
    dsimp [K_top]; linarith
  have hev := eventually_sub_le_secondVariation (ε := ε) hWs hlam h hcurv_weak
    (Metric.tendstoUniformlyOn_iff.2 hstrain_unif)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hle := le_liminf_of_le hcobdd (hev δ hδ)
  linarith

/-- Nonpositivity passes to the limit along a compactly convergent sequence whose second
variations eventually stay bounded above by any `δ > 0`. -/
theorem secondVariation_le_of_tendsto_compact_le {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) (h : BarH2 lam)
    {u : ℕ → BarH2 lam} {w : BarH2 lam}
    (hcurv_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (curvLp hlam (u n))) atTop
      (𝓝 (toWeakSpace ℝ _ (curvLp hlam w))))
    (hstrain_unif : TendstoUniformlyOn (fun n ↦ invDefStrain hlam (u n))
      (invDefStrain hlam w) atTop (Icc 0 lam))
    (hle : ∀ δ > 0, ∀ᶠ n in atTop, secondVariation ε W_star hlam h (u n) ≤ δ) :
    secondVariation ε W_star hlam h w ≤ 0 := by
  have hev := eventually_sub_le_secondVariation (ε := ε) hWs hlam h hcurv_weak hstrain_unif
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨n, hn1, hn2⟩ := ((hev (δ / 2) (half_pos hδ)).and (hle (δ / 2) (half_pos hδ))).exists
  linarith

end SobolevCompactness

end Papers.arxiv_2512_04479

end
