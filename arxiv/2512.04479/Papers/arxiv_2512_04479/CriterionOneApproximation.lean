module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.HardyApproximation

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Hardy-Cutoff Strain Approximation for Criterion 1

Density of test variations whose strain vanishes on an open neighborhood of the broken set
$\mathcal{B}_h$ inside the strain-vanishing test variation space of Criterion 1, under standard
Lean axioms.

## Main results

* `Papers.arxiv_2512_04479.exists_supported_strain_goodSet_approx`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4, Theorem 4.1: density of variations with strain vanishing on an
    open neighborhood of $\mathcal{B}_h$ (`exists_supported_strain_goodSet_approx`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section CriterionOneApproximation

variable {lam : ℝ}

private lemma sq_sub_le_two_mul (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma setIntegral_le_two_mul_add {s : Set ℝ} {f g h : ℝ → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume)
    (hh : IntegrableOn h s volume) (hle : ∀ y, f y ≤ 2 * g y + 2 * h y) :
    ∫ y in s, f y ≤ 2 * (∫ y in s, g y) + 2 * (∫ y in s, h y) := by
  have h1 := MeasureTheory.setIntegral_mono_ae hf ((hg.const_mul 2).add (hh.const_mul 2))
    (Eventually.of_forall hle)
  have h2 : ∫ x in s, ((fun x ↦ 2 * g x) + fun x ↦ 2 * h x) x =
      2 * (∫ y in s, g y) + 2 * (∫ y in s, h y) := by
    dsimp only [Pi.add_apply]
    rw [MeasureTheory.integral_add (hg.const_mul 2) (hh.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  exact h1.trans_eq h2

/-- **Density of `goodSet`-strain-supported test variations (Criterion 1)**: every
`η ∈ testSubmodule hlam` satisfying `η' = 0` on `brokenSet hlam h` (without assuming `η = 0` on
`brokenSet hlam h`) can be approximated in `BarH2 lam` by `φ ∈ testSubmodule hlam` whose strain
`invDefStrain hlam φ` vanishes identically on an open neighborhood of `brokenSet hlam h`. -/
theorem exists_supported_strain_goodSet_approx (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {η : BarH2 lam} (hη : η ∈ testSubmodule hlam)
    (hη' : ∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ φ ∈ testSubmodule hlam,
      ‖φ - η‖ ≤ γ ∧
      ∃ U_B : Set ℝ, IsOpen U_B ∧ brokenSet hlam h ⊆ U_B ∧
        ∀ y ∈ U_B ∩ Icc 0 lam, invDefStrain hlam φ y = 0 := by
  classical
  rcases (brokenSet hlam h).eq_empty_or_nonempty with hemp | _
  · exact ⟨η, hη, by simpa using hγ.le, ∅, isOpen_empty, hemp.subset, by simp⟩
  let C_P : ℝ := 2 * lam + 2 * lam ^ 2 + 1
  have hCP_pos : 0 < C_P := by dsimp [C_P]; positivity
  let τ : ℝ := γ / (2 * C_P)
  have hτ_pos : 0 < τ := div_pos hγ (by positivity)
  obtain ⟨bump, hb_smooth, _, _, _, hb_good, hb_int⟩ := exists_goodSet_unit_bump hlam hh
  have hb_c1 : ContDiff ℝ 1 bump := hb_smooth.of_le (by simp)
  have hdb_cont : Continuous (deriv bump) := hb_c1.continuous_deriv le_rfl
  let B_int : ℝ := ∫ y in (0 : ℝ)..lam, deriv bump y ^ 2
  have hB_nn : 0 ≤ B_int := intervalIntegral.integral_nonneg hlam.le fun _ _ ↦ sq_nonneg _
  let K_b : ℝ := 2 * lam * B_int + 1
  have hKb_pos : 0 < K_b := by dsimp [K_b]; positivity
  let τ₁_sq : ℝ := τ ^ 2 / (4 * K_b)
  have hτ₁_sq_pos : 0 < τ₁_sq := div_pos (sq_pos_of_pos hτ_pos) (by positivity)
  let u : ℝ → ℝ := invDefStrain hlam η
  let u' : ℝ → ℝ := invDefCurv η
  have hcurv_int : IntegrableOn (fun y ↦ u' y ^ 2) (Ioo 0 lam) volume :=
    (memLp_invDefCurv η).integrable_sq
  have hstr_int : IntegrableOn (fun y ↦ u y ^ 2) (Ioo 0 lam) volume :=
    ((continuous_invDefStrain hlam η).pow 2).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hdens_int : IntegrableOn (fun y ↦ u' y ^ 2 + u y ^ 2) (Ioo 0 lam) volume :=
    hcurv_int.add hstr_int
  obtain ⟨m, a, b, K_set, hab, hsub_ab, ha_end, hb_end, hdisj, _, hKk_sub, htail_bound⟩ :=
    exists_goodSet_compact_exhaustion hlam hh hdens_int (half_pos (half_pos hτ₁_sq_pos))
  have hcurv_B : u' =ᵐ[volume.restrict (Ioo 0 lam ∩ brokenSet hlam h)] 0 :=
    ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam η (isClosed_brokenSet hlam h) hη'
  have hτ₁_le : τ₁_sq ≤ τ ^ 2 / 4 := by
    refine div_le_div_of_nonneg_left (sq_nonneg τ) (by positivity) ?_
    dsimp [K_b]; nlinarith
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hKk_empty : K_set = ∅ := eq_empty_of_subset_empty fun y hy ↦ by
      obtain ⟨i, _⟩ := mem_iUnion.1 (hKk_sub hy); exact Fin.elim0 (hm0 ▸ i)
    have htot : ∫ y in Ioo 0 lam, u' y ^ 2 ≤ τ ^ 2 / 4 := by
      have hsplit : ∫ y in Ioo 0 lam, u' y ^ 2 =
          (∫ y in Ioo 0 lam ∩ brokenSet hlam h, u' y ^ 2) +
            ∫ y in Ioo 0 lam \ brokenSet hlam h, u' y ^ 2 := by
        conv_lhs => rw [← inter_union_sdiff (Ioo 0 lam) (brokenSet hlam h)]
        exact MeasureTheory.setIntegral_union disjoint_inf_sdiff
          (measurableSet_Ioo.diff (measurableSet_brokenSet hlam h))
          (hcurv_int.mono_set inter_subset_left) (hcurv_int.mono_set sdiff_subset)
      have h0_B : ∫ y in Ioo 0 lam ∩ brokenSet hlam h, u' y ^ 2 = 0 := by
        rw [MeasureTheory.integral_congr_ae (show (fun y ↦ u' y ^ 2) =ᵐ[
          volume.restrict (Ioo 0 lam ∩ brokenSet hlam h)] 0 from
          hcurv_B.mono fun y hy ↦ by simp [hy])]; simp
      have hdiff : (Ioo 0 lam \ brokenSet hlam h) \ K_set = Ioo 0 lam \ brokenSet hlam h := by
        simp [hKk_empty]
      have hmono : ∫ y in Ioo 0 lam \ brokenSet hlam h, u' y ^ 2 ≤
          ∫ y in Ioo 0 lam \ brokenSet hlam h, (u' y ^ 2 + u y ^ 2) :=
        MeasureTheory.setIntegral_mono_on (hcurv_int.mono_set sdiff_subset)
          (hdens_int.mono_set sdiff_subset)
          (measurableSet_Ioo.diff (measurableSet_brokenSet hlam h))
          fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)
      have htail' := hdiff ▸ htail_bound
      linarith
    refine ⟨0, Submodule.zero_mem _, ?_, univ, isOpen_univ, subset_univ _, fun _ _ ↦ by simp⟩
    rw [zero_sub, norm_neg]
    have hsq := (poincare_barH2_test hlam hη).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htot) hCP_pos.le)
    rw [show τ ^ 2 / 4 = (τ / 2) ^ 2 by ring, Real.sqrt_sq (half_pos hτ_pos).le] at hsq
    have hhalf : C_P * (τ / 2) = γ / 4 := by dsimp [τ]; field_simp [hCP_pos.ne']; ring
    dsimp [C_P] at hsq hhalf; linarith
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm_pos)
  let d_min : ℝ := (Finset.univ : Finset (Fin m)).inf' hne_fin fun i ↦ (b i - a i) / 5
  have hd_min_pos : 0 < d_min := (Finset.lt_inf'_iff hne_fin).2 fun i _ ↦ by linarith [hab i]
  let g_ind : ℝ → ℝ := (Ioo 0 lam).indicator fun y ↦ u' y ^ 2
  have hg_int : Integrable g_ind volume := (integrable_indicator_iff measurableSet_Ioo).2 hcurv_int
  have hcollar_tendsto : ∀ i : Fin m,
      Tendsto (fun δ : ℝ ↦ (∫ t in a i..a i + δ, u' t ^ 2) +
        (∫ t in b i - δ..b i, u' t ^ 2)) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    have hL : Tendsto (fun δ : ℝ ↦ ∫ t in a i..a i + δ, u' t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun x ↦ ∫ t in a i..x, g_ind t) (𝓝 (a i)) (𝓝 0) := by
        simpa using (intervalIntegral.continuous_primitive
          (fun _ _ ↦ hg_int.intervalIntegrable) (a i)).tendsto (a i)
      have ht : Tendsto (fun δ : ℝ ↦ a i + δ) (𝓝[>] 0) (𝓝 (a i)) := by
        simpa using ((tendsto_const_nhds (x := a i)).add
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      refine (hc.comp ht).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hab i))] with δ hδ
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (a i + δ)] with t ht htu
      rw [uIoc_of_le (by linarith [hδ.1])] at htu
      have htIoo : t ∈ Ioo (a i) (b i) :=
        ⟨htu.1, (lt_of_le_of_ne htu.2 ht).trans (by linarith [hδ.2])⟩
      exact indicator_of_mem (hsub_ab i htIoo).1 _
    have hR : Tendsto (fun δ : ℝ ↦ ∫ t in b i - δ..b i, u' t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun x ↦ ∫ t in b i..x, g_ind t) (𝓝 (b i)) (𝓝 0) := by
        simpa using (intervalIntegral.continuous_primitive
          (fun _ _ ↦ hg_int.intervalIntegrable) (b i)).tendsto (b i)
      have ht : Tendsto (fun δ : ℝ ↦ b i - δ) (𝓝[>] 0) (𝓝 (b i)) := by
        simpa using ((tendsto_const_nhds (x := b i)).sub
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hneg : Tendsto (fun δ : ℝ ↦ -∫ t in b i..b i - δ, g_ind t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hc.comp ht).neg
      refine hneg.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hab i))] with δ hδ
      rw [← intervalIntegral.integral_symm]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (b i)] with t ht htu
      rw [uIoc_of_le (by linarith [hδ.1])] at htu
      have htIoo : t ∈ Ioo (a i) (b i) :=
        ⟨(by linarith [hδ.2] : a i < b i - δ).trans htu.1, lt_of_le_of_ne htu.2 ht⟩
      exact indicator_of_mem (hsub_ab i htIoo).1 _
    simpa only [add_zero] using hL.add hR
  obtain ⟨r_c, hr_c, hball_c⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hcollar_tendsto i)
    (τ₁_sq / 136) (by positivity)
  let δ : ℝ := min 1 (min (d_min / 2) (r_c / 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hd_min_pos) (half_pos hr_c))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_lt : δ < d_min :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hd_min_pos)
  have hδ_sum : ∑ i : Fin m, ((∫ t in a i..a i + δ, u' t ^ 2) +
      (∫ t in b i - δ..b i, u' t ^ 2)) < τ₁_sq / 136 := by
    have hd := hball_c hδ_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_c))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ add_nonneg
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _))] at hd
    exact hd
  let sL : Fin m → ℝ → ℝ := fun i y ↦ (y - (a i + δ / 2)) / (δ / 2)
  let sR : Fin m → ℝ → ℝ := fun i y ↦ ((b i - δ / 2) - y) / (δ / 2)
  let cutL : Fin m → ℝ → ℝ := fun i y ↦ if a i ∈ brokenSet hlam h then quinticStep (sL i y) else 1
  let cutL' : Fin m → ℝ → ℝ := fun i y ↦
    if a i ∈ brokenSet hlam h then (δ / 2)⁻¹ * quinticStepDeriv (sL i y) else 0
  let cutR : Fin m → ℝ → ℝ := fun i y ↦ if b i ∈ brokenSet hlam h then quinticStep (sR i y) else 1
  let cutR' : Fin m → ℝ → ℝ := fun i y ↦
    if b i ∈ brokenSet hlam h then -(δ / 2)⁻¹ * quinticStepDeriv (sR i y) else 0
  let c : Fin m → ℝ → ℝ := fun i y ↦ cutL i y * cutR i y
  let c' : Fin m → ℝ → ℝ := fun i y ↦ cutL' i y * cutR i y + cutL i y * cutR' i y
  have hcut_d : ∀ i y, HasDerivAt (cutL i) (cutL' i y) y ∧
      HasDerivAt (cutR i) (cutR' i y) y := fun i y ↦ by
    have hsL : HasDerivAt (sL i) (δ / 2)⁻¹ y := by
      simpa [sL, div_eq_mul_inv] using ((hasDerivAt_id y).sub_const (a i + δ / 2)).div_const (δ / 2)
    have hsR : HasDerivAt (sR i) (-(δ / 2)⁻¹) y := by
      simpa [sR, div_eq_mul_inv] using
        ((hasDerivAt_id y).const_sub (b i - δ / 2)).div_const (δ / 2)
    refine ⟨?_, ?_⟩
    · dsimp [cutL, cutL']
      split_ifs <;> [exact ((hasDerivAt_quinticStep _).comp y hsL).congr_deriv (by ring);
        exact hasDerivAt_const y 1]
    · dsimp [cutR, cutR']
      split_ifs <;> [exact ((hasDerivAt_quinticStep _).comp y hsR).congr_deriv (by ring);
        exact hasDerivAt_const y 1]
  have hc_d1 : ∀ i y, HasDerivAt (c i) (c' i y) y := fun i y ↦ (hcut_d i y).1.mul (hcut_d i y).2
  have hc_cont : ∀ i, Continuous (c i) ∧ Continuous (c' i) := fun i ↦ by
    have hc_at : ∀ {f f' : ℝ → ℝ}, (∀ y, HasDerivAt f (f' y) y) → Continuous f :=
      fun hd ↦ continuous_iff_continuousAt.2 fun y ↦ (hd y).continuousAt
    have hL0 := hc_at fun y ↦ (hcut_d i y).1; have hR0 := hc_at fun y ↦ (hcut_d i y).2
    have hL1 : Continuous (cutL' i) := by
      dsimp [cutL', sL]; split_ifs
      · exact continuous_const.mul (continuous_quinticStepDeriv.comp (by fun_prop))
      · exact continuous_const
    have hR1 : Continuous (cutR' i) := by
      dsimp [cutR', sR]; split_ifs
      · exact continuous_const.mul (continuous_quinticStepDeriv.comp (by fun_prop))
      · exact continuous_const
    exact ⟨hc_at (hc_d1 i), (hL1.mul hR0).add (hL0.mul hR1)⟩
  let χ : ℝ → ℝ := fun y ↦ ∑ i : Fin m, c i y
  let χ' : ℝ → ℝ := fun y ↦ ∑ i : Fin m, c' i y
  have hχ_deriv : ∀ y, HasDerivAt χ (χ' y) y := fun y ↦
    HasDerivAt.fun_sum fun i _ ↦ hc_d1 i y
  have hχ_cont : Continuous χ := continuous_iff_continuousAt.2 fun y ↦ (hχ_deriv y).continuousAt
  have hχ'_cont : Continuous χ' := by
    change Continuous fun y ↦ ∑ i ∈ (Finset.univ : Finset (Fin m)), c' i y
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hc_cont a).2.add ih
  have hbdy_zero : ∀ i,
      (a i ∈ brokenSet hlam h → ∀ y ≤ a i + δ / 2, c i y = 0 ∧ c' i y = 0) ∧
      (b i ∈ brokenSet hlam h → ∀ y ≥ b i - δ / 2, c i y = 0 ∧ c' i y = 0) := fun i ↦ by
    refine ⟨fun haB y hy ↦ ?_, fun hbB y hy ↦ ?_⟩
    · have hle : sL i y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ_pos).le
      have h1 : cutL i y = 0 := by
        dsimp [cutL]; split_ifs; exact quinticStep_eq_zero_of_le_zero hle
      have h2 : cutL' i y = 0 := by
        dsimp [cutL']; split_ifs; rw [quinticStepDeriv_eq_zero_of_le_zero hle, mul_zero]
      exact ⟨by simp [c, h1], by simp [c', h1, h2]⟩
    · have hle : sR i y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ_pos).le
      have h1 : cutR i y = 0 := by
        dsimp [cutR]; split_ifs; exact quinticStep_eq_zero_of_le_zero hle
      have h2 : cutR' i y = 0 := by
        dsimp [cutR']; split_ifs; rw [quinticStepDeriv_eq_zero_of_le_zero hle, mul_zero]
      exact ⟨by simp [c, h1], by simp [c', h1, h2]⟩
  have hcomp_zero_out : ∀ {i : Fin m} {y : ℝ}, y ∈ Ioo 0 lam → y ∉ Ioo (a i) (b i) →
      c i y = 0 ∧ c' i y = 0 := fun {i y} hyIoo hnot ↦ by
    rw [mem_Ioo, not_and_or] at hnot
    rcases hnot with hle | hge
    · have ha_ne : a i ≠ 0 := by linarith [hyIoo.1]
      exact (hbdy_zero i).1 ((ha_end i).resolve_left ha_ne) y (by linarith)
    · have hb_ne : b i ≠ lam := by linarith [hyIoo.2]
      exact (hbdy_zero i).2 ((hb_end i).resolve_left hb_ne) y (by linarith)
  let G_int : Set ℝ := ⋃ i : Fin m, Ioo (a i) (b i)
  have hχ_out : ∀ y ∈ Ioo 0 lam, y ∉ G_int → χ y = 0 ∧ χ' y = 0 := fun y hyIoo hyG ↦ by
    have hi0 : ∀ i : Fin m, c i y = 0 ∧ c' i y = 0 := fun i ↦
      hcomp_zero_out hyIoo fun hm ↦ hyG (mem_iUnion.2 ⟨i, hm⟩)
    exact ⟨Finset.sum_eq_zero fun i _ ↦ (hi0 i).1, Finset.sum_eq_zero fun i _ ↦ (hi0 i).2⟩
  have hχ_in : ∀ i : Fin m, ∀ y ∈ Ioo (a i) (b i), χ y = c i y ∧ χ' y = c' i y := fun i y hyI ↦ by
    have h0 : ∀ j ≠ i, c j y = 0 ∧ c' j y = 0 := fun j hji ↦
      hcomp_zero_out (hsub_ab i hyI).1 (Set.disjoint_left.1 (hdisj hji.symm) hyI)
    refine ⟨Finset.sum_eq_single i (fun j _ hji ↦ (h0 j hji).1)
      (fun hm ↦ absurd (Finset.mem_univ i) hm),
      Finset.sum_eq_single i (fun j _ hji ↦ (h0 j hji).2) (fun hm ↦ absurd (Finset.mem_univ i) hm)⟩
  let J : Fin m → Set ℝ := fun i ↦
    Icc (if a i ∈ brokenSet hlam h then a i + δ / 2 else a i)
      (if b i ∈ brokenSet hlam h then b i - δ / 2 else b i)
  let U_cut : Set ℝ := (⋃ i : Fin m, J i)ᶜ
  have hUcut_open : IsOpen U_cut := (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc).isOpen_compl
  have hB_sub_Ucut : brokenSet hlam h ⊆ U_cut := fun y hyB hm ↦ by
    obtain ⟨i, hyJ⟩ := mem_iUnion.1 hm; dsimp [J] at hyJ
    have hlt_a : a i < y := by
      by_cases haB : a i ∈ brokenSet hlam h
      · linarith [show a i + δ / 2 ≤ y by simpa [haB] using hyJ.1]
      · exact lt_of_le_of_ne (by simpa [haB] using hyJ.1) fun h0 ↦ haB (h0 ▸ hyB)
    have hlt_b : y < b i := by
      by_cases hbB : b i ∈ brokenSet hlam h
      · linarith [show y ≤ b i - δ / 2 by simpa [hbB] using hyJ.2]
      · exact lt_of_le_of_ne (by simpa [hbB] using hyJ.2) fun h0 ↦ hbB (h0.symm ▸ hyB)
    exact (hsub_ab i ⟨hlt_a, hlt_b⟩).2 hyB
  let U_B : Set ℝ := U_cut ∩ (tsupport bump)ᶜ
  have hUB_open : IsOpen U_B := hUcut_open.inter (isClosed_closure (s :=
    Function.support bump)).isOpen_compl
  have hB_sub_UB : brokenSet hlam h ⊆ U_B := fun y hyB ↦
    ⟨hB_sub_Ucut hyB,
      fun hyT ↦ disjoint_left.1 (disjoint_brokenSet_goodSet hlam h) hyB (hb_good hyT)⟩
  have hχ_Ucut : ∀ y ∈ U_cut ∩ Icc 0 lam, χ y = 0 := fun y ⟨hyU, hyIcc⟩ ↦
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hyI : y ∈ Icc (a i) (b i)
      · have hnotJ : y ∉ J i := fun hm ↦ hyU (mem_iUnion.2 ⟨i, hm⟩)
        dsimp [J] at hnotJ; rw [mem_Icc, not_and_or] at hnotJ
        rcases hnotJ with hL | hR
        · by_cases haB : a i ∈ brokenSet hlam h
          · exact ((hbdy_zero i).1 haB y (by simpa [haB] using hL : y < a i + δ / 2).le).1
          · exact absurd hyI.1 (by simpa [haB] using hL)
        · by_cases hbB : b i ∈ brokenSet hlam h
          · exact ((hbdy_zero i).2 hbB y (by simpa [hbB] using hR : b i - δ / 2 < y).le).1
          · exact absurd hyI.2 (by simpa [hbB] using hR)
      · rw [mem_Icc, not_and_or] at hyI
        rcases hyI with hlt | hgt
        · have ha_ne : a i ≠ 0 := by linarith [hyIcc.1]
          exact ((hbdy_zero i).1 ((ha_end i).resolve_left ha_ne) y (by linarith)).1
        · have hb_ne : b i ≠ lam := by linarith [hyIcc.2]
          exact ((hbdy_zero i).2 ((hb_end i).resolve_left hb_ne) y (by linarith)).1
  let I_err : ℝ := ∫ y in (0 : ℝ)..lam, χ y * u y
  let w : ℝ → ℝ := fun y ↦ χ y * u y - I_err * bump y
  let w' : ℝ → ℝ := fun y ↦ χ' y * u y + χ y * u' y - I_err * deriv bump y
  let φ₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, w s
  have hw_cont : Continuous w :=
    (hχ_cont.mul (continuous_invDefStrain hlam η)).sub (continuous_const.mul hb_smooth.continuous)
  have hφ₀_cont : Continuous φ₀ := continuous_iff_continuousAt.2 fun y ↦
    (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 y)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hw_cont.continuousAt).continuousAt
  have hφ₀_lp : MemLp φ₀ 2 (volume.restrict (Ioo 0 lam)) :=
    hφ₀_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hw_lp : MemLp w 2 (volume.restrict (Ioo 0 lam)) :=
    hw_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hη_u_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ u u' 1 :=
    ((TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder η).congr_ae
      (gradient_lowerOrder_ae_eq_invDefStrain hlam η)).congr_ae_deriv
      (Eventually.of_forall fun y ↦ (invDefCurv_def η y).symm)
  obtain ⟨hχu_lp, hχu_weak⟩ := hasWeakLineDerivOn_mul_of_hasDerivAt hlam hχ_deriv hχ'_cont
    (continuous_invDefStrain hlam η).continuousOn (memLp_invDefCurv η) hη_u_weak
  have hdb_lp : MemLp (fun y ↦ I_err * deriv bump y) 2 (volume.restrict (Ioo 0 lam)) :=
    (continuous_const.mul hdb_cont).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hb_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
      (fun y ↦ I_err * bump y) (fun y ↦ I_err * deriv bump y) 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((continuous_const.mul hb_smooth.continuous).continuousOn.locallyIntegrableOn
        measurableSet_Ioo)
      ((continuous_const.mul hdb_cont).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      fun x _ ↦ ?_
    have hdiff := (hb_c1.differentiable one_ne_zero x).hasDerivAt.const_mul I_err
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdiff.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hw'_lp : MemLp w' 2 (volume.restrict (Ioo 0 lam)) := hχu_lp.sub hdb_lp
  have hd₁ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ φ₀ w 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      (hw_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hd₂ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ w w' 1 :=
    hχu_weak.sub hb_weak
  obtain ⟨φ, hφ_val_ae, hφ_grad_ae, hφ_curv⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hφ₀_lp hw_lp hw'_lp hd₁ hd₂
  have hval_lo : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 φ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] φ₀ := by rwa [TauCeti.Wkp.value_lowerOrder_one]
  have hφ_val : ∀ y ∈ Icc 0 lam, invDefVal hlam φ y = φ₀ y := fun y hy ↦ by
    rw [invDefVal_of_mem_Icc hlam φ hy]
    exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hlam
      (TauCeti.Wkp.lowerOrder 1 φ) hφ₀_cont.continuousOn hval_lo hy
  have hgrad_rep : (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 lam 2 φ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] w := by rwa [TauCeti.Wkp.value_derivW1pL]
  have hφ_str : ∀ y ∈ Icc 0 lam, invDefStrain hlam φ y = w y := fun y hy ↦ by
    rw [invDefStrain_of_mem_Icc hlam φ hy, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hlam
      (TauCeti.Wkp.derivW1pL 0 lam 2 φ) hw_cont.continuousOn hgrad_rep hy
  have hφ_test : φ ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff, hφ_val 0 (left_mem_Icc.2 hlam.le),
      hφ_val lam (right_mem_Icc.2 hlam.le)]
    refine ⟨intervalIntegral.integral_same, ?_⟩
    have hsub_int : ∫ s in (0 : ℝ)..lam, (χ s * u s - I_err * bump s) =
        (∫ s in (0 : ℝ)..lam, χ s * u s) - ∫ s in (0 : ℝ)..lam, I_err * bump s :=
      intervalIntegral.integral_sub
        ((hχ_cont.mul (continuous_invDefStrain hlam η)).intervalIntegrable 0 lam)
        ((continuous_const.mul hb_smooth.continuous).intervalIntegrable 0 lam)
    change ∫ s in (0 : ℝ)..lam, (χ s * u s - I_err * bump s) = 0
    rw [hsub_int, intervalIntegral.integral_const_mul, hb_int, mul_one, sub_self]
  have hφ_UB : ∀ y ∈ U_B ∩ Icc 0 lam, invDefStrain hlam φ y = 0 := fun y ⟨hyUB, hyIcc⟩ ↦ by
    rw [hφ_str y hyIcc]
    have hχ0 := hχ_Ucut y ⟨hyUB.1, hyIcc⟩
    have hb0 : bump y = 0 := image_eq_zero_of_notMem_tsupport hyUB.2
    simp [w, hχ0, hb0]
  refine ⟨φ, hφ_test, ?_, U_B, hUB_open, hB_sub_UB, hφ_UB⟩
  have hqs_bnd : ∀ t : ℝ, |quinticStep t - 1| ≤ 1 ∧ (δ / 2)⁻¹ * |quinticStepDeriv t| ≤ 4 / δ :=
    fun t ↦ ⟨abs_le.2 ⟨by linarith [(quinticStep_bounds t).1.1],
      by linarith [(quinticStep_bounds t).1.2]⟩,
     by rw [show 4 / δ = (δ / 2)⁻¹ * 2 by field_simp [hδ_pos.ne']; ring]
        exact mul_le_mul_of_nonneg_left (quinticStep_bounds t).2.1 (by positivity)⟩
  let f_d : ℝ → ℝ := fun y ↦ (χ' y * u y + χ y * u' y - u' y) ^ 2
  let f_v : ℝ → ℝ := fun y ↦ (χ y * u y - u y) ^ 2
  have hf_d_int : IntegrableOn f_d (Ioo 0 lam) volume :=
    (hχu_lp.sub (memLp_invDefCurv η)).integrable_sq
  have hf_v_int : IntegrableOn f_v (Ioo 0 lam) volume :=
    (((hχ_cont.mul (continuous_invDefStrain hlam η)).sub
      (continuous_invDefStrain hlam η)).pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  have hfd_B : ∫ y in Ioo 0 lam ∩ brokenSet hlam h, f_d y = 0 := by
    rw [MeasureTheory.integral_congr_ae (show f_d =ᵐ[
      volume.restrict (Ioo 0 lam ∩ brokenSet hlam h)] 0 from by
      filter_upwards [hcurv_B, ae_restrict_mem
        (measurableSet_Ioo.inter (measurableSet_brokenSet hlam h))] with y hyu hyI
      have hχ0 := (hχ_out y hyI.1 fun hm ↦
        let ⟨i, hi⟩ := mem_iUnion.1 hm; (hsub_ab i hi).2 hyI.2).2
      simp [f_d, hyu, hχ0])]; simp
  have hfv_B : ∫ y in Ioo 0 lam ∩ brokenSet hlam h, f_v y = 0 := by
    rw [MeasureTheory.integral_congr_ae (show f_v =ᵐ[
      volume.restrict (Ioo 0 lam ∩ brokenSet hlam h)] 0 from by
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioo.inter (measurableSet_brokenSet hlam h))] with y hyI
      simp [f_v, u, hη' y hyI.2])]; simp
  have hfd_rest :
      ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, f_d y ≤ τ₁_sq / 4 := by
    have hcongr : ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, f_d y =
        ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, u' y ^ 2 := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem ((measurableSet_Ioo.diff
        (measurableSet_brokenSet hlam h)).diff (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo))]
        with y hy
      obtain ⟨h0, h1⟩ := hχ_out y hy.1.1 hy.2
      simp [f_d, h0, h1]
    have hsub : ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, u' y ^ 2 ≤
        ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K_set, u' y ^ 2 :=
      setIntegral_mono_set (hcurv_int.mono_set (sdiff_subset.trans sdiff_subset))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (sdiff_subset_sdiff Subset.rfl hKk_sub))
    have hdom : ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K_set, u' y ^ 2 ≤
        ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K_set, (u' y ^ 2 + u y ^ 2) :=
      MeasureTheory.setIntegral_mono_ae (hcurv_int.mono_set (sdiff_subset.trans sdiff_subset))
        (hdens_int.mono_set (sdiff_subset.trans sdiff_subset))
        (Eventually.of_forall fun _ ↦ le_add_of_nonneg_right (sq_nonneg _))
    linarith
  have hfv_rest :
      ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, f_v y ≤ τ₁_sq / 4 := by
    have hcongr : ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, f_v y =
        ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, u y ^ 2 := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem ((measurableSet_Ioo.diff
        (measurableSet_brokenSet hlam h)).diff (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo))]
        with y hy
      obtain ⟨h0, _⟩ := hχ_out y hy.1.1 hy.2
      simp [f_v, h0]
    have hsub : ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, u y ^ 2 ≤
        ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K_set, u y ^ 2 :=
      setIntegral_mono_set (hstr_int.mono_set (sdiff_subset.trans sdiff_subset))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (sdiff_subset_sdiff Subset.rfl hKk_sub))
    have hdom : ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K_set, u y ^ 2 ≤
        ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K_set, (u' y ^ 2 + u y ^ 2) :=
      MeasureTheory.setIntegral_mono_ae (hstr_int.mono_set (sdiff_subset.trans sdiff_subset))
        (hdens_int.mono_set (sdiff_subset.trans sdiff_subset))
        (Eventually.of_forall fun _ ↦ le_add_of_nonneg_left (sq_nonneg _))
    linarith
  have hL_cont : ∀ i, Continuous (cutL i) := fun i ↦
    continuous_iff_continuousAt.2 fun y ↦ (hcut_d i y).1.continuousAt
  have hR_cont : ∀ i, Continuous (cutR i) := fun i ↦
    continuous_iff_continuousAt.2 fun y ↦ (hcut_d i y).2.continuousAt
  have hi_bound : ∀ i : Fin m,
      ∫ y in Ioo (a i) (b i), f_d y ≤
        34 * ((∫ t in a i..a i + δ, u' t ^ 2) + (∫ t in b i - δ..b i, u' t ^ 2)) ∧
      ∫ y in Ioo (a i) (b i), f_v y ≤
        (∫ t in a i..a i + δ, u' t ^ 2) + (∫ t in b i - δ..b i, u' t ^ 2) := fun i ↦ by
    have haIcc : a i ∈ Icc 0 lam := (ha_end i).elim
      (fun h0 ↦ by rw [h0]; exact left_mem_Icc.2 hlam.le)
      (fun hm ↦ ((mem_brokenSet_iff hlam h (a i)).1 hm).1)
    have hbIcc : b i ∈ Icc 0 lam := (hb_end i).elim
      (fun hl ↦ by rw [hl]; exact right_mem_Icc.2 hlam.le)
      (fun hm ↦ ((mem_brokenSet_iff hlam h (b i)).1 hm).1)
    have hlen : 5 * δ ≤ b i - a i := by
      have := hδ_lt.trans_le
        (Finset.inf'_le (f := fun j ↦ (b j - a j) / 5) (Finset.mem_univ i))
      linarith
    let fd_i : ℝ → ℝ := fun y ↦ (c' i y * u y + (c i y - 1) * u' y) ^ 2
    let fv_i : ℝ → ℝ := fun y ↦ ((c i y - 1) * u y) ^ 2
    have hae_di : f_d =ᵐ[volume.restrict (Ioo (a i) (b i))] fd_i := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      obtain ⟨h0, h1⟩ := hχ_in i y hy
      dsimp [f_d, fd_i]; rw [h0, h1]; ring
    have hae_vi : f_v =ᵐ[volume.restrict (Ioo (a i) (b i))] fv_i := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      obtain ⟨h0, _⟩ := hχ_in i y hy
      dsimp [f_v, fv_i]; rw [h0]; ring
    have hfd_eq : ∫ y in Ioo (a i) (b i), f_d y = ∫ y in a i..b i, fd_i y := by
      rw [MeasureTheory.integral_congr_ae hae_di, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (hab i).le]
    have hfv_eq : ∫ y in Ioo (a i) (b i), f_v y = ∫ y in a i..b i, fv_i y := by
      rw [MeasureTheory.integral_congr_ae hae_vi, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (hab i).le]
    have hfd_int : IntervalIntegrable fd_i volume (a i) (b i) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab i).le).2
        ((hf_d_int.mono_set (fun y hy ↦ (hsub_ab i hy).1)).congr_fun_ae hae_di)
    have hfd_sub : ∀ {x₁ x₂ : ℝ}, a i ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b i →
        IntervalIntegrable fd_i volume x₁ x₂ := fun hx₁ hx₁₂ hx₂ ↦
      hfd_int.mono_set (by
        rw [uIcc_of_le hx₁₂, uIcc_of_le (hab i).le]; exact Icc_subset_Icc hx₁ hx₂)
    have hfv_sub : ∀ {x₁ x₂ : ℝ}, IntervalIntegrable fv_i volume x₁ x₂ := fun {x₁ x₂} ↦
      ((((hc_cont i).1.sub continuous_const).mul
        (continuous_invDefStrain hlam η)).pow 2).intervalIntegrable x₁ x₂
    have hcutL_one : ∀ y, a i + δ ≤ y → cutL i y = 1 ∧ cutL' i y = 0 := fun y hy ↦ by
      have h1 : 1 ≤ sL i y := (one_le_div (half_pos hδ_pos)).2 (by linarith)
      refine ⟨?_, ?_⟩
      · dsimp [cutL]; split_ifs <;> [exact quinticStep_eq_one_of_one_le h1; rfl]
      · dsimp [cutL']; split_ifs <;> [rw [quinticStepDeriv_eq_zero_of_one_le h1, mul_zero]; rfl]
    have hcutR_one : ∀ y, y ≤ b i - δ → cutR i y = 1 ∧ cutR' i y = 0 := fun y hy ↦ by
      have h1 : 1 ≤ sR i y := (one_le_div (half_pos hδ_pos)).2 (by linarith)
      refine ⟨?_, ?_⟩
      · dsimp [cutR]; split_ifs <;> [exact quinticStep_eq_one_of_one_le h1; rfl]
      · dsimp [cutR']; split_ifs <;> [rw [quinticStepDeriv_eq_zero_of_one_le h1, mul_zero]; rfl]
    have hmid_d0 : ∫ y in a i + δ..b i - δ, fd_i y = 0 := by
      rw [intervalIntegral.integral_congr fun y hy ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le (by linarith)] at hy
      obtain ⟨hL0, hL1⟩ := hcutL_one y hy.1
      obtain ⟨hR0, hR1⟩ := hcutR_one y hy.2
      simp [fd_i, c, c', hL0, hL1, hR0, hR1]
    have hmid_v0 : ∫ y in a i + δ..b i - δ, fv_i y = 0 := by
      rw [intervalIntegral.integral_congr fun y hy ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le (by linarith)] at hy
      obtain ⟨hL0, _⟩ := hcutL_one y hy.1
      obtain ⟨hR0, _⟩ := hcutR_one y hy.2
      simp [fv_i, c, hL0, hR0]
    have hfd_L_eq : ∀ y ∈ Icc (a i) (a i + δ),
        fd_i y = (cutL' i y * u y + (cutL i y - 1) * u' y) ^ 2 := fun y hy ↦ by
      obtain ⟨h0, h1⟩ := hcutR_one y (by linarith [hy.2])
      simp [fd_i, c, c', h0, h1]
    have hfv_L_eq : ∀ y ∈ Icc (a i) (a i + δ), fv_i y = ((cutL i y - 1) * u y) ^ 2 :=
      fun y hy ↦ by obtain ⟨h0, _⟩ := hcutR_one y (by linarith [hy.2]); simp [fv_i, c, h0]
    have hfd_R_eq : ∀ y ∈ Icc (b i - δ) (b i),
        fd_i y = (cutR' i y * u y + (cutR i y - 1) * u' y) ^ 2 := fun y hy ↦ by
      obtain ⟨h0, h1⟩ := hcutL_one y (by linarith [hy.1])
      simp [fd_i, c, c', h0, h1]
    have hfv_R_eq : ∀ y ∈ Icc (b i - δ) (b i), fv_i y = ((cutR i y - 1) * u y) ^ 2 :=
      fun y hy ↦ by obtain ⟨h0, _⟩ := hcutL_one y (by linarith [hy.1]); simp [fv_i, c, h0]
    have hL_bnd : ∫ y in a i..a i + δ, fd_i y ≤ 34 * ∫ t in a i..a i + δ, u' t ^ 2 ∧
        ∫ y in a i..a i + δ, fv_i y ≤ ∫ t in a i..a i + δ, u' t ^ 2 := by
      have hM_nn : 0 ≤ ∫ t in a i..a i + δ, u' t ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      by_cases haB : a i ∈ brokenSet hlam h
      · have hci : IntervalIntegrable
            (fun y ↦ (cutL' i y * u y + (cutL i y - 1) * u' y) ^ 2) volume (a i) (a i + δ) :=
          (hfd_sub le_rfl (by linarith) (by linarith)).congr fun y hy ↦
            hfd_L_eq y (Ioc_subset_Icc_self (uIoc_of_le (le_add_of_nonneg_right hδ_pos.le) ▸ hy))
        obtain ⟨hb1, hb2⟩ := hardy_firstOrder_collar_L2_bound hlam η haIcc
          ⟨haIcc.1.trans (by linarith), by linarith [hbIcc.2]⟩ hδ_pos (by ring) (Or.inl rfl)
          (hη' (a i) haB) (hL_cont i).continuousOn hci
          (fun y _ ↦ by dsimp [cutL]; split_ifs; exact (hqs_bnd (sL i y)).1)
          (fun y _ ↦ by
            dsimp [cutL']; split_ifs
            rw [abs_mul, abs_of_pos (inv_pos.2 (half_pos hδ_pos))]; exact (hqs_bnd (sL i y)).2)
        rw [intervalIntegral.integral_congr fun y hy ↦
          hfd_L_eq y (uIcc_of_le (le_add_of_nonneg_right hδ_pos.le) ▸ hy)]
        rw [intervalIntegral.integral_congr fun y hy ↦
          hfv_L_eq y (uIcc_of_le (le_add_of_nonneg_right hδ_pos.le) ▸ hy)]
        have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith [hδ_pos, hδ_le_one]
        exact ⟨hb1, hb2.trans (mul_le_of_le_one_left hM_nn hδ_sq)⟩
      · have h0d : ∫ y in a i..a i + δ, fd_i y = 0 := by
          rw [intervalIntegral.integral_congr fun y hy ↦ ?_, intervalIntegral.integral_zero]
          rw [hfd_L_eq y (uIcc_of_le (le_add_of_nonneg_right hδ_pos.le) ▸ hy)]
          have hL0 : cutL i y = 1 := by dsimp [cutL]; split_ifs; rfl
          have hL1 : cutL' i y = 0 := by dsimp [cutL']; split_ifs; rfl
          simp [hL0, hL1]
        have h0v : ∫ y in a i..a i + δ, fv_i y = 0 := by
          rw [intervalIntegral.integral_congr fun y hy ↦ ?_, intervalIntegral.integral_zero]
          rw [hfv_L_eq y (uIcc_of_le (le_add_of_nonneg_right hδ_pos.le) ▸ hy)]
          have hL0 : cutL i y = 1 := by dsimp [cutL]; split_ifs; rfl
          simp [hL0]
        exact ⟨by linarith, by linarith⟩
    have hR_bnd : ∫ y in b i - δ..b i, fd_i y ≤ 34 * ∫ t in b i - δ..b i, u' t ^ 2 ∧
        ∫ y in b i - δ..b i, fv_i y ≤ ∫ t in b i - δ..b i, u' t ^ 2 := by
      have hM_nn : 0 ≤ ∫ t in b i - δ..b i, u' t ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      by_cases hbB : b i ∈ brokenSet hlam h
      · have hci : IntervalIntegrable
            (fun y ↦ (cutR' i y * u y + (cutR i y - 1) * u' y) ^ 2) volume (b i - δ) (b i) :=
          (hfd_sub (by linarith) (by linarith) le_rfl).congr fun y hy ↦
            hfd_R_eq y (Ioc_subset_Icc_self (uIoc_of_le (sub_le_self (b i) hδ_pos.le) ▸ hy))
        obtain ⟨hb1, hb2⟩ := hardy_firstOrder_collar_L2_bound hlam η
          ⟨by linarith [haIcc.1], (by linarith : b i - δ ≤ b i).trans hbIcc.2⟩
          hbIcc hδ_pos (by ring) (Or.inr rfl) (hη' (b i) hbB) (hR_cont i).continuousOn hci
          (fun y _ ↦ by dsimp [cutR]; split_ifs; exact (hqs_bnd (sR i y)).1)
          (fun y _ ↦ by
            dsimp [cutR']; split_ifs
            rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 (half_pos hδ_pos))]
            exact (hqs_bnd (sR i y)).2)
        rw [intervalIntegral.integral_congr fun y hy ↦
          hfd_R_eq y (uIcc_of_le (sub_le_self (b i) hδ_pos.le) ▸ hy)]
        rw [intervalIntegral.integral_congr fun y hy ↦
          hfv_R_eq y (uIcc_of_le (sub_le_self (b i) hδ_pos.le) ▸ hy)]
        have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith [hδ_pos, hδ_le_one]
        exact ⟨hb1, hb2.trans (mul_le_of_le_one_left hM_nn hδ_sq)⟩
      · have h0d : ∫ y in b i - δ..b i, fd_i y = 0 := by
          rw [intervalIntegral.integral_congr fun y hy ↦ ?_, intervalIntegral.integral_zero]
          rw [hfd_R_eq y (uIcc_of_le (sub_le_self (b i) hδ_pos.le) ▸ hy)]
          have hR0 : cutR i y = 1 := by dsimp [cutR]; split_ifs; rfl
          have hR1 : cutR' i y = 0 := by dsimp [cutR']; split_ifs; rfl
          simp [hR0, hR1]
        have h0v : ∫ y in b i - δ..b i, fv_i y = 0 := by
          rw [intervalIntegral.integral_congr fun y hy ↦ ?_, intervalIntegral.integral_zero]
          rw [hfv_R_eq y (uIcc_of_le (sub_le_self (b i) hδ_pos.le) ▸ hy)]
          have hR0 : cutR i y = 1 := by dsimp [cutR]; split_ifs; rfl
          simp [hR0]
        exact ⟨by linarith, by linarith⟩
    have hsplit_d : ∫ y in a i..b i, fd_i y =
        (∫ y in a i..a i + δ, fd_i y) + (∫ y in a i + δ..b i - δ, fd_i y) +
          (∫ y in b i - δ..b i, fd_i y) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hfd_sub (x₁ := a i) (x₂ := a i + δ) le_rfl (by linarith) (by linarith))
          (hfd_sub (x₁ := a i + δ) (x₂ := b i) (by linarith) (by linarith) le_rfl),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hfd_sub (x₁ := a i + δ) (x₂ := b i - δ) (by linarith) (by linarith) (by linarith))
          (hfd_sub (x₁ := b i - δ) (x₂ := b i) (by linarith) (by linarith) le_rfl)]
      ring
    have hsplit_v : ∫ y in a i..b i, fv_i y =
        (∫ y in a i..a i + δ, fv_i y) + (∫ y in a i + δ..b i - δ, fv_i y) +
          (∫ y in b i - δ..b i, fv_i y) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hfv_sub (x₁ := a i) (x₂ := a i + δ))
          (hfv_sub (x₁ := a i + δ) (x₂ := b i)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hfv_sub (x₁ := a i + δ) (x₂ := b i - δ))
          (hfv_sub (x₁ := b i - δ) (x₂ := b i))]
      ring
    exact ⟨by linarith [hfd_eq, hsplit_d, hmid_d0, hL_bnd.1, hR_bnd.1],
      by linarith [hfv_eq, hsplit_v, hmid_v0, hL_bnd.2, hR_bnd.2]⟩
  have hfd_sum : ∑ i : Fin m, ∫ y in Ioo (a i) (b i), f_d y ≤ τ₁_sq / 4 := by
    calc ∑ i : Fin m, ∫ y in Ioo (a i) (b i), f_d y
        ≤ ∑ i : Fin m, 34 * ((∫ t in a i..a i + δ, u' t ^ 2) +
            (∫ t in b i - δ..b i, u' t ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ (hi_bound i).1
      _ = 34 * ∑ i : Fin m, ((∫ t in a i..a i + δ, u' t ^ 2) +
            (∫ t in b i - δ..b i, u' t ^ 2)) := by rw [← Finset.mul_sum]
      _ ≤ 34 * (τ₁_sq / 136) := mul_le_mul_of_nonneg_left hδ_sum.le (by norm_num)
      _ = τ₁_sq / 4 := by ring
  have hfv_sum : ∑ i : Fin m, ∫ y in Ioo (a i) (b i), f_v y ≤ τ₁_sq / 4 := by
    calc ∑ i : Fin m, ∫ y in Ioo (a i) (b i), f_v y
        ≤ ∑ i : Fin m, ((∫ t in a i..a i + δ, u' t ^ 2) +
            (∫ t in b i - δ..b i, u' t ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ (hi_bound i).2
      _ ≤ τ₁_sq / 136 := hδ_sum.le
      _ ≤ τ₁_sq / 4 := by linarith
  have herr_d_le : ∫ y in Ioo 0 lam, f_d y ≤ τ₁_sq / 2 := by
    have hs := setIntegral_split_broken_good hsub_ab hdisj hf_d_int
    linarith
  have herr_v_le : ∫ y in Ioo 0 lam, f_v y ≤ τ₁_sq / 2 := by
    have hs := setIntegral_split_broken_good hsub_ab hdisj hf_v_int
    linarith
  have hu_int0 : ∫ y in (0 : ℝ)..lam, u y = 0 := by
    rw [integral_invDefStrain_eq_sub hlam η (left_mem_Icc.2 hlam.le) (right_mem_Icc.2 hlam.le),
      ((mem_testSubmodule_iff hlam η).1 hη).1, ((mem_testSubmodule_iff hlam η).1 hη).2, sub_self]
  have hIerr_eq : I_err = ∫ y in (0 : ℝ)..lam, (χ y * u y - u y) := by
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hχ_cont.mul (continuous_invDefStrain hlam η)).intervalIntegrable 0 lam)
      ((continuous_invDefStrain hlam η).intervalIntegrable 0 lam)
    change (∫ y in (0 : ℝ)..lam, (χ y * u y - u y)) = I_err - ∫ y in (0 : ℝ)..lam, u y at hsub
    linarith only [hsub, hu_int0]
  have hIerr_abs : |I_err| ≤ Real.sqrt lam * Real.sqrt (∫ y in Ioo 0 lam, f_v y) := by
    have hnorm : |I_err| ≤ ∫ y in (0 : ℝ)..lam, |χ y * u y - u y| := by
      rw [hIerr_eq]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun y ↦ χ y * u y - u y) (μ := volume) hlam.le
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hlam.le
      (g := fun y ↦ |χ y * u y - u y|)
      (((((hχ_cont.mul (continuous_invDefStrain hlam η)).sub
        (continuous_invDefStrain hlam η)).abs).pow 2).intervalIntegrable 0 lam)
    simp only [sq_abs, sub_zero] at hcs
    have hfv_int_eq : ∫ y in (0 : ℝ)..lam, (χ y * u y - u y) ^ 2 = ∫ y in Ioo 0 lam, f_v y := by
      rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
    rw [hfv_int_eq] at hcs
    exact hnorm.trans hcs
  have hIerr_sq : I_err ^ 2 ≤ lam * ∫ y in Ioo 0 lam, f_v y := by
    rw [← sq_abs I_err]
    calc |I_err| ^ 2 ≤ (Real.sqrt lam * Real.sqrt (∫ y in Ioo 0 lam, f_v y)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hIerr_abs 2
      _ = Real.sqrt lam ^ 2 * Real.sqrt (∫ y in Ioo 0 lam, f_v y) ^ 2 := mul_pow _ _ _
      _ = lam * ∫ y in Ioo 0 lam, f_v y := by
          rw [Real.sq_sqrt hlam.le,
            Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)]
  have hcurv_diff : invDefCurv (φ - η) =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦ w' y - u' y := by
    have h1 : φ - η = φ + (-1 : ℝ) • η := by simp [sub_eq_add_neg]
    filter_upwards [h1 ▸ invDefCurv_add_ae φ ((-1 : ℝ) • η),
      invDefCurv_smul_ae (-1 : ℝ) η, hφ_curv] with y hy1 hy2 hy3
    rw [hy1, hy2, invDefCurv_def φ y, hy3]
    dsimp only [u']
    ring
  have hdiff_sq_int : IntegrableOn (fun y ↦ (w' y - u' y) ^ 2) (Ioo 0 lam) volume :=
    (hw'_lp.sub (memLp_invDefCurv η)).integrable_sq
  have hdb_sq_int : IntegrableOn (fun y ↦ (I_err * deriv bump y) ^ 2) (Ioo 0 lam) volume :=
    ((continuous_const.mul hdb_cont).pow 2).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have htot_diff : ∫ y in Ioo 0 lam, invDefCurv (φ - η) y ^ 2 ≤ τ ^ 2 := by
    have heq_sq : ∫ y in Ioo 0 lam, invDefCurv (φ - η) y ^ 2 =
        ∫ y in Ioo 0 lam, (w' y - u' y) ^ 2 :=
      MeasureTheory.integral_congr_ae (hcurv_diff.mono fun y hy ↦ by simp [hy])
    have hpt_le : ∀ y : ℝ, (w' y - u' y) ^ 2 ≤ 2 * f_d y + 2 * (I_err * deriv bump y) ^ 2 :=
      fun y ↦ by
        dsimp only [w', f_d]
        have heq_sub : χ' y * u y + χ y * u' y - I_err * deriv bump y - u' y =
            (χ' y * u y + χ y * u' y - u' y) - I_err * deriv bump y := by ring
        rw [heq_sub]
        exact sq_sub_le_two_mul _ _
    have hmono := setIntegral_le_two_mul_add hdiff_sq_int hf_d_int hdb_sq_int hpt_le
    have hb_sq_eq : ∫ y in Ioo 0 lam, (I_err * deriv bump y) ^ 2 = I_err ^ 2 * B_int := by
      have heq : (fun y ↦ (I_err * deriv bump y) ^ 2) = fun y ↦ I_err ^ 2 * deriv bump y ^ 2 :=
        funext fun y ↦ by ring
      have hB_eq : ∫ y in Ioo 0 lam, deriv bump y ^ 2 = B_int := by
        dsimp only [B_int]; rw [intervalIntegral.integral_of_le hlam.le,
          integral_Ioc_eq_integral_Ioo]
      rw [heq, MeasureTheory.integral_const_mul, hB_eq]
    have hterm1 : 2 * ∫ y in Ioo 0 lam, f_d y ≤ τ ^ 2 / 4 := by
      have h1 : 2 * ∫ y in Ioo 0 lam, f_d y ≤ 2 * (τ₁_sq / 2) :=
        mul_le_mul_of_nonneg_left herr_d_le (by norm_num)
      linarith only [h1, hτ₁_le]
    have hterm2 : 2 * ∫ y in Ioo 0 lam, (I_err * deriv bump y) ^ 2 ≤ τ ^ 2 / 4 := by
      rw [hb_sq_eq]
      calc 2 * (I_err ^ 2 * B_int)
          ≤ 2 * ((lam * (τ₁_sq / 2)) * B_int) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hIerr_sq.trans (mul_le_mul_of_nonneg_left herr_v_le hlam.le)) hB_nn) (by norm_num)
        _ = (lam * B_int) * τ₁_sq := by ring
        _ ≤ K_b * τ₁_sq := mul_le_mul_of_nonneg_right
            (by dsimp [K_b]; linarith only [show 0 ≤ lam * B_int from mul_nonneg hlam.le hB_nn])
            hτ₁_sq_pos.le
        _ = τ ^ 2 / 4 := by dsimp [τ₁_sq]; field_simp [hKb_pos.ne']
    have hsum_half : τ ^ 2 / 4 + τ ^ 2 / 4 ≤ τ ^ 2 := by
      linarith only [sq_nonneg τ]
    exact heq_sq.trans_le (hmono.trans ((add_le_add hterm1 hterm2).trans hsum_half))
  have hsq := (poincare_barH2_test hlam (Submodule.sub_mem _ hφ_test hη)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htot_diff) hCP_pos.le)
  rw [Real.sqrt_sq hτ_pos.le] at hsq
  have hhalf : C_P * τ = γ / 2 := by dsimp [τ]; field_simp [hCP_pos.ne']
  dsimp [C_P] at hsq hhalf; linarith only [hsq, hhalf, hγ]

end CriterionOneApproximation

end Papers.arxiv_2512_04479

end
