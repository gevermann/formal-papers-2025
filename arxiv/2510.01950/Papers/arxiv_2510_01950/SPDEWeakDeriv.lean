module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.SPDESpatialRegularity

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Duhamel Sobolev Bootstrap and Weak Derivative SPDE

This module proves the Duhamel Sobolev bootstrap and **Theorem 3.3** of Kaiyuan Cui and Fuzhou
Gong (`arXiv:2510.01950v1`):

1. **Nemytskii `H^{r+1}` bound (`exists_spectralNormSq_spdeDriftOp_le`) and Duhamel bootstrap
   (`uniform_spectralNormSq_of_mild_spde`)**: every mild solution of `(2.4)` starting from
   `u₀ ∈ IsSmoothDirichletState` with uniformly `H^m`-bounded forcing belongs to `H^m` uniformly
   on `[0, T]` for every `m : ℕ`.
2. **Theorem 3.3 (`spdePointwise_deriv_weak_spde`, `ae_spdePointwise_deriv_weak_spde`)**:
   on `goodBrownianEvent B` (hence `P`-almost surely), `spdePointwise` is `C^∞` in `x` for all
   `t ≥ 0`, agrees a.e. on `(0, 1)` with `spdeMildSol`, and `v(x, t) := ∂_x X(x, t)` satisfies
   the weak SPDE `(3.1)` (`\label{eq:6.2}`, `tex:585, 633-636`) against every
   `φ ∈ C_c^∞((0, 1))`.
-/

open MeasureTheory Filter Set Real ProbabilityTheory TauCeti.Probability
open scoped BigOperators InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-- Uniform `H^{r+1} → H^{r+1}` Nemytskii bound for `spdeDriftOp ε δ γ K`. -/
theorem exists_spectralNormSq_spdeDriftOp_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ K : ℝ) (r : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ v : StateSpace,
      sineBasis.InSpectralSpace dirichletEig ((r + 1 : ℕ) : ℝ) v →
      sineBasis.spectralNormSq dirichletEig ((r + 1 : ℕ) : ℝ) v ≤ B →
      sineBasis.InSpectralSpace dirichletEig ((r + 1 : ℕ) : ℝ) (spdeDriftOp ε δ γ K v) ∧
        sineBasis.spectralNormSq dirichletEig ((r + 1 : ℕ) : ℝ) (spdeDriftOp ε δ γ K v) ≤ C := by
  let h : ℝ → ℝ := spdeDriftFun ε δ γ K
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := by
    rw [show h = fun x ↦ 2 * K * x + drift ε δ γ x from spdeDriftFun_def ε δ γ K]
    exact (contDiff_const.mul contDiff_fun_id).add (contDiff_drift (n := ⊤) hε.ne' hδ)
  let Sinv : ℝ := ∑' k : ℕ, (dirichletEig k)⁻¹
  have hSinv_nn : 0 ≤ Sinv := tsum_nonneg fun k ↦ inv_nonneg.mpr (dirichletEig_nonneg k)
  let A : ℝ := Real.sqrt 2 * Real.sqrt (Sinv * B)
  have hA_nn : 0 ≤ A := by positivity
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_iterate_deriv_comp_bound r hh hA_nn
  refine ⟨2 * C₀ ^ 2 * (1 + B), by positivity, fun v hv hvB ↦ ?_⟩
  let w : ℕ → ℝ → ℝ := fun N x ↦
    ∑ k ∈ Finset.range N, sineBasis.repr v k * sineModeIterDeriv 0 k x
  have hw_iter : ∀ (N j : ℕ), deriv^[j] (w N) =
      fun x ↦ ∑ k ∈ Finset.range N, sineBasis.repr v k * sineModeIterDeriv j k x := by
    intro N j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]; ext x
      exact (HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_sineModeIterDeriv j k x).const_mul (sineBasis.repr v k)).deriv
  have hw_cd : ∀ N : ℕ, ContDiff ℝ (⊤ : ℕ∞) (w N) := fun N ↦ by
    refine contDiff_infty.mpr fun n ↦ ?_
    induction n with
    | zero =>
      exact contDiff_zero.mpr (by unfold w; fun_prop)
    | succ n ihn =>
      have hall : ∀ j : ℕ, ContDiff ℝ (n : WithTop ℕ∞) (deriv^[j] (w N)) := by
        clear ihn; induction n with
        | zero =>
          intro j; rw [hw_iter N j]
          exact contDiff_zero.mpr (by fun_prop)
        | succ m ihm =>
          intro j
          rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
          refine ⟨fun x ↦ ?_, by simp, ?_⟩
          · rw [hw_iter N j]
            exact (HasDerivAt.fun_sum fun k _ ↦
              (hasDerivAt_sineModeIterDeriv j k x).const_mul (sineBasis.repr v k)).differentiableAt
          · rw [← Function.iterate_succ_apply' deriv j (w N)]
            exact ihm (j + 1)
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ ?_, by simp, hall 1⟩
      exact (HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_sineModeIterDeriv 0 k x).const_mul (sineBasis.repr v k)).differentiableAt
  have hw_bd : ∀ N : ℕ, ∀ j ≤ r, ∀ x, |deriv^[j] (w N) x| ≤ A := fun N j hj x ↦ by
    obtain ⟨hs_r, htsum_r⟩ := summable_and_tsum_abs_repr_mul_pow_le r hv
    rw [hw_iter N j]
    have hsum1 : |∑ k ∈ Finset.range N, sineBasis.repr v k * sineModeIterDeriv j k x| ≤
        Real.sqrt 2 * ∑ k ∈ Finset.range N, |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]
      have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * π := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [Real.pi_gt_d2]
      calc |sineBasis.repr v k| * |sineModeIterDeriv j k x|
          ≤ |sineBasis.repr v k| * (Real.sqrt 2 * (((k : ℝ) + 1) * π) ^ j) :=
            mul_le_mul_of_nonneg_left (abs_sineModeIterDeriv_le j k x) (abs_nonneg _)
        _ ≤ |sineBasis.repr v k| * (Real.sqrt 2 * (((k : ℝ) + 1) * π) ^ r) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hj) (Real.sqrt_nonneg 2))
              (abs_nonneg _)
        _ = Real.sqrt 2 * (|sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r) := by ring
    have hsum2 : ∑ k ∈ Finset.range N, |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r ≤
        Real.sqrt (Sinv * B) := by
      have hts : ∑ k ∈ Finset.range N, |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r ≤
          ∑' k : ℕ, |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r :=
        hs_r.sum_le_tsum _ fun _ _ ↦ by positivity
      exact hts.trans (Real.le_sqrt_of_sq_le
        (htsum_r.trans (mul_le_mul_of_nonneg_left hvB hSinv_nn)))
    exact hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (Real.sqrt_nonneg 2))
  have hw_L2_r1 : ∀ N : ℕ, ∫ x in (0 : ℝ)..1, (deriv^[r + 1] (w N) x) ^ 2 ≤ B := fun N ↦ by
    have hfn : (fun x ↦ (deriv^[r + 1] (w N) x) ^ 2) =
        fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (sineBasis.repr v j * sineBasis.repr v k) *
            (sineModeIterDeriv (r + 1) j x * sineModeIterDeriv (r + 1) k x) := by
      ext x; rw [hw_iter N (r + 1)]; simp only [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hmode_cont : ∀ k, Continuous (sineModeIterDeriv (r + 1) k) := fun k ↦
      continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_sineModeIterDeriv (r + 1) k x).continuousAt
    rw [hfn, intervalIntegral.integral_finsetSum fun j _ ↦ by
      have hc : Continuous fun x ↦ ∑ k ∈ Finset.range N,
          (sineBasis.repr v j * sineBasis.repr v k) *
            (sineModeIterDeriv (r + 1) j x * sineModeIterDeriv (r + 1) k x) := by fun_prop
      exact hc.intervalIntegrable (μ := volume) 0 1]
    have houter : ∀ j ∈ Finset.range N,
        ∫ x in (0 : ℝ)..1, (∑ k ∈ Finset.range N,
          (sineBasis.repr v j * sineBasis.repr v k) *
            (sineModeIterDeriv (r + 1) j x * sineModeIterDeriv (r + 1) k x)) =
          (dirichletEig j) ^ ((r + 1 : ℕ) : ℝ) * (sineBasis.repr v j) ^ 2 := fun j hj ↦ by
      rw [intervalIntegral.integral_finsetSum fun k _ ↦
        ((by fun_prop : Continuous fun x ↦
          (sineBasis.repr v j * sineBasis.repr v k) *
            (sineModeIterDeriv (r + 1) j x * sineModeIterDeriv (r + 1) k x)).intervalIntegrable
          (μ := volume) 0 1)]
      have hinner : ∀ k ∈ Finset.range N,
          ∫ x in (0 : ℝ)..1, (sineBasis.repr v j * sineBasis.repr v k) *
            (sineModeIterDeriv (r + 1) j x * sineModeIterDeriv (r + 1) k x) =
            if j = k then (dirichletEig j) ^ ((r + 1 : ℕ) : ℝ) * (sineBasis.repr v j) ^ 2 else 0 :=
        fun k _ ↦ by
          rw [intervalIntegral.integral_const_mul, integral_sineModeIterDeriv_mul (r + 1) j k]
          by_cases hjk : j = k
          · subst hjk; simp only [↓reduceIte, Real.rpow_natCast]; ring
          · simp [hjk]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    rw [Finset.sum_congr rfl houter]
    have hs := (sineBasis.inSpectralSpace_iff dirichletEig _ v).mp hv
    have hvB' : (∑' k : ℕ, (dirichletEig k) ^ ((r + 1 : ℕ) : ℝ) * (sineBasis.repr v k) ^ 2) ≤ B :=
      by rwa [← sineBasis.spectralNormSq_def]
    exact (hs.sum_le_tsum _ fun k _ ↦
      mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)).trans hvB'
  have hfin_cut : ∀ M_cut : ℕ, ∑ k ∈ Finset.range M_cut,
      (dirichletEig k) ^ ((r + 1 : ℕ) : ℝ) *
        (sineBasis.repr (spdeDriftOp ε δ γ K v) k) ^ 2 ≤ 2 * C₀ ^ 2 * (1 + B) := fun M_cut ↦ by
    have hN_le : ∀ N : ℕ, ∑ k ∈ Finset.range M_cut,
        (dirichletEig k) ^ ((r + 1 : ℕ) : ℝ) *
          (sineBasis.repr (spdeDriftOp ε δ γ K (sineBasis.galerkinProj N v)) k) ^ 2 ≤
          2 * C₀ ^ 2 * (1 + B) := fun N ↦ by
      have hwN_eq : toStateSpaceOfCont (w N) (hw_cd N).continuous =
          sineBasis.galerkinProj N v := by
        apply sineBasis.repr.injective; ext k
        rw [repr_toStateSpaceOfCont (hw_cd N).continuous k, sineBasis.repr_galerkinProj]
        have hfn : (fun x ↦ TauCeti.PDE.dirichletSineMode k x * w N x) =
            fun x ↦ ∑ j ∈ Finset.range N, (sineBasis.repr v j * Real.sqrt 2) *
              (TauCeti.PDE.dirichletSineMode k x * TauCeti.PDE.dirichletSineMode j x) := by
          ext x; simp only [w, sineModeIterDeriv_zero, TauCeti.PDE.dirichletSineMode_apply,
            Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfn, intervalIntegral.integral_finsetSum fun j _ ↦
          ((by simp only [TauCeti.PDE.dirichletSineMode_apply]; fun_prop : Continuous fun x ↦
            (sineBasis.repr v j * Real.sqrt 2) *
              (TauCeti.PDE.dirichletSineMode k x *
                TauCeti.PDE.dirichletSineMode j x)).intervalIntegrable (μ := volume) 0 1)]
        have hterm : ∀ j ∈ Finset.range N,
            ∫ x in (0 : ℝ)..1, (sineBasis.repr v j * Real.sqrt 2) *
              (TauCeti.PDE.dirichletSineMode k x * TauCeti.PDE.dirichletSineMode j x) =
              if k = j then sineBasis.repr v k / Real.sqrt 2 else 0 := fun j _ ↦ by
          rw [intervalIntegral.integral_const_mul, integral_dirichletSineMode_mul k j]
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]
            field_simp [(Real.sqrt_pos.mpr two_pos).ne']
            rw [Real.sq_sqrt zero_le_two]
          · simp [hkj]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
        by_cases hk : k < N
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hk) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hk h, one_mul,
            mul_div_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne']
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp h) hk,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk, mul_zero, zero_mul]
      have hF_eq : spdeDriftOp ε δ γ K (sineBasis.galerkinProj N v) =
          toStateSpaceOfCont (h ∘ w N) (hh.comp (hw_cd N)).continuous := by
        rw [← hwN_eq]
        apply Lp.ext
        filter_upwards [
          spdeDriftOp_ae_eq hε hε1 hδ γ K (toStateSpaceOfCont (w N) (hw_cd N).continuous),
          coeFn_toStateSpaceOfCont (hw_cd N).continuous,
          coeFn_toStateSpaceOfCont (hh.comp (hw_cd N)).continuous] with x h1 h2 h3
        rw [h1, h2, h3]; rfl
      have hodd : ∀ x, (h ∘ w N) (-x) = -(h ∘ w N) x := fun x ↦ by
        have hw_odd : w N (-x) = -w N x := by
          simp only [w, sineModeIterDeriv_zero_neg, mul_neg, Finset.sum_neg_distrib]
        dsimp [h]; rw [hw_odd, spdeDriftFun_neg]
      have hper : ∀ x, (h ∘ w N) (x + 2) = (h ∘ w N) x := fun x ↦ by
        have hw_per : w N (x + 2) = w N x := by simp only [w, sineModeIterDeriv_zero_add_two]
        dsimp; rw [hw_per]
      have hbc := iterate_deriv_even_zero_one_of_odd_periodic (hh.comp (hw_cd N)) hodd hper
      have hbessel := sum_dirichletEig_pow_mul_sq_le_integral_iterate_deriv
        (hh.comp (hw_cd N)) hbc (r + 1) M_cut
      have hcongr : ∑ k ∈ Finset.range M_cut,
          (dirichletEig k) ^ ((r + 1 : ℕ) : ℝ) *
            (sineBasis.repr (spdeDriftOp ε δ γ K (sineBasis.galerkinProj N v)) k) ^ 2 =
          ∑ k ∈ Finset.range M_cut, (dirichletEig k) ^ (r + 1) *
            (Real.sqrt 2 * ∫ x in (0 : ℝ)..1,
              TauCeti.PDE.dirichletSineMode k x * (h ∘ w N) x) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Real.rpow_natCast, hF_eq, repr_toStateSpaceOfCont (hh.comp (hw_cd N)).continuous k]
      rw [hcongr]
      refine hbessel.trans ?_
      have hpt : ∀ x : ℝ, (deriv^[r + 1] (h ∘ w N) x) ^ 2 ≤
          2 * C₀ ^ 2 * (1 + (deriv^[r + 1] (w N) x) ^ 2) := fun x ↦ by
        have hc := hC₀ (hw_cd N) (hw_bd N) x
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
        rw [sq_abs, mul_pow] at hsq
        have h12 : (1 + |deriv^[r + 1] (w N) x|) ^ 2 ≤
            2 * (1 + (deriv^[r + 1] (w N) x) ^ 2) := by
          have := sq_nonneg (1 - |deriv^[r + 1] (w N) x|)
          rw [← sq_abs (deriv^[r + 1] (w N) x)]; nlinarith
        nlinarith [sq_nonneg C₀]
      have hc1 : Continuous (deriv^[r + 1] (h ∘ w N)) :=
        (contDiff_iterate_deriv (hh.comp (hw_cd N)) (r + 1)).continuous
      have hc2 : Continuous (deriv^[r + 1] (w N)) :=
        (contDiff_iterate_deriv (hw_cd N) (r + 1)).continuous
      have hint_le := intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun x ↦ (deriv^[r + 1] (h ∘ w N) x) ^ 2).intervalIntegrable
          (μ := volume) 0 1)
        ((by fun_prop : Continuous fun x ↦
          2 * C₀ ^ 2 * (1 + (deriv^[r + 1] (w N) x) ^ 2)).intervalIntegrable (μ := volume) 0 1)
        fun x _ ↦ hpt x
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (intervalIntegrable_const (μ := volume))
        ((by fun_prop : Continuous fun x ↦ (deriv^[r + 1] (w N) x) ^ 2).intervalIntegrable
          (μ := volume) 0 1),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint_le
      exact hint_le.trans (mul_le_mul_of_nonneg_left
        (by linarith [hw_L2_r1 N]) (by positivity))
    have hF_cont : Continuous (spdeDriftOp ε δ γ K) :=
      (continuous_spdeDriftOp ε δ γ K).comp
        ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
    have hF_tend : Tendsto (fun N ↦ spdeDriftOp ε δ γ K (sineBasis.galerkinProj N v)) atTop
        (𝓝 (spdeDriftOp ε δ γ K v)) :=
      (hF_cont.tendsto v).comp (sineBasis.tendsto_galerkinProj v)
    have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range M_cut,
        (dirichletEig k) ^ ((r + 1 : ℕ) : ℝ) *
          (sineBasis.repr (spdeDriftOp ε δ γ K (sineBasis.galerkinProj N v)) k) ^ 2) atTop
        (𝓝 (∑ k ∈ Finset.range M_cut, (dirichletEig k) ^ ((r + 1 : ℕ) : ℝ) *
          (sineBasis.repr (spdeDriftOp ε δ γ K v) k) ^ 2)) := by
      have hc_sum : Continuous fun z : StateSpace ↦ ∑ k ∈ Finset.range M_cut,
          (dirichletEig k) ^ ((r + 1 : ℕ) : ℝ) * (⟪sineBasis k, z⟫_ℝ) ^ 2 := by fun_prop
      simpa only [Function.comp_def, sineBasis.repr_apply_apply] using
        (hc_sum.tendsto (spdeDriftOp ε δ γ K v)).comp hF_tend
    exact le_of_tendsto hsum_tend (Eventually.of_forall hN_le)
  have hs_out : Summable fun k : ℕ ↦ (dirichletEig k) ^ ((r + 1 : ℕ) : ℝ) *
      (sineBasis.repr (spdeDriftOp ε δ γ K v) k) ^ 2 :=
    summable_of_sum_range_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)) hfin_cut
  exact ⟨(sineBasis.inSpectralSpace_iff dirichletEig _ _).mpr hs_out, by
    rw [sineBasis.spectralNormSq_def]
    exact hs_out.tsum_le_of_sum_range_le hfin_cut⟩

private lemma spectralNormSq_add_le_two {m : ℝ} {a b : StateSpace}
    (ha : sineBasis.InSpectralSpace dirichletEig m a)
    (hb : sineBasis.InSpectralSpace dirichletEig m b) :
    sineBasis.spectralNormSq dirichletEig m (a + b) ≤
      2 * sineBasis.spectralNormSq dirichletEig m a +
        2 * sineBasis.spectralNormSq dirichletEig m b := by
  have hs := sineBasis.inSpectralSpace_add dirichletEig_nonneg m ha hb
  rw [sineBasis.inSpectralSpace_iff] at ha hb hs
  rw [sineBasis.spectralNormSq_def, sineBasis.spectralNormSq_def, sineBasis.spectralNormSq_def,
    ← tsum_mul_left, ← tsum_mul_left, ← (ha.mul_left 2).tsum_add (hb.mul_left 2)]
  refine hs.tsum_le_tsum (fun k ↦ ?_) ((ha.mul_left 2).add (hb.mul_left 2))
  simp only [map_add, lp.coeFn_add, Pi.add_apply]
  have hsq : (sineBasis.repr a k + sineBasis.repr b k) ^ 2 ≤
      2 * (sineBasis.repr a k) ^ 2 + 2 * (sineBasis.repr b k) ^ 2 := by
    nlinarith [sq_nonneg (sineBasis.repr a k - sineBasis.repr b k)]
  linarith [mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (dirichletEig_nonneg k) m)]

/-- Duhamel Sobolev bootstrap: any mild solution with smooth Dirichlet initial state and uniformly
`H^m`-bounded forcing `z` belongs to `H^m` uniformly on `[0, T]` for every `m : ℕ`. -/
theorem uniform_spectralNormSq_of_mild_spde {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M : ℝ} (hK : 0 < K) (hM : M ≠ 0)
    {u₀ : StateSpace} (hu₀ : IsSmoothDirichletState u₀)
    {z u : ℝ≥0 → StateSpace} (hz0 : z 0 = 0)
    (hz : ∀ (m : ℕ) (T : ℝ≥0), ∃ Bz ≥ 0, ∀ t ≤ T,
      sineBasis.InSpectralSpace dirichletEig (m : ℝ) (z t) ∧
        sineBasis.spectralNormSq dirichletEig (m : ℝ) (z t) ≤ Bz)
    (hu : IsMildSemilinearSolution (spdeSemigroup K M hK.le)
      (fun _ ↦ spdeDriftOp ε δ γ K) u₀ z u)
    (m : ℕ) (T : ℝ≥0) :
    ∃ Bu ≥ 0, ∀ t ≤ T,
      sineBasis.InSpectralSpace dirichletEig (m : ℝ) (u t) ∧
        sineBasis.spectralNormSq dirichletEig (m : ℝ) (u t) ≤ Bu := by
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) T) (hu.continuous.norm.pow 2).continuousOn
    refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
    rw [Nat.cast_zero]
    refine ⟨sineBasis.inSpectralSpace_zero_exp dirichletEig (u t), ?_⟩
    rw [← sineBasis.spectralNorm_sq dirichletEig_nonneg 0 (u t), sineBasis.spectralNorm_zero_exp]
    have hCt : ‖(‖u t‖ ^ 2)‖ ≤ C := hC t ⟨(zero_le : 0 ≤ t), ht⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hCt
    exact hCt.trans (le_max_left C 0)
  | succ m ih =>
    obtain ⟨Bu, hBu_nn, hBu⟩ := ih
    obtain ⟨Bz, hBz_nn, hBz⟩ := hz (m + 1) T
    have hCF_ex : ∃ CF ≥ 0, ∀ s ≤ T, ∀ M_cut : ℕ,
        ∑ k ∈ Finset.range M_cut, (dirichletEig k) ^ (m : ℝ) *
          (sineBasis.repr (spdeDriftOp ε δ γ K (u s)) k) ^ 2 ≤ CF := by
      rcases m with _ | r
      · refine ⟨(spdeDriftLipConst ε γ K) ^ 2 * Bu, by positivity, fun s hs M_cut ↦ ?_⟩
        have hs0 := (sineBasis.inSpectralSpace_iff dirichletEig 0
          (spdeDriftOp ε δ γ K (u s))).mp
          (sineBasis.inSpectralSpace_zero_exp dirichletEig (spdeDriftOp ε δ γ K (u s)))
        have hle1 : ∑ k ∈ Finset.range M_cut, (dirichletEig k) ^ (0 : ℝ) *
            (sineBasis.repr (spdeDriftOp ε δ γ K (u s)) k) ^ 2 ≤
            ‖spdeDriftOp ε δ γ K (u s)‖ ^ 2 := by
          refine (hs0.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq ?_
          rw [← sineBasis.spectralNormSq_def,
            ← sineBasis.spectralNorm_sq dirichletEig_nonneg 0, sineBasis.spectralNorm_zero_exp]
        have hlip := norm_spdeDriftOp_sub_le ε δ γ K (u s) 0
        rw [spdeDriftOp_zero, sub_zero, sub_zero] at hlip
        have hu_sq : ‖u s‖ ^ 2 ≤ Bu := by
          have h := (hBu s hs).2
          rwa [Nat.cast_zero, ← sineBasis.spectralNorm_sq dirichletEig_nonneg 0,
            sineBasis.spectralNorm_zero_exp] at h
        have hle1' : ∑ k ∈ Finset.range M_cut, (dirichletEig k) ^ ((0 : ℕ) : ℝ) *
            (sineBasis.repr (spdeDriftOp ε δ γ K (u s)) k) ^ 2 ≤
            ‖spdeDriftOp ε δ γ K (u s)‖ ^ 2 := by simpa using hle1
        exact hle1'.trans
          ((pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans (by rw [mul_pow]; gcongr))
      · obtain ⟨CF, hCF_nn, hCF⟩ := exists_spectralNormSq_spdeDriftOp_le hε hε1 hδ γ K r hBu_nn
        refine ⟨CF, hCF_nn, fun s hs M_cut ↦ ?_⟩
        obtain ⟨hs_in, hs_bd⟩ := hCF (u s) (hBu s hs).1 (hBu s hs).2
        rw [sineBasis.inSpectralSpace_iff] at hs_in
        rw [sineBasis.spectralNormSq_def] at hs_bd
        exact (hs_in.sum_le_tsum _ fun k _ ↦
          mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)).trans hs_bd
    obtain ⟨CF, hCF_nn, hCF⟩ := hCF_ex
    let BD : ℝ := (2 * M ^ 2 / K) * (T : ℝ) * CF
    have hBD_nn : 0 ≤ BD := by dsimp [BD]; positivity
    let B0 : ℝ := sineBasis.spectralNormSq dirichletEig ((m + 1 : ℕ) : ℝ) u₀
    have hB0_nn : 0 ≤ B0 := sineBasis.spectralNormSq_nonneg dirichletEig_nonneg _ u₀
    refine ⟨4 * B0 + 4 * BD + 2 * Bz, by positivity, fun t ht ↦ ?_⟩
    let S0 : StateSpace := (spdeSemigroup K M hK.le) t u₀
    let D : StateSpace := ∫ s in (0 : ℝ)..(t : ℝ),
      (spdeSemigroup K M hK.le).realOperator ((t : ℝ) - s)
        (spdeDriftOp ε δ γ K (u s.toNNReal))
    have hu_eq : u t = (S0 + D) + z t := by
      have heq := hu.eq_at t
      rw [mildSemilinearPicard_of_apply_zero_eq_zero _ _ _ hz0] at heq
      exact heq
    have hS0_in : sineBasis.InSpectralSpace dirichletEig ((m + 1 : ℕ) : ℝ) S0 ∧
        sineBasis.spectralNormSq dirichletEig ((m + 1 : ℕ) : ℝ) S0 ≤ B0 := by
      have hs0 := (sineBasis.inSpectralSpace_iff dirichletEig ((m + 1 : ℕ) : ℝ) u₀).mp
        (hu₀ (m + 1))
      have hterm : ∀ k : ℕ, (dirichletEig k) ^ ((m + 1 : ℕ) : ℝ) * (sineBasis.repr S0 k) ^ 2 ≤
          (dirichletEig k) ^ ((m + 1 : ℕ) : ℝ) * (sineBasis.repr u₀ k) ^ 2 := fun k ↦ by
        simp only [S0]
        rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_apply,
          HilbertBasis.repr_spectralSemigroupOp, max_eq_left t.coe_nonneg, mul_pow]
        have hexp1 : (Real.exp (-spdeEigenvalue K M k * (t : ℝ))) ^ 2 ≤ 1 := by
          have hle1 : Real.exp (-spdeEigenvalue K M k * (t : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (spdeEigenvalue_nonneg hK.le M k)) t.coe_nonneg)
          nlinarith [Real.exp_pos (-spdeEigenvalue K M k * (t : ℝ))]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (sineBasis.repr u₀ k)])
          (Real.rpow_nonneg (dirichletEig_nonneg k) _)
      have hS0_s := Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)) hterm hs0
      exact ⟨(sineBasis.inSpectralSpace_iff dirichletEig _ _).mpr hS0_s, by
        dsimp [B0]; rw [sineBasis.spectralNormSq_def, sineBasis.spectralNormSq_def]
        exact hS0_s.tsum_le_tsum hterm hs0⟩
    have hD_in : sineBasis.InSpectralSpace dirichletEig ((m + 1 : ℕ) : ℝ) D ∧
        sineBasis.spectralNormSq dirichletEig ((m + 1 : ℕ) : ℝ) D ≤ BD := by
      have hF_cont : Continuous (spdeDriftOp ε δ γ K) :=
        (continuous_spdeDriftOp ε δ γ K).comp
          ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
      have hFu_cont : Continuous fun s : ℝ ↦ spdeDriftOp ε δ γ K (u s.toNNReal) :=
        hF_cont.comp (hu.continuous.comp continuous_real_toNNReal)
      have hduhamel_cont : Continuous fun s : ℝ ↦
          (spdeSemigroup K M hK.le).realOperator ((t : ℝ) - s)
            (spdeDriftOp ε δ γ K (u s.toNNReal)) := by
        simp_rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_realOperator]
        exact continuous_spectral_duhamel sineBasis (spdeEigenvalue K M)
          (spdeEigenvalue_nonneg hK.le M) hFu_cont (t : ℝ)
      have hD_cut : ∀ M_cut : ℕ, ∑ k ∈ Finset.range M_cut,
          (dirichletEig k) ^ ((m + 1 : ℕ) : ℝ) * (sineBasis.repr D k) ^ 2 ≤ BD := fun M_cut ↦ by
        have hmode_bd : ∀ k : ℕ,
            (dirichletEig k) ^ ((m + 1 : ℕ) : ℝ) * (sineBasis.repr D k) ^ 2 ≤
              (2 * M ^ 2 / K) * ∫ s in (0 : ℝ)..(t : ℝ),
                (dirichletEig k) ^ (m : ℝ) *
                  (sineBasis.repr (spdeDriftOp ε δ γ K (u s.toNNReal)) k) ^ 2 := fun k ↦ by
          let α : ℝ := spdeEigenvalue K M k
          have hα_pos : 0 < α := spdeEigenvalue_pos hK hM k
          let fk : ℝ → ℝ := fun s ↦ sineBasis.repr (spdeDriftOp ε δ γ K (u s.toNNReal)) k
          have hfk_cont : Continuous fk := by
            have heq : fk = fun s ↦ ⟪sineBasis k, spdeDriftOp ε δ γ K (u s.toNNReal)⟫_ℝ :=
              funext fun s ↦ sineBasis.repr_apply_apply _ k
            rw [heq]; exact continuous_const.inner hFu_cont
          have hrepr_D : sineBasis.repr D k =
              ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * ((t : ℝ) - s)) * fk s := by
            have hcomm := (innerSL ℝ (sineBasis k)).intervalIntegral_comp_comm
              (hduhamel_cont.intervalIntegrable (μ := volume) 0 (t : ℝ))
            rw [sineBasis.repr_apply_apply]
            simp only [D]
            rw [← innerSL_apply_apply, ← hcomm,
              intervalIntegral.integral_of_le t.coe_nonneg,
              intervalIntegral.integral_of_le t.coe_nonneg]
            refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
            change ⟪sineBasis k, (spdeSemigroup K M hK.le).realOperator ((t : ℝ) - s)
              (spdeDriftOp ε δ γ K (u s.toNNReal))⟫_ℝ = _
            rw [← sineBasis.repr_apply_apply, spdeSemigroup_def,
              HilbertBasis.spectralSemigroup_realOperator, HilbertBasis.repr_spectralSemigroupOp,
              max_eq_left (sub_nonneg.mpr hs.2)]
          let Ik : ℝ := sineBasis.repr D k
          let ck : ℝ := 2 * α * Ik
          have hexp2_le : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-2 * α * ((t : ℝ) - s)) ≤
              (2 * α)⁻¹ := by
            have hGd : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
                HasDerivAt (fun r : ℝ ↦ (2 * α)⁻¹ * Real.exp (-2 * α * ((t : ℝ) - r)))
                  (Real.exp (-2 * α * ((t : ℝ) - s))) s := fun s _ ↦ by
              have hd :=
                ((((hasDerivAt_id s).const_sub (t : ℝ)).const_mul (-2 * α)).exp).const_mul (2 * α)⁻¹
              dsimp only [id] at hd
              exact hd.congr_deriv (by field_simp [hα_pos.ne'])
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
              ((by fun_prop : Continuous fun s : ℝ ↦
                Real.exp (-2 * α * ((t : ℝ) - s))).intervalIntegrable (μ := volume) 0 (t : ℝ))]
            rw [sub_self, mul_zero, Real.exp_zero, mul_one]
            linarith [mul_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 2 * α))
              (Real.exp_pos (-2 * α * ((t : ℝ) - 0))).le]
          have hsq_nonneg : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ),
              (fk s - ck * Real.exp (-α * ((t : ℝ) - s))) ^ 2 :=
            intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ sq_nonneg _
          have hexp_quad : ∫ s in (0 : ℝ)..(t : ℝ),
              (fk s - ck * Real.exp (-α * ((t : ℝ) - s))) ^ 2 =
              (∫ s in (0 : ℝ)..(t : ℝ), (fk s) ^ 2) - 2 * ck * Ik +
                ck ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-2 * α * ((t : ℝ) - s)) := by
            have hfn : (fun s : ℝ ↦ (fk s - ck * Real.exp (-α * ((t : ℝ) - s))) ^ 2) =
                fun s ↦ ((fk s) ^ 2 - (2 * ck) * (Real.exp (-α * ((t : ℝ) - s)) * fk s)) +
                  ck ^ 2 * Real.exp (-2 * α * ((t : ℝ) - s)) := by
              ext s
              have he2 : (Real.exp (-α * ((t : ℝ) - s))) ^ 2 =
                  Real.exp (-2 * α * ((t : ℝ) - s)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
              calc (fk s - ck * Real.exp (-α * ((t : ℝ) - s))) ^ 2
                  = (fk s) ^ 2 - (2 * ck) * (Real.exp (-α * ((t : ℝ) - s)) * fk s) +
                      ck ^ 2 * (Real.exp (-α * ((t : ℝ) - s))) ^ 2 := by ring
                _ = _ := by rw [he2]
            rw [hfn, intervalIntegral.integral_add
              ((by fun_prop : Continuous fun s ↦
                (fk s) ^ 2 - (2 * ck) * (Real.exp (-α * ((t : ℝ) - s)) * fk s)).intervalIntegrable
                (μ := volume) 0 (t : ℝ))
              ((by fun_prop : Continuous fun s ↦
                ck ^ 2 * Real.exp (-2 * α * ((t : ℝ) - s))).intervalIntegrable
                (μ := volume) 0 (t : ℝ)),
              intervalIntegral.integral_sub
                ((by fun_prop : Continuous fun s ↦ (fk s) ^ 2).intervalIntegrable
                  (μ := volume) 0 (t : ℝ))
                ((by fun_prop : Continuous fun s ↦
                  (2 * ck) * (Real.exp (-α * ((t : ℝ) - s)) * fk s)).intervalIntegrable
                  (μ := volume) 0 (t : ℝ)),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              ← hrepr_D]
          have hcs_k : 2 * α * Ik ^ 2 ≤ ∫ s in (0 : ℝ)..(t : ℝ), (fk s) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hexp2_le (sq_nonneg ck)
            have h2 : ck ^ 2 * (2 * α)⁻¹ = 2 * α * Ik ^ 2 := by
              simp only [ck]; field_simp [hα_pos.ne']
            have h3 : 2 * ck * Ik = 4 * α * Ik ^ 2 := by simp only [ck]; ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left hcs_k
            (mul_nonneg (by positivity : 0 ≤ 2 * M ^ 2 / K)
              (Real.rpow_nonneg (dirichletEig_nonneg k) (m : ℝ)))
          have hlhs : (2 * M ^ 2 / K * (dirichletEig k) ^ (m : ℝ)) * (2 * α * Ik ^ 2) =
              (dirichletEig k) ^ ((m + 1 : ℕ) : ℝ) * Ik ^ 2 := by
            simp only [α]; rw [spdeEigenvalue_apply, Nat.cast_add, Nat.cast_one,
              Real.rpow_add (dirichletEig_pos k), Real.rpow_one]
            field_simp [hK.ne', hM]; ring
          have hrhs : (2 * M ^ 2 / K * (dirichletEig k) ^ (m : ℝ)) *
              (∫ s in (0 : ℝ)..(t : ℝ), (fk s) ^ 2) =
              (2 * M ^ 2 / K) * ∫ s in (0 : ℝ)..(t : ℝ),
                (dirichletEig k) ^ (m : ℝ) * (fk s) ^ 2 := by
            rw [mul_assoc, intervalIntegral.integral_const_mul]
          rwa [hlhs, hrhs] at hmul
        have hf_sum_cont : Continuous fun s : ℝ ↦ ∑ k ∈ Finset.range M_cut,
            (dirichletEig k) ^ (m : ℝ) *
              (sineBasis.repr (spdeDriftOp ε δ γ K (u s.toNNReal)) k) ^ 2 := by
          have hc : Continuous fun s : ℝ ↦ ∑ k ∈ Finset.range M_cut,
              (dirichletEig k) ^ (m : ℝ) *
                (⟪sineBasis k, spdeDriftOp ε δ γ K (u s.toNNReal)⟫_ℝ) ^ 2 := by fun_prop
          simpa only [sineBasis.repr_apply_apply] using hc
        calc ∑ k ∈ Finset.range M_cut,
              (dirichletEig k) ^ ((m + 1 : ℕ) : ℝ) * (sineBasis.repr D k) ^ 2
            ≤ ∑ k ∈ Finset.range M_cut, (2 * M ^ 2 / K) * ∫ s in (0 : ℝ)..(t : ℝ),
                (dirichletEig k) ^ (m : ℝ) *
                  (sineBasis.repr (spdeDriftOp ε δ γ K (u s.toNNReal)) k) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hmode_bd k
          _ = (2 * M ^ 2 / K) * ∫ s in (0 : ℝ)..(t : ℝ),
                (∑ k ∈ Finset.range M_cut, (dirichletEig k) ^ (m : ℝ) *
                  (sineBasis.repr (spdeDriftOp ε δ γ K (u s.toNNReal)) k) ^ 2) := by
              rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ ↦ by
                have hc : Continuous fun s : ℝ ↦ (dirichletEig k) ^ (m : ℝ) *
                    (⟪sineBasis k, spdeDriftOp ε δ γ K (u s.toNNReal)⟫_ℝ) ^ 2 := by fun_prop
                simpa only [sineBasis.repr_apply_apply] using
                  hc.intervalIntegrable (μ := volume) 0 (t : ℝ)]
          _ ≤ (2 * M ^ 2 / K) * ∫ _ in (0 : ℝ)..(t : ℝ), CF := by
              refine mul_le_mul_of_nonneg_left
                (intervalIntegral.integral_mono_on t.coe_nonneg
                  (hf_sum_cont.intervalIntegrable (μ := volume) 0 (t : ℝ))
                  (intervalIntegrable_const (μ := volume))
                  fun s hs ↦
                    hCF s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) M_cut)
                (by positivity)
          _ ≤ BD := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
              dsimp [BD]
              have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
              nlinarith [mul_le_mul_of_nonneg_right htT hCF_nn,
                show 0 ≤ 2 * M ^ 2 / K by positivity]
      have hsD : Summable fun k : ℕ ↦
          (dirichletEig k) ^ ((m + 1 : ℕ) : ℝ) * (sineBasis.repr D k) ^ 2 :=
        summable_of_sum_range_le
          (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)) hD_cut
      exact ⟨(sineBasis.inSpectralSpace_iff dirichletEig _ _).mpr hsD, by
        rw [sineBasis.spectralNormSq_def]
        exact hsD.tsum_le_of_sum_range_le hD_cut⟩
    have hSD_in := sineBasis.inSpectralSpace_add dirichletEig_nonneg _ hS0_in.1 hD_in.1
    have hSD_bd := spectralNormSq_add_le_two hS0_in.1 hD_in.1
    have hut_in := sineBasis.inSpectralSpace_add dirichletEig_nonneg _ hSD_in (hBz t ht).1
    have hut_bd := spectralNormSq_add_le_two hSD_in (hBz t ht).1
    rw [hu_eq]
    exact ⟨hut_in, by linarith [hS0_in.2, hD_in.2, (hBz t ht).2]⟩

private lemma dirichletEig_pow_mul_exp_le (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    (dirichletEig k) ^ m * Real.exp (-dirichletEig k * ρ) ≤ (m.factorial : ℝ) / ρ ^ m := by
  let u : ℝ := dirichletEig k * ρ
  have hu_nn : 0 ≤ u := mul_nonneg (dirichletEig_nonneg k) hρ.le
  have hterm : u ^ m / (m.factorial : ℝ) ≤ Real.exp u :=
    (Finset.single_le_sum (fun j _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (Real.sum_le_exp_of_nonneg hu_nn (m + 1))
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h1 : (dirichletEig k) ^ m * ρ ^ m ≤ (m.factorial : ℝ) * Real.exp u := by
    have h1' : u ^ m ≤ Real.exp u * (m.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp hterm
    dsimp [u] at h1' ⊢
    rw [← mul_pow]; linarith
  have h2 : (dirichletEig k) ^ m ≤ ((m.factorial : ℝ) / ρ ^ m) * Real.exp u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρ m)]; linarith
  calc (dirichletEig k) ^ m * Real.exp (-dirichletEig k * ρ)
      = (dirichletEig k) ^ m * Real.exp (-u) := by dsimp [u]; rw [neg_mul]
    _ ≤ (((m.factorial : ℝ) / ρ ^ m) * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (m.factorial : ℝ) / ρ ^ m := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Uniform `H^m` bound on `spdeStocConv` over `[0, T]` on `goodBrownianEvent B`. -/
theorem isSmoothDirichletState_spdeStocConv {Ω : Type*} {K M ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) (m : ℕ) (T : ℝ≥0) :
    ∃ Bz ≥ 0, ∀ t ≤ T,
      sineBasis.InSpectralSpace dirichletEig (m : ℝ) (spdeStocConv K M ρ B t ω) ∧
        sineBasis.spectralNormSq dirichletEig (m : ℝ) (spdeStocConv K M ρ B t ω) ≤ Bz := by
  let N : ℕ := Nat.ceil (T : ℝ)
  have hTN : T ≤ (N : ℝ≥0) := by exact_mod_cast Nat.le_ceil (T : ℝ)
  let C1 : ℝ := (2 * goodBrownianConst B N ω) ^ 2 * (((m + 2).factorial : ℝ) / ρ ^ (m + 2))
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hs_exp : Summable fun k : ℕ ↦ Real.exp (-dirichletEig k * ρ) := by
    refine (summable_exp_neg_dirichletEig (mul_pos two_pos (half_pos hρ))).congr fun k ↦ ?_
    congr 1; ring
  refine ⟨C1 * ∑' k : ℕ, Real.exp (-dirichletEig k * ρ),
    mul_nonneg hC1_nn (tsum_nonneg fun _ ↦ (Real.exp_pos _).le), fun t ht ↦ ?_⟩
  have hterm : ∀ k : ℕ, (dirichletEig k) ^ (m : ℝ) *
      (sineBasis.repr (spdeStocConv K M ρ B t ω) k) ^ 2 ≤
      C1 * Real.exp (-dirichletEig k * ρ) := fun k ↦ by
    rw [Real.rpow_natCast, repr_spdeStocConv, ← sq_abs]
    have hbd := abs_stocConvMode_le (M := M) hK hρ hω (ht.trans hTN) k
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hbd 2
    have hk4 : ((k : ℝ) + 1) ^ 4 ≤ (dirichletEig k) ^ 2 := by
      rw [dirichletEig_apply, ← pow_mul]
      have h1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * π := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [Real.pi_gt_d2]
      exact pow_le_pow_left₀ (by positivity) h1 4
    have hexp_split : (Real.exp (-dirichletEig k * ρ)) ^ 2 =
        Real.exp (-dirichletEig k * ρ) * Real.exp (-dirichletEig k * ρ) := sq _
    calc (dirichletEig k) ^ m * |stocConvMode K M ρ B k t ω| ^ 2
        ≤ (dirichletEig k) ^ m * ((2 * goodBrownianConst B N ω) ^ 2 *
            (((k : ℝ) + 1) ^ 4 * (Real.exp (-dirichletEig k * ρ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq.trans_eq (by ring)) (pow_nonneg (dirichletEig_nonneg k) m)
      _ ≤ (dirichletEig k) ^ m * ((2 * goodBrownianConst B N ω) ^ 2 *
            ((dirichletEig k) ^ 2 * (Real.exp (-dirichletEig k * ρ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk4 (sq_nonneg _))
              (sq_nonneg _))
            (pow_nonneg (dirichletEig_nonneg k) m)
      _ = (2 * goodBrownianConst B N ω) ^ 2 *
            ((dirichletEig k) ^ (m + 2) * Real.exp (-dirichletEig k * ρ)) *
            Real.exp (-dirichletEig k * ρ) := by rw [hexp_split, pow_add]; ring
      _ ≤ C1 * Real.exp (-dirichletEig k * ρ) := by
          dsimp [C1]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (dirichletEig_pow_mul_exp_le (m + 2) hρ k) (sq_nonneg _))
            (Real.exp_pos _).le
  have hs := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _))
    hterm (hs_exp.mul_left C1)
  exact ⟨(sineBasis.inSpectralSpace_iff dirichletEig _ _).mpr hs, by
    rw [sineBasis.spectralNormSq_def]
    exact (hs.tsum_le_tsum hterm (hs_exp.mul_left C1)).trans_eq tsum_mul_left⟩

/-- On `goodBrownianEvent B`, `spdeMildSol` belongs to `IsSmoothDirichletState` for all `t ≥ 0`
whenever `IsSmoothDirichletState u₀`. -/
theorem isSmoothDirichletState_spdeMildSol {Ω : Type*} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    {u₀ : StateSpace} (hu₀ : IsSmoothDirichletState u₀)
    {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) (t : ℝ≥0) :
    IsSmoothDirichletState (spdeMildSol ε δ γ K M ρ u₀ B t ω) := fun m ↦ by
  obtain ⟨Bu, _, hBu⟩ := uniform_spectralNormSq_of_mild_spde hε hε1 hδ γ hK hM hu₀
    (spdeStocConv_zero K M ρ B ω)
    (fun r T ↦ isSmoothDirichletState_spdeStocConv hK.le hρ hω r T)
    (isMildSemilinearSolution_spdeMildSol ε δ γ hK.le M ρ u₀ B ω) m t
  exact (hBu t le_rfl).1

/-- Pointwise canonical trigonometric representative `X(x, t, ω)` of `spdeMildSol`. -/
noncomputable abbrev spdePointwise {Ω : Type*} (ε δ γ K M ρ : ℝ) (u₀ : StateSpace)
    (B : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (x : ℝ) : ℝ :=
  sineSeriesEval (spdeMildSol ε δ γ K M ρ u₀ B t ω) x

/-- Pointwise spatial-derivative colored Wiener process
`W^{∂ρ}(x, t) = ∑_{k≥0} (Q_{∂ρ}^{1/2} e_k)(x) (B_k(t) - B_k(0))` (`\label{eq:6.2}`, `tex:585`). -/
noncomputable def wPartialRho {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (ω : Ω)
    (x : ℝ) : ℝ :=
  if 0 < ρ then
    (goodBrownianEvent B).indicator
      (fun ω' ↦ ∑' k : ℕ, qPartialHalfVec ρ k x * (B k t ω' - B k 0 ω')) ω
  else 0

private lemma repr_spdeStocConv_zero_one {Ω : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) (t : ℝ≥0) (k : ℕ) :
    sineBasis.repr (spdeStocConv 0 1 ρ B t ω) k =
      Real.exp (-dirichletEig k * ρ) * (B k t ω - B k 0 ω) := by
  rw [repr_spdeStocConv, stocConvMode_eq_ornsteinUhlenbeckPathwise le_rfl hρ hω t k,
    ornsteinUhlenbeckPathwise_apply, spdeEigenvalue_apply]
  simp

private lemma wPartialRho_eq_deriv_stocConv_zero_one {Ω : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) (t : ℝ≥0) :
    wPartialRho B ρ t ω = deriv (sineSeriesEval (spdeStocConv 0 1 ρ B t ω)) := by
  have hsm : IsSmoothDirichletState (spdeStocConv 0 1 ρ B t ω) := fun m ↦ by
    obtain ⟨_, _, hB⟩ := isSmoothDirichletState_spdeStocConv (M := 1) le_rfl hρ hω m t
    exact (hB t le_rfl).1
  ext x
  have hiter := (contDiff_and_iterate_deriv_sineSeriesEval hsm).2 1 x
  rw [Function.iterate_one] at hiter
  rw [hiter]
  simp only [wPartialRho, hρ, ↓reduceIte, Set.indicator_of_mem hω,
    repr_spdeStocConv_zero_one hρ hω t, qPartialHalfVec_apply, sineModeIterDeriv_one]
  exact tsum_congr fun k ↦ by ring

private lemma integral_deriv_mul_compactSupport {g φ : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hφ : IsCompactlySupportedSmooth01 φ) :
    ∫ x in (0 : ℝ)..1, deriv g x * φ x = ∫ x in (0 : ℝ)..1, g x * (-deriv φ x) := by
  obtain ⟨hφ0, hφ1⟩ := iterate_deriv_zero_one_of_compactSupport hφ 0
  simp only [Function.iterate_zero, id_eq] at hφ0 hφ1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := φ) (v := g) (u' := deriv φ) (v' := deriv g)
    (fun x _ ↦ ((contDiff_infty_iff_deriv.mp hφ.contDiff).1 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ ((contDiff_infty_iff_deriv.mp hg).1 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ ((contDiff_infty_iff_deriv.mp hφ.contDiff).1 x).hasDerivAt)
    (fun x _ ↦ ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt)
    ((contDiff_infty_iff_deriv.mp hφ.contDiff).2.continuous.intervalIntegrable (μ := volume) 0 1)
    ((contDiff_infty_iff_deriv.mp hg).2.continuous.intervalIntegrable (μ := volume) 0 1)
  have hcomm : ∫ x in (0 : ℝ)..1, deriv g x * φ x = ∫ x in (0 : ℝ)..1, φ x * deriv g x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hcomm, hibp, hφ0, hφ1, zero_mul, zero_mul, sub_self, zero_sub,
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- **Theorem 3.3 (`\label{thm:61}`, pathwise form on `goodBrownianEvent B`)**:
when `IsSmoothDirichletState u₀`, `spdePointwise` is `C^∞` in `x`, agrees a.e. on `(0, 1)` with
`spdeMildSol`, and `∂_x X(x, t)` satisfies the weak SPDE `(3.1)` against every
`φ ∈ C_c^∞((0, 1))`. -/
theorem spdePointwise_deriv_weak_spde {Ω : Type*} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    {u₀ : StateSpace} (hu₀ : IsSmoothDirichletState u₀)
    {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) :
    (∀ t : ℝ≥0, ContDiff ℝ (⊤ : ℕ∞) (spdePointwise ε δ γ K M ρ u₀ B t ω) ∧
      spdePointwise ε δ γ K M ρ u₀ B t ω =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        ⇑(spdeMildSol ε δ γ K M ρ u₀ B t ω)) ∧
    ∀ (t : ℝ≥0) {φ : ℝ → ℝ}, IsCompactlySupportedSmooth01 φ →
      ∫ x in (0 : ℝ)..1, deriv (spdePointwise ε δ γ K M ρ u₀ B t ω) x * φ x =
        (∫ x in (0 : ℝ)..1, deriv (spdePointwise ε δ γ K M ρ u₀ B 0 ω) x * φ x) +
        (K / (4 * M ^ 2)) * (∫ s in (0 : ℝ)..(t : ℝ),
          ∫ x in (0 : ℝ)..1,
            deriv^[2] (deriv (spdePointwise ε δ γ K M ρ u₀ B s.toNNReal ω)) x * φ x) +
        2 * K * (∫ s in (0 : ℝ)..(t : ℝ),
          ∫ x in (0 : ℝ)..1,
            deriv (spdePointwise ε δ γ K M ρ u₀ B s.toNNReal ω) x * φ x) +
        (∫ s in (0 : ℝ)..(t : ℝ),
          ∫ x in (0 : ℝ)..1,
            deriv (drift ε δ γ) (spdePointwise ε δ γ K M ρ u₀ B s.toNNReal ω x) *
              deriv (spdePointwise ε δ γ K M ρ u₀ B s.toNNReal ω) x * φ x) +
        ∫ x in (0 : ℝ)..1, wPartialRho B ρ t ω x * φ x := by
  let Xu : ℝ≥0 → StateSpace := fun s ↦ spdeMildSol ε δ γ K M ρ u₀ B s ω
  let Xp : ℝ≥0 → ℝ → ℝ := fun s ↦ spdePointwise ε δ γ K M ρ u₀ B s ω
  have hsm : ∀ s : ℝ≥0, IsSmoothDirichletState (Xu s) :=
    isSmoothDirichletState_spdeMildSol hε hε1 hδ γ hK hM hρ hu₀ hω
  have hcd : ∀ s : ℝ≥0, ContDiff ℝ (⊤ : ℕ∞) (Xp s) := fun s ↦
    (contDiff_and_iterate_deriv_sineSeriesEval (hsm s)).1
  have hae : ∀ s : ℝ≥0, Xp s =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ⇑(Xu s) := fun s ↦
    sineSeriesEval_ae_eq (hsm s 1)
  refine ⟨fun t ↦ ⟨hcd t, hae t⟩, fun t {φ} hφ ↦ ?_⟩
  let ψ : ℝ → ℝ := fun x ↦ -deriv φ x
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := (contDiff_infty_iff_deriv.mp hφ.contDiff).2.neg
  have hψ_supp : IsCompactlySupportedSmooth01 ψ :=
    ⟨hψ_cd, Subset.trans (tsupport_neg (deriv φ)).subset
      (tsupport_deriv_subset.trans hφ.tsupport_subset)⟩
  let ψL2 : StateSpace := toStateSpaceOfCont ψ hψ_cd.continuous
  let ΔψL2 : StateSpace := toStateSpaceOfCont (deriv^[2] ψ)
    (contDiff_iterate_deriv hψ_cd 2).continuous
  have hrepr_Δψ : ∀ k : ℕ, sineBasis.repr ΔψL2 k = -dirichletEig k * sineBasis.repr ψL2 k :=
    fun k ↦ by
      have hid := mul_integral_sine_eq_integral_iterate_deriv hψ_cd
        (fun j ↦ iterate_deriv_zero_one_of_compactSupport hψ_supp (2 * j)) 2 k
      simp only [Nat.reduceDiv, pow_one, Nat.mod_self, ↓reduceIte] at hid
      rw [← dirichletEig_apply, ← repr_toStateSpaceOfCont hψ_cd.continuous k] at hid
      rw [repr_toStateSpaceOfCont (contDiff_iterate_deriv hψ_cd 2).continuous k]
      have hint_eq : ∫ x in (0 : ℝ)..1,
          Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x) * deriv^[2] ψ x =
          Real.sqrt 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * deriv^[2] ψ x := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          rw [TauCeti.PDE.dirichletSineMode_apply, mul_assoc]
      rw [hint_eq] at hid; linarith
  have hpair_X : ∀ s : ℝ≥0, ∫ x in (0 : ℝ)..1, deriv (Xp s) x * φ x = ⟪Xu s, ψL2⟫_ℝ := fun s ↦ by
    rw [integral_deriv_mul_compactSupport (hcd s) hφ, L2.inner_def,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hae s, coeFn_toStateSpaceOfCont hψ_cd.continuous] with x hx1 hx2
    simp only [RCLike.inner_apply, conj_trivial]; rw [hx1, hx2]; dsimp [ψ]; ring
  let W0 : StateSpace := spdeStocConv 0 1 ρ B t ω
  have hW0_sm : IsSmoothDirichletState W0 := fun m ↦ by
    obtain ⟨_, _, hB_m⟩ := isSmoothDirichletState_spdeStocConv (M := 1) le_rfl hρ hω m t
    exact (hB_m t le_rfl).1
  have hpair_W : ∫ x in (0 : ℝ)..1, wPartialRho B ρ t ω x * φ x = ⟪W0, ψL2⟫_ℝ := by
    rw [wPartialRho_eq_deriv_stocConv_zero_one hρ hω t,
      integral_deriv_mul_compactSupport (contDiff_and_iterate_deriv_sineSeriesEval hW0_sm).1 hφ,
      L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [sineSeriesEval_ae_eq (hW0_sm 1),
      coeFn_toStateSpaceOfCont hψ_cd.continuous] with x hx1 hx2
    simp only [RCLike.inner_apply, conj_trivial]; rw [hx1, hx2]; dsimp [ψ]; ring
  have hpair_Δ : ∀ s : ℝ≥0,
      ∫ x in (0 : ℝ)..1, deriv^[2] (deriv (Xp s)) x * φ x = ⟪Xu s, ΔψL2⟫_ℝ := fun s ↦ by
    have hiter3 : deriv^[2] (deriv (Xp s)) = deriv (deriv^[2] (Xp s)) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [hiter3, integral_deriv_mul_compactSupport (contDiff_iterate_deriv (hcd s) 2) hφ]
    change ∫ x in (0 : ℝ)..1, deriv (deriv (Xp s)) x * ψ x = _
    rw [integral_deriv_mul_compactSupport (contDiff_infty_iff_deriv.mp (hcd s)).2 hψ_supp]
    have hψ' : IsCompactlySupportedSmooth01 (fun x ↦ -deriv ψ x) :=
      ⟨(contDiff_infty_iff_deriv.mp hψ_cd).2.neg,
        Subset.trans (tsupport_neg (deriv ψ)).subset
          (tsupport_deriv_subset.trans hψ_supp.tsupport_subset)⟩
    rw [integral_deriv_mul_compactSupport (hcd s) hψ', L2.inner_def,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hae s,
      coeFn_toStateSpaceOfCont (contDiff_iterate_deriv hψ_cd 2).continuous] with x hx1 hx2
    simp only [RCLike.inner_apply, conj_trivial]
    have hdd : -deriv (fun y ↦ -deriv ψ y) x = deriv^[2] ψ x := by
      have hdψ : HasDerivAt (fun y ↦ -deriv ψ y) (-deriv (deriv ψ) x) x :=
        (((contDiff_infty_iff_deriv.mp
          (contDiff_infty_iff_deriv.mp hψ_cd).2).1 x).hasDerivAt).neg
      rw [hdψ.deriv, neg_neg]; rfl
    rw [hx1, hx2, hdd]; ring
  have hpair_b : ∀ s : ℝ≥0,
      ∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (Xp s x) * deriv (Xp s) x * φ x =
        ⟪spdeDriftOp ε δ γ K (Xu s), ψL2⟫_ℝ - 2 * K * ⟪Xu s, ψL2⟫_ℝ := fun s ↦ by
    have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (drift ε δ γ ∘ Xp s) :=
      (contDiff_drift (n := ⊤) hε.ne' hδ).comp (hcd s)
    have hchain : (fun x ↦ deriv (drift ε δ γ) (Xp s x) * deriv (Xp s) x * φ x) =
        fun x ↦ deriv (drift ε δ γ ∘ Xp s) x * φ x := funext fun x ↦ by
      have hd1 :=
        (contDiff_infty_iff_deriv.mp (contDiff_drift (γ := γ) (n := ⊤) hε.ne' hδ)).1 (Xp s x)
      have hd2 := (contDiff_infty_iff_deriv.mp (hcd s)).1 x
      have hdc : HasDerivAt (drift ε δ γ ∘ Xp s)
          (deriv (drift ε δ γ) (Xp s x) * deriv (Xp s) x) x :=
        hd1.hasDerivAt.comp x hd2.hasDerivAt
      exact congrArg (· * φ x) hdc.deriv.symm
    rw [hchain, integral_deriv_mul_compactSupport hb_cd hφ]
    have hsub_eq : ⟪spdeDriftOp ε δ γ K (Xu s), ψL2⟫_ℝ - 2 * K * ⟪Xu s, ψL2⟫_ℝ =
        ∫ x in (0 : ℝ)..1, drift ε δ γ (Xp s x) * ψ x := by
      rw [L2.inner_def, L2.inner_def, ← integral_const_mul,
        ← integral_sub (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul _),
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [spdeDriftOp_ae_eq hε hε1 hδ γ K (Xu s), hae s,
        coeFn_toStateSpaceOfCont hψ_cd.continuous] with x hF hx hψx
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hF, ← hx, hψx, spdeDriftFun_apply]; ring
    exact hsub_eq.symm
  change ∫ x in (0 : ℝ)..1, deriv (Xp t) x * φ x =
    (∫ x in (0 : ℝ)..1, deriv (Xp 0) x * φ x) +
    (K / (4 * M ^ 2)) * (∫ s in (0 : ℝ)..(t : ℝ),
      ∫ x in (0 : ℝ)..1, deriv^[2] (deriv (Xp s.toNNReal)) x * φ x) +
    2 * K * (∫ s in (0 : ℝ)..(t : ℝ),
      ∫ x in (0 : ℝ)..1, deriv (Xp s.toNNReal) x * φ x) +
    (∫ s in (0 : ℝ)..(t : ℝ),
      ∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (Xp s.toNNReal x) * deriv (Xp s.toNNReal) x * φ x) +
    ∫ x in (0 : ℝ)..1, wPartialRho B ρ t ω x * φ x
  simp_rw [hpair_X, hpair_Δ, hpair_b, hpair_W]
  have hXu_cont : Continuous fun s : ℝ ↦ Xu s.toNNReal :=
    (continuous_spdeMildSol ε δ γ K M ρ u₀ B ω).comp continuous_real_toNNReal
  have hFu_cont : Continuous fun s : ℝ ↦ spdeDriftOp ε δ γ K (Xu s.toNNReal) :=
    ((continuous_spdeDriftOp ε δ γ K).comp
      ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)).comp hXu_cont
  have hint_b_split : ∫ s in (0 : ℝ)..(t : ℝ),
      (⟪spdeDriftOp ε δ γ K (Xu s.toNNReal), ψL2⟫_ℝ - 2 * K * ⟪Xu s.toNNReal, ψL2⟫_ℝ) =
      (∫ s in (0 : ℝ)..(t : ℝ), ⟪spdeDriftOp ε δ γ K (Xu s.toNNReal), ψL2⟫_ℝ) -
        2 * K * ∫ s in (0 : ℝ)..(t : ℝ), ⟪Xu s.toNNReal, ψL2⟫_ℝ := by
    rw [intervalIntegral.integral_sub
      ((hFu_cont.inner continuous_const).intervalIntegrable (μ := volume) 0 (t : ℝ))
      ((continuous_const.mul (hXu_cont.inner continuous_const)).intervalIntegrable
        (μ := volume) 0 (t : ℝ)),
      intervalIntegral.integral_const_mul]
  rw [hint_b_split]
  let IX : StateSpace := ∫ s in (0 : ℝ)..(t : ℝ), Xu s.toNNReal
  let IF : StateSpace := ∫ s in (0 : ℝ)..(t : ℝ), spdeDriftOp ε δ γ K (Xu s.toNNReal)
  have hIX_inner : ∀ w : StateSpace,
      ∫ s in (0 : ℝ)..(t : ℝ), ⟪Xu s.toNNReal, w⟫_ℝ = ⟪IX, w⟫_ℝ := fun w ↦ by
    have hc := (innerSL ℝ w).intervalIntegral_comp_comm
      (hXu_cont.intervalIntegrable (μ := volume) 0 (t : ℝ))
    simp only [innerSL_apply_apply] at hc
    exact (intervalIntegral.integral_congr fun s _ ↦ real_inner_comm w _).trans
      (hc.trans (real_inner_comm IX w))
  have hIF_inner : ∀ w : StateSpace,
      ∫ s in (0 : ℝ)..(t : ℝ), ⟪spdeDriftOp ε δ γ K (Xu s.toNNReal), w⟫_ℝ = ⟪IF, w⟫_ℝ :=
    fun w ↦ by
      have hc := (innerSL ℝ w).intervalIntegral_comp_comm
        (hFu_cont.intervalIntegrable (μ := volume) 0 (t : ℝ))
      simp only [innerSL_apply_apply] at hc
      exact (intervalIntegral.integral_congr fun s _ ↦ real_inner_comm w _).trans
        (hc.trans (real_inner_comm IF w))
  rw [hIX_inner ΔψL2, hIF_inner ψL2]
  suffices hvec : ⟪Xu t, ψL2⟫_ℝ =
      ⟪Xu 0, ψL2⟫_ℝ + (K / (4 * M ^ 2)) * ⟪IX, ΔψL2⟫_ℝ + ⟪IF, ψL2⟫_ℝ + ⟪W0, ψL2⟫_ℝ by linarith
  have hmode : ∀ k : ℕ, sineBasis.repr (Xu t) k =
      sineBasis.repr (Xu 0) k - spdeEigenvalue K M k * sineBasis.repr IX k +
        sineBasis.repr IF k + sineBasis.repr W0 k := fun k ↦ by
    let α : ℝ := spdeEigenvalue K M k
    let σ : ℝ := Real.exp (-dirichletEig k * ρ)
    let Yk : ℝ≥0 → ℝ := fun s ↦ sineBasis.repr (Xu s) k
    let fk : ℝ → ℝ := fun s ↦ sineBasis.repr (spdeDriftOp ε δ γ K (Xu s.toNNReal)) k
    have hYk_cont : Continuous Yk := by
      have heq : Yk = fun s ↦ ⟪sineBasis k, Xu s⟫_ℝ :=
        funext fun s ↦ sineBasis.repr_apply_apply _ k
      rw [heq]; exact continuous_const.inner (continuous_spdeMildSol ε δ γ K M ρ u₀ B ω)
    have hfk_cont : Continuous fk := by
      have heq : fk = fun s ↦ ⟪sineBasis k, spdeDriftOp ε δ γ K (Xu s.toNNReal)⟫_ℝ :=
        funext fun s ↦ sineBasis.repr_apply_apply _ k
      rw [heq]; exact continuous_const.inner hFu_cont
    have hcoord : ∀ τ : ℝ≥0, Yk τ = Real.exp (-α * (τ : ℝ)) * Yk 0 +
        (∫ s in (0 : ℝ)..(τ : ℝ), Real.exp (-α * ((τ : ℝ) - s)) * fk s) +
        ornsteinUhlenbeckPathwise α 0 σ 0 (B k) τ ω := fun τ ↦ by
      have hτ := congrArg (innerSL ℝ (sineBasis k))
        ((isMildSemilinearSolution_spdeMildSol ε δ γ hK.le M ρ u₀ B ω).eq_at τ)
      rw [mildSemilinearPicard_of_apply_zero_eq_zero _ _ _ (spdeStocConv_zero K M ρ B ω),
        map_add, map_add] at hτ
      have hduhamel_cont : Continuous fun s : ℝ ↦
          (spdeSemigroup K M hK.le).realOperator ((τ : ℝ) - s)
            (spdeDriftOp ε δ γ K (Xu s.toNNReal)) := by
        simp_rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_realOperator]
        exact continuous_spectral_duhamel sineBasis (spdeEigenvalue K M)
          (spdeEigenvalue_nonneg hK.le M) hFu_cont (τ : ℝ)
      have hcomm := (innerSL ℝ (sineBasis k)).intervalIntegral_comp_comm
        (hduhamel_cont.intervalIntegrable (μ := volume) 0 (τ : ℝ))
      have hduh : (innerSL ℝ (sineBasis k)) (∫ s in (0 : ℝ)..(τ : ℝ),
          (spdeSemigroup K M hK.le).realOperator ((τ : ℝ) - s)
            (spdeDriftOp ε δ γ K (Xu s.toNNReal))) =
          ∫ s in (0 : ℝ)..(τ : ℝ), Real.exp (-α * ((τ : ℝ) - s)) * fk s := by
        rw [← hcomm, intervalIntegral.integral_of_le τ.coe_nonneg,
          intervalIntegral.integral_of_le τ.coe_nonneg]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        change ⟪sineBasis k, (spdeSemigroup K M hK.le).realOperator ((τ : ℝ) - s)
          (spdeDriftOp ε δ γ K (Xu s.toNNReal))⟫_ℝ = _
        rw [← sineBasis.repr_apply_apply, spdeSemigroup_def,
          HilbertBasis.spectralSemigroup_realOperator, HilbertBasis.repr_spectralSemigroupOp,
          max_eq_left (sub_nonneg.mpr hs.2)]
      have hsemi : (innerSL ℝ (sineBasis k)) ((spdeSemigroup K M hK.le) τ u₀) =
          Real.exp (-α * (τ : ℝ)) * Yk 0 := by
        rw [innerSL_apply_apply, ← sineBasis.repr_apply_apply, spdeSemigroup_def,
          HilbertBasis.spectralSemigroup_apply, HilbertBasis.repr_spectralSemigroupOp,
          max_eq_left τ.coe_nonneg]
        dsimp [Yk, Xu]; rw [spdeMildSol_zero]
      have hstoc : (innerSL ℝ (sineBasis k)) (spdeStocConv K M ρ B τ ω) =
          ornsteinUhlenbeckPathwise α 0 σ 0 (B k) τ ω := by
        rw [innerSL_apply_apply, ← sineBasis.repr_apply_apply, repr_spdeStocConv,
          stocConvMode_eq_ornsteinUhlenbeckPathwise hK.le hρ hω τ k]
      have hYkτ : Yk τ = (innerSL ℝ (sineBasis k)) (Xu τ) := sineBasis.repr_apply_apply _ _
      rw [hYkτ, hτ, hsemi, hduh, hstoc]
    let Dk : ℝ → ℝ := fun τ ↦ Real.exp (-α * τ) *
      (Yk 0 + ∫ s in (0 : ℝ)..τ, Real.exp (α * s) * fk s)
    have hDk_eq : ∀ τ : ℝ≥0, Dk (τ : ℝ) = Real.exp (-α * (τ : ℝ)) * Yk 0 +
        ∫ s in (0 : ℝ)..(τ : ℝ), Real.exp (-α * ((τ : ℝ) - s)) * fk s := fun τ ↦ by
      dsimp [Dk]; rw [mul_add, ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hDk_deriv : ∀ τ : ℝ, HasDerivAt Dk (-α * Dk τ + fk τ) τ := fun τ ↦ by
      have hf_exp : Continuous fun s : ℝ ↦ Real.exp (α * s) * fk s :=
        (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (α * s)).mul hfk_cont
      have hFd : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (α * s) * fk s)
          (Real.exp (α * τ) * fk τ) τ :=
        (intervalIntegral.integral_hasStrictDerivAt_right
          (hf_exp.intervalIntegrable (μ := volume) 0 τ)
          (hf_exp.stronglyMeasurableAtFilter volume _) hf_exp.continuousAt).hasDerivAt
      have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * τ)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-α)).exp
      refine (hexp_d.mul (hFd.const_add (Yk 0))).congr_deriv ?_
      dsimp [Dk]
      have h1 : Real.exp (-α * τ) * Real.exp (α * τ) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      linear_combination fk τ * h1
    have hDk_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hDk_deriv τ)
      ((by fun_prop : Continuous fun τ : ℝ ↦ -α * Dk τ + fk τ).intervalIntegrable
        (μ := volume) 0 (t : ℝ))
    have hDk0 : Dk 0 = Yk 0 := by simp [Dk]
    have hz_int := ornsteinUhlenbeckPathwise_eq_integral α 0 σ 0
      (continuous_of_mem_goodBrownianEvent hω k) t
    have hint_Y : ∫ s in (0 : ℝ)..(t : ℝ), (-α * Yk s.toNNReal + fk s) =
        (Dk (t : ℝ) - Yk 0) -
          α * ∫ s in (0 : ℝ)..(t : ℝ), ornsteinUhlenbeckPathwise α 0 σ 0 (B k) s.toNNReal ω := by
      have hi1 : IntervalIntegrable (fun s : ℝ ↦ -α * Dk s + fk s) volume 0 (t : ℝ) :=
        (by fun_prop : Continuous fun s : ℝ ↦ -α * Dk s + fk s).intervalIntegrable
          (μ := volume) 0 (t : ℝ)
      have hc_ou : Continuous fun s : ℝ ↦
          ornsteinUhlenbeckPathwise α 0 σ 0 (B k) s.toNNReal ω :=
        (continuous_ornsteinUhlenbeckPathwise α 0 σ 0
          (continuous_of_mem_goodBrownianEvent hω k)).comp continuous_real_toNNReal
      have hi2 : IntervalIntegrable
          (fun s : ℝ ↦ -α * ornsteinUhlenbeckPathwise α 0 σ 0 (B k) s.toNNReal ω)
          volume 0 (t : ℝ) :=
        (by fun_prop : Continuous fun s : ℝ ↦
          -α * ornsteinUhlenbeckPathwise α 0 σ 0 (B k) s.toNNReal ω).intervalIntegrable
          (μ := volume) 0 (t : ℝ)
      have heq_s : ∫ s in (0 : ℝ)..(t : ℝ), (-α * Yk s.toNNReal + fk s) =
          ∫ s in (0 : ℝ)..(t : ℝ), ((-α * Dk s + fk s) +
            (-α * ornsteinUhlenbeckPathwise α 0 σ 0 (B k) s.toNNReal ω)) := by
        rw [intervalIntegral.integral_of_le t.coe_nonneg,
          intervalIntegral.integral_of_le t.coe_nonneg]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
        have hYs := hcoord s.toNNReal
        have hDs := hDk_eq s.toNNReal
        rw [hs_nn] at hYs hDs
        change -α * Yk s.toNNReal + fk s = _
        rw [hYs, ← hDs]; ring
      rw [heq_s, intervalIntegral.integral_add hi1 hi2, hDk_ftc, hDk0,
        intervalIntegral.integral_const_mul]
      ring
    have hint_Y_lhs : ∫ s in (0 : ℝ)..(t : ℝ), (-α * Yk s.toNNReal + fk s) =
        -α * sineBasis.repr IX k + sineBasis.repr IF k := by
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun s : ℝ ↦ -α * Yk s.toNNReal).intervalIntegrable
          (μ := volume) 0 (t : ℝ))
        (hfk_cont.intervalIntegrable (μ := volume) 0 (t : ℝ)),
        intervalIntegral.integral_const_mul]
      have h1 : ∫ s in (0 : ℝ)..(t : ℝ), Yk s.toNNReal = sineBasis.repr IX k := by
        rw [sineBasis.repr_apply_apply, real_inner_comm, ← hIX_inner (sineBasis k)]
        exact intervalIntegral.integral_congr fun s _ ↦
          (sineBasis.repr_apply_apply _ k).trans (real_inner_comm _ _)
      have h2 : ∫ s in (0 : ℝ)..(t : ℝ), fk s = sineBasis.repr IF k := by
        rw [sineBasis.repr_apply_apply, real_inner_comm, ← hIF_inner (sineBasis k)]
        exact intervalIntegral.integral_congr fun s _ ↦
          (sineBasis.repr_apply_apply _ k).trans (real_inner_comm _ _)
      rw [h1, h2]
    have ht_eq := hcoord t
    rw [← hDk_eq t] at ht_eq
    have hw_mode : sineBasis.repr W0 k = σ * (B k t ω - B k 0 ω) :=
      repr_spdeStocConv_zero_one hρ hω t k
    simp only [sub_zero, zero_sub] at hz_int
    dsimp [Yk, α] at ht_eq hz_int hint_Y hint_Y_lhs ⊢
    linarith [ht_eq, hz_int, hint_Y, hint_Y_lhs, hw_mode]
  have hinner_tsum : ∀ a b : StateSpace,
      ⟪a, b⟫_ℝ = ∑' k : ℕ, sineBasis.repr a k * sineBasis.repr b k := fun a b ↦ by
    rw [← (sineBasis.hasSum_inner_mul_inner a b).tsum_eq]
    exact tsum_congr fun k ↦ by
      rw [real_inner_comm (sineBasis k) a, ← sineBasis.repr_apply_apply,
        ← sineBasis.repr_apply_apply]
  have hs_inner : ∀ a b : StateSpace,
      Summable fun k : ℕ ↦ sineBasis.repr a k * sineBasis.repr b k := fun a b ↦ by
    refine (sineBasis.hasSum_inner_mul_inner a b).summable.congr fun k ↦ ?_
    rw [real_inner_comm (sineBasis k) a, ← sineBasis.repr_apply_apply,
      ← sineBasis.repr_apply_apply]
  rw [hinner_tsum (Xu t) ψL2, hinner_tsum (Xu 0) ψL2, hinner_tsum IX ΔψL2,
    hinner_tsum IF ψL2, hinner_tsum W0 ψL2, ← tsum_mul_left,
    ← (hs_inner (Xu 0) ψL2).tsum_add ((hs_inner IX ΔψL2).mul_left (K / (4 * M ^ 2))),
    ← ((hs_inner (Xu 0) ψL2).add ((hs_inner IX ΔψL2).mul_left (K / (4 * M ^ 2)))).tsum_add
      (hs_inner IF ψL2),
    ← (((hs_inner (Xu 0) ψL2).add ((hs_inner IX ΔψL2).mul_left (K / (4 * M ^ 2)))).add
      (hs_inner IF ψL2)).tsum_add (hs_inner W0 ψL2)]
  refine tsum_congr fun k ↦ ?_
  rw [hmode k, hrepr_Δψ k, spdeEigenvalue_apply]; ring

/-- **Theorem 3.3 (`\label{thm:61}`, almost-sure form)**:
for `u : ℝ → ℝ` in `C_c^∞((0, 1))`, `P`-almost surely, `spdePointwise` is `C^∞` in `x` for all
`t ≥ 0`, agrees a.e. on `(0, 1)` with `spdeMildSol`, and `∂_x X(x, t)` satisfies `(3.1)` against
every `φ ∈ C_c^∞((0, 1))`. -/
theorem ae_spdePointwise_deriv_weak_spde {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ} (hB : IsNormalCylindricalBrownian ℱ B P)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ}
    (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ) {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u) :
    let u₀ : StateSpace := toStateSpaceOfCont u hu.contDiff.continuous
    ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, ContDiff ℝ (⊤ : ℕ∞) (spdePointwise ε δ γ K M ρ u₀ B t ω) ∧
        spdePointwise ε δ γ K M ρ u₀ B t ω =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          ⇑(spdeMildSol ε δ γ K M ρ u₀ B t ω)) ∧
      ∀ (t : ℝ≥0) {φ : ℝ → ℝ}, IsCompactlySupportedSmooth01 φ →
        ∫ x in (0 : ℝ)..1, deriv (spdePointwise ε δ γ K M ρ u₀ B t ω) x * φ x =
          (∫ x in (0 : ℝ)..1, deriv (spdePointwise ε δ γ K M ρ u₀ B 0 ω) x * φ x) +
          (K / (4 * M ^ 2)) * (∫ s in (0 : ℝ)..(t : ℝ),
            ∫ x in (0 : ℝ)..1,
              deriv^[2] (deriv (spdePointwise ε δ γ K M ρ u₀ B s.toNNReal ω)) x * φ x) +
          2 * K * (∫ s in (0 : ℝ)..(t : ℝ),
            ∫ x in (0 : ℝ)..1,
              deriv (spdePointwise ε δ γ K M ρ u₀ B s.toNNReal ω) x * φ x) +
          (∫ s in (0 : ℝ)..(t : ℝ),
            ∫ x in (0 : ℝ)..1,
              deriv (drift ε δ γ) (spdePointwise ε δ γ K M ρ u₀ B s.toNNReal ω x) *
                deriv (spdePointwise ε δ γ K M ρ u₀ B s.toNNReal ω) x * φ x) +
          ∫ x in (0 : ℝ)..1, wPartialRho B ρ t ω x * φ x := by
  dsimp only
  filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
  exact spdePointwise_deriv_weak_spde hε hε1 hδ γ hK hM hρ
    (isSmoothDirichletState_toStateSpaceOfCont hu) hω

/-- Independence of a measurable functional of cylindrical Brownian increments over `[s, t]` from
any `ℱ s`-measurable real observable. -/
theorem indepFun_comp_brownian_inc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ} (hB : IsNormalCylindricalBrownian ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) {ψ : (ℕ → ℝ) → ℝ} (hψ : Measurable ψ) {η : Ω → ℝ}
    (hη : Measurable[ℱ s] η) :
    IndepFun (fun ω ↦ ψ fun k ↦ B k t ω - B k s ω) η P := by
  have hcomap : MeasurableSpace.comap (fun ω ↦ ψ fun k ↦ B k t ω - B k s ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (k : ℕ) ↦ B k t ω - B k s ω) inferInstance := by
    rw [show (fun ω ↦ ψ fun k ↦ B k t ω - B k s ω) = ψ ∘ fun ω k ↦ B k t ω - B k s ω from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hψ.comap_le
  exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (hB.isCylindricalPreBrownian.indep_pi_sub hst) hcomap)
    hη.comap_le)

/-- Expectation factorization `E[X * Y] = E[X] * E[Y]` for independent integrable real random
variables. -/
theorem integral_mul_of_indepFun_real {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : Ω → ℝ} (hind : IndepFun X Y P)
    (hX : Integrable X P) (hY : Integrable Y P) :
    ∫ ω, X ω * Y ω ∂P = (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P := by
  simpa using hind.integral_bilin hX hY (ContinuousLinearMap.mul ℝ ℝ)

/-- Integrability and vanishing expectation `E[Y * X] = 0` when `IndepFun X Y P` and `E[X] = 0`. -/
theorem integrable_and_integral_mul_zero_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : Ω → ℝ} (hind : IndepFun X Y P)
    (hX : Integrable X P) (hY : Integrable Y P) (hX0 : ∫ ω, X ω ∂P = 0) :
    Integrable (fun ω ↦ Y ω * X ω) P ∧ ∫ ω, Y ω * X ω ∂P = 0 := by
  have hp : Integrable (fun ω ↦ X ω * Y ω) P := hind.integrable_mul hX hY
  have hm := integral_mul_of_indepFun_real hind hX hY
  rw [hX0, zero_mul] at hm
  exact ⟨hp.congr (Eventually.of_forall fun _ ↦ mul_comm _ _),
    (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)).trans hm⟩

/-- Polynomial integrability and exact first four moments of Brownian increments `B k t - B k s`. -/
theorem brownian_inc_moments {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ} (hB : IsNormalCylindricalBrownian ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) (k : ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦ (B k t ω - B k s ω) ^ n) P) ∧
    (∫ ω, (B k t ω - B k s ω) ∂P = 0) ∧
    (∫ ω, (B k t ω - B k s ω) ^ 2 ∂P = ((t - s : ℝ≥0) : ℝ)) ∧
    (∫ ω, (B k t ω - B k s ω) ^ 3 ∂P = 0) ∧
    (∫ ω, (B k t ω - B k s ω) ^ 4 ∂P = 3 * ((t - s : ℝ≥0) : ℝ) ^ 2) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hfilt := hB.isCylindricalPreBrownian.isFilteredPreBrownianReal k
  have hlaw := hfilt.hasLaw_sub_of_le hst
  have hint_pow : ∀ n : ℕ, Integrable (fun ω ↦ (B k t ω - B k s ω) ^ n) P := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hm : MemLp id (n : ℝ≥0∞) (gaussianReal 0 (t - s)) :=
        memLp_id_gaussianReal' (μ := 0) (v := t - s) (n : ℝ≥0∞) (ENNReal.natCast_ne_top n)
      have hmap : MemLp (B k t - B k s) (n : ℝ≥0∞) P := by
        rw [← hlaw.map_eq] at hm
        exact (memLp_map_measure_iff hm.aestronglyMeasurable hlaw.aemeasurable).mp hm
      have hint_abs := hmap.integrable_norm_pow hn
      exact hint_abs.mono'
        (((hB.isCylindricalPreBrownian.stronglyAdapted k t).mono (ℱ.le t) |>.sub
          ((hB.isCylindricalPreBrownian.stronglyAdapted k s).mono
            (ℱ.le s))).aestronglyMeasurable.pow n)
        (Eventually.of_forall fun ω ↦ by simp)
  have hm1 := hlaw.integral_comp (f := id) measurable_id.aestronglyMeasurable
  simp only [Function.comp_apply, id_eq, integral_id_gaussianReal, Pi.sub_apply] at hm1
  have hm2 := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simp only [Function.comp_apply, Pi.sub_apply, integral_sq_gaussianReal, zero_pow two_ne_zero,
    add_zero] at hm2
  have hm3 := hlaw.integral_comp (f := fun x : ℝ ↦ (x - 0) ^ (2 * 1 + 1)) (by fun_prop)
  have hc3 := centralMoment_id_two_mul_add_one_gaussianReal 0 (t - s) 1
  simp only [centralMoment, id_eq, integral_id_gaussianReal, Pi.sub_apply, Pi.pow_apply,
    sub_zero] at hc3 hm3
  have hm4 := hlaw.integral_comp (f := fun x : ℝ ↦ (x - 0) ^ 4) (by fun_prop)
  rw [integral_sub_pow_four_gaussianReal] at hm4
  simp only [Function.comp_apply, Pi.sub_apply, sub_zero] at hm4
  exact ⟨hint_pow, hm1, hm2, hm3.trans hc3, hm4⟩

end

end Papers.arxiv_2510_01950
