module

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2504_10628.IVPEquivalence

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local Well-Posedness on $\mathbb{R} \times [0, T]$ (Theorem 1.3)

This module proves the equivalence `duhamelOp_fixedPoint_iff_isSolutionOnStrip` between fixed
points of the Duhamel operator
$t_{a,b} : W^{1,(6,2)}(\mathbb{R} \times [0, T]) \to W^{1,(6,2)}(\mathbb{R} \times [0, T])$
and solutions of the nonlocal reaction-diffusion initial-value problem,
establishes the step-by-step contraction estimates (`\label{u1u2hint0t}`–`\label{contr}`) with
contraction factor $q l \sqrt{T^2 e^{2aT}(1 + 2(a + |b| + 1)^2) + 2} < 1$, and
proves **Theorem 1.3** (`theorem_1_3`) via the Banach fixed-point theorem (`ContractingWith`).

## Main declarations

* `duhamelOp_fixedPoint_iff_isSolutionOnStrip` — equivalence between fixed points of $t_{a,b}$
  and solutions of in $W^{1,(6,2)}(\mathbb{R} \times [0, T])$.
* `contractionConst`, `contractionConst_nonneg` — the contraction factor
  $q l \sqrt{T^2 e^{2aT}(1 + 2(a + |b| + 1)^2) + 2}$.
* `duhamelOp_sub_norm_le`, `contractingWith_duhamelOp` — strict contraction property of $t_{a,b}$
  on $W^{1,(6,2)}(\mathbb{R} \times [0, T])$.
* `theorem_1_3` — **Theorem 1.3**: existence and uniqueness of the fixed point $w$ of $t_{a,b}$
  and of the solution $w \in W^{1,(6,2)}(\mathbb{R} \times [0, T])$ to.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Sections 1–2:
  * `\label{qlt}`: `contractionConst`, `theorem_1_3`.
  * Theorem 1.3: `theorem_1_3`.
  * `\label{1aux}`–`\label{contr}`: `duhamelOp_sub_norm_le`, `contractingWith_duhamelOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Equivalence Between Fixed Points of $t_{a,b}$ and IVP Solutions -/

private def fourier1DRealCLM :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (fourier1DLp.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
    (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ))

private lemma fourier1DRealCLM_apply (f : Lp ℝ 2 (volume : Measure ℝ)) :
    fourier1DRealCLM f = fourier1DRealLp f :=
  rfl

private lemma fourier1DRealLp_injective : Function.Injective fourier1DRealLp := by
  intro f g h
  have hsub : fourier1DRealCLM (f - g) = 0 := by
    rw [map_sub, fourier1DRealCLM_apply, fourier1DRealCLM_apply, h, sub_self]
  rw [fourier1DRealCLM_apply] at hsub
  have hnorm : ‖f - g‖ = 0 := by
    rw [← norm_fourier1DRealLp (f - g), hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private lemma fourier1DRealLp_realConvLp {G : ℝ → ℝ} (hG : Integrable G volume)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    fourier1DRealLp (realConvLp hG g) = kernelMultOp G hG (fourier1DRealLp g) := by
  apply Lp.ext
  filter_upwards [coeFn_fourier1DRealLp_realConv_ae hG g,
    coeFn_kernelMultOp G hG (fourier1DRealLp g)] with p h1 h2
  rw [h1, h2]

private lemma isSolutionOnStrip_of_duhamelOp_eq {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (w : W162 T)
    (hfix : duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ w = w) :
    IsSolutionOnStrip (a := a) b G hG_int hF u₀ w := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  have hval : W162.val w = duhamelU ha b G hG_int hF u₀ w :=
    congrArg W162.val hfix.symm
  have hdx6 : W162.dx6 w = duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ w :=
    congrArg W162.dx6 hfix.symm
  have hdt : W162.dt w = duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ w :=
    congrArg W162.dt hfix.symm
  have hs_u : ∀ᵐ t ∂μ_t,
      stripSliceLp T (W162.val w) t = duhamelUSlice a b ha G hG_int hF T u₀ w t := by
    rw [hval]
    exact stripSliceLp_liftSliceLp_ae _ (memLp_duhamelUSlice ha b G hG_int hF u₀ w)
  have hs_u6 : ∀ᵐ t ∂μ_t,
      stripSliceLp T (W162.dx6 w) t =
        duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ w t := by
    rw [hdx6]
    exact stripSliceLp_liftSliceLp_ae _
      (memLp_duhamelU6Slice ha b G G6 hG_int hG6 hG6_int hF u₀ w)
  have hs_ut : ∀ᵐ t ∂μ_t,
      stripSliceLp T (W162.dt w) t =
        duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ w t := by
    rw [hdt]
    exact stripSliceLp_liftSliceLp_ae _
      (memLp_duhamelUtSlice ha b G G6 hG_int hG6 hG6_int hF u₀ w)
  rw [isSolutionOnStrip_iff]
  refine ⟨?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioc] at hs_u hs_u6 hs_ut ⊢
    filter_upwards [hs_u, hs_u6, hs_ut] with t htu htu6 htut ht_mem
    have hnem_eq :
        nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val w) t)) =
          nemytskiiSliceLp hF
            (Lp.memLp (duhamelUSlice a b ha G hG_int hF T u₀ w t)) := by
      apply Lp.ext
      have h1_coe :=
        (memLp_nemytskiiSlice hF (Lp.memLp (stripSliceLp T (W162.val w) t))).coeFn_toLp
      have h2_coe :=
        (memLp_nemytskiiSlice hF
          (Lp.memLp (duhamelUSlice a b ha G hG_int hF T u₀ w t))).coeFn_toLp
      filter_upwards [h1_coe, h2_coe] with x hx1 hx2
      rw [nemytskiiSliceLp_def, nemytskiiSliceLp_def, hx1, hx2, htu ht_mem]
    rw [hnem_eq, htu ht_mem, htu6 ht_mem, htut ht_mem]
    apply fourier1DRealLp_injective
    rw [fourier1DRealLp_duhamelUtSlice ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ w,
      ← fourier1DRealCLM_apply, map_add, map_add, map_add,
      fourier1DRealCLM.map_smul, fourier1DRealCLM.map_smul,
      fourier1DRealCLM_apply, fourier1DRealCLM_apply, fourier1DRealCLM_apply,
      fourier1DRealCLM_apply,
      fourier1DRealLp_duhamelU6Slice ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ w,
      fourier1DRealLp_duhamelUSlice ha ht_mem.1.le ht_mem.2 b G hG_int hF u₀ w,
      fourier1DRealLp_invFourierRealSlice_of_hermitian
        (isHermitianLp_freqFirstOfPair
          (isHermitianLp_duhamelUHat ha ht_mem.1.le ht_mem.2 b G hG_int hF u₀ w)
          (isHermitianLp_duhamelU6Hat ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ w)),
      fourier1DRealLp_realConvLp hG_int]
    have h_forc_eq :
        fourier1DRealLp
          (nemytskiiSliceLp hF
            (Lp.memLp (duhamelUSlice a b ha G hG_int hF T u₀ w t))) =
        forcingFourierSlice hF T w t := by
      rw [forcingFourierSlice_def]
      exact congrArg fourier1DRealLp hnem_eq.symm
    rw [h_forc_eq, duhamelUtHat_def]
    apply Lp.ext
    let uH := duhamelUHat a b ha G hG_int hF T u₀ w t
    let u6H := duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ w t
    let fH := kernelMultOp G hG_int (forcingFourierSlice hF T w t)
    filter_upwards [Lp.coeFn_add (u6H + ((b : ℂ) • freqFirstOfPair uH u6H) + ((a : ℂ) • uH)) fH,
      Lp.coeFn_add (u6H + b • freqFirstOfPair uH u6H + a • uH) fH,
      Lp.coeFn_add (u6H + ((b : ℂ) • freqFirstOfPair uH u6H)) ((a : ℂ) • uH),
      Lp.coeFn_add (u6H + b • freqFirstOfPair uH u6H) (a • uH),
      Lp.coeFn_add u6H ((b : ℂ) • freqFirstOfPair uH u6H),
      Lp.coeFn_add u6H (b • freqFirstOfPair uH u6H),
      Lp.coeFn_smul (b : ℂ) (freqFirstOfPair uH u6H),
      Lp.coeFn_smul b (freqFirstOfPair uH u6H),
      Lp.coeFn_smul (a : ℂ) uH,
      Lp.coeFn_smul a uH] with p ha1 ha1' ha2 ha2' ha3 ha3' hs1 hs1' hs2 hs2'
    change (u6H + ((b : ℂ) • freqFirstOfPair uH u6H) + ((a : ℂ) • uH) + fH) p =
      (u6H + b • freqFirstOfPair uH u6H + a • uH + fH) p
    rw [ha1, ha1', Pi.add_apply, Pi.add_apply, ha2, ha2', Pi.add_apply, Pi.add_apply,
      ha3, ha3', Pi.add_apply, Pi.add_apply, hs1, hs1', Pi.smul_apply, Pi.smul_apply,
      hs2, hs2', Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul]
    simp only [smul_eq_mul]
  · have hs_ut' := hs_ut
    rw [ae_restrict_iff' measurableSet_Ioc] at hs_u hs_ut' ⊢
    filter_upwards [hs_u] with t htu ht_mem
    have h1 : stripSliceLp T (W162.val w) t =
        duhamelUSlice a b ha G hG_int hF T u₀ w t := htu ht_mem
    have h2 : duhamelUSlice a b ha G hG_int hF T u₀ w t =
        h6Value u₀ + ∫ s in (0 : ℝ)..t,
          duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ w s :=
      duhamelUSlice_eq_add_intervalIntegral ha ht_mem.1.le ht_mem.2
        b G G6 hG_int hG6 hG6_int hF u₀ w
    have h3 : (∫ s in (0 : ℝ)..t,
        duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ w s) =
        ∫ s in (0 : ℝ)..t, stripSliceLp T (W162.dt w) s := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le ht_mem.1.le]
      filter_upwards [hs_ut'] with s hs_eq hs_s
      exact (hs_eq ⟨hs_s.1, hs_s.2.trans ht_mem.2⟩).symm
    exact h1.trans (h2.trans (congrArg (h6Value u₀ + ·) h3))

private lemma duhamelOp_eq_of_isSolutionOnStrip {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (w : W162 T)
    (hsol : IsSolutionOnStrip (a := a) b G hG_int hF u₀ w) :
    duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ w = w := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  rw [isSolutionOnStrip_iff] at hsol
  rcases hsol with ⟨h_pde, h_ic⟩
  let ut_hat : ℝ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun s ↦ fourier1DRealLp (stripSliceLp T (W162.dt w) s)
  let U_cont : ℝ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun t ↦ u0Hat u₀ + ∫ s in (0 : ℝ)..t, ut_hat s
  let F_hat : ℝ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun s ↦ kernelMultOp G hG_int
      (fourier1DRealLp (nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val w) s))))
  have hut_int : IntervalIntegrable ut_hat volume 0 T := by
    have hasm : AEStronglyMeasurable ut_hat μ_t :=
      fourier1DRealCLM.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_stripSliceLp T (W162.dt w))
    refine (intervalIntegrable_norm_stripSliceLp hT (W162.dt w)).mono_fun'
      (by rwa [Set.uIoc_of_le hT]) ?_
    rw [Set.uIoc_of_le hT]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦
      (norm_fourier1DRealLp _).le
  have hF_int : IntervalIntegrable F_hat volume 0 T := by
    have hasm : AEStronglyMeasurable F_hat μ_t :=
      (kernelMultOp G hG_int).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_forcingFourierSlice hF T w)
    have hdom : IntervalIntegrable
        (fun s : ℝ ↦ (∫ x : ℝ, |G x|) *
          (hF.k * ‖stripSliceLp T (W162.val w) s‖ + ‖hF.h_memLp.toLp hF.h‖)) volume 0 T :=
      (((intervalIntegrable_norm_stripSliceLp hT (W162.val w)).const_mul hF.k).add
        intervalIntegrable_const).const_mul _
    refine hdom.mono_fun' (by rwa [Set.uIoc_of_le hT]) ?_
    rw [Set.uIoc_of_le hT]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_
    exact (norm_kernelMultOp_le G hG_int _).trans
      (mul_le_mul_of_nonneg_left (norm_forcingFourierSlice_le hF T w s)
        (integral_nonneg fun _ ↦ abs_nonneg _))
  have hU_slice_ae : ∀ᵐ t ∂μ_t,
      fourier1DRealLp (stripSliceLp T (W162.val w) t) = U_cont t := by
    rw [ae_restrict_iff' measurableSet_Ioc] at h_ic ⊢
    filter_upwards [h_ic] with t ht_ic ht_mem
    have hsub_0t : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht_mem.1.le, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc_right ht_mem.2
    have hut_real_0t : IntervalIntegrable
        (fun s : ℝ ↦ stripSliceLp T (W162.dt w) s) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_mem.1.le]
      have hdom : IntervalIntegrable
          (fun s : ℝ ↦ ‖stripSliceLp T (W162.dt w) s‖) volume 0 t :=
        (intervalIntegrable_norm_stripSliceLp hT (W162.dt w)).mono_set hsub_0t
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_mem.1.le).mp hdom).mono'
        ((aestronglyMeasurable_stripSliceLp T (W162.dt w)).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht_mem.2) le_rfl))
        (.of_forall fun _ ↦ le_rfl)
    have h1 : fourier1DRealCLM (stripSliceLp T (W162.val w) t) =
        fourier1DRealCLM (h6Value u₀) +
          fourier1DRealCLM (∫ s in (0 : ℝ)..t, stripSliceLp T (W162.dt w) s) := by
      rw [ht_ic ht_mem, map_add]
    have hcomm : fourier1DRealCLM (∫ s in (0 : ℝ)..t, stripSliceLp T (W162.dt w) s) =
        ∫ s in (0 : ℝ)..t, fourier1DRealCLM (stripSliceLp T (W162.dt w) s) :=
      (fourier1DRealCLM.intervalIntegral_comp_comm hut_real_0t).symm
    exact h1.trans (congrArg (fourier1DRealCLM (h6Value u₀) + ·) hcomm)
  have hU_ode : ∀ᵐ s ∂μ_t,
      (⇑(ut_hat s) : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ symbol a b p * U_cont s p + F_hat s p := by
    filter_upwards [h_pde, hU_slice_ae, ae_fourier1DRealLp_dx6_eq hT w] with s hs_pde hs_U hs_dx6
    have hfour := congrArg fourier1DRealCLM hs_pde
    rw [map_add, map_add, map_add,
      fourier1DRealCLM.map_smul, fourier1DRealCLM.map_smul,
      fourier1DRealCLM_apply, fourier1DRealCLM_apply, fourier1DRealCLM_apply,
      fourier1DRealCLM_apply, fourier1DRealCLM_apply,
      fourier1DRealLp_invFourierRealSlice_of_hermitian
        (isHermitianLp_freqFirstOfPair (isHermitianLp_fourier1DRealLp _)
          (isHermitianLp_fourier1DRealLp _)),
      fourier1DRealLp_realConvLp hG_int] at hfour
    have h1st := coeFn_freqFirstOfPair
      (fourier1DRealLp (stripSliceLp T (W162.val w) s))
      (fourier1DRealLp (stripSliceLp T (W162.dx6 w) s)) hs_dx6
    let g_x6 := fourier1DRealLp (stripSliceLp T (W162.dx6 w) s)
    let g_1st := freqFirstOfPair
      (fourier1DRealLp (stripSliceLp T (W162.val w) s))
      (fourier1DRealLp (stripSliceLp T (W162.dx6 w) s))
    let g_val := fourier1DRealLp (stripSliceLp T (W162.val w) s)
    filter_upwards [Lp.ext_iff.mp hfour,
      Lp.coeFn_add (g_x6 + b • g_1st + a • g_val) (F_hat s),
      Lp.coeFn_add (g_x6 + b • g_1st) (a • g_val),
      Lp.coeFn_add g_x6 (b • g_1st),
      Lp.coeFn_smul b g_1st, Lp.coeFn_smul a g_val,
      hs_dx6, h1st] with p hp ha1 ha2 ha3 hs1 hs2 hdx6p h1stp
    rw [hp, ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply,
      hs1, Pi.smul_apply, hs2, Pi.smul_apply, hdx6p, h1stp, hs_U]
    rw [symbol_def]
    dsimp only [g_val]
    rw [hs_U]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hU_eq_def : ∀ t ∈ Set.Icc 0 T,
      U_cont t = u0Hat u₀ + ∫ s in (0 : ℝ)..t, ut_hat s := fun _ _ ↦ rfl
  have h_uniq : ∀ t ∈ Set.Icc 0 T,
      U_cont t =
        semigroupOp a b t ha (u0Hat u₀) +
          ∫ s in (0 : ℝ)..t, semigroupOp a b (t - s) ha (F_hat s) :=
    duhamel_uniqueness_fourier (b := b) ha hT u₀ U_cont ut_hat F_hat
      hut_int hF_int hU_eq_def hU_ode
  have hval_slice_ae : ∀ᵐ t ∂μ_t,
      stripSliceLp T (W162.val w) t = stripSliceLp T (duhamelU ha b G hG_int hF u₀ w) t := by
    have hs_du : ∀ᵐ t ∂μ_t,
        stripSliceLp T (duhamelU ha b G hG_int hF u₀ w) t =
          duhamelUSlice a b ha G hG_int hF T u₀ w t :=
      stripSliceLp_liftSliceLp_ae _ (memLp_duhamelUSlice ha b G hG_int hF u₀ w)
    rw [ae_restrict_iff' measurableSet_Ioc] at hU_slice_ae hs_du ⊢
    filter_upwards [hU_slice_ae, hs_du] with t htU htdu ht_mem
    rw [htdu ht_mem]
    apply fourier1DRealLp_injective
    rw [htU ht_mem, h_uniq t ⟨ht_mem.1.le, ht_mem.2⟩,
      fourier1DRealLp_duhamelUSlice ha ht_mem.1.le ht_mem.2 b G hG_int hF u₀ w]
    rfl
  have hval_eq : W162.val w = duhamelU ha b G hG_int hF u₀ w :=
    eq_of_stripSliceLp_ae_eq hT (W162.val w) (duhamelU ha b G hG_int hF u₀ w) hval_slice_ae
  have hdx6_slice_ae : ∀ᵐ t ∂μ_t,
      stripSliceLp T (W162.dx6 w) t =
        stripSliceLp T (duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ w) t := by
    have hs_du : ∀ᵐ t ∂μ_t,
        stripSliceLp T (duhamelU ha b G hG_int hF u₀ w) t =
          duhamelUSlice a b ha G hG_int hF T u₀ w t :=
      stripSliceLp_liftSliceLp_ae _ (memLp_duhamelUSlice ha b G hG_int hF u₀ w)
    have hs_du6 : ∀ᵐ t ∂μ_t,
        stripSliceLp T (duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ w) t =
          duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ w t :=
      stripSliceLp_liftSliceLp_ae _
        (memLp_duhamelU6Slice ha b G G6 hG_int hG6 hG6_int hF u₀ w)
    have hae6 := ae_fourier1DRealLp_dx6_eq hT w
    rw [ae_restrict_iff' measurableSet_Ioc] at hval_slice_ae hs_du hs_du6 hae6 ⊢
    filter_upwards [hval_slice_ae, hs_du, hs_du6, hae6] with t htv htdu htdu6 ht6 ht_mem
    rw [htdu6 ht_mem]
    apply fourier1DRealLp_injective
    rw [fourier1DRealLp_duhamelU6Slice ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ w]
    apply Lp.ext
    filter_upwards [ht6 ht_mem,
      coeFn_duhamelU6Hat_ae ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ w]
      with p hp1 hp2
    rw [hp1, hp2, htv ht_mem, htdu ht_mem,
      fourier1DRealLp_duhamelUSlice ha ht_mem.1.le ht_mem.2 b G hG_int hF u₀ w]
  have hdx6_eq : W162.dx6 w = duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ w :=
    eq_of_stripSliceLp_ae_eq hT (W162.dx6 w)
      (duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ w) hdx6_slice_ae
  have hdt_slice_ae : ∀ᵐ t ∂μ_t,
      stripSliceLp T (W162.dt w) t =
        stripSliceLp T (duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ w) t := by
    have hs_dut : ∀ᵐ t ∂μ_t,
        stripSliceLp T (duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ w) t =
          duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ w t :=
      stripSliceLp_liftSliceLp_ae _
        (memLp_duhamelUtSlice ha b G G6 hG_int hG6 hG6_int hF u₀ w)
    have hae6 := ae_fourier1DRealLp_dx6_eq hT w
    rw [ae_restrict_iff' measurableSet_Ioc] at h_pde hU_slice_ae hs_dut hae6 ⊢
    filter_upwards [h_pde, hU_slice_ae, hs_dut, hae6] with t htp htU htdut ht6 ht_mem
    rw [htdut ht_mem]
    apply fourier1DRealLp_injective
    rw [fourier1DRealLp_duhamelUtSlice ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ w]
    have hfour := congrArg fourier1DRealCLM (htp ht_mem)
    rw [map_add, map_add, map_add,
      fourier1DRealCLM.map_smul, fourier1DRealCLM.map_smul,
      fourier1DRealCLM_apply, fourier1DRealCLM_apply, fourier1DRealCLM_apply,
      fourier1DRealCLM_apply, fourier1DRealCLM_apply,
      fourier1DRealLp_invFourierRealSlice_of_hermitian
        (isHermitianLp_freqFirstOfPair (isHermitianLp_fourier1DRealLp _)
          (isHermitianLp_fourier1DRealLp _)),
      fourier1DRealLp_realConvLp hG_int] at hfour
    have hU_du : U_cont t = duhamelUHat a b ha G hG_int hF T u₀ w t :=
      h_uniq t ⟨ht_mem.1.le, ht_mem.2⟩
    have h1st := coeFn_freqFirstOfPair
      (fourier1DRealLp (stripSliceLp T (W162.val w) t))
      (fourier1DRealLp (stripSliceLp T (W162.dx6 w) t)) (ht6 ht_mem)
    let g_x6 := fourier1DRealLp (stripSliceLp T (W162.dx6 w) t)
    let g_1st := freqFirstOfPair
      (fourier1DRealLp (stripSliceLp T (W162.val w) t))
      (fourier1DRealLp (stripSliceLp T (W162.dx6 w) t))
    let g_val := fourier1DRealLp (stripSliceLp T (W162.val w) t)
    apply Lp.ext
    filter_upwards [Lp.ext_iff.mp hfour,
      coeFn_duhamelUtHat_ae ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ w,
      coeFn_kernelMultOp G hG_int
        (fourier1DRealLp (nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val w) t)))),
      Lp.coeFn_add (g_x6 + b • g_1st + a • g_val) (F_hat t),
      Lp.coeFn_add (g_x6 + b • g_1st) (a • g_val),
      Lp.coeFn_add g_x6 (b • g_1st),
      Lp.coeFn_smul b g_1st, Lp.coeFn_smul a g_val,
      ht6 ht_mem, h1st] with p hp hdut hker ha1 ha2 ha3 hs1 hs2 hdx6p h1stp
    rw [hp, hdut, ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply,
      hs1, Pi.smul_apply, hs2, Pi.smul_apply, hdx6p, h1stp, htU ht_mem, hU_du]
    rw [symbol_def]
    dsimp only [g_val, F_hat]
    rw [forcingFourierSlice_def, hker, htU ht_mem, hU_du]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hdt_eq : W162.dt w = duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ w :=
    eq_of_stripSliceLp_ae_eq hT (W162.dt w)
      (duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ w) hdt_slice_ae
  exact W162.ext hval_eq.symm hdx6_eq.symm hdt_eq.symm

/-- **Fixed-point / IVP equivalence**: an element $w \in W^{1,(6,2)}(\mathbb{R} \times [0, T])$ is
a fixed point of the Duhamel operator $t_{a,b}$ if and only if $w$ solves the nonlocal
reaction-diffusion initial-value problem. -/
theorem duhamelOp_fixedPoint_iff_isSolutionOnStrip {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (w : W162 T) :
    duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ w = w ↔
      IsSolutionOnStrip (a := a) b G hG_int hF u₀ w :=
  ⟨isSolutionOnStrip_of_duhamelOp_eq ha hT b G G6 hG_int hG6 hG6_int hF u₀ w,
   duhamelOp_eq_of_isSolutionOnStrip ha hT b G G6 hG_int hG6 hG6_int hF u₀ w⟩

/-! ### 2. Contraction Constant and Contraction Bounds -/

/-- Contraction constant:
$$K(a, b, q, l, T) := q l \sqrt{T^2 e^{2aT}\bigl(1 + 2(a + |b| + 1)^2\bigr) + 2}.$$ -/
@[expose] def contractionConst (a b q l T : ℝ) : ℝ :=
  q * l * Real.sqrt (T ^ 2 * Real.exp (2 * a * T) * (1 + 2 * (a + |b| + 1) ^ 2) + 2)

/-- Definitional unfolding of `contractionConst`. -/
theorem contractionConst_def (a b q l T : ℝ) :
    contractionConst a b q l T =
      q * l * Real.sqrt (T ^ 2 * Real.exp (2 * a * T) * (1 + 2 * (a + |b| + 1) ^ 2) + 2) :=
  rfl

lemma contractionConst_nonneg {q l : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l) (a b T : ℝ) :
    0 ≤ contractionConst a b q l T := by
  dsimp only [contractionConst]
  positivity

private lemma ae_stripSliceLp_sub (T : ℝ) (f₁ f₂ : Lp ℝ 2 (μStrip T)) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      stripSliceLp T f₁ s - stripSliceLp T f₂ s = stripSliceLp T (f₁ - f₂) s := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  have hsub_prod : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod μ_t),
      (f₁ - f₂) p = f₁ p - f₂ p :=
    Lp.coeFn_sub f₁ f₂
  have hsub_swap : ∀ᵐ q : ℝ × ℝ ∂(μ_t.prod (volume : Measure ℝ)),
      (f₁ - f₂) (q.2, q.1) = f₁ (q.2, q.1) - f₂ (q.2, q.1) :=
    (Measure.measurePreserving_swap (μ := μ_t)
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp hsub_prod
  have hsub_s : ∀ᵐ s ∂μ_t, ∀ᵐ x : ℝ, (f₁ - f₂) (x, s) = f₁ (x, s) - f₂ (x, s) :=
    Measure.ae_ae_of_ae_prod hsub_swap
  filter_upwards [ae_coeFn_stripSliceLp T f₁, ae_coeFn_stripSliceLp T f₂,
    ae_coeFn_stripSliceLp T (f₁ - f₂), hsub_s] with s h1 h2 h12 hfx
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (stripSliceLp T f₁ s) (stripSliceLp T f₂ s),
    h1, h2, h12, hfx] with x hs1 hx1 hx2 hx12 hfx_x
  rw [hs1, Pi.sub_apply, hx1, hx2, hx12, stripSlice_def, stripSlice_def,
    stripSlice_def, hfx_x]

private lemma norm_duhamelUHat_sub_raw_le {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G : ℝ → ℝ) (hG_int : Integrable G volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v₁ v₂ : W162 T) :
    ‖duhamelUHat a b ha G hG_int hF T u₀ v₁ t - duhamelUHat a b ha G hG_int hF T u₀ v₂ t‖ ≤
      (∫ x : ℝ, |G x|) * hF.l * Real.exp (a * T) * Real.sqrt T * ‖W162.val (v₁ - v₂)‖ := by
  have hT : 0 ≤ T := ht0.trans htT
  have hl_nn : 0 ≤ hF.l := hF.l_pos.le
  let cG : ℝ := ∫ x : ℝ, |G x|
  have hcG_nn : 0 ≤ cG := integral_nonneg fun _ ↦ abs_nonneg _
  rw [duhamelUHat_def, duhamelUHat_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_duhamelIntegrandU ha ht0 htT b G hG_int hF v₁)
      (intervalIntegrable_duhamelIntegrandU ha ht0 htT b G hG_int hF v₂)]
  calc ‖∫ s in (0 : ℝ)..t,
        (duhamelIntegrandU a b ha G hG_int hF T v₁ t s -
         duhamelIntegrandU a b ha G hG_int hF T v₂ t s)‖
      ≤ ∫ s in (0 : ℝ)..t,
          ‖duhamelIntegrandU a b ha G hG_int hF T v₁ t s -
           duhamelIntegrandU a b ha G hG_int hF T v₂ t s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ ≤ ∫ s in (0 : ℝ)..t,
          cG * hF.l * Real.exp (a * T) * ‖stripSliceLp T (W162.val (v₁ - v₂)) s‖ := by
        rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
        refine setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
            ((intervalIntegrable_duhamelIntegrandU ha ht0 htT b G hG_int hF v₁).sub
              (intervalIntegrable_duhamelIntegrandU ha ht0 htT b G hG_int hF v₂)).norm)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
            (((intervalIntegrable_norm_stripSliceLp hT (W162.val (v₁ - v₂))).mono_set
              (by rw [Set.uIcc_of_le ht0, Set.uIcc_of_le hT]
                  exact Set.Icc_subset_Icc_right htT)).const_mul _))
          ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        have hsub_ae := (ae_restrict_iff' measurableSet_Ioc).mp
          (ae_stripSliceLp_sub T (W162.val v₁) (W162.val v₂))
        filter_upwards [hsub_ae] with s hs_eq hs_mem
        have hsT : s ∈ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right htT hs_mem
        rw [duhamelIntegrandU_def, duhamelIntegrandU_def, ← map_sub, ← map_sub]
        have h1 := norm_semigroupOp_le (T := T) ha (sub_nonneg.mpr hs_mem.2)
          (by linarith [hs_mem.1]) b
          (kernelMultOp G hG_int (forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s))
        have h2 := norm_kernelMultOp_le G hG_int
          (forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s)
        have h3 := norm_forcingFourierSlice_sub_le hF T v₁ v₂ s
        calc ‖semigroupOp a b (t - s) ha
              (kernelMultOp G hG_int
                (forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s))‖
            ≤ Real.exp (a * T) *
                ‖kernelMultOp G hG_int
                  (forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s)‖ := h1
          _ ≤ Real.exp (a * T) * (cG *
                ‖forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s‖) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
          _ ≤ Real.exp (a * T) * (cG *
                (hF.l * ‖stripSliceLp T (W162.val v₁) s - stripSliceLp T (W162.val v₂) s‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h3 hcG_nn) (Real.exp_nonneg _)
          _ = cG * hF.l * Real.exp (a * T) * ‖stripSliceLp T (W162.val (v₁ - v₂)) s‖ := by
              rw [hs_eq hsT, W162.val_sub]; ring
    _ = cG * hF.l * Real.exp (a * T) *
          ∫ s in (0 : ℝ)..t, ‖stripSliceLp T (W162.val (v₁ - v₂)) s‖ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ cG * hF.l * Real.exp (a * T) *
          ∫ s in (0 : ℝ)..T, ‖stripSliceLp T (W162.val (v₁ - v₂)) s‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set (intervalIntegrable_norm_stripSliceLp hT _).1
          (.of_forall fun _ ↦ norm_nonneg _)
          (ae_of_all _ fun _ hm ↦ Set.Ioc_subset_Ioc_right htT hm)
    _ ≤ cG * hF.l * Real.exp (a * T) * (Real.sqrt T * ‖W162.val (v₁ - v₂)‖) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_stripSlice_le_sqrt_mul_norm hT (W162.val (v₁ - v₂)))
          (by positivity)
    _ = (∫ x : ℝ, |G x|) * hF.l * Real.exp (a * T) * Real.sqrt T * ‖W162.val (v₁ - v₂)‖ := by
        dsimp only [cG]; ring

private lemma norm_duhamelUHat_sub_le {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v₁ v₂ : W162 T) :
    ‖duhamelUHat a b ha G hG_int hF T u₀ v₁ t - duhamelUHat a b ha G hG_int hF T u₀ v₂ t‖ ≤
      kernelQ G G6 * hF.l * Real.exp (a * T) * Real.sqrt T * ‖W162.val (v₁ - v₂)‖ := by
  have hl_nn : 0 ≤ hF.l := hF.l_pos.le
  refine (norm_duhamelUHat_sub_raw_le ha ht0 htT b G hG_int hF u₀ v₁ v₂).trans ?_
  gcongr
  exact int_abs_le_kernelQ G G6

private lemma norm_duhamelU6Hat_sub_raw_le {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v₁ v₂ : W162 T) :
    ‖duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₁ t -
        duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₂ t‖ ≤
      (∫ x : ℝ, |G6 x|) * hF.l * Real.exp (a * T) * Real.sqrt T * ‖W162.val (v₁ - v₂)‖ := by
  have hT : 0 ≤ T := ht0.trans htT
  have hl_nn : 0 ≤ hF.l := hF.l_pos.le
  let cG6 : ℝ := ∫ x : ℝ, |G6 x|
  have hcG6_nn : 0 ≤ cG6 := integral_nonneg fun _ ↦ abs_nonneg _
  rw [duhamelU6Hat_def, duhamelU6Hat_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_duhamelIntegrandU6 ha ht0 htT b G G6 hG_int hG6 hG6_int hF v₁)
      (intervalIntegrable_duhamelIntegrandU6 ha ht0 htT b G G6 hG_int hG6 hG6_int hF v₂)]
  calc ‖∫ s in (0 : ℝ)..t,
        (duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v₁ t s -
         duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v₂ t s)‖
      ≤ ∫ s in (0 : ℝ)..t,
          ‖duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v₁ t s -
           duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v₂ t s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ ≤ ∫ s in (0 : ℝ)..t,
          cG6 * hF.l * Real.exp (a * T) * ‖stripSliceLp T (W162.val (v₁ - v₂)) s‖ := by
        rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
        refine setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
            ((intervalIntegrable_duhamelIntegrandU6
                ha ht0 htT b G G6 hG_int hG6 hG6_int hF v₁).sub
              (intervalIntegrable_duhamelIntegrandU6
                ha ht0 htT b G G6 hG_int hG6 hG6_int hF v₂)).norm)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
            (((intervalIntegrable_norm_stripSliceLp hT (W162.val (v₁ - v₂))).mono_set
              (by rw [Set.uIcc_of_le ht0, Set.uIcc_of_le hT]
                  exact Set.Icc_subset_Icc_right htT)).const_mul _))
          ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        have hsub_ae := (ae_restrict_iff' measurableSet_Ioc).mp
          (ae_stripSliceLp_sub T (W162.val v₁) (W162.val v₂))
        filter_upwards [hsub_ae] with s hs_eq hs_mem
        have hsT : s ∈ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right htT hs_mem
        rw [duhamelIntegrandU6_def, duhamelIntegrandU6_def, ← map_sub, ← map_sub]
        have h1 := norm_semigroupOp_le (T := T) ha (sub_nonneg.mpr hs_mem.2)
          (by linarith [hs_mem.1]) b
          (kernelDx6MultOp G G6 hG_int hG6 hG6_int
            (forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s))
        have h2 := norm_kernelDx6MultOp_le G G6 hG_int hG6 hG6_int
          (forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s)
        have h3 := norm_forcingFourierSlice_sub_le hF T v₁ v₂ s
        calc ‖semigroupOp a b (t - s) ha
              (kernelDx6MultOp G G6 hG_int hG6 hG6_int
                (forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s))‖
            ≤ Real.exp (a * T) *
                ‖kernelDx6MultOp G G6 hG_int hG6 hG6_int
                  (forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s)‖ := h1
          _ ≤ Real.exp (a * T) * (cG6 *
                ‖forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s‖) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
          _ ≤ Real.exp (a * T) * (cG6 *
                (hF.l * ‖stripSliceLp T (W162.val v₁) s - stripSliceLp T (W162.val v₂) s‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h3 hcG6_nn) (Real.exp_nonneg _)
          _ = cG6 * hF.l * Real.exp (a * T) * ‖stripSliceLp T (W162.val (v₁ - v₂)) s‖ := by
              rw [hs_eq hsT, W162.val_sub]; ring
    _ = cG6 * hF.l * Real.exp (a * T) *
          ∫ s in (0 : ℝ)..t, ‖stripSliceLp T (W162.val (v₁ - v₂)) s‖ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ cG6 * hF.l * Real.exp (a * T) *
          ∫ s in (0 : ℝ)..T, ‖stripSliceLp T (W162.val (v₁ - v₂)) s‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set (intervalIntegrable_norm_stripSliceLp hT _).1
          (.of_forall fun _ ↦ norm_nonneg _)
          (ae_of_all _ fun _ hm ↦ Set.Ioc_subset_Ioc_right htT hm)
    _ ≤ cG6 * hF.l * Real.exp (a * T) * (Real.sqrt T * ‖W162.val (v₁ - v₂)‖) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_stripSlice_le_sqrt_mul_norm hT (W162.val (v₁ - v₂)))
          (by positivity)
    _ = (∫ x : ℝ, |G6 x|) * hF.l * Real.exp (a * T) * Real.sqrt T * ‖W162.val (v₁ - v₂)‖ := by
        dsimp only [cG6]; ring

private lemma norm_freqFirstOfPair_sq_le (g g6 : Lp ℂ 2 (volume : Measure ℝ))
    (hg6 : (⇑g6 : ℝ → ℂ) =ᵐ[volume] fun p ↦ ((-p ^ 6 : ℝ) : ℂ) * g p) :
    ‖freqFirstOfPair g g6‖ ^ 2 ≤ ‖g‖ ^ 2 + ‖g6‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (freqFirstOfPair g g6),
    ← Lp.integral_norm_sq_eq_norm_sq g,
    ← Lp.integral_norm_sq_eq_norm_sq g6,
    ← integral_add (Lp.memLp g).norm.integrable_sq (Lp.memLp g6).norm.integrable_sq]
  refine integral_mono_ae
    ((Lp.memLp (freqFirstOfPair g g6)).norm.integrable_sq.congr (.of_forall fun _ ↦ by simp))
    (((Lp.memLp g).norm.integrable_sq.add (Lp.memLp g6).norm.integrable_sq).congr
      (.of_forall fun _ ↦ by simp))
    ?_
  filter_upwards [coeFn_freqFirstOfPair g g6 hg6, hg6] with p h1 h6
  rw [h1, h6, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    norm_neg, norm_pow, Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow, mul_pow]
  have hp_bound : p ^ 2 ≤ 1 + p ^ 12 := by
    rcases le_total |p| 1 with hle | hgt
    · have hp2 : p ^ 2 ≤ 1 := by
        calc p ^ 2 = |p| ^ 2 := (sq_abs p).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = 1 := one_pow 2
      have hp12 : 0 ≤ p ^ 12 := by
        rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul']; exact sq_nonneg _
      linarith
    · have hp1 : 1 ≤ |p| := hgt
      have hp_pow : |p| ^ 2 ≤ |p| ^ 12 := pow_le_pow_right₀ hp1 (by decide)
      have h2 : |p| ^ 2 = p ^ 2 := sq_abs p
      have h12 : |p| ^ 12 = p ^ 12 := by
        calc |p| ^ 12 = (|p| ^ 2) ^ 6 := by ring
          _ = (p ^ 2) ^ 6 := by rw [sq_abs]
          _ = p ^ 12 := by ring
      linarith
  have habs12 : (|p| ^ 6) ^ 2 = p ^ 12 := by
    calc (|p| ^ 6) ^ 2 = (|p| ^ 2) ^ 6 := by ring
      _ = (p ^ 2) ^ 6 := by rw [sq_abs]
      _ = p ^ 12 := by ring
  calc |p| ^ 2 * ‖g p‖ ^ 2 = p ^ 2 * ‖g p‖ ^ 2 := by rw [sq_abs]
    _ ≤ (1 + p ^ 12) * ‖g p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hp_bound (sq_nonneg _)
    _ = ‖g p‖ ^ 2 + (|p| ^ 6) ^ 2 * ‖g p‖ ^ 2 := by rw [habs12]; ring

private lemma norm_duhamelUtHat_sub_le {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v₁ v₂ : W162 T) :
    ‖duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₁ t -
        duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₂ t‖ ≤
      kernelQ G G6 * hF.l * Real.exp (a * T) * Real.sqrt T * (a + |b| + 1) *
          ‖W162.val (v₁ - v₂)‖ +
        kernelQ G G6 * hF.l *
          ‖stripSliceLp T (W162.val v₁) t - stripSliceLp T (W162.val v₂) t‖ := by
  have hl_nn : 0 ≤ hF.l := hF.l_pos.le
  let q := kernelQ G G6
  have hq_nn : 0 ≤ q := kernelQ_nonneg G G6
  let uH₁ := duhamelUHat a b ha G hG_int hF T u₀ v₁ t
  let uH₂ := duhamelUHat a b ha G hG_int hF T u₀ v₂ t
  let u6H₁ := duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₁ t
  let u6H₂ := duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₂ t
  let B : ℝ := q * hF.l * Real.exp (a * T) * Real.sqrt T * ‖W162.val (v₁ - v₂)‖
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have huH_le : ‖uH₁ - uH₂‖ ≤ B :=
    norm_duhamelUHat_sub_le ha ht0 htT b G G6 hG_int hF u₀ v₁ v₂
  have hu6H_le : ‖u6H₁ - u6H₂‖ ≤ B := by
    refine (norm_duhamelU6Hat_sub_raw_le ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v₁ v₂).trans ?_
    dsimp only [B, q]
    gcongr
    exact int_abs_sixth_le_kernelQ G G6
  have h1st_eq :
      freqFirstOfPair uH₁ u6H₁ - freqFirstOfPair uH₂ u6H₂ =
        freqFirstOfPair (uH₁ - uH₂) (u6H₁ - u6H₂) := by
    rw [freqFirstOfPair_def, freqFirstOfPair_def, freqFirstOfPair_def, ← map_sub]
    congr 1
    abel
  have h1st_le : ‖freqFirstOfPair (uH₁ - uH₂) (u6H₁ - u6H₂)‖ ≤ B := by
    have hae6 : (⇑(u6H₁ - u6H₂) : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * (uH₁ - uH₂) p := by
      filter_upwards [Lp.coeFn_sub u6H₁ u6H₂, Lp.coeFn_sub uH₁ uH₂,
        coeFn_duhamelU6Hat_ae ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v₁,
        coeFn_duhamelU6Hat_ae ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v₂]
        with p h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4]
      ring
    have hsq := norm_freqFirstOfPair_sq_le (uH₁ - uH₂) (u6H₁ - u6H₂) hae6
    have hu_raw := norm_duhamelUHat_sub_raw_le ha ht0 htT b G hG_int hF u₀ v₁ v₂
    have hu6_raw := norm_duhamelU6Hat_sub_raw_le ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v₁ v₂
    let C₀ : ℝ := hF.l * Real.exp (a * T) * Real.sqrt T * ‖W162.val (v₁ - v₂)‖
    have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    have hsq_sum : ‖uH₁ - uH₂‖ ^ 2 + ‖u6H₁ - u6H₂‖ ^ 2 ≤ B ^ 2 := by
      have hq2 : q ^ 2 = (∫ x : ℝ, |G x|) ^ 2 + (∫ x : ℝ, |G6 x|) ^ 2 := by
        dsimp only [q]; rw [kernelQ_def]; exact Real.sq_sqrt (by positivity)
      calc ‖uH₁ - uH₂‖ ^ 2 + ‖u6H₁ - u6H₂‖ ^ 2
          ≤ ((∫ x : ℝ, |G x|) * C₀) ^ 2 + ((∫ x : ℝ, |G6 x|) * C₀) ^ 2 := by
            have h1' : ‖uH₁ - uH₂‖ ≤ (∫ x : ℝ, |G x|) * C₀ := by
              convert hu_raw using 1; dsimp only [C₀]; ring
            have h2' : ‖u6H₁ - u6H₂‖ ≤ (∫ x : ℝ, |G6 x|) * C₀ := by
              convert hu6_raw using 1; dsimp only [C₀]; ring
            exact add_le_add
              (pow_le_pow_left₀ (norm_nonneg _) h1' 2)
              (pow_le_pow_left₀ (norm_nonneg _) h2' 2)
        _ = ((∫ x : ℝ, |G x|) ^ 2 + (∫ x : ℝ, |G6 x|) ^ 2) * C₀ ^ 2 := by ring
        _ = (q * C₀) ^ 2 := by rw [← hq2]; ring
        _ = B ^ 2 := by dsimp only [B, C₀]; ring
    nlinarith [norm_nonneg (freqFirstOfPair (uH₁ - uH₂) (u6H₁ - u6H₂)), hsq, hsq_sum]
  have hker_le :
      ‖kernelMultOp G hG_int (forcingFourierSlice hF T v₁ t) -
        kernelMultOp G hG_int (forcingFourierSlice hF T v₂ t)‖ ≤
      q * hF.l * ‖stripSliceLp T (W162.val v₁) t - stripSliceLp T (W162.val v₂) t‖ := by
    rw [← map_sub]
    calc ‖kernelMultOp G hG_int
          (forcingFourierSlice hF T v₁ t - forcingFourierSlice hF T v₂ t)‖
        ≤ (∫ x : ℝ, |G x|) *
            ‖forcingFourierSlice hF T v₁ t - forcingFourierSlice hF T v₂ t‖ :=
          norm_kernelMultOp_le G hG_int _
      _ ≤ q * (hF.l * ‖stripSliceLp T (W162.val v₁) t - stripSliceLp T (W162.val v₂) t‖) :=
          mul_le_mul (int_abs_le_kernelQ G G6)
            (norm_forcingFourierSlice_sub_le hF T v₁ v₂ t)
            (norm_nonneg _) (kernelQ_nonneg G G6)
      _ = q * hF.l * ‖stripSliceLp T (W162.val v₁) t - stripSliceLp T (W162.val v₂) t‖ := by ring
  have hsplit :
      duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₁ t -
        duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₂ t =
      (a : ℂ) • (uH₁ - uH₂) +
        (b : ℂ) • freqFirstOfPair (uH₁ - uH₂) (u6H₁ - u6H₂) +
        (u6H₁ - u6H₂) +
        (kernelMultOp G hG_int (forcingFourierSlice hF T v₁ t) -
          kernelMultOp G hG_int (forcingFourierSlice hF T v₂ t)) := by
    rw [duhamelUtHat_def, duhamelUtHat_def]
    change u6H₁ + (b : ℂ) • freqFirstOfPair uH₁ u6H₁ + (a : ℂ) • uH₁ +
        kernelMultOp G hG_int (forcingFourierSlice hF T v₁ t) -
      (u6H₂ + (b : ℂ) • freqFirstOfPair uH₂ u6H₂ + (a : ℂ) • uH₂ +
        kernelMultOp G hG_int (forcingFourierSlice hF T v₂ t)) = _
    rw [← h1st_eq, smul_sub, smul_sub]
    abel
  rw [hsplit]
  have htri1 := norm_add_le
    ((a : ℂ) • (uH₁ - uH₂) + (b : ℂ) • freqFirstOfPair (uH₁ - uH₂) (u6H₁ - u6H₂) +
      (u6H₁ - u6H₂))
    (kernelMultOp G hG_int (forcingFourierSlice hF T v₁ t) -
      kernelMultOp G hG_int (forcingFourierSlice hF T v₂ t))
  have htri2 := norm_add_le
    ((a : ℂ) • (uH₁ - uH₂) + (b : ℂ) • freqFirstOfPair (uH₁ - uH₂) (u6H₁ - u6H₂))
    (u6H₁ - u6H₂)
  have htri3 := norm_add_le
    ((a : ℂ) • (uH₁ - uH₂))
    ((b : ℂ) • freqFirstOfPair (uH₁ - uH₂) (u6H₁ - u6H₂))
  have ha_term : ‖(a : ℂ) • (uH₁ - uH₂)‖ ≤ a * B := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left huH_le ha
  have hb_term : ‖(b : ℂ) • freqFirstOfPair (uH₁ - uH₂) (u6H₁ - u6H₂)‖ ≤ |b| * B := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h1st_le (abs_nonneg b)
  calc ‖(a : ℂ) • (uH₁ - uH₂) +
          (b : ℂ) • freqFirstOfPair (uH₁ - uH₂) (u6H₁ - u6H₂) +
          (u6H₁ - u6H₂) +
          (kernelMultOp G hG_int (forcingFourierSlice hF T v₁ t) -
            kernelMultOp G hG_int (forcingFourierSlice hF T v₂ t))‖
      ≤ a * B + |b| * B + B +
          q * hF.l * ‖stripSliceLp T (W162.val v₁) t - stripSliceLp T (W162.val v₂) t‖ := by
        linarith
    _ = kernelQ G G6 * hF.l * Real.exp (a * T) * Real.sqrt T * (a + |b| + 1) *
          ‖W162.val (v₁ - v₂)‖ +
        kernelQ G G6 * hF.l *
          ‖stripSliceLp T (W162.val v₁) t - stripSliceLp T (W162.val v₂) t‖ := by
        dsimp only [B, q]; ring

private lemma norm_invFourierRealSlice_sub {g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hg₁ : IsHermitianLp g₁) (hg₂ : IsHermitianLp g₂) :
    ‖invFourierRealSlice g₁ - invFourierRealSlice g₂‖ = ‖g₁ - g₂‖ := by
  have hsub : IsHermitianLp (g₁ - g₂) := by
    rw [isHermitianLp_iff] at hg₁ hg₂ ⊢
    have h1 := Lp.coeFn_sub g₁ g₂
    have h1_neg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h1, h1_neg, hg₁, hg₂] with p hp hp_neg hgp1 hgp2
    dsimp only [Function.comp_apply] at hp_neg
    rw [hp_neg, Pi.sub_apply, hp, Pi.sub_apply, hgp1, hgp2, star_sub]
  have hmap : invFourierRealSlice g₁ - invFourierRealSlice g₂ = invFourierRealSlice (g₁ - g₂) := by
    rw [invFourierRealSlice_def, invFourierRealSlice_def, invFourierRealSlice_def]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Complex.reCLM.compLp (fourier1DLp.symm g₁))
        (Complex.reCLM.compLp (fourier1DLp.symm g₂)),
      Complex.reCLM.coeFn_compLp (fourier1DLp.symm g₁),
      Complex.reCLM.coeFn_compLp (fourier1DLp.symm g₂),
      Complex.reCLM.coeFn_compLp (fourier1DLp.symm (g₁ - g₂)),
      Lp.coeFn_sub (fourier1DLp.symm g₁) (fourier1DLp.symm g₂)] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, map_sub, h5, Pi.sub_apply, map_sub]
  rw [hmap]
  exact norm_invFourierRealSlice_of_hermitian hsub

/-- **Strict contraction estimate**: for any $v_1, v_2 \in
W^{1,(6,2)}(\mathbb{R} \times [0, T])$,
$$\|t_{a,b} v_1 - t_{a,b} v_2\|_{W^{1,(6,2)}(\mathbb{R} \times [0, T])} \le
  q l \sqrt{T^2 e^{2aT}\bigl(1 + 2(a + |b| + 1)^2\bigr) + 2}\;
  \|v_1 - v_2\|_{W^{1,(6,2)}(\mathbb{R} \times [0, T])}.$$ -/
theorem duhamelOp_sub_norm_le {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v₁ v₂ : W162 T) :
    ‖duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ v₁ -
        duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ v₂‖ ≤
      contractionConst a b (kernelQ G G6) hF.l T * ‖v₁ - v₂‖ := by
  let q := kernelQ G G6
  let K := contractionConst a b q hF.l T
  let u₁ := duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ v₁
  let u₂ := duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ v₂
  let V : ℝ := ‖W162.val (v₁ - v₂)‖
  have hV_nn : 0 ≤ V := norm_nonneg _
  have hK_nn : 0 ≤ K := contractionConst_nonneg (kernelQ_nonneg G G6) hF.l_pos.le a b T
  have hval_sq : ‖W162.val (u₁ - u₂)‖ ^ 2 ≤
      T ^ 2 * Real.exp (2 * a * T) * (∫ x : ℝ, |G x|) ^ 2 * hF.l ^ 2 * V ^ 2 := by
    rw [W162.val_sub, val_duhamelOp, val_duhamelOp, duhamelU_def, duhamelU_def,
      ← liftSliceLp_sub, norm_sq_liftSliceLp hT]
    let B₁ : ℝ := ((∫ x : ℝ, |G x|) * hF.l * Real.exp (a * T) * Real.sqrt T * V) ^ 2
    have h1 : (∫ t in (0 : ℝ)..T,
        ‖duhamelUSlice a b ha G hG_int hF T u₀ v₁ t -
          duhamelUSlice a b ha G hG_int hF T u₀ v₂ t‖ ^ 2) ≤
        ∫ _ in (0 : ℝ)..T, B₁ := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      refine setIntegral_mono_ae_restrict
        (((memLp_duhamelUSlice ha b G hG_int hF u₀ v₁).sub
          (memLp_duhamelUSlice ha b G hG_int hF u₀ v₂)).norm.integrable_sq.congr
            (.of_forall fun _ ↦ by simp))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp intervalIntegrable_const) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [duhamelUSlice_def, duhamelUSlice_def, norm_invFourierRealSlice_sub
        (isHermitianLp_duhamelUHat ha ht.1.le ht.2 b G hG_int hF u₀ v₁)
        (isHermitianLp_duhamelUHat ha ht.1.le ht.2 b G hG_int hF u₀ v₂)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_duhamelUHat_sub_raw_le ha ht.1.le ht.2 b G hG_int hF u₀ v₁ v₂) 2
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp only [B₁]
    have hsq_T : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
    have hexp2 : Real.exp (a * T) ^ 2 = Real.exp (2 * a * T) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc T * ((∫ x : ℝ, |G x|) * hF.l * Real.exp (a * T) * Real.sqrt T * V) ^ 2
        = T * ((∫ x : ℝ, |G x|) ^ 2 * hF.l ^ 2 * Real.exp (a * T) ^ 2 *
            Real.sqrt T ^ 2 * V ^ 2) := by ring
      _ = T ^ 2 * Real.exp (2 * a * T) * (∫ x : ℝ, |G x|) ^ 2 * hF.l ^ 2 * V ^ 2 := by
          rw [hsq_T, hexp2]; ring
  have hdx6_sq : ‖W162.dx6 (u₁ - u₂)‖ ^ 2 ≤
      T ^ 2 * Real.exp (2 * a * T) * (∫ x : ℝ, |G6 x|) ^ 2 * hF.l ^ 2 * V ^ 2 := by
    rw [W162.dx6_sub, dx6_duhamelOp, dx6_duhamelOp, duhamelU6_def, duhamelU6_def,
      ← liftSliceLp_sub, norm_sq_liftSliceLp hT]
    let B₁ : ℝ := ((∫ x : ℝ, |G6 x|) * hF.l * Real.exp (a * T) * Real.sqrt T * V) ^ 2
    have h1 : (∫ t in (0 : ℝ)..T,
        ‖duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₁ t -
          duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₂ t‖ ^ 2) ≤
        ∫ _ in (0 : ℝ)..T, B₁ := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      refine setIntegral_mono_ae_restrict
        (((memLp_duhamelU6Slice ha b G G6 hG_int hG6 hG6_int hF u₀ v₁).sub
          (memLp_duhamelU6Slice ha b G G6 hG_int hG6 hG6_int hF u₀ v₂)).norm.integrable_sq.congr
            (.of_forall fun _ ↦ by simp))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp intervalIntegrable_const) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [duhamelU6Slice_def, duhamelU6Slice_def, norm_invFourierRealSlice_sub
        (isHermitianLp_duhamelU6Hat ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v₁)
        (isHermitianLp_duhamelU6Hat ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v₂)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_duhamelU6Hat_sub_raw_le ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v₁ v₂) 2
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp only [B₁]
    have hsq_T : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
    have hexp2 : Real.exp (a * T) ^ 2 = Real.exp (2 * a * T) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc T * ((∫ x : ℝ, |G6 x|) * hF.l * Real.exp (a * T) * Real.sqrt T * V) ^ 2
        = T * ((∫ x : ℝ, |G6 x|) ^ 2 * hF.l ^ 2 * Real.exp (a * T) ^ 2 *
            Real.sqrt T ^ 2 * V ^ 2) := by ring
      _ = T ^ 2 * Real.exp (2 * a * T) * (∫ x : ℝ, |G6 x|) ^ 2 * hF.l ^ 2 * V ^ 2 := by
          rw [hsq_T, hexp2]; ring
  have hsq_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖stripSliceLp T (W162.val (v₁ - v₂)) t‖ ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine ((Lp.memLp (W162.val (v₁ - v₂))).integrable_sq.integral_prod_right).congr ?_
    filter_upwards [ae_coeFn_stripSliceLp T (W162.val (v₁ - v₂))] with t ht
    rw [← Lp.integral_norm_sq_eq_norm_sq (stripSliceLp T (W162.val (v₁ - v₂)) t)]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    rw [hx, stripSlice_def, Real.norm_eq_abs, sq_abs]
  have hdt_sq : ‖W162.dt (u₁ - u₂)‖ ^ 2 ≤
      2 * q ^ 2 * hF.l ^ 2 * (Real.exp (2 * a * T) * T ^ 2 * (a + |b| + 1) ^ 2 + 1) * V ^ 2 := by
    rw [W162.dt_sub, dt_duhamelOp, dt_duhamelOp, duhamelUt_def, duhamelUt_def,
      ← liftSliceLp_sub, norm_sq_liftSliceLp hT]
    let A : ℝ := q * hF.l * Real.exp (a * T) * Real.sqrt T * (a + |b| + 1) * V
    have hdom_int : IntervalIntegrable
        (fun t : ℝ ↦ 2 * A ^ 2 + 2 * (q * hF.l) ^ 2 * ‖stripSliceLp T (W162.val (v₁ - v₂)) t‖ ^ 2)
        volume 0 T :=
      intervalIntegrable_const.add (hsq_int.const_mul _)
    have h1 : (∫ t in (0 : ℝ)..T,
        ‖duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₁ t -
          duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₂ t‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..T,
          (2 * A ^ 2 + 2 * (q * hF.l) ^ 2 * ‖stripSliceLp T (W162.val (v₁ - v₂)) t‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      refine setIntegral_mono_ae_restrict
        (((memLp_duhamelUtSlice ha b G G6 hG_int hG6 hG6_int hF u₀ v₁).sub
          (memLp_duhamelUtSlice ha b G G6 hG_int hG6 hG6_int hF u₀ v₂)).norm.integrable_sq.congr
            (.of_forall fun _ ↦ by simp))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hdom_int) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      have hsub_ae := (ae_restrict_iff' measurableSet_Ioc).mp
        (ae_stripSliceLp_sub T (W162.val v₁) (W162.val v₂))
      filter_upwards [hsub_ae] with t hs_eq ht_mem
      rw [duhamelUtSlice_def, duhamelUtSlice_def, norm_invFourierRealSlice_sub
        (isHermitianLp_duhamelUtHat ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ v₁)
        (isHermitianLp_duhamelUtHat ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ v₂)]
      have hstep :=
        norm_duhamelUtHat_sub_le ha ht_mem.1.le ht_mem.2 b G G6 hG_int hG6 hG6_int hF u₀ v₁ v₂
      rw [hs_eq ht_mem] at hstep
      let B_t : ℝ := q * hF.l * ‖stripSliceLp T (W162.val (v₁ - v₂)) t‖
      have hsq1 : ‖duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₁ t -
          duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₂ t‖ ^ 2 ≤ (A + B_t) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hstep 2
      have hsq2 : (A + B_t) ^ 2 ≤ 2 * A ^ 2 + 2 * B_t ^ 2 := by
        nlinarith [sq_nonneg (A - B_t)]
      calc ‖duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₁ t -
            duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v₂ t‖ ^ 2
          ≤ 2 * A ^ 2 + 2 * B_t ^ 2 := hsq1.trans hsq2
        _ = 2 * A ^ 2 + 2 * (q * hF.l) ^ 2 * ‖stripSliceLp T (W162.val (v₁ - v₂)) t‖ ^ 2 := by
            dsimp only [B_t]; ring
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const (hsq_int.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_norm_sq_stripSlice hT (W162.val (v₁ - v₂)), smul_eq_mul, sub_zero]
    dsimp only [A, V]
    have hsq_T : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
    have hexp2 : Real.exp (a * T) ^ 2 = Real.exp (2 * a * T) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc T * (2 * (q * hF.l * Real.exp (a * T) * Real.sqrt T * (a + |b| + 1) *
              ‖W162.val (v₁ - v₂)‖) ^ 2) +
          2 * (q * hF.l) ^ 2 * ‖W162.val (v₁ - v₂)‖ ^ 2
        = 2 * q ^ 2 * hF.l ^ 2 * (Real.exp (a * T) ^ 2 * (T * Real.sqrt T ^ 2) *
            (a + |b| + 1) ^ 2 + 1) * ‖W162.val (v₁ - v₂)‖ ^ 2 := by ring
      _ = 2 * q ^ 2 * hF.l ^ 2 * (Real.exp (2 * a * T) * T ^ 2 * (a + |b| + 1) ^ 2 + 1) *
            ‖W162.val (v₁ - v₂)‖ ^ 2 := by
          rw [hsq_T, hexp2]; ring
  have hV_le : V ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
    rw [W162.norm_sq_eq (v₁ - v₂)]
    dsimp only [V]
    nlinarith [sq_nonneg ‖W162.dt (v₁ - v₂)‖, sq_nonneg ‖W162.dx6 (v₁ - v₂)‖]
  have hq_sq : (∫ x : ℝ, |G x|) ^ 2 + (∫ x : ℝ, |G6 x|) ^ 2 = q ^ 2 := by
    dsimp only [q]
    rw [kernelQ_def]
    exact (Real.sq_sqrt (by positivity)).symm
  have htot_sq : ‖u₁ - u₂‖ ^ 2 ≤ (K * ‖v₁ - v₂‖) ^ 2 := by
    rw [W162.norm_sq_eq (u₁ - u₂)]
    calc ‖W162.dt (u₁ - u₂)‖ ^ 2 + ‖W162.dx6 (u₁ - u₂)‖ ^ 2 + ‖W162.val (u₁ - u₂)‖ ^ 2
        ≤ 2 * q ^ 2 * hF.l ^ 2 * (Real.exp (2 * a * T) * T ^ 2 * (a + |b| + 1) ^ 2 + 1) * V ^ 2 +
            T ^ 2 * Real.exp (2 * a * T) * (∫ x : ℝ, |G6 x|) ^ 2 * hF.l ^ 2 * V ^ 2 +
            T ^ 2 * Real.exp (2 * a * T) * (∫ x : ℝ, |G x|) ^ 2 * hF.l ^ 2 * V ^ 2 := by
          linarith [hdt_sq, hdx6_sq, hval_sq]
      _ = 2 * q ^ 2 * hF.l ^ 2 * (Real.exp (2 * a * T) * T ^ 2 * (a + |b| + 1) ^ 2 + 1) * V ^ 2 +
            T ^ 2 * Real.exp (2 * a * T) *
              ((∫ x : ℝ, |G x|) ^ 2 + (∫ x : ℝ, |G6 x|) ^ 2) * hF.l ^ 2 * V ^ 2 := by ring
      _ = q ^ 2 * hF.l ^ 2 *
            (T ^ 2 * Real.exp (2 * a * T) * (1 + 2 * (a + |b| + 1) ^ 2) + 2) * V ^ 2 := by
          rw [hq_sq]; ring
      _ = K ^ 2 * V ^ 2 := by
          dsimp only [K, contractionConst]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ K ^ 2 * ‖v₁ - v₂‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hV_le (sq_nonneg K)
      _ = (K * ‖v₁ - v₂‖) ^ 2 := by ring
  have hRHS_nn : 0 ≤ contractionConst a b (kernelQ G G6) hF.l T * ‖v₁ - v₂‖ :=
    mul_nonneg (contractionConst_nonneg (kernelQ_nonneg G G6) hF.l_pos.le a b T) (norm_nonneg _)
  dsimp only [u₁, u₂, K, q] at htot_sq
  nlinarith [norm_nonneg (duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ v₁ -
    duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ v₂), hRHS_nn]

/-- **Contractivity of $t_{a,b}$**: under the strict contraction threshold
$q l \sqrt{T^2 e^{2aT}(1 + 2(a + |b| + 1)^2) + 2} < 1$, `duhamelOp` is a
`ContractingWith` map on $W^{1,(6,2)}(\mathbb{R} \times [0, T])$. -/
theorem contractingWith_duhamelOp {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) :
    ContractingWith
      ⟨contractionConst a b (kernelQ G G6) hF.l T,
        contractionConst_nonneg (kernelQ_nonneg G G6) hF.l_pos.le a b T⟩
      (duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀) := by
  let K_nn : ℝ≥0 :=
    ⟨contractionConst a b (kernelQ G G6) hF.l T,
      contractionConst_nonneg (kernelQ_nonneg G G6) hF.l_pos.le a b T⟩
  change ContractingWith K_nn (duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀)
  refine ⟨h_contr, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro v₁ v₂
  rw [dist_eq_norm, dist_eq_norm]
  exact duhamelOp_sub_norm_le ha hT b G G6 hG_int hG6 hG6_int hF u₀ v₁ v₂

/-- **Theorem 1.3**: let $a \ge 0$, $b \in \mathbb{R}$, $T > 0$, let $G$ satisfy
Assumption 1.1 with $q := \sqrt{\|G\|_{L^1(\mathbb{R})}^2 + \|G^{(6)}\|_{L^1(\mathbb{R})}^2}$,
let $F$ satisfy Assumption 1.2 with Lipschitz constant $l > 0$, and assume
$$q l \sqrt{T^2 e^{2aT}\bigl(1 + 2(a + |b| + 1)^2\bigr) + 2} < 1.$$
Then for every initial datum $u_0 \in H^6(\mathbb{R})$, the Duhamel operator
$t_{a,b} : W^{1,(6,2)}(\mathbb{R} \times [0, T]) \to W^{1,(6,2)}(\mathbb{R} \times [0, T])$
has a unique fixed point $w$, and $w$ is the unique solution of in
$W^{1,(6,2)}(\mathbb{R} \times [0, T])$. -/
theorem theorem_1_3 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) :
    (∃! w : W162 T, duhamelOp ha hT.le b G G6 hG.integrable hG6 hG6_int hF u₀ w = w) ∧
      (∃! w : W162 T, IsSolutionOnStrip (a := a) b G hG.integrable hF u₀ w) ∧
      (∀ w : W162 T,
        duhamelOp ha hT.le b G G6 hG.integrable hG6 hG6_int hF u₀ w = w ↔
          IsSolutionOnStrip (a := a) b G hG.integrable hF u₀ w) ∧
      ContractingWith
        ⟨contractionConst a b (kernelQ G G6) hF.l T,
          contractionConst_nonneg (kernelQ_nonneg G G6) hF.l_pos.le a b T⟩
        (duhamelOp ha hT.le b G G6 hG.integrable hG6 hG6_int hF u₀) := by
  have hcw := contractingWith_duhamelOp ha hT.le b G G6 hG.integrable hG6 hG6_int hF u₀ h_contr
  obtain ⟨w, hw_fix, _, _⟩ := hcw.exists_fixedPoint (0 : W162 T) (edist_ne_top _ _)
  have hw_uniq : ∀ y : W162 T,
      duhamelOp ha hT.le b G G6 hG.integrable hG6 hG6_int hF u₀ y = y → y = w :=
    fun y hy ↦ (hcw.fixedPoint_unique hy).trans (hcw.fixedPoint_unique hw_fix).symm
  refine ⟨⟨w, hw_fix, hw_uniq⟩, ?_, ?_, hcw⟩
  · refine ⟨w, (duhamelOp_fixedPoint_iff_isSolutionOnStrip (a := a) ha hT.le b G G6
      hG.integrable hG6 hG6_int hF u₀ w).mp hw_fix, fun w' hw' ↦ ?_⟩
    exact hw_uniq w' ((duhamelOp_fixedPoint_iff_isSolutionOnStrip (a := a) ha hT.le b G G6
      hG.integrable hG6 hG6_int hF u₀ w').mpr hw')
  · exact fun y ↦ duhamelOp_fixedPoint_iff_isSolutionOnStrip (a := a) ha hT.le b G G6
      hG.integrable hG6 hG6_int hF u₀ y

end Papers.arxiv_2504_10628

end
